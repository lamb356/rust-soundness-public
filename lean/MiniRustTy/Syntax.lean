/-
  MiniRustTy.Syntax
  Core locally-nameless AST for MiniRustTy (Wall A soundness kernel).
  Pure core Lean v4.34.0 (zero Mathlib, zero axioms).
  No `Lt.empty` constructor exists in core syntax: `'empty` is unrepresentable.

  Binding conventions:
  - Item-level generic lifetime params use `Lt.fvar 0 .. Lt.fvar (arityLt - 1)`.
  - Item-level generic type params use `Ty.tvar 0 .. Ty.tvar (arityTy - 1)`.
    In `TraitDef`, `Self` is `Ty.tvar arityTy`.
  - GAT params on `AssocDef` append at `fvar (trait.arityLt + i)` and
    `tvar (trait.arityTy + 1 + i)` (after `Self`).
  - GAT params on `ImplDef` assoc bindings append at `fvar (impl.arityLt + i)`
    and `tvar (impl.arityTy + i)`.
  - Higher-ranked `Binder.mk arity guards` binds `bvar 0 .. bvar (arity - 1)`
    in standard locally-nameless style (de Bruijn indices for bound vars;
    `guards` are inside the binder's scope).
-/

namespace MiniRustTy

abbrev LtId    := Nat
abbrev TyVarId := Nat
abbrev AdtId   := Nat
abbrev TraitId := Nat
abbrev AssocId := Nat
abbrev ImplId  := Nat
abbrev FnId    := Nat
abbrev OpaqId  := Nat
abbrev ClosId  := Nat
abbrev ConstId := Nat
abbrev LocalId := Nat
abbrev FieldId := Nat

inductive Lt where
  | static
  | fnBody
  | fvar (id : LtId)
  | bvar (idx : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

inductive Prim where
  | i32
  | bool
  | unit
  | str
  deriving DecidableEq, Repr, BEq, Inhabited

inductive Mut where
  | imm
  | mut
  deriving DecidableEq, Repr, BEq, Inhabited

inductive Polarity where
  | pos
  | neg
  deriving DecidableEq, Repr, BEq, Inhabited

def Polarity.flip : Polarity -> Polarity
  | .pos => .neg
  | .neg => .pos

inductive Bias where
  | soundness
  | completeness
  deriving DecidableEq, Repr, BEq, Inhabited

inductive K3 where
  | t
  | f
  | unknown
  deriving DecidableEq, Repr, BEq, Inhabited

def K3.not : K3 -> K3
  | .t => .f
  | .f => .t
  | .unknown => .unknown

def K3.and : K3 -> K3 -> K3
  | .f => fun | .f | .t | .unknown => .f
  | .t => fun | .f => .f | .t => .t | .unknown => .unknown
  | .unknown => fun | .f => .f | .t | .unknown => .unknown

def K3.or : K3 -> K3 -> K3
  | .t => fun | .t | .f | .unknown => .t
  | .f => fun | .t => .t | .f => .f | .unknown => .unknown
  | .unknown => fun | .t => .t | .f | .unknown => .unknown

def K3.collapse : Polarity -> K3 -> Bool
  | .pos => fun | .t => true | .f | .unknown => false
  | .neg => fun | .f => false | .t | .unknown => true

inductive ConstVal where
  | int (n : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr, BEq, Inhabited

mutual
  inductive GenericArg where
    | lt (l : Lt)
    | ty (t : Ty)
    | const (c : ConstVal)
    deriving Repr

  inductive AssocBinding where
    | mk (declTrait : TraitId) (assoc : AssocId) (ty : Ty)
    deriving Repr

  inductive Binder where
    | mk (arity : Nat) (guards : List Pred)
    deriving Repr

  inductive PolyTraitRef where
    | mk (binder : Binder)
         (traitId : TraitId)
         (args : List GenericArg)
         (assocBindings : List AssocBinding)
    deriving Repr

  inductive Ty where
    | prim (p : Prim)
    | ref (l : Lt) (m : Mut) (inner : Ty)
    | rawPtr (m : Mut) (inner : Ty)
    | adt (id : AdtId) (args : List GenericArg)
    | tvar (id : TyVarId)
    | proj (selfTy : Ty) (traitId : TraitId) (traitArgs : List GenericArg)
           (assoc : AssocId) (gatArgs : List GenericArg)
    | dynTrait (principal : PolyTraitRef) (l : Lt)
    | fnPtr (binder : Binder) (params : List Ty) (ret : Ty)
    | opaqueRef (id : OpaqId) (args : List GenericArg)
    | closureRef (id : ClosId) (args : List GenericArg)
    deriving Repr

  inductive Pred where
    | outlivesLt (a b : Lt)
    | outlivesTy (t : Ty) (l : Lt)
    | traitBound (selfTy : Ty) (ptr : PolyTraitRef)
    | projEq (selfTy : Ty) (traitId : TraitId) (traitArgs : List GenericArg)
             (assoc : AssocId) (gatArgs : List GenericArg) (rhs : Ty)
    | wf (t : Ty)
    | sized (t : Ty)
    | forAll (binder : Binder) (body : Pred)
    | impossible
    deriving Repr
end

instance : Inhabited Ty := { default := .prim .unit }
instance : Inhabited GenericArg := { default := .lt .static }
instance : Inhabited Binder := { default := .mk 0 [] }
instance : Inhabited AssocBinding := { default := .mk 0 0 (.prim .unit) }
instance : Inhabited PolyTraitRef := { default := .mk (.mk 0 []) 0 [] [] }
instance : Inhabited Pred := { default := .impossible }

def Binder.empty : Binder := .mk 0 []

def Binder.arity : Binder -> Nat
  | .mk a _ => a

def Binder.guards : Binder -> List Pred
  | .mk _ gs => gs

def PolyTraitRef.binder : PolyTraitRef -> Binder
  | .mk b _ _ _ => b

def PolyTraitRef.traitId : PolyTraitRef -> TraitId
  | .mk _ t _ _ => t

def PolyTraitRef.args : PolyTraitRef -> List GenericArg
  | .mk _ _ as_ _ => as_

def PolyTraitRef.assocBindings : PolyTraitRef -> List AssocBinding
  | .mk _ _ _ abs => abs

def AssocBinding.declTrait : AssocBinding -> TraitId
  | .mk d _ _ => d

def AssocBinding.assoc : AssocBinding -> AssocId
  | .mk _ a _ => a

def AssocBinding.ty : AssocBinding -> Ty
  | .mk _ _ t => t

def Ty.unit : Ty := .prim .unit

/- Constructive structural equality (strictly empty axioms). -/
def beqNat : Nat -> Nat -> Bool := Nat.beq

def beqLt : Lt -> Lt -> Bool
  | .static => fun
    | .static => true
    | .fnBody | .fvar .. | .bvar .. => false
  | .fnBody => fun
    | .fnBody => true
    | .static | .fvar .. | .bvar .. => false
  | .fvar a => fun
    | .fvar b => beqNat a b
    | .static | .fnBody | .bvar .. => false
  | .bvar a => fun
    | .bvar b => beqNat a b
    | .static | .fnBody | .fvar .. => false

def beqPrim : Prim -> Prim -> Bool
  | .i32 => fun | .i32 => true | .bool | .unit | .str => false
  | .bool => fun | .bool => true | .i32 | .unit | .str => false
  | .unit => fun | .unit => true | .i32 | .bool | .str => false
  | .str => fun | .str => true | .i32 | .bool | .unit => false

def beqMut : Mut -> Mut -> Bool
  | .imm => fun | .imm => true | .mut => false
  | .mut => fun | .mut => true | .imm => false

def beqConstVal : ConstVal -> ConstVal -> Bool
  | .int a => fun
    | .int b =>
      match a with
      | .ofNat x => match b with | .ofNat y => beqNat x y | .negSucc _ => false
      | .negSucc x => match b with | .ofNat _ => false | .negSucc y => beqNat x y
    | .bool _ => false
  | .bool a => fun
    | .bool b => Bool.and (Bool.or (Bool.not a) b) (Bool.or (Bool.not b) a)
    | .int _ => false

mutual
  def beqGenericArg : GenericArg -> GenericArg -> Bool
    | .lt a => fun | .lt b => beqLt a b | .ty .. | .const .. => false
    | .ty a => fun | .ty b => beqTy a b | .lt .. | .const .. => false
    | .const a => fun | .const b => beqConstVal a b | .lt .. | .ty .. => false

  def beqGenericArgs : List GenericArg -> List GenericArg -> Bool
    | [] => fun | [] => true | _ :: _ => false
    | a :: as_ => fun | b :: bs => if beqGenericArg a b then beqGenericArgs as_ bs else false | [] => false

  def beqAssocBinding : AssocBinding -> AssocBinding -> Bool
    | .mk d1 a1 t1 => fun
      | .mk d2 a2 t2 =>
        if beqNat d1 d2 then if beqNat a1 a2 then beqTy t1 t2 else false else false

  def beqAssocBindings : List AssocBinding -> List AssocBinding -> Bool
    | [] => fun | [] => true | _ :: _ => false
    | a :: as_ => fun | b :: bs => if beqAssocBinding a b then beqAssocBindings as_ bs else false | [] => false

  def beqBinder : Binder -> Binder -> Bool
    | .mk a1 g1 => fun | .mk a2 g2 => if beqNat a1 a2 then beqPreds g1 g2 else false

  def beqPolyTraitRef : PolyTraitRef -> PolyTraitRef -> Bool
    | .mk b1 t1 as1 ab1 => fun
      | .mk b2 t2 as2 ab2 =>
        if beqNat t1 t2 then
        if beqBinder b1 b2 then
          if beqGenericArgs as1 as2 then beqAssocBindings ab1 ab2 else false
        else false
      else false

  def beqTy : Ty -> Ty -> Bool
    | .prim a => fun
      | .prim b => beqPrim a b
      | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .ref l1 m1 t1 => fun
      | .ref l2 m2 t2 => if beqLt l1 l2 then if beqMut m1 m2 then beqTy t1 t2 else false else false
      | .prim .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .rawPtr m1 t1 => fun
      | .rawPtr m2 t2 => if beqMut m1 m2 then beqTy t1 t2 else false
      | .prim .. | .ref .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .adt i1 a1 => fun
      | .adt i2 a2 => if beqNat i1 i2 then beqGenericArgs a1 a2 else false
      | .prim .. | .ref .. | .rawPtr .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .tvar i1 => fun
      | .tvar i2 => beqNat i1 i2
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .proj s1 tr1 ta1 as1 ga1 => fun
      | .proj s2 tr2 ta2 as2 ga2 =>
        if beqNat tr1 tr2 then
          if beqNat as1 as2 then
            if beqTy s1 s2 then
              if beqGenericArgs ta1 ta2 then beqGenericArgs ga1 ga2 else false
            else false
          else false
        else false
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .dynTrait p1 l1 => fun
      | .dynTrait p2 l2 => if beqLt l1 l2 then beqPolyTraitRef p1 p2 else false
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .fnPtr b1 ps1 r1 => fun
      | .fnPtr b2 ps2 r2 =>
        if beqBinder b1 b2 then
          if beqTys ps1 ps2 then beqTy r1 r2 else false
        else false
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .opaqueRef .. | .closureRef .. => false
    | .opaqueRef i1 a1 => fun
      | .opaqueRef i2 a2 => if beqNat i1 i2 then beqGenericArgs a1 a2 else false
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .closureRef .. => false
    | .closureRef i1 a1 => fun
      | .closureRef i2 a2 => if beqNat i1 i2 then beqGenericArgs a1 a2 else false
      | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. => false

  def beqTys : List Ty -> List Ty -> Bool
    | [] => fun | [] => true | _ :: _ => false
    | a :: as_ => fun | b :: bs => if beqTy a b then beqTys as_ bs else false | [] => false

  def beqPred : Pred -> Pred -> Bool
    | .outlivesLt a1 b1 => fun
      | .outlivesLt a2 b2 => if beqLt a1 a2 then beqLt b1 b2 else false
      | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .forAll .. | .impossible => false
    | .outlivesTy t1 l1 => fun
      | .outlivesTy t2 l2 => if beqLt l1 l2 then beqTy t1 t2 else false
      | .outlivesLt .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .forAll .. | .impossible => false
    | .traitBound s1 p1 => fun
      | .traitBound s2 p2 => if beqTy s1 s2 then beqPolyTraitRef p1 p2 else false
      | .outlivesLt .. | .outlivesTy .. | .projEq .. | .wf .. | .sized .. | .forAll .. | .impossible => false
    | .projEq s1 tr1 ta1 as1 ga1 r1 => fun
      | .projEq s2 tr2 ta2 as2 ga2 r2 =>
        if beqNat tr1 tr2 then
          if beqNat as1 as2 then
            if beqTy s1 s2 then
              if beqTy r1 r2 then
                if beqGenericArgs ta1 ta2 then beqGenericArgs ga1 ga2 else false
              else false
            else false
          else false
        else false
      | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .wf .. | .sized .. | .forAll .. | .impossible => false
    | .wf t1 => fun
      | .wf t2 => beqTy t1 t2
      | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .sized .. | .forAll .. | .impossible => false
    | .sized t1 => fun
      | .sized t2 => beqTy t1 t2
      | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .forAll .. | .impossible => false
    | .forAll b1 p1 => fun
      | .forAll b2 p2 => if beqBinder b1 b2 then beqPred p1 p2 else false
      | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .impossible => false
    | .impossible => fun
      | .impossible => true
      | .outlivesLt .. | .outlivesTy .. | .traitBound .. | .projEq .. | .wf .. | .sized .. | .forAll .. => false

  def beqPreds : List Pred -> List Pred -> Bool
    | [] => fun | [] => true | _ :: _ => false
    | a :: as_ => fun | b :: bs => if beqPred a b then beqPreds as_ bs else false | [] => false
end

instance : BEq GenericArg := { beq := beqGenericArg }
instance : BEq AssocBinding := { beq := beqAssocBinding }
instance : BEq Binder := { beq := beqBinder }
instance : BEq PolyTraitRef := { beq := beqPolyTraitRef }
instance : BEq Ty := { beq := beqTy }
instance : BEq Pred := { beq := beqPred }

/- Statements & Program Definitions -/

inductive Stmt where
  | letVar (dst : LocalId) (ty : Ty) (src : Option LocalId)
  | borrow (dst : LocalId) (m : Mut) (src : LocalId) (loc : LtId)
  | construct (dst : LocalId) (adt : AdtId) (args : List GenericArg)
              (fields : List (Prod FieldId LocalId))
  | readLocal (dst : LocalId) (src : LocalId) (field : Option FieldId)
  | projectField (dst : LocalId) (src : LocalId) (field : FieldId) (ty : Option Ty)
  | readConst (dst : LocalId) (cid : ConstId) (args : List GenericArg)
  | writeField (target : LocalId) (field : FieldId) (val : LocalId)
  | subCoerce (dst : LocalId) (src : LocalId) (targetTy : Ty)
  | castPtr (dst : LocalId) (src : LocalId) (targetTy : Ty)
  | call (dst : Option LocalId) (callee : FnId) (args : List GenericArg)
         (callArgs : List LocalId)
  | dynAnyDowncast (dst : LocalId) (src : LocalId) (targetTy : Ty)
  | dropLocal (src : LocalId)
  | ret (src : Option LocalId)
  deriving Repr, Inhabited

structure DropImpl where
  arityLt     : Nat
  arityTy     : Nat
  selfArgs    : List GenericArg
  clauses     : List Pred
  mayDangleLt : List Nat
  mayDangleTy : List Nat
  reqWf       : List Pred
  deriving Repr, Inhabited

structure AdtDef where
  arityLt : Nat
  arityTy : Nat
  clauses : List Pred
  fields  : List Ty
  phantom : List Ty
  dropOpt : Option DropImpl
  deriving Repr, Inhabited

structure AssocDef where
  arityLt    : Nat
  arityTy    : Nat
  itemBounds : List Pred
  gatClauses : List Pred
  deriving Repr, Inhabited

structure TraitDef where
  arityLt : Nat
  arityTy : Nat
  supers  : List PolyTraitRef
  clauses : List Pred
  assocs  : List AssocDef
  isAuto  : Bool := false
  deriving Repr, Inhabited

structure ImplAssocBind where
  assoc     : AssocId
  gatLt     : Nat
  gatTy     : Nat
  rhs       : Ty
  isDefault : Bool := false
  deriving Repr, Inhabited

structure ImplDef where
  isNeg     : Bool
  isDefault : Bool
  isMinSpec : Bool
  isBuiltin : Bool
  arityLt   : Nat
  arityTy   : Nat
  selfTy    : Ty
  traitId   : TraitId
  targs     : List GenericArg
  clauses   : List Pred
  abinds    : List ImplAssocBind
  deriving Repr, Inhabited

structure FnDef where
  arityLt : Nat
  arityTy : Nat
  clauses : List Pred
  params  : List Ty
  ret     : Ty
  body    : List Stmt
  deriving Repr, Inhabited

structure OpaqueDef where
  arityLt    : Nat
  arityTy    : Nat
  useLt      : List Nat
  useTy      : List Nat
  bounds     : List PolyTraitRef
  outlives   : List Lt
  definingFn : FnId
  hiddenTy   : Ty
  isInline   : Bool := false
  deriving Repr, Inhabited

structure ClosureDef where
  arityLt   : Nat
  arityTy   : Nat
  captures  : List Ty
  sigParams : List Ty
  sigRet    : Ty
  deriving Repr, Inhabited

structure ConstDef where
  arityLt : Nat
  arityTy : Nat
  clauses : List Pred
  ty      : Ty
  deriving Repr, Inhabited

structure ObEnv where
  arityLt     : Nat
  arityTy     : Nat
  assumptions : List Pred
  deriving Repr, Inhabited

inductive Obligation where
  | outlivesLt (env : ObEnv) (a b : Lt)
  | outlivesTy (env : ObEnv) (ty : Ty) (lt : Lt)
  | wf (env : ObEnv) (ty : Ty)
  | traitBound (env : ObEnv) (selfTy : Ty) (traitId : TraitId) (targs : List GenericArg)
  | normalize (env : ObEnv) (selfTy : Ty) (traitId : TraitId) (targs : List GenericArg)
              (assoc : AssocId) (gargs : List GenericArg) (expected : Option Ty)
  | selectImpl (env : ObEnv) (selfTy : Ty) (traitId : TraitId) (targs : List GenericArg)
  | subTy (env : ObEnv) (sub sup : Ty)
  | checkDrop (adt : AdtId)
  | checkCoherence (traitOpt : Option TraitId)
  | checkFn (fnId : FnId)
  deriving Repr, Inhabited

structure Prog where
  adts        : Array AdtDef
  traits      : Array TraitDef
  impls       : Array ImplDef
  fns         : Array FnDef
  opaques     : Array OpaqueDef
  closures    : Array ClosureDef
  consts      : Array ConstDef
  obligations : List Obligation := []
  deriving Repr, Inhabited

/- Typing contexts and flow-sensitive local states -/

structure Ctx where
  freeLts   : List LtId
  localLts  : List LtId
  dropLts   : List LtId
  freeTys   : List TyVarId
  frameTys  : List TyVarId
  rigidOpaq : Option OpaqId
  nextFresh : LtId
  deriving Repr, Inhabited

def Ctx.empty : Ctx :=
  { freeLts := []
    localLts := []
    dropLts := []
    freeTys := []
    frameTys := []
    rigidOpaq := none
    nextFresh := 0 }

def rangeList : Nat -> Nat -> List Nat
  | _, 0 => []
  | start, n + 1 => start :: rangeList (start + 1) n

def Ctx.ofArities (nLt nTy : Nat) (inFnFrame : Bool := false) : Ctx :=
  let lts := rangeList 0 nLt
  let tys := rangeList 0 nTy
  { freeLts := lts
    localLts := []
    dropLts := []
    freeTys := tys
    frameTys := if inFnFrame then tys else []
    rigidOpaq := none
    nextFresh := nLt }

def Ctx.openBinder (G : Ctx) (k : Nat) : Prod Ctx (List LtId) :=
  let fresh := rangeList G.nextFresh k
  ({ G with freeLts := G.freeLts ++ fresh, nextFresh := G.nextFresh + k }, fresh)

abbrev Delta := List Pred

inductive LocalState where
  | plain (ty : Ty)
  | adtState (id : AdtId) (args : List GenericArg) (slots : List (Prod FieldId LocalState))
  deriving Repr, Inhabited

def LocalState.outerTy : LocalState -> Ty
  | .plain ty => ty
  | .adtState id args _ => .adt id args

abbrev LocalEnv := List (Prod LocalId LocalState)

def LocalEnv.lookup : LocalEnv -> LocalId -> Option LocalState
  | [] => fun x => let _ := x; none
  | (k, v) :: rest => fun x => if beqNat k x then some v else LocalEnv.lookup rest x

def LocalEnv.insert (L : LocalEnv) (x : LocalId) (st : LocalState) : LocalEnv :=
  (x, st) :: L

def LocalEnv.remove : LocalEnv -> LocalId -> LocalEnv
  | [] => fun x => let _ := x; []
  | (k, v) :: rest => fun x => if beqNat k x then LocalEnv.remove rest x else (k, v) :: LocalEnv.remove rest x

end MiniRustTy
