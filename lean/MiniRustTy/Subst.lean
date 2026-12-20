/-
  MiniRustTy.Subst
  Lifetime erasure, locally-nameless binder opening, item substitution,
  equality soundness/reflexivity lemmas, and free/bound-var helpers.
  Pure core Lean v4.34.0 (pure ASCII, LF-only, zero sorry, zero Mathlib).
-/
import MiniRustTy.Syntax

namespace MiniRustTy

universe u

/- Basic zero-axiom helpers -/
def listGet {a : Type u} : List a -> Nat -> a -> a
  | [], _, d => d | x :: _, 0, _ => x | _ :: xs, n + 1, d => listGet xs n d

def memNat (x : Nat) : List Nat -> Bool
  | [] => false | y :: ys => match Nat.beq x y with | true => true | false => memNat x ys

def splitArgs : List GenericArg -> Prod (List Lt) (Prod (List Ty) (List ConstVal))
  | [] => ([], ([], []))
  | .lt l :: r => let s := splitArgs r; (l :: s.1, s.2)
  | .ty t :: r => let s := splitArgs r; (s.1, (t :: s.2.1, s.2.2))
  | .const c :: r => let s := splitArgs r; (s.1, (s.2.1, c :: s.2.2))

private def andB (a b : Bool) : Bool := match a with | true => b | false => false
private def primTag : Prim -> Nat | .i32 => 0 | .bool => 1 | .unit => 2 | .str => 3
private def mutTag : Mut -> Nat | .imm => 0 | .mut => 1
private def eqConstVal : ConstVal -> ConstVal -> Bool
  | .int (.ofNat x), .int (.ofNat y) => Nat.beq x y
  | .int (.negSucc x), .int (.negSucc y) => Nat.beq x y
  | .int (.ofNat _), .int (.negSucc _) | .int (.negSucc _), .int (.ofNat _)
  | .int _, .bool _ | .bool _, .int _
  | .bool true, .bool false | .bool false, .bool true => false
  | .bool true, .bool true | .bool false, .bool false => true

/- 1. Lifetime erasure (blueprint 2.3) -/
mutual
  inductive ErasedArg where | ty (t : ErasedTy) | const (c : ConstVal) deriving Repr
  inductive ErasedTy where
    | prim (p : Prim)
    | ref (m : Mut) (inner : ErasedTy)
    | rawPtr (m : Mut) (inner : ErasedTy)
    | adt (id : AdtId) (args : List ErasedArg)
    | tvar (id : TyVarId)
    | proj (selfTy : ErasedTy) (traitId : TraitId) (targs : List ErasedArg)
           (assoc : AssocId) (gargs : List ErasedArg)
    | dynTrait (traitId : TraitId) (targs : List ErasedArg)
               (abinds : List (Prod TraitId (Prod AssocId ErasedTy)))
    | fnPtr (params : List ErasedTy) (ret : ErasedTy)
    | opaqueRef (id : OpaqId) (args : List ErasedArg)
    | closureRef (id : ClosId) (args : List ErasedArg)
    deriving Repr
end

instance : Inhabited ErasedTy := { default := .prim .unit }
instance : Inhabited ErasedArg := { default := .ty (.prim .unit) }
abbrev ErasedAbind := Prod TraitId (Prod AssocId ErasedTy)

mutual
  def beqErasedArg : ErasedArg -> ErasedArg -> Bool
    | .ty a => fun | .ty b => beqErasedTy a b | .const _ => false
    | .const a => fun | .const b => eqConstVal a b | .ty _ => false
  def beqErasedArgs : List ErasedArg -> List ErasedArg -> Bool
    | [] => fun | [] => true | _ :: _ => false
    | a :: as_ => fun | b :: bs => andB (beqErasedArg a b) (beqErasedArgs as_ bs) | [] => false
  def beqErasedAbinds : List ErasedAbind -> List ErasedAbind -> Bool
    | [] => fun | [] => true | _ :: _ => false
    | (d1, (a1, t1)) :: r1 => fun
      | (d2, (a2, t2)) :: r2 => andB (Nat.beq d1 d2) (andB (Nat.beq a1 a2) (andB (beqErasedTy t1 t2) (beqErasedAbinds r1 r2)))
      | [] => false
  def beqErasedTy : ErasedTy -> ErasedTy -> Bool
    | .prim a => fun | .prim b => Nat.beq (primTag a) (primTag b) | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .ref m1 t1 => fun | .ref m2 t2 => andB (Nat.beq (mutTag m1) (mutTag m2)) (beqErasedTy t1 t2) | .prim .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .rawPtr m1 t1 => fun | .rawPtr m2 t2 => andB (Nat.beq (mutTag m1) (mutTag m2)) (beqErasedTy t1 t2) | .prim .. | .ref .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .adt i1 a1 => fun | .adt i2 a2 => andB (Nat.beq i1 i2) (beqErasedArgs a1 a2) | .prim .. | .ref .. | .rawPtr .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .tvar i1 => fun | .tvar i2 => Nat.beq i1 i2 | .prim .. | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .proj s1 tr1 ta1 as1 ga1 => fun | .proj s2 tr2 ta2 as2 ga2 => andB (Nat.beq tr1 tr2) (andB (Nat.beq as1 as2) (andB (beqErasedTy s1 s2) (andB (beqErasedArgs ta1 ta2) (beqErasedArgs ga1 ga2)))) | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .dynTrait tr1 ta1 ab1 => fun | .dynTrait tr2 ta2 ab2 => andB (Nat.beq tr1 tr2) (andB (beqErasedArgs ta1 ta2) (beqErasedAbinds ab1 ab2)) | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => false
    | .fnPtr ps1 r1 => fun | .fnPtr ps2 r2 => andB (beqErasedTys ps1 ps2) (beqErasedTy r1 r2) | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .opaqueRef .. | .closureRef .. => false
    | .opaqueRef i1 a1 => fun | .opaqueRef i2 a2 => andB (Nat.beq i1 i2) (beqErasedArgs a1 a2) | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .closureRef .. => false
    | .closureRef i1 a1 => fun | .closureRef i2 a2 => andB (Nat.beq i1 i2) (beqErasedArgs a1 a2) | .prim .. | .ref .. | .rawPtr .. | .adt .. | .tvar .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. => false
  def beqErasedTys : List ErasedTy -> List ErasedTy -> Bool
    | [] => fun | [] => true | _ :: _ => false
    | a :: as_ => fun | b :: bs => andB (beqErasedTy a b) (beqErasedTys as_ bs) | [] => false
end

instance : BEq ErasedArg := { beq := beqErasedArg }
instance : BEq ErasedTy := { beq := beqErasedTy }

mutual
  def eraseArgs : List GenericArg -> List ErasedArg
    | [] => [] | .lt _ :: r => eraseArgs r
    | .ty t :: r => .ty (eraseTy t) :: eraseArgs r | .const c :: r => .const c :: eraseArgs r
  def eraseABinds : List AssocBinding -> List ErasedAbind
    | [] => [] | .mk d a t :: r => (d, (a, eraseTy t)) :: eraseABinds r
  def eraseTy : Ty -> ErasedTy
    | .prim p => .prim p
    | .ref _ m t => .ref m (eraseTy t)
    | .rawPtr m t => .rawPtr m (eraseTy t)
    | .adt id as_ => .adt id (eraseArgs as_)
    | .tvar id => .tvar id
    | .proj s tr ta a ga => .proj (eraseTy s) tr (eraseArgs ta) a (eraseArgs ga)
    | .dynTrait (.mk _ tr ta abs) _ => .dynTrait tr (eraseArgs ta) (eraseABinds abs)
    | .fnPtr _ ps r => .fnPtr (eraseTys ps) (eraseTy r)
    | .opaqueRef id as_ => .opaqueRef id (eraseArgs as_)
    | .closureRef id as_ => .closureRef id (eraseArgs as_)
  def eraseTys : List Ty -> List ErasedTy
    | [] => [] | t :: ts => eraseTy t :: eraseTys ts
end

def eraseArg : GenericArg -> Option ErasedArg
  | .lt _ => none | .ty t => some (.ty (eraseTy t)) | .const c => some (.const c)

/- 2 & 3. Locally-nameless opening and substitution (shared structural traversal) -/
def openLtAtLt (k : Nat) (us : List Lt) : Lt -> Lt
  | .static => .static | .fnBody => .fnBody | .fvar i => .fvar i
  | .bvar idx => match Nat.blt idx k with | true => .bvar idx | false => listGet us (Nat.sub idx k) (.bvar idx)

def substFvarLt (f : LtId -> Lt) : Lt -> Lt
  | .static => .static | .fnBody => .fnBody | .fvar i => f i | .bvar i => .bvar i

private def constZero (_ _ : Nat) : Nat := 0
private def ltLookup (lts : List Lt) (i : LtId) : Lt := listGet lts i (.fvar i)
private def tyLookup (tys : List Ty) (i : TyVarId) : Ty := listGet tys i (.tvar i)

section
variable (step : Nat -> Nat -> Nat) (fl : Nat -> Lt -> Lt) (ft : TyVarId -> Ty)
mutual
  def mapAstArg : GenericArg -> Nat -> GenericArg
    | .lt l, k => .lt (fl k l) | .ty t, k => .ty (mapAstTy t k) | .const c, _ => .const c
  def mapAstArgs : List GenericArg -> Nat -> List GenericArg
    | [], _ => [] | a :: r, k => mapAstArg a k :: mapAstArgs r k
  def mapAstABind : AssocBinding -> Nat -> AssocBinding
    | .mk d a t, k => .mk d a (mapAstTy t k)
  def mapAstABinds : List AssocBinding -> Nat -> List AssocBinding
    | [], _ => [] | a :: r, k => mapAstABind a k :: mapAstABinds r k
  def mapAstBinder : Binder -> Nat -> Binder
    | .mk a gs, k => .mk a (mapAstPreds gs (step k a))
  def mapAstPTR : PolyTraitRef -> Nat -> PolyTraitRef
    | .mk b tr as_ abs, k => let k' := step k b.arity; .mk (mapAstBinder b k) tr (mapAstArgs as_ k') (mapAstABinds abs k')
  def mapAstTy : Ty -> Nat -> Ty
    | .prim p, _ => .prim p | .ref l m t, k => .ref (fl k l) m (mapAstTy t k)
    | .rawPtr m t, k => .rawPtr m (mapAstTy t k) | .adt id as_, k => .adt id (mapAstArgs as_ k)
    | .tvar id, _ => ft id
    | .proj s tr ta a ga, k => .proj (mapAstTy s k) tr (mapAstArgs ta k) a (mapAstArgs ga k)
    | .dynTrait p l, k => .dynTrait (mapAstPTR p k) (fl k l)
    | .fnPtr b ps r, k => let k' := step k b.arity; .fnPtr (mapAstBinder b k) (mapAstTys ps k') (mapAstTy r k')
    | .opaqueRef id as_, k => .opaqueRef id (mapAstArgs as_ k)
    | .closureRef id as_, k => .closureRef id (mapAstArgs as_ k)
  def mapAstTys : List Ty -> Nat -> List Ty
    | [], _ => [] | t :: r, k => mapAstTy t k :: mapAstTys r k
  def mapAstPred : Pred -> Nat -> Pred
    | .outlivesLt a b, k => .outlivesLt (fl k a) (fl k b)
    | .outlivesTy t l, k => .outlivesTy (mapAstTy t k) (fl k l)
    | .traitBound s p, k => .traitBound (mapAstTy s k) (mapAstPTR p k)
    | .projEq s tr ta a ga r, k => .projEq (mapAstTy s k) tr (mapAstArgs ta k) a (mapAstArgs ga k) (mapAstTy r k)
    | .wf t, k => .wf (mapAstTy t k) | .sized t, k => .sized (mapAstTy t k)
    | .forAll b p, k => .forAll (mapAstBinder b k) (mapAstPred p (step k b.arity))
    | .impossible, _ => .impossible
  def mapAstPreds : List Pred -> Nat -> List Pred
    | [], _ => [] | p :: r, k => mapAstPred p k :: mapAstPreds r k
end
end

def openLtAtArg (k : Nat) (us : List Lt) (x : GenericArg) := mapAstArg Nat.add (fun d => openLtAtLt d us) .tvar x k
def openLtAtArgs (k : Nat) (us : List Lt) (x : List GenericArg) := mapAstArgs Nat.add (fun d => openLtAtLt d us) .tvar x k
def openLtAtABind (k : Nat) (us : List Lt) (x : AssocBinding) := mapAstABind Nat.add (fun d => openLtAtLt d us) .tvar x k
def openLtAtABinds (k : Nat) (us : List Lt) (x : List AssocBinding) := mapAstABinds Nat.add (fun d => openLtAtLt d us) .tvar x k
def openLtAtBinder (k : Nat) (us : List Lt) (x : Binder) := mapAstBinder Nat.add (fun d => openLtAtLt d us) .tvar x k
def openLtAtPTR (k : Nat) (us : List Lt) (x : PolyTraitRef) := mapAstPTR Nat.add (fun d => openLtAtLt d us) .tvar x k
def openLtAtTy (k : Nat) (us : List Lt) (x : Ty) := mapAstTy Nat.add (fun d => openLtAtLt d us) .tvar x k
def openLtAtTys (k : Nat) (us : List Lt) (x : List Ty) := mapAstTys Nat.add (fun d => openLtAtLt d us) .tvar x k
def openLtAtPred (k : Nat) (us : List Lt) (x : Pred) := mapAstPred Nat.add (fun d => openLtAtLt d us) .tvar x k
def openLtAtPreds (k : Nat) (us : List Lt) (x : List Pred) := mapAstPreds Nat.add (fun d => openLtAtLt d us) .tvar x k

def openLtLt (us : List Lt) := openLtAtLt 0 us
def openLtArgs (us : List Lt) := openLtAtArgs 0 us
def openLtABinds (us : List Lt) := openLtAtABinds 0 us
def openLtPTR (us : List Lt) := openLtAtPTR 0 us
def openLtTy (us : List Lt) := openLtAtTy 0 us
def openLtTys (us : List Lt) := openLtAtTys 0 us
def openLtPred (us : List Lt) := openLtAtPred 0 us
def openLtPreds (us : List Lt) := openLtAtPreds 0 us

def substFvarLtLt (f : LtId -> Lt) := substFvarLt f
def substFvarLtArg (f : LtId -> Lt) (x : GenericArg) := mapAstArg constZero (fun _ => substFvarLt f) .tvar x 0
def substFvarLtArgs (f : LtId -> Lt) (x : List GenericArg) := mapAstArgs constZero (fun _ => substFvarLt f) .tvar x 0
def substFvarLtABind (f : LtId -> Lt) (x : AssocBinding) := mapAstABind constZero (fun _ => substFvarLt f) .tvar x 0
def substFvarLtABinds (f : LtId -> Lt) (x : List AssocBinding) := mapAstABinds constZero (fun _ => substFvarLt f) .tvar x 0
def substFvarLtBinder (f : LtId -> Lt) (x : Binder) := mapAstBinder constZero (fun _ => substFvarLt f) .tvar x 0
def substFvarLtPTR (f : LtId -> Lt) (x : PolyTraitRef) := mapAstPTR constZero (fun _ => substFvarLt f) .tvar x 0
def substFvarLtTy (f : LtId -> Lt) (x : Ty) := mapAstTy constZero (fun _ => substFvarLt f) .tvar x 0
def substFvarLtTys (f : LtId -> Lt) (x : List Ty) := mapAstTys constZero (fun _ => substFvarLt f) .tvar x 0
def substFvarLtPred (f : LtId -> Lt) (x : Pred) := mapAstPred constZero (fun _ => substFvarLt f) .tvar x 0
def substFvarLtPreds (f : LtId -> Lt) (x : List Pred) := mapAstPreds constZero (fun _ => substFvarLt f) .tvar x 0

def substItemLt (lts : List Lt) := substFvarLt (ltLookup lts)
def substItemArg (lts : List Lt) (tys : List Ty) (x : GenericArg) := mapAstArg constZero (fun _ => substFvarLt (ltLookup lts)) (tyLookup tys) x 0
def substItemArgs (lts : List Lt) (tys : List Ty) (x : List GenericArg) := mapAstArgs constZero (fun _ => substFvarLt (ltLookup lts)) (tyLookup tys) x 0
def substItemABind (lts : List Lt) (tys : List Ty) (x : AssocBinding) := mapAstABind constZero (fun _ => substFvarLt (ltLookup lts)) (tyLookup tys) x 0
def substItemABinds (lts : List Lt) (tys : List Ty) (x : List AssocBinding) := mapAstABinds constZero (fun _ => substFvarLt (ltLookup lts)) (tyLookup tys) x 0
def substItemBinder (lts : List Lt) (tys : List Ty) (x : Binder) := mapAstBinder constZero (fun _ => substFvarLt (ltLookup lts)) (tyLookup tys) x 0
def substItemPTR (lts : List Lt) (tys : List Ty) (x : PolyTraitRef) := mapAstPTR constZero (fun _ => substFvarLt (ltLookup lts)) (tyLookup tys) x 0
def substItemTy (lts : List Lt) (tys : List Ty) (x : Ty) := mapAstTy constZero (fun _ => substFvarLt (ltLookup lts)) (tyLookup tys) x 0
def substItemTys (lts : List Lt) (tys : List Ty) (x : List Ty) := mapAstTys constZero (fun _ => substFvarLt (ltLookup lts)) (tyLookup tys) x 0
def substItemPred (lts : List Lt) (tys : List Ty) (x : Pred) := mapAstPred constZero (fun _ => substFvarLt (ltLookup lts)) (tyLookup tys) x 0
def substItemPreds (lts : List Lt) (tys : List Ty) (x : List Pred) := mapAstPreds constZero (fun _ => substFvarLt (ltLookup lts)) (tyLookup tys) x 0

/- 4. Erasure invariance and BEq lemmas -/
private theorem cong2 {f : a -> b -> c} (h1 : x1 = y1) (h2 : x2 = y2) : f x1 x2 = f y1 y2 := by cases h1; cases h2; rfl
private theorem cong3 {f : a -> b -> c -> d} (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) : f x1 x2 x3 = f y1 y2 y3 := by cases h1; cases h2; cases h3; rfl
private theorem cong4 {f : a -> b -> c -> d -> e} (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) (h4 : x4 = y4) : f x1 x2 x3 x4 = f y1 y2 y3 y4 := by cases h1; cases h2; cases h3; cases h4; rfl
private theorem cong5 {f : a -> b -> c -> d -> e -> g} (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) (h4 : x4 = y4) (h5 : x5 = y5) : f x1 x2 x3 x4 x5 = f y1 y2 y3 y4 y5 := by cases h1; cases h2; cases h3; cases h4; cases h5; rfl
private theorem cong6 {f : a -> b -> c -> d -> e -> g -> j} (h1 : x1 = y1) (h2 : x2 = y2) (h3 : x3 = y3) (h4 : x4 = y4) (h5 : x5 = y5) (h6 : x6 = y6) : f x1 x2 x3 x4 x5 x6 = f y1 y2 y3 y4 y5 y6 := by cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

section
variable (step : Nat -> Nat -> Nat) (fl : Nat -> Lt -> Lt) (ft : TyVarId -> Ty)
mutual
  theorem eraseArgs_mapAst (hft : forall i, eraseTy (ft i) = .tvar i) : forall xs k, eraseArgs (mapAstArgs step fl ft xs k) = eraseArgs xs
    | [], _ => rfl | .lt _ :: r, k => eraseArgs_mapAst hft r k
    | .ty t :: r, k => cong2 (f := fun x y => ErasedArg.ty x :: y) (eraseTy_mapAst hft t k) (eraseArgs_mapAst hft r k)
    | .const c :: r, k => congrArg (fun tl => ErasedArg.const c :: tl) (eraseArgs_mapAst hft r k)
  theorem eraseABinds_mapAst (hft : forall i, eraseTy (ft i) = .tvar i) : forall xs k, eraseABinds (mapAstABinds step fl ft xs k) = eraseABinds xs
    | [], _ => rfl | .mk d a t :: r, k => cong2 (f := fun x y => (d, (a, x)) :: y) (eraseTy_mapAst hft t k) (eraseABinds_mapAst hft r k)
  theorem eraseTy_mapAst (hft : forall i, eraseTy (ft i) = .tvar i) : forall t k, eraseTy (mapAstTy step fl ft t k) = eraseTy t
    | .prim _, _ => rfl | .tvar i, _ => hft i
    | .ref _ m t, k => congrArg (ErasedTy.ref m) (eraseTy_mapAst hft t k)
    | .rawPtr m t, k => congrArg (ErasedTy.rawPtr m) (eraseTy_mapAst hft t k)
    | .adt id xs, k => congrArg (ErasedTy.adt id) (eraseArgs_mapAst hft xs k)
    | .proj s tr ta a ga, k => cong3 (f := fun x y z => ErasedTy.proj x tr y a z) (eraseTy_mapAst hft s k) (eraseArgs_mapAst hft ta k) (eraseArgs_mapAst hft ga k)
    | .dynTrait (.mk b tr ta abs) _, k => cong2 (f := ErasedTy.dynTrait tr) (eraseArgs_mapAst hft ta (step k b.arity)) (eraseABinds_mapAst hft abs (step k b.arity))
    | .fnPtr b ps r, k => cong2 (f := ErasedTy.fnPtr) (eraseTys_mapAst hft ps (step k b.arity)) (eraseTy_mapAst hft r (step k b.arity))
    | .opaqueRef id xs, k => congrArg (ErasedTy.opaqueRef id) (eraseArgs_mapAst hft xs k)
    | .closureRef id xs, k => congrArg (ErasedTy.closureRef id) (eraseArgs_mapAst hft xs k)
  theorem eraseTys_mapAst (hft : forall i, eraseTy (ft i) = .tvar i) : forall ts k, eraseTys (mapAstTys step fl ft ts k) = eraseTys ts
    | [], _ => rfl | t :: r, k => cong2 (f := List.cons) (eraseTy_mapAst hft t k) (eraseTys_mapAst hft r k)
end
end

theorem eraseTy_openLtAt (k : Nat) (us : List Lt) (t : Ty) : eraseTy (openLtAtTy k us t) = eraseTy t :=
  eraseTy_mapAst Nat.add (fun d => openLtAtLt d us) .tvar (fun _ => rfl) t k
theorem eraseTy_substFvarLt (f : LtId -> Lt) (t : Ty) : eraseTy (substFvarLtTy f t) = eraseTy t :=
  eraseTy_mapAst constZero (fun _ => substFvarLt f) .tvar (fun _ => rfl) t 0
theorem eraseTy_substItem_nil (lts : List Lt) (t : Ty) : eraseTy (substItemTy lts [] t) = eraseTy t :=
  eraseTy_mapAst constZero _ _ (fun _ => rfl) t 0

private theorem if_split {b c : Bool} {P : Prop} (h : (if b then c else false) = true) (k : b = true -> c = true -> P) : P :=
  match b, h with | true, hc => k rfl hc
private theorem if_true_of {b c : Bool} (hb : b = true) (hc : c = true) : (if b then c else false) = true :=
  match b, hb with | true, _ => hc
private theorem andB_split {b c : Bool} {P : Prop} (h : andB b c = true) (k : b = true -> c = true -> P) : P :=
  match b, h with | true, hc => k rfl hc

theorem beqNat_eq : forall a b, beqNat a b = true -> a = b
  | 0, 0, _ => rfl | a + 1, b + 1, h => congrArg Nat.succ (beqNat_eq a b h) | 0, _ + 1, h | _ + 1, 0, h => nomatch h
theorem beqLt_eq (a b : Lt) (h : beqLt a b = true) : a = b := by
  cases a <;> cases b <;> simp only [beqLt, Bool.false_eq_true] at h <;> first | rfl | exact congrArg _ (beqNat_eq _ _ h)
theorem beqPrim_eq (a b : Prim) (h : beqPrim a b = true) : a = b := by
  cases a <;> cases b <;> simp only [beqPrim, Bool.false_eq_true] at h; all_goals rfl
theorem beqMut_eq (a b : Mut) (h : beqMut a b = true) : a = b := by
  cases a <;> cases b <;> simp only [beqMut, Bool.false_eq_true] at h; all_goals rfl
theorem beqConstVal_eq (a b : ConstVal) (h : beqConstVal a b = true) : a = b := by
  cases a <;> cases b <;> simp only [beqConstVal, Bool.false_eq_true] at h
  . rename_i x y; cases x <;> cases y <;> simp only [Bool.false_eq_true] at h
    exact congrArg (fun n => ConstVal.int (Int.ofNat n)) (beqNat_eq _ _ h)
    exact congrArg (fun n => ConstVal.int (Int.negSucc n)) (beqNat_eq _ _ h)
  . rename_i x y; cases x <;> cases y <;> first | rfl | exact nomatch h
private theorem eqConstVal_eq (a b : ConstVal) (h : eqConstVal a b = true) : a = b := by
  cases a <;> cases b <;> simp only [eqConstVal, Bool.false_eq_true] at h
  . rename_i x y; cases x <;> cases y <;> simp only [Bool.false_eq_true] at h
    exact congrArg (fun n => ConstVal.int (Int.ofNat n)) (Nat.eq_of_beq_eq_true h)
    exact congrArg (fun n => ConstVal.int (Int.negSucc n)) (Nat.eq_of_beq_eq_true h)
  . rename_i x y; cases x <;> cases y <;> first | rfl | exact nomatch h
private theorem primTag_eq (a b : Prim) (h : Nat.beq (primTag a) (primTag b) = true) : a = b := by
  cases a <;> cases b <;> simp only [primTag] at h <;> first | rfl | exact nomatch h
private theorem mutTag_eq (a b : Mut) (h : Nat.beq (mutTag a) (mutTag b) = true) : a = b := by
  cases a <;> cases b <;> simp only [mutTag] at h <;> first | rfl | exact nomatch h

mutual
  theorem beqGenericArg_eq (a b : GenericArg) (h : beqGenericArg a b = true) : a = b := by
    cases a <;> cases b <;> simp only [beqGenericArg, Bool.false_eq_true] at h
    exact congrArg GenericArg.lt (beqLt_eq _ _ h); exact congrArg GenericArg.ty (beqTy_eq _ _ h); exact congrArg GenericArg.const (beqConstVal_eq _ _ h)
  theorem beqArgs_eq (a b : List GenericArg) (h : beqGenericArgs a b = true) : a = b := by
    cases a <;> cases b <;> simp only [beqGenericArgs, Bool.false_eq_true] at h
    exact rfl; exact if_split h fun h1 h2 => cong2 (f := List.cons) (beqGenericArg_eq _ _ h1) (beqArgs_eq _ _ h2)
  theorem beqABind_eq (a b : AssocBinding) (h : beqAssocBinding a b = true) : a = b := by
    cases a; cases b; simp only [beqAssocBinding] at h; exact if_split h fun h1 h => if_split h fun h2 h3 => cong3 (f := AssocBinding.mk) (beqNat_eq _ _ h1) (beqNat_eq _ _ h2) (beqTy_eq _ _ h3)
  theorem beqABinds_eq (a b : List AssocBinding) (h : beqAssocBindings a b = true) : a = b := by
    cases a <;> cases b <;> simp only [beqAssocBindings, Bool.false_eq_true] at h
    exact rfl; exact if_split h fun h1 h2 => cong2 (f := List.cons) (beqABind_eq _ _ h1) (beqABinds_eq _ _ h2)
  theorem beqBinder_eq (a b : Binder) (h : beqBinder a b = true) : a = b := by
    cases a; cases b; simp only [beqBinder] at h; exact if_split h fun h1 h2 => cong2 (f := Binder.mk) (beqNat_eq _ _ h1) (beqPreds_eq _ _ h2)
  theorem beqPTR_eq (a b : PolyTraitRef) (h : beqPolyTraitRef a b = true) : a = b := by
    cases a; cases b; simp only [beqPolyTraitRef] at h; exact if_split h fun h1 h => if_split h fun h2 h => if_split h fun h3 h4 => cong4 (f := PolyTraitRef.mk) (beqBinder_eq _ _ h2) (beqNat_eq _ _ h1) (beqArgs_eq _ _ h3) (beqABinds_eq _ _ h4)
  theorem beqTy_eq (a b : Ty) (h : beqTy a b = true) : a = b := by
    cases a <;> cases b <;> simp only [beqTy, Bool.false_eq_true] at h
    . exact congrArg Ty.prim (beqPrim_eq _ _ h)
    . exact if_split h fun h1 h => if_split h fun h2 h3 => cong3 (f := Ty.ref) (beqLt_eq _ _ h1) (beqMut_eq _ _ h2) (beqTy_eq _ _ h3)
    . exact if_split h fun h1 h2 => cong2 (f := Ty.rawPtr) (beqMut_eq _ _ h1) (beqTy_eq _ _ h2)
    . exact if_split h fun h1 h2 => cong2 (f := Ty.adt) (beqNat_eq _ _ h1) (beqArgs_eq _ _ h2)
    . exact congrArg Ty.tvar (beqNat_eq _ _ h)
    . exact if_split h fun h1 h => if_split h fun h2 h => if_split h fun h3 h => if_split h fun h4 h5 => cong5 (f := Ty.proj) (beqTy_eq _ _ h3) (beqNat_eq _ _ h1) (beqArgs_eq _ _ h4) (beqNat_eq _ _ h2) (beqArgs_eq _ _ h5)
    . exact if_split h fun h1 h2 => cong2 (f := Ty.dynTrait) (beqPTR_eq _ _ h2) (beqLt_eq _ _ h1)
    . exact if_split h fun h1 h => if_split h fun h2 h3 => cong3 (f := Ty.fnPtr) (beqBinder_eq _ _ h1) (beqTys_eq _ _ h2) (beqTy_eq _ _ h3)
    . exact if_split h fun h1 h2 => cong2 (f := Ty.opaqueRef) (beqNat_eq _ _ h1) (beqArgs_eq _ _ h2)
    . exact if_split h fun h1 h2 => cong2 (f := Ty.closureRef) (beqNat_eq _ _ h1) (beqArgs_eq _ _ h2)
  theorem beqTys_eq (a b : List Ty) (h : beqTys a b = true) : a = b := by
    cases a <;> cases b <;> simp only [beqTys, Bool.false_eq_true] at h
    exact rfl; exact if_split h fun h1 h2 => cong2 (f := List.cons) (beqTy_eq _ _ h1) (beqTys_eq _ _ h2)
  theorem beqPred_eq (a b : Pred) (h : beqPred a b = true) : a = b := by
    cases a <;> cases b <;> simp only [beqPred, Bool.false_eq_true] at h
    . exact if_split h fun h1 h2 => cong2 (f := Pred.outlivesLt) (beqLt_eq _ _ h1) (beqLt_eq _ _ h2)
    . exact if_split h fun h1 h2 => cong2 (f := Pred.outlivesTy) (beqTy_eq _ _ h2) (beqLt_eq _ _ h1)
    . exact if_split h fun h1 h2 => cong2 (f := Pred.traitBound) (beqTy_eq _ _ h1) (beqPTR_eq _ _ h2)
    . exact if_split h fun h1 h => if_split h fun h2 h => if_split h fun h3 h => if_split h fun h4 h => if_split h fun h5 h6 => cong6 (f := Pred.projEq) (beqTy_eq _ _ h3) (beqNat_eq _ _ h1) (beqArgs_eq _ _ h5) (beqNat_eq _ _ h2) (beqArgs_eq _ _ h6) (beqTy_eq _ _ h4)
    . exact congrArg Pred.wf (beqTy_eq _ _ h)
    . exact congrArg Pred.sized (beqTy_eq _ _ h)
    . exact if_split h fun h1 h2 => cong2 (f := Pred.forAll) (beqBinder_eq _ _ h1) (beqPred_eq _ _ h2)
    . rfl
  theorem beqPreds_eq (a b : List Pred) (h : beqPreds a b = true) : a = b := by
    cases a <;> cases b <;> simp only [beqPreds, Bool.false_eq_true] at h
    exact rfl; exact if_split h fun h1 h2 => cong2 (f := List.cons) (beqPred_eq _ _ h1) (beqPreds_eq _ _ h2)
end

mutual
  theorem beqErasedArg_eq (a b : ErasedArg) (h : beqErasedArg a b = true) : a = b := by
    cases a <;> cases b <;> simp only [beqErasedArg, Bool.false_eq_true] at h
    exact congrArg ErasedArg.ty (beqErasedTy_eq _ _ h); exact congrArg ErasedArg.const (eqConstVal_eq _ _ h)
  theorem beqErasedArgs_eq : forall a b, beqErasedArgs a b = true -> a = b
    | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => nomatch h
    | a :: as_, b :: bs, h => andB_split h fun h1 h2 => cong2 (f := List.cons) (beqErasedArg_eq a b h1) (beqErasedArgs_eq as_ bs h2)
  theorem beqErasedAbinds_eq : forall a b, beqErasedAbinds a b = true -> a = b
    | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => nomatch h
    | (d1, (a1, t1)) :: r1, (d2, (a2, t2)) :: r2, h =>
      andB_split h fun h1 h => andB_split h fun h2 h => andB_split h fun h3 h4 =>
        cong4 (f := fun d a t r => (d, (a, t)) :: r) (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2) (beqErasedTy_eq t1 t2 h3) (beqErasedAbinds_eq r1 r2 h4)
  theorem beqErasedTy_eq (a b : ErasedTy) (h : beqErasedTy a b = true) : a = b := by
    cases a <;> cases b <;> simp only [beqErasedTy, Bool.false_eq_true] at h
    . exact congrArg ErasedTy.prim (primTag_eq _ _ h)
    . exact andB_split h fun h1 h2 => cong2 (f := ErasedTy.ref) (mutTag_eq _ _ h1) (beqErasedTy_eq _ _ h2)
    . exact andB_split h fun h1 h2 => cong2 (f := ErasedTy.rawPtr) (mutTag_eq _ _ h1) (beqErasedTy_eq _ _ h2)
    . exact andB_split h fun h1 h2 => cong2 (f := ErasedTy.adt) (Nat.eq_of_beq_eq_true h1) (beqErasedArgs_eq _ _ h2)
    . exact congrArg ErasedTy.tvar (Nat.eq_of_beq_eq_true h)
    . exact andB_split h fun h1 h => andB_split h fun h2 h => andB_split h fun h3 h => andB_split h fun h4 h5 => cong5 (f := ErasedTy.proj) (beqErasedTy_eq _ _ h3) (Nat.eq_of_beq_eq_true h1) (beqErasedArgs_eq _ _ h4) (Nat.eq_of_beq_eq_true h2) (beqErasedArgs_eq _ _ h5)
    . exact andB_split h fun h1 h => andB_split h fun h2 h3 => cong3 (f := ErasedTy.dynTrait) (Nat.eq_of_beq_eq_true h1) (beqErasedArgs_eq _ _ h2) (beqErasedAbinds_eq _ _ h3)
    . exact andB_split h fun h1 h2 => cong2 (f := ErasedTy.fnPtr) (beqErasedTys_eq _ _ h1) (beqErasedTy_eq _ _ h2)
    . exact andB_split h fun h1 h2 => cong2 (f := ErasedTy.opaqueRef) (Nat.eq_of_beq_eq_true h1) (beqErasedArgs_eq _ _ h2)
    . exact andB_split h fun h1 h2 => cong2 (f := ErasedTy.closureRef) (Nat.eq_of_beq_eq_true h1) (beqErasedArgs_eq _ _ h2)
  theorem beqErasedTys_eq : forall a b, beqErasedTys a b = true -> a = b
    | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => nomatch h
    | a :: as_, b :: bs, h => andB_split h fun h1 h2 => cong2 (f := List.cons) (beqErasedTy_eq a b h1) (beqErasedTys_eq as_ bs h2)
end

theorem beqNat_refl : forall a, beqNat a a = true | 0 => rfl | a + 1 => beqNat_refl a
private theorem beqLt_refl : forall a, beqLt a a = true | .static | .fnBody => rfl | .fvar a | .bvar a => beqNat_refl a
private theorem beqPrim_refl : forall a, beqPrim a a = true | .i32 | .bool | .unit | .str => rfl
private theorem beqMut_refl : forall a, beqMut a a = true | .imm | .mut => rfl
private theorem beqConstVal_refl : forall a, beqConstVal a a = true | .int (.ofNat x) | .int (.negSucc x) => beqNat_refl x | .bool true | .bool false => rfl

mutual
  private theorem beqArg_refl : forall a, beqGenericArg a a = true
    | .lt l => by simp only [beqGenericArg, beqLt_refl] | .ty t => by simp only [beqGenericArg, beqTy_refl] | .const c => by simp only [beqGenericArg, beqConstVal_refl]
  private theorem beqArgs_refl : forall xs, beqGenericArgs xs xs = true
    | [] => by simp only [beqGenericArgs] | a :: r => by simp only [beqGenericArgs, if_true_of (beqArg_refl a) (beqArgs_refl r)]
  private theorem beqABind_refl : forall a, beqAssocBinding a a = true
    | .mk d a t => by simp only [beqAssocBinding, if_true_of (beqNat_refl d) (if_true_of (beqNat_refl a) (beqTy_refl t))]
  private theorem beqABinds_refl : forall xs, beqAssocBindings xs xs = true
    | [] => by simp only [beqAssocBindings] | a :: r => by simp only [beqAssocBindings, if_true_of (beqABind_refl a) (beqABinds_refl r)]
  private theorem beqBinder_refl : forall b, beqBinder b b = true
    | .mk a gs => by simp only [beqBinder, if_true_of (beqNat_refl a) (beqPreds_refl gs)]
  private theorem beqPTR_refl : forall p, beqPolyTraitRef p p = true
    | .mk b t a ab => by simp only [beqPolyTraitRef, if_true_of (beqNat_refl t) (if_true_of (beqBinder_refl b) (if_true_of (beqArgs_refl a) (beqABinds_refl ab)))]
  theorem beqTy_refl : forall t, beqTy t t = true
    | .prim p => by simp only [beqTy, beqPrim_refl]
    | .ref l m t => by simp only [beqTy, if_true_of (beqLt_refl l) (if_true_of (beqMut_refl m) (beqTy_refl t))]
    | .rawPtr m t => by simp only [beqTy, if_true_of (beqMut_refl m) (beqTy_refl t)]
    | .adt i a => by simp only [beqTy, if_true_of (beqNat_refl i) (beqArgs_refl a)]
    | .tvar i => by simp only [beqTy, beqNat_refl]
    | .proj s tr ta as_ ga => by simp only [beqTy, if_true_of (beqNat_refl tr) (if_true_of (beqNat_refl as_) (if_true_of (beqTy_refl s) (if_true_of (beqArgs_refl ta) (beqArgs_refl ga))))]
    | .dynTrait p l => by simp only [beqTy, if_true_of (beqLt_refl l) (beqPTR_refl p)]
    | .fnPtr b ps r => by simp only [beqTy, if_true_of (beqBinder_refl b) (if_true_of (beqTys_refl ps) (beqTy_refl r))]
    | .opaqueRef i a => by simp only [beqTy, if_true_of (beqNat_refl i) (beqArgs_refl a)]
    | .closureRef i a => by simp only [beqTy, if_true_of (beqNat_refl i) (beqArgs_refl a)]
  private theorem beqTys_refl : forall ts, beqTys ts ts = true
    | [] => by simp only [beqTys] | t :: r => by simp only [beqTys, if_true_of (beqTy_refl t) (beqTys_refl r)]
  private theorem beqPred_refl : forall p, beqPred p p = true
    | .outlivesLt a b => by simp only [beqPred, if_true_of (beqLt_refl a) (beqLt_refl b)]
    | .outlivesTy t l => by simp only [beqPred, if_true_of (beqLt_refl l) (beqTy_refl t)]
    | .traitBound s p => by simp only [beqPred, if_true_of (beqTy_refl s) (beqPTR_refl p)]
    | .projEq s tr ta as_ ga r => by simp only [beqPred, if_true_of (beqNat_refl tr) (if_true_of (beqNat_refl as_) (if_true_of (beqTy_refl s) (if_true_of (beqTy_refl r) (if_true_of (beqArgs_refl ta) (beqArgs_refl ga)))))]
    | .wf t => by simp only [beqPred, beqTy_refl] | .sized t => by simp only [beqPred, beqTy_refl]
    | .forAll b p => by simp only [beqPred, if_true_of (beqBinder_refl b) (beqPred_refl p)]
    | .impossible => by simp only [beqPred]
  private theorem beqPreds_refl : forall ps, beqPreds ps ps = true
    | [] => by simp only [beqPreds] | p :: r => by simp only [beqPreds, if_true_of (beqPred_refl p) (beqPreds_refl r)]
end

/- 5. Free-variable and loose-bvar helpers -/
section
variable {m : Type u} (e : m) (c : m -> m -> m) (fl : Nat -> Lt -> m) (ft : TyVarId -> m)
mutual
  def foldAstArg : GenericArg -> Nat -> m | .lt l, k => fl k l | .ty t, k => foldAstTy t k | .const _, _ => e
  def foldAstArgs : List GenericArg -> Nat -> m | [], _ => e | a :: r, k => c (foldAstArg a k) (foldAstArgs r k)
  def foldAstABinds : List AssocBinding -> Nat -> m | [], _ => e | .mk _ _ t :: r, k => c (foldAstTy t k) (foldAstABinds r k)
  def foldAstBinder : Binder -> Nat -> m | .mk a gs, k => foldAstPreds gs (Nat.add k a)
  def foldAstPTR : PolyTraitRef -> Nat -> m
    | .mk b _ as_ abs, k => let k' := Nat.add k b.arity; c (foldAstBinder b k) (c (foldAstArgs as_ k') (foldAstABinds abs k'))
  def foldAstTy : Ty -> Nat -> m
    | .prim _, _ => e | .ref l _ t, k => c (fl k l) (foldAstTy t k) | .rawPtr _ t, k => foldAstTy t k
    | .adt _ as_, k => foldAstArgs as_ k | .tvar id, _ => ft id
    | .proj s _ ta _ ga, k => c (foldAstTy s k) (c (foldAstArgs ta k) (foldAstArgs ga k))
    | .dynTrait p l, k => c (foldAstPTR p k) (fl k l)
    | .fnPtr b ps r, k => let k' := Nat.add k b.arity; c (foldAstBinder b k) (c (foldAstTys ps k') (foldAstTy r k'))
    | .opaqueRef _ as_, k => foldAstArgs as_ k | .closureRef _ as_, k => foldAstArgs as_ k
  def foldAstTys : List Ty -> Nat -> m | [], _ => e | t :: r, k => c (foldAstTy t k) (foldAstTys r k)
  def foldAstPred : Pred -> Nat -> m
    | .outlivesLt a b, k => c (fl k a) (fl k b) | .outlivesTy t l, k => c (foldAstTy t k) (fl k l)
    | .traitBound s p, k => c (foldAstTy s k) (foldAstPTR p k)
    | .projEq s _ ta _ ga r, k => c (foldAstTy s k) (c (foldAstArgs ta k) (c (foldAstArgs ga k) (foldAstTy r k)))
    | .wf t, k => foldAstTy t k | .sized t, k => foldAstTy t k
    | .forAll b p, k => c (foldAstBinder b k) (foldAstPred p (Nat.add k b.arity)) | .impossible, _ => e
  def foldAstPreds : List Pred -> Nat -> m | [], _ => e | p :: r, k => c (foldAstPred p k) (foldAstPreds r k)
end
end

private def fvarOfLt (_ : Nat) : Lt -> List LtId | .static => [] | .fnBody => [] | .fvar i => [i] | .bvar _ => []
private def looseBvarOfLt (k : Nat) : Lt -> Bool | .static => false | .fnBody => false | .fvar _ => false | .bvar i => Bool.not (Nat.blt i k)

def collectFreeLtsTy (t : Ty) : List LtId := foldAstTy [] List.append fvarOfLt (fun _ => []) t 0
def collectFreeLtsPred (p : Pred) : List LtId := foldAstPred [] List.append fvarOfLt (fun _ => []) p 0
def collectFreeTysTy (t : Ty) : List TyVarId := foldAstTy [] List.append (fun _ _ => []) (fun i => [i]) t 0
def collectFreeTysPred (p : Pred) : List TyVarId := foldAstPred [] List.append (fun _ _ => []) (fun i => [i]) p 0
def mentionsBvarAtTy (k : Nat) (t : Ty) : Bool := foldAstTy false Bool.or looseBvarOfLt (fun _ => false) t k
def mentionsBvarAtPred (k : Nat) (p : Pred) : Bool := foldAstPred false Bool.or looseBvarOfLt (fun _ => false) p k
def mentionsBvarTy : Ty -> Bool := mentionsBvarAtTy 0
def mentionsBvarPred : Pred -> Bool := mentionsBvarAtPred 0
def mentionsTvarTy (t : Ty) : Bool := foldAstTy false Bool.or (fun _ _ => false) (fun _ => true) t 0
def mentionsTvarId (id : TyVarId) (t : Ty) : Bool := foldAstTy false Bool.or (fun _ _ => false) (Nat.beq id) t 0

/- 6. Zero-axiom erased equality reflexivity and associated-type projection replacement -/
private theorem eqConstVal_refl : forall c, eqConstVal c c = true
  | .int (.ofNat x) | .int (.negSucc x) => Nat.beq_refl x
  | .bool true | .bool false => rfl

mutual
  theorem beqErasedArg_refl : forall a, beqErasedArg a a = true
    | .ty t => beqErasedTy_refl t
    | .const c => eqConstVal_refl c
  theorem beqErasedArgs_refl : forall xs, beqErasedArgs xs xs = true
    | [] => rfl
    | a :: r => by dsimp only [beqErasedArgs]; rw [beqErasedArg_refl a, beqErasedArgs_refl r]; rfl
  theorem beqErasedAbinds_refl : forall xs, beqErasedAbinds xs xs = true
    | [] => rfl
    | (d, (a, t)) :: r => by dsimp only [beqErasedAbinds]; rw [Nat.beq_refl d, Nat.beq_refl a, beqErasedTy_refl t, beqErasedAbinds_refl r]; rfl
  theorem beqErasedTy_refl : forall t, beqErasedTy t t = true
    | .prim p => by cases p <;> rfl
    | .ref m t => by cases m <;> (dsimp only [beqErasedTy, mutTag]; rw [beqErasedTy_refl t]; rfl)
    | .rawPtr m t => by cases m <;> (dsimp only [beqErasedTy, mutTag]; rw [beqErasedTy_refl t]; rfl)
    | .adt i xs => by dsimp only [beqErasedTy]; rw [Nat.beq_refl i, beqErasedArgs_refl xs]; rfl
    | .tvar i => Nat.beq_refl i
    | .proj s tr ta a ga => by dsimp only [beqErasedTy]; rw [Nat.beq_refl tr, Nat.beq_refl a, beqErasedTy_refl s, beqErasedArgs_refl ta, beqErasedArgs_refl ga]; rfl
    | .dynTrait tr ta ab => by dsimp only [beqErasedTy]; rw [Nat.beq_refl tr, beqErasedArgs_refl ta, beqErasedAbinds_refl ab]; rfl
    | .fnPtr ps r => by dsimp only [beqErasedTy]; rw [beqErasedTys_refl ps, beqErasedTy_refl r]; rfl
    | .opaqueRef i xs => by dsimp only [beqErasedTy]; rw [Nat.beq_refl i, beqErasedArgs_refl xs]; rfl
    | .closureRef i xs => by dsimp only [beqErasedTy]; rw [Nat.beq_refl i, beqErasedArgs_refl xs]; rfl
  theorem beqErasedTys_refl : forall xs, beqErasedTys xs xs = true
    | [] => rfl
    | t :: r => by dsimp only [beqErasedTys]; rw [beqErasedTy_refl t, beqErasedTys_refl r]; rfl
end

section
variable (repS : Ty) (repTr : TraitId) (repTa : List GenericArg) (repAid : AssocId) (repRhs : Ty)
private def matchProjHead (s0 : Ty) (tr0 : TraitId) (ta0 : List GenericArg) (aid0 : AssocId) : Bool :=
  match Nat.beq tr0 repTr with
  | false => false
  | true =>
    match Nat.beq aid0 repAid with
    | false => false
    | true =>
      match beqTy s0 repS with
      | false => false
      | true => beqGenericArgs ta0 repTa

mutual
  def replaceProjArg : GenericArg -> GenericArg
    | .lt l => .lt l | .ty t => .ty (replaceProjTy t) | .const c => .const c
  def replaceProjArgs : List GenericArg -> List GenericArg
    | [] => [] | a :: r => replaceProjArg a :: replaceProjArgs r
  def replaceProjABinds : List AssocBinding -> List AssocBinding
    | [] => [] | .mk d a t :: r => .mk d a (replaceProjTy t) :: replaceProjABinds r
  def replaceProjBinder : Binder -> Binder
    | .mk k gs => .mk k (replaceProjPreds gs)
  def replaceProjPTR : PolyTraitRef -> PolyTraitRef
    | .mk b q a ab => .mk (replaceProjBinder b) q (replaceProjArgs a) (replaceProjABinds ab)
  def replaceProjTy : Ty -> Ty
    | .prim p => .prim p
    | .ref l m t => .ref l m (replaceProjTy t)
    | .rawPtr m t => .rawPtr m (replaceProjTy t)
    | .adt id xs => .adt id (replaceProjArgs xs)
    | .tvar i => .tvar i
    | .proj s0 tr0 ta0 aid0 ga0 =>
      match matchProjHead repS repTr repTa repAid s0 tr0 ta0 aid0 with
      | true => repRhs
      | false => .proj (replaceProjTy s0) tr0 (replaceProjArgs ta0) aid0 (replaceProjArgs ga0)
    | .dynTrait ptr l => .dynTrait (replaceProjPTR ptr) l
    | .fnPtr b ps r => .fnPtr (replaceProjBinder b) (replaceProjTys ps) (replaceProjTy r)
    | .opaqueRef id xs => .opaqueRef id (replaceProjArgs xs)
    | .closureRef id xs => .closureRef id (replaceProjArgs xs)
  def replaceProjTys : List Ty -> List Ty
    | [] => [] | t :: r => replaceProjTy t :: replaceProjTys r
  def replaceProjPred : Pred -> Pred
    | .outlivesLt a b => .outlivesLt a b
    | .outlivesTy t l => .outlivesTy (replaceProjTy t) l
    | .traitBound s0 p => .traitBound (replaceProjTy s0) (replaceProjPTR p)
    | .projEq s0 tr0 ta0 aid0 ga0 r => .projEq (replaceProjTy s0) tr0 (replaceProjArgs ta0) aid0 (replaceProjArgs ga0) (replaceProjTy r)
    | .wf t => .wf (replaceProjTy t)
    | .sized t => .sized (replaceProjTy t)
    | .forAll b q => .forAll (replaceProjBinder b) (replaceProjPred q)
    | .impossible => .impossible
  def replaceProjPreds : List Pred -> List Pred
    | [] => [] | q :: r => replaceProjPred q :: replaceProjPreds r
end
end

end MiniRustTy
