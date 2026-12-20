/-
  MiniRustTy.WallB.SubstLift
  Non-erased structural lifting helpers (`AlwaysApplicable`, `SkeletonCompat`,
  `substItem` composition, and `wbLiftFromSubst`) for MiniRustTy.WallB.SpecOrder.
  Imports ONLY WallB.ErasedMatch (zero Checker/Soundness imports).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallB.ErasedMatch

namespace MiniRustTy

/- 1. AlwaysApplicable, NoGuards, NoProj, and variable collectors (`[]` axioms) -/
def wbLtIsParam (nL : Nat) : Lt -> Bool
  | .fvar k => Nat.blt k nL | .static | .fnBody | .bvar _ => false

def wbLtAlwaysApp (nL d : Nat) : Lt -> Bool
  | .fvar k => Nat.blt k nL | .bvar j => Nat.blt j d | .static | .fnBody => false

def wbBinderNoGuards (bd : Binder) : Bool := match bd.guards with | [] => true | _ :: _ => false

section
variable (nL nT : Nat)
mutual
  def wbArgAlwaysApp (d : Nat) : GenericArg -> Bool
    | .lt l => wbLtAlwaysApp nL d l | .ty t => wbTyAlwaysApp d t | .const _ => true
  def wbArgsAlwaysApp (d : Nat) : List GenericArg -> Bool
    | [] => true | a :: r => wbAnd (wbArgAlwaysApp d a) (wbArgsAlwaysApp d r)
  def wbAbAlwaysApp (d : Nat) : List AssocBinding -> Bool
    | [] => true | .mk _ _ u :: r => wbAnd (wbTyAlwaysApp d u) (wbAbAlwaysApp d r)
  def wbTyAlwaysApp (d : Nat) : Ty -> Bool
    | .prim _ => true | .tvar v => Nat.blt v nT
    | .ref l _ u => wbAnd (wbLtAlwaysApp nL d l) (wbTyAlwaysApp d u)
    | .rawPtr _ u => wbTyAlwaysApp d u
    | .adt _ xs | .opaqueRef _ xs | .closureRef _ xs => wbArgsAlwaysApp d xs
    | .proj .. => false
    | .dynTrait (.mk bd _ ta ab) l =>
      wbAnd (wbBinderNoGuards bd) (wbAnd (wbLtAlwaysApp nL d l)
        (wbAnd (wbArgsAlwaysApp (d + bd.arity) ta) (wbAbAlwaysApp (d + bd.arity) ab)))
    | .fnPtr bd ps r =>
      wbAnd (wbBinderNoGuards bd) (wbAnd (wbTysAlwaysApp (d + bd.arity) ps) (wbTyAlwaysApp (d + bd.arity) r))
  def wbTysAlwaysApp (d : Nat) : List Ty -> Bool
    | [] => true | t :: r => wbAnd (wbTyAlwaysApp d t) (wbTysAlwaysApp d r)
end
end

mutual
  def wbArgNoGuards : GenericArg -> Bool | .ty t => wbTyNoGuards t | .lt _ | .const _ => true
  def wbArgsNoGuards : List GenericArg -> Bool | [] => true | a :: r => wbAnd (wbArgNoGuards a) (wbArgsNoGuards r)
  def wbAbNoGuards : List AssocBinding -> Bool | [] => true | .mk _ _ u :: r => wbAnd (wbTyNoGuards u) (wbAbNoGuards r)
  def wbTyNoGuards : Ty -> Bool
    | .prim _ | .tvar _ => true | .ref _ _ u | .rawPtr _ u => wbTyNoGuards u
    | .adt _ xs | .opaqueRef _ xs | .closureRef _ xs => wbArgsNoGuards xs
    | .proj s _ ta _ ga => wbAnd (wbTyNoGuards s) (wbAnd (wbArgsNoGuards ta) (wbArgsNoGuards ga))
    | .dynTrait (.mk bd _ ta ab) _ => wbAnd (wbBinderNoGuards bd) (wbAnd (wbArgsNoGuards ta) (wbAbNoGuards ab))
    | .fnPtr bd ps r => wbAnd (wbBinderNoGuards bd) (wbAnd (wbTysNoGuards ps) (wbTyNoGuards r))
  def wbTysNoGuards : List Ty -> Bool | [] => true | t :: r => wbAnd (wbTyNoGuards t) (wbTysNoGuards r)
end

mutual
  def wbArgNoProj : GenericArg -> Bool | .ty t => wbTyNoProj t | .lt _ | .const _ => true
  def wbArgsNoProj : List GenericArg -> Bool | [] => true | a :: r => wbAnd (wbArgNoProj a) (wbArgsNoProj r)
  def wbAbNoProj : List AssocBinding -> Bool | [] => true | .mk _ _ u :: r => wbAnd (wbTyNoProj u) (wbAbNoProj r)
  def wbTyNoProj : Ty -> Bool
    | .prim _ | .tvar _ => true | .ref _ _ u | .rawPtr _ u => wbTyNoProj u
    | .adt _ xs | .opaqueRef _ xs | .closureRef _ xs => wbArgsNoProj xs
    | .proj .. => false
    | .dynTrait (.mk _ _ ta ab) _ => wbAnd (wbArgsNoProj ta) (wbAbNoProj ab)
    | .fnPtr _ ps r => wbAnd (wbTysNoProj ps) (wbTyNoProj r)
  def wbTysNoProj : List Ty -> Bool | [] => true | t :: r => wbAnd (wbTyNoProj t) (wbTysNoProj r)
end

def wbFvarLt : Lt -> List Nat | .fvar k => [k] | .static | .fnBody | .bvar _ => []
def wbCollectFvarsLts : List Lt -> List Nat | [] => [] | l :: r => wbFvarLt l ++ wbCollectFvarsLts r

mutual
  def wbCollectFvarsArg : GenericArg -> List Nat | .lt l => wbFvarLt l | .ty t => wbCollectFvarsTy t | .const _ => []
  def wbCollectFvarsArgs : List GenericArg -> List Nat | [] => [] | a :: r => wbCollectFvarsArg a ++ wbCollectFvarsArgs r
  def wbCollectFvarsAb : List AssocBinding -> List Nat | [] => [] | .mk _ _ u :: r => wbCollectFvarsTy u ++ wbCollectFvarsAb r
  def wbCollectFvarsTy : Ty -> List Nat
    | .prim _ | .tvar _ => []
    | .ref l _ u => wbFvarLt l ++ wbCollectFvarsTy u
    | .rawPtr _ u => wbCollectFvarsTy u
    | .adt _ xs | .opaqueRef _ xs | .closureRef _ xs => wbCollectFvarsArgs xs
    | .proj s _ ta _ ga => wbCollectFvarsTy s ++ wbCollectFvarsArgs ta ++ wbCollectFvarsArgs ga
    | .dynTrait (.mk _ _ ta ab) l => wbFvarLt l ++ wbCollectFvarsArgs ta ++ wbCollectFvarsAb ab
    | .fnPtr _ ps r => wbCollectFvarsTys ps ++ wbCollectFvarsTy r
  def wbCollectFvarsTys : List Ty -> List Nat | [] => [] | t :: r => wbCollectFvarsTy t ++ wbCollectFvarsTys r
end

mutual
  def wbCollectTvarsArg : GenericArg -> List Nat | .ty t => wbCollectTvarsTy t | .lt _ | .const _ => []
  def wbCollectTvarsArgs : List GenericArg -> List Nat | [] => [] | a :: r => wbCollectTvarsArg a ++ wbCollectTvarsArgs r
  def wbCollectTvarsAb : List AssocBinding -> List Nat | [] => [] | .mk _ _ u :: r => wbCollectTvarsTy u ++ wbCollectTvarsAb r
  def wbCollectTvarsTy : Ty -> List Nat
    | .prim _ => [] | .tvar v => [v]
    | .ref _ _ u | .rawPtr _ u => wbCollectTvarsTy u
    | .adt _ xs | .opaqueRef _ xs | .closureRef _ xs => wbCollectTvarsArgs xs
    | .proj s _ ta _ ga => wbCollectTvarsTy s ++ wbCollectTvarsArgs ta ++ wbCollectTvarsArgs ga
    | .dynTrait (.mk _ _ ta ab) _ => wbCollectTvarsArgs ta ++ wbCollectTvarsAb ab
    | .fnPtr _ ps r => wbCollectTvarsTys ps ++ wbCollectTvarsTy r
  def wbCollectTvarsTys : List Ty -> List Nat | [] => [] | t :: r => wbCollectTvarsTy t ++ wbCollectTvarsTys r
end

/- 2. SkeletonCompat and clean nested-match structural extraction -/
def wbSkelLt : Lt -> Lt -> Prop
  | .bvar j, l2 => l2 = .bvar j
  | _, _ => True

mutual
  def wbSkelArg : GenericArg -> GenericArg -> Prop
    | .lt l1, .lt l2 => wbSkelLt l1 l2
    | .ty t1, .ty t2 => wbSkelTy t1 t2
    | .const c1, .const c2 => c1 = c2
    | _, _ => False
  def wbSkelArgs : List GenericArg -> List GenericArg -> Prop
    | [], [] => True
    | a1 :: r1, a2 :: r2 => wbSkelArg a1 a2 /\ wbSkelArgs r1 r2
    | _, _ => False
  def wbSkelAb : List AssocBinding -> List AssocBinding -> Prop
    | [], [] => True
    | .mk q1 a1 u1 :: r1, .mk q2 a2 u2 :: r2 => q1 = q2 /\ a1 = a2 /\ wbSkelTy u1 u2 /\ wbSkelAb r1 r2
    | _, _ => False
  def wbSkelTy : Ty -> Ty -> Prop
    | .tvar _, _ => True
    | .prim p1, .prim p2 => p1 = p2
    | .ref l1 m1 u1, .ref l2 m2 u2 => wbSkelLt l1 l2 /\ m1 = m2 /\ wbSkelTy u1 u2
    | .rawPtr m1 u1, .rawPtr m2 u2 => m1 = m2 /\ wbSkelTy u1 u2
    | .adt i1 a1, .adt i2 a2 => i1 = i2 /\ wbSkelArgs a1 a2
    | .opaqueRef i1 a1, .opaqueRef i2 a2 => i1 = i2 /\ wbSkelArgs a1 a2
    | .closureRef i1 a1, .closureRef i2 a2 => i1 = i2 /\ wbSkelArgs a1 a2
    | .fnPtr b1 ps1 r1, .fnPtr b2 ps2 r2 => b1 = b2 /\ wbSkelTys ps1 ps2 /\ wbSkelTy r1 r2
    | .dynTrait (.mk b1 t1 a1 ab1) l1, .dynTrait (.mk b2 t2 a2 ab2) l2 =>
      b1 = b2 /\ t1 = t2 /\ wbSkelLt l1 l2 /\ wbSkelArgs a1 a2 /\ wbSkelAb ab1 ab2
    | .proj .., .proj .. => True
    | _, _ => False
  def wbSkelTys : List Ty -> List Ty -> Prop
    | [], [] => True
    | t1 :: r1, t2 :: r2 => wbSkelTy t1 t2 /\ wbSkelTys r1 r2
    | _, _ => False
end

def wbExtractLt : Lt -> Lt -> List (Prod Nat Lt)
  | .fvar k, tgt => [(k, tgt)] | .static, _ | .fnBody, _ | .bvar _, _ => []

def wbPairApp (a b : Prod (List (Prod Nat Lt)) (List (Prod Nat Ty))) :
    Prod (List (Prod Nat Lt)) (List (Prod Nat Ty)) := (a.1 ++ b.1, a.2 ++ b.2)

mutual
  def wbExtractArg : GenericArg -> GenericArg -> Prod (List (Prod Nat Lt)) (List (Prod Nat Ty))
    | .lt l1 => fun | .lt l2 => (wbExtractLt l1 l2, []) | .ty _ | .const _ => ([], [])
    | .ty t1 => fun | .ty t2 => wbExtractTy t1 t2 | .lt _ | .const _ => ([], [])
    | .const _ => fun _ => ([], [])
  def wbExtractArgs : List GenericArg -> List GenericArg -> Prod (List (Prod Nat Lt)) (List (Prod Nat Ty))
    | a1 :: r1 => fun | a2 :: r2 => wbPairApp (wbExtractArg a1 a2) (wbExtractArgs r1 r2) | [] => ([], [])
    | [] => fun _ => ([], [])
  def wbExtractAb : List AssocBinding -> List AssocBinding -> Prod (List (Prod Nat Lt)) (List (Prod Nat Ty))
    | .mk _ _ u1 :: r1 => fun | .mk _ _ u2 :: r2 => wbPairApp (wbExtractTy u1 u2) (wbExtractAb r1 r2) | [] => ([], [])
    | [] => fun _ => ([], [])
  def wbExtractTy : Ty -> Ty -> Prod (List (Prod Nat Lt)) (List (Prod Nat Ty))
    | .tvar v => fun tgt => ([], [(v, tgt)])
    | .prim _ | .proj .. => fun _ => ([], [])
    | .ref l1 _ u1 => fun
      | .ref l2 _ u2 => wbPairApp (wbExtractLt l1 l2, []) (wbExtractTy u1 u2)
      | .prim _ | .tvar _ | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => ([], [])
    | .rawPtr _ u1 => fun
      | .rawPtr _ u2 => wbExtractTy u1 u2
      | .prim _ | .tvar _ | .ref .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => ([], [])
    | .adt _ a1 => fun
      | .adt _ a2 => wbExtractArgs a1 a2
      | .prim _ | .tvar _ | .ref .. | .rawPtr .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => ([], [])
    | .opaqueRef _ a1 => fun
      | .opaqueRef _ a2 => wbExtractArgs a1 a2
      | .prim _ | .tvar _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .closureRef .. => ([], [])
    | .closureRef _ a1 => fun
      | .closureRef _ a2 => wbExtractArgs a1 a2
      | .prim _ | .tvar _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. => ([], [])
    | .dynTrait (.mk _ _ a1 ab1) l1 => fun
      | .dynTrait (.mk _ _ a2 ab2) l2 => wbPairApp (wbExtractLt l1 l2, []) (wbPairApp (wbExtractArgs a1 a2) (wbExtractAb ab1 ab2))
      | .prim _ | .tvar _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => ([], [])
    | .fnPtr _ ps1 r1 => fun
      | .fnPtr _ ps2 r2 => wbPairApp (wbExtractTys ps1 ps2) (wbExtractTy r1 r2)
      | .prim _ | .tvar _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .opaqueRef .. | .closureRef .. => ([], [])
  def wbExtractTys : List Ty -> List Ty -> Prod (List (Prod Nat Lt)) (List (Prod Nat Ty))
    | t1 :: r1 => fun | t2 :: r2 => wbPairApp (wbExtractTy t1 t2) (wbExtractTys r1 r2) | [] => ([], [])
    | [] => fun _ => ([], [])
end

/- 3. MapItem composition and agreement -/
theorem substFvarLt_comp (f g : Nat -> Lt) : forall l, substFvarLt f (substFvarLt g l) = substFvarLt (fun k => substFvarLt f (g k)) l
  | .static | .fnBody | .bvar _ | .fvar _ => rfl

def mapItemArg (fl : Nat -> Lt) (ft : Nat -> Ty) (x : GenericArg) := mapAstArg (fun _ _ => 0) (fun _ => substFvarLt fl) ft x 0
def mapItemArgs (fl : Nat -> Lt) (ft : Nat -> Ty) (x : List GenericArg) := mapAstArgs (fun _ _ => 0) (fun _ => substFvarLt fl) ft x 0
def mapItemAb (fl : Nat -> Lt) (ft : Nat -> Ty) (x : List AssocBinding) := mapAstABinds (fun _ _ => 0) (fun _ => substFvarLt fl) ft x 0
def mapItemTy (fl : Nat -> Lt) (ft : Nat -> Ty) (x : Ty) := mapAstTy (fun _ _ => 0) (fun _ => substFvarLt fl) ft x 0
def mapItemTys (fl : Nat -> Lt) (ft : Nat -> Ty) (x : List Ty) := mapAstTys (fun _ _ => 0) (fun _ => substFvarLt fl) ft x 0
def mapItemBinder (fl : Nat -> Lt) (ft : Nat -> Ty) (x : Binder) := mapAstBinder (fun _ _ => 0) (fun _ => substFvarLt fl) ft x 0
def mapItemPred (fl : Nat -> Lt) (ft : Nat -> Ty) (x : Pred) := mapAstPred (fun _ _ => 0) (fun _ => substFvarLt fl) ft x 0
def mapItemPreds (fl : Nat -> Lt) (ft : Nat -> Ty) (x : List Pred) := mapAstPreds (fun _ _ => 0) (fun _ => substFvarLt fl) ft x 0

section
variable (fl1 fl2 : Nat -> Lt) (ft1 ft2 : Nat -> Ty)
mutual
  theorem mapItemArg_comp : forall x, mapItemArg fl1 ft1 (mapItemArg fl2 ft2 x) = mapItemArg (fun k => substFvarLt fl1 (fl2 k)) (fun v => mapItemTy fl1 ft1 (ft2 v)) x
    | .lt l => congrArg GenericArg.lt (substFvarLt_comp fl1 fl2 l)
    | .ty t => congrArg GenericArg.ty (mapItemTy_comp t)
    | .const _ => rfl
  theorem mapItemArgs_comp : forall xs, mapItemArgs fl1 ft1 (mapItemArgs fl2 ft2 xs) = mapItemArgs (fun k => substFvarLt fl1 (fl2 k)) (fun v => mapItemTy fl1 ft1 (ft2 v)) xs
    | [] => rfl
    | a :: r => by
      change mapItemArg fl1 ft1 (mapItemArg fl2 ft2 a) :: mapItemArgs fl1 ft1 (mapItemArgs fl2 ft2 r) =
        mapItemArg _ _ a :: mapItemArgs _ _ r
      rw [mapItemArg_comp a, mapItemArgs_comp r]
  theorem mapItemAb_comp : forall xs, mapItemAb fl1 ft1 (mapItemAb fl2 ft2 xs) = mapItemAb (fun k => substFvarLt fl1 (fl2 k)) (fun v => mapItemTy fl1 ft1 (ft2 v)) xs
    | [] => rfl
    | .mk q a u :: r => by
      change AssocBinding.mk q a (mapItemTy fl1 ft1 (mapItemTy fl2 ft2 u)) :: mapItemAb fl1 ft1 (mapItemAb fl2 ft2 r) =
        AssocBinding.mk q a (mapItemTy _ _ u) :: mapItemAb _ _ r
      rw [mapItemTy_comp u, mapItemAb_comp r]
  theorem mapItemBinder_comp : forall bd, mapItemBinder fl1 ft1 (mapItemBinder fl2 ft2 bd) = mapItemBinder (fun k => substFvarLt fl1 (fl2 k)) (fun v => mapItemTy fl1 ft1 (ft2 v)) bd
    | .mk k gs => congrArg (Binder.mk k) (mapItemPreds_comp gs)
  theorem mapItemTy_comp : forall t, mapItemTy fl1 ft1 (mapItemTy fl2 ft2 t) = mapItemTy (fun k => substFvarLt fl1 (fl2 k)) (fun v => mapItemTy fl1 ft1 (ft2 v)) t
    | .prim _ => rfl | .tvar _ => rfl
    | .ref l m u => by
      change Ty.ref (substFvarLt fl1 (substFvarLt fl2 l)) m (mapItemTy fl1 ft1 (mapItemTy fl2 ft2 u)) =
        Ty.ref (substFvarLt (fun k => substFvarLt fl1 (fl2 k)) l) m (mapItemTy (fun k => substFvarLt fl1 (fl2 k)) (fun v => mapItemTy fl1 ft1 (ft2 v)) u)
      rw [substFvarLt_comp fl1 fl2 l, mapItemTy_comp u]
    | .rawPtr m u => congrArg (Ty.rawPtr m) (mapItemTy_comp u)
    | .adt i xs => congrArg (Ty.adt i) (mapItemArgs_comp xs)
    | .proj s tr ta a ga => by
      change Ty.proj (mapItemTy fl1 ft1 (mapItemTy fl2 ft2 s)) tr (mapItemArgs fl1 ft1 (mapItemArgs fl2 ft2 ta)) a (mapItemArgs fl1 ft1 (mapItemArgs fl2 ft2 ga)) =
        Ty.proj (mapItemTy _ _ s) tr (mapItemArgs _ _ ta) a (mapItemArgs _ _ ga)
      rw [mapItemTy_comp s, mapItemArgs_comp ta, mapItemArgs_comp ga]
    | .dynTrait (.mk bd tr ta ab) l => by
      change Ty.dynTrait (.mk (mapItemBinder fl1 ft1 (mapItemBinder fl2 ft2 bd)) tr (mapItemArgs fl1 ft1 (mapItemArgs fl2 ft2 ta)) (mapItemAb fl1 ft1 (mapItemAb fl2 ft2 ab))) (substFvarLt fl1 (substFvarLt fl2 l)) =
        Ty.dynTrait (.mk (mapItemBinder _ _ bd) tr (mapItemArgs _ _ ta) (mapItemAb _ _ ab)) (substFvarLt _ l)
      rw [mapItemBinder_comp bd, mapItemArgs_comp ta, mapItemAb_comp ab, substFvarLt_comp fl1 fl2 l]
    | .fnPtr bd ps r => by
      change Ty.fnPtr (mapItemBinder fl1 ft1 (mapItemBinder fl2 ft2 bd)) (mapItemTys fl1 ft1 (mapItemTys fl2 ft2 ps)) (mapItemTy fl1 ft1 (mapItemTy fl2 ft2 r)) =
        Ty.fnPtr (mapItemBinder _ _ bd) (mapItemTys _ _ ps) (mapItemTy _ _ r)
      rw [mapItemBinder_comp bd, mapItemTys_comp ps, mapItemTy_comp r]
    | .opaqueRef i xs => congrArg (Ty.opaqueRef i) (mapItemArgs_comp xs)
    | .closureRef i xs => congrArg (Ty.closureRef i) (mapItemArgs_comp xs)
  theorem mapItemTys_comp : forall ts, mapItemTys fl1 ft1 (mapItemTys fl2 ft2 ts) = mapItemTys (fun k => substFvarLt fl1 (fl2 k)) (fun v => mapItemTy fl1 ft1 (ft2 v)) ts
    | [] => rfl
    | t :: r => by
      change mapItemTy fl1 ft1 (mapItemTy fl2 ft2 t) :: mapItemTys fl1 ft1 (mapItemTys fl2 ft2 r) =
        mapItemTy _ _ t :: mapItemTys _ _ r
      rw [mapItemTy_comp t, mapItemTys_comp r]
  theorem mapItemPred_comp : forall p, mapItemPred fl1 ft1 (mapItemPred fl2 ft2 p) = mapItemPred (fun k => substFvarLt fl1 (fl2 k)) (fun v => mapItemTy fl1 ft1 (ft2 v)) p
    | .outlivesLt a b => by
      change Pred.outlivesLt (substFvarLt fl1 (substFvarLt fl2 a)) (substFvarLt fl1 (substFvarLt fl2 b)) =
        Pred.outlivesLt (substFvarLt _ a) (substFvarLt _ b)
      rw [substFvarLt_comp fl1 fl2 a, substFvarLt_comp fl1 fl2 b]
    | .outlivesTy t l => by
      change Pred.outlivesTy (mapItemTy fl1 ft1 (mapItemTy fl2 ft2 t)) (substFvarLt fl1 (substFvarLt fl2 l)) =
        Pred.outlivesTy (mapItemTy _ _ t) (substFvarLt _ l)
      rw [mapItemTy_comp t, substFvarLt_comp fl1 fl2 l]
    | .traitBound s (.mk bd tr ta ab) => by
      change Pred.traitBound (mapItemTy fl1 ft1 (mapItemTy fl2 ft2 s)) (.mk (mapItemBinder fl1 ft1 (mapItemBinder fl2 ft2 bd)) tr (mapItemArgs fl1 ft1 (mapItemArgs fl2 ft2 ta)) (mapItemAb fl1 ft1 (mapItemAb fl2 ft2 ab))) =
        Pred.traitBound (mapItemTy _ _ s) (.mk (mapItemBinder _ _ bd) tr (mapItemArgs _ _ ta) (mapItemAb _ _ ab))
      rw [mapItemTy_comp s, mapItemBinder_comp bd, mapItemArgs_comp ta, mapItemAb_comp ab]
    | .projEq s tr ta a ga r => by
      change Pred.projEq (mapItemTy fl1 ft1 (mapItemTy fl2 ft2 s)) tr (mapItemArgs fl1 ft1 (mapItemArgs fl2 ft2 ta)) a (mapItemArgs fl1 ft1 (mapItemArgs fl2 ft2 ga)) (mapItemTy fl1 ft1 (mapItemTy fl2 ft2 r)) =
        Pred.projEq (mapItemTy _ _ s) tr (mapItemArgs _ _ ta) a (mapItemArgs _ _ ga) (mapItemTy _ _ r)
      rw [mapItemTy_comp s, mapItemArgs_comp ta, mapItemArgs_comp ga, mapItemTy_comp r]
    | .wf t => congrArg Pred.wf (mapItemTy_comp t)
    | .sized t => congrArg Pred.sized (mapItemTy_comp t)
    | .forAll bd p => by
      change Pred.forAll (mapItemBinder fl1 ft1 (mapItemBinder fl2 ft2 bd)) (mapItemPred fl1 ft1 (mapItemPred fl2 ft2 p)) =
        Pred.forAll (mapItemBinder _ _ bd) (mapItemPred _ _ p)
      rw [mapItemBinder_comp bd, mapItemPred_comp p]
    | .impossible => rfl
  theorem mapItemPreds_comp : forall ps, mapItemPreds fl1 ft1 (mapItemPreds fl2 ft2 ps) = mapItemPreds (fun k => substFvarLt fl1 (fl2 k)) (fun v => mapItemTy fl1 ft1 (ft2 v)) ps
    | [] => rfl
    | p :: r => by
      change mapItemPred fl1 ft1 (mapItemPred fl2 ft2 p) :: mapItemPreds fl1 ft1 (mapItemPreds fl2 ft2 r) =
        mapItemPred _ _ p :: mapItemPreds _ _ r
      rw [mapItemPred_comp p, mapItemPreds_comp r]
end
end

theorem substFvarLt_agree {fl1 fl2 : Nat -> Lt} {l : Lt}
    (h : forall k, List.Mem k (wbFvarLt l) -> fl1 k = fl2 k) : substFvarLt fl1 l = substFvarLt fl2 l := by
  cases l with | static | fnBody | bvar _ => rfl | fvar k => exact h k (List.Mem.head [])

section
variable (fl1 fl2 : Nat -> Lt) (ft1 ft2 : Nat -> Ty)
mutual
  theorem mapItemArg_agree : forall x,
      (forall k, List.Mem k (wbCollectFvarsArg x) -> fl1 k = fl2 k) ->
      (forall v, List.Mem v (wbCollectTvarsArg x) -> ft1 v = ft2 v) ->
      wbArgNoGuards x = true -> mapItemArg fl1 ft1 x = mapItemArg fl2 ft2 x
    | .lt _, hl, _, _ => congrArg GenericArg.lt (substFvarLt_agree hl)
    | .ty t, hl, ht, hg => congrArg GenericArg.ty (mapItemTy_agree t hl ht hg)
    | .const _, _, _, _ => rfl
  theorem mapItemArgs_agree : forall xs,
      (forall k, List.Mem k (wbCollectFvarsArgs xs) -> fl1 k = fl2 k) ->
      (forall v, List.Mem v (wbCollectTvarsArgs xs) -> ft1 v = ft2 v) ->
      wbArgsNoGuards xs = true -> mapItemArgs fl1 ft1 xs = mapItemArgs fl2 ft2 xs
    | [], _, _, _ => rfl
    | a :: r, hl, ht, hg => by
      let .intro g1 g2 := wbAnd_true hg
      change mapItemArg fl1 ft1 a :: mapItemArgs fl1 ft1 r = mapItemArg fl2 ft2 a :: mapItemArgs fl2 ft2 r
      rw [mapItemArg_agree a (fun k m => hl k (List.mem_append_left _ m)) (fun v m => ht v (List.mem_append_left _ m)) g1,
          mapItemArgs_agree r (fun k m => hl k (List.mem_append_right _ m)) (fun v m => ht v (List.mem_append_right _ m)) g2]
  theorem mapItemAb_agree : forall xs,
      (forall k, List.Mem k (wbCollectFvarsAb xs) -> fl1 k = fl2 k) ->
      (forall v, List.Mem v (wbCollectTvarsAb xs) -> ft1 v = ft2 v) ->
      wbAbNoGuards xs = true -> mapItemAb fl1 ft1 xs = mapItemAb fl2 ft2 xs
    | [], _, _, _ => rfl
    | .mk q a u :: r, hl, ht, hg => by
      let .intro g1 g2 := wbAnd_true hg
      change AssocBinding.mk q a (mapItemTy fl1 ft1 u) :: mapItemAb fl1 ft1 r = AssocBinding.mk q a (mapItemTy fl2 ft2 u) :: mapItemAb fl2 ft2 r
      rw [mapItemTy_agree u (fun k m => hl k (List.mem_append_left _ m)) (fun v m => ht v (List.mem_append_left _ m)) g1,
          mapItemAb_agree r (fun k m => hl k (List.mem_append_right _ m)) (fun v m => ht v (List.mem_append_right _ m)) g2]
  theorem mapItemTy_agree : forall t,
      (forall k, List.Mem k (wbCollectFvarsTy t) -> fl1 k = fl2 k) ->
      (forall v, List.Mem v (wbCollectTvarsTy t) -> ft1 v = ft2 v) ->
      wbTyNoGuards t = true -> mapItemTy fl1 ft1 t = mapItemTy fl2 ft2 t
    | .prim _, _, _, _ => rfl
    | .tvar v, _, ht, _ => ht v (List.Mem.head [])
    | .ref l m u, hl, ht, hg => by
      change Ty.ref (substFvarLt fl1 l) m (mapItemTy fl1 ft1 u) = Ty.ref (substFvarLt fl2 l) m (mapItemTy fl2 ft2 u)
      rw [substFvarLt_agree (fun k h => hl k (List.mem_append_left _ h)),
          mapItemTy_agree u (fun k h => hl k (List.mem_append_right _ h)) ht hg]
    | .rawPtr m u, hl, ht, hg => congrArg (Ty.rawPtr m) (mapItemTy_agree u hl ht hg)
    | .adt i xs, hl, ht, hg => congrArg (Ty.adt i) (mapItemArgs_agree xs hl ht hg)
    | .opaqueRef i xs, hl, ht, hg => congrArg (Ty.opaqueRef i) (mapItemArgs_agree xs hl ht hg)
    | .closureRef i xs, hl, ht, hg => congrArg (Ty.closureRef i) (mapItemArgs_agree xs hl ht hg)
    | .proj s tr ta a ga, hl, ht, hg => by
      let .intro g1 g23 := wbAnd_true hg; let .intro g2 g3 := wbAnd_true g23
      change Ty.proj (mapItemTy fl1 ft1 s) tr (mapItemArgs fl1 ft1 ta) a (mapItemArgs fl1 ft1 ga) =
        Ty.proj (mapItemTy fl2 ft2 s) tr (mapItemArgs fl2 ft2 ta) a (mapItemArgs fl2 ft2 ga)
      rw [mapItemTy_agree s (fun k m => hl k (List.mem_append_left _ (List.mem_append_left _ m))) (fun v m => ht v (List.mem_append_left _ (List.mem_append_left _ m))) g1,
          mapItemArgs_agree ta (fun k m => hl k (List.mem_append_left _ (List.mem_append_right _ m))) (fun v m => ht v (List.mem_append_left _ (List.mem_append_right _ m))) g2,
          mapItemArgs_agree ga (fun k m => hl k (List.mem_append_right _ m)) (fun v m => ht v (List.mem_append_right _ m)) g3]
    | .dynTrait (.mk bd tr ta ab) l, hl, ht, hg => by
      let .intro g0 g12 := wbAnd_true hg; let .intro g1 g2 := wbAnd_true g12
      cases bd with | mk k gs =>
      cases gs with | cons _ _ => exact nomatch g0 | nil =>
      change Ty.dynTrait (.mk (.mk k []) tr (mapItemArgs fl1 ft1 ta) (mapItemAb fl1 ft1 ab)) (substFvarLt fl1 l) =
        Ty.dynTrait (.mk (.mk k []) tr (mapItemArgs fl2 ft2 ta) (mapItemAb fl2 ft2 ab)) (substFvarLt fl2 l)
      rw [mapItemArgs_agree ta (fun k m => hl k (List.mem_append_left _ (List.mem_append_right _ m))) (fun v m => ht v (List.mem_append_left _ m)) g1,
          mapItemAb_agree ab (fun k m => hl k (List.mem_append_right _ m)) (fun v m => ht v (List.mem_append_right _ m)) g2,
          substFvarLt_agree (fun k m => hl k (List.mem_append_left _ (List.mem_append_left _ m)))]
    | .fnPtr bd ps r, hl, ht, hg => by
      let .intro g0 g12 := wbAnd_true hg; let .intro g1 g2 := wbAnd_true g12
      cases bd with | mk k gs =>
      cases gs with | cons _ _ => exact nomatch g0 | nil =>
      change Ty.fnPtr (.mk k []) (mapItemTys fl1 ft1 ps) (mapItemTy fl1 ft1 r) =
        Ty.fnPtr (.mk k []) (mapItemTys fl2 ft2 ps) (mapItemTy fl2 ft2 r)
      rw [mapItemTys_agree ps (fun k m => hl k (List.mem_append_left _ m)) (fun v m => ht v (List.mem_append_left _ m)) g1,
          mapItemTy_agree r (fun k m => hl k (List.mem_append_right _ m)) (fun v m => ht v (List.mem_append_right _ m)) g2]
  theorem mapItemTys_agree : forall ts,
      (forall k, List.Mem k (wbCollectFvarsTys ts) -> fl1 k = fl2 k) ->
      (forall v, List.Mem v (wbCollectTvarsTys ts) -> ft1 v = ft2 v) ->
      wbTysNoGuards ts = true -> mapItemTys fl1 ft1 ts = mapItemTys fl2 ft2 ts
    | [], _, _, _ => rfl
    | t :: r, hl, ht, hg => by
      let .intro g1 g2 := wbAnd_true hg
      change mapItemTy fl1 ft1 t :: mapItemTys fl1 ft1 r = mapItemTy fl2 ft2 t :: mapItemTys fl2 ft2 r
      rw [mapItemTy_agree t (fun k m => hl k (List.mem_append_left _ m)) (fun v m => ht v (List.mem_append_left _ m)) g1,
          mapItemTys_agree r (fun k m => hl k (List.mem_append_right _ m)) (fun v m => ht v (List.mem_append_right _ m)) g2]
end
end

/- 4. Extraction key-inclusion, no-dup, soundness, and `wbLiftFromSubst` -/
theorem wbExtractLt_keys (l1 l2 : Lt) :
    forall k, List.Mem k ((wbExtractLt l1 l2).map Prod.fst) -> List.Mem k (wbFvarLt l1) := by
  cases l1 with | fvar _ => intro _ m; exact m | static | fnBody | bvar _ => intro _ m; exact nomatch m

theorem wbExtractLt_noDup (l1 l2 : Lt) : wbNoDup ((wbExtractLt l1 l2).map Prod.fst) = true := by
  cases l1 <;> rfl

theorem wbExtractLt_sound (nL d : Nat) (fl : Nat -> Lt) {l1 l2 : Lt}
    (ha : wbLtAlwaysApp nL d l1 = true) (hs : wbSkelLt l1 l2)
    (hag : forall k l, List.Mem (k, l) (wbExtractLt l1 l2) -> fl k = l) :
    substFvarLt fl l1 = l2 := by
  cases l1 with
  | static | fnBody => exact nomatch ha
  | bvar _ => exact hs.symm
  | fvar k => exact hag k l2 (List.Mem.head [])

mutual
  theorem wbExtractArg_keys : forall a1 a2,
      (forall k, List.Mem k ((wbExtractArg a1 a2).1.map Prod.fst) -> List.Mem k (wbCollectFvarsArg a1)) /\
      (forall v, List.Mem v ((wbExtractArg a1 a2).2.map Prod.fst) -> List.Mem v (wbCollectTvarsArg a1))
    | .lt l1, a2 => by cases a2 <;> first | exact And.intro (wbExtractLt_keys l1 _) (fun _ m => nomatch m) | exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | .ty t1, a2 => by cases a2 <;> first | exact wbExtractTy_keys t1 _ | exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | .const _, _ => And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
  theorem wbExtractArgs_keys : forall a1 a2,
      (forall k, List.Mem k ((wbExtractArgs a1 a2).1.map Prod.fst) -> List.Mem k (wbCollectFvarsArgs a1)) /\
      (forall v, List.Mem v ((wbExtractArgs a1 a2).2.map Prod.fst) -> List.Mem v (wbCollectTvarsArgs a1))
    | [], _ => And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | a1 :: r1, a2 => by
      cases a2 with
      | nil => exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
      | cons b2 r2 =>
        let h1 := wbExtractArg_keys a1 b2; let h2 := wbExtractArgs_keys r1 r2
        refine And.intro (fun k m => ?_) (fun v m => ?_)
        . dsimp only [wbExtractArgs, wbPairApp] at m; rw [List.map_append] at m
          cases List.mem_append.mp m with | inl m1 => exact List.mem_append_left _ (h1.1 k m1) | inr m2 => exact List.mem_append_right _ (h2.1 k m2)
        . dsimp only [wbExtractArgs, wbPairApp] at m; rw [List.map_append] at m
          cases List.mem_append.mp m with | inl m1 => exact List.mem_append_left _ (h1.2 v m1) | inr m2 => exact List.mem_append_right _ (h2.2 v m2)
  theorem wbExtractAb_keys : forall a1 a2,
      (forall k, List.Mem k ((wbExtractAb a1 a2).1.map Prod.fst) -> List.Mem k (wbCollectFvarsAb a1)) /\
      (forall v, List.Mem v ((wbExtractAb a1 a2).2.map Prod.fst) -> List.Mem v (wbCollectTvarsAb a1))
    | [], _ => And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | .mk _ _ u1 :: r1, a2 => by
      cases a2 with
      | nil => exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
      | cons b2 r2 =>
        cases b2 with | mk _ _ u2 =>
        let h1 := wbExtractTy_keys u1 u2; let h2 := wbExtractAb_keys r1 r2
        refine And.intro (fun k m => ?_) (fun v m => ?_)
        . dsimp only [wbExtractAb, wbPairApp] at m; rw [List.map_append] at m
          cases List.mem_append.mp m with | inl m1 => exact List.mem_append_left _ (h1.1 k m1) | inr m2 => exact List.mem_append_right _ (h2.1 k m2)
        . dsimp only [wbExtractAb, wbPairApp] at m; rw [List.map_append] at m
          cases List.mem_append.mp m with | inl m1 => exact List.mem_append_left _ (h1.2 v m1) | inr m2 => exact List.mem_append_right _ (h2.2 v m2)
  theorem wbExtractTy_keys : forall t1 t2,
      (forall k, List.Mem k ((wbExtractTy t1 t2).1.map Prod.fst) -> List.Mem k (wbCollectFvarsTy t1)) /\
      (forall v, List.Mem v ((wbExtractTy t1 t2).2.map Prod.fst) -> List.Mem v (wbCollectTvarsTy t1))
    | .tvar _, _ => And.intro (fun _ m => nomatch m) (fun _ m => m)
    | .prim _, _ | .proj .., _ => And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | .ref l1 _ u1, t2 => by
      cases t2 with
      | ref l2 _ u2 =>
        let h2 := wbExtractTy_keys u1 u2
        refine And.intro (fun k m => ?_) (fun v m => ?_)
        . dsimp only [wbExtractTy, wbPairApp] at m; rw [List.map_append] at m
          cases List.mem_append.mp m with | inl m1 => exact List.mem_append_left _ (wbExtractLt_keys l1 l2 k m1) | inr m2 => exact List.mem_append_right _ (h2.1 k m2)
        . dsimp only [wbExtractTy, wbPairApp, List.nil_append] at m; exact h2.2 v m
      | _ => exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | .rawPtr _ u1, t2 => by cases t2 <;> first | exact wbExtractTy_keys u1 _ | exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | .adt _ a1, t2 => by cases t2 <;> first | exact wbExtractArgs_keys a1 _ | exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | .opaqueRef _ a1, t2 => by cases t2 <;> first | exact wbExtractArgs_keys a1 _ | exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | .closureRef _ a1, t2 => by cases t2 <;> first | exact wbExtractArgs_keys a1 _ | exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | .dynTrait (.mk _ _ a1 ab1) l1, t2 => by
      cases t2 with
      | dynTrait p2 l2 =>
        cases p2 with | mk _ _ a2 ab2 =>
        let ha := wbExtractArgs_keys a1 a2; let hb := wbExtractAb_keys ab1 ab2
        refine And.intro (fun k m => ?_) (fun v m => ?_)
        . dsimp only [wbExtractTy, wbPairApp] at m; rw [List.map_append, List.map_append] at m
          cases List.mem_append.mp m with
          | inl m1 => exact List.mem_append_left _ (List.mem_append_left _ (wbExtractLt_keys l1 l2 k m1))
          | inr m23 => cases List.mem_append.mp m23 with
            | inl m2 => exact List.mem_append_left _ (List.mem_append_right _ (ha.1 k m2))
            | inr m3 => exact List.mem_append_right _ (hb.1 k m3)
        . dsimp only [wbExtractTy, wbPairApp, List.nil_append] at m; rw [List.map_append] at m
          cases List.mem_append.mp m with | inl m1 => exact List.mem_append_left _ (ha.2 v m1) | inr m2 => exact List.mem_append_right _ (hb.2 v m2)
      | _ => exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | .fnPtr _ ps1 r1, t2 => by
      cases t2 with
      | fnPtr _ ps2 r2 =>
        let hp := wbExtractTys_keys ps1 ps2; let hr := wbExtractTy_keys r1 r2
        refine And.intro (fun k m => ?_) (fun v m => ?_)
        . dsimp only [wbExtractTy, wbPairApp] at m; rw [List.map_append] at m
          cases List.mem_append.mp m with | inl m1 => exact List.mem_append_left _ (hp.1 k m1) | inr m2 => exact List.mem_append_right _ (hr.1 k m2)
        . dsimp only [wbExtractTy, wbPairApp] at m; rw [List.map_append] at m
          cases List.mem_append.mp m with | inl m1 => exact List.mem_append_left _ (hp.2 v m1) | inr m2 => exact List.mem_append_right _ (hr.2 v m2)
      | _ => exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
  theorem wbExtractTys_keys : forall t1 t2,
      (forall k, List.Mem k ((wbExtractTys t1 t2).1.map Prod.fst) -> List.Mem k (wbCollectFvarsTys t1)) /\
      (forall v, List.Mem v ((wbExtractTys t1 t2).2.map Prod.fst) -> List.Mem v (wbCollectTvarsTys t1))
    | [], _ => And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | t1 :: r1, t2 => by
      cases t2 with
      | nil => exact And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
      | cons b2 r2 =>
        let h1 := wbExtractTy_keys t1 b2; let h2 := wbExtractTys_keys r1 r2
        refine And.intro (fun k m => ?_) (fun v m => ?_)
        . dsimp only [wbExtractTys, wbPairApp] at m; rw [List.map_append] at m
          cases List.mem_append.mp m with | inl m1 => exact List.mem_append_left _ (h1.1 k m1) | inr m2 => exact List.mem_append_right _ (h2.1 k m2)
        . dsimp only [wbExtractTys, wbPairApp] at m; rw [List.map_append] at m
          cases List.mem_append.mp m with | inl m1 => exact List.mem_append_left _ (h1.2 v m1) | inr m2 => exact List.mem_append_right _ (h2.2 v m2)
end

mutual
  theorem wbExtractArg_noDup : forall a1 a2,
      wbNoDup (wbCollectFvarsArg a1) = true -> wbNoDup (wbCollectTvarsArg a1) = true ->
      wbNoDup ((wbExtractArg a1 a2).1.map Prod.fst) = true /\ wbNoDup ((wbExtractArg a1 a2).2.map Prod.fst) = true
    | .lt l1, a2, _, _ => by cases a2 <;> first | exact And.intro (wbExtractLt_noDup l1 _) rfl | exact And.intro rfl rfl
    | .ty t1, a2, hf, ht => by cases a2 <;> first | exact wbExtractTy_noDup t1 _ hf ht | exact And.intro rfl rfl
    | .const _, _, _, _ => And.intro rfl rfl
  theorem wbExtractArgs_noDup : forall a1 a2,
      wbNoDup (wbCollectFvarsArgs a1) = true -> wbNoDup (wbCollectTvarsArgs a1) = true ->
      wbNoDup ((wbExtractArgs a1 a2).1.map Prod.fst) = true /\ wbNoDup ((wbExtractArgs a1 a2).2.map Prod.fst) = true
    | [], _, _, _ => And.intro rfl rfl
    | a1 :: r1, a2, hf, ht => by
      cases a2 with | nil => exact And.intro rfl rfl | cons b2 r2 =>
      let h1 := wbExtractArg_noDup a1 b2 (wbNoDup_append_left hf) (wbNoDup_append_left ht)
      let h2 := wbExtractArgs_noDup r1 r2 (wbNoDup_append_right hf) (wbNoDup_append_right ht)
      let k1 := wbExtractArg_keys a1 b2; let k2 := wbExtractArgs_keys r1 r2
      exact And.intro (by dsimp only [wbExtractArgs, wbPairApp]; rw [List.map_append]; exact wbNoDup_sub_append h1.1 h2.1 k1.1 k2.1 (wbNoDup_disjoint hf))
        (by dsimp only [wbExtractArgs, wbPairApp]; rw [List.map_append]; exact wbNoDup_sub_append h1.2 h2.2 k1.2 k2.2 (wbNoDup_disjoint ht))
  theorem wbExtractAb_noDup : forall a1 a2,
      wbNoDup (wbCollectFvarsAb a1) = true -> wbNoDup (wbCollectTvarsAb a1) = true ->
      wbNoDup ((wbExtractAb a1 a2).1.map Prod.fst) = true /\ wbNoDup ((wbExtractAb a1 a2).2.map Prod.fst) = true
    | [], _, _, _ => And.intro rfl rfl
    | .mk _ _ u1 :: r1, a2, hf, ht => by
      cases a2 with | nil => exact And.intro rfl rfl | cons b2 r2 =>
      cases b2 with | mk _ _ u2 =>
      let h1 := wbExtractTy_noDup u1 u2 (wbNoDup_append_left hf) (wbNoDup_append_left ht)
      let h2 := wbExtractAb_noDup r1 r2 (wbNoDup_append_right hf) (wbNoDup_append_right ht)
      let k1 := wbExtractTy_keys u1 u2; let k2 := wbExtractAb_keys r1 r2
      exact And.intro (by dsimp only [wbExtractAb, wbPairApp]; rw [List.map_append]; exact wbNoDup_sub_append h1.1 h2.1 k1.1 k2.1 (wbNoDup_disjoint hf))
        (by dsimp only [wbExtractAb, wbPairApp]; rw [List.map_append]; exact wbNoDup_sub_append h1.2 h2.2 k1.2 k2.2 (wbNoDup_disjoint ht))
  theorem wbExtractTy_noDup : forall t1 t2,
      wbNoDup (wbCollectFvarsTy t1) = true -> wbNoDup (wbCollectTvarsTy t1) = true ->
      wbNoDup ((wbExtractTy t1 t2).1.map Prod.fst) = true /\ wbNoDup ((wbExtractTy t1 t2).2.map Prod.fst) = true
    | .tvar _, _, _, _ | .prim _, _, _, _ | .proj .., _, _, _ => And.intro rfl rfl
    | .ref l1 _ u1, t2, hf, ht => by
      cases t2 <;> try exact And.intro rfl rfl
      rename_i l2 _ u2
      let h2 := wbExtractTy_noDup u1 u2 (wbNoDup_append_right hf) ht; let k2 := wbExtractTy_keys u1 u2
      exact And.intro (by dsimp only [wbExtractTy, wbPairApp]; rw [List.map_append]; exact wbNoDup_sub_append (wbExtractLt_noDup l1 l2) h2.1 (wbExtractLt_keys l1 l2) k2.1 (wbNoDup_disjoint hf))
        (by dsimp only [wbExtractTy, wbPairApp, List.nil_append]; exact h2.2)
    | .rawPtr _ u1, t2, hf, ht => by cases t2 <;> first | exact wbExtractTy_noDup u1 _ hf ht | exact And.intro rfl rfl
    | .adt _ a1, t2, hf, ht => by cases t2 <;> first | exact wbExtractArgs_noDup a1 _ hf ht | exact And.intro rfl rfl
    | .opaqueRef _ a1, t2, hf, ht => by cases t2 <;> first | exact wbExtractArgs_noDup a1 _ hf ht | exact And.intro rfl rfl
    | .closureRef _ a1, t2, hf, ht => by cases t2 <;> first | exact wbExtractArgs_noDup a1 _ hf ht | exact And.intro rfl rfl
    | .dynTrait (.mk _ _ a1 ab1) l1, t2, hf, ht => by
      cases t2 <;> try exact And.intro rfl rfl
      rename_i p2 l2; cases p2 with | mk _ _ a2 ab2 =>
      let hf12 := wbNoDup_append_left hf
      let ha := wbExtractArgs_noDup a1 a2 (wbNoDup_append_right hf12) (wbNoDup_append_left ht)
      let hb := wbExtractAb_noDup ab1 ab2 (wbNoDup_append_right hf) (wbNoDup_append_right ht)
      let ka := wbExtractArgs_keys a1 a2; let kb := wbExtractAb_keys ab1 ab2
      have hmid : wbNoDup ((wbExtractArgs a1 a2).1.map Prod.fst ++ (wbExtractAb ab1 ab2).1.map Prod.fst) = true :=
        wbNoDup_sub_append ha.1 hb.1 ka.1 kb.1 (fun x mx my => wbNoDup_disjoint hf x (List.mem_append_right _ mx) my)
      exact And.intro (by
        dsimp only [wbExtractTy, wbPairApp]; rw [List.map_append, List.map_append]
        have hk23 : forall x, List.Mem x ((wbExtractArgs a1 a2).1.map Prod.fst ++ (wbExtractAb ab1 ab2).1.map Prod.fst) ->
            List.Mem x (wbCollectFvarsArgs a1 ++ wbCollectFvarsAb ab1) := fun x m => by
          cases List.mem_append.mp m with
          | inl m1 => exact List.mem_append_left _ (ka.1 x m1)
          | inr m2 => exact List.mem_append_right _ (kb.1 x m2)
        have hdj : forall x, List.Mem x (wbFvarLt l1) -> List.Mem x (wbCollectFvarsArgs a1 ++ wbCollectFvarsAb ab1) -> False := fun x mx m23 => by
          cases List.mem_append.mp m23 with
          | inl m1 => exact wbNoDup_disjoint hf12 x mx m1
          | inr m2 => exact wbNoDup_disjoint hf x (List.mem_append_left _ mx) m2
        exact wbNoDup_sub_append (wbExtractLt_noDup l1 l2) hmid (wbExtractLt_keys l1 l2) hk23 hdj)
        (by dsimp only [wbExtractTy, wbPairApp, List.nil_append]; rw [List.map_append]; exact wbNoDup_sub_append ha.2 hb.2 ka.2 kb.2 (wbNoDup_disjoint ht))
    | .fnPtr _ ps1 r1, t2, hf, ht => by
      cases t2 <;> try exact And.intro rfl rfl
      rename_i _ ps2 r2
      let hp := wbExtractTys_noDup ps1 ps2 (wbNoDup_append_left hf) (wbNoDup_append_left ht)
      let hr := wbExtractTy_noDup r1 r2 (wbNoDup_append_right hf) (wbNoDup_append_right ht)
      let kp := wbExtractTys_keys ps1 ps2; let kr := wbExtractTy_keys r1 r2
      exact And.intro (by dsimp only [wbExtractTy, wbPairApp]; rw [List.map_append]; exact wbNoDup_sub_append hp.1 hr.1 kp.1 kr.1 (wbNoDup_disjoint hf))
        (by dsimp only [wbExtractTy, wbPairApp]; rw [List.map_append]; exact wbNoDup_sub_append hp.2 hr.2 kp.2 kr.2 (wbNoDup_disjoint ht))
  theorem wbExtractTys_noDup : forall t1 t2,
      wbNoDup (wbCollectFvarsTys t1) = true -> wbNoDup (wbCollectTvarsTys t1) = true ->
      wbNoDup ((wbExtractTys t1 t2).1.map Prod.fst) = true /\ wbNoDup ((wbExtractTys t1 t2).2.map Prod.fst) = true
    | [], _, _, _ => And.intro rfl rfl
    | t1 :: r1, t2, hf, ht => by
      cases t2 with | nil => exact And.intro rfl rfl | cons b2 r2 =>
      let h1 := wbExtractTy_noDup t1 b2 (wbNoDup_append_left hf) (wbNoDup_append_left ht)
      let h2 := wbExtractTys_noDup r1 r2 (wbNoDup_append_right hf) (wbNoDup_append_right ht)
      let k1 := wbExtractTy_keys t1 b2; let k2 := wbExtractTys_keys r1 r2
      exact And.intro (by dsimp only [wbExtractTys, wbPairApp]; rw [List.map_append]; exact wbNoDup_sub_append h1.1 h2.1 k1.1 k2.1 (wbNoDup_disjoint hf))
        (by dsimp only [wbExtractTys, wbPairApp]; rw [List.map_append]; exact wbNoDup_sub_append h1.2 h2.2 k1.2 k2.2 (wbNoDup_disjoint ht))
end

section
variable (nL nT : Nat) (fl : Nat -> Lt) (ft : Nat -> Ty)
mutual
  theorem wbExtractArg_sound : forall d a1 a2,
      wbArgAlwaysApp nL nT d a1 = true -> wbSkelArg a1 a2 ->
      (forall k l, List.Mem (k, l) (wbExtractArg a1 a2).1 -> fl k = l) ->
      (forall v u, List.Mem (v, u) (wbExtractArg a1 a2).2 -> ft v = u) ->
      mapItemArg fl ft a1 = a2
    | d, .lt l1, a2, ha, hs, hl, _ => by
      cases a2 with
      | lt l2 => exact congrArg GenericArg.lt (wbExtractLt_sound nL d fl ha (by simp only [wbSkelArg] at hs; exact hs) hl)
      | _ => simp only [wbSkelArg] at hs
    | d, .ty t1, a2, ha, hs, hl, ht => by
      cases a2 with
      | ty t2 => exact congrArg GenericArg.ty (wbExtractTy_sound d t1 t2 ha (by simp only [wbSkelArg] at hs; exact hs) hl ht)
      | _ => simp only [wbSkelArg] at hs
    | _, .const _, a2, _, hs, _, _ => by
      cases a2 with
      | const _ => simp only [wbSkelArg] at hs; exact congrArg GenericArg.const hs
      | _ => simp only [wbSkelArg] at hs
  theorem wbExtractArgs_sound : forall d a1 a2,
      wbArgsAlwaysApp nL nT d a1 = true -> wbSkelArgs a1 a2 ->
      (forall k l, List.Mem (k, l) (wbExtractArgs a1 a2).1 -> fl k = l) ->
      (forall v u, List.Mem (v, u) (wbExtractArgs a1 a2).2 -> ft v = u) ->
      mapItemArgs fl ft a1 = a2
    | _, [], a2, _, hs, _, _ => by cases a2 with | nil => rfl | cons _ _ => simp only [wbSkelArgs] at hs
    | d, a1 :: r1, a2, ha, hs, hl, ht => by
      cases a2 with
      | nil => simp only [wbSkelArgs] at hs
      | cons b2 r2 =>
        simp only [wbSkelArgs] at hs; let .intro ha1 ha2 := wbAnd_true ha
        change mapItemArg fl ft a1 :: mapItemArgs fl ft r1 = b2 :: r2
        rw [wbExtractArg_sound d a1 b2 ha1 hs.1 (fun k l m => hl k l (List.mem_append_left _ m)) (fun v u m => ht v u (List.mem_append_left _ m)),
            wbExtractArgs_sound d r1 r2 ha2 hs.2 (fun k l m => hl k l (List.mem_append_right _ m)) (fun v u m => ht v u (List.mem_append_right _ m))]
  theorem wbExtractAb_sound : forall d a1 a2,
      wbAbAlwaysApp nL nT d a1 = true -> wbSkelAb a1 a2 ->
      (forall k l, List.Mem (k, l) (wbExtractAb a1 a2).1 -> fl k = l) ->
      (forall v u, List.Mem (v, u) (wbExtractAb a1 a2).2 -> ft v = u) ->
      mapItemAb fl ft a1 = a2
    | _, [], a2, _, hs, _, _ => by cases a2 with | nil => rfl | cons _ _ => simp only [wbSkelAb] at hs
    | d, .mk q1 a1 u1 :: r1, a2, ha, hs, hl, ht => by
      cases a2 with
      | nil => simp only [wbSkelAb] at hs
      | cons b2 r2 =>
        cases b2 with | mk q2 a2 u2 =>
        simp only [wbSkelAb] at hs; let .intro ha1 ha2 := wbAnd_true ha
        change AssocBinding.mk q1 a1 (mapItemTy fl ft u1) :: mapItemAb fl ft r1 = AssocBinding.mk q2 a2 u2 :: r2
        rw [hs.1, hs.2.1,
            wbExtractTy_sound d u1 u2 ha1 hs.2.2.1 (fun k l m => hl k l (List.mem_append_left _ m)) (fun v u m => ht v u (List.mem_append_left _ m)),
            wbExtractAb_sound d r1 r2 ha2 hs.2.2.2 (fun k l m => hl k l (List.mem_append_right _ m)) (fun v u m => ht v u (List.mem_append_right _ m))]
  theorem wbExtractTy_sound : forall d t1 t2,
      wbTyAlwaysApp nL nT d t1 = true -> wbSkelTy t1 t2 ->
      (forall k l, List.Mem (k, l) (wbExtractTy t1 t2).1 -> fl k = l) ->
      (forall v u, List.Mem (v, u) (wbExtractTy t1 t2).2 -> ft v = u) ->
      mapItemTy fl ft t1 = t2
    | _, .tvar v, tgt, _, _, _, ht => ht v tgt (List.Mem.head [])
    | _, .proj .., _, ha, _, _, _ => nomatch ha
    | _, .prim _, t2, _, hs, _, _ => by
      cases t2 with | prim _ => simp only [wbSkelTy] at hs; exact congrArg Ty.prim hs | _ => simp only [wbSkelTy] at hs
    | d, .ref l1 m1 u1, t2, ha, hs, hl, ht => by
      cases t2 with
      | ref l2 m2 u2 =>
        simp only [wbSkelTy] at hs; let .intro ha1 ha2 := wbAnd_true ha
        change Ty.ref (substFvarLt fl l1) m1 (mapItemTy fl ft u1) = Ty.ref l2 m2 u2
        rw [wbExtractLt_sound nL d fl ha1 hs.1 (fun k l m => hl k l (List.mem_append_left _ m)), hs.2.1,
            wbExtractTy_sound d u1 u2 ha2 hs.2.2 (fun k l m => hl k l (List.mem_append_right _ m)) (fun v u m => ht v u (List.mem_append_right _ m))]
      | _ => simp only [wbSkelTy] at hs
    | d, .rawPtr m1 u1, t2, ha, hs, hl, ht => by
      cases t2 with
      | rawPtr m2 u2 =>
        simp only [wbSkelTy] at hs; change Ty.rawPtr m1 (mapItemTy fl ft u1) = Ty.rawPtr m2 u2
        rw [hs.1, wbExtractTy_sound d u1 u2 ha hs.2 hl ht]
      | _ => simp only [wbSkelTy] at hs
    | d, .adt i1 a1, t2, ha, hs, hl, ht => by
      cases t2 with
      | adt i2 a2 =>
        simp only [wbSkelTy] at hs; change Ty.adt i1 (mapItemArgs fl ft a1) = Ty.adt i2 a2
        rw [hs.1, wbExtractArgs_sound d a1 a2 ha hs.2 hl ht]
      | _ => simp only [wbSkelTy] at hs
    | d, .opaqueRef i1 a1, t2, ha, hs, hl, ht => by
      cases t2 with
      | opaqueRef i2 a2 =>
        simp only [wbSkelTy] at hs; change Ty.opaqueRef i1 (mapItemArgs fl ft a1) = Ty.opaqueRef i2 a2
        rw [hs.1, wbExtractArgs_sound d a1 a2 ha hs.2 hl ht]
      | _ => simp only [wbSkelTy] at hs
    | d, .closureRef i1 a1, t2, ha, hs, hl, ht => by
      cases t2 with
      | closureRef i2 a2 =>
        simp only [wbSkelTy] at hs; change Ty.closureRef i1 (mapItemArgs fl ft a1) = Ty.closureRef i2 a2
        rw [hs.1, wbExtractArgs_sound d a1 a2 ha hs.2 hl ht]
      | _ => simp only [wbSkelTy] at hs
    | d, .dynTrait (.mk b1 t1 a1 ab1) l1, t2, ha, hs, hl, ht => by
      cases t2 with
      | dynTrait p2 l2 =>
        cases p2 with | mk b2 t2 a2 ab2 =>
        simp only [wbSkelTy] at hs
        let .intro hb ha := wbAnd_true ha; let .intro hl0 ha := wbAnd_true ha; let .intro ha1 ha2 := wbAnd_true ha
        cases b1 with | mk k1 g1 =>
        cases g1 with | cons _ _ => exact nomatch hb | nil =>
        change Ty.dynTrait (.mk (.mk k1 []) t1 (mapItemArgs fl ft a1) (mapItemAb fl ft ab1)) (substFvarLt fl l1) = Ty.dynTrait (.mk b2 t2 a2 ab2) l2
        rw [hs.1, hs.2.1,
            wbExtractLt_sound nL d fl hl0 hs.2.2.1 (fun k l m => hl k l (List.mem_append_left _ m)),
            wbExtractArgs_sound (d + k1) a1 a2 ha1 hs.2.2.2.1
              (fun k l m => hl k l (List.mem_append_right _ (List.mem_append_left _ m)))
              (fun v u m => ht v u (List.mem_append_right _ (List.mem_append_left _ m))),
            wbExtractAb_sound (d + k1) ab1 ab2 ha2 hs.2.2.2.2
              (fun k l m => hl k l (List.mem_append_right _ (List.mem_append_right _ m)))
              (fun v u m => ht v u (List.mem_append_right _ (List.mem_append_right _ m)))]
      | _ => simp only [wbSkelTy] at hs
    | d, .fnPtr b1 ps1 r1, t2, ha, hs, hl, ht => by
      cases t2 with
      | fnPtr b2 ps2 r2 =>
        simp only [wbSkelTy] at hs
        let .intro hb ha := wbAnd_true ha; let .intro ha1 ha2 := wbAnd_true ha
        cases b1 with | mk k1 g1 =>
        cases g1 with | cons _ _ => exact nomatch hb | nil =>
        change Ty.fnPtr (.mk k1 []) (mapItemTys fl ft ps1) (mapItemTy fl ft r1) = Ty.fnPtr b2 ps2 r2
        rw [hs.1,
            wbExtractTys_sound (d + k1) ps1 ps2 ha1 hs.2.1
              (fun k l m => hl k l (List.mem_append_left _ m)) (fun v u m => ht v u (List.mem_append_left _ m)),
            wbExtractTy_sound (d + k1) r1 r2 ha2 hs.2.2
              (fun k l m => hl k l (List.mem_append_right _ m)) (fun v u m => ht v u (List.mem_append_right _ m))]
      | _ => simp only [wbSkelTy] at hs
  theorem wbExtractTys_sound : forall d t1 t2,
      wbTysAlwaysApp nL nT d t1 = true -> wbSkelTys t1 t2 ->
      (forall k l, List.Mem (k, l) (wbExtractTys t1 t2).1 -> fl k = l) ->
      (forall v u, List.Mem (v, u) (wbExtractTys t1 t2).2 -> ft v = u) ->
      mapItemTys fl ft t1 = t2
    | _, [], t2, _, hs, _, _ => by cases t2 with | nil => rfl | cons _ _ => simp only [wbSkelTys] at hs
    | d, t1 :: r1, t2, ha, hs, hl, ht => by
      cases t2 with
      | nil => simp only [wbSkelTys] at hs
      | cons b2 r2 =>
        simp only [wbSkelTys] at hs; let .intro ha1 ha2 := wbAnd_true ha
        change mapItemTy fl ft t1 :: mapItemTys fl ft r1 = b2 :: r2
        rw [wbExtractTy_sound d t1 b2 ha1 hs.1 (fun k l m => hl k l (List.mem_append_left _ m)) (fun v u m => ht v u (List.mem_append_left _ m)),
            wbExtractTys_sound d r1 r2 ha2 hs.2 (fun k l m => hl k l (List.mem_append_right _ m)) (fun v u m => ht v u (List.mem_append_right _ m))]
end
end

section
variable (l1 l2 : List Lt) (t1 t2 : List Ty)
mutual
  theorem wbSkelArg_subst_inv : forall a, wbArgNoProj a = true ->
      wbSkelArg (substItemArg l1 t1 a) (substItemArg l2 t2 a) ->
      forall v, List.Mem v (wbCollectTvarsArg a) -> wbSkelTy (listGet t1 v (.tvar v)) (listGet t2 v (.tvar v))
    | .lt _, _, _, _, m | .const _, _, _, _, m => nomatch m
    | .ty t, hp, hs, v, m => by
      simp only [substItemArg, mapAstArg, wbSkelArg] at hs; exact wbSkelTy_subst_inv t hp hs v m
  theorem wbSkelArgs_subst_inv : forall xs, wbArgsNoProj xs = true ->
      wbSkelArgs (substItemArgs l1 t1 xs) (substItemArgs l2 t2 xs) ->
      forall v, List.Mem v (wbCollectTvarsArgs xs) -> wbSkelTy (listGet t1 v (.tvar v)) (listGet t2 v (.tvar v))
    | [], _, _, _, m => nomatch m
    | a :: r, hp, hs, v, m => by
      simp only [substItemArgs, mapAstArgs, wbSkelArgs] at hs
      let .intro p1 p2 := wbAnd_true hp
      cases List.mem_append.mp m with
      | inl m1 => exact wbSkelArg_subst_inv a p1 hs.1 v m1
      | inr m2 => exact wbSkelArgs_subst_inv r p2 hs.2 v m2
  theorem wbSkelAb_subst_inv : forall xs, wbAbNoProj xs = true ->
      wbSkelAb (substItemABinds l1 t1 xs) (substItemABinds l2 t2 xs) ->
      forall v, List.Mem v (wbCollectTvarsAb xs) -> wbSkelTy (listGet t1 v (.tvar v)) (listGet t2 v (.tvar v))
    | [], _, _, _, m => nomatch m
    | .mk _ _ u :: r, hp, hs, v, m => by
      simp only [substItemABinds, mapAstABinds, mapAstABind, wbSkelAb] at hs
      let .intro p1 p2 := wbAnd_true hp
      cases List.mem_append.mp m with
      | inl m1 => exact wbSkelTy_subst_inv u p1 hs.2.2.1 v m1
      | inr m2 => exact wbSkelAb_subst_inv r p2 hs.2.2.2 v m2
  theorem wbSkelTy_subst_inv : forall t, wbTyNoProj t = true ->
      wbSkelTy (substItemTy l1 t1 t) (substItemTy l2 t2 t) ->
      forall v, List.Mem v (wbCollectTvarsTy t) -> wbSkelTy (listGet t1 v (.tvar v)) (listGet t2 v (.tvar v))
    | .prim _, _, _, _, m => nomatch m
    | .tvar k, _, hs, v, m => by cases m with | head => exact hs | tail _ mt => exact nomatch mt
    | .ref _ _ u, hp, hs, v, m => by
      simp only [substItemTy, mapAstTy, wbSkelTy] at hs; exact wbSkelTy_subst_inv u hp hs.2.2 v m
    | .rawPtr _ u, hp, hs, v, m => by
      simp only [substItemTy, mapAstTy, wbSkelTy] at hs; exact wbSkelTy_subst_inv u hp hs.2 v m
    | .adt _ xs, hp, hs, v, m => by
      simp only [substItemTy, mapAstTy, wbSkelTy] at hs; exact wbSkelArgs_subst_inv xs hp hs.2 v m
    | .opaqueRef _ xs, hp, hs, v, m => by
      simp only [substItemTy, mapAstTy, wbSkelTy] at hs; exact wbSkelArgs_subst_inv xs hp hs.2 v m
    | .closureRef _ xs, hp, hs, v, m => by
      simp only [substItemTy, mapAstTy, wbSkelTy] at hs; exact wbSkelArgs_subst_inv xs hp hs.2 v m
    | .proj .., hp, _, _, _ => nomatch hp
    | .dynTrait (.mk _ _ ta ab) _, hp, hs, v, m => by
      simp only [substItemTy, mapAstTy, mapAstPTR, wbSkelTy] at hs
      let .intro p1 p2 := wbAnd_true hp
      cases List.mem_append.mp m with
      | inl m1 => exact wbSkelArgs_subst_inv ta p1 hs.2.2.2.1 v m1
      | inr m2 => exact wbSkelAb_subst_inv ab p2 hs.2.2.2.2 v m2
    | .fnPtr _ ps r, hp, hs, v, m => by
      simp only [substItemTy, mapAstTy, wbSkelTy] at hs
      let .intro p1 p2 := wbAnd_true hp
      cases List.mem_append.mp m with
      | inl m1 => exact wbSkelTys_subst_inv ps p1 hs.2.1 v m1
      | inr m2 => exact wbSkelTy_subst_inv r p2 hs.2.2 v m2
  theorem wbSkelTys_subst_inv : forall ts, wbTysNoProj ts = true ->
      wbSkelTys (substItemTys l1 t1 ts) (substItemTys l2 t2 ts) ->
      forall v, List.Mem v (wbCollectTvarsTys ts) -> wbSkelTy (listGet t1 v (.tvar v)) (listGet t2 v (.tvar v))
    | [], _, _, _, m => nomatch m
    | t :: r, hp, hs, v, m => by
      simp only [substItemTys, mapAstTys, wbSkelTys] at hs
      let .intro p1 p2 := wbAnd_true hp
      cases List.mem_append.mp m with
      | inl m1 => exact wbSkelTy_subst_inv t p1 hs.1 v m1
      | inr m2 => exact wbSkelTys_subst_inv r p2 hs.2 v m2
end
end

def wbSelectLtAt (xs : List Lt) : List Nat -> List Lt | [] => [] | k :: r => listGet xs k (.fvar k) :: wbSelectLtAt xs r
def wbSelectTyAt (xs : List Ty) : List Nat -> List Ty | [] => [] | v :: r => listGet xs v (.tvar v) :: wbSelectTyAt xs r

def wbExtractLts : List Lt -> List Lt -> List (Prod Nat Lt)
  | l1 :: r1, l2 :: r2 => wbExtractLt l1 l2 ++ wbExtractLts r1 r2
  | _, _ => []

theorem wbExtractLts_keys : forall l1 l2 k, List.Mem k ((wbExtractLts l1 l2).map Prod.fst) -> List.Mem k (wbCollectFvarsLts l1)
  | l1 :: r1, l2 :: r2, k, m => by
    dsimp only [wbExtractLts] at m; rw [List.map_append] at m
    cases List.mem_append.mp m with
    | inl m1 => exact List.mem_append_left _ (wbExtractLt_keys l1 l2 k m1)
    | inr m2 => exact List.mem_append_right _ (wbExtractLts_keys r1 r2 k m2)
  | [], _, _, m | _ :: _, [], _, m => nomatch m

theorem wbExtractLts_noDup : forall l1 l2, wbNoDup (wbCollectFvarsLts l1) = true -> wbNoDup ((wbExtractLts l1 l2).map Prod.fst) = true
  | l1 :: r1, l2 :: r2, hf => by
    dsimp only [wbExtractLts]; rw [List.map_append]
    exact wbNoDup_sub_append (wbExtractLt_noDup l1 l2) (wbExtractLts_noDup r1 r2 (wbNoDup_append_right hf))
      (wbExtractLt_keys l1 l2) (wbExtractLts_keys r1 r2) (wbNoDup_disjoint hf)
  | [], _, _ | _ :: _, [], _ => rfl

theorem wbExtractLts_sound (nL : Nat) (fl : Nat -> Lt) :
    forall (is_ : List Nat) (thL rhL : List Lt),
      (forall k, List.Mem k is_ -> wbLtIsParam nL (listGet thL k (.fvar k)) = true) ->
      (forall j l, List.Mem (j, l) (wbExtractLts (wbSelectLtAt thL is_) (wbSelectLtAt rhL is_)) -> fl j = l) ->
      forall k, List.Mem k is_ -> substFvarLt fl (listGet thL k (.fvar k)) = listGet rhL k (.fvar k)
  | [], _, _, _, _, _, m => nomatch m
  | idx :: r, thL, rhL, hp, hag, k, m => by
    cases m with
    | head =>
      have hk := hp idx (List.Mem.head r)
      cases hth : listGet thL idx (.fvar idx) with
      | static | fnBody | bvar _ => rw [hth] at hk; exact nomatch hk
      | fvar j => exact hag j (listGet rhL idx (.fvar idx)) (by dsimp only [wbSelectLtAt, wbExtractLts, wbExtractLt]; rw [hth]; exact List.Mem.head _)
    | tail _ mt =>
      exact wbExtractLts_sound nL fl r thL rhL (fun x mx => hp x (List.Mem.tail _ mx))
        (fun j l ml => hag j l (by dsimp only [wbSelectLtAt, wbExtractLts]; exact List.mem_append_right _ ml)) k mt

theorem wbExtractTys_sel_sound (nL nT : Nat) (fl : Nat -> Lt) (ft : Nat -> Ty) :
    forall (is_ : List Nat) (thT rhT : List Ty),
      (forall v, List.Mem v is_ -> wbTyAlwaysApp nL nT 0 (listGet thT v (.tvar v)) = true) ->
      (forall v, List.Mem v is_ -> wbSkelTy (listGet thT v (.tvar v)) (listGet rhT v (.tvar v))) ->
      (forall j l, List.Mem (j, l) (wbExtractTys (wbSelectTyAt thT is_) (wbSelectTyAt rhT is_)).1 -> fl j = l) ->
      (forall w u, List.Mem (w, u) (wbExtractTys (wbSelectTyAt thT is_) (wbSelectTyAt rhT is_)).2 -> ft w = u) ->
      forall v, List.Mem v is_ -> mapItemTy fl ft (listGet thT v (.tvar v)) = listGet rhT v (.tvar v)
  | [], _, _, _, _, _, _, _, m => nomatch m
  | idx :: r, thT, rhT, ha, hs, hl, ht, v, m => by
    cases m with
    | head =>
      exact wbExtractTy_sound nL nT fl ft 0 _ _ (ha idx (List.Mem.head r)) (hs idx (List.Mem.head r))
        (fun j l ml => hl j l (by dsimp only [wbSelectTyAt, wbExtractTys, wbPairApp]; exact List.mem_append_left _ ml))
        (fun w u mu => ht w u (by dsimp only [wbSelectTyAt, wbExtractTys, wbPairApp]; exact List.mem_append_left _ mu))
    | tail _ mt =>
      exact wbExtractTys_sel_sound nL nT fl ft r thT rhT
        (fun x mx => ha x (List.Mem.tail _ mx)) (fun x mx => hs x (List.Mem.tail _ mx))
        (fun j l ml => hl j l (by dsimp only [wbSelectTyAt, wbExtractTys, wbPairApp]; exact List.mem_append_right _ ml))
        (fun w u mu => ht w u (by dsimp only [wbSelectTyAt, wbExtractTys, wbPairApp]; exact List.mem_append_right _ mu)) v mt

private theorem wbLtAlwaysApp_bound (nL : Nat) : forall d l, wbLtAlwaysApp nL d l = true -> forall k, List.Mem k (wbFvarLt l) -> k < nL
  | _, .fvar k, h, _, m => by cases m with | head => exact Nat.blt_eq.mp h | tail _ mt => exact nomatch mt
  | _, .bvar _, _, _, m | _, .static, _, _, m | _, .fnBody, _, _, m => nomatch m

section
variable (nL nT : Nat)
mutual
  theorem wbArgAlwaysApp_bound : forall d a, wbArgAlwaysApp nL nT d a = true ->
      (forall k, List.Mem k (wbCollectFvarsArg a) -> k < nL) /\ (forall v, List.Mem v (wbCollectTvarsArg a) -> v < nT)
    | d, .lt l, h => And.intro (wbLtAlwaysApp_bound nL d l h) (fun _ m => nomatch m)
    | d, .ty t, h => wbTyAlwaysApp_bound d t h
    | _, .const _, _ => And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
  theorem wbArgsAlwaysApp_bound : forall d xs, wbArgsAlwaysApp nL nT d xs = true ->
      (forall k, List.Mem k (wbCollectFvarsArgs xs) -> k < nL) /\ (forall v, List.Mem v (wbCollectTvarsArgs xs) -> v < nT)
    | _, [], _ => And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | d, a :: r, h =>
      let .intro h1 h2 := wbAnd_true h; let r1 := wbArgAlwaysApp_bound d a h1; let r2 := wbArgsAlwaysApp_bound d r h2
      And.intro (fun k m => match List.mem_append.mp m with | .inl m1 => r1.1 k m1 | .inr m2 => r2.1 k m2)
        (fun v m => match List.mem_append.mp m with | .inl m1 => r1.2 v m1 | .inr m2 => r2.2 v m2)
  theorem wbAbAlwaysApp_bound : forall d xs, wbAbAlwaysApp nL nT d xs = true ->
      (forall k, List.Mem k (wbCollectFvarsAb xs) -> k < nL) /\ (forall v, List.Mem v (wbCollectTvarsAb xs) -> v < nT)
    | _, [], _ => And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | d, .mk _ _ u :: r, h =>
      let .intro h1 h2 := wbAnd_true h; let r1 := wbTyAlwaysApp_bound d u h1; let r2 := wbAbAlwaysApp_bound d r h2
      And.intro (fun k m => match List.mem_append.mp m with | .inl m1 => r1.1 k m1 | .inr m2 => r2.1 k m2)
        (fun v m => match List.mem_append.mp m with | .inl m1 => r1.2 v m1 | .inr m2 => r2.2 v m2)
  theorem wbTyAlwaysApp_bound : forall d t, wbTyAlwaysApp nL nT d t = true ->
      (forall k, List.Mem k (wbCollectFvarsTy t) -> k < nL) /\ (forall v, List.Mem v (wbCollectTvarsTy t) -> v < nT)
    | _, .prim _, _ => And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | _, .tvar _, h => And.intro (fun _ m => nomatch m) (fun _ m => by cases m with | head => exact Nat.blt_eq.mp h | tail _ mt => exact nomatch mt)
    | d, .ref l _ u, h =>
      let .intro h1 h2 := wbAnd_true h; let r2 := wbTyAlwaysApp_bound d u h2
      And.intro (fun k m => match List.mem_append.mp m with | .inl m1 => wbLtAlwaysApp_bound nL d l h1 k m1 | .inr m2 => r2.1 k m2) r2.2
    | d, .rawPtr _ u, h => wbTyAlwaysApp_bound d u h
    | d, .adt _ xs, h | d, .opaqueRef _ xs, h | d, .closureRef _ xs, h => wbArgsAlwaysApp_bound d xs h
    | _, .proj .., h => nomatch h
    | d, .dynTrait (.mk bd _ ta ab) l, h =>
      let .intro _ h := wbAnd_true h; let .intro hl h := wbAnd_true h; let .intro ha hb := wbAnd_true h
      let ra := wbArgsAlwaysApp_bound (d + bd.arity) ta ha; let rb := wbAbAlwaysApp_bound (d + bd.arity) ab hb
      And.intro
        (fun k m => match List.mem_append.mp m with
          | .inl m12 => match List.mem_append.mp m12 with | .inl m1 => wbLtAlwaysApp_bound nL d l hl k m1 | .inr m2 => ra.1 k m2
          | .inr m3 => rb.1 k m3)
        (fun v m => match List.mem_append.mp m with | .inl m1 => ra.2 v m1 | .inr m2 => rb.2 v m2)
    | d, .fnPtr bd ps r, h =>
      let .intro _ h := wbAnd_true h; let .intro hp hr := wbAnd_true h
      let rp := wbTysAlwaysApp_bound (d + bd.arity) ps hp; let rr := wbTyAlwaysApp_bound (d + bd.arity) r hr
      And.intro (fun k m => match List.mem_append.mp m with | .inl m1 => rp.1 k m1 | .inr m2 => rr.1 k m2)
        (fun v m => match List.mem_append.mp m with | .inl m1 => rp.2 v m1 | .inr m2 => rr.2 v m2)
  theorem wbTysAlwaysApp_bound : forall d ts, wbTysAlwaysApp nL nT d ts = true ->
      (forall k, List.Mem k (wbCollectFvarsTys ts) -> k < nL) /\ (forall v, List.Mem v (wbCollectTvarsTys ts) -> v < nT)
    | _, [], _ => And.intro (fun _ m => nomatch m) (fun _ m => nomatch m)
    | d, t :: r, h =>
      let .intro h1 h2 := wbAnd_true h; let r1 := wbTyAlwaysApp_bound d t h1; let r2 := wbTysAlwaysApp_bound d r h2
      And.intro (fun k m => match List.mem_append.mp m with | .inl m1 => r1.1 k m1 | .inr m2 => r2.1 k m2)
        (fun v m => match List.mem_append.mp m with | .inl m1 => r1.2 v m1 | .inr m2 => r2.2 v m2)
end
end

theorem wbLiftFromSubst (gen spec : ImplDef) {S : Ty} {gargs : List GenericArg}
    {thL rhL : List Lt} {thT rhT : List Ty}
    (hgenS : substItemTy thL thT gen.selfTy = spec.selfTy)
    (hgenA : substItemArgs thL thT gen.targs = spec.targs)
    (hnpS : wbTyNoProj gen.selfTy = true) (hnpA : wbArgsNoProj gen.targs = true)
    (hngS : wbTyNoGuards gen.selfTy = true) (hngA : wbArgsNoGuards gen.targs = true)
    (hActL : forall k, List.Mem k (wbDedup (wbCollectFvarsTy gen.selfTy ++ wbCollectFvarsArgs gen.targs)) ->
      wbLtIsParam spec.arityLt (listGet thL k (.fvar k)) = true)
    (hActT : forall v, List.Mem v (wbDedup (wbCollectTvarsTy gen.selfTy ++ wbCollectTvarsArgs gen.targs)) ->
      wbTyAlwaysApp spec.arityLt spec.arityTy 0 (listGet thT v (.tvar v)) = true)
    (hNdL : wbNoDup (wbCollectFvarsLts (wbSelectLtAt thL (wbDedup (wbCollectFvarsTy gen.selfTy ++ wbCollectFvarsArgs gen.targs))) ++
      wbCollectFvarsTys (wbSelectTyAt thT (wbDedup (wbCollectTvarsTy gen.selfTy ++ wbCollectTvarsArgs gen.targs)))) = true)
    (hNdT : wbNoDup (wbCollectTvarsTys (wbSelectTyAt thT (wbDedup (wbCollectTvarsTy gen.selfTy ++ wbCollectTvarsArgs gen.targs)))) = true)
    (hRhoS : substItemTy rhL rhT gen.selfTy = S) (hRhoA : substItemArgs rhL rhT gen.targs = gargs)
    (hSkS : wbSkelTy spec.selfTy S) (hSkA : wbSkelArgs spec.targs gargs) :
    exists sigL sigT, sigL.length = spec.arityLt /\ sigT.length = spec.arityTy /\
      substItemTy sigL sigT spec.selfTy = S /\ substItemArgs sigL sigT spec.targs = gargs := by
  let usedL := wbDedup (wbCollectFvarsTy gen.selfTy ++ wbCollectFvarsArgs gen.targs)
  let usedT := wbDedup (wbCollectTvarsTy gen.selfTy ++ wbCollectTvarsArgs gen.targs)
  let aThL := wbSelectLtAt thL usedL; let aRhL := wbSelectLtAt rhL usedL
  let aThT := wbSelectTyAt thT usedT; let aRhT := wbSelectTyAt rhT usedT
  let exL := wbExtractLts aThL aRhL; let exT := wbExtractTys aThT aRhT
  let pairsL := exL ++ exT.1; let pairsT := exT.2
  have hNdPairsL : wbNoDup (pairsL.map Prod.fst) = true := by
    dsimp only [pairsL]; rw [List.map_append]
    exact wbNoDup_sub_append (wbExtractLts_noDup aThL aRhL (wbNoDup_append_left hNdL))
      (wbExtractTys_noDup aThT aRhT (wbNoDup_append_right hNdL) hNdT).1
      (wbExtractLts_keys aThL aRhL) (wbExtractTys_keys aThT aRhT).1 (wbNoDup_disjoint hNdL)
  have hNdPairsT : wbNoDup (pairsT.map Prod.fst) = true :=
    (wbExtractTys_noDup aThT aRhT (wbNoDup_append_right hNdL) hNdT).2
  let sigL := wbBuildList pairsL .static 0 spec.arityLt
  let sigT := wbBuildList pairsT (.prim .unit) 0 spec.arityTy
  have hBoundL : forall j, List.Mem j (wbCollectFvarsLts aThL ++ wbCollectFvarsTys aThT) -> j < spec.arityLt := by
    have b1 : forall is_, (forall k, List.Mem k is_ -> wbLtIsParam spec.arityLt (listGet thL k (.fvar k)) = true) ->
        forall j, List.Mem j (wbCollectFvarsLts (wbSelectLtAt thL is_)) -> j < spec.arityLt := by
      intro is_; induction is_ with
      | nil => intro _ _ m; exact nomatch m
      | cons i r ih =>
        intro hi j m; dsimp only [wbSelectLtAt, wbCollectFvarsLts] at m
        cases List.mem_append.mp m with
        | inl m1 =>
          have hpi := hi i (List.Mem.head r)
          cases hli : listGet thL i (.fvar i) with
          | fvar q => rw [hli] at hpi m1; cases m1 with | head => exact Nat.blt_eq.mp hpi | tail _ mt => exact nomatch mt
          | static | fnBody | bvar _ => rw [hli] at m1; exact nomatch m1
        | inr m2 => exact ih (fun x mx => hi x (List.Mem.tail _ mx)) j m2
    have b2 : forall is_, (forall v, List.Mem v is_ -> wbTyAlwaysApp spec.arityLt spec.arityTy 0 (listGet thT v (.tvar v)) = true) ->
        forall j, List.Mem j (wbCollectFvarsTys (wbSelectTyAt thT is_)) -> j < spec.arityLt := by
      intro is_; induction is_ with
      | nil => intro _ _ m; exact nomatch m
      | cons i r ih =>
        intro hi j m; dsimp only [wbSelectTyAt, wbCollectFvarsTys] at m
        cases List.mem_append.mp m with
        | inl m1 => exact (wbTyAlwaysApp_bound spec.arityLt spec.arityTy 0 _ (hi i (List.Mem.head r))).1 j m1
        | inr m2 => exact ih (fun x mx => hi x (List.Mem.tail _ mx)) j m2
    intro j m; cases List.mem_append.mp m with | inl m1 => exact b1 usedL hActL j m1 | inr m2 => exact b2 usedT hActT j m2
  have hBoundT : forall w, List.Mem w (wbCollectTvarsTys aThT) -> w < spec.arityTy := by
    have b2 : forall is_, (forall v, List.Mem v is_ -> wbTyAlwaysApp spec.arityLt spec.arityTy 0 (listGet thT v (.tvar v)) = true) ->
        forall w, List.Mem w (wbCollectTvarsTys (wbSelectTyAt thT is_)) -> w < spec.arityTy := by
      intro is_; induction is_ with
      | nil => intro _ _ m; exact nomatch m
      | cons i r ih =>
        intro hi w m; dsimp only [wbSelectTyAt, wbCollectTvarsTys] at m
        cases List.mem_append.mp m with
        | inl m1 => exact (wbTyAlwaysApp_bound spec.arityLt spec.arityTy 0 _ (hi i (List.Mem.head r))).2 w m1
        | inr m2 => exact ih (fun x mx => hi x (List.Mem.tail _ mx)) w m2
    exact b2 usedT hActT
  have hAgL : forall j l, List.Mem (j, l) pairsL -> listGet sigL j (.fvar j) = l := by
    intro j l m
    have hjm : List.Mem j (wbCollectFvarsLts aThL ++ wbCollectFvarsTys aThT) := by
      cases List.mem_append.mp m with
      | inl m1 => exact List.mem_append_left _ (wbExtractLts_keys aThL aRhL j (List.mem_map.mpr (Exists.intro (j, l) (And.intro m1 rfl))))
      | inr m2 => exact List.mem_append_right _ ((wbExtractTys_keys aThT aRhT).1 j (List.mem_map.mpr (Exists.intro (j, l) (And.intro m2 rfl))))
    have hjlt := hBoundL j hjm; have hlk := wbLookup_of_noDup pairsL hNdPairsL j l m
    have hget : forall (xs : List Lt) (k : Nat) (d1 d2 : Lt), k < xs.length -> listGet xs k d1 = listGet xs k d2 := by
      intro xs; induction xs with
      | nil => intro _ _ _ h; exact False.elim (Nat.not_lt_zero _ h)
      | cons _ r ih => intro k d1 d2 hk; cases k with | zero => rfl | succ k' => exact ih k' d1 d2 (Nat.lt_of_succ_lt_succ hk)
    rw [hget sigL j (.fvar j) .static (by rw [wbBuildList_len]; exact hjlt), wbBuildList_get pairsL .static 0 spec.arityLt j hjlt, Nat.zero_add, hlk]
  have hAgT : forall w u, List.Mem (w, u) pairsT -> listGet sigT w (.tvar w) = u := by
    intro w u m
    have hwm : List.Mem w (wbCollectTvarsTys aThT) :=
      (wbExtractTys_keys aThT aRhT).2 w (List.mem_map.mpr (Exists.intro (w, u) (And.intro m rfl)))
    have hwlt := hBoundT w hwm; have hlk := wbLookup_of_noDup pairsT hNdPairsT w u m
    have hget : forall (xs : List Ty) (k : Nat) (d1 d2 : Ty), k < xs.length -> listGet xs k d1 = listGet xs k d2 := by
      intro xs; induction xs with
      | nil => intro _ _ _ h; exact False.elim (Nat.not_lt_zero _ h)
      | cons _ r ih => intro k d1 d2 hk; cases k with | zero => rfl | succ k' => exact ih k' d1 d2 (Nat.lt_of_succ_lt_succ hk)
    rw [hget sigT w (.tvar w) (.prim .unit) (by rw [wbBuildList_len]; exact hwlt), wbBuildList_get pairsT (.prim .unit) 0 spec.arityTy w hwlt, Nat.zero_add, hlk]
  have hSkInv : forall v, List.Mem v usedT -> wbSkelTy (listGet thT v (.tvar v)) (listGet rhT v (.tvar v)) := by
    intro v mv; rw [<- hgenS, <- hRhoS] at hSkS; rw [<- hgenA, <- hRhoA] at hSkA
    cases List.mem_append.mp (wbMem_of_dedup mv) with
    | inl m1 => exact wbSkelTy_subst_inv thL rhL thT rhT gen.selfTy hnpS hSkS v m1
    | inr m2 => exact wbSkelArgs_subst_inv thL rhL thT rhT gen.targs hnpA hSkA v m2
  have hL_ok := wbExtractLts_sound spec.arityLt (fun j => listGet sigL j (.fvar j)) usedL thL rhL hActL (fun j l ml => hAgL j l (List.mem_append_left _ ml))
  have hT_ok := wbExtractTys_sel_sound spec.arityLt spec.arityTy (fun j => listGet sigL j (.fvar j)) (fun w => listGet sigT w (.tvar w)) usedT thT rhT hActT hSkInv
    (fun j l ml => hAgL j l (List.mem_append_right _ ml)) hAgT
  refine Exists.intro sigL (Exists.intro sigT (And.intro (wbBuildList_len _ _ 0 _) (And.intro (wbBuildList_len _ _ 0 _) (And.intro ?_ ?_))))
  . rw [<- hgenS, <- hRhoS]
    change mapItemTy (fun j => listGet sigL j (.fvar j)) (fun w => listGet sigT w (.tvar w))
      (mapItemTy (fun k => listGet thL k (.fvar k)) (fun v => listGet thT v (.tvar v)) gen.selfTy) =
      mapItemTy (fun k => listGet rhL k (.fvar k)) (fun v => listGet rhT v (.tvar v)) gen.selfTy
    rw [mapItemTy_comp]
    exact mapItemTy_agree _ _ _ _ gen.selfTy
      (fun k mk => hL_ok k (wbDedup_mem (List.mem_append_left _ mk)))
      (fun v mv => hT_ok v (wbDedup_mem (List.mem_append_left _ mv))) hngS
  . rw [<- hgenA, <- hRhoA]
    change mapItemArgs (fun j => listGet sigL j (.fvar j)) (fun w => listGet sigT w (.tvar w))
      (mapItemArgs (fun k => listGet thL k (.fvar k)) (fun v => listGet thT v (.tvar v)) gen.targs) =
      mapItemArgs (fun k => listGet rhL k (.fvar k)) (fun v => listGet rhT v (.tvar v)) gen.targs
    rw [mapItemArgs_comp]
    exact mapItemArgs_agree _ _ _ _ gen.targs
      (fun k mk => hL_ok k (wbDedup_mem (List.mem_append_right _ mk)))
      (fun v mv => hT_ok v (wbDedup_mem (List.mem_append_right _ mv))) hngA

end MiniRustTy
