/-
  MiniRustTy.WallB.TraitSystem
  Zero-axiom computable Wall B erased resolution (`erasedEntailsSpecSafe`,
  `wallBResolveErased`, `wallBResolve`, `wallBAssocOwner`, `wallBAssocOf`),
  exact 5-field `wallBTraitSystem : TraitSystem P`, and headline Wall B
  coherence/uniqueness/disjointness theorems.
  Imports ONLY WallB.SpecOrder (zero Checker/Soundness imports).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallB.SpecOrder

namespace MiniRustTy

/- 1. Erased Delta, structural Sized, and `erasedEntailsSpecSafe` (`[]` axioms) -/
def eraseDelta (D : Delta) : List ErasedPred := erasePreds D

def wbEArgsTys : List ErasedArg -> List ErasedTy
  | [] => [] | .ty t :: r => t :: wbEArgsTys r | .const _ :: r => wbEArgsTys r

def wbSuperChain (P : Prog) (es : ErasedTy) (tgtTr : TraitId) (tgtEa : List ErasedArg) :
    Nat -> TraitId -> List ErasedArg -> Bool
  | 0, _, _ => false
  | fuel + 1, curTr, curEa =>
    match wbAnd (Nat.beq curTr tgtTr) (beqErasedArgs curEa tgtEa) with
    | true => true
    | false =>
      match arrGet? P.traits curTr with
      | none => false
      | some td =>
        let stys := wbEArgsTys curEa ++ [es]
        let sig : Nat -> ErasedTy := fun k => listGet stys k (.tvar k)
        wbAny (fun sup => match sup with
          | .mk (.mk 0 []) sid sargs [] =>
            wbSuperChain P es tgtTr tgtEa fuel sid (wbApplyEArgs sig (eraseArgs sargs))
          | .mk (.mk 0 []) _ _ (_ :: _) | .mk (.mk 0 (_ :: _)) _ _ _ | .mk (.mk (_ + 1) _) _ _ _ => false) td.supers

def wbEDImpliesTrait (P : Prog) (es : ErasedTy) (tr : TraitId) (ea : List ErasedArg) : ErasedPred -> Bool
  | .traitBound es0 tr0 ea0 =>
    match beqErasedTy es0 es with
    | false => false
    | true => wbSuperChain P es tr ea (P.traits.size + 1) tr0 ea0
  | .sized _ | .other => false

def erasedEntailsSized (P : Prog) (eD : List ErasedPred) : Nat -> ErasedTy -> Bool
  | 0, _ => false
  | fuel + 1, et =>
    match wbEPredIn (.sized et) eD with
    | true => true
    | false =>
      match et with
      | .prim .str | .dynTrait .. | .tvar _ | .proj .. | .opaqueRef .. | .closureRef .. => false
      | .prim .i32 | .prim .bool | .prim .unit | .ref .. | .rawPtr .. | .fnPtr .. => true
      | .adt aid eargs =>
        match arrGet? P.adts aid with
        | none => false
        | some ad =>
          let sig : Nat -> ErasedTy := fun k => listGet (wbEArgsTys eargs) k (.tvar k)
          wbAll (fun ft => erasedEntailsSized P eD fuel (wbApplyETy sig (eraseTy ft))) ad.fields

def erasedEntailsSpecSafe (P : Prog) (eD : List ErasedPred) : Nat -> ErasedPred -> Bool
  | 0, _ => false
  | _ + 1, .other => true
  | fuel + 1, .sized et => erasedEntailsSized P eD (fuel + 1) et
  | fuel + 1, .traitBound es tr ea =>
    match wbAny (wbEDImpliesTrait P es tr ea) eD with
    | true => true
    | false =>
      wbAny (fun im =>
        match wbAnd (wbNot im.isNeg) (Nat.beq im.traitId tr) with
        | false => false
        | true =>
          match matchErasedTy im.arityTy (eraseTy im.selfTy) es [] with
          | none => false
          | some e1 =>
            match matchErasedArgs im.arityTy (eraseArgs im.targs) ea e1 with
            | none => false
            | some e2 =>
              wbAll (fun c => erasedEntailsSpecSafe P eD fuel
                (wbApplyEPred (wbEnvLookup im.arityTy e2) (erasePred c))) im.clauses)
        P.impls.toList

/- 2. Computable Wall B candidates and lattice-minimum resolution (`[]` axioms) -/
def wallBCandClausesOk (P : Prog) (eD : List ErasedPred) (im : ImplDef) (e2 : List (Prod Nat ErasedTy)) : Bool :=
  wbAll (fun q =>
    match wbEPredIsSpec (erasePred q) with
    | false => true
    | true => erasedEntailsSpecSafe P eD 8 (wbApplyEPred (wbEnvLookup im.arityTy e2) (erasePred q))) im.clauses

def wallBCandidateBool (P : Prog) (eD : List ErasedPred) (es : ErasedTy)
    (tr : TraitId) (ea : List ErasedArg) (i : Nat) : Bool :=
  match Nat.blt i P.impls.size with
  | false => false
  | true =>
    let im := implAt P i
    match wbAnd (wbNot im.isNeg) (Nat.beq im.traitId tr) with
    | false => false
    | true =>
      match matchErasedTy im.arityTy (eraseTy im.selfTy) es [] with
      | none => false
      | some e1 =>
        match matchErasedArgs im.arityTy (eraseArgs im.targs) ea e1 with
        | none => false
        | some e2 => wallBCandClausesOk P eD im e2

def WallBCandidate (P : Prog) (eD : List ErasedPred) (es : ErasedTy)
    (tr : TraitId) (ea : List ErasedArg) (i : Nat) : Prop :=
  wallBCandidateBool P eD es tr ea i = true

def wallBCandidates (P : Prog) (eD : List ErasedPred) (es : ErasedTy)
    (tr : TraitId) (ea : List ErasedArg) : List Nat :=
  (rangeList 0 P.impls.size).filter (wallBCandidateBool P eD es tr ea)

def wallBIsMin (P : Prog) (ms : List Nat) (k : Nat) : Bool :=
  wbAll (fun j => wbOr (Nat.beq j k) (checkSpecLt P k j)) ms

def wallBFindMin (P : Prog) (ms : List Nat) : List Nat -> Option Nat
  | [] => none
  | k :: r => match wallBIsMin P ms k with | true => some k | false => wallBFindMin P ms r

def wallBResolveErased (P : Prog) (eD : List ErasedPred) (es : ErasedTy)
    (tr : TraitId) (ea : List ErasedArg) : Option Nat :=
  let ms := wallBCandidates P eD es tr ea
  wallBFindMin P ms ms

def wallBResolve (P : Prog) (G : Ctx) (D : Delta) (b : Bias)
    (selfTy : Ty) (tr : TraitId) (args : List GenericArg) : Option Nat :=
  let _ := (G, b)
  wallBResolveErased P (eraseDelta D) (eraseTy selfTy) tr (eraseArgs args)

/- 3. Zero-axiom erased unification, default-type inheritance, & opaqueness (`[]` axioms) -/
def wbShiftVar (ar off mf k : Nat) : Nat :=
  match Nat.blt k ar with | true => off + k | false => mf + k

def wbShiftETy (ar off mf : Nat) (t : ErasedTy) : ErasedTy :=
  wbApplyETy (fun k => .tvar (wbShiftVar ar off mf k)) t

def wbShiftEArgs (ar off mf : Nat) (xs : List ErasedArg) : List ErasedArg :=
  wbApplyEArgs (fun k => .tvar (wbShiftVar ar off mf k)) xs

def wbWalkETy (env : List (Prod Nat ErasedTy)) : Nat -> ErasedTy -> Option ErasedTy
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .tvar k =>
      match wbLookup env k with
      | none => some (.tvar k)
      | some u => wbWalkETy env fuel u
    | .prim _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => some t

def wbOccursList {a : Type} (f : a -> Option Bool) : List a -> Option Bool
  | [] => some false
  | x :: r =>
    match f x with
    | none => none | some true => some true | some false => wbOccursList f r

def wbOccursOr (o1 : Option Bool) (o2 : Unit -> Option Bool) : Option Bool :=
  match o1 with | some false => o2 () | none => none | some true => some true

def wbOccursETy (env : List (Prod Nat ErasedTy)) (k : Nat) : Nat -> ErasedTy -> Option Bool
  | 0, _ => none
  | fuel + 1, t =>
    let recF := wbOccursETy env k fuel
    let argF : ErasedArg -> Option Bool | .const _ => some false | .ty u => recF u
    let abF : ErasedAbind -> Option Bool | (_, (_, u)) => recF u
    match wbWalkETy env (fuel + 1) t with
    | none => none
    | some (.tvar j) => some (Nat.beq j k)
    | some (.prim _) => some false
    | some (.ref _ u) | some (.rawPtr _ u) => recF u
    | some (.adt _ a) | some (.opaqueRef _ a) | some (.closureRef _ a) => wbOccursList argF a
    | some (.proj s _ ta _ ga) => wbOccursOr (recF s) fun () => wbOccursOr (wbOccursList argF ta) fun () => wbOccursList argF ga
    | some (.dynTrait _ ta ab) => wbOccursOr (wbOccursList argF ta) fun () => wbOccursList abF ab
    | some (.fnPtr ps r) => wbOccursOr (wbOccursList recF ps) fun () => recF r

inductive WbUnifyRes where
  | ok (env : List (Prod Nat ErasedTy))
  | disj
  | unk

def wbUnifyBind (k : Nat) (t : ErasedTy) (env : List (Prod Nat ErasedTy)) (fuel : Nat) : WbUnifyRes :=
  match t with
  | .tvar j => match Nat.beq k j with | true => .ok env | false => .ok ((k, t) :: env)
  | .prim _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. =>
    match wbOccursETy env k fuel t with
    | none => .unk | some true => .disj | some false => .ok ((k, t) :: env)

def wbUnifyMut : Mut -> Mut -> Bool
  | .imm => fun | .imm => true | .mut => false
  | .mut => fun | .imm => false | .mut => true

def wbUnifyPrim (p1 p2 : Prim) : Bool := beqErasedTy (.prim p1) (.prim p2)

def wbUnifyList {a : Type} (step : a -> a -> List (Prod Nat ErasedTy) -> WbUnifyRes) :
    List a -> List a -> List (Prod Nat ErasedTy) -> WbUnifyRes
  | [] => fun | [] => fun env => .ok env | _ :: _ => fun _ => .disj
  | x :: r1 => fun
    | y :: r2 => fun env =>
      match step x y env with
      | .ok e1 => wbUnifyList step r1 r2 e1
      | .disj => .disj | .unk => .unk
    | [] => fun _ => .disj

def wbUnifyArgWith (step : ErasedTy -> ErasedTy -> List (Prod Nat ErasedTy) -> WbUnifyRes) :
    ErasedArg -> ErasedArg -> List (Prod Nat ErasedTy) -> WbUnifyRes
  | .ty a => fun | .ty b => step a b | .const _ => fun _ => .disj
  | .const a => fun
    | .const b => fun env => match beqErasedArg (.const a) (.const b) with | true => .ok env | false => .disj
    | .ty _ => fun _ => .disj

def wbUnifyAbWith (step : ErasedTy -> ErasedTy -> List (Prod Nat ErasedTy) -> WbUnifyRes) :
    ErasedAbind -> ErasedAbind -> List (Prod Nat ErasedTy) -> WbUnifyRes
  | (d1, (a1, t1)), (d2, (a2, t2)), env =>
    match wbAnd (Nat.beq d1 d2) (Nat.beq a1 a2) with
    | false => .disj | true => step t1 t2 env

def wbUnifyVarRight (mf fuel : Nat) (a : ErasedTy) (j : Nat) (env : List (Prod Nat ErasedTy)) : WbUnifyRes :=
  match Nat.blt j mf with | true => wbUnifyBind j a env fuel | false => .disj

def wbUnifyVarLeft (mf fuel i : Nat) (b : ErasedTy) (env : List (Prod Nat ErasedTy)) : WbUnifyRes :=
  match Nat.blt i mf with | true => wbUnifyBind i b env fuel | false => .disj

def wbUnifyHead (mf fuel : Nat) (step : ErasedTy -> ErasedTy -> List (Prod Nat ErasedTy) -> WbUnifyRes)
    (env : List (Prod Nat ErasedTy)) : ErasedTy -> ErasedTy -> WbUnifyRes
  | .tvar i => fun
    | .tvar j =>
      match Nat.beq i j with
      | true => .ok env
      | false => match Nat.blt i mf with | true => wbUnifyBind i (.tvar j) env fuel | false => wbUnifyVarRight mf fuel (.tvar i) j env
    | .prim p => wbUnifyVarLeft mf fuel i (.prim p) env
    | .ref m u => wbUnifyVarLeft mf fuel i (.ref m u) env
    | .rawPtr m u => wbUnifyVarLeft mf fuel i (.rawPtr m u) env
    | .adt k a => wbUnifyVarLeft mf fuel i (.adt k a) env
    | .opaqueRef k a => wbUnifyVarLeft mf fuel i (.opaqueRef k a) env
    | .closureRef k a => wbUnifyVarLeft mf fuel i (.closureRef k a) env
    | .proj s tr ta as_ ga => wbUnifyVarLeft mf fuel i (.proj s tr ta as_ ga) env
    | .dynTrait tr ta ab => wbUnifyVarLeft mf fuel i (.dynTrait tr ta ab) env
    | .fnPtr ps r => wbUnifyVarLeft mf fuel i (.fnPtr ps r) env
  | .prim p1 => fun
    | .tvar j => wbUnifyVarRight mf fuel (.prim p1) j env
    | .prim p2 => match wbUnifyPrim p1 p2 with | true => .ok env | false => .disj
    | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => .disj
  | .ref m1 u1 => fun
    | .tvar j => wbUnifyVarRight mf fuel (.ref m1 u1) j env
    | .ref m2 u2 => match wbUnifyMut m1 m2 with | true => step u1 u2 env | false => .disj
    | .prim _ | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => .disj
  | .rawPtr m1 u1 => fun
    | .tvar j => wbUnifyVarRight mf fuel (.rawPtr m1 u1) j env
    | .rawPtr m2 u2 => match wbUnifyMut m1 m2 with | true => step u1 u2 env | false => .disj
    | .prim _ | .ref .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => .disj
  | .adt i1 a1 => fun
    | .tvar j => wbUnifyVarRight mf fuel (.adt i1 a1) j env
    | .adt i2 a2 => match Nat.beq i1 i2 with | true => wbUnifyList (wbUnifyArgWith step) a1 a2 env | false => .disj
    | .prim _ | .ref .. | .rawPtr .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => .disj
  | .opaqueRef i1 a1 => fun
    | .tvar j => wbUnifyVarRight mf fuel (.opaqueRef i1 a1) j env
    | .opaqueRef i2 a2 => match Nat.beq i1 i2 with | true => wbUnifyList (wbUnifyArgWith step) a1 a2 env | false => .disj
    | .prim _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .closureRef .. => .disj
  | .closureRef i1 a1 => fun
    | .tvar j => wbUnifyVarRight mf fuel (.closureRef i1 a1) j env
    | .closureRef i2 a2 => match Nat.beq i1 i2 with | true => wbUnifyList (wbUnifyArgWith step) a1 a2 env | false => .disj
    | .prim _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. => .disj
  | .proj s1 tr1 ta1 as1 ga1 => fun
    | .tvar j => wbUnifyVarRight mf fuel (.proj s1 tr1 ta1 as1 ga1) j env
    | .proj s2 tr2 ta2 as2 ga2 =>
      match wbAnd (Nat.beq tr1 tr2) (Nat.beq as1 as2) with
      | false => .disj
      | true =>
        match step s1 s2 env with
        | .ok e1 =>
          match wbUnifyList (wbUnifyArgWith step) ta1 ta2 e1 with
          | .ok e2 => wbUnifyList (wbUnifyArgWith step) ga1 ga2 e2
          | .disj => .disj | .unk => .unk
        | .disj => .disj | .unk => .unk
    | .prim _ | .ref .. | .rawPtr .. | .adt .. | .dynTrait .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => .disj
  | .dynTrait tr1 ta1 ab1 => fun
    | .tvar j => wbUnifyVarRight mf fuel (.dynTrait tr1 ta1 ab1) j env
    | .dynTrait tr2 ta2 ab2 =>
      match Nat.beq tr1 tr2 with
      | false => .disj
      | true =>
        match wbUnifyList (wbUnifyArgWith step) ta1 ta2 env with
        | .ok e1 => wbUnifyList (wbUnifyAbWith step) ab1 ab2 e1
        | .disj => .disj | .unk => .unk
    | .prim _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => .disj
  | .fnPtr ps1 r1 => fun
    | .tvar j => wbUnifyVarRight mf fuel (.fnPtr ps1 r1) j env
    | .fnPtr ps2 r2 =>
      match wbUnifyList step ps1 ps2 env with
      | .ok e1 => step r1 r2 e1
      | .disj => .disj | .unk => .unk
    | .prim _ | .ref .. | .rawPtr .. | .adt .. | .proj .. | .dynTrait .. | .opaqueRef .. | .closureRef .. => .disj

def wbUnifyTy (mf : Nat) : Nat -> ErasedTy -> ErasedTy -> List (Prod Nat ErasedTy) -> WbUnifyRes
  | 0, _, _, _ => .unk
  | fuel + 1, t1, t2, env =>
    match wbWalkETy env (fuel + 1) t1 with
    | none => .unk
    | some a =>
      match wbWalkETy env (fuel + 1) t2 with
      | none => .unk
      | some b => wbUnifyHead mf fuel (wbUnifyTy mf fuel) env a b

def wbUnifyArgs (mf fuel : Nat) : List ErasedArg -> List ErasedArg -> List (Prod Nat ErasedTy) -> WbUnifyRes :=
  wbUnifyList (wbUnifyArgWith (wbUnifyTy mf fuel))

def wbUnifyHdrPair (ar1 : Nat) (s1 : ErasedTy) (a1 : List ErasedArg)
    (ar2 : Nat) (s2 : ErasedTy) (a2 : List ErasedArg) (fuel : Nat) : WbUnifyRes :=
  let mf := ar1 + ar2
  let s1' := wbShiftETy ar1 0 mf s1; let a1' := wbShiftEArgs ar1 0 mf a1
  let s2' := wbShiftETy ar2 ar1 mf s2; let a2' := wbShiftEArgs ar2 ar1 mf a2
  match wbUnifyTy mf fuel s1' s2' [] with
  | .ok e1 => wbUnifyArgs mf fuel a1' a2' e1
  | .disj => .disj
  | .unk => .unk

def wbQueryMayOverlapImpl (im : ImplDef) (es : ErasedTy) (ea : List ErasedArg) : Bool :=
  let qAr := wbMaxNatList (wbCollectETyTvars es ++ wbCollectEArgsTvars ea)
  match wbUnifyHdrPair im.arityTy (eraseTy im.selfTy) (eraseArgs im.targs) qAr es ea 64 with
  | .disj => false | .ok _ | .unk => true

def wallBAssocOwner (P : Prog) (id : Nat) (es : ErasedTy) (ea : List ErasedArg) (aid : AssocId) : Option Nat :=
  let im := implAt P id
  let ownOpt : Option Nat :=
    match wbFindAssocBind aid im.abinds with
    | some _ => some id
    | none =>
      let ancs := (rangeList 0 P.impls.size).filter fun a =>
        wbAnd (checkSpecLt P id a)
          (wbAnd (matchImplHeader (implAt P a) es im.traitId ea)
            (wbOptSome (wbFindAssocBind aid (implAt P a).abinds)))
      wallBFindMin P ancs ancs
  match ownOpt with
  | none => none
  | some own =>
    match wbFindAssocBind aid (implAt P own).abinds with
    | none => none
    | some ab =>
      match ab.isDefault with
      | false => some own
      | true =>
        let overridden := wbAny (fun j =>
          wbAnd (checkSpecLt P j own)
            (wbAnd (wbOptSome (wbFindAssocBind aid (implAt P j).abinds))
              (wbQueryMayOverlapImpl (implAt P j) es ea))) (rangeList 0 P.impls.size)
        match overridden with | true => none | false => some own

def wallBAssocOf (P : Prog) (id : Nat) (es : ErasedTy) (ea : List ErasedArg)
    (aid : AssocId) (gargs : List GenericArg) : Option Ty :=
  match wallBAssocOwner P id es ea aid with
  | none => none
  | some own => defaultAssocOf P own aid gargs

/- 4. Exact 5-field `wallBTraitSystem P` and headline Wall B theorems -/
theorem wallBResolve_erasure (P : Prog) (G : Ctx) (D : Delta) (b : Bias)
    {t1 t2 : Ty} {tr : TraitId} {a1 a2 : List GenericArg}
    (ht : eraseTy t1 = eraseTy t2) (ha : eraseArgs a1 = eraseArgs a2) :
    wallBResolve P G D b t1 tr a1 = wallBResolve P G D b t2 tr a2 := by
  have h1 : wallBResolve P G D b t1 tr a1 = wallBResolveErased P (eraseDelta D) (eraseTy t1) tr (eraseArgs a1) := rfl
  have h2 : wallBResolve P G D b t2 tr a2 = wallBResolveErased P (eraseDelta D) (eraseTy t2) tr (eraseArgs a2) := rfl
  rw [h1, h2, ht, ha]

def wallBTraitSystem (P : Prog) : TraitSystem P where
  ImplId := Prod Nat (Prod ErasedTy (List ErasedArg))
  resolve := fun G D b selfTy tr args =>
    match wallBResolve P G D b selfTy tr args with
    | none => none
    | some id => some (id, (eraseTy selfTy, eraseArgs args))
  assocOf := fun id aid gargs => wallBAssocOf P id.1 id.2.1 id.2.2 aid gargs
  erasureCompat := fun G D b t1 t2 tr args id1 id2 her h1 h2 => by
    have hEq := wallBResolve_erasure P G D b (tr := tr) (a1 := args) (a2 := args) her rfl
    cases hr : wallBResolve P G D b t1 tr args with
    | none => simp only [hr] at h1; exact nomatch h1
    | some n =>
      simp only [hr] at h1; rw [hr] at hEq; simp only [<- hEq] at h2
      cases h1; cases h2; exact congrArg (fun x => (n, (x, eraseArgs args))) her
  anchorCoherent := fun _ _ _ _ _ _ id1 id2 aid gargs _ _ hid =>
    congrArg (fun id => wallBAssocOf P id.1 id.2.1 id.2.2 aid gargs) hid

private theorem mem_rangeList_iff (start n x : Nat) :
    List.Mem x (rangeList start n) <-> start <= x /\ x < start + n := by
  induction n generalizing start with
  | zero =>
    dsimp only [rangeList]
    exact Iff.intro (fun m => nomatch m) fun (.intro h1 h2) => False.elim (Nat.not_lt_of_ge h1 (by rw [Nat.add_zero] at h2; exact h2))
  | succ k ih =>
    dsimp only [rangeList]
    refine Iff.intro (fun m => ?_) (fun (.intro h1 h2) => ?_)
    . cases m with
      | head => exact And.intro (Nat.le_refl _) (by omega)
      | tail _ mt => let .intro a b := (ih (start + 1)).mp mt; exact And.intro (by omega) (by omega)
    . cases Nat.eq_or_lt_of_le h1 with
      | inl heq => subst heq; exact List.Mem.head _
      | inr hlt => exact List.Mem.tail _ ((ih (start + 1)).mpr (And.intro hlt (by omega)))

private theorem mem_filter_iff {a : Type} (p : a -> Bool) (x : a) :
    forall xs, List.Mem x (xs.filter p) <-> List.Mem x xs /\ p x = true
  | [] => Iff.intro (fun m => nomatch m) (fun (.intro m _) => nomatch m)
  | y :: r => by
    dsimp only [List.filter]
    cases hp : p y with
    | false =>
      refine Iff.intro (fun m => let .intro m1 m2 := (mem_filter_iff p x r).mp m; And.intro (List.Mem.tail y m1) m2)
        (fun (.intro m hx) => match m with
          | .head _ => by rw [hp] at hx; exact nomatch hx
          | .tail _ mt => (mem_filter_iff p x r).mpr (And.intro mt hx))
    | true =>
      refine Iff.intro (fun m => match m with
          | .head _ => And.intro (List.Mem.head r) hp
          | .tail _ mt => let .intro m1 m2 := (mem_filter_iff p x r).mp mt; And.intro (List.Mem.tail y m1) m2)
        (fun (.intro m hx) => match m with
          | .head _ => List.Mem.head _
          | .tail _ mt => List.Mem.tail y ((mem_filter_iff p x r).mpr (And.intro mt hx)))

private theorem wallBCandidate_props {P : Prog} {eD : List ErasedPred} {es : ErasedTy} {tr : TraitId}
    {ea : List ErasedArg} {i : Nat} (h : WallBCandidate P eD es tr ea i) :
    i < P.impls.size /\ matchImplHeader (implAt P i) es tr ea = true /\
    exists e1 e2, matchErasedTy (implAt P i).arityTy (eraseTy (implAt P i).selfTy) es [] = some e1 /\
      matchErasedArgs (implAt P i).arityTy (eraseArgs (implAt P i).targs) ea e1 = some e2 /\
      wallBCandClausesOk P eD (implAt P i) e2 = true := by
  dsimp only [WallBCandidate, wallBCandidateBool] at h
  cases hi : Nat.blt i P.impls.size with
  | false => simp only [hi] at h; exact nomatch h
  | true =>
    simp only [hi] at h
    cases hnt : wbAnd (wbNot (implAt P i).isNeg) (Nat.beq (implAt P i).traitId tr) with
    | false => simp only [hnt] at h; exact nomatch h
    | true =>
      simp only [hnt] at h; let .intro hn htr := wbAnd_true hnt
      cases hm1 : matchErasedTy (implAt P i).arityTy (eraseTy (implAt P i).selfTy) es [] with
      | none => simp only [hm1] at h; exact nomatch h
      | some e1 =>
        simp only [hm1] at h
        cases hm2 : matchErasedArgs (implAt P i).arityTy (eraseArgs (implAt P i).targs) ea e1 with
        | none => simp only [hm2] at h; exact nomatch h
        | some e2 =>
          simp only [hm2] at h
          have hmh : matchImplHeader (implAt P i) es tr ea = true := by
            dsimp only [matchImplHeader]; simp only [wbNot_true hn, htr, hm1, hm2]
          exact And.intro (Nat.blt_eq.mp hi) (And.intro hmh (Exists.intro e1 (Exists.intro e2 (And.intro rfl (And.intro hm2 h)))))

private theorem wallB_min_in_list {P : Prog} (hHyg : ImplFlagHygiene P) :
    forall (xs : List Nat), (forall x, List.Mem x xs -> x < P.impls.size) ->
      forall x0, List.Mem x0 xs ->
        exists k, List.Mem k xs /\ forall j, List.Mem j xs -> Not (SpecLt P j k)
  | [], _, _, m => nomatch m
  | a :: r, hsz, _, _ => by
    cases r with
    | nil =>
      refine Exists.intro a (And.intro (List.Mem.head []) fun j mj => ?_)
      cases mj with | head => exact specLt_irrefl P a | tail _ mt => exact nomatch mt
    | cons b r' =>
      let .intro k (.intro mk hmin) := wallB_min_in_list hHyg (b :: r') (fun x mx => hsz x (List.Mem.tail a mx)) b (List.Mem.head r')
      have haSz := hsz a (List.Mem.head _)
      have hkSz := hsz k (List.Mem.tail a mk)
      cases hlt : checkSpecLt P a k with
      | true =>
        have hak : SpecLt P a k := (checkSpecLt_iff (hHyg a haSz).2.2 (hHyg k hkSz).2.2).mp hlt
        refine Exists.intro a (And.intro (List.Mem.head _) fun j mj => ?_)
        cases mj with
        | head => exact specLt_irrefl P a
        | tail _ mt => exact fun hja => hmin j mt (specLt_trans P hja hak)
      | false =>
        have hnak : Not (SpecLt P a k) := fun h =>
          Bool.false_ne_true (hlt.symm.trans ((checkSpecLt_iff (hHyg a haSz).2.2 (hHyg k hkSz).2.2).mpr h))
        refine Exists.intro k (And.intro (List.Mem.tail a mk) fun j mj => ?_)
        cases mj with
        | head => exact hnak
        | tail _ mt => exact hmin j mt

private theorem wallBFindMin_some {P : Prog} (ms : List Nat) {k : Nat}
    (hk : wallBIsMin P ms k = true) :
    forall xs, List.Mem k xs -> exists r, wallBFindMin P ms xs = some r /\ wallBIsMin P ms r = true /\ List.Mem r xs
  | [], m => nomatch m
  | a :: r, m => by
    dsimp only [wallBFindMin]
    cases ha : wallBIsMin P ms a with
    | true => exact Exists.intro a (And.intro rfl (And.intro ha (List.Mem.head r)))
    | false =>
      cases m with
      | head => rw [hk] at ha; exact nomatch ha
      | tail _ mt =>
        let .intro x (.intro hx1 (.intro hx2 hx3)) := wallBFindMin_some ms hk r mt
        exact Exists.intro x (And.intro hx1 (And.intro hx2 (List.Mem.tail a hx3)))

private theorem wallB_cand_clause_of_eq {P : Prog} (hHyg : ImplFlagHygiene P) {eD : List ErasedPred}
    {es : ErasedTy} {tr : TraitId} {ea : List ErasedArg} {idx : Nat}
    (hc : WallBCandidate P eD es tr ea idx) {sig : Nat -> ErasedTy}
    (hs : wbApplyETy sig (eraseTy (implAt P idx).selfTy) = es)
    (ha : wbApplyEArgs sig (eraseArgs (implAt P idx).targs) = ea)
    {c : Pred} (mc : List.Mem c (implAt P idx).clauses) (hsp : wbEPredIsSpec (erasePred c) = true) :
    erasedEntailsSpecSafe P eD 8 (wbApplyEPred sig (erasePred c)) = true := by
  let .intro hsz (.intro _ (.intro e1 (.intro e2 (.intro hm1 (.intro hm2 hok))))) := wallBCandidate_props hc
  let r1 := wbMET (implAt P idx).arityTy (eraseTy (implAt P idx).selfTy) es [] e1 hm1
  let r2 := wbMEAs (implAt P idx).arityTy (eraseArgs (implAt P idx).targs) ea e1 e2 hm2
  have h1 := r1.2 e2 r2.1; have h2 := r2.2 e2 (fun _ _ x => x)
  have heq : wbApplyEPred sig (erasePred c) = wbApplyEPred (wbEnvLookup (implAt P idx).arityTy e2) (erasePred c) :=
    wbApplyEPred_agree_tvars (erasePred c) fun v mv => by
      have hm := wbMemNat_mem v _ (wbAll_true (wbAll_true (hHyg idx hsz).2.2 c mc) v mv)
      cases List.mem_append.mp hm with
      | inl m1 => exact wbApplyETy_inj_tvars sig (wbEnvLookup (implAt P idx).arityTy e2) (eraseTy (implAt P idx).selfTy) (hs.trans h1.symm) v m1
      | inr m2 => exact wbApplyEArgs_inj_tvars sig (wbEnvLookup (implAt P idx).arityTy e2) (eraseArgs (implAt P idx).targs) (ha.trans h2.symm) v m2
  have hq := wbAll_true hok c mc
  simp only [hsp] at hq; rw [heq]; exact hq

theorem wallB_coherent_unique {P : Prog} (hCoh : CoherentWallBProg P)
    {G : Ctx} {D : Delta} {b : Bias} {s : Ty} {tr : TraitId} {args : List GenericArg}
    {i : Nat} (hi : WallBCandidate P (eraseDelta D) (eraseTy s) tr (eraseArgs args) i) :
    exists k,
      wallBResolve P G D b s tr args = some k /\
      WallBCandidate P (eraseDelta D) (eraseTy s) tr (eraseArgs args) k /\
      (forall j, WallBCandidate P (eraseDelta D) (eraseTy s) tr (eraseArgs args) j ->
        Not (j = k) -> SpecLt P k j) := by
  let eD := eraseDelta D; let es := eraseTy s; let ea := eraseArgs args
  let ms := wallBCandidates P eD es tr ea
  have hMemIff : forall x, List.Mem x ms <-> WallBCandidate P eD es tr ea x := fun x =>
    Iff.intro (fun m => ((mem_filter_iff _ x _).mp m).2)
      (fun hx => (mem_filter_iff _ x _).mpr (And.intro ((mem_rangeList_iff 0 P.impls.size x).mpr
        (And.intro (Nat.zero_le x) (by rw [Nat.zero_add]; exact (wallBCandidate_props hx).1))) hx))
  let .intro k (.intro mk hmin) := wallB_min_in_list hCoh.1 ms
    (fun x mx => (wallBCandidate_props ((hMemIff x).mp mx)).1) i ((hMemIff i).mpr hi)
  have hkC : WallBCandidate P eD es tr ea k := (hMemIff k).mp mk
  have hkProps := wallBCandidate_props hkC
  have hkBest : forall j, WallBCandidate P eD es tr ea j -> Not (j = k) -> SpecLt P k j := by
    intro j hj hne
    have hjProps := wallBCandidate_props hj
    cases hCoh.2.2.2.2 k j tr es ea hkProps.1 hjProps.1 (fun h => hne h.symm) hkProps.2.1 hjProps.2.1 with
    | inl h1 => exact h1.1
    | inr h23 => cases h23 with
      | inl h2 => exact False.elim (hmin j ((hMemIff j).mpr hj) h2.1)
      | inr h3 =>
        let .intro _ (.intro _ (.intro _ (.intro _ (.intro m (.intro hmSz (.intro hmK (.intro _ (.intro _ (.intro _ (.intro hmHdr hmCov)))))))))) := h3
        have hmCand : WallBCandidate P eD es tr ea m := by
          dsimp only [WallBCandidate, wallBCandidateBool]
          rw [Nat.blt_eq.mpr hmSz]
          dsimp only [matchImplHeader] at hmHdr
          cases hn : (implAt P m).isNeg with | true => simp only [hn] at hmHdr; exact nomatch hmHdr | false =>
          simp only [hn] at hmHdr; cases htr : Nat.beq (implAt P m).traitId tr with
          | false => simp only [htr] at hmHdr; exact nomatch hmHdr | true =>
          simp only [htr] at hmHdr; cases hm1 : matchErasedTy (implAt P m).arityTy (eraseTy (implAt P m).selfTy) es [] with
          | none => simp only [hm1] at hmHdr; exact nomatch hmHdr | some e1 =>
          simp only [hm1] at hmHdr; cases hm2 : matchErasedArgs (implAt P m).arityTy (eraseArgs (implAt P m).targs) ea e1 with
          | none => simp only [hm2] at hmHdr; exact nomatch hmHdr | some e2 =>
          simp only [wbNot, wbAnd, hm2, wallBCandClausesOk]
          let r1 := wbMET (implAt P m).arityTy (eraseTy (implAt P m).selfTy) es [] e1 hm1
          let r2 := wbMEAs (implAt P m).arityTy (eraseArgs (implAt P m).targs) ea e1 e2 hm2
          refine wbAll_of_forall fun q mq => ?_
          cases hsp : wbEPredIsSpec (erasePred q) with
          | false => rfl
          | true =>
            cases hmCov (wbEnvLookup (implAt P m).arityTy e2)
                (fun n hn => by dsimp only [wbEnvLookup]; rw [wbBlt_false_of_le hn])
                (r1.2 e2 r2.1) (r2.2 e2 (fun _ _ x => x)) q mq hsp with
            | inl hI =>
              let .intro sigI (.intro ci (.intro _ (.intro hsi (.intro hai (.intro mci heqi))))) := hI
              have hspi : wbEPredIsSpec (erasePred ci) = true := by
                cases hq : erasePred ci with
                | other =>
                  rw [hq] at heqi
                  cases hqm : erasePred q with
                  | other => rw [hqm] at hsp; exact nomatch hsp
                  | sized _ => rw [hqm] at heqi; exact nomatch heqi
                  | traitBound _ _ _ => rw [hqm] at heqi; exact nomatch heqi
                | sized _ => rfl
                | traitBound _ _ _ => rfl
              rw [heqi]; exact wallB_cand_clause_of_eq hCoh.1 hkC hsi hai mci hspi
            | inr hJ =>
              let .intro sigJ (.intro cj (.intro _ (.intro hsj (.intro haj (.intro mcj heqj))))) := hJ
              have hspj : wbEPredIsSpec (erasePred cj) = true := by
                cases hq : erasePred cj with
                | other =>
                  rw [hq] at heqj
                  cases hqm : erasePred q with
                  | other => rw [hqm] at hsp; exact nomatch hsp
                  | sized _ => rw [hqm] at heqj; exact nomatch heqj
                  | traitBound _ _ _ => rw [hqm] at heqj; exact nomatch heqj
                | sized _ => rfl
                | traitBound _ _ _ => rfl
              rw [heqj]; exact wallB_cand_clause_of_eq hCoh.1 hj hsj haj mcj hspj
        exact False.elim (hmin m ((hMemIff m).mpr hmCand) hmK)
  have hkIsMin : wallBIsMin P ms k = true := wbAll_of_forall fun j mj => by
    cases hjk : Nat.beq j k with
    | true => rfl
    | false =>
      have hne : Not (j = k) := fun heq => by subst heq; rw [Nat.beq_refl] at hjk; exact nomatch hjk
      have hjC := (hMemIff j).mp mj
      have hlt := hkBest j hjC hne
      rw [(checkSpecLt_iff (hCoh.1 k hkProps.1).2.2 (hCoh.1 j (wallBCandidate_props hjC).1).2.2).mpr hlt]; rfl
  let .intro r (.intro hrEq (.intro hrMin hrMem)) := wallBFindMin_some ms hkIsMin ms mk
  have hrk : r = k := by
    have hrk0 := wbAll_true hrMin k mk
    cases hkr : Nat.beq k r with
    | true => exact (Nat.eq_of_beq_eq_true hkr).symm
    | false =>
      simp only [hkr, wbOr] at hrk0
      have hrSz := (wallBCandidate_props ((hMemIff r).mp hrMem)).1
      exact False.elim (hmin r hrMem ((checkSpecLt_iff (hCoh.1 r hrSz).2.2 (hCoh.1 k hkProps.1).2.2).mp hrk0))
  subst hrk
  have hRes : wallBResolve P G D b s tr args = some r :=
    Eq.trans (rfl : wallBResolve P G D b s tr args = wallBResolveErased P eD es tr ea) hrEq
  exact Exists.intro r (And.intro hRes (And.intro hkC hkBest))

theorem wallB_pos_neg_disjoint {P : Prog} (hCoh : CoherentWallBProg P)
    {i j : Nat} (hi : i < P.impls.size) (hj : j < P.impls.size)
    (hneg : (implAt P j).isNeg = true)
    {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg} :
    Not (matchImplHeader (implAt P i) es tr ea = true /\
         matchNegImplHeader (implAt P j) es tr ea = true) :=
  hCoh.2.1 i j tr es ea hi hj hneg

theorem wallB_no_builtin_dyn_overlap {P : Prog} (hCoh : CoherentWallBProg P)
    {i j : Nat} (hi : i < P.impls.size) (hj : j < P.impls.size) (hne : Not (i = j))
    (hbui : (implAt P i).isBuiltin = true)
    {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg} :
    Not (matchImplHeader (implAt P i) es tr ea = true /\
         (matchImplHeader (implAt P j) es tr ea = true \/ matchNegImplHeader (implAt P j) es tr ea = true)) :=
  hCoh.2.2.1 i j tr es ea hi hj hne hbui

theorem wallB_no_ex_falso_spec {P : Prog} (hCoh : CoherentWallBProg P)
    {i j : Nat} (hlt : SpecLt P i j)
    {es : ErasedTy} {ea : List ErasedArg}
    (hmatch : matchImplHeader (implAt P i) es (implAt P j).traitId ea = true) :
    Not (List.Mem Pred.impossible (implAt P i).clauses) := by
  have hne : Not (i = j) := fun heq => specLt_irrefl P i (by subst heq; exact hlt)
  let .intro sSpec hSpec := hlt.2.2.1.2.2.2.2
  have hGen : matchImplHeader (implAt P j) es (implAt P j).traitId ea = true :=
    matchHdr_implHeader hlt.2.2.1.2.1 hlt.2.2.1.2.2.1.symm (Exists.intro sSpec hSpec.1) hmatch
  have hedge : SpecEdgeOk P i j := by
    cases hCoh.2.2.2.2 i j (implAt P j).traitId es ea hlt.1 hlt.2.1 hne hmatch hGen with
    | inl h1 => exact h1.2
    | inr h23 => cases h23 with
      | inl h2 => exact False.elim (specLt_asym P hlt h2.1)
      | inr h3 => exact False.elim (h3.1 hlt)
  intro mImp
  exact nomatch (wbAll_true hedge.2.1 .impossible mImp)

theorem wallB_no_spec_implies_coherentErased {P : Prog} (hCoh : CoherentWallBProg P)
    (hNoDef : forall i, i < P.impls.size -> (implAt P i).isDefault = false) :
    CoherentErasedProg P := by
  have hgetD : forall (idx : Nat) (h : idx < P.impls.size) (d1 d2 : ImplDef), P.impls.getD idx d1 = P.impls.getD idx d2 :=
    fun idx h _ _ => by simp only [Array.getD, h, dite_true]
  intro i j hi hj hne tr es ea (.intro h1 h2)
  have h1' : matchImplHeader (implAt P i) es tr ea = true := by dsimp only [implAt]; rw [<- hgetD i hi]; exact h1
  have h2' : matchImplHeader (implAt P j) es tr ea = true := by dsimp only [implAt]; rw [<- hgetD j hj]; exact h2
  cases hCoh.2.2.2.2 i j tr es ea hi hj hne h1' h2' with
  | inl ha => exact Bool.false_ne_true ((hNoDef j hj).symm.trans ha.2.1)
  | inr hbc => cases hbc with
    | inl hb => exact Bool.false_ne_true ((hNoDef i hi).symm.trans hb.2.1)
    | inr hc => exact Bool.false_ne_true ((hNoDef i hi).symm.trans hc.2.2.1)

end MiniRustTy
