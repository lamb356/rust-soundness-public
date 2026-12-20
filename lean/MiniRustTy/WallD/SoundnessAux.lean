/-
  MiniRustTy.WallD.SoundnessAux
  Pure-ASCII live-loan, origin-gate, concrete-init, borrow-poisoning,
  and block-verification bridge lemmas for `MiniRustTy.WallD.Soundness`.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.SetLemmas

namespace MiniRustTy.WallD

/- 1. Live origins, live loans, and origin gate monotonicity -/
theorem memNat_liveOrigins (cfg : CfgProg) (liveLocs : NatSet) (o : OriginId) :
    memNat o (liveOrigins cfg liveLocs) = true <->
    (o < cfg.origins.length /\ isNonLocalOrigin cfg o = true) \/
    Exists fun x => memNat x liveLocs = true /\ List.Mem o (localAt cfg x).origins := by
  unfold liveOrigins
  rw [foldl_unionNat_mem (fun x => natSetOfList (localAt cfg x).origins) liveLocs (nonLocalOrigins cfg) o]
  rw [memNat_nonLocalOrigins]
  constructor
  . intro h
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      let .intro x hx := h2
      exact Or.inr (Exists.intro x (And.intro ((memNat_iff x liveLocs).mpr hx.1) ((memNat_natSetOfList o _).mp hx.2)))
  . intro h
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      let .intro x hx := h2
      exact Or.inr (Exists.intro x (And.intro ((memNat_iff x liveLocs).mp hx.1) ((memNat_natSetOfList o _).mpr hx.2)))

theorem memNat_liveLoans (cfg : CfgProg) (originLoans : OriginMap) (liveLocs : NatSet) (lid : LoanId) :
    memNat lid (liveLoans cfg originLoans liveLocs) = true <->
    Exists fun o => memNat o (liveOrigins cfg liveLocs) = true /\
      memNat lid (getMapSet originLoans o) = true := by
  unfold liveLoans
  rw [foldl_unionNat_mem (fun o => getMapSet originLoans o) (liveOrigins cfg liveLocs) [] lid]
  constructor
  . intro h
    cases h with
    | inl h0 => cases h0
    | inr h2 =>
      let .intro o ho := h2
      exact Exists.intro o (And.intro ((memNat_iff o _).mpr ho.1) ho.2)
  . intro h
    let .intro o ho := h
    exact Or.inr (Exists.intro o (And.intro ((memNat_iff o _).mp ho.1) ho.2))

theorem memNat_localOrigLoans (cfg : CfgProg) (originLoans : OriginMap) (loc : LocalId) (lid : LoanId) :
    memNat lid (localOrigLoans cfg originLoans loc) = true <->
    Exists fun o => List.Mem o (localAt cfg loc).origins /\
      memNat lid (getMapSet originLoans o) = true := by
  unfold localOrigLoans
  rw [foldl_unionNat_mem (fun o => getMapSet originLoans o) (localAt cfg loc).origins [] lid]
  constructor
  . intro h; cases h with | inl h0 => cases h0 | inr h1 => exact h1
  . intro h; exact Or.inr h

theorem memNat_argsOrigLoans (cfg : CfgProg) (originLoans : OriginMap) (args : List Place) (lid : LoanId) :
    memNat lid (argsOrigLoans cfg originLoans args) = true <->
    Exists fun a => List.Mem a args /\ memNat lid (localOrigLoans cfg originLoans a.localId) = true := by
  unfold argsOrigLoans
  have hAux : forall acc,
      memNat lid (wdFoldl (fun s a => unionNat s (localOrigLoans cfg originLoans a.localId)) acc args) = true <->
      memNat lid acc = true \/
      Exists fun a => List.Mem a args /\ memNat lid (localOrigLoans cfg originLoans a.localId) = true := by
    induction args with
    | nil =>
      intro acc; simp only [wdFoldl]
      constructor
      . intro h; exact Or.inl h
      . intro h
        cases h with
        | inl h1 => exact h1
        | inr h2 => let .intro _ hm := h2; cases hm.1
    | cons a0 ra ih =>
      intro acc; simp only [wdFoldl]
      rw [ih (unionNat acc (localOrigLoans cfg originLoans a0.localId)), memNat_unionNat]
      constructor
      . intro h
        cases h with
        | inl h1 =>
          cases h1 with
          | inl ha => exact Or.inl ha
          | inr hl => exact Or.inr (Exists.intro a0 (And.intro (List.Mem.head _) hl))
        | inr h2 =>
          let .intro a ha := h2
          exact Or.inr (Exists.intro a (And.intro (List.Mem.tail _ ha.1) ha.2))
      . intro h
        cases h with
        | inl ha => exact Or.inl (Or.inl ha)
        | inr h2 =>
          let .intro a ha := h2
          cases ha.1 with
          | head _ => exact Or.inl (Or.inr ha.2)
          | tail _ ht => exact Or.inr (Exists.intro a (And.intro ht ha.2))
  rw [hAux []]
  constructor
  . intro h; cases h with | inl h0 => cases h0 | inr h1 => exact h1
  . intro h; exact Or.inr h

theorem memNat_argsLocals (args : List Place) (x : LocalId) :
    memNat x (argsLocals args) = true <->
    Exists fun a => List.Mem a args /\ (x = a.localId \/ List.Mem x (indexReads a)) := by
  unfold argsLocals
  have hAux : forall acc,
      memNat x (wdFoldl (fun s a => unionNat s (insertNat a.localId (natSetOfList (indexReads a)))) acc args) = true <->
      memNat x acc = true \/
      Exists fun a => List.Mem a args /\ (x = a.localId \/ List.Mem x (indexReads a)) := by
    induction args with
    | nil =>
      intro acc; simp only [wdFoldl]
      constructor
      . intro h; exact Or.inl h
      . intro h
        cases h with
        | inl h1 => exact h1
        | inr h2 => let .intro _ hm := h2; cases hm.1
    | cons a0 ra ih =>
      intro acc; simp only [wdFoldl]
      rw [ih _, memNat_unionNat, memNat_insertNat, memNat_natSetOfList]
      constructor
      . intro h
        cases h with
        | inl h1 =>
          cases h1 with
          | inl ha => exact Or.inl ha
          | inr h2 => exact Or.inr (Exists.intro a0 (And.intro (List.Mem.head _) h2))
        | inr h2 =>
          let .intro a ha := h2
          exact Or.inr (Exists.intro a (And.intro (List.Mem.tail _ ha.1) ha.2))
      . intro h
        cases h with
        | inl ha => exact Or.inl (Or.inl ha)
        | inr h2 =>
          let .intro a ha := h2
          cases ha.1 with
          | head _ => exact Or.inl (Or.inr ha.2)
          | tail _ ht => exact Or.inr (Exists.intro a (And.intro ht ha.2))
  rw [hAux []]
  constructor
  . intro h; cases h with | inl h0 => cases h0 | inr h1 => exact h1
  . intro h; exact Or.inr h

theorem univOutlives_eqMap (cfg : CfgProg) {u1 u2 : OriginMap}
    (hEq : eqMap u1 u2 = true) (a b : OriginId) :
    univOutlives cfg u1 a b = univOutlives cfg u2 a b := by
  let .intro h12 h21 := (wdAnd_true _ _).mp hEq
  unfold univOutlives
  cases wdEqNat a b
  . cases isStaticOrigin cfg a
    . cases hm : memNat b (getMapSet u1 a) with
      | true => simp [wdOr, subsetMap_get h12 a b hm]
      | false =>
        cases hm2 : memNat b (getMapSet u2 a) with
        | false => rfl
        | true =>
          have h1 := subsetMap_get h21 a b hm2
          rw [hm] at h1; cases h1
    . rfl
  . rfl

theorem checkOriginGateUniv_mono (cfg : CfgProg) {u1 u2 r1 r2 : OriginMap}
    (hu : eqMap u1 u2 = true) (hr : subsetMap r1 r2 = true) (os : List OriginId)
    (hok : checkOriginGateUniv cfg u1 r2 os = .ok ()) :
    checkOriginGateUniv cfg u2 r1 os = .ok () := by
  induction os with
  | nil => rfl
  | cons o rs ih =>
    simp only [checkOriginGateUniv] at hok
    simp only [checkOriginGateUniv]
    cases hnl : isNonLocalOrigin cfg o with
    | false => rw [hnl] at hok; exact ih hok
    | true =>
      rw [hnl] at hok
      cases hbad2 : wdAny (fun x => wdAnd (isNonLocalOrigin cfg x) (wdNot (univOutlives cfg u1 o x))) (getMapSet r2 o) with
      | true => rw [hbad2] at hok; cases hok
      | false =>
        rw [hbad2] at hok
        cases hbad1 : wdAny (fun x => wdAnd (isNonLocalOrigin cfg x) (wdNot (univOutlives cfg u2 o x))) (getMapSet r1 o) with
        | false => exact ih hok
        | true =>
          let .intro x hx := (wdAny_iff _ _).mp hbad1
          have hx2 : List.Mem x (getMapSet r2 o) := (memNat_iff x _).mp (subsetMap_get hr o x ((memNat_iff x _).mpr hx.1))
          have hcond := hx.2
          rw [<- univOutlives_eqMap cfg hu o x] at hcond
          have hcontra : wdAny (fun x => wdAnd (isNonLocalOrigin cfg x) (wdNot (univOutlives cfg u1 o x))) (getMapSet r2 o) = true :=
            (wdAny_iff _ _).mpr (Exists.intro x (And.intro hx2 hcond))
          rw [hbad2] at hcontra; cases hcontra

theorem checkOriginGateLoans_mono (cfg : CfgProg) {u1 u2 l1 l2 : OriginMap}
    (hu : eqMap u1 u2 = true) (hl : subsetMap l1 l2 = true) (os : List OriginId)
    (hok : checkOriginGateLoans cfg u1 l2 os = .ok ()) :
    checkOriginGateLoans cfg u2 l1 os = .ok () := by
  have hChkL : forall (u : OriginId) (xs ys : List LoanId),
      (forall lid, List.Mem lid xs -> List.Mem lid ys) ->
      checkOriginGateLoans.chkL cfg u1 u ys = .ok () ->
      checkOriginGateLoans.chkL cfg u2 u xs = .ok () := by
    intro u xs ys hSub hOkY
    have hMemOk : forall lid, List.Mem lid ys ->
        isEntryParamReborrow cfg lid = true /\
        Not ((localAt cfg (loanAt cfg lid).place.localId).origins = []) /\
        wdAll (fun oB => univOutlives cfg u1 oB u) (localAt cfg (loanAt cfg lid).place.localId).origins = true := by
      clear hSub xs
      induction ys with
      | nil => intro _ h; cases h
      | cons l0 ls ihy =>
        intro lid hlid
        simp only [checkOriginGateLoans.chkL] at hOkY
        cases hreb : isEntryParamReborrow cfg l0 with
        | false => rw [hreb] at hOkY; cases hOkY
        | true =>
          rw [hreb] at hOkY
          cases hbo : (localAt cfg (loanAt cfg l0).place.localId).origins with
          | nil => rw [hbo] at hOkY; cases hOkY
          | cons b0 bs =>
            rw [hbo] at hOkY
            cases hall : wdAll (fun oB => univOutlives cfg u1 oB u) (b0 :: bs) with
            | false => rw [hall] at hOkY; cases hOkY
            | true =>
              rw [hall] at hOkY
              cases hlid with
              | head _ =>
                rw [hbo]
                exact And.intro hreb (And.intro (fun hc => by cases hc) hall)
              | tail _ ht => exact ihy hOkY lid ht
    induction xs with
    | nil => rfl
    | cons l0 ls ihx =>
      have hInfo := hMemOk l0 (hSub l0 (List.Mem.head _))
      have hreb := hInfo.1
      have hne := hInfo.2.1
      have hall := hInfo.2.2
      simp only [checkOriginGateLoans.chkL, hreb]
      cases hbo : (localAt cfg (loanAt cfg l0).place.localId).origins with
      | nil => exact False.elim (hne hbo)
      | cons b0 bs =>
        rw [hbo] at hall
        have hall2 : wdAll (fun oB => univOutlives cfg u2 oB u) (b0 :: bs) = true := by
          refine (wdAll_iff _ _).mpr fun oB hoB => ?_
          rw [<- univOutlives_eqMap cfg hu oB u]
          exact (wdAll_iff _ _).mp hall oB hoB
        rw [hall2]
        exact ihx (fun l hl => hSub l (List.Mem.tail _ hl))
  induction os with
  | nil => rfl
  | cons u rs ih =>
    simp only [checkOriginGateLoans] at hok
    simp only [checkOriginGateLoans]
    cases hnl : isNonLocalOrigin cfg u with
    | false => rw [hnl] at hok; exact ih hok
    | true =>
      rw [hnl] at hok
      cases hc2 : checkOriginGateLoans.chkL cfg u1 u (getMapSet l2 u) with
      | error e => rw [hc2] at hok; cases hok
      | ok u0 =>
        cases u0
        rw [hc2] at hok
        have hc1 := hChkL u (getMapSet l1 u) (getMapSet l2 u)
          (fun lid h => (memNat_iff lid _).mp (subsetMap_get hl u lid ((memNat_iff lid _).mpr h))) hc2
        rw [hc1]
        exact ih hok

theorem checkConcreteOriginGate_of_abs (cfg : CfgProg) (ann : CfgAnalysis)
    (st : CfgState) (abs : AbsState)
    (hUnivEq : eqMap ann.univ (univClosureOf cfg) = true)
    (hLoans : subsetMap st.originLoans abs.originLoans = true)
    (hReach : subsetMap st.originReach abs.originReach = true)
    (hGate : checkOriginGate cfg ann.univ abs = .ok ()) :
    checkConcreteOriginGate cfg st = true := by
  simp only [checkOriginGate] at hGate
  cases h1 : checkOriginGateUniv cfg ann.univ abs.originReach (wdRange 0 cfg.origins.length) with
  | error _ => rw [h1] at hGate; cases hGate
  | ok u =>
    cases u
    rw [h1] at hGate
    have hu := checkOriginGateUniv_mono cfg hUnivEq hReach (wdRange 0 cfg.origins.length) h1
    have hl := checkOriginGateLoans_mono cfg hUnivEq hLoans (wdRange 0 cfg.origins.length) hGate
    simp only [checkConcreteOriginGate, checkOriginGate, hu, hl]

/- 2. Concrete init & borrow poisoning bridge lemmas -/
theorem concreteIsDefInit_of_abs (st : CfgState) (abs : AbsState) (p : Place)
    (hInit : subsetNat abs.initLocals st.initLocals = true)
    (hUninit : forall cu, List.Mem cu st.uninitPlaces ->
      Exists fun u => Exists fun env0 => List.Mem u abs.uninitSubpaths /\ cu = evalPlace env0 u)
    (hAbs : isDefInit abs p = true) :
    concreteIsDefInit st p = true := by
  let .intro hLoc hNoUn := (wdAnd_true _ _).mp hAbs
  have hLocC : memNat p.localId st.initLocals = true := (subsetNat_iff _ _).mp hInit p.localId hLoc
  have hNoUnC : wdNot (wdAny (fun cu => concretePlaceOverlaps cu (evalPlace st.cellVal p)) st.uninitPlaces) = true := by
    rw [wdNot_true]
    cases hAny : wdAny (fun cu => concretePlaceOverlaps cu (evalPlace st.cellVal p)) st.uninitPlaces with
    | false => rfl
    | true =>
      let .intro cu hcu := (wdAny_iff _ _).mp hAny
      let .intro u hu := hUninit cu hcu.1
      let .intro env0 henv := hu
      have hOv := hcu.2
      rw [henv.2] at hOv
      have hAbsOv := concretePlaceOverlaps_sound env0 st.cellVal u p hOv
      have hAnyAbs : wdAny (fun u' => placeOverlaps u' p) abs.uninitSubpaths = true :=
        (wdAny_iff _ _).mpr (Exists.intro u (And.intro henv.1 hAbsOv))
      rw [wdNot_true] at hNoUn
      rw [hAnyAbs] at hNoUn; cases hNoUn
  exact (wdAnd_true _ _).mpr (And.intro hLocC hNoUnC)

theorem checkPlaceInitConcrete_of_abs (cfg : CfgProg) (st : CfgState) (abs : AbsState)
    (liveLocs extraLoans : NatSet) (skipLoan : Option LoanId) (doRead : Bool) (p : Place)
    (hInit : subsetNat abs.initLocals st.initLocals = true)
    (hUninit : forall cu, List.Mem cu st.uninitPlaces ->
      Exists fun u => Exists fun env0 => List.Mem u abs.uninitSubpaths /\ cu = evalPlace env0 u)
    (hAux : checkPlaceAux cfg abs liveLocs extraLoans skipLoan doRead p = .ok ()) :
    checkPlaceInitConcrete st p = true := by
  unfold checkPlaceAux at hAux
  cases hIdx : checkIndexReads cfg abs liveLocs extraLoans skipLoan doRead (indexReads p) with
  | error _ => rw [hIdx] at hAux; cases hAux
  | ok u0 =>
    cases u0
    rw [hIdx] at hAux
    have h1 : wdAll (fun idx => concreteIsDefInit st (mkLocalPlace idx)) (indexReads p) = true := by
      refine (wdAll_iff _ _).mpr fun idx hMem => ?_
      have hDef : forall xs, checkIndexReads cfg abs liveLocs extraLoans skipLoan doRead xs = .ok () ->
          List.Mem idx xs -> isDefInit abs (mkLocalPlace idx) = true := by
        intro xs
        induction xs with
        | nil => intro _ hm; cases hm
        | cons x0 rs ih =>
          intro hOk hm
          simp only [checkIndexReads] at hOk
          cases hd : isDefInit abs (mkLocalPlace x0) with
          | false => rw [hd] at hOk; cases hOk
          | true =>
            rw [hd] at hOk
            cases hm with
            | head _ => exact hd
            | tail _ ht =>
              cases doRead with
              | false => exact ih hOk ht
              | true =>
                cases ha : checkAccessWith cfg abs liveLocs extraLoans skipLoan .read (mkLocalPlace x0) with
                | error _ => rw [ha] at hOk; cases hOk
                | ok u1 => cases u1; rw [ha] at hOk; exact ih hOk ht
      exact concreteIsDefInit_of_abs st abs (mkLocalPlace idx) hInit hUninit (hDef _ hIdx hMem)
    have h2 : wdAll (fun q => concreteIsDefInit st q) (derefPrefixes p) = true := by
      refine (wdAll_iff _ _).mpr fun q hMem => ?_
      have hDef : forall qs, checkDerefPrefixes cfg abs liveLocs extraLoans skipLoan doRead qs = .ok () ->
          List.Mem q qs -> isDefInit abs q = true := by
        intro qs
        induction qs with
        | nil => intro _ hm; cases hm
        | cons q0 rs ih =>
          intro hOk hm
          simp only [checkDerefPrefixes] at hOk
          cases hd : isDefInit abs q0 with
          | false => rw [hd] at hOk; cases hOk
          | true =>
            rw [hd] at hOk
            cases hm with
            | head _ => exact hd
            | tail _ ht =>
              cases doRead with
              | false => exact ih hOk ht
              | true =>
                cases ha : checkAccessWith cfg abs liveLocs extraLoans skipLoan .read q0 with
                | error _ => rw [ha] at hOk; cases hOk
                | ok u1 => cases u1; rw [ha] at hOk; exact ih hOk ht
      exact concreteIsDefInit_of_abs st abs q hInit hUninit (hDef _ hAux hMem)
    exact (wdAnd_true _ _).mpr (And.intro h1 h2)

theorem findPoisonedInTags_none (borrows : List CfgRuntimeBorrow) (tags : NatSet)
    (h : forall b, List.Mem b borrows -> memNat b.tag tags = true -> b.poisoned = none) :
    findPoisonedInTags borrows tags = none := by
  induction borrows with
  | nil => rfl
  | cons b bs ih =>
    simp only [findPoisonedInTags]
    cases hm : memNat b.tag tags with
    | false => exact ih (fun b' hb' ht => h b' (List.Mem.tail _ hb') ht)
    | true =>
      rw [h b (List.Mem.head _) hm]
      exact ih (fun b' hb' ht => h b' (List.Mem.tail _ hb') ht)

theorem checkLocalsUnpoisoned_none (st : CfgState) (locs : List LocalId)
    (h : forall x, List.Mem x locs -> checkLocalUnpoisoned st x = none) :
    checkLocalsUnpoisoned st locs = none := by
  induction locs with
  | nil => rfl
  | cons x xs ih =>
    simp only [checkLocalsUnpoisoned, h x (List.Mem.head _)]
    exact ih (fun y hy => h y (List.Mem.tail _ hy))

theorem concreteBorrowConflicts_sound (env0 env1 : LocalId -> Nat) (ln : LoanDecl)
    (b : CfgRuntimeBorrow) (ak : AccessKind) (p : Place)
    (hKind : b.kind = ln.kind) (hPlace : b.place = evalPlace env0 ln.place)
    (hHit : concreteBorrowConflicts b ak (evalPlace env1 p) = true) :
    loanConflicts ln b.isActive ak p = true := by
  unfold concreteBorrowConflicts at hHit
  unfold loanConflicts
  rw [hKind, hPlace] at hHit
  cases hAct : b.isActive with
  | true =>
    rw [hAct] at hHit
    cases hk : ln.kind with
    | shared =>
      rw [hk] at hHit
      cases ak <;> simp only [] at hHit <;> try cases hHit
      . exact concretePlaceOverlaps_sound env0 env1 ln.place p hHit
      . exact concretePlaceOverlaps_sound env0 env1 ln.place p hHit
      . exact concretePlaceOverlaps_sound env0 env1 ln.place p hHit
    | mutLoan =>
      rw [hk] at hHit
      exact concretePlaceOverlaps_sound env0 env1 ln.place p hHit
    | twoPhase =>
      rw [hk] at hHit
      exact concretePlaceOverlaps_sound env0 env1 ln.place p hHit
  | false =>
    rw [hAct] at hHit
    cases ak <;> simp only [] at hHit <;> try cases hHit
    all_goals
      cases (wdOr_true _ _).mp hHit with
      | inl hOv => exact (wdOr_true _ _).mpr (Or.inl (concretePlaceOverlaps_sound env0 env1 ln.place p hOv))
      | inr hSp => exact (wdOr_true _ _).mpr (Or.inl (concreteIsStrictPrefix_sound env1 env0 p ln.place hSp))

theorem checkAccessList_no_conflict (cfg : CfgProg) (abs : AbsState)
    (skipLoan : Option LoanId) (ak : AccessKind) (accessPlace : Place)
    (ls : List LoanId) (hOk : checkAccessList cfg abs skipLoan ak accessPlace ls = .ok ())
    (lid : LoanId) (hMem : List.Mem lid ls) (hNoSkip : skipMatch skipLoan lid = false) :
    wdAnd (memNat lid abs.active) (loanConflicts (loanAt cfg lid) true ak accessPlace) = false /\
    wdAnd (memNat lid abs.reserved) (loanConflicts (loanAt cfg lid) false ak accessPlace) = false := by
  induction ls with
  | nil => cases hMem
  | cons l0 rs ih =>
    simp only [checkAccessList] at hOk
    cases hsk : skipMatch skipLoan l0 with
    | true =>
      rw [hsk] at hOk
      cases hMem with
      | head _ => rw [hsk] at hNoSkip; cases hNoSkip
      | tail _ ht => exact ih hOk ht
    | false =>
      rw [hsk] at hOk
      cases hA : wdAnd (memNat l0 abs.active) (loanConflicts (loanAt cfg l0) true ak accessPlace) with
      | true => rw [hA] at hOk; cases hOk
      | false =>
        rw [hA] at hOk
        cases hR : wdAnd (memNat l0 abs.reserved) (loanConflicts (loanAt cfg l0) false ak accessPlace) with
        | true => rw [hR] at hOk; cases hOk
        | false =>
          rw [hR] at hOk
          cases hMem with
          | head _ => exact And.intro hA hR
          | tail _ ht => exact ih hOk ht

theorem poisonBorrowOne_preserves (cfg : CfgProg) (abs : AbsState)
    (skipLoan : Option LoanId) (ak : AccessKind) (accessPlace : Place) (env1 : LocalId -> Nat)
    (ls : List LoanId) (b : CfgRuntimeBorrow)
    (hOk : checkAccessList cfg abs skipLoan ak accessPlace ls = .ok ())
    (hUnp : b.poisoned = none)
    (hKind : b.kind = (loanAt cfg b.loanId).kind)
    (hPlace : Exists fun env0 => b.place = evalPlace env0 (loanAt cfg b.loanId).place)
    (hAct : b.isActive = true -> memNat b.loanId abs.active = true)
    (hRes : b.isActive = false -> memNat b.loanId abs.reserved = true)
    (hIn : memNat b.loanId ls = true) :
    (poisonBorrowOne skipLoan ak (evalPlace env1 accessPlace) b).poisoned = none := by
  unfold poisonBorrowOne
  rw [hUnp]
  cases hsk : skipMatch skipLoan b.loanId with
  | true => exact hUnp
  | false =>
    cases hHit : concreteBorrowConflicts b ak (evalPlace env1 accessPlace) with
    | false => exact hUnp
    | true =>
      let .intro env0 hEqP := hPlace
      have hConf := concreteBorrowConflicts_sound env0 env1 (loanAt cfg b.loanId) b ak accessPlace hKind hEqP hHit
      let .intro hNoA hNoR := checkAccessList_no_conflict cfg abs skipLoan ak accessPlace ls hOk b.loanId
        ((memNat_iff _ _).mp hIn) hsk
      cases hBAct : b.isActive with
      | true =>
        rw [hBAct] at hConf
        rw [hAct hBAct, hConf] at hNoA
        cases hNoA
      | false =>
        rw [hBAct] at hConf
        rw [hRes hBAct, hConf] at hNoR
        cases hNoR

theorem poisonBorrowOne_fields (skipLoan : Option LoanId) (ak : AccessKind)
    (cp : ConcretePlace) (b : CfgRuntimeBorrow) :
    let b' := poisonBorrowOne skipLoan ak cp b
    b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
    b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
    (b'.poisoned = none -> b.poisoned = none) := by
  unfold poisonBorrowOne
  cases hp : b.poisoned with
  | some _ => simp [hp]
  | none =>
    cases skipMatch skipLoan b.loanId
    . cases concreteBorrowConflicts b ak cp <;> simp [hp]
    . simp [hp]

theorem poisonPlaceAuxConcrete_fields (st : CfgState) (skipLoan : Option LoanId) (p : Place) :
    let st' := poisonPlaceAuxConcrete st skipLoan p
    st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\ st'.initLocals = st.initLocals /\
    st'.uninitPlaces = st.uninitPlaces /\ st'.cellVal = st.cellVal /\
    st'.oracle = st.oracle /\ st'.stepCount = st.stepCount /\ st'.nextTag = st.nextTag /\
    st'.localBorrows = st.localBorrows /\ st'.twoPhaseCur = st.twoPhaseCur /\
    st'.escapedTags = st.escapedTags /\ st'.originLoans = st.originLoans /\
    st'.originReach = st.originReach /\ st'.halted = st.halted := by
  simp [poisonPlaceAuxConcrete]

theorem poisonPlaceAuxConcrete_preserves (cfg : CfgProg) (st : CfgState) (abs : AbsState)
    (liveLocs extraLoans : NatSet) (skipLoan : Option LoanId) (p : Place)
    (hAux : checkPlaceAux cfg abs liveLocs extraLoans skipLoan true p = .ok ())
    (hBorrows : forall b, List.Mem b st.borrows ->
      b.kind = (loanAt cfg b.loanId).kind /\
      (Exists fun env0 => b.place = evalPlace env0 (loanAt cfg b.loanId).place) /\
      (b.poisoned = none ->
        (b.isActive = true -> memNat b.loanId abs.active = true) /\
        (b.isActive = false -> memNat b.loanId abs.reserved = true))) :
    (forall b', List.Mem b' (poisonPlaceAuxConcrete st skipLoan p).borrows ->
      Exists fun b => List.Mem b st.borrows /\
        b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
        b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
        (b'.poisoned = none -> b.poisoned = none) /\
        (b.poisoned = none ->
          memNat b.loanId (unionNat (liveLoans cfg abs.originLoans liveLocs) extraLoans) = true ->
          b'.poisoned = none)) := by
  have hStep : forall (ak : AccessKind) (accP : Place) (bs : List CfgRuntimeBorrow),
      checkAccessWith cfg abs liveLocs extraLoans skipLoan ak accP = .ok () ->
      (forall b', List.Mem b' bs ->
        Exists fun b => List.Mem b st.borrows /\
          b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
          b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
          (b'.poisoned = none -> b.poisoned = none) /\
          (b.poisoned = none ->
            memNat b.loanId (unionNat (liveLoans cfg abs.originLoans liveLocs) extraLoans) = true ->
            b'.poisoned = none)) ->
      forall b'', List.Mem b'' (poisonBorrows bs skipLoan ak (evalPlace st.cellVal accP)) ->
        Exists fun b => List.Mem b st.borrows /\
          b''.tag = b.tag /\ b''.loanId = b.loanId /\ b''.origin = b.origin /\
          b''.place = b.place /\ b''.kind = b.kind /\ b''.isActive = b.isActive /\
          (b''.poisoned = none -> b.poisoned = none) /\
          (b.poisoned = none ->
            memNat b.loanId (unionNat (liveLoans cfg abs.originLoans liveLocs) extraLoans) = true ->
            b''.poisoned = none) := by
    intro ak accP bs hOk hPrev b'' hb''
    let .intro b' hb' := (wdMap_mem _ _ _).mp hb''
    let .intro b hb := hPrev b' hb'.1
    have hF := poisonBorrowOne_fields skipLoan ak (evalPlace st.cellVal accP) b'
    rw [<- hb'.2]
    refine Exists.intro b (And.intro hb.1 (And.intro (Eq.trans hF.1 hb.2.1)
      (And.intro (Eq.trans hF.2.1 hb.2.2.1) (And.intro (Eq.trans hF.2.2.1 hb.2.2.2.1)
      (And.intro (Eq.trans hF.2.2.2.1 hb.2.2.2.2.1) (And.intro (Eq.trans hF.2.2.2.2.1 hb.2.2.2.2.2.1)
      (And.intro (Eq.trans hF.2.2.2.2.2.1 hb.2.2.2.2.2.2.1)
      (And.intro (fun h => hb.2.2.2.2.2.2.2.1 (hF.2.2.2.2.2.2 h)) (fun hbu hIn => ?_)))))))))
    have hb'u := hb.2.2.2.2.2.2.2.2 hbu hIn
    have hB := hBorrows b hb.1
    exact poisonBorrowOne_preserves cfg abs skipLoan ak accP st.cellVal _ b' hOk hb'u
      (by rw [hb.2.2.2.2.2.1, hb.2.2.1]; exact hB.1)
      (by rw [hb.2.2.2.2.1, hb.2.2.1]; exact hB.2.1)
      (fun hia => by rw [hb.2.2.1]; exact (hB.2.2 hbu).1 (by rw [<- hb.2.2.2.2.2.2.1]; exact hia))
      (fun hia => by rw [hb.2.2.1]; exact (hB.2.2 hbu).2 (by rw [<- hb.2.2.2.2.2.2.1]; exact hia))
      (by rw [hb.2.2.1]; exact hIn)
  have hBase : forall b', List.Mem b' st.borrows ->
      Exists fun b => List.Mem b st.borrows /\
        b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
        b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
        (b'.poisoned = none -> b.poisoned = none) /\
        (b.poisoned = none ->
          memNat b.loanId (unionNat (liveLoans cfg abs.originLoans liveLocs) extraLoans) = true ->
          b'.poisoned = none) :=
    fun b hb => Exists.intro b (And.intro hb (And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro rfl (And.intro rfl (And.intro rfl (And.intro (fun h => h) (fun h _ => h)))))))))
  unfold checkPlaceAux at hAux
  cases hIdx : checkIndexReads cfg abs liveLocs extraLoans skipLoan true (indexReads p) with
  | error _ => rw [hIdx] at hAux; cases hAux
  | ok u0 =>
    cases u0
    rw [hIdx] at hAux
    have hFold1 : forall (idxs : List LocalId) (bs : List CfgRuntimeBorrow),
        checkIndexReads cfg abs liveLocs extraLoans skipLoan true idxs = .ok () ->
        (forall b', List.Mem b' bs ->
          Exists fun b => List.Mem b st.borrows /\
            b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
            b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
            (b'.poisoned = none -> b.poisoned = none) /\
            (b.poisoned = none ->
              memNat b.loanId (unionNat (liveLoans cfg abs.originLoans liveLocs) extraLoans) = true ->
              b'.poisoned = none)) ->
        forall b', List.Mem b' (wdFoldl (fun s idx => poisonBorrows s skipLoan .read (evalPlace st.cellVal (mkLocalPlace idx))) bs idxs) ->
          Exists fun b => List.Mem b st.borrows /\
            b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
            b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
            (b'.poisoned = none -> b.poisoned = none) /\
            (b.poisoned = none ->
              memNat b.loanId (unionNat (liveLoans cfg abs.originLoans liveLocs) extraLoans) = true ->
              b'.poisoned = none) := by
      intro idxs
      induction idxs with
      | nil => intro _ _ h; exact h
      | cons i0 rs ih =>
        intro bs hOk hP
        simp only [checkIndexReads] at hOk
        cases hd : isDefInit abs (mkLocalPlace i0) with
        | false => rw [hd] at hOk; cases hOk
        | true =>
          rw [hd] at hOk
          cases ha : checkAccessWith cfg abs liveLocs extraLoans skipLoan .read (mkLocalPlace i0) with
          | error _ => rw [ha] at hOk; cases hOk
          | ok u1 =>
            cases u1; rw [ha] at hOk
            exact ih _ hOk (hStep .read (mkLocalPlace i0) bs ha hP)
    have hFold2 : forall (qs : List Place) (bs : List CfgRuntimeBorrow),
        checkDerefPrefixes cfg abs liveLocs extraLoans skipLoan true qs = .ok () ->
        (forall b', List.Mem b' bs ->
          Exists fun b => List.Mem b st.borrows /\
            b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
            b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
            (b'.poisoned = none -> b.poisoned = none) /\
            (b.poisoned = none ->
              memNat b.loanId (unionNat (liveLoans cfg abs.originLoans liveLocs) extraLoans) = true ->
              b'.poisoned = none)) ->
        forall b', List.Mem b' (wdFoldl (fun s q => poisonBorrows s skipLoan .read (evalPlace st.cellVal q)) bs qs) ->
          Exists fun b => List.Mem b st.borrows /\
            b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
            b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
            (b'.poisoned = none -> b.poisoned = none) /\
            (b.poisoned = none ->
              memNat b.loanId (unionNat (liveLoans cfg abs.originLoans liveLocs) extraLoans) = true ->
              b'.poisoned = none) := by
      intro qs
      induction qs with
      | nil => intro _ _ h; exact h
      | cons q0 rs ih =>
        intro bs hOk hP
        simp only [checkDerefPrefixes] at hOk
        cases hd : isDefInit abs q0 with
        | false => rw [hd] at hOk; cases hOk
        | true =>
          rw [hd] at hOk
          cases ha : checkAccessWith cfg abs liveLocs extraLoans skipLoan .read q0 with
          | error _ => rw [ha] at hOk; cases hOk
          | ok u1 =>
            cases u1; rw [ha] at hOk
            exact ih _ hOk (hStep .read q0 bs ha hP)
    exact hFold2 (derefPrefixes p) _ hAux (hFold1 (indexReads p) st.borrows hIdx hBase)

/- 3. `checkStmtAbs` matches `transferStmtAbs` and block-level extraction -/
theorem checkCallArgs_eq_transfer (cfg : CfgProg) (st st' : AbsState)
    (baseLive extraLoans : NatSet) (args : List Place) (moves : List Bool)
    (h : checkCallArgs cfg st baseLive extraLoans args moves = .ok st') :
    st' = transferCallArgs st args moves := by
  induction args generalizing st moves with
  | nil => cases h; rfl
  | cons a ra ih =>
    cases moves with
    | nil => cases h; rfl
    | cons m rm =>
      simp only [checkCallArgs] at h
      cases h1 : checkPlaceAux cfg st (unionNat baseLive (argsLocals ra)) extraLoans none true a with
      | error _ => rw [h1] at h; cases h
      | ok u1 =>
        cases u1; rw [h1] at h
        cases h2 : isDefInit st a with
        | false => rw [h2] at h; cases h
        | true =>
          rw [h2] at h
          cases m with
          | true =>
            cases h3 : checkAccessWith cfg st (unionNat baseLive (argsLocals ra)) extraLoans none .write a with
            | error _ => rw [h3] at h; cases h
            | ok u2 => cases u2; rw [h3] at h; exact ih (markPlaceUninit st a) rm h
          | false =>
            cases h3 : checkAccessWith cfg st (unionNat baseLive (argsLocals ra)) extraLoans none .read a with
            | error _ => rw [h3] at h; cases h
            | ok u2 => cases u2; rw [h3] at h; exact ih st rm h

theorem checkStmtAbs_eq_transfer (cfg : CfgProg) (univ : OriginMap)
    (st st' : AbsState) (liveAfter : NatSet) (stmt : CfgStmt)
    (h : checkStmtAbs cfg univ st liveAfter stmt = .ok st') :
    st' = transferStmtAbs cfg st stmt := by
  cases stmt with
  | storageLive x =>
    simp only [checkStmtAbs] at h
    split at h; . cases h
    cases h; rfl
  | storageDead x =>
    simp only [checkStmtAbs] at h
    split at h; . cases h
    cases h; rfl
  | drop x =>
    simp only [checkStmtAbs] at h
    split at h; . cases h
    cases h; rfl
  | assign lhs rhs outs =>
    cases rhs with
    | constVal v =>
      simp only [checkStmtAbs] at h
      split at h; . cases h
      split at h; . cases h
      split at h; . cases h
      cases h; rfl
    | copy p =>
      simp only [checkStmtAbs] at h
      split at h; . cases h
      split at h; . cases h
      split at h; . cases h
      split at h; . cases h
      rename_i _ _ _ st2 hR _ _ _ _
      cases h
      split at hR; . cases hR
      split at hR; . cases hR
      split at hR; . cases hR
      cases hR; rfl
    | move p =>
      simp only [checkStmtAbs] at h
      split at h; . cases h
      split at h; . cases h
      split at h; . cases h
      split at h; . cases h
      rename_i _ _ _ st2 hR _ _ _ _
      cases h
      split at hR; . cases hR
      split at hR; . cases hR
      split at hR; . cases hR
      cases hR; rfl
  | borrow dst lid outs =>
    simp only [checkStmtAbs] at h
    split at h; . cases h
    split at h; . cases h
    split at h; . cases h
    split at h; . cases h
    split at h; . cases h
    cases h; rfl
  | activateTwoPhase lid =>
    simp only [checkStmtAbs] at h
    split at h; . cases h
    . cases h
    . split at h; . cases h
      split at h; . cases h
      split at h; . cases h
      split at h; . cases h
      cases h; rfl
  | placeMention p =>
    simp only [checkStmtAbs] at h
    split at h; . cases h
    cases h; rfl
  | matchPattern p binds outs rd =>
    simp only [checkStmtAbs] at h
    split at h; . cases h
    split at h; . cases h
    split at h; . cases h
    split at h; . cases h
    cases h; rfl
  | call ck args moves retLoc subs caps hrtb =>
    simp only [checkStmtAbs] at h
    cases h1 : checkCallArgs cfg st (removeNat retLoc liveAfter)
      (interNat (argsOrigLoans cfg st.originLoans args)
        (liveLoans cfg (propagateEdgesAbs cfg st (callAllEdges subs caps hrtb)).originLoans liveAfter))
      args moves with
    | error _ => rw [h1] at h; cases h
    | ok st2 =>
      rw [h1] at h
      split at h; . cases h
      split at h; . cases h
      split at h; . cases h
      rename_i _ st2' hEqSt _ _ _ _
      cases hEqSt
      cases h
      rw [checkCallArgs_eq_transfer cfg st st2 _ _ args moves h1]
      rfl
  | usePlace p =>
    simp only [checkStmtAbs] at h
    split at h; . cases h
    split at h; . cases h
    split at h; . cases h
    cases h; rfl

theorem checkStmtsAbs_eq_foldl (cfg : CfgProg) (univ : OriginMap) (endLive : NatSet)
    (st stEnd : AbsState) (stmts : List CfgStmt)
    (h : checkStmtsAbs cfg univ endLive st stmts = .ok stEnd) :
    stEnd = wdFoldl (transferStmtAbs cfg) st stmts := by
  induction stmts generalizing st with
  | nil => cases h; rfl
  | cons s rs ih =>
    simp only [checkStmtsAbs] at h
    cases h1 : checkStmtAbs cfg univ st (liveStmtsBefore cfg rs endLive) s with
    | error _ => rw [h1] at h; cases h
    | ok st1 =>
      rw [h1] at h
      have hEq := checkStmtAbs_eq_transfer cfg univ st st1 _ s h1
      rw [hEq] at h
      exact ih (transferStmtAbs cfg st s) h

theorem checkStmtsAbs_at (cfg : CfgProg) (univ : OriginMap) (endLive : NatSet)
    (s0 sEnd : AbsState) (stmts : List CfgStmt)
    (h : checkStmtsAbs cfg univ endLive s0 stmts = .ok sEnd)
    (i : Nat) (stmt : CfgStmt) (hGet : wdGetOpt stmts i = some stmt) :
    checkStmtAbs cfg univ (wdFoldl (transferStmtAbs cfg) s0 (stmts.take i))
      (liveStmtsBefore cfg (stmts.drop (i + 1)) endLive) stmt =
      .ok (wdFoldl (transferStmtAbs cfg) s0 (stmts.take (i + 1))) := by
  induction stmts generalizing s0 i with
  | nil => cases hGet
  | cons s rs ih =>
    simp only [checkStmtsAbs] at h
    cases h1 : checkStmtAbs cfg univ s0 (liveStmtsBefore cfg rs endLive) s with
    | error _ => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      have hEq := checkStmtAbs_eq_transfer cfg univ s0 s1 _ s h1
      cases i with
      | zero =>
        cases hGet
        simp only [List.take, List.drop, wdFoldl]
        rw [hEq] at h1
        exact h1
      | succ j =>
        rw [hEq] at h
        exact ih (transferStmtAbs cfg s0 s) h j hGet

theorem verifyBlocks_mem (cfg : CfgProg) (ann : CfgAnalysis) (bbs : List BlockId)
    (h : verifyBlocks cfg ann bbs = .ok ()) (bb : BlockId) (hMem : List.Mem bb bbs) :
    verifyBlock cfg ann bb = .ok () := by
  induction bbs with
  | nil => cases hMem
  | cons b0 rs ih =>
    simp only [verifyBlocks] at h
    cases hb : verifyBlock cfg ann b0 with
    | error _ => rw [hb] at h; cases h
    | ok u0 =>
      cases u0; rw [hb] at h
      cases hMem with
      | head _ => exact hb
      | tail _ ht => exact ih h ht

theorem verifyAnalysis_unpack (cfg : CfgProg) (ann : CfgAnalysis)
    (h : ValidAnalysis cfg ann) :
    wfCfgBool cfg = true /\
    verifyReachClosed cfg ann.reachable = true /\
    verifyUnivValid cfg ann.univ = true /\
    verifyLiveValid cfg ann.reachable ann.liveEntry = true /\
    ann.blockEntry.length = cfg.blocks.length /\
    absLe (initAbsState cfg) (blockEntryAt cfg ann cfg.entry) = true /\
    (forall bb, memNat bb ann.reachable = true -> verifyBlock cfg ann bb = .ok ()) := by
  unfold ValidAnalysis verifyAnalysis at h
  cases hWf : wfCfgBool cfg with
  | false => rw [hWf] at h; cases h
  | true =>
    rw [hWf] at h
    cases hR : verifyReachClosed cfg ann.reachable with
    | false => rw [hR] at h; cases h
    | true =>
      rw [hR] at h
      cases hU : verifyUnivValid cfg ann.univ with
      | false => rw [hU] at h; cases h
      | true =>
        rw [hU] at h
        cases hL : verifyLiveValid cfg ann.reachable ann.liveEntry with
        | false => rw [hL] at h; cases h
        | true =>
          rw [hL] at h
          cases hE : wdAnd (wdEqNat ann.blockEntry.length cfg.blocks.length)
                           (absLe (initAbsState cfg) (blockEntryAt cfg ann cfg.entry)) with
          | false => rw [hE] at h; cases h
          | true =>
            rw [hE] at h
            let .intro hLen hInit := (wdAnd_true _ _).mp hE
            exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
              (And.intro ((wdEqNat_true _ _).mp hLen) (And.intro hInit
                (fun bb hbb => verifyBlocks_mem cfg ann ann.reachable h bb ((memNat_iff bb _).mp hbb)))))))

theorem wfIndexed_get {a : Type} (idOf : a -> Nat) (okOf : a -> Bool)
    (xs : List a) (start i : Nat) (x : a)
    (h : wfIndexed idOf okOf start xs = true) (hGet : wdGetOpt xs i = some x) :
    idOf x = start + i /\ okOf x = true := by
  induction xs generalizing start i with
  | nil => cases hGet
  | cons y r ih =>
    let .intro h1 h2 := (wdAnd_true _ _).mp h
    let .intro hid hok := (wdAnd_true _ _).mp h1
    cases i with
    | zero =>
      cases hGet
      exact And.intro (by rw [(wdEqNat_true _ _).mp hid]; omega) hok
    | succ j =>
      let .intro hid' hok' := ih (start + 1) j h2 hGet
      exact And.intro (by omega) hok'

theorem wfCfg_block_stmt (cfg : CfgProg) (bb i : Nat) (stmt : CfgStmt)
    (hWf : wfCfgBool cfg = true) (hBb : bb < cfg.blocks.length)
    (hGet : wdGetOpt (blockAt cfg bb).stmts i = some stmt) :
    wfStmt cfg.locals.length cfg.origins.length cfg.loans.length stmt = true := by
  unfold wfCfgBool at hWf
  let .intro _ h1 := (wdAnd_true _ _).mp hWf
  let .intro _ h2 := (wdAnd_true _ _).mp h1
  let .intro _ h3 := (wdAnd_true _ _).mp h2
  let .intro _ h4 := (wdAnd_true _ _).mp h3
  let .intro _ h5 := (wdAnd_true _ _).mp h4
  let .intro _ h6 := (wdAnd_true _ _).mp h5
  have hBlkOpt : Exists fun blk => wdGetOpt cfg.blocks bb = some blk := by
    have hAux : forall (xs : List CfgBlock) (k : Nat), k < xs.length -> Exists fun b => wdGetOpt xs k = some b := by
      intro xs; induction xs with
      | nil => intro _ hk; simp at hk
      | cons y r ih => intro k hk; cases k with | zero => exact Exists.intro y rfl | succ j => exact ih j (Nat.lt_of_succ_lt_succ hk)
    exact hAux cfg.blocks bb hBb
  let .intro blk hBlk := hBlkOpt
  let .intro _ hBlkOk := wfIndexed_get _ _ cfg.blocks 0 bb blk h6 hBlk
  let .intro hStmts _ := (wdAnd_true _ _).mp hBlkOk
  have hEqBlk : blockAt cfg bb = blk := by simp [blockAt, wdGetD, hBlk]
  rw [hEqBlk] at hGet
  exact (wdAll_iff _ _).mp hStmts stmt (wdGetOpt_mem blk.stmts i stmt hGet)

theorem wfCfg_loan (cfg : CfgProg) (lid : LoanId)
    (hWf : wfCfgBool cfg = true) (hLid : lid < cfg.loans.length) :
    (loanAt cfg lid).origin < cfg.origins.length /\
    wfPlace cfg.locals.length (loanAt cfg lid).place = true := by
  unfold wfCfgBool at hWf
  let .intro _ h1 := (wdAnd_true _ _).mp hWf
  let .intro _ h2 := (wdAnd_true _ _).mp h1
  let .intro _ h3 := (wdAnd_true _ _).mp h2
  let .intro _ h4 := (wdAnd_true _ _).mp h3
  let .intro _ h5 := (wdAnd_true _ _).mp h4
  let .intro hLoans _ := (wdAnd_true _ _).mp h5
  have hOpt : Exists fun ln => wdGetOpt cfg.loans lid = some ln := by
    have hAux : forall (xs : List LoanDecl) (k : Nat), k < xs.length -> Exists fun b => wdGetOpt xs k = some b := by
      intro xs; induction xs with
      | nil => intro _ hk; simp at hk
      | cons y r ih => intro k hk; cases k with | zero => exact Exists.intro y rfl | succ j => exact ih j (Nat.lt_of_succ_lt_succ hk)
    exact hAux cfg.loans lid hLid
  let .intro ln hLn := hOpt
  let .intro _ hOk := wfIndexed_get _ _ cfg.loans 0 lid ln hLoans hLn
  let .intro hOrg hPl := (wdAnd_true _ _).mp hOk
  have hEq : loanAt cfg lid = ln := by simp [loanAt, wdGetD, hLn]
  rw [hEq]
  exact And.intro ((wdLtNat_true _ _).mp hOrg) hPl

theorem wfCfg_local_origin (cfg : CfgProg) (x o : Nat)
    (hWf : wfCfgBool cfg = true) (hx : x < cfg.locals.length)
    (ho : List.Mem o (localAt cfg x).origins) : o < cfg.origins.length := by
  unfold wfCfgBool at hWf
  let .intro _ h1 := (wdAnd_true _ _).mp hWf
  let .intro _ h2 := (wdAnd_true _ _).mp h1
  let .intro _ h3 := (wdAnd_true _ _).mp h2
  let .intro hLocs _ := (wdAnd_true _ _).mp h3
  have hOpt : Exists fun lc => wdGetOpt cfg.locals x = some lc := by
    have hAux : forall (xs : List LocalDecl) (k : Nat), k < xs.length -> Exists fun b => wdGetOpt xs k = some b := by
      intro xs; induction xs with
      | nil => intro _ hk; simp at hk
      | cons y r ih => intro k hk; cases k with | zero => exact Exists.intro y rfl | succ j => exact ih j (Nat.lt_of_succ_lt_succ hk)
    exact hAux cfg.locals x hx
  let .intro lc hLc := hOpt
  let .intro _ hOk := wfIndexed_get _ _ cfg.locals 0 x lc hLocs hLc
  have hEq : localAt cfg x = lc := by simp [localAt, wdGetD, hLc]
  rw [hEq] at ho
  exact (wdLtNat_true _ _).mp ((wdAll_iff _ _).mp hOk o ho)

theorem wfCfg_reach_lt (cfg : CfgProg) (ann : CfgAnalysis) (bb : BlockId)
    (hValid : ValidAnalysis cfg ann) (hBb : memNat bb ann.reachable = true) :
    bb < cfg.blocks.length := by
  have hU := verifyAnalysis_unpack cfg ann hValid
  let .intro _ h1 := (wdAnd_true _ _).mp hU.2.1
  let .intro hLtAll _ := (wdAnd_true _ _).mp h1
  exact (wdLtNat_true _ _).mp ((wdAll_iff _ _).mp hLtAll bb ((memNat_iff bb _).mp hBb))

theorem verifyUniv_eq_closure (cfg : CfgProg) (ann : CfgAnalysis)
    (hValid : ValidAnalysis cfg ann) : eqMap ann.univ (univClosureOf cfg) = true := by
  have hU := verifyAnalysis_unpack cfg ann hValid
  have hUv := hU.2.2.1
  unfold verifyUnivValid at hUv
  let .intro _ h1 := (wdAnd_true _ _).mp hUv
  let .intro _ h2 := (wdAnd_true _ _).mp h1
  let .intro _ h3 := (wdAnd_true _ _).mp h2
  let .intro _ h4 := (wdAnd_true _ _).mp h3
  exact h4

end MiniRustTy.WallD
