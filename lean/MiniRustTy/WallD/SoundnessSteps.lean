/-
  MiniRustTy.WallD.SoundnessSteps
  Point-indexed concrete-to-abstract simulation helpers (`PointRel`) and
  per-statement soundness lemmas for all 10 Wall D CFG statements and
  3 terminators.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.SoundnessAux

namespace MiniRustTy.WallD

/- Point-indexed simulation relation (matches `StateRel` at `(bb, stmtIdx)`) -/
def PointRel (cfg : CfgProg) (abs : AbsState) (live : NatSet) (st : CfgState) : Prop :=
  st.localBorrows.length = cfg.locals.length /\
  st.originLoans.length = cfg.origins.length /\
  st.originReach.length = cfg.origins.length /\
  subsetNat abs.initLocals st.initLocals = true /\
  (forall cu, List.Mem cu st.uninitPlaces ->
    Exists fun u => Exists fun env0 => List.Mem u abs.uninitSubpaths /\ cu = evalPlace env0 u) /\
  subsetMap st.originLoans abs.originLoans = true /\
  subsetMap st.originReach abs.originReach = true /\
  (forall b, List.Mem b st.borrows ->
    b.tag < st.nextTag /\
    b.loanId < cfg.loans.length /\
    b.origin = (loanAt cfg b.loanId).origin /\
    b.kind = (loanAt cfg b.loanId).kind /\
    (b.isActive = false -> b.kind = .twoPhase) /\
    (Exists fun env0 => b.place = evalPlace env0 (loanAt cfg b.loanId).place) /\
    (b.poisoned = none ->
      (b.isActive = true -> memNat b.loanId abs.active = true) /\
      (b.isActive = false -> memNat b.loanId abs.reserved = true))) /\
  (forall x b, x < cfg.locals.length -> List.Mem b st.borrows ->
    memNat b.tag (getMapSet st.localBorrows x) = true ->
    (Exists fun o =>
      List.Mem o (localAt cfg x).origins /\
      memNat b.loanId (getMapSet abs.originLoans o) = true) /\
    (memNat x live = true -> b.poisoned = none)) /\
  (forall b, List.Mem b st.borrows ->
    memNat b.tag st.escapedTags = true ->
    (Exists fun u =>
      u < cfg.origins.length /\
      isNonLocalOrigin cfg u = true /\
      memNat b.loanId (getMapSet abs.originLoans u) = true) /\
    b.poisoned = none) /\
  (forall lid t b, List.Mem (lid, t) st.twoPhaseCur -> List.Mem b st.borrows ->
    b.tag = t -> b.loanId = lid) /\
  ((forall x t, x < cfg.locals.length -> memNat t (getMapSet st.localBorrows x) = true -> t < st.nextTag) /\
   (forall t, memNat t st.escapedTags = true -> t < st.nextTag) /\
   (forall lid t, List.Mem (lid, t) st.twoPhaseCur -> t < st.nextTag))

theorem stateRel_to_pointRel (cfg : CfgProg) (ann : CfgAnalysis) (st : CfgState)
    (h : StateRel cfg ann st) :
    st.halted = false /\
    memNat st.bb ann.reachable = true /\
    st.stmtIdx <= (blockAt cfg st.bb).stmts.length /\
    PointRel cfg (absAt cfg ann st.bb st.stmtIdx) (liveAt cfg ann st.bb st.stmtIdx) st := by
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2))

theorem pointRel_to_stateRel (cfg : CfgProg) (ann : CfgAnalysis) (st : CfgState)
    (hHalt : st.halted = false)
    (hReach : memNat st.bb ann.reachable = true)
    (hIdx : st.stmtIdx <= (blockAt cfg st.bb).stmts.length)
    (hP : PointRel cfg (absAt cfg ann st.bb st.stmtIdx) (liveAt cfg ann st.bb st.stmtIdx) st) :
    StateRel cfg ann st := by
  exact And.intro hHalt (And.intro hReach (And.intro hIdx hP))

theorem wfPlace_local_lt (nLoc : Nat) (p : Place) (h : wfPlace nLoc p = true) :
    p.localId < nLoc :=
  (wdLtNat_true _ _).mp ((wdAnd_true _ _).mp h).1

theorem wfPlace_indexReads_lt (nLoc : Nat) (p : Place) (h : wfPlace nLoc p = true)
    (idx : LocalId) (hMem : List.Mem idx (indexReads p)) : idx < nLoc := by
  let .intro _ hProjs := (wdAnd_true _ _).mp h
  have hAux : forall (ps : List ProjElem),
      wdAll (wfProjElem nLoc) ps = true -> List.Mem idx (indexReadsProjs ps) -> idx < nLoc := by
    intro ps
    induction ps with
    | nil => intro _ hm; cases hm
    | cons e r ih =>
      intro hall hm
      let .intro he hr := (wdAnd_true _ _).mp hall
      cases e with
      | field _ => exact ih hr hm
      | deref => exact ih hr hm
      | constIndex _ => exact ih hr hm
      | subslice _ _ => exact ih hr hm
      | index l =>
        cases hm with
        | head _ => exact (wdLtNat_true _ _).mp he
        | tail _ ht => exact ih hr ht
  exact hAux p.projs hProjs hMem

/- Core PointRel utility lemmas -/
theorem pointRel_checkLocalUnpoisoned {cfg : CfgProg} {abs : AbsState} {live : NatSet} {st : CfgState}
    (hP : PointRel cfg abs live st) (x : LocalId)
    (hx : x < cfg.locals.length) (hLive : memNat x live = true) :
    checkLocalUnpoisoned st x = none := by
  refine findPoisonedInTags_none st.borrows (getMapSet st.localBorrows x) fun b hb ht => ?_
  exact (hP.2.2.2.2.2.2.2.2.1 x b hx hb ht).2 hLive

theorem pointRel_checkEscapedUnpoisoned {cfg : CfgProg} {abs : AbsState} {live : NatSet} {st : CfgState}
    (hP : PointRel cfg abs live st) : checkEscapedUnpoisoned st = none := by
  refine findPoisonedInTags_none st.borrows st.escapedTags fun b hb ht => ?_
  exact (hP.2.2.2.2.2.2.2.2.2.1 b hb ht).2

theorem pointRel_checkPlaceUnpoisoned {cfg : CfgProg} {abs : AbsState} {live : NatSet} {st : CfgState}
    (hP : PointRel cfg abs live st) (p : Place)
    (hWf : wfPlace cfg.locals.length p = true)
    (hIdxLive : forall idx, List.Mem idx (indexReads p) -> memNat idx live = true)
    (hDerefLive : placeDerefNonEmpty p = true -> memNat p.localId live = true) :
    checkPlaceUnpoisonedConcrete st p = none := by
  unfold checkPlaceUnpoisonedConcrete
  have h1 : checkLocalsUnpoisoned st (indexReads p) = none :=
    checkLocalsUnpoisoned_none st (indexReads p) fun idx hi =>
      pointRel_checkLocalUnpoisoned hP idx (wfPlace_indexReads_lt cfg.locals.length p hWf idx hi) (hIdxLive idx hi)
  rw [h1]
  cases hd : placeDerefNonEmpty p with
  | false => rfl
  | true => exact pointRel_checkLocalUnpoisoned hP p.localId (wfPlace_local_lt cfg.locals.length p hWf) (hDerefLive hd)

theorem pointRel_absLe_mono {cfg : CfgProg} {abs1 abs2 : AbsState} {live1 live2 : NatSet} {st : CfgState}
    (hP : PointRel cfg abs1 live1 st)
    (hLe : absLe abs1 abs2 = true)
    (hLiveSub : subsetNat live2 live1 = true) :
    PointRel cfg abs2 live2 st := by
  unfold absLe at hLe
  let .intro hInit h1 := (wdAnd_true _ _).mp hLe
  let .intro hUn h2 := (wdAnd_true _ _).mp h1
  let .intro hRes h3 := (wdAnd_true _ _).mp h2
  let .intro hAct h4 := (wdAnd_true _ _).mp h3
  let .intro hOL hOR := (wdAnd_true _ _).mp h4
  refine And.intro hP.1 (And.intro hP.2.1 (And.intro hP.2.2.1
    (And.intro (subsetNat_trans hInit hP.2.2.2.1) (And.intro ?_
      (And.intro (subsetMap_trans hP.2.2.2.2.2.1 hOL) (And.intro (subsetMap_trans hP.2.2.2.2.2.2.1 hOR)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ hP.2.2.2.2.2.2.2.2.2.2)))))))))
  . intro cu hcu
    let .intro u hu := hP.2.2.2.2.1 cu hcu
    let .intro env0 he := hu
    exact Exists.intro u (Exists.intro env0 (And.intro ((subsetPlace_iff _ _).mp hUn u he.1) he.2))
  . intro b hb
    have hB := hP.2.2.2.2.2.2.2.1 b hb
    refine And.intro hB.1 (And.intro hB.2.1 (And.intro hB.2.2.1 (And.intro hB.2.2.2.1
      (And.intro hB.2.2.2.2.1 (And.intro hB.2.2.2.2.2.1 (fun hnp => ?_))))))
    exact And.intro (fun ha => (subsetNat_iff _ _).mp hAct b.loanId ((hB.2.2.2.2.2.2 hnp).1 ha))
                    (fun hr => (subsetNat_iff _ _).mp hRes b.loanId ((hB.2.2.2.2.2.2 hnp).2 hr))
  . intro x b hx hb ht
    have hL := hP.2.2.2.2.2.2.2.2.1 x b hx hb ht
    let .intro o ho := hL.1
    exact And.intro (Exists.intro o (And.intro ho.1 (subsetMap_get hOL o b.loanId ho.2)))
      (fun hlv => hL.2 ((subsetNat_iff _ _).mp hLiveSub x hlv))
  . intro b hb ht
    have hE := hP.2.2.2.2.2.2.2.2.2.1 b hb ht
    let .intro u hu := hE.1
    exact And.intro (Exists.intro u (And.intro hu.1 (And.intro hu.2.1 (subsetMap_get hOL u b.loanId hu.2.2)))) hE.2

/- Master borrow-list transformation preservation lemma -/
theorem pointRel_borrows_map {cfg : CfgProg} {abs : AbsState} {live liveNew : NatSet}
    {st : CfgState} {bsNew : List CfgRuntimeBorrow}
    (hP : PointRel cfg abs live st)
    (hMap : forall b', List.Mem b' bsNew ->
      Exists fun b => List.Mem b st.borrows /\
        b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
        b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
        (b'.poisoned = none -> b.poisoned = none) /\
        (b.poisoned = none -> memNat b.loanId (liveLoans cfg abs.originLoans liveNew) = true -> b'.poisoned = none))
    (hLiveSub : subsetNat liveNew live = true) :
    PointRel cfg abs liveNew { st with borrows := bsNew } := by
  refine And.intro hP.1 (And.intro hP.2.1 (And.intro hP.2.2.1
    (And.intro hP.2.2.2.1 (And.intro hP.2.2.2.2.1
      (And.intro hP.2.2.2.2.2.1 (And.intro hP.2.2.2.2.2.2.1
        (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
  . intro b' hb'
    let .intro b hb := hMap b' hb'
    have hB := hP.2.2.2.2.2.2.2.1 b hb.1
    rw [hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1]
    exact And.intro hB.1 (And.intro hB.2.1 (And.intro hB.2.2.1 (And.intro hB.2.2.2.1
      (And.intro hB.2.2.2.2.1 (And.intro hB.2.2.2.2.2.1 (fun hnp => hB.2.2.2.2.2.2 (hb.2.2.2.2.2.2.2.1 hnp)))))))
  . intro x b' hx hb' ht
    let .intro b hb := hMap b' hb'
    rw [hb.2.1] at ht
    have hL := hP.2.2.2.2.2.2.2.2.1 x b hx hb.1 ht
    let .intro o ho := hL.1
    refine And.intro (Exists.intro o (And.intro ho.1 (by rw [hb.2.2.1]; exact ho.2))) (fun hlv => ?_)
    have hUnp : b.poisoned = none := hL.2 ((subsetNat_iff _ _).mp hLiveSub x hlv)
    have hInLL : memNat b.loanId (liveLoans cfg abs.originLoans liveNew) = true :=
      (memNat_liveLoans cfg abs.originLoans liveNew b.loanId).mpr
        (Exists.intro o (And.intro ((memNat_liveOrigins cfg liveNew o).mpr
          (Or.inr (Exists.intro x (And.intro hlv ho.1)))) ho.2))
    exact hb.2.2.2.2.2.2.2.2 hUnp hInLL
  . intro b' hb' ht
    let .intro b hb := hMap b' hb'
    rw [hb.2.1] at ht
    have hE := hP.2.2.2.2.2.2.2.2.2.1 b hb.1 ht
    let .intro u hu := hE.1
    have hInLL : memNat b.loanId (liveLoans cfg abs.originLoans liveNew) = true :=
      (memNat_liveLoans cfg abs.originLoans liveNew b.loanId).mpr
        (Exists.intro u (And.intro ((memNat_liveOrigins cfg liveNew u).mpr
          (Or.inl (And.intro hu.1 hu.2.1))) hu.2.2))
    exact And.intro (Exists.intro u (And.intro hu.1 (And.intro hu.2.1 (by rw [hb.2.2.1]; exact hu.2.2))))
      (hb.2.2.2.2.2.2.2.2 hE.2 hInLL)
  . refine And.intro ?_ hP.2.2.2.2.2.2.2.2.2.2.2
    intro lid t b' htp hb' htag
    let .intro b hb := hMap b' hb'
    rw [hb.2.2.1]
    exact hP.2.2.2.2.2.2.2.2.2.2.1 lid t b htp hb.1 (Eq.trans hb.2.1.symm htag)

theorem pointRel_poisonBorrows {cfg : CfgProg} {abs : AbsState} {live liveNew extra : NatSet}
    {st : CfgState} {skipLoan : Option LoanId} {ak : AccessKind} {accP : Place}
    (hP : PointRel cfg abs live st)
    (hOk : checkAccessWith cfg abs liveNew extra skipLoan ak accP = .ok ())
    (hLiveSub : subsetNat liveNew live = true) :
    PointRel cfg abs liveNew
      { st with borrows := poisonBorrows st.borrows skipLoan ak (evalPlace st.cellVal accP) } /\
    (forall b', List.Mem b' (poisonBorrows st.borrows skipLoan ak (evalPlace st.cellVal accP)) ->
      Exists fun b => List.Mem b st.borrows /\
        b'.tag = b.tag /\ b'.loanId = b.loanId /\
        (b'.poisoned = none -> b.poisoned = none) /\
        (b.poisoned = none -> memNat b.loanId extra = true -> b'.poisoned = none)) := by
  have hMap : forall b', List.Mem b' (poisonBorrows st.borrows skipLoan ak (evalPlace st.cellVal accP)) ->
      Exists fun b => List.Mem b st.borrows /\
        b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
        b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
        (b'.poisoned = none -> b.poisoned = none) /\
        (b.poisoned = none ->
          memNat b.loanId (unionNat (liveLoans cfg abs.originLoans liveNew) extra) = true ->
          b'.poisoned = none) := by
    intro b' hb'
    let .intro b hb := (wdMap_mem _ _ _).mp hb'
    have hF := poisonBorrowOne_fields skipLoan ak (evalPlace st.cellVal accP) b
    have hB := hP.2.2.2.2.2.2.2.1 b hb.1
    rw [<- hb.2]
    refine Exists.intro b (And.intro hb.1 (And.intro hF.1 (And.intro hF.2.1 (And.intro hF.2.2.1
      (And.intro hF.2.2.2.1 (And.intro hF.2.2.2.2.1 (And.intro hF.2.2.2.2.2.1
        (And.intro hF.2.2.2.2.2.2 (fun hbu hIn => ?_)))))))))
    exact poisonBorrowOne_preserves cfg abs skipLoan ak accP st.cellVal _ b hOk hbu
      hB.2.2.2.1 hB.2.2.2.2.2.1 (fun ha => (hB.2.2.2.2.2.2 hbu).1 ha)
      (fun hr => (hB.2.2.2.2.2.2 hbu).2 hr) hIn
  refine And.intro (pointRel_borrows_map hP (fun b' hb' => ?_) hLiveSub) (fun b' hb' => ?_)
  . let .intro b hb := hMap b' hb'
    exact Exists.intro b (And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1
      (And.intro hb.2.2.2.1 (And.intro hb.2.2.2.2.1 (And.intro hb.2.2.2.2.2.1
        (And.intro hb.2.2.2.2.2.2.1 (And.intro hb.2.2.2.2.2.2.2.1
          (fun hbu hll => hb.2.2.2.2.2.2.2.2 hbu ((memNat_unionNat _ _ _).mpr (Or.inl hll)))))))))))
  . let .intro b hb := hMap b' hb'
    exact Exists.intro b (And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1
      (And.intro hb.2.2.2.2.2.2.2.1
        (fun hbu hex => hb.2.2.2.2.2.2.2.2 hbu ((memNat_unionNat _ _ _).mpr (Or.inr hex)))))))

theorem pointRel_poisonPlaceAux {cfg : CfgProg} {abs : AbsState} {live liveNew extra : NatSet}
    {st : CfgState} {skipLoan : Option LoanId} {p : Place}
    (hP : PointRel cfg abs live st)
    (hAux : checkPlaceAux cfg abs liveNew extra skipLoan true p = .ok ())
    (hLiveSub : subsetNat liveNew live = true) :
    PointRel cfg abs liveNew (poisonPlaceAuxConcrete st skipLoan p) /\
    (forall b', List.Mem b' (poisonPlaceAuxConcrete st skipLoan p).borrows ->
      Exists fun b => List.Mem b st.borrows /\
        b'.tag = b.tag /\ b'.loanId = b.loanId /\
        (b'.poisoned = none -> b.poisoned = none) /\
        (b.poisoned = none -> memNat b.loanId extra = true -> b'.poisoned = none)) := by
  have hB : forall b, List.Mem b st.borrows ->
      b.kind = (loanAt cfg b.loanId).kind /\
      (Exists fun env0 => b.place = evalPlace env0 (loanAt cfg b.loanId).place) /\
      (b.poisoned = none ->
        (b.isActive = true -> memNat b.loanId abs.active = true) /\
        (b.isActive = false -> memNat b.loanId abs.reserved = true)) := by
    intro b hb
    have h0 := hP.2.2.2.2.2.2.2.1 b hb
    exact And.intro h0.2.2.2.1 (And.intro h0.2.2.2.2.2.1 h0.2.2.2.2.2.2)
  have hMap := poisonPlaceAuxConcrete_preserves cfg st abs liveNew extra skipLoan p hAux hB
  refine And.intro (pointRel_borrows_map hP (fun b' hb' => ?_) hLiveSub) (fun b' hb' => ?_)
  . let .intro b hb := hMap b' hb'
    exact Exists.intro b (And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1
      (And.intro hb.2.2.2.1 (And.intro hb.2.2.2.2.1 (And.intro hb.2.2.2.2.2.1
        (And.intro hb.2.2.2.2.2.2.1 (And.intro hb.2.2.2.2.2.2.2.1
          (fun hbu hll => hb.2.2.2.2.2.2.2.2 hbu ((memNat_unionNat _ _ _).mpr (Or.inl hll)))))))))))
  . let .intro b hb := hMap b' hb'
    exact Exists.intro b (And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1
      (And.intro hb.2.2.2.2.2.2.2.1
        (fun hbu hex => hb.2.2.2.2.2.2.2.2 hbu ((memNat_unionNat _ _ _).mpr (Or.inr hex)))))))

/- Init / Uninit update preservation helpers -/
theorem pointRel_markUninit {cfg : CfgProg} {abs : AbsState} {live : NatSet} {st : CfgState}
    (hP : PointRel cfg abs live st) (p : Place) :
    PointRel cfg (markPlaceUninit abs p) live (markConcreteUninit st p) := by
  have hInit : subsetNat (markPlaceUninit abs p).initLocals (markConcreteUninit st p).initLocals = true := by
    unfold markPlaceUninit markConcreteUninit
    cases p.projs with
    | cons _ _ => exact hP.2.2.2.1
    | nil =>
      refine (subsetNat_iff _ _).mpr fun x hx => ?_
      let .intro hne hm := (memNat_removeNat _ _ _).mp hx
      exact (memNat_removeNat _ _ _).mpr (And.intro hne ((subsetNat_iff _ _).mp hP.2.2.2.1 x hm))
  have hUn : forall cu, List.Mem cu (markConcreteUninit st p).uninitPlaces ->
      Exists fun u => Exists fun env0 => List.Mem u (markPlaceUninit abs p).uninitSubpaths /\ cu = evalPlace env0 u := by
    intro cu hcu
    cases hcu with
    | head _ =>
      exact Exists.intro p (Exists.intro st.cellVal
        (And.intro ((memPlace_insertPlace p p abs.uninitSubpaths).mpr (Or.inl rfl)) rfl))
    | tail _ ht =>
      let .intro u hu := hP.2.2.2.2.1 cu ht
      let .intro env0 he := hu
      exact Exists.intro u (Exists.intro env0
        (And.intro ((memPlace_insertPlace u p abs.uninitSubpaths).mpr (Or.inr he.1)) he.2))
  exact And.intro hP.1 (And.intro hP.2.1 (And.intro hP.2.2.1
    (And.intro hInit (And.intro hUn hP.2.2.2.2.2))))

theorem pointRel_markLocalInit {cfg : CfgProg} {abs : AbsState} {live : NatSet} {st : CfgState}
    (hP : PointRel cfg abs live st) (loc : LocalId) :
    PointRel cfg (markLocalInit abs loc) live (markConcreteLocalInit st loc) := by
  have hInit : subsetNat (markLocalInit abs loc).initLocals (markConcreteLocalInit st loc).initLocals = true := by
    refine (subsetNat_iff _ _).mpr fun x hx => ?_
    cases (memNat_insertNat _ _ _).mp hx with
    | inl h => exact (memNat_insertNat _ _ _).mpr (Or.inl h)
    | inr hm => exact (memNat_insertNat _ _ _).mpr (Or.inr ((subsetNat_iff _ _).mp hP.2.2.2.1 x hm))
  have hUn : forall cu, List.Mem cu (markConcreteLocalInit st loc).uninitPlaces ->
      Exists fun u => Exists fun env0 => List.Mem u (markLocalInit abs loc).uninitSubpaths /\ cu = evalPlace env0 u := by
    intro cu hcu
    let .intro hMem hNe := (wdFilter_mem _ _ _).mp hcu
    let .intro u hu := hP.2.2.2.2.1 cu hMem
    let .intro env0 he := hu
    have hNeU : wdNot (wdEqNat u.localId loc) = true := by
      have hLocEq : cu.localId = u.localId := by rw [he.2]; rfl
      rw [<- hLocEq]; exact hNe
    exact Exists.intro u (Exists.intro env0
      (And.intro ((wdFilter_mem _ _ _).mpr (And.intro he.1 hNeU)) he.2))
  exact And.intro hP.1 (And.intro hP.2.1 (And.intro hP.2.2.1
    (And.intro hInit (And.intro hUn hP.2.2.2.2.2))))

theorem pointRel_markPlaceInit {cfg : CfgProg} {abs : AbsState} {live : NatSet} {st : CfgState}
    (hP : PointRel cfg abs live st) (p : Place) :
    PointRel cfg (markPlaceInit abs p) live (markConcreteInit st p) := by
  cases p with | mk loc projs =>
  unfold markPlaceInit markConcreteInit
  cases projs with
  | nil => exact pointRel_markLocalInit hP loc
  | cons e r =>
    simp only []
    cases hDyn : hasDynamicIndex (Place.mk loc (e :: r)) with
    | true => exact hP
    | false =>
      have hUn : forall cu,
          List.Mem cu (wdFilter (fun cu => wdNot (concreteIsPrefix (evalPlace st.cellVal (Place.mk loc (e :: r))) cu)) st.uninitPlaces) ->
          Exists fun u => Exists fun env0 =>
            List.Mem u (removePrefixPlaces (Place.mk loc (e :: r)) abs.uninitSubpaths) /\ cu = evalPlace env0 u := by
        intro cu hcu
        let .intro hMem hNotPfx := (wdFilter_mem _ _ _).mp hcu
        let .intro u hu := hP.2.2.2.2.1 cu hMem
        let .intro env0 he := hu
        have hNotAbs : wdNot (isPrefix (Place.mk loc (e :: r)) u) = true := by
          rw [wdNot_true]
          cases hpfx : isPrefix (Place.mk loc (e :: r)) u with
          | false => rfl
          | true =>
            have hCP := concreteIsPrefix_of_isPrefix_noDyn st.cellVal env0 (Place.mk loc (e :: r)) u hDyn hpfx
            rw [<- he.2] at hCP
            rw [wdNot_true] at hNotPfx
            rw [hCP] at hNotPfx; cases hNotPfx
        exact Exists.intro u (Exists.intro env0
          (And.intro ((wdFilter_mem _ _ _).mpr (And.intro he.1 hNotAbs)) he.2))
      exact And.intro hP.1 (And.intro hP.2.1 (And.intro hP.2.2.1
        (And.intro hP.2.2.2.1 (And.intro hUn hP.2.2.2.2.2))))

theorem pointRel_propagateEdges {cfg : CfgProg} {abs : AbsState} {live : NatSet} {st : CfgState}
    (hP : PointRel cfg abs live st) (edges : List OutlivesEdge) :
    PointRel cfg (propagateEdgesAbs cfg abs edges) live (propagateConcreteEdges cfg st edges) := by
  have hSub := propagateEdges_subsetMap cfg st abs edges hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1
  have hAbsLenL : abs.originLoans.length = cfg.origins.length := by
    rw [<- ((subsetMap_iff _ _).mp hP.2.2.2.2.2.1).1]; exact hP.2.1
  have hAbsLenR : abs.originReach.length = cfg.origins.length := by
    rw [<- ((subsetMap_iff _ _).mp hP.2.2.2.2.2.2.1).1]; exact hP.2.2.1
  have hSup := propagateEdgesAbs_supset cfg abs edges (Eq.trans hAbsLenL hAbsLenR.symm)
  have hLenR' : (propagateConcreteEdges cfg st edges).originReach.length = cfg.origins.length := by
    unfold propagateConcreteEdges closeReach
    rw [closeReachAux_length, foldl_addEdgeRaw_length]; exact hP.2.2.1
  have hLenL' : (propagateConcreteEdges cfg st edges).originLoans.length = cfg.origins.length := by
    unfold propagateConcreteEdges
    rw [propagateLoansAlongReach_length]; exact hLenR'
  refine And.intro hP.1 (And.intro hLenL' (And.intro hLenR'
    (And.intro hP.2.2.2.1 (And.intro hP.2.2.2.2.1 (And.intro hSub.1 (And.intro hSub.2
      (And.intro hP.2.2.2.2.2.2.2.1 (And.intro ?_ (And.intro ?_ hP.2.2.2.2.2.2.2.2.2.2)))))))))
  . intro x b hx hb ht
    have hL := hP.2.2.2.2.2.2.2.2.1 x b hx hb ht
    let .intro o ho := hL.1
    exact And.intro (Exists.intro o (And.intro ho.1 (subsetMap_get hSup.1 o b.loanId ho.2))) hL.2
  . intro b hb ht
    have hE := hP.2.2.2.2.2.2.2.2.2.1 b hb ht
    let .intro u hu := hE.1
    exact And.intro (Exists.intro u (And.intro hu.1 (And.intro hu.2.1 (subsetMap_get hSup.1 u b.loanId hu.2.2)))) hE.2

theorem filterTagsForLocal_mem {cfg : CfgProg} {st : CfgState} {dst : LocalId} {tags : NatSet}
    {t : Nat} (ht : memNat t (filterTagsForLocal cfg st dst tags) = true) :
    memNat t tags = true /\
    (forall b, List.Mem b st.borrows -> b.tag = t ->
      Exists fun o => List.Mem o (localAt cfg dst).origins /\
        memNat b.loanId (getMapSet st.originLoans o) = true) := by
  let .intro hMem hFit := (wdFilter_mem _ _ _).mp ((memNat_iff t _).mp ht)
  refine And.intro ((memNat_iff t tags).mpr hMem) (fun b hb hEq => ?_)
  have hAll := (wdAll_iff _ _).mp hFit b hb
  rw [(wdEqNat_true b.tag t).mpr hEq] at hAll
  let .intro o ho := (wdAny_iff _ _).mp hAll
  exact Exists.intro o ho

theorem addEscapedFromTags_mem {cfg : CfgProg} {st : CfgState} {tags : NatSet}
    {t : Nat} (ht : memNat t (addEscapedFromTags cfg st tags).escapedTags = true) :
    memNat t st.escapedTags = true \/
    (memNat t tags = true /\
      forall b, List.Mem b st.borrows -> b.tag = t ->
        Exists fun u => u < cfg.origins.length /\ isNonLocalOrigin cfg u = true /\
          memNat b.loanId (getMapSet st.originLoans u) = true) := by
  unfold addEscapedFromTags at ht
  cases (memNat_unionNat t st.escapedTags _).mp ht with
  | inl hOld => exact Or.inl hOld
  | inr hNew =>
    let .intro hMem hAll := (wdFilter_mem _ _ _).mp ((memNat_iff t _).mp hNew)
    refine Or.inr (And.intro ((memNat_iff t tags).mpr hMem) (fun b hb hEq => ?_))
    have hOne := (wdAll_iff _ _).mp hAll b hb
    rw [(wdEqNat_true b.tag t).mpr hEq] at hOne
    let .intro u hu := (wdAny_iff _ _).mp hOne
    have hNL := (memNat_nonLocalOrigins cfg u).mp ((memNat_iff u _).mpr hu.1)
    exact Exists.intro u (And.intro hNL.1 (And.intro hNL.2 hu.2))

/- Per-statement soundness lemmas (all 10 statements!) -/

theorem step_storageLive_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {x : LocalId}
    (hP : PointRel cfg abs (liveStmtBefore cfg (.storageLive x) liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter (.storageLive x) = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st (.storageLive x) = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hEqAbs := checkStmtAbs_eq_transfer cfg ann.univ abs abs' liveAfter (.storageLive x) hChk
  simp only [checkStmtAbs] at hChk
  cases hAcc : checkAccess cfg abs liveAfter none .dropOrDead (mkLocalPlace x) with
  | error _ => rw [hAcc] at hChk; cases hChk
  | ok u0 =>
    cases u0
    have hAccWith : checkAccessWith cfg abs (removeNat x liveAfter) [] none .dropOrDead (mkLocalPlace x) = .ok () := by
      unfold checkAccessWith
      have hSub : forall lid, List.Mem lid (unionNat (liveLoans cfg abs.originLoans (removeNat x liveAfter)) []) ->
          List.Mem lid (liveLoans cfg abs.originLoans liveAfter) := by
        intro lid hl
        cases (memNat_unionNat lid _ []).mp ((memNat_iff _ _).mpr hl) with
        | inr hc => cases hc
        | inl h1 =>
          let .intro o ho := (memNat_liveLoans _ _ _ _).mp h1
          refine (memNat_iff _ _).mp ((memNat_liveLoans _ _ _ _).mpr (Exists.intro o (And.intro ?_ ho.2)))
          cases (memNat_liveOrigins _ _ _).mp ho.1 with
          | inl hnl => exact (memNat_liveOrigins _ _ _).mpr (Or.inl hnl)
          | inr hx =>
            let .intro y hy := hx
            exact (memNat_liveOrigins _ _ _).mpr (Or.inr (Exists.intro y (And.intro ((memNat_removeNat _ _ _).mp hy.1).2 hy.2)))
      have hList : forall ls, (forall lid, List.Mem lid ls -> List.Mem lid (liveLoans cfg abs.originLoans liveAfter)) ->
          checkAccessList cfg abs none .dropOrDead (mkLocalPlace x) ls = .ok () := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons l0 rs ih =>
          intro hS
          let .intro hA hR := checkAccessList_no_conflict cfg abs none .dropOrDead (mkLocalPlace x) _ hAcc l0 (hS l0 (List.Mem.head _)) rfl
          simp only [checkAccessList, skipMatch, hA, hR]
          exact ih (fun l hl => hS l (List.Mem.tail _ hl))
      exact hList _ hSub
    have hPoi := (pointRel_poisonBorrows hP hAccWith (subsetNat_refl _)).1
    have hEsc := pointRel_checkEscapedUnpoisoned hPoi
    simp only [stepStmtConcrete, hEsc]
    refine Exists.intro _ (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
    rw [hEqAbs]
    have hInit : subsetNat (removeNat x abs.initLocals) (removeNat x st.initLocals) = true := by
      refine (subsetNat_iff _ _).mpr fun y hy => ?_
      let .intro hne hm := (memNat_removeNat _ _ _).mp hy
      exact (memNat_removeNat _ _ _).mpr (And.intro hne ((subsetNat_iff _ _).mp hPoi.2.2.2.1 y hm))
    have hUn : forall cu, List.Mem cu (wdFilter (fun cu => wdNot (wdEqNat cu.localId x)) st.uninitPlaces) ->
        Exists fun u => Exists fun env0 => List.Mem u (removeLocalPlaces x abs.uninitSubpaths) /\ cu = evalPlace env0 u := by
      intro cu hcu
      let .intro hm hne := (wdFilter_mem _ _ _).mp hcu
      let .intro u hu := hPoi.2.2.2.2.1 cu hm
      let .intro env0 he := hu
      have hneU : wdNot (wdEqNat u.localId x) = true := by
        have hEqL : cu.localId = u.localId := by rw [he.2]; rfl
        rw [<- hEqL]; exact hne
      exact Exists.intro u (Exists.intro env0 (And.intro ((wdFilter_mem _ _ _).mpr (And.intro he.1 hneU)) he.2))
    refine And.intro (by rw [wdSet_length]; exact hPoi.1)
      (And.intro hPoi.2.1 (And.intro hPoi.2.2.1 (And.intro hInit (And.intro hUn
        (And.intro hPoi.2.2.2.2.2.1 (And.intro hPoi.2.2.2.2.2.2.1
          (And.intro hPoi.2.2.2.2.2.2.2.1 (And.intro ?_ (And.intro hPoi.2.2.2.2.2.2.2.2.2.1
            (And.intro hPoi.2.2.2.2.2.2.2.2.2.2.1 (And.intro ?_ hPoi.2.2.2.2.2.2.2.2.2.2.2.2)))))))))))
    . intro y b hy hb ht
      cases hEqY : wdEqNat x y with
      | true =>
        have hxy := (wdEqNat_true x y).mp hEqY
        subst hxy
        unfold getMapSet at ht
        rw [wdGetD_wdSet_eq st.localBorrows x [] [] (by rw [hPoi.1]; exact hy)] at ht
        cases ht
      | false =>
        have hne : Not (x = y) := fun h0 => by rw [h0, wdEqNat_refl] at hEqY; cases hEqY
        unfold getMapSet at ht
        rw [wdGetD_wdSet_ne st.localBorrows x y [] [] hne] at ht
        have hL := hPoi.2.2.2.2.2.2.2.2.1 y b hy hb ht
        refine And.intro hL.1 (fun hlv => hL.2 ((memNat_removeNat y x liveAfter).mpr (And.intro (fun h => hne h.symm) hlv)))
    . intro y t hy ht
      cases hEqY : wdEqNat x y with
      | true =>
        have hxy := (wdEqNat_true x y).mp hEqY
        subst hxy
        unfold getMapSet at ht
        rw [wdGetD_wdSet_eq st.localBorrows x [] [] (by rw [hPoi.1]; exact hy)] at ht
        cases ht
      | false =>
        have hne : Not (x = y) := fun h0 => by rw [h0, wdEqNat_refl] at hEqY; cases hEqY
        unfold getMapSet at ht
        rw [wdGetD_wdSet_ne st.localBorrows x y [] [] hne] at ht
        exact hPoi.2.2.2.2.2.2.2.2.2.2.2.1 y t hy ht

theorem checkAccessList_sub {cfg : CfgProg} {abs : AbsState} {skipLoan : Option LoanId}
    {ak : AccessKind} {p : Place} {ls1 ls2 : List LoanId}
    (hOk : checkAccessList cfg abs skipLoan ak p ls2 = .ok ())
    (hSub : forall lid, List.Mem lid ls1 -> List.Mem lid ls2) :
    checkAccessList cfg abs skipLoan ak p ls1 = .ok () := by
  induction ls1 with
  | nil => rfl
  | cons l0 rs ih =>
    simp only [checkAccessList]
    cases hsk : skipMatch skipLoan l0 with
    | true => exact ih (fun l hl => hSub l (List.Mem.tail _ hl))
    | false =>
      let .intro hA hR := checkAccessList_no_conflict cfg abs skipLoan ak p ls2 hOk l0 (hSub l0 (List.Mem.head _)) hsk
      rw [hA, hR]
      exact ih (fun l hl => hSub l (List.Mem.tail _ hl))

theorem liveLoans_mono {cfg : CfgProg} {ol : OriginMap} {l1 l2 : NatSet}
    (hSub : subsetNat l1 l2 = true) (lid : LoanId)
    (hMem : memNat lid (liveLoans cfg ol l1) = true) :
    memNat lid (liveLoans cfg ol l2) = true := by
  let .intro o ho := (memNat_liveLoans _ _ _ _).mp hMem
  refine (memNat_liveLoans _ _ _ _).mpr (Exists.intro o (And.intro ?_ ho.2))
  cases (memNat_liveOrigins _ _ _).mp ho.1 with
  | inl hnl => exact (memNat_liveOrigins _ _ _).mpr (Or.inl hnl)
  | inr hx =>
    let .intro x hx' := hx
    exact (memNat_liveOrigins _ _ _).mpr (Or.inr (Exists.intro x (And.intro ((subsetNat_iff _ _).mp hSub x hx'.1) hx'.2)))

theorem step_storageDead_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {x : LocalId}
    (hP : PointRel cfg abs (liveStmtBefore cfg (.storageDead x) liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter (.storageDead x) = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st (.storageDead x) = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hEqAbs := checkStmtAbs_eq_transfer cfg ann.univ abs abs' liveAfter (.storageDead x) hChk
  simp only [checkStmtAbs] at hChk
  cases hAcc : checkAccess cfg abs liveAfter none .dropOrDead (mkLocalPlace x) with
  | error _ => rw [hAcc] at hChk; cases hChk
  | ok u0 =>
    cases u0
    have hAccWith : checkAccessWith cfg abs (removeNat x liveAfter) [] none .dropOrDead (mkLocalPlace x) = .ok () := by
      refine checkAccessList_sub hAcc fun lid hl => ?_
      cases (memNat_unionNat lid _ []).mp ((memNat_iff _ _).mpr hl) with
      | inr hc => cases hc
      | inl h1 =>
        exact (memNat_iff _ _).mp (liveLoans_mono
          ((subsetNat_iff _ _).mpr fun y hy => ((memNat_removeNat y x liveAfter).mp hy).2) lid h1)
    have hPoi := (pointRel_poisonBorrows hP hAccWith (subsetNat_refl _)).1
    have hEsc := pointRel_checkEscapedUnpoisoned hPoi
    simp only [stepStmtConcrete, hEsc]
    refine Exists.intro _ (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
    rw [hEqAbs]
    have hInit : subsetNat (removeNat x abs.initLocals) (removeNat x st.initLocals) = true := by
      refine (subsetNat_iff _ _).mpr fun y hy => ?_
      let .intro hne hm := (memNat_removeNat _ _ _).mp hy
      exact (memNat_removeNat _ _ _).mpr (And.intro hne ((subsetNat_iff _ _).mp hPoi.2.2.2.1 y hm))
    have hUn : forall cu, List.Mem cu (evalPlace st.cellVal (mkLocalPlace x) :: st.uninitPlaces) ->
        Exists fun u => Exists fun env0 => List.Mem u (insertPlace (mkLocalPlace x) abs.uninitSubpaths) /\ cu = evalPlace env0 u := by
      intro cu hcu
      cases hcu with
      | head _ => exact Exists.intro (mkLocalPlace x) (Exists.intro st.cellVal
          (And.intro ((memPlace_insertPlace _ _ _).mpr (Or.inl rfl)) rfl))
      | tail _ ht =>
        let .intro u hu := hPoi.2.2.2.2.1 cu ht
        let .intro env0 he := hu
        exact Exists.intro u (Exists.intro env0 (And.intro ((memPlace_insertPlace _ _ _).mpr (Or.inr he.1)) he.2))
    refine And.intro (by rw [wdSet_length]; exact hPoi.1)
      (And.intro hPoi.2.1 (And.intro hPoi.2.2.1 (And.intro hInit (And.intro hUn
        (And.intro hPoi.2.2.2.2.2.1 (And.intro hPoi.2.2.2.2.2.2.1
          (And.intro hPoi.2.2.2.2.2.2.2.1 (And.intro ?_ (And.intro hPoi.2.2.2.2.2.2.2.2.2.1
            (And.intro hPoi.2.2.2.2.2.2.2.2.2.2.1 (And.intro ?_ hPoi.2.2.2.2.2.2.2.2.2.2.2.2)))))))))))
    . intro y b hy hb ht
      cases hEqY : wdEqNat x y with
      | true =>
        have hxy := (wdEqNat_true x y).mp hEqY
        subst hxy
        unfold getMapSet at ht
        rw [wdGetD_wdSet_eq st.localBorrows x [] [] (by rw [hPoi.1]; exact hy)] at ht
        cases ht
      | false =>
        have hne : Not (x = y) := fun h0 => by rw [h0, wdEqNat_refl] at hEqY; cases hEqY
        unfold getMapSet at ht
        rw [wdGetD_wdSet_ne st.localBorrows x y [] [] hne] at ht
        have hL := hPoi.2.2.2.2.2.2.2.2.1 y b hy hb ht
        refine And.intro hL.1 (fun hlv => hL.2 ((memNat_removeNat y x liveAfter).mpr (And.intro (fun h => hne h.symm) hlv)))
    . intro y t hy ht
      cases hEqY : wdEqNat x y with
      | true =>
        have hxy := (wdEqNat_true x y).mp hEqY
        subst hxy
        unfold getMapSet at ht
        rw [wdGetD_wdSet_eq st.localBorrows x [] [] (by rw [hPoi.1]; exact hy)] at ht
        cases ht
      | false =>
        have hne : Not (x = y) := fun h0 => by rw [h0, wdEqNat_refl] at hEqY; cases hEqY
        unfold getMapSet at ht
        rw [wdGetD_wdSet_ne st.localBorrows x y [] [] hne] at ht
        exact hPoi.2.2.2.2.2.2.2.2.2.2.2.1 y t hy ht

theorem step_drop_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {x : LocalId}
    (hWfStmt : x < cfg.locals.length)
    (hP : PointRel cfg abs (liveStmtBefore cfg (.drop x) liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter (.drop x) = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st (.drop x) = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hEqAbs := checkStmtAbs_eq_transfer cfg ann.univ abs abs' liveAfter (.drop x) hChk
  simp only [checkStmtAbs] at hChk
  cases hAcc : checkAccess cfg abs liveAfter none .dropOrDead (mkLocalPlace x) with
  | error _ => rw [hAcc] at hChk; cases hChk
  | ok u0 =>
    cases u0
    have hUnpX : checkLocalUnpoisoned st x = none :=
      pointRel_checkLocalUnpoisoned hP x hWfStmt ((memNat_insertNat x x liveAfter).mpr (Or.inl rfl))
    have hAccWith : checkAccessWith cfg abs liveAfter [] none .dropOrDead (mkLocalPlace x) = .ok () :=
      checkAccessList_sub hAcc fun lid hl => by
        cases (memNat_unionNat lid _ []).mp ((memNat_iff _ _).mpr hl) with
        | inl h1 => exact (memNat_iff _ _).mp h1
        | inr hc => cases hc
    have hSubLive : subsetNat liveAfter (insertNat x liveAfter) = true :=
      (subsetNat_iff _ _).mpr fun y hy => (memNat_insertNat y x liveAfter).mpr (Or.inr hy)
    have hPoi := (pointRel_poisonBorrows hP hAccWith hSubLive).1
    have hEsc := pointRel_checkEscapedUnpoisoned hPoi
    simp only [stepStmtConcrete, hUnpX, hEsc]
    refine Exists.intro _ (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
    rw [hEqAbs]
    have hInit : subsetNat (removeNat x abs.initLocals) (removeNat x st.initLocals) = true := by
      refine (subsetNat_iff _ _).mpr fun y hy => ?_
      let .intro hne hm := (memNat_removeNat _ _ _).mp hy
      exact (memNat_removeNat _ _ _).mpr (And.intro hne ((subsetNat_iff _ _).mp hPoi.2.2.2.1 y hm))
    have hUn : forall cu, List.Mem cu (evalPlace st.cellVal (mkLocalPlace x) :: st.uninitPlaces) ->
        Exists fun u => Exists fun env0 => List.Mem u (insertPlace (mkLocalPlace x) abs.uninitSubpaths) /\ cu = evalPlace env0 u := by
      intro cu hcu
      cases hcu with
      | head _ => exact Exists.intro (mkLocalPlace x) (Exists.intro st.cellVal
          (And.intro ((memPlace_insertPlace _ _ _).mpr (Or.inl rfl)) rfl))
      | tail _ ht =>
        let .intro u hu := hPoi.2.2.2.2.1 cu ht
        let .intro env0 he := hu
        exact Exists.intro u (Exists.intro env0 (And.intro ((memPlace_insertPlace _ _ _).mpr (Or.inr he.1)) he.2))
    refine And.intro (by rw [wdSet_length]; exact hPoi.1)
      (And.intro hPoi.2.1 (And.intro hPoi.2.2.1 (And.intro hInit (And.intro hUn
        (And.intro hPoi.2.2.2.2.2.1 (And.intro hPoi.2.2.2.2.2.2.1
          (And.intro hPoi.2.2.2.2.2.2.2.1 (And.intro ?_ (And.intro hPoi.2.2.2.2.2.2.2.2.2.1
            (And.intro hPoi.2.2.2.2.2.2.2.2.2.2.1 (And.intro ?_ hPoi.2.2.2.2.2.2.2.2.2.2.2.2)))))))))))
    . intro y b hy hb ht
      cases hEqY : wdEqNat x y with
      | true =>
        have hxy := (wdEqNat_true x y).mp hEqY
        subst hxy
        unfold getMapSet at ht
        rw [wdGetD_wdSet_eq st.localBorrows x [] [] (by rw [hPoi.1]; exact hy)] at ht
        cases ht
      | false =>
        have hne : Not (x = y) := fun h0 => by rw [h0, wdEqNat_refl] at hEqY; cases hEqY
        unfold getMapSet at ht
        rw [wdGetD_wdSet_ne st.localBorrows x y [] [] hne] at ht
        exact hPoi.2.2.2.2.2.2.2.2.1 y b hy hb ht
    . intro y t hy ht
      cases hEqY : wdEqNat x y with
      | true =>
        have hxy := (wdEqNat_true x y).mp hEqY
        subst hxy
        unfold getMapSet at ht
        rw [wdGetD_wdSet_eq st.localBorrows x [] [] (by rw [hPoi.1]; exact hy)] at ht
        cases ht
      | false =>
        have hne : Not (x = y) := fun h0 => by rw [h0, wdEqNat_refl] at hEqY; cases hEqY
        unfold getMapSet at ht
        rw [wdGetD_wdSet_ne st.localBorrows x y [] [] hne] at ht
        exact hPoi.2.2.2.2.2.2.2.2.2.2.2.1 y t hy ht

theorem step_placeMention_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {p : Place}
    (hWfP : wfPlace cfg.locals.length p = true)
    (hP : PointRel cfg abs (liveStmtBefore cfg (.placeMention p) liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter (.placeMention p) = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st (.placeMention p) = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hEqAbs := checkStmtAbs_eq_transfer cfg ann.univ abs abs' liveAfter (.placeMention p) hChk
  simp only [checkStmtAbs] at hChk
  cases hAux : checkPlaceAux cfg abs liveAfter [] none true p with
  | error _ => rw [hAux] at hChk; cases hChk
  | ok u0 =>
    cases u0
    have hInitP := checkPlaceInitConcrete_of_abs cfg st abs liveAfter [] none true p hP.2.2.2.1 hP.2.2.2.2.1 hAux
    have hUnpP : checkPlaceUnpoisonedConcrete st p = none := by
      refine pointRel_checkPlaceUnpoisoned hP p hWfP (fun idx hi => ?_) (fun hd => ?_)
      . simp only [liveStmtBefore]
        refine (memNat_unionNat _ _ _).mpr (Or.inr ?_)
        cases placeDerefNonEmpty p
        . exact (memNat_natSetOfList _ _).mpr hi
        . exact (memNat_insertNat _ _ _).mpr (Or.inr ((memNat_natSetOfList _ _).mpr hi))
      . simp only [liveStmtBefore, hd]
        exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl)))
    have hSubLive : subsetNat liveAfter (liveStmtBefore cfg (.placeMention p) liveAfter) = true :=
      (subsetNat_iff _ _).mpr fun y hy => (memNat_unionNat _ _ _).mpr (Or.inl hy)
    have hPoi := (pointRel_poisonPlaceAux hP hAux hSubLive).1
    have hEsc := pointRel_checkEscapedUnpoisoned hPoi
    simp only [stepStmtConcrete, hInitP, hUnpP, hEsc]
    rw [hEqAbs]
    exact Exists.intro _ (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl hPoi))))

theorem step_usePlace_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {p : Place}
    (hWfP : wfPlace cfg.locals.length p = true)
    (hP : PointRel cfg abs (liveStmtBefore cfg (.usePlace p) liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter (.usePlace p) = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st (.usePlace p) = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hEqAbs := checkStmtAbs_eq_transfer cfg ann.univ abs abs' liveAfter (.usePlace p) hChk
  simp only [checkStmtAbs] at hChk
  cases hAux : checkPlaceAux cfg abs liveAfter [] none true p with
  | error _ => rw [hAux] at hChk; cases hChk
  | ok u0 =>
    cases u0; rw [hAux] at hChk
    cases hDef : isDefInit abs p with
    | false => rw [hDef] at hChk; cases hChk
    | true =>
      rw [hDef] at hChk
      cases hAcc : checkAccess cfg abs liveAfter none .read p with
      | error _ => rw [hAcc] at hChk; cases hChk
      | ok u1 =>
        cases u1
        have hInitAux := checkPlaceInitConcrete_of_abs cfg st abs liveAfter [] none true p hP.2.2.2.1 hP.2.2.2.2.1 hAux
        have hInitP := concreteIsDefInit_of_abs st abs p hP.2.2.2.1 hP.2.2.2.2.1 hDef
        have hUnpAux : checkPlaceUnpoisonedConcrete st p = none := by
          refine pointRel_checkPlaceUnpoisoned hP p hWfP (fun idx hi => ?_) (fun _ => ?_)
          . exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inr ((memNat_natSetOfList _ _).mpr hi))))
          . exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl)))
        have hUnpLoc : checkLocalUnpoisoned st p.localId = none :=
          pointRel_checkLocalUnpoisoned hP p.localId (wfPlace_local_lt cfg.locals.length p hWfP)
            ((memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl))))
        have hSubLive : subsetNat liveAfter (liveStmtBefore cfg (.usePlace p) liveAfter) = true :=
          (subsetNat_iff _ _).mpr fun y hy => (memNat_unionNat _ _ _).mpr (Or.inl hy)
        have hPoi1 := (pointRel_poisonPlaceAux hP hAux hSubLive).1
        have hAccWith : checkAccessWith cfg abs liveAfter [] none .read p = .ok () :=
          checkAccessList_sub hAcc fun lid hl => by
            cases (memNat_unionNat lid _ []).mp ((memNat_iff _ _).mpr hl) with
            | inl h1 => exact (memNat_iff _ _).mp h1
            | inr hc => cases hc
        have hPoi2 := (pointRel_poisonBorrows hPoi1 hAccWith (subsetNat_refl _)).1
        have hEsc := pointRel_checkEscapedUnpoisoned hPoi2
        simp only [stepStmtConcrete, hInitAux, hInitP, hUnpAux, hUnpLoc, hEsc]
        rw [hEqAbs]
        exact Exists.intro _ (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl hPoi2))))

theorem assocLoanTag_mem (lid t : Nat) (xs : List (Prod LoanId Nat))
    (h : assocLoanTag lid xs = some t) : List.Mem (lid, t) xs := by
  induction xs with
  | nil => cases h
  | cons p rs ih =>
    cases p with | mk l0 t0 =>
    simp only [assocLoanTag] at h
    cases hEq : wdEqNat l0 lid with
    | true =>
      rw [hEq] at h; cases h
      rw [(wdEqNat_true l0 lid).mp hEq]
      exact List.Mem.head _
    | false =>
      rw [hEq] at h
      exact List.Mem.tail _ (ih h)

theorem step_activateTwoPhase_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {lid : LoanId}
    (hWf : wfCfgBool cfg = true)
    (hLidLt : lid < cfg.loans.length)
    (hP : PointRel cfg abs (liveStmtBefore cfg (.activateTwoPhase lid) liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter (.activateTwoPhase lid) = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st (.activateTwoPhase lid) = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hEqAbs := checkStmtAbs_eq_transfer cfg ann.univ abs abs' liveAfter (.activateTwoPhase lid) hChk
  have hWfP := (wfCfg_loan cfg lid hWf hLidLt).2
  simp only [checkStmtAbs] at hChk
  cases hKind : (loanAt cfg lid).kind with
  | shared => rw [hKind] at hChk; cases hChk
  | mutLoan => rw [hKind] at hChk; cases hChk
  | twoPhase =>
    rw [hKind] at hChk
    cases hRes : memNat lid abs.reserved with
    | false => rw [hRes] at hChk; cases hChk
    | true =>
      rw [hRes] at hChk
      cases hNotAct : wdAnd (memNat lid abs.active) (memNat lid (liveLoans cfg abs.originLoans liveAfter)) with
      | true => rw [hNotAct] at hChk; cases hChk
      | false =>
        rw [hNotAct] at hChk
        cases hAux : checkPlaceAux cfg abs liveAfter [] (some lid) true (loanAt cfg lid).place with
        | error _ => rw [hAux] at hChk; cases hChk
        | ok u0 =>
          cases u0; rw [hAux] at hChk
          cases hAcc : checkAccess cfg abs liveAfter (some lid) .write (loanAt cfg lid).place with
          | error _ => rw [hAcc] at hChk; cases hChk
          | ok u1 =>
            cases u1
            have hInitAux := checkPlaceInitConcrete_of_abs cfg st abs liveAfter [] (some lid) true
              (loanAt cfg lid).place hP.2.2.2.1 hP.2.2.2.2.1 hAux
            have hUnpAux : checkPlaceUnpoisonedConcrete st (loanAt cfg lid).place = none := by
              refine pointRel_checkPlaceUnpoisoned hP (loanAt cfg lid).place hWfP (fun idx hi => ?_) (fun _ => ?_)
              . exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inr ((memNat_natSetOfList _ _).mpr hi))))
              . exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl)))
            have hSubLive : subsetNat liveAfter (liveStmtBefore cfg (.activateTwoPhase lid) liveAfter) = true :=
              (subsetNat_iff _ _).mpr fun y hy => (memNat_unionNat _ _ _).mpr (Or.inl hy)
            have hPoi1 := (pointRel_poisonPlaceAux hP hAux hSubLive).1
            have hAccWith : checkAccessWith cfg abs liveAfter [] (some lid) .write (loanAt cfg lid).place = .ok () :=
              checkAccessList_sub hAcc fun l hl => by
                cases (memNat_unionNat l _ []).mp ((memNat_iff _ _).mpr hl) with
                | inl h1 => exact (memNat_iff _ _).mp h1
                | inr hc => cases hc
            have hPoi2 := (pointRel_poisonBorrows hPoi1 hAccWith (subsetNat_refl _)).1
            let st1 := poisonPlaceAuxConcrete st (some lid) (loanAt cfg lid).place
            let b2 := poisonBorrows st1.borrows (some lid) .write (evalPlace st1.cellVal (loanAt cfg lid).place)
            let b3 := match assocLoanTag lid st1.twoPhaseCur with
              | none => b2
              | some t => wdMap (activateBorrowTag t) b2
            let st2 := { st1 with borrows := b3 }
            have hPostAbs : PointRel cfg { abs with active := insertNat lid abs.active } liveAfter st2 := by
              have hLiftAbs : PointRel cfg { abs with active := insertNat lid abs.active } liveAfter
                  { st1 with borrows := b2 } := by
                refine And.intro hPoi2.1 (And.intro hPoi2.2.1 (And.intro hPoi2.2.2.1
                  (And.intro hPoi2.2.2.2.1 (And.intro hPoi2.2.2.2.2.1
                    (And.intro hPoi2.2.2.2.2.2.1 (And.intro hPoi2.2.2.2.2.2.2.1
                      (And.intro ?_ (And.intro hPoi2.2.2.2.2.2.2.2.2.1 (And.intro hPoi2.2.2.2.2.2.2.2.2.2.1 hPoi2.2.2.2.2.2.2.2.2.2.2)))))))))
                intro b hb
                have hB := hPoi2.2.2.2.2.2.2.2.1 b hb
                exact And.intro hB.1 (And.intro hB.2.1 (And.intro hB.2.2.1 (And.intro hB.2.2.2.1
                  (And.intro hB.2.2.2.2.1 (And.intro hB.2.2.2.2.2.1 (fun hnp =>
                    And.intro (fun ha => (memNat_insertNat _ _ _).mpr (Or.inr ((hB.2.2.2.2.2.2 hnp).1 ha)))
                              (fun hr => (hB.2.2.2.2.2.2 hnp).2 hr)))))))
              change PointRel cfg { abs with active := insertNat lid abs.active } liveAfter
                { st1 with borrows := match assocLoanTag lid st1.twoPhaseCur with | none => b2 | some t => wdMap (activateBorrowTag t) b2 }
              cases hTag : assocLoanTag lid st1.twoPhaseCur with
              | none => exact hLiftAbs
              | some t =>
                have hTpMem := assocLoanTag_mem lid t _ hTag
                refine And.intro hLiftAbs.1 (And.intro hLiftAbs.2.1 (And.intro hLiftAbs.2.2.1
                  (And.intro hLiftAbs.2.2.2.1 (And.intro hLiftAbs.2.2.2.2.1
                    (And.intro hLiftAbs.2.2.2.2.2.1 (And.intro hLiftAbs.2.2.2.2.2.2.1
                      (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
                . intro b' hb'
                  let .intro b hb := (wdMap_mem _ _ _).mp hb'
                  have hB := hPoi2.2.2.2.2.2.2.2.1 b hb.1
                  rw [<- hb.2]
                  unfold activateBorrowTag
                  cases hEqT : wdEqNat b.tag t with
                  | false =>
                    exact And.intro hB.1 (And.intro hB.2.1 (And.intro hB.2.2.1 (And.intro hB.2.2.2.1
                      (And.intro hB.2.2.2.2.1 (And.intro hB.2.2.2.2.2.1 (fun hnp =>
                        And.intro (fun ha => (memNat_insertNat _ _ _).mpr (Or.inr ((hB.2.2.2.2.2.2 hnp).1 ha)))
                                  (fun hr => (hB.2.2.2.2.2.2 hnp).2 hr)))))))
                  | true =>
                    have hLidEq : b.loanId = lid := hPoi2.2.2.2.2.2.2.2.2.2.2.1 lid t b hTpMem hb.1 ((wdEqNat_true _ _).mp hEqT)
                    cases hp : b.poisoned with
                    | some r =>
                      exact And.intro hB.1 (And.intro hB.2.1 (And.intro hB.2.2.1 (And.intro hB.2.2.2.1
                        (And.intro hB.2.2.2.2.1 (And.intro hB.2.2.2.2.2.1 (fun hnp => by rw [hp] at hnp; cases hnp))))))
                    | none =>
                      cases ha : b.isActive with
                      | true =>
                        exact And.intro hB.1 (And.intro hB.2.1 (And.intro hB.2.2.1 (And.intro hB.2.2.2.1
                          (And.intro (fun hf => by cases hf) (And.intro hB.2.2.2.2.2.1 (fun hnp => by cases hnp))))))
                      | false =>
                        exact And.intro hB.1 (And.intro hB.2.1 (And.intro hB.2.2.1 (And.intro hB.2.2.2.1
                          (And.intro (fun hf => by cases hf) (And.intro hB.2.2.2.2.2.1 (fun _ =>
                            And.intro (fun _ => (memNat_insertNat _ _ _).mpr (Or.inl hLidEq))
                                      (fun hf => by cases hf)))))))
                . intro x b' hx hb' htb'
                  let .intro b hb := (wdMap_mem _ _ _).mp hb'
                  have hTagEq : (activateBorrowTag t b).tag = b.tag := by
                    unfold activateBorrowTag; cases wdEqNat b.tag t; rfl
                    cases b.poisoned; cases b.isActive <;> rfl; rfl
                  have hLidEqB : (activateBorrowTag t b).loanId = b.loanId := by
                    unfold activateBorrowTag; cases wdEqNat b.tag t; rfl
                    cases b.poisoned; cases b.isActive <;> rfl; rfl
                  rw [<- hb.2, hTagEq] at htb'
                  have hL := hPoi2.2.2.2.2.2.2.2.2.1 x b hx hb.1 htb'
                  let .intro o ho := hL.1
                  refine And.intro (Exists.intro o (And.intro ho.1 (by rw [<- hb.2, hLidEqB]; exact ho.2))) (fun hlv => ?_)
                  have hUnp := hL.2 hlv
                  rw [<- hb.2]; unfold activateBorrowTag
                  cases hEqT : wdEqNat b.tag t with
                  | false => exact hUnp
                  | true =>
                    rw [hUnp]
                    cases hAct : b.isActive with
                    | false => rfl
                    | true =>
                      have hLidEq : b.loanId = lid := hPoi2.2.2.2.2.2.2.2.2.2.2.1 lid t b hTpMem hb.1 ((wdEqNat_true _ _).mp hEqT)
                      have hInAct : memNat lid abs.active = true := by
                        rw [<- hLidEq]; exact ((hPoi2.2.2.2.2.2.2.2.1 b hb.1).2.2.2.2.2.2 hUnp).1 hAct
                      have hInLL : memNat lid (liveLoans cfg abs.originLoans liveAfter) = true :=
                        (memNat_liveLoans _ _ _ _).mpr (Exists.intro o
                          (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inr (Exists.intro x (And.intro hlv ho.1))))
                            (by rw [<- hLidEq]; exact ho.2)))
                      rw [hInAct, hInLL] at hNotAct; cases hNotAct
                . intro b' hb' htb'
                  let .intro b hb := (wdMap_mem _ _ _).mp hb'
                  have hTagEq : (activateBorrowTag t b).tag = b.tag := by
                    unfold activateBorrowTag; cases wdEqNat b.tag t; rfl
                    cases b.poisoned; cases b.isActive <;> rfl; rfl
                  have hLidEqB : (activateBorrowTag t b).loanId = b.loanId := by
                    unfold activateBorrowTag; cases wdEqNat b.tag t; rfl
                    cases b.poisoned; cases b.isActive <;> rfl; rfl
                  rw [<- hb.2, hTagEq] at htb'
                  have hE := hPoi2.2.2.2.2.2.2.2.2.2.1 b hb.1 htb'
                  let .intro u hu := hE.1
                  refine And.intro (Exists.intro u (And.intro hu.1 (And.intro hu.2.1 (by rw [<- hb.2, hLidEqB]; exact hu.2.2)))) ?_
                  rw [<- hb.2]; unfold activateBorrowTag
                  cases hEqT : wdEqNat b.tag t with
                  | false => exact hE.2
                  | true =>
                    rw [hE.2]
                    cases hAct : b.isActive with
                    | false => rfl
                    | true =>
                      have hLidEq : b.loanId = lid := hPoi2.2.2.2.2.2.2.2.2.2.2.1 lid t b hTpMem hb.1 ((wdEqNat_true _ _).mp hEqT)
                      have hInAct : memNat lid abs.active = true := by
                        rw [<- hLidEq]; exact ((hPoi2.2.2.2.2.2.2.2.1 b hb.1).2.2.2.2.2.2 hE.2).1 hAct
                      have hInLL : memNat lid (liveLoans cfg abs.originLoans liveAfter) = true :=
                        (memNat_liveLoans _ _ _ _).mpr (Exists.intro u
                          (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inl (And.intro hu.1 hu.2.1)))
                            (by rw [<- hLidEq]; exact hu.2.2)))
                      rw [hInAct, hInLL] at hNotAct; cases hNotAct
                . refine And.intro ?_ hPoi2.2.2.2.2.2.2.2.2.2.2.2
                  intro l0 t0 b' htp' hb' htag'
                  let .intro b hb := (wdMap_mem _ _ _).mp hb'
                  have hTagEq : (activateBorrowTag t b).tag = b.tag := by
                    unfold activateBorrowTag; cases wdEqNat b.tag t; rfl
                    cases b.poisoned; cases b.isActive <;> rfl; rfl
                  have hLidEqB : (activateBorrowTag t b).loanId = b.loanId := by
                    unfold activateBorrowTag; cases wdEqNat b.tag t; rfl
                    cases b.poisoned; cases b.isActive <;> rfl; rfl
                  rw [<- hb.2, hTagEq] at htag'
                  rw [<- hb.2, hLidEqB]
                  exact hPoi2.2.2.2.2.2.2.2.2.2.2.1 l0 t0 b htp' hb.1 htag'
            have hEsc : checkEscapedUnpoisoned st2 = none := pointRel_checkEscapedUnpoisoned hPostAbs
            have hStep : stepStmtConcrete cfg st (CfgStmt.activateTwoPhase lid) = .ok st2 := by
              unfold stepStmtConcrete
              simp only [hKind, hInitAux, hUnpAux]
              exact congrArg (fun x => match x with | some r => Except.error r | none => Except.ok st2) hEsc
            refine Exists.intro st2 (And.intro hStep (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
            rw [hEqAbs]
            exact hPostAbs

end MiniRustTy.WallD
