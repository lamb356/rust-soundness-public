/-
  MiniRustTy.WallD.SoundnessBorrow
  Two-phase reservation helpers and statement soundness for `borrow`.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.SoundnessAssign

namespace MiniRustTy.WallD

theorem setLoanTag_mem (lid t l0 t0 : Nat) (xs : List (Prod LoanId Nat))
    (h : List.Mem (l0, t0) (setLoanTag lid t xs)) :
    (l0 = lid /\ t0 = t) \/ List.Mem (l0, t0) xs := by
  induction xs with
  | nil =>
    cases h with
    | head _ => exact Or.inl (And.intro rfl rfl)
    | tail _ hc => cases hc
  | cons p rs ih =>
    cases p with | mk l1 t1 =>
    simp only [setLoanTag] at h
    cases hEq : wdEqNat l1 lid with
    | true =>
      rw [hEq] at h
      cases h with
      | head _ => exact Or.inl (And.intro rfl rfl)
      | tail _ ht => exact Or.inr (List.Mem.tail _ ht)
    | false =>
      rw [hEq] at h
      cases h with
      | head _ => exact Or.inr (List.Mem.head _)
      | tail _ ht =>
        cases ih ht with
        | inl heq => exact Or.inl heq
        | inr hm => exact Or.inr (List.Mem.tail _ hm)

/- Two-phase reservation poisoning lemmas -/

theorem checkTwoPhaseReserveList_no_conflict (cfg : CfgProg) (abs : AbsState) (p : Place)
    (ls : List LoanId) (hOk : checkTwoPhaseReserveList cfg abs p ls = .ok ())
    (lid : LoanId) (hMem : List.Mem lid ls) :
    (memNat lid abs.active = true ->
      match (loanAt cfg lid).kind with
      | .shared => True
      | .mutLoan => placeOverlaps (loanAt cfg lid).place p = false
      | .twoPhase => placeOverlaps (loanAt cfg lid).place p = false) /\
    (memNat lid abs.reserved = true ->
      placeOverlaps (loanAt cfg lid).place p = false /\
      isStrictPrefix p (loanAt cfg lid).place = false) := by
  induction ls with
  | nil => cases hMem
  | cons l0 rs ih =>
    unfold checkTwoPhaseReserveList at hOk
    dsimp only [] at hOk
    split at hOk
    . cases hOk
    . rename_i hOr
      have hOrF : forall a b, wdOr a b = false -> a = false /\ b = false := by
        intro a b h; cases a; cases b; exact And.intro rfl rfl; cases h; cases h
      cases hMem with
      | tail _ ht => exact ih hOk ht
      | head _ =>
        let .intro hActF hResF := hOrF _ _ hOr
        refine And.intro (fun hAct => ?_) (fun hRes => ?_)
        . rw [hAct] at hActF
          cases hk : (loanAt cfg lid).kind with
          | shared => trivial
          | mutLoan => rw [hk] at hActF; exact hActF
          | twoPhase => rw [hk] at hActF; exact hActF
        . rw [hRes] at hResF
          cases hO : wdOr (placeOverlaps (loanAt cfg lid).place p) (isStrictPrefix p (loanAt cfg lid).place) with
          | true => rw [hO] at hResF; cases hResF
          | false => exact hOrF _ _ hO

theorem poisonTwoPhaseResOne_fields (lid : LoanId) (cp : ConcretePlace) (b : CfgRuntimeBorrow) :
    (poisonTwoPhaseResOne lid cp b).tag = b.tag /\
    (poisonTwoPhaseResOne lid cp b).loanId = b.loanId /\
    (poisonTwoPhaseResOne lid cp b).origin = b.origin /\
    (poisonTwoPhaseResOne lid cp b).place = b.place /\
    (poisonTwoPhaseResOne lid cp b).kind = b.kind /\
    (poisonTwoPhaseResOne lid cp b).isActive = b.isActive /\
    ((poisonTwoPhaseResOne lid cp b).poisoned = none -> b.poisoned = none) := by
  cases b with | mk tag lid0 org pl k act poi =>
  unfold poisonTwoPhaseResOne
  cases poi with
  | some _ => exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (fun h => by cases h))))))
  | none =>
    cases act with
    | true =>
      cases wdEqNat lid0 lid with
      | true => exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (fun h => by cases h))))))
      | false =>
        cases k with
        | shared => exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (fun _ => rfl))))))
        | mutLoan =>
          cases concretePlaceOverlaps pl cp <;>
            exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (fun _ => rfl))))))
        | twoPhase =>
          cases concretePlaceOverlaps pl cp <;>
            exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (fun _ => rfl))))))
    | false =>
      cases wdOr (concretePlaceOverlaps pl cp) (concreteIsStrictPrefix cp pl) <;>
        exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (fun _ => rfl))))))

theorem pointRel_poisonForTwoPhaseReserve {cfg : CfgProg} {abs : AbsState}
    {liveBefore liveBorrow : NatSet} {st : CfgState} {lid : LoanId}
    (hP : PointRel cfg abs liveBorrow st)
    (hNotAct : wdAnd (memNat lid abs.active) (memNat lid (liveLoans cfg abs.originLoans liveBefore)) = false)
    (hRes : checkTwoPhaseReserve cfg abs liveBorrow (loanAt cfg lid).place = .ok ())
    (hSub : subsetNat liveBorrow liveBefore = true) :
    PointRel cfg abs liveBorrow
      { st with borrows := poisonForTwoPhaseReserve st.borrows lid (evalPlace st.cellVal (loanAt cfg lid).place) } /\
    (forall b', List.Mem b' (poisonForTwoPhaseReserve st.borrows lid (evalPlace st.cellVal (loanAt cfg lid).place)) ->
      b'.poisoned = none -> b'.isActive = true -> Not (b'.loanId = lid)) := by
  have hMap : forall b', List.Mem b' (poisonForTwoPhaseReserve st.borrows lid (evalPlace st.cellVal (loanAt cfg lid).place)) ->
      Exists fun b => List.Mem b st.borrows /\
        b'.tag = b.tag /\ b'.loanId = b.loanId /\ b'.origin = b.origin /\
        b'.place = b.place /\ b'.kind = b.kind /\ b'.isActive = b.isActive /\
        (b'.poisoned = none -> b.poisoned = none) /\
        (b.poisoned = none -> memNat b.loanId (liveLoans cfg abs.originLoans liveBorrow) = true -> b'.poisoned = none) := by
    intro b' hb'
    let .intro b hb := (wdMap_mem _ _ _).mp hb'
    have hF := poisonTwoPhaseResOne_fields lid (evalPlace st.cellVal (loanAt cfg lid).place) b
    have hB := hP.2.2.2.2.2.2.2.1 b hb.1
    rw [<- hb.2]
    refine Exists.intro b (And.intro hb.1 (And.intro hF.1 (And.intro hF.2.1 (And.intro hF.2.2.1
      (And.intro hF.2.2.2.1 (And.intro hF.2.2.2.2.1 (And.intro hF.2.2.2.2.2.1
        (And.intro hF.2.2.2.2.2.2 (fun hbu hll => ?_)))))))))
    let .intro env0 hPlace := hB.2.2.2.2.2.1
    have hNo := checkTwoPhaseReserveList_no_conflict cfg abs (loanAt cfg lid).place _ hRes b.loanId ((memNat_iff _ _).mp hll)
    unfold poisonTwoPhaseResOne
    rw [hbu]
    cases ha : b.isActive with
    | true =>
      have hInAct : memNat b.loanId abs.active = true := (hB.2.2.2.2.2.2 hbu).1 ha
      cases hEqL : wdEqNat b.loanId lid with
      | true =>
        have hEq := (wdEqNat_true _ _).mp hEqL
        rw [hEq] at hInAct hll
        have hllBef := liveLoans_mono hSub lid hll
        rw [hInAct, hllBef] at hNotAct; cases hNotAct
      | false =>
        have hNoA := hNo.1 hInAct
        rw [hB.2.2.2.1]
        cases hk : (loanAt cfg b.loanId).kind with
        | shared => exact hbu
        | mutLoan =>
          rw [hk] at hNoA
          cases ho : concretePlaceOverlaps b.place (evalPlace st.cellVal (loanAt cfg lid).place) with
          | false => exact hbu
          | true =>
            rw [hPlace] at ho
            have hOv := concretePlaceOverlaps_sound env0 st.cellVal (loanAt cfg b.loanId).place (loanAt cfg lid).place ho
            rw [hOv] at hNoA; cases hNoA
        | twoPhase =>
          rw [hk] at hNoA
          cases ho : concretePlaceOverlaps b.place (evalPlace st.cellVal (loanAt cfg lid).place) with
          | false => exact hbu
          | true =>
            rw [hPlace] at ho
            have hOv := concretePlaceOverlaps_sound env0 st.cellVal (loanAt cfg b.loanId).place (loanAt cfg lid).place ho
            rw [hOv] at hNoA; cases hNoA
    | false =>
      have hInRes : memNat b.loanId abs.reserved = true := (hB.2.2.2.2.2.2 hbu).2 ha
      have hNoR := hNo.2 hInRes
      cases ho : concretePlaceOverlaps b.place (evalPlace st.cellVal (loanAt cfg lid).place) with
      | true =>
        rw [hPlace] at ho
        have hOv := concretePlaceOverlaps_sound env0 st.cellVal (loanAt cfg b.loanId).place (loanAt cfg lid).place ho
        have h1 := hNoR.1; rw [hOv] at h1; cases h1
      | false =>
        cases hsp : concreteIsStrictPrefix (evalPlace st.cellVal (loanAt cfg lid).place) b.place with
        | true =>
          have hsp' : concreteIsStrictPrefix (evalPlace st.cellVal (loanAt cfg lid).place) (evalPlace env0 (loanAt cfg b.loanId).place) = true := by
            rw [<- hPlace]; exact hsp
          have hSp := concreteIsStrictPrefix_sound st.cellVal env0 (loanAt cfg lid).place (loanAt cfg b.loanId).place hsp'
          have h1 := hNoR.1; rw [hSp] at h1; cases h1
        | false => exact hbu
  refine And.intro (pointRel_borrows_map hP hMap (subsetNat_refl _)) ?_
  intro b' hb' hnp ha heq
  let .intro b hb := (wdMap_mem _ _ _).mp hb'
  have hF := poisonTwoPhaseResOne_fields lid (evalPlace st.cellVal (loanAt cfg lid).place) b
  rw [<- hb.2] at hnp ha heq
  rw [hF.2.2.2.2.2.1] at ha
  rw [hF.2.1] at heq
  have hbu := hF.2.2.2.2.2.2 hnp
  unfold poisonTwoPhaseResOne at hnp
  rw [hbu, ha, (wdEqNat_true _ _).mpr heq] at hnp
  cases hnp


theorem foldl_addEdgeRaw_edge_mem (m : OriginMap) (edges : List OutlivesEdge)
    (e : OutlivesEdge) (hMem : List.Mem e edges) (hSub : e.sub < m.length) :
    memNat e.sup (getMapSet (wdFoldl (fun acc x => addEdgeRaw acc x.sub x.sup) m edges) e.sub) = true := by
  induction edges generalizing m with
  | nil => cases hMem
  | cons e0 rs ih =>
    simp only [wdFoldl]
    cases hMem with
    | head _ =>
      have hIn1 : memNat e.sup (getMapSet (addEdgeRaw m e.sub e.sup) e.sub) = true := by
        unfold addEdgeRaw getMapSet
        rw [wdGetD_wdSet_eq m e.sub _ [] hSub]
        exact (memNat_insertNat _ _ _).mpr (Or.inl rfl)
      exact subsetMap_get (foldl_addEdgeRaw_supset (addEdgeRaw m e.sub e.sup) rs) e.sub e.sup hIn1
    | tail _ ht =>
      exact ih (addEdgeRaw m e0.sub e0.sup) ht (by rw [addEdgeRaw_length]; exact hSub)

theorem step_borrow_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {dst : LocalId} {lid : LoanId} {outs : List OutlivesEdge}
    (hValid : ValidAnalysis cfg ann)
    (hDstLt : dst < cfg.locals.length)
    (hLidLt : lid < cfg.loans.length)
    (hP : PointRel cfg abs (liveStmtBefore cfg (.borrow dst lid outs) liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter (.borrow dst lid outs) = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st (.borrow dst lid outs) = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hWf := (verifyAnalysis_unpack cfg ann hValid).1
  have hUnivEq := verifyUniv_eq_closure cfg ann hValid
  let .intro hOrgLt hWfLp := wfCfg_loan cfg lid hWf hLidLt
  have hEqAbs := checkStmtAbs_eq_transfer cfg ann.univ abs abs' liveAfter (.borrow dst lid outs) hChk
  let ln := loanAt cfg lid
  let liveBorrow := removeNat dst liveAfter
  let liveBefore := liveStmtBefore cfg (.borrow dst lid outs) liveAfter
  have hSubLB : subsetNat liveBorrow liveBefore = true :=
    (subsetNat_iff _ _).mpr fun x hx => (memNat_unionNat _ _ _).mpr (Or.inl hx)
  simp only [checkStmtAbs] at hChk
  cases hAux : checkPlaceAux cfg abs liveBorrow [] none true ln.place with
  | error _ => rw [hAux] at hChk; cases hChk
  | ok u0 =>
    cases u0; rw [hAux] at hChk
    cases hDef : isDefInit abs ln.place with
    | false => rw [hDef] at hChk; cases hChk
    | true =>
      rw [hDef] at hChk
      have hInitAux := checkPlaceInitConcrete_of_abs cfg st abs liveBorrow [] none true ln.place hP.2.2.2.1 hP.2.2.2.2.1 hAux
      have hInitP := concreteIsDefInit_of_abs st abs ln.place hP.2.2.2.1 hP.2.2.2.2.1 hDef
      have hUnpAux : checkPlaceUnpoisonedConcrete st ln.place = none := by
        refine pointRel_checkPlaceUnpoisoned hP ln.place hWfLp (fun idx hi => ?_) (fun _ => ?_)
        . exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inr ((memNat_natSetOfList _ _).mpr hi))))
        . exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl)))
      have hUnpLoc : checkLocalUnpoisoned st ln.place.localId = none :=
        pointRel_checkLocalUnpoisoned hP ln.place.localId (wfPlace_local_lt cfg.locals.length ln.place hWfLp)
          ((memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl))))
      let cp := evalPlace st.cellVal ln.place
      let st1 := poisonPlaceAuxConcrete st none ln.place
      have hP1 : PointRel cfg abs liveBorrow st1 := (pointRel_poisonPlaceAux hP hAux hSubLB).1
      let b2 := match ln.kind with
        | .shared => poisonBorrows st1.borrows none .sharedBorrow cp
        | .mutLoan => poisonBorrows st1.borrows none .mutBorrow cp
        | .twoPhase => poisonForTwoPhaseReserve st1.borrows lid cp
      have hStep2 :
          PointRel cfg abs liveBorrow { st1 with borrows := b2 } /\
          (forall b, List.Mem b b2 -> b.poisoned = none ->
            (ln.kind = .twoPhase -> b.isActive = true -> Not (b.loanId = lid))) /\
          checkAccess cfg abs liveBorrow none .write (mkLocalPlace dst) = .ok () /\
          checkOriginGate cfg ann.univ (transferStmtAbs cfg abs (.borrow dst lid outs)) = .ok () := by
        cases hk : (loanAt cfg lid).kind with
        | shared =>
          rw [hk] at hChk
          cases hK : checkAccess cfg abs liveBorrow none .sharedBorrow ln.place with
          | error _ => rw [hK] at hChk; cases hChk
          | ok u1 =>
            cases u1; rw [hK] at hChk
            cases hW : checkAccess cfg abs liveBorrow none .write (mkLocalPlace dst) with
            | error _ => rw [hW] at hChk; cases hChk
            | ok u2 =>
              cases u2; rw [hW] at hChk
              cases hG : checkOriginGate cfg ann.univ (transferStmtAbs cfg abs (.borrow dst lid outs)) with
              | error _ => rw [hG] at hChk; cases hChk
              | ok u3 =>
                cases u3
                have hP2 := (pointRel_poisonBorrows hP1 (checkAccess_to_with hK) (subsetNat_refl _)).1
                refine And.intro (by dsimp only [b2, ln]; rw [hk]; exact hP2)
                  (And.intro (fun _ _ _ hc => by cases hc) (And.intro rfl rfl))
        | mutLoan =>
          rw [hk] at hChk
          cases hK : checkAccess cfg abs liveBorrow none .mutBorrow ln.place with
          | error _ => rw [hK] at hChk; cases hChk
          | ok u1 =>
            cases u1; rw [hK] at hChk
            cases hW : checkAccess cfg abs liveBorrow none .write (mkLocalPlace dst) with
            | error _ => rw [hW] at hChk; cases hChk
            | ok u2 =>
              cases u2; rw [hW] at hChk
              cases hG : checkOriginGate cfg ann.univ (transferStmtAbs cfg abs (.borrow dst lid outs)) with
              | error _ => rw [hG] at hChk; cases hChk
              | ok u3 =>
                cases u3
                have hP2 := (pointRel_poisonBorrows hP1 (checkAccess_to_with hK) (subsetNat_refl _)).1
                refine And.intro (by dsimp only [b2, ln]; rw [hk]; exact hP2)
                  (And.intro (fun _ _ _ hc => by cases hc) (And.intro rfl rfl))
        | twoPhase =>
          rw [hk] at hChk
          cases hNA : wdAnd (memNat lid abs.active) (memNat lid (liveLoans cfg abs.originLoans liveBefore)) with
          | true => rw [hNA] at hChk; cases hChk
          | false =>
            rw [hNA] at hChk
            cases hK : checkTwoPhaseReserve cfg abs liveBorrow ln.place with
            | error _ => rw [hK] at hChk; cases hChk
            | ok u1 =>
              cases u1; rw [hK] at hChk
              cases hW : checkAccess cfg abs liveBorrow none .write (mkLocalPlace dst) with
              | error _ => rw [hW] at hChk; cases hChk
              | ok u2 =>
                cases u2; rw [hW] at hChk
                cases hG : checkOriginGate cfg ann.univ (transferStmtAbs cfg abs (.borrow dst lid outs)) with
                | error _ => rw [hG] at hChk; cases hChk
                | ok u3 =>
                  cases u3
                  let .intro hP2 hNoAct := pointRel_poisonForTwoPhaseReserve hP1 hNA hK hSubLB
                  refine And.intro (by dsimp only [b2, ln]; rw [hk]; exact hP2)
                    (And.intro (fun b hb hnp _ ha => hNoAct b (by dsimp only [b2, ln] at hb; rw [hk] at hb; exact hb) hnp ha)
                      (And.intro rfl rfl))
      let .intro hP2 hRestB2 := hStep2
      let .intro hNoActLid hRestB3 := hRestB2
      let .intro hW hGate := hRestB3
      let b3 := poisonBorrows b2 none .write (evalPlace st1.cellVal (mkLocalPlace dst))
      let .intro hP3 hMap3 := pointRel_poisonBorrows hP2 (checkAccess_to_with hW) (subsetNat_refl _)
      let newTag := st1.nextTag
      let isAct := match ln.kind with | .twoPhase => false | .shared => true | .mutLoan => true
      let nb : CfgRuntimeBorrow :=
        { tag := newTag, loanId := lid, origin := ln.origin,
          place := cp, kind := ln.kind, isActive := isAct, poisoned := none }
      let ol' := wdSet st1.originLoans ln.origin (insertNat lid (getMapSet st1.originLoans ln.origin))
      let dstEdges := wdMap (fun o => OutlivesEdge.mk ln.origin o) (localAt cfg dst).origins
      let resAbs := match ln.kind with
        | .shared => removeNat lid abs.reserved
        | .mutLoan => removeNat lid abs.reserved
        | .twoPhase => insertNat lid abs.reserved
      let actAbs := match ln.kind with
        | .shared => insertNat lid abs.active
        | .mutLoan => insertNat lid abs.active
        | .twoPhase => removeNat lid abs.active
      let olAbs' := wdSet abs.originLoans ln.origin (insertNat lid (getMapSet abs.originLoans ln.origin))
      let absMid : AbsState := { abs with reserved := resAbs, active := actAbs, originLoans := olAbs' }
      let stMid : CfgState := { st1 with borrows := nb :: b3, nextTag := newTag + 1, originLoans := ol' }
      have hSubOL : subsetMap ol' olAbs' = true := by
        have hLenEq : ol'.length = olAbs'.length := by
          dsimp only [ol', olAbs']
          rw [wdSet_length, wdSet_length]
          exact ((subsetMap_iff _ _).mp hP3.2.2.2.2.2.1).1
        refine (subsetMap_iff _ _).mpr (And.intro hLenEq (fun i _ => (subsetNat_iff _ _).mpr fun x hx => ?_))
        cases hEqI : wdEqNat ln.origin i with
        | true =>
          have hEq := (wdEqNat_true _ _).mp hEqI
          subst hEq
          dsimp only [ol', olAbs', getMapSet] at hx |-
          rw [wdGetD_wdSet_eq st1.originLoans ln.origin _ [] (by rw [hP3.2.1]; exact hOrgLt)] at hx
          have hAbsOrgLen : abs.originLoans.length = cfg.origins.length := by
            rw [<- ((subsetMap_iff _ _).mp hP3.2.2.2.2.2.1).1]; exact hP3.2.1
          rw [wdGetD_wdSet_eq abs.originLoans ln.origin _ [] (by rw [hAbsOrgLen]; exact hOrgLt)]
          cases (memNat_insertNat _ _ _).mp hx with
          | inl h => exact (memNat_insertNat _ _ _).mpr (Or.inl h)
          | inr hm => exact (memNat_insertNat _ _ _).mpr (Or.inr (subsetMap_get hP3.2.2.2.2.2.1 ln.origin x hm))
        | false =>
          have hne : Not (ln.origin = i) := fun h0 => by rw [h0, wdEqNat_refl] at hEqI; cases hEqI
          dsimp only [ol', olAbs', getMapSet] at hx |-
          rw [wdGetD_wdSet_ne st1.originLoans ln.origin i _ [] hne] at hx
          rw [wdGetD_wdSet_ne abs.originLoans ln.origin i _ [] hne]
          exact subsetMap_get hP3.2.2.2.2.2.1 i x hx
      have hOldOL : subsetMap abs.originLoans olAbs' = true := by
        have hAbsOrgLen : abs.originLoans.length = cfg.origins.length := by
          rw [<- ((subsetMap_iff _ _).mp hP3.2.2.2.2.2.1).1]; exact hP3.2.1
        refine (subsetMap_iff _ _).mpr (And.intro (by dsimp only [olAbs']; rw [wdSet_length]) (fun i _ => (subsetNat_iff _ _).mpr fun x hx => ?_))
        cases hEqI : wdEqNat ln.origin i with
        | true =>
          have hEq := (wdEqNat_true _ _).mp hEqI
          subst hEq
          dsimp only [olAbs', getMapSet]
          rw [wdGetD_wdSet_eq abs.originLoans ln.origin _ [] (by rw [hAbsOrgLen]; exact hOrgLt)]
          exact (memNat_insertNat _ _ _).mpr (Or.inr hx)
        | false =>
          have hne : Not (ln.origin = i) := fun h0 => by rw [h0, wdEqNat_refl] at hEqI; cases hEqI
          dsimp only [olAbs', getMapSet]
          rw [wdGetD_wdSet_ne abs.originLoans ln.origin i _ [] hne]
          exact hx
      have hPMid : PointRel cfg absMid liveBorrow stMid := by
        refine And.intro hP3.1 (And.intro (by dsimp only [stMid, ol']; rw [wdSet_length]; exact hP3.2.1)
          (And.intro hP3.2.2.1 (And.intro hP3.2.2.2.1 (And.intro hP3.2.2.2.2.1
            (And.intro hSubOL (And.intro hP3.2.2.2.2.2.2.1 (And.intro ?_ (And.intro ?_ (And.intro ?_
              (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))))))
        . intro b hb
          cases hb with
          | head _ =>
            refine And.intro (Nat.lt_succ_self newTag) (And.intro hLidLt (And.intro rfl (And.intro rfl
              (And.intro (fun hna => ?_) (And.intro (Exists.intro st.cellVal rfl) (fun _ => And.intro (fun ha => ?_) (fun hr => ?_)))))))
            . dsimp only [nb, isAct] at hna |-; cases hk : ln.kind with | twoPhase => rfl | shared => rw [hk] at hna; cases hna | mutLoan => rw [hk] at hna; cases hna
            . dsimp only [nb, isAct, absMid, actAbs] at ha |-
              cases hk : ln.kind with
              | shared => exact (memNat_insertNat _ _ _).mpr (Or.inl rfl)
              | mutLoan => exact (memNat_insertNat _ _ _).mpr (Or.inl rfl)
              | twoPhase => rw [hk] at ha; cases ha
            . dsimp only [nb, isAct, absMid, resAbs] at hr |-
              cases hk : ln.kind with
              | twoPhase => exact (memNat_insertNat _ _ _).mpr (Or.inl rfl)
              | shared => rw [hk] at hr; cases hr
              | mutLoan => rw [hk] at hr; cases hr
          | tail _ hb3 =>
            have hB := hP3.2.2.2.2.2.2.2.1 b hb3
            refine And.intro (Nat.lt_succ_of_lt hB.1) (And.intro hB.2.1 (And.intro hB.2.2.1
              (And.intro hB.2.2.2.1 (And.intro hB.2.2.2.2.1 (And.intro hB.2.2.2.2.2.1 (fun hnp => And.intro (fun ha => ?_) (fun hr => ?_)))))))
            . dsimp only [absMid, actAbs]
              have hInA := (hB.2.2.2.2.2.2 hnp).1 ha
              cases hk : ln.kind with
              | shared => exact (memNat_insertNat _ _ _).mpr (Or.inr hInA)
              | mutLoan => exact (memNat_insertNat _ _ _).mpr (Or.inr hInA)
              | twoPhase =>
                have hNeLid : Not (b.loanId = lid) := by
                  let .intro bx hbx := (wdMap_mem _ _ _).mp hb3
                  have hF := poisonBorrowOne_fields none .write (evalPlace st1.cellVal (mkLocalPlace dst)) bx
                  rw [<- hbx.2, hF.2.1]
                  exact hNoActLid bx hbx.1 (hF.2.2.2.2.2.2 (by rw [hbx.2]; exact hnp)) hk (by rw [<- hF.2.2.2.2.2.1, hbx.2]; exact ha)
                exact (memNat_removeNat _ _ _).mpr (And.intro hNeLid hInA)
            . dsimp only [absMid, resAbs]
              have hInR := (hB.2.2.2.2.2.2 hnp).2 hr
              have hIsTp : b.kind = .twoPhase := hB.2.2.2.2.1 hr
              cases hk : ln.kind with
              | twoPhase => exact (memNat_insertNat _ _ _).mpr (Or.inr hInR)
              | shared =>
                have hNe : Not (b.loanId = lid) := fun h0 => by
                  have h1 : b.kind = ln.kind := by rw [hB.2.2.2.1, h0]
                  rw [hIsTp, hk] at h1; cases h1
                exact (memNat_removeNat _ _ _).mpr (And.intro hNe hInR)
              | mutLoan =>
                have hNe : Not (b.loanId = lid) := fun h0 => by
                  have h1 : b.kind = ln.kind := by rw [hB.2.2.2.1, h0]
                  rw [hIsTp, hk] at h1; cases h1
                exact (memNat_removeNat _ _ _).mpr (And.intro hNe hInR)
        . intro x b hx hb htb
          cases hb with
          | head _ =>
            have hLt : newTag < st1.nextTag := hP3.2.2.2.2.2.2.2.2.2.2.2.1 x newTag hx htb
            exact absurd hLt (Nat.lt_irrefl _)
          | tail _ hb3 =>
            have hL3 := hP3.2.2.2.2.2.2.2.2.1 x b hx hb3 htb
            let .intro o ho := hL3.1
            exact And.intro (Exists.intro o (And.intro ho.1 (subsetMap_get hOldOL o b.loanId ho.2))) hL3.2
        . intro b hb hte
          cases hb with
          | head _ =>
            have hLt : newTag < st1.nextTag := hP3.2.2.2.2.2.2.2.2.2.2.2.2.1 newTag hte
            exact absurd hLt (Nat.lt_irrefl _)
          | tail _ hb3 =>
            have hE3 := hP3.2.2.2.2.2.2.2.2.2.1 b hb3 hte
            let .intro u hu := hE3.1
            exact And.intro (Exists.intro u (And.intro hu.1 (And.intro hu.2.1 (subsetMap_get hOldOL u b.loanId hu.2.2)))) hE3.2
        . intro l0 t0 b htp hb htag
          cases hb with
          | head _ =>
            have hLt : t0 < st1.nextTag := hP3.2.2.2.2.2.2.2.2.2.2.2.2.2 l0 t0 htp
            rw [<- htag] at hLt; exact absurd hLt (Nat.lt_irrefl _)
          | tail _ hb3 =>
            exact hP3.2.2.2.2.2.2.2.2.2.2.1 l0 t0 b htp hb3 htag
        . intro x t hx ht; exact Nat.lt_succ_of_lt (hP3.2.2.2.2.2.2.2.2.2.2.2.1 x t hx ht)
        . intro t ht; exact Nat.lt_succ_of_lt (hP3.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht)
        . intro l0 t htp; exact Nat.lt_succ_of_lt (hP3.2.2.2.2.2.2.2.2.2.2.2.2.2 l0 t htp)
      let st2 := propagateConcreteEdges cfg stMid (wdAppend dstEdges outs)
      let abs1 := propagateEdgesAbs cfg absMid (wdAppend dstEdges outs)
      have hPProp : PointRel cfg abs1 liveBorrow st2 := pointRel_propagateEdges hPMid (wdAppend dstEdges outs)
      have hAbsFinEq : abs' = markLocalInit abs1 dst := by
        rw [hEqAbs]
        dsimp only [transferStmtAbs, abs1, absMid, resAbs, actAbs, olAbs', dstEdges, ln]
        cases ln.kind <;> rfl
      have hGateAbs1 : checkOriginGate cfg ann.univ abs1 = .ok () := by
        have hMaps : (markLocalInit abs1 dst).originLoans = abs1.originLoans /\
            (markLocalInit abs1 dst).originReach = abs1.originReach := And.intro rfl rfl
        have hEqT : transferStmtAbs cfg abs (.borrow dst lid outs) = markLocalInit abs1 dst := by
          rw [<- hEqAbs]; exact hAbsFinEq
        rw [hEqT] at hGate
        exact hGate
      have hGate2 : checkConcreteOriginGate cfg st2 = true :=
        checkConcreteOriginGate_of_abs cfg ann st2 abs1 hUnivEq hPProp.2.2.2.2.2.1 hPProp.2.2.2.2.2.2.1 hGateAbs1
      let dstTags := match (localAt cfg dst).origins with | [] => [] | _ :: _ => [newTag]
      let lb' := wdSet st2.localBorrows dst dstTags
      let tp' := match ln.kind with
        | .twoPhase => setLoanTag lid newTag st2.twoPhaseCur
        | .shared => st2.twoPhaseCur
        | .mutLoan => st2.twoPhaseCur
      let st3 := markConcreteLocalInit { st2 with localBorrows := lb', twoPhaseCur := tp' } dst
      let st4 := addEscapedFromTags cfg st3 [newTag]
      have hNbInAbs1 : forall o, List.Mem o (localAt cfg dst).origins ->
          memNat lid (getMapSet abs1.originLoans o) = true := by
        intro o ho
        have hAbsOrgLen : abs.originLoans.length = cfg.origins.length := by
          rw [<- ((subsetMap_iff _ _).mp hP3.2.2.2.2.2.1).1]; exact hP3.2.1
        have hAbsRLen : abs.originReach.length = cfg.origins.length := by
          rw [<- ((subsetMap_iff _ _).mp hP3.2.2.2.2.2.2.1).1]; exact hP3.2.2.1
        have hInMid : memNat lid (getMapSet absMid.originLoans ln.origin) = true := by
          dsimp only [absMid, olAbs', getMapSet]
          rw [wdGetD_wdSet_eq abs.originLoans ln.origin _ [] (by rw [hAbsOrgLen]; exact hOrgLt)]
          exact (memNat_insertNat _ _ _).mpr (Or.inl rfl)
        have hEdgeMem : List.Mem (OutlivesEdge.mk ln.origin o) (wdAppend dstEdges outs) := by
          have hAppMem : forall (xs ys : List OutlivesEdge) (x : OutlivesEdge),
              List.Mem x xs -> List.Mem x (wdAppend xs ys) := by
            intro xs ys x hm
            induction xs with
            | nil => cases hm
            | cons a r ih =>
              cases hm with
              | head _ => exact List.Mem.head _
              | tail _ ht => exact List.Mem.tail _ (ih ht)
          exact hAppMem dstEdges outs _ ((wdMap_mem _ _ _).mpr (Exists.intro o (And.intro ho rfl)))
        have hR0 : memNat o (getMapSet (wdFoldl (fun m e => addEdgeRaw m e.sub e.sup) absMid.originReach (wdAppend dstEdges outs)) ln.origin) = true :=
          foldl_addEdgeRaw_edge_mem absMid.originReach (wdAppend dstEdges outs) (OutlivesEdge.mk ln.origin o) hEdgeMem (by rw [hAbsRLen]; exact hOrgLt)
        have hRC : memNat o (getMapSet abs1.originReach ln.origin) = true :=
          subsetMap_get (closeReachAux_supset (cfg.origins.length + 1) _) ln.origin o hR0
        have hLenR1 : abs1.originReach.length = cfg.origins.length := by
          dsimp only [abs1, propagateEdgesAbs, closeAbsOrigins, closeReach]
          rw [closeReachAux_length, foldl_addEdgeRaw_length]; exact hAbsRLen
        have hOLt : o < abs1.originReach.length := by
          rw [hLenR1]; exact wfCfg_local_origin cfg dst o hWf hDstLt ho
        exact (propagateLoansAlongReach_mem absMid.originLoans abs1.originReach o lid hOLt).mpr
          (Or.inr (Exists.intro ln.origin (And.intro (by rw [hLenR1]; exact hOrgLt) (And.intro hRC hInMid))))
      have hP3Init : PointRel cfg (markLocalInit abs1 dst) liveAfter st4 := by
        have hPMk := pointRel_markLocalInit hPProp dst
        refine And.intro (by dsimp only [st4, addEscapedFromTags, st3, markConcreteLocalInit, lb']; rw [wdSet_length]; exact hPMk.1)
          (And.intro hPMk.2.1 (And.intro hPMk.2.2.1 (And.intro hPMk.2.2.2.1 (And.intro hPMk.2.2.2.2.1
            (And.intro hPMk.2.2.2.2.2.1 (And.intro hPMk.2.2.2.2.2.2.1 (And.intro hPMk.2.2.2.2.2.2.2.1
              (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))))))
        . intro x b hx hb htb
          change memNat b.tag (getMapSet lb' x) = true at htb
          cases hEqX : wdEqNat dst x with
          | false =>
            have hne : Not (dst = x) := fun h0 => by rw [h0, wdEqNat_refl] at hEqX; cases hEqX
            have hGetEq : getMapSet lb' x = getMapSet st2.localBorrows x := by
              dsimp only [lb', getMapSet]; exact wdGetD_wdSet_ne _ _ _ _ _ hne
            rw [hGetEq] at htb
            have hL := hPMk.2.2.2.2.2.2.2.2.1 x b hx hb htb
            exact And.intro hL.1 (fun hlv => hL.2 ((memNat_removeNat _ _ _).mpr (And.intro (fun h => hne h.symm) hlv)))
          | true =>
            have hEq := (wdEqNat_true _ _).mp hEqX
            subst hEq
            have hGetEq : getMapSet lb' dst = dstTags := by
              dsimp only [lb', getMapSet]
              exact wdGetD_wdSet_eq st2.localBorrows dst dstTags [] (by rw [hPProp.1]; exact hx)
            rw [hGetEq] at htb
            cases hOrgs : (localAt cfg dst).origins with
            | nil => dsimp only [dstTags] at htb; rw [hOrgs] at htb; cases htb
            | cons o0 ors =>
              dsimp only [dstTags] at htb; rw [hOrgs] at htb
              have hTagEq : b.tag = newTag := by
                cases hEqT : wdEqNat b.tag newTag with
                | true => exact (wdEqNat_true _ _).mp hEqT
                | false => simp [memNat, hEqT] at htb
              cases hb with
              | head _ =>
                have hInO0 : memNat lid (getMapSet abs1.originLoans o0) = true :=
                  hNbInAbs1 o0 (by rw [hOrgs]; exact List.Mem.head _)
                exact And.intro (Exists.intro o0 (And.intro (List.Mem.head _) hInO0)) (fun _ => rfl)
              | tail _ hb3 =>
                have hLt : b.tag < newTag := (hP3.2.2.2.2.2.2.2.1 b hb3).1
                rw [hTagEq] at hLt; exact absurd hLt (Nat.lt_irrefl _)
        . intro b hb hte
          cases addEscapedFromTags_mem hte with
          | inl hOld => exact hPMk.2.2.2.2.2.2.2.2.2.1 b hb hOld
          | inr hNew =>
            let .intro u hu := hNew.2 b hb rfl
            have hInAbs : memNat b.loanId (getMapSet abs1.originLoans u) = true :=
              subsetMap_get hPMk.2.2.2.2.2.1 u b.loanId hu.2.2
            have hTagEq : b.tag = newTag := by
              have hm := hNew.1
              cases hEqT : wdEqNat b.tag newTag with
              | true => exact (wdEqNat_true _ _).mp hEqT
              | false => simp [memNat, hEqT] at hm
            cases hb with
            | head _ => exact And.intro (Exists.intro u (And.intro hu.1 (And.intro hu.2.1 hInAbs))) rfl
            | tail _ hb3 =>
              have hLt : b.tag < newTag := (hP3.2.2.2.2.2.2.2.1 b hb3).1
              rw [hTagEq] at hLt; exact absurd hLt (Nat.lt_irrefl _)
        . intro l0 t0 b htp hb htag
          dsimp only [st4, addEscapedFromTags, st3, markConcreteLocalInit, tp'] at htp
          cases hk : ln.kind with
          | shared =>
            rw [hk] at htp; exact hPMk.2.2.2.2.2.2.2.2.2.2.1 l0 t0 b htp hb htag
          | mutLoan =>
            rw [hk] at htp; exact hPMk.2.2.2.2.2.2.2.2.2.2.1 l0 t0 b htp hb htag
          | twoPhase =>
            rw [hk] at htp
            cases setLoanTag_mem lid newTag l0 t0 st2.twoPhaseCur htp with
            | inr hOld => exact hPMk.2.2.2.2.2.2.2.2.2.2.1 l0 t0 b hOld hb htag
            | inl hEq =>
              cases hb with
              | head _ => exact hEq.1.symm
              | tail _ hb3 =>
                have hLt : b.tag < newTag := (hP3.2.2.2.2.2.2.2.1 b hb3).1
                rw [htag, hEq.2] at hLt; exact absurd hLt (Nat.lt_irrefl _)
        . intro x t hx ht
          change memNat t (getMapSet lb' x) = true at ht
          cases hEqX : wdEqNat dst x with
          | false =>
            have hne : Not (dst = x) := fun h0 => by rw [h0, wdEqNat_refl] at hEqX; cases hEqX
            have hGetEq : getMapSet lb' x = getMapSet st2.localBorrows x := by
              dsimp only [lb', getMapSet]; exact wdGetD_wdSet_ne _ _ _ _ _ hne
            rw [hGetEq] at ht
            exact hPMk.2.2.2.2.2.2.2.2.2.2.2.1 x t hx ht
          | true =>
            have hEq := (wdEqNat_true _ _).mp hEqX
            subst hEq
            have hGetEq : getMapSet lb' dst = dstTags := by
              dsimp only [lb', getMapSet]
              exact wdGetD_wdSet_eq st2.localBorrows dst dstTags [] (by rw [hPProp.1]; exact hx)
            rw [hGetEq] at ht
            cases hOrgs : (localAt cfg dst).origins with
            | nil => dsimp only [dstTags] at ht; rw [hOrgs] at ht; cases ht
            | cons _ _ =>
              dsimp only [dstTags] at ht; rw [hOrgs] at ht
              cases hEqT : wdEqNat t newTag with
              | true => rw [(wdEqNat_true _ _).mp hEqT]; exact Nat.lt_succ_self newTag
              | false => simp [memNat, hEqT] at ht
        . intro t ht
          cases addEscapedFromTags_mem ht with
          | inl hOld => exact hPMk.2.2.2.2.2.2.2.2.2.2.2.2.1 t hOld
          | inr hNew =>
            have hm := hNew.1
            cases hEqT : wdEqNat t newTag with
            | true => rw [(wdEqNat_true _ _).mp hEqT]; exact Nat.lt_succ_self newTag
            | false => simp [memNat, hEqT] at hm
        . intro l0 t htp
          dsimp only [st4, addEscapedFromTags, st3, markConcreteLocalInit, tp'] at htp
          cases hk : ln.kind with
          | shared => rw [hk] at htp; exact hPMk.2.2.2.2.2.2.2.2.2.2.2.2.2 l0 t htp
          | mutLoan => rw [hk] at htp; exact hPMk.2.2.2.2.2.2.2.2.2.2.2.2.2 l0 t htp
          | twoPhase =>
            rw [hk] at htp
            cases setLoanTag_mem lid newTag l0 t st2.twoPhaseCur htp with
            | inr hOld => exact hPMk.2.2.2.2.2.2.2.2.2.2.2.2.2 l0 t hOld
            | inl hEq => rw [hEq.2]; exact Nat.lt_succ_self newTag
      have hEsc4 : checkEscapedUnpoisoned st4 = none := pointRel_checkEscapedUnpoisoned hP3Init
      have hStep : stepStmtConcrete cfg st (.borrow dst lid outs) = .ok st4 := by
        unfold stepStmtConcrete
        dsimp only []
        change (match checkPlaceInitConcrete st ln.place with
          | false => Except.error StuckReason.uninitDeref
          | true => match concreteIsDefInit st ln.place with
            | false => Except.error StuckReason.uninitDeref
            | true => match checkPlaceUnpoisonedConcrete st ln.place with
              | some r => Except.error r
              | none => match checkLocalUnpoisoned st ln.place.localId with
                | some r => Except.error r
                | none => match checkConcreteOriginGate cfg st2 with
                  | false => Except.error StuckReason.danglingOrigin
                  | true => match checkEscapedUnpoisoned st4 with | some r => Except.error r | none => Except.ok st4) = Except.ok st4
        rw [hInitAux, hInitP, hUnpAux, hUnpLoc, hGate2, hEsc4]
      refine Exists.intro st4 (And.intro hStep (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
      rw [hAbsFinEq]; exact hP3Init

/- Statement 9: `matchPattern` -/


end MiniRustTy.WallD
