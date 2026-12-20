/-
  MiniRustTy.WallD.SoundnessAssign
  Monotonicity helpers and statement soundness for `assign`.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.SoundnessSteps

namespace MiniRustTy.WallD

/- Monotonicity and collection helper lemmas -/

theorem checkAccessWith_sub {cfg : CfgProg} {abs : AbsState}
    {live1 live2 extra : NatSet} {skipLoan : Option LoanId} {ak : AccessKind} {p : Place}
    (hOk : checkAccessWith cfg abs live2 extra skipLoan ak p = .ok ())
    (hSub : subsetNat live1 live2 = true) :
    checkAccessWith cfg abs live1 extra skipLoan ak p = .ok () := by
  refine checkAccessList_sub hOk fun lid hl => ?_
  cases (memNat_unionNat lid _ _).mp ((memNat_iff _ _).mpr hl) with
  | inl hL => exact (memNat_iff _ _).mp ((memNat_unionNat _ _ _).mpr (Or.inl (liveLoans_mono hSub lid hL)))
  | inr hE => exact (memNat_iff _ _).mp ((memNat_unionNat _ _ _).mpr (Or.inr hE))

theorem checkIndexReads_sub {cfg : CfgProg} {abs : AbsState}
    {live1 live2 extra : NatSet} {skipLoan : Option LoanId} {doRead : Bool} {idxs : List LocalId}
    (hOk : checkIndexReads cfg abs live2 extra skipLoan doRead idxs = .ok ())
    (hSub : subsetNat live1 live2 = true) :
    checkIndexReads cfg abs live1 extra skipLoan doRead idxs = .ok () := by
  induction idxs with
  | nil => rfl
  | cons i rs ih =>
    simp only [checkIndexReads] at hOk |-
    cases hd : isDefInit abs (mkLocalPlace i) with
    | false => rw [hd] at hOk; cases hOk
    | true =>
      rw [hd] at hOk
      cases doRead with
      | false => exact ih hOk
      | true =>
        cases ha : checkAccessWith cfg abs live2 extra skipLoan .read (mkLocalPlace i) with
        | error _ => rw [ha] at hOk; cases hOk
        | ok u =>
          cases u; rw [ha] at hOk
          rw [checkAccessWith_sub ha hSub]
          exact ih hOk

theorem checkDerefPrefixes_sub {cfg : CfgProg} {abs : AbsState}
    {live1 live2 extra : NatSet} {skipLoan : Option LoanId} {doRead : Bool} {qs : List Place}
    (hOk : checkDerefPrefixes cfg abs live2 extra skipLoan doRead qs = .ok ())
    (hSub : subsetNat live1 live2 = true) :
    checkDerefPrefixes cfg abs live1 extra skipLoan doRead qs = .ok () := by
  induction qs with
  | nil => rfl
  | cons q rs ih =>
    simp only [checkDerefPrefixes] at hOk |-
    cases hd : isDefInit abs q with
    | false => rw [hd] at hOk; cases hOk
    | true =>
      rw [hd] at hOk
      cases doRead with
      | false => exact ih hOk
      | true =>
        cases ha : checkAccessWith cfg abs live2 extra skipLoan .read q with
        | error _ => rw [ha] at hOk; cases hOk
        | ok u =>
          cases u; rw [ha] at hOk
          rw [checkAccessWith_sub ha hSub]
          exact ih hOk

theorem checkPlaceAux_sub {cfg : CfgProg} {abs : AbsState}
    {live1 live2 extra : NatSet} {skipLoan : Option LoanId} {doRead : Bool} {p : Place}
    (hOk : checkPlaceAux cfg abs live2 extra skipLoan doRead p = .ok ())
    (hSub : subsetNat live1 live2 = true) :
    checkPlaceAux cfg abs live1 extra skipLoan doRead p = .ok () := by
  unfold checkPlaceAux at hOk |-
  cases h1 : checkIndexReads cfg abs live2 extra skipLoan doRead (indexReads p) with
  | error _ => rw [h1] at hOk; cases hOk
  | ok u =>
    cases u; rw [h1] at hOk
    rw [checkIndexReads_sub h1 hSub]
    exact checkDerefPrefixes_sub hOk hSub

theorem checkAccess_to_with {cfg : CfgProg} {abs : AbsState} {live : NatSet}
    {skipLoan : Option LoanId} {ak : AccessKind} {p : Place}
    (hOk : checkAccess cfg abs live skipLoan ak p = .ok ()) :
    checkAccessWith cfg abs live [] skipLoan ak p = .ok () :=
  checkAccessList_sub hOk fun l hl => by
    cases (memNat_unionNat l _ []).mp ((memNat_iff _ _).mpr hl) with
    | inl h1 => exact (memNat_iff _ _).mp h1
    | inr hc => cases hc

theorem pointRel_cellVal {cfg : CfgProg} {abs : AbsState} {live : NatSet} {st : CfgState}
    (hP : PointRel cfg abs live st) (cv : LocalId -> Nat) :
    PointRel cfg abs live { st with cellVal := cv } := hP

theorem absLe_refl (a : AbsState) : absLe a a = true := by
  unfold absLe
  have hPl : subsetPlace a.uninitSubpaths a.uninitSubpaths = true := (subsetPlace_iff _ _).mpr fun _ h => h
  have hML : subsetMap a.originLoans a.originLoans = true := (subsetMap_iff _ _).mpr (And.intro rfl fun _ _ => subsetNat_refl _)
  have hMR : subsetMap a.originReach a.originReach = true := (subsetMap_iff _ _).mpr (And.intro rfl fun _ _ => subsetNat_refl _)
  rw [subsetNat_refl, hPl, subsetNat_refl, subsetNat_refl, hML, hMR]
  rfl

theorem propagateEdgesAbs_maps_eq (cfg : CfgProg) (a b : AbsState) (edges : List OutlivesEdge)
    (hL : a.originLoans = b.originLoans) (hR : a.originReach = b.originReach) :
    (propagateEdgesAbs cfg a edges).originLoans = (propagateEdgesAbs cfg b edges).originLoans /\
    (propagateEdgesAbs cfg a edges).originReach = (propagateEdgesAbs cfg b edges).originReach := by
  unfold propagateEdgesAbs closeAbsOrigins
  rw [hL, hR]
  exact And.intro rfl rfl


/- Statement 7: `assign` -/

theorem step_assign_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {lhs : Place} {rhs : Rvalue} {outs : List OutlivesEdge}
    (hValid : ValidAnalysis cfg ann)
    (hWfLhs : wfPlace cfg.locals.length lhs = true)
    (hWfRhs : wfRvalue cfg.locals.length rhs = true)
    (hP : PointRel cfg abs (liveStmtBefore cfg (.assign lhs rhs outs) liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter (.assign lhs rhs outs) = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st (.assign lhs rhs outs) = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hEqAbs := checkStmtAbs_eq_transfer cfg ann.univ abs abs' liveAfter (.assign lhs rhs outs) hChk
  have hUnivEq := verifyUniv_eq_closure cfg ann hValid
  let stPost := propagateEdgesAbs cfg abs outs
  let escLoans := interNat (rvalueOrigLoans cfg abs.originLoans rhs) (liveLoans cfg stPost.originLoans liveAfter)
  let liveLhs := unionNat liveAfter (rhsLocals rhs)
  let liveRhs := match lhs.projs with | [] => removeNat lhs.localId liveAfter | _ :: _ => liveAfter
  let live1 := unionNat liveRhs (rhsLocals rhs)
  have hSubLive1Lhs : subsetNat live1 liveLhs = true := by
    refine (subsetNat_iff _ _).mpr fun x hx => ?_
    cases (memNat_unionNat _ _ _).mp hx with
    | inr hr => exact (memNat_unionNat _ _ _).mpr (Or.inr hr)
    | inl hlr =>
      refine (memNat_unionNat _ _ _).mpr (Or.inl ?_)
      dsimp only [liveRhs] at hlr
      cases hp : lhs.projs with
      | nil => rw [hp] at hlr; exact ((memNat_removeNat _ _ _).mp hlr).2
      | cons _ _ => rw [hp] at hlr; exact hlr
  have hSubLive1Bef : subsetNat live1 (liveStmtBefore cfg (.assign lhs rhs outs) liveAfter) = true := by
    refine (subsetNat_iff _ _).mpr fun x hx => ?_
    simp only [liveStmtBefore]
    cases (memNat_unionNat _ _ _).mp hx with
    | inl hlr =>
      refine (memNat_unionNat _ _ _).mpr (Or.inl ?_)
      dsimp only [liveRhs] at hlr
      cases lhs with | mk lhsLoc lhsProjs =>
      cases lhsProjs with
      | nil =>
        simp only [] at hlr |-
        let .intro hne hm := (memNat_removeNat _ _ _).mp hlr
        refine (memNat_diffNat _ _ _).mpr (And.intro hm ?_)
        cases hEq : wdEqNat x lhsLoc with
        | false => simp [memNat, hEq]
        | true => exfalso; exact hne ((wdEqNat_true _ _).mp hEq)
      | cons _ _ =>
        simp only [] at hlr |-
        exact (memNat_diffNat _ _ _).mpr (And.intro hlr rfl)
    | inr hr =>
      refine (memNat_unionNat _ _ _).mpr (Or.inr ?_)
      cases placeDerefNonEmpty lhs
      . exact (memNat_unionNat _ _ _).mpr (Or.inr hr)
      . exact (memNat_insertNat _ _ _).mpr (Or.inr ((memNat_unionNat _ _ _).mpr (Or.inr hr)))
  have hSubRhs1 : subsetNat liveRhs live1 = true :=
    (subsetNat_iff _ _).mpr fun x hx => (memNat_unionNat _ _ _).mpr (Or.inl hx)
  simp only [checkStmtAbs] at hChk
  cases hAuxLhs : checkPlaceAux cfg abs liveLhs escLoans none true lhs with
  | error _ => rw [hAuxLhs] at hChk; cases hChk
  | ok u0 =>
    cases u0; rw [hAuxLhs] at hChk
    have hInitLhs := checkPlaceInitConcrete_of_abs cfg st abs liveLhs escLoans none true lhs hP.2.2.2.1 hP.2.2.2.2.1 hAuxLhs
    have hUnpLhs : checkPlaceUnpoisonedConcrete st lhs = none := by
      refine pointRel_checkPlaceUnpoisoned hP lhs hWfLhs (fun idx hi => ?_) (fun hd => ?_)
      . simp only [liveStmtBefore]
        refine (memNat_unionNat _ _ _).mpr (Or.inr ?_)
        cases placeDerefNonEmpty lhs
        . exact (memNat_unionNat _ _ _).mpr (Or.inl ((memNat_natSetOfList _ _).mpr hi))
        . exact (memNat_insertNat _ _ _).mpr (Or.inr ((memNat_unionNat _ _ _).mpr (Or.inl ((memNat_natSetOfList _ _).mpr hi))))
      . simp only [liveStmtBefore, hd]
        exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl)))
    have hAuxLhs1 := checkPlaceAux_sub hAuxLhs hSubLive1Lhs
    let st1 := poisonPlaceAuxConcrete st none lhs
    have hP1 : PointRel cfg abs live1 st1 := (pointRel_poisonPlaceAux hP hAuxLhs1 hSubLive1Bef).1
    have hRhsStep :
        Exists fun abs2 => Exists fun st2 => Exists fun srcTags => Exists fun newVal =>
          ((match rhs with
           | .constVal v => Except.ok (st1, ([], v))
           | .copy p =>
             match checkPlaceInitConcrete st1 p with
             | false => Except.error StuckReason.uninitDeref
             | true =>
               match concreteIsDefInit st1 p with
               | false => Except.error StuckReason.uninitDeref
               | true =>
                 match checkPlaceUnpoisonedConcrete st1 p with
                 | some r => Except.error r
                 | none =>
                   match checkLocalUnpoisoned st1 p.localId with
                   | some r => Except.error r
                   | none =>
                     let sTags := getMapSet st1.localBorrows p.localId
                     let v := st1.cellVal p.localId
                     let st2a := poisonPlaceAuxConcrete st1 none p
                     let st2b := { st2a with borrows := poisonBorrows st2a.borrows none .read (evalPlace st2a.cellVal p) }
                     Except.ok (st2b, (sTags, v))
           | .move p =>
             match checkPlaceInitConcrete st1 p with
             | false => Except.error StuckReason.uninitDeref
             | true =>
               match concreteIsDefInit st1 p with
               | false => Except.error StuckReason.uninitDeref
               | true =>
                 match checkPlaceUnpoisonedConcrete st1 p with
                 | some r => Except.error r
                 | none =>
                   match checkLocalUnpoisoned st1 p.localId with
                   | some r => Except.error r
                   | none =>
                     let sTags := getMapSet st1.localBorrows p.localId
                     let v := st1.cellVal p.localId
                     let st2a := poisonPlaceAuxConcrete st1 none p
                     let st2b := { st2a with borrows := poisonBorrows st2a.borrows none .write (evalPlace st2a.cellVal p) }
                     Except.ok (markConcreteUninit st2b p, (sTags, v))) : Except StuckReason (Prod CfgState (Prod NatSet Nat))) = Except.ok (st2, (srcTags, newVal)) /\
          (match rhs with
           | .constVal _ => abs2 = abs
           | .copy _ => abs2 = abs
           | .move p => abs2 = markPlaceUninit abs p) /\
          checkAccessWith cfg abs2 liveRhs escLoans none .write lhs = .ok () /\
          checkOriginGate cfg ann.univ (propagateEdgesAbs cfg (markPlaceInit abs2 lhs) outs) = .ok () /\
          st2.halted = st.halted /\ st2.bb = st.bb /\ st2.stmtIdx = st.stmtIdx /\
          PointRel cfg abs2 liveRhs st2 /\
          (forall t, memNat t srcTags = true -> t < st2.nextTag) /\
          (forall b, List.Mem b st2.borrows -> memNat b.tag srcTags = true ->
            memNat b.loanId (rvalueOrigLoans cfg abs.originLoans rhs) = true /\
            (memNat b.loanId escLoans = true -> b.poisoned = none)) := by
      cases rhs with
      | constVal v =>
        change (match checkAccessWith cfg abs liveRhs escLoans none .write lhs with
          | .error e => Except.error e
          | .ok () =>
            let st3 := propagateEdgesAbs cfg (markPlaceInit abs lhs) outs
            match checkOriginGate cfg ann.univ st3 with | .error e => Except.error e | .ok () => Except.ok st3) = Except.ok abs' at hChk
        cases hAccW : checkAccessWith cfg abs liveRhs escLoans none .write lhs with
        | error _ => rw [hAccW] at hChk; cases hChk
        | ok u1 =>
          cases u1; simp only [hAccW] at hChk
          cases hGate : checkOriginGate cfg ann.univ (propagateEdgesAbs cfg (markPlaceInit abs lhs) outs) with
          | error _ => simp only [hGate] at hChk; cases hChk
          | ok u2 =>
            cases u2
            exact Exists.intro abs (Exists.intro st1 (Exists.intro [] (Exists.intro v
              (And.intro rfl (And.intro rfl (And.intro hAccW (And.intro hGate
                (And.intro rfl (And.intro rfl (And.intro rfl
                  (And.intro (pointRel_absLe_mono hP1 (absLe_refl abs) hSubRhs1)
                    (And.intro (fun _ ht => by cases ht) (fun _ _ ht => by cases ht)))))))))))))
      | copy p =>
        change (match ((match checkPlaceAux cfg abs liveRhs escLoans none true p with
          | .error e => Except.error e
          | .ok () => match isDefInit abs p with
            | false => Except.error CfgFailCode.uninitRead
            | true => match checkAccessWith cfg abs liveRhs escLoans none .read p with
              | .error e => Except.error e | .ok () => Except.ok abs) : Except CfgFailCode AbsState) with
          | .error e => Except.error e
          | .ok st2 => match checkAccessWith cfg st2 liveRhs escLoans none .write lhs with
            | .error e => Except.error e
            | .ok () => let st3 := propagateEdgesAbs cfg (markPlaceInit st2 lhs) outs
              match checkOriginGate cfg ann.univ st3 with | .error e => Except.error e | .ok () => Except.ok st3) = Except.ok abs' at hChk
        cases hAuxP : checkPlaceAux cfg abs liveRhs escLoans none true p with
        | error _ => rw [hAuxP] at hChk; cases hChk
        | ok u1 =>
          cases u1; simp only [hAuxP] at hChk
          cases hDefP : isDefInit abs p with
          | false => simp only [hDefP] at hChk; cases hChk
          | true =>
            simp only [hDefP] at hChk
            cases hAccP : checkAccessWith cfg abs liveRhs escLoans none .read p with
            | error _ => simp only [hAccP] at hChk; cases hChk
            | ok u2 =>
              cases u2; simp only [hAccP] at hChk
              cases hAccW : checkAccessWith cfg abs liveRhs escLoans none .write lhs with
              | error _ => simp only [hAccW] at hChk; cases hChk
              | ok u3 =>
                cases u3; simp only [hAccW] at hChk
                cases hGate : checkOriginGate cfg ann.univ (propagateEdgesAbs cfg (markPlaceInit abs lhs) outs) with
                | error _ => simp only [hGate] at hChk; cases hChk
                | ok u4 =>
                  cases u4
                  have hInitAuxP := checkPlaceInitConcrete_of_abs cfg st1 abs liveRhs escLoans none true p hP1.2.2.2.1 hP1.2.2.2.2.1 hAuxP
                  have hInitP := concreteIsDefInit_of_abs st1 abs p hP1.2.2.2.1 hP1.2.2.2.2.1 hDefP
                  have hUnpAuxP : checkPlaceUnpoisonedConcrete st1 p = none := by
                    refine pointRel_checkPlaceUnpoisoned hP1 p hWfRhs (fun idx hi => ?_) (fun _ => ?_)
                    . exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inr ((memNat_natSetOfList _ _).mpr hi))))
                    . exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl)))
                  have hUnpLocP : checkLocalUnpoisoned st1 p.localId = none :=
                    pointRel_checkLocalUnpoisoned hP1 p.localId (wfPlace_local_lt cfg.locals.length p hWfRhs)
                      ((memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl))))
                  let .intro hP2a hMap2a := pointRel_poisonPlaceAux hP1 hAuxP hSubRhs1
                  let .intro hP2b hMap2b := pointRel_poisonBorrows hP2a hAccP (subsetNat_refl _)
                  let st2a := poisonPlaceAuxConcrete st1 none p
                  let st2b := { st2a with borrows := poisonBorrows st2a.borrows none .read (evalPlace st2a.cellVal p) }
                  refine Exists.intro abs (Exists.intro st2b (Exists.intro (getMapSet st1.localBorrows p.localId) (Exists.intro (st1.cellVal p.localId)
                    (And.intro (by simp only [hInitAuxP, hInitP, hUnpAuxP, hUnpLocP]; rfl)
                      (And.intro rfl (And.intro hAccW (And.intro hGate
                        (And.intro rfl (And.intro rfl (And.intro rfl (And.intro hP2b (And.intro ?_ ?_))))))))))))
                  . intro t ht
                    exact hP1.2.2.2.2.2.2.2.2.2.2.2.1 p.localId t (wfPlace_local_lt cfg.locals.length p hWfRhs) ht
                  . intro b2 hb2 htag2
                    let .intro ba hba := hMap2b b2 hb2
                    let .intro b1 hb1 := hMap2a ba hba.1
                    have hTag1 : memNat b1.tag (getMapSet st1.localBorrows p.localId) = true := by
                      rw [<- hb1.2.1, <- hba.2.1]; exact htag2
                    have hL1 := hP1.2.2.2.2.2.2.2.2.1 p.localId b1 (wfPlace_local_lt cfg.locals.length p hWfRhs) hb1.1 hTag1
                    have hUnp1 : b1.poisoned = none := hL1.2 ((memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl))))
                    have hInSrc : memNat b2.loanId (rvalueOrigLoans cfg abs.originLoans (.copy p)) = true := by
                      rw [hba.2.2.1, hb1.2.2.1]
                      exact (memNat_localOrigLoans cfg abs.originLoans p.localId b1.loanId).mpr hL1.1
                    refine And.intro hInSrc (fun hEsc => ?_)
                    rw [hba.2.2.1, hb1.2.2.1] at hEsc
                    have hUnpa := hb1.2.2.2.2 hUnp1 hEsc
                    rw [<- hb1.2.2.1] at hEsc
                    exact hba.2.2.2.2 hUnpa hEsc
      | move p =>
        change (match ((match checkPlaceAux cfg abs liveRhs escLoans none true p with
          | .error e => Except.error e
          | .ok () => match isDefInit abs p with
            | false => Except.error CfgFailCode.uninitRead
            | true => match checkAccessWith cfg abs liveRhs escLoans none .write p with
              | .error e => Except.error e | .ok () => Except.ok (markPlaceUninit abs p)) : Except CfgFailCode AbsState) with
          | .error e => Except.error e
          | .ok st2 => match checkAccessWith cfg st2 liveRhs escLoans none .write lhs with
            | .error e => Except.error e
            | .ok () => let st3 := propagateEdgesAbs cfg (markPlaceInit st2 lhs) outs
              match checkOriginGate cfg ann.univ st3 with | .error e => Except.error e | .ok () => Except.ok st3) = Except.ok abs' at hChk
        cases hAuxP : checkPlaceAux cfg abs liveRhs escLoans none true p with
        | error _ => rw [hAuxP] at hChk; cases hChk
        | ok u1 =>
          cases u1; simp only [hAuxP] at hChk
          cases hDefP : isDefInit abs p with
          | false => simp only [hDefP] at hChk; cases hChk
          | true =>
            simp only [hDefP] at hChk
            cases hAccP : checkAccessWith cfg abs liveRhs escLoans none .write p with
            | error _ => simp only [hAccP] at hChk; cases hChk
            | ok u2 =>
              cases u2; simp only [hAccP] at hChk
              cases hAccW : checkAccessWith cfg (markPlaceUninit abs p) liveRhs escLoans none .write lhs with
              | error _ => simp only [hAccW] at hChk; cases hChk
              | ok u3 =>
                cases u3; simp only [hAccW] at hChk
                cases hGate : checkOriginGate cfg ann.univ (propagateEdgesAbs cfg (markPlaceInit (markPlaceUninit abs p) lhs) outs) with
                | error _ => simp only [hGate] at hChk; cases hChk
                | ok u4 =>
                  cases u4
                  have hInitAuxP := checkPlaceInitConcrete_of_abs cfg st1 abs liveRhs escLoans none true p hP1.2.2.2.1 hP1.2.2.2.2.1 hAuxP
                  have hInitP := concreteIsDefInit_of_abs st1 abs p hP1.2.2.2.1 hP1.2.2.2.2.1 hDefP
                  have hUnpAuxP : checkPlaceUnpoisonedConcrete st1 p = none := by
                    refine pointRel_checkPlaceUnpoisoned hP1 p hWfRhs (fun idx hi => ?_) (fun _ => ?_)
                    . exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inr ((memNat_natSetOfList _ _).mpr hi))))
                    . exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl)))
                  have hUnpLocP : checkLocalUnpoisoned st1 p.localId = none :=
                    pointRel_checkLocalUnpoisoned hP1 p.localId (wfPlace_local_lt cfg.locals.length p hWfRhs)
                      ((memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl))))
                  let .intro hP2a hMap2a := pointRel_poisonPlaceAux hP1 hAuxP hSubRhs1
                  let .intro hP2b hMap2b := pointRel_poisonBorrows hP2a hAccP (subsetNat_refl _)
                  have hP2 := pointRel_markUninit hP2b p
                  let st2a := poisonPlaceAuxConcrete st1 none p
                  let st2b := { st2a with borrows := poisonBorrows st2a.borrows none .write (evalPlace st2a.cellVal p) }
                  refine Exists.intro (markPlaceUninit abs p) (Exists.intro (markConcreteUninit st2b p) (Exists.intro (getMapSet st1.localBorrows p.localId) (Exists.intro (st1.cellVal p.localId)
                    (And.intro (by simp only [hInitAuxP, hInitP, hUnpAuxP, hUnpLocP]; rfl)
                      (And.intro rfl (And.intro hAccW (And.intro hGate
                        (And.intro rfl (And.intro rfl (And.intro rfl (And.intro hP2 (And.intro ?_ ?_))))))))))))
                  . intro t ht
                    exact hP1.2.2.2.2.2.2.2.2.2.2.2.1 p.localId t (wfPlace_local_lt cfg.locals.length p hWfRhs) ht
                  . intro b2 hb2 htag2
                    let .intro ba hba := hMap2b b2 hb2
                    let .intro b1 hb1 := hMap2a ba hba.1
                    have hTag1 : memNat b1.tag (getMapSet st1.localBorrows p.localId) = true := by
                      rw [<- hb1.2.1, <- hba.2.1]; exact htag2
                    have hL1 := hP1.2.2.2.2.2.2.2.2.1 p.localId b1 (wfPlace_local_lt cfg.locals.length p hWfRhs) hb1.1 hTag1
                    have hUnp1 : b1.poisoned = none := hL1.2 ((memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl))))
                    have hInSrc : memNat b2.loanId (rvalueOrigLoans cfg abs.originLoans (.move p)) = true := by
                      rw [hba.2.2.1, hb1.2.2.1]
                      exact (memNat_localOrigLoans cfg abs.originLoans p.localId b1.loanId).mpr hL1.1
                    refine And.intro hInSrc (fun hEsc => ?_)
                    rw [hba.2.2.1, hb1.2.2.1] at hEsc
                    have hUnpa := hb1.2.2.2.2 hUnp1 hEsc
                    rw [<- hb1.2.2.1] at hEsc
                    exact hba.2.2.2.2 hUnpa hEsc
    let .intro abs2 hR1 := hRhsStep
    let .intro st2 hR2 := hR1
    let .intro srcTags hR3 := hR2
    let .intro newVal hR := hR3
    let .intro hRhsConcrete hRest1 := hR
    let .intro hAbs2Eq hRest2 := hRest1
    let .intro hAccW hRest3 := hRest2
    let .intro hGate hRest4 := hRest3
    let .intro hHalt2 hRest5 := hRest4
    let .intro hBb2 hRest6 := hRest5
    let .intro hIdx2 hRest7 := hRest6
    let .intro hP2 hRest8 := hRest7
    let .intro hSrcBound hSrcProp := hRest8
    let .intro hP3 hMap3 := pointRel_poisonBorrows hP2 hAccW (subsetNat_refl _)
    let st3 := { st2 with borrows := poisonBorrows st2.borrows none .write (evalPlace st2.cellVal lhs) }
    let st4 := propagateConcreteEdges cfg (markConcreteInit st3 lhs) outs
    let abs3 := propagateEdgesAbs cfg (markPlaceInit abs2 lhs) outs
    have hP4 : PointRel cfg abs3 liveRhs st4 := pointRel_propagateEdges (pointRel_markPlaceInit hP3 lhs) outs
    have hAbs3Post : abs3.originLoans = stPost.originLoans := by
      have hMaps2 : abs2.originLoans = abs.originLoans /\ abs2.originReach = abs.originReach := by
        cases rhs with
        | constVal _ => rw [hAbs2Eq]; exact And.intro rfl rfl
        | copy _ => rw [hAbs2Eq]; exact And.intro rfl rfl
        | move p => rw [hAbs2Eq]; exact And.intro rfl rfl
      have hMapsInit : (markPlaceInit abs2 lhs).originLoans = abs.originLoans /\
          (markPlaceInit abs2 lhs).originReach = abs.originReach := by
        cases lhs with | mk loc ps =>
        cases ps with
        | nil => exact hMaps2
        | cons _ _ =>
          unfold markPlaceInit
          cases hasDynamicIndex _ <;> exact hMaps2
      exact (propagateEdgesAbs_maps_eq cfg (markPlaceInit abs2 lhs) abs outs hMapsInit.1 hMapsInit.2).1
    have hGate4 : checkConcreteOriginGate cfg st4 = true :=
      checkConcreteOriginGate_of_abs cfg ann st4 abs3 hUnivEq hP4.2.2.2.2.2.1 hP4.2.2.2.2.2.2.1 hGate
    have hBor4 : st4.borrows = st3.borrows := by
      dsimp only [st4, propagateConcreteEdges, markConcreteInit, markConcreteLocalInit]
      cases lhs.projs with | nil => rfl | cons _ _ => cases hasDynamicIndex lhs <;> rfl
    have hNt4 : st4.nextTag = st2.nextTag := by
      dsimp only [st4, propagateConcreteEdges, markConcreteInit, markConcreteLocalInit, st3]
      cases lhs.projs with | nil => rfl | cons _ _ => cases hasDynamicIndex lhs <;> rfl
    let kept := filterTagsForLocal cfg st4 lhs.localId srcTags
    let lb' := match lhs.projs with
      | [] => wdSet st4.localBorrows lhs.localId kept
      | _ :: _ => wdSet st4.localBorrows lhs.localId (unionNat (getMapSet st4.localBorrows lhs.localId) kept)
    let cv' := match lhs.projs with
      | [] => fun l => match wdEqNat l lhs.localId with | true => newVal | false => st4.cellVal l
      | _ :: _ => st4.cellVal
    let st5 := addEscapedFromTags cfg { st4 with localBorrows := lb', cellVal := cv' } srcTags
    have hSrcUnp4 : forall b, List.Mem b st4.borrows -> memNat b.tag srcTags = true ->
        memNat b.loanId (liveLoans cfg stPost.originLoans liveAfter) = true -> b.poisoned = none := by
      intro b hb htag hll
      rw [hBor4] at hb
      let .intro b2 hb2 := hMap3 b hb
      have hTag2 : memNat b2.tag srcTags = true := by rw [<- hb2.2.1]; exact htag
      let .intro hInSrc hUnp2 := hSrcProp b2 hb2.1 hTag2
      have hEscB2 : memNat b2.loanId escLoans = true :=
        (memNat_interNat _ _ _).mpr (And.intro hInSrc (by rw [<- hb2.2.2.1]; exact hll))
      exact hb2.2.2.2.2 (hUnp2 hEscB2) hEscB2
    have hP5 : PointRel cfg abs3 liveAfter st5 := by
      have hLenLb : lb'.length = cfg.locals.length := by
        dsimp only [lb']
        cases lhs.projs <;> (rw [wdSet_length]; exact hP4.1)
      refine And.intro hLenLb (And.intro hP4.2.1 (And.intro hP4.2.2.1
        (And.intro hP4.2.2.2.1 (And.intro hP4.2.2.2.2.1 (And.intro hP4.2.2.2.2.2.1
          (And.intro hP4.2.2.2.2.2.2.1 (And.intro hP4.2.2.2.2.2.2.2.1
            (And.intro ?_ (And.intro ?_ (And.intro hP4.2.2.2.2.2.2.2.2.2.2.1
              (And.intro ?_ (And.intro ?_ hP4.2.2.2.2.2.2.2.2.2.2.2.2.2))))))))))))
      . intro x b hx hb htb
        change memNat b.tag (getMapSet lb' x) = true at htb
        cases hEqX : wdEqNat lhs.localId x with
        | false =>
          have hne : Not (lhs.localId = x) := fun h0 => by rw [h0, wdEqNat_refl] at hEqX; cases hEqX
          have hGetEq : getMapSet lb' x = getMapSet st4.localBorrows x := by
            dsimp only [lb', getMapSet]
            cases lhs.projs <;> exact wdGetD_wdSet_ne _ _ _ _ _ hne
          rw [hGetEq] at htb
          have hL4 := hP4.2.2.2.2.2.2.2.2.1 x b hx hb htb
          refine And.intro hL4.1 (fun hlv => hL4.2 ?_)
          dsimp only [liveRhs]
          cases lhs.projs with
          | nil => exact (memNat_removeNat _ _ _).mpr (And.intro (fun h => hne h.symm) hlv)
          | cons _ _ => exact hlv
        | true =>
          have hEq := (wdEqNat_true _ _).mp hEqX
          subst hEq
          cases hPs : lhs.projs with
          | nil =>
            have hGetEq : getMapSet lb' lhs.localId = kept := by
              dsimp only [lb', getMapSet]; rw [hPs]
              exact wdGetD_wdSet_eq st4.localBorrows lhs.localId kept [] (by rw [hP4.1]; exact hx)
            rw [hGetEq] at htb
            let .intro hInSrc hFit := filterTagsForLocal_mem htb
            let .intro o ho := hFit b hb rfl
            have hInAbs : memNat b.loanId (getMapSet abs3.originLoans o) = true :=
              subsetMap_get hP4.2.2.2.2.2.1 o b.loanId ho.2
            refine And.intro (Exists.intro o (And.intro ho.1 hInAbs)) (fun hlv => ?_)
            have hll : memNat b.loanId (liveLoans cfg stPost.originLoans liveAfter) = true := by
              rw [<- hAbs3Post]
              exact (memNat_liveLoans _ _ _ _).mpr (Exists.intro o
                (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inr (Exists.intro lhs.localId (And.intro hlv ho.1)))) hInAbs))
            exact hSrcUnp4 b hb hInSrc hll
          | cons e r =>
            have hGetEq : getMapSet lb' lhs.localId = unionNat (getMapSet st4.localBorrows lhs.localId) kept := by
              dsimp only [lb', getMapSet]; rw [hPs]
              exact wdGetD_wdSet_eq st4.localBorrows lhs.localId _ [] (by rw [hP4.1]; exact hx)
            rw [hGetEq] at htb
            cases (memNat_unionNat _ _ _).mp htb with
            | inl hOld =>
              have hL4 := hP4.2.2.2.2.2.2.2.2.1 lhs.localId b hx hb hOld
              refine And.intro hL4.1 (fun hlv => hL4.2 ?_)
              dsimp only [liveRhs]; rw [hPs]; exact hlv
            | inr hKept =>
              let .intro hInSrc hFit := filterTagsForLocal_mem hKept
              let .intro o ho := hFit b hb rfl
              have hInAbs : memNat b.loanId (getMapSet abs3.originLoans o) = true :=
                subsetMap_get hP4.2.2.2.2.2.1 o b.loanId ho.2
              refine And.intro (Exists.intro o (And.intro ho.1 hInAbs)) (fun hlv => ?_)
              have hll : memNat b.loanId (liveLoans cfg stPost.originLoans liveAfter) = true := by
                rw [<- hAbs3Post]
                exact (memNat_liveLoans _ _ _ _).mpr (Exists.intro o
                  (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inr (Exists.intro lhs.localId (And.intro hlv ho.1)))) hInAbs))
              exact hSrcUnp4 b hb hInSrc hll
      . intro b hb hte
        cases addEscapedFromTags_mem hte with
        | inl hOld => exact hP4.2.2.2.2.2.2.2.2.2.1 b hb hOld
        | inr hNew =>
          let .intro u hu := hNew.2 b hb rfl
          have hInAbs : memNat b.loanId (getMapSet abs3.originLoans u) = true :=
            subsetMap_get hP4.2.2.2.2.2.1 u b.loanId hu.2.2
          refine And.intro (Exists.intro u (And.intro hu.1 (And.intro hu.2.1 hInAbs))) ?_
          have hll : memNat b.loanId (liveLoans cfg stPost.originLoans liveAfter) = true := by
            rw [<- hAbs3Post]
            exact (memNat_liveLoans _ _ _ _).mpr (Exists.intro u
              (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inl (And.intro hu.1 hu.2.1))) hInAbs))
          exact hSrcUnp4 b hb hNew.1 hll
      . intro x t hx ht
        change memNat t (getMapSet lb' x) = true at ht
        cases hEqX : wdEqNat lhs.localId x with
        | false =>
          have hne : Not (lhs.localId = x) := fun h0 => by rw [h0, wdEqNat_refl] at hEqX; cases hEqX
          have hGetEq : getMapSet lb' x = getMapSet st4.localBorrows x := by
            dsimp only [lb', getMapSet]; cases lhs.projs <;> exact wdGetD_wdSet_ne _ _ _ _ _ hne
          rw [hGetEq] at ht
          exact hP4.2.2.2.2.2.2.2.2.2.2.2.1 x t hx ht
        | true =>
          have hEq := (wdEqNat_true _ _).mp hEqX
          subst hEq
          cases hPs : lhs.projs with
          | nil =>
            have hGetEq : getMapSet lb' lhs.localId = kept := by
              dsimp only [lb', getMapSet]; rw [hPs]
              exact wdGetD_wdSet_eq st4.localBorrows lhs.localId kept [] (by rw [hP4.1]; exact hx)
            rw [hGetEq] at ht
            change t < st4.nextTag; rw [hNt4]
            exact hSrcBound t (filterTagsForLocal_mem ht).1
          | cons e r =>
            have hGetEq : getMapSet lb' lhs.localId = unionNat (getMapSet st4.localBorrows lhs.localId) kept := by
              dsimp only [lb', getMapSet]; rw [hPs]
              exact wdGetD_wdSet_eq st4.localBorrows lhs.localId _ [] (by rw [hP4.1]; exact hx)
            rw [hGetEq] at ht
            cases (memNat_unionNat _ _ _).mp ht with
            | inl hOld => exact hP4.2.2.2.2.2.2.2.2.2.2.2.1 lhs.localId t hx hOld
            | inr hKept => change t < st4.nextTag; rw [hNt4]; exact hSrcBound t (filterTagsForLocal_mem hKept).1
      . intro t ht
        cases addEscapedFromTags_mem ht with
        | inl hOld => exact hP4.2.2.2.2.2.2.2.2.2.2.2.2.1 t hOld
        | inr hNew => change t < st4.nextTag; rw [hNt4]; exact hSrcBound t hNew.1
    have hEsc5 : checkEscapedUnpoisoned st5 = none := pointRel_checkEscapedUnpoisoned hP5
    have hStep : stepStmtConcrete cfg st (.assign lhs rhs outs) = .ok st5 := by
      unfold stepStmtConcrete
      simp only [hInitLhs, hUnpLhs]
      change (match ((match rhs with
           | .constVal v => Except.ok (st1, ([], v))
           | .copy p =>
             match checkPlaceInitConcrete st1 p with
             | false => Except.error StuckReason.uninitDeref
             | true =>
               match concreteIsDefInit st1 p with
               | false => Except.error StuckReason.uninitDeref
               | true =>
                 match checkPlaceUnpoisonedConcrete st1 p with
                 | some r => Except.error r
                 | none =>
                   match checkLocalUnpoisoned st1 p.localId with
                   | some r => Except.error r
                   | none =>
                     let sTags := getMapSet st1.localBorrows p.localId
                     let v := st1.cellVal p.localId
                     let st2a := poisonPlaceAuxConcrete st1 none p
                     let st2b := { st2a with borrows := poisonBorrows st2a.borrows none .read (evalPlace st2a.cellVal p) }
                     Except.ok (st2b, (sTags, v))
           | .move p =>
             match checkPlaceInitConcrete st1 p with
             | false => Except.error StuckReason.uninitDeref
             | true =>
               match concreteIsDefInit st1 p with
               | false => Except.error StuckReason.uninitDeref
               | true =>
                 match checkPlaceUnpoisonedConcrete st1 p with
                 | some r => Except.error r
                 | none =>
                   match checkLocalUnpoisoned st1 p.localId with
                   | some r => Except.error r
                   | none =>
                     let sTags := getMapSet st1.localBorrows p.localId
                     let v := st1.cellVal p.localId
                     let st2a := poisonPlaceAuxConcrete st1 none p
                     let st2b := { st2a with borrows := poisonBorrows st2a.borrows none .write (evalPlace st2a.cellVal p) }
                     Except.ok (markConcreteUninit st2b p, (sTags, v))) : Except StuckReason (Prod CfgState (Prod NatSet Nat))) with
         | .error r => Except.error r
         | .ok (st2x, (srcTagsx, newValx)) =>
           let st3x := { st2x with borrows := poisonBorrows st2x.borrows none .write (evalPlace st2x.cellVal lhs) }
           let st4x := propagateConcreteEdges cfg (markConcreteInit st3x lhs) outs
           match checkConcreteOriginGate cfg st4x with
           | false => .error .danglingOrigin
           | true =>
             let keptx := filterTagsForLocal cfg st4x lhs.localId srcTagsx
             let lbx := match lhs.projs with
               | [] => wdSet st4x.localBorrows lhs.localId keptx
               | _ :: _ => wdSet st4x.localBorrows lhs.localId (unionNat (getMapSet st4x.localBorrows lhs.localId) keptx)
             let cvx := match lhs.projs with
               | [] => fun l => match wdEqNat l lhs.localId with | true => newValx | false => st4x.cellVal l
               | _ :: _ => st4x.cellVal
             let st5x := addEscapedFromTags cfg { st4x with localBorrows := lbx, cellVal := cvx } srcTagsx
             match checkEscapedUnpoisoned st5x with
             | some r => .error r
             | none => .ok st5x) = .ok st5
      rw [hRhsConcrete]
      simp only []
      change (match checkConcreteOriginGate cfg st4 with
        | false => Except.error StuckReason.danglingOrigin
        | true => match checkEscapedUnpoisoned st5 with | some r => Except.error r | none => Except.ok st5) = Except.ok st5
      rw [hGate4, hEsc5]
    have hAbs'Eq : abs' = abs3 := by
      rw [hEqAbs]
      dsimp only [abs3, transferStmtAbs]
      cases rhs with
      | constVal _ => rw [hAbs2Eq]
      | copy _ => rw [hAbs2Eq]
      | move _ => rw [hAbs2Eq]
    have hHalt5 : st5.halted = st.halted := by
      dsimp only [st5, addEscapedFromTags, st4, propagateConcreteEdges, markConcreteInit, markConcreteLocalInit, st3]
      cases lhs.projs with
      | nil => exact hHalt2
      | cons _ _ => cases hasDynamicIndex lhs <;> exact hHalt2
    have hBb5 : st5.bb = st.bb := by
      dsimp only [st5, addEscapedFromTags, st4, propagateConcreteEdges, markConcreteInit, markConcreteLocalInit, st3]
      cases lhs.projs with
      | nil => exact hBb2
      | cons _ _ => cases hasDynamicIndex lhs <;> exact hBb2
    have hIdx5 : st5.stmtIdx = st.stmtIdx := by
      dsimp only [st5, addEscapedFromTags, st4, propagateConcreteEdges, markConcreteInit, markConcreteLocalInit, st3]
      cases lhs.projs with
      | nil => exact hIdx2
      | cons _ _ => cases hasDynamicIndex lhs <;> exact hIdx2
    refine Exists.intro st5 (And.intro hStep (And.intro hHalt5 (And.intro hBb5 (And.intro hIdx5 ?_))))
    rw [hAbs'Eq]; exact hP5

/- Statement 8: `borrow` -/


end MiniRustTy.WallD
