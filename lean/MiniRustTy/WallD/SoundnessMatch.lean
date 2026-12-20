/-
  MiniRustTy.WallD.SoundnessMatch
  Binding helper and statement soundness for `matchPattern`.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.SoundnessAssign

namespace MiniRustTy.WallD

theorem stepBindsConcrete_sound {cfg : CfgProg} {abs stPost absCur : AbsState}
    {livePat liveAfter escLoans srcTags : NatSet} {st2 stCur : CfgState}
    {valStep : Nat} {binds : List LocalId}
    (hBindsLt : wdAll (fun b => wdLtNat b cfg.locals.length) binds = true)
    (hDisj : wdAll (fun b => wdNot (memNat b livePat)) binds = true)
    (hMapsEq : absCur.originLoans = stPost.originLoans /\ absCur.originReach = stPost.originReach)
    (hActEq : absCur.active = abs.active /\ absCur.reserved = abs.reserved)
    (hBindsChk : checkBindsWrite cfg abs livePat escLoans binds = .ok ())
    (hPCur : PointRel cfg absCur livePat stCur)
    (hBorrowMap : forall b, List.Mem b stCur.borrows ->
      Exists fun b0 => List.Mem b0 st2.borrows /\
        b.tag = b0.tag /\ b.loanId = b0.loanId /\ b.origin = b0.origin /\
        b.place = b0.place /\ b.kind = b0.kind /\ b.isActive = b0.isActive /\
        (b.poisoned = none -> b0.poisoned = none) /\
        (b0.poisoned = none ->
          memNat b0.loanId (unionNat (liveLoans cfg abs.originLoans livePat) escLoans) = true ->
          b.poisoned = none))
    (hOldLive : forall x b0, x < cfg.locals.length -> List.Mem b0 st2.borrows ->
      memNat x livePat = true -> memNat b0.tag (getMapSet stCur.localBorrows x) = true ->
      (Exists fun o => List.Mem o (localAt cfg x).origins /\ memNat b0.loanId (getMapSet abs.originLoans o) = true) /\
      b0.poisoned = none)
    (hOldEsc : forall b0, List.Mem b0 st2.borrows -> memNat b0.tag stCur.escapedTags = true ->
      (Exists fun u => u < cfg.origins.length /\ isNonLocalOrigin cfg u = true /\
        memNat b0.loanId (getMapSet abs.originLoans u) = true) /\
      b0.poisoned = none)
    (hSrcBound : forall t, memNat t srcTags = true -> t < stCur.nextTag)
    (hDone : forall x b, x < cfg.locals.length -> List.Mem b stCur.borrows ->
      memNat b.tag (getMapSet stCur.localBorrows x) = true ->
      memNat x liveAfter = true -> memNat x livePat = false -> Not (List.Mem x binds) ->
      memNat b.tag srcTags = true /\
      (Exists fun o => List.Mem o (localAt cfg x).origins /\ memNat b.loanId (getMapSet stPost.originLoans o) = true)) :
    Exists fun stFin =>
      stepBindsConcrete cfg stCur srcTags valStep binds = .ok stFin /\
      stFin.halted = stCur.halted /\ stFin.bb = stCur.bb /\ stFin.stmtIdx = stCur.stmtIdx /\
      stFin.originLoans = stCur.originLoans /\ stFin.originReach = stCur.originReach /\
      stFin.escapedTags = stCur.escapedTags /\ stFin.nextTag = stCur.nextTag /\
      PointRel cfg (wdFoldl (fun a b => markLocalInit a b) absCur binds) livePat stFin /\
      (forall b, List.Mem b stFin.borrows ->
        Exists fun b0 => List.Mem b0 st2.borrows /\
          b.tag = b0.tag /\ b.loanId = b0.loanId /\
          (b.poisoned = none -> b0.poisoned = none) /\
          (b0.poisoned = none ->
            memNat b0.loanId (unionNat (liveLoans cfg abs.originLoans livePat) escLoans) = true ->
            b.poisoned = none)) /\
      (forall x b, x < cfg.locals.length -> List.Mem b stFin.borrows ->
        memNat b.tag (getMapSet stFin.localBorrows x) = true ->
        memNat x liveAfter = true -> memNat x livePat = false ->
        memNat b.tag srcTags = true /\
        (Exists fun o => List.Mem o (localAt cfg x).origins /\ memNat b.loanId (getMapSet stPost.originLoans o) = true)) := by
  induction binds generalizing absCur stCur valStep with
  | nil =>
    refine Exists.intro stCur (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro hPCur (And.intro ?_ ?_))))))))))
    . intro b hb
      let .intro b0 hb0 := hBorrowMap b hb
      exact Exists.intro b0 (And.intro hb0.1 (And.intro hb0.2.1 (And.intro hb0.2.2.1 (And.intro hb0.2.2.2.2.2.2.2.1 hb0.2.2.2.2.2.2.2.2))))
    . intro x b hx hb htb hlvA hNotP
      exact hDone x b hx hb htb hlvA hNotP (fun hc => by cases hc)
  | cons b0 bs ih =>
    let .intro hb0Lt hbsLt := (wdAnd_true _ _).mp hBindsLt
    let .intro hb0Disj hbsDisj := (wdAnd_true _ _).mp hDisj
    have hb0NotPat : memNat b0 livePat = false := (wdNot_true _).mp hb0Disj
    simp only [checkBindsWrite] at hBindsChk
    cases hAcc : checkAccessWith cfg abs livePat escLoans none .write (mkLocalPlace b0) with
    | error _ => rw [hAcc] at hBindsChk; cases hBindsChk
    | ok u =>
      cases u; rw [hAcc] at hBindsChk
      let st1 := { stCur with borrows := poisonBorrows stCur.borrows none .write (evalPlace stCur.cellVal (mkLocalPlace b0)) }
      have hMap1 : forall b, List.Mem b st1.borrows ->
          Exists fun bo => List.Mem bo st2.borrows /\
            b.tag = bo.tag /\ b.loanId = bo.loanId /\ b.origin = bo.origin /\
            b.place = bo.place /\ b.kind = bo.kind /\ b.isActive = bo.isActive /\
            (b.poisoned = none -> bo.poisoned = none) /\
            (bo.poisoned = none ->
              memNat bo.loanId (unionNat (liveLoans cfg abs.originLoans livePat) escLoans) = true ->
              b.poisoned = none) := by
        intro b hb
        let .intro bc hbc := (wdMap_mem _ _ _).mp hb
        have hF := poisonBorrowOne_fields none .write (evalPlace stCur.cellVal (mkLocalPlace b0)) bc
        let .intro bo hbo := hBorrowMap bc hbc.1
        have hBC := hPCur.2.2.2.2.2.2.2.1 bc hbc.1
        rw [<- hbc.2]
        refine Exists.intro bo (And.intro hbo.1 (And.intro (Eq.trans hF.1 hbo.2.1)
          (And.intro (Eq.trans hF.2.1 hbo.2.2.1) (And.intro (Eq.trans hF.2.2.1 hbo.2.2.2.1)
            (And.intro (Eq.trans hF.2.2.2.1 hbo.2.2.2.2.1) (And.intro (Eq.trans hF.2.2.2.2.1 hbo.2.2.2.2.2.1)
              (And.intro (Eq.trans hF.2.2.2.2.2.1 hbo.2.2.2.2.2.2.1)
                (And.intro (fun hnp => hbo.2.2.2.2.2.2.2.1 (hF.2.2.2.2.2.2 hnp)) (fun hboNp hIn => ?_)))))))))
        have hbcNp := hbo.2.2.2.2.2.2.2.2 hboNp hIn
        rw [<- hbo.2.2.1] at hIn
        exact poisonBorrowOne_preserves cfg abs none .write (mkLocalPlace b0) stCur.cellVal _ bc hAcc hbcNp
          hBC.2.2.2.1 hBC.2.2.2.2.2.1
          (fun ha => by rw [<- hActEq.1]; exact (hBC.2.2.2.2.2.2 hbcNp).1 ha)
          (fun hr => by rw [<- hActEq.2]; exact (hBC.2.2.2.2.2.2 hbcNp).2 hr) hIn
      have hP1 : PointRel cfg absCur livePat st1 := by
        refine And.intro hPCur.1 (And.intro hPCur.2.1 (And.intro hPCur.2.2.1
          (And.intro hPCur.2.2.2.1 (And.intro hPCur.2.2.2.2.1 (And.intro hPCur.2.2.2.2.2.1
            (And.intro hPCur.2.2.2.2.2.2.1 (And.intro ?_ (And.intro ?_ (And.intro ?_
              (And.intro ?_ hPCur.2.2.2.2.2.2.2.2.2.2.2))))))))))
        . intro b hb
          let .intro bc hbc := (wdMap_mem _ _ _).mp hb
          have hF := poisonBorrowOne_fields none .write (evalPlace stCur.cellVal (mkLocalPlace b0)) bc
          have hBC := hPCur.2.2.2.2.2.2.2.1 bc hbc.1
          rw [<- hbc.2, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1]
          exact And.intro hBC.1 (And.intro hBC.2.1 (And.intro hBC.2.2.1 (And.intro hBC.2.2.2.1
            (And.intro hBC.2.2.2.2.1 (And.intro hBC.2.2.2.2.2.1 (fun hnp => hBC.2.2.2.2.2.2 (hF.2.2.2.2.2.2 hnp)))))))
        . intro x b hx hb ht
          let .intro bc hbc := (wdMap_mem _ _ _).mp hb
          have hF := poisonBorrowOne_fields none .write (evalPlace stCur.cellVal (mkLocalPlace b0)) bc
          rw [<- hbc.2, hF.1] at ht
          have hL := hPCur.2.2.2.2.2.2.2.2.1 x bc hx hbc.1 ht
          let .intro o ho := hL.1
          refine And.intro (Exists.intro o (And.intro ho.1 (by rw [<- hbc.2, hF.2.1]; exact ho.2))) (fun hlv => ?_)
          let .intro bo hbo := hMap1 b hb
          have hTag0 : memNat bo.tag (getMapSet stCur.localBorrows x) = true := by
            rw [<- hbo.2.1, <- hbc.2, hF.1]; exact ht
          let .intro hOrig0 hNp0 := hOldLive x bo hx hbo.1 hlv hTag0
          let .intro o0 ho0 := hOrig0
          have hInLL : memNat bo.loanId (unionNat (liveLoans cfg abs.originLoans livePat) escLoans) = true :=
            (memNat_unionNat _ _ _).mpr (Or.inl ((memNat_liveLoans _ _ _ _).mpr
              (Exists.intro o0 (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inr (Exists.intro x (And.intro hlv ho0.1)))) ho0.2))))
          exact hbo.2.2.2.2.2.2.2.2 hNp0 hInLL
        . intro b hb ht
          let .intro bc hbc := (wdMap_mem _ _ _).mp hb
          have hF := poisonBorrowOne_fields none .write (evalPlace stCur.cellVal (mkLocalPlace b0)) bc
          rw [<- hbc.2, hF.1] at ht
          have hE := hPCur.2.2.2.2.2.2.2.2.2.1 bc hbc.1 ht
          let .intro u hu := hE.1
          refine And.intro (Exists.intro u (And.intro hu.1 (And.intro hu.2.1 (by rw [<- hbc.2, hF.2.1]; exact hu.2.2)))) ?_
          let .intro bo hbo := hMap1 b hb
          have hTag0 : memNat bo.tag stCur.escapedTags = true := by rw [<- hbo.2.1, <- hbc.2, hF.1]; exact ht
          let .intro hOrig0 hNp0 := hOldEsc bo hbo.1 hTag0
          let .intro u0 hu0 := hOrig0
          have hInLL : memNat bo.loanId (unionNat (liveLoans cfg abs.originLoans livePat) escLoans) = true :=
            (memNat_unionNat _ _ _).mpr (Or.inl ((memNat_liveLoans _ _ _ _).mpr
              (Exists.intro u0 (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inl (And.intro hu0.1 hu0.2.1))) hu0.2.2))))
          exact hbo.2.2.2.2.2.2.2.2 hNp0 hInLL
        . intro l0 t0 b htp hb htag
          let .intro bc hbc := (wdMap_mem _ _ _).mp hb
          have hF := poisonBorrowOne_fields none .write (evalPlace stCur.cellVal (mkLocalPlace b0)) bc
          rw [<- hbc.2, hF.1] at htag
          rw [<- hbc.2, hF.2.1]
          exact hPCur.2.2.2.2.2.2.2.2.2.2.1 l0 t0 bc htp hbc.1 htag
      have hEsc1 : checkEscapedUnpoisoned st1 = none := pointRel_checkEscapedUnpoisoned hP1
      let st2b := markConcreteLocalInit st1 b0
      let kept := filterTagsForLocal cfg st2b b0 srcTags
      let lb' := wdSet st2b.localBorrows b0 kept
      let cv' := fun l => match wdEqNat l b0 with | true => st2b.oracle valStep | false => st2b.cellVal l
      let stNext := { st2b with localBorrows := lb', cellVal := cv' }
      let absNext := markLocalInit absCur b0
      have hP2b : PointRel cfg absNext livePat st2b := pointRel_markLocalInit hP1 b0
      have hPNext : PointRel cfg absNext livePat stNext := by
        refine And.intro (by dsimp only [stNext, lb']; rw [wdSet_length]; exact hP2b.1)
          (And.intro hP2b.2.1 (And.intro hP2b.2.2.1 (And.intro hP2b.2.2.2.1
            (And.intro hP2b.2.2.2.2.1 (And.intro hP2b.2.2.2.2.2.1 (And.intro hP2b.2.2.2.2.2.2.1
              (And.intro hP2b.2.2.2.2.2.2.2.1 (And.intro ?_ (And.intro hP2b.2.2.2.2.2.2.2.2.2.1
                (And.intro hP2b.2.2.2.2.2.2.2.2.2.2.1 (And.intro ?_ hP2b.2.2.2.2.2.2.2.2.2.2.2.2)))))))))))
        . intro x b hx hb htb
          cases hEqX : wdEqNat b0 x with
          | false =>
            have hne : Not (b0 = x) := fun h0 => by rw [h0, wdEqNat_refl] at hEqX; cases hEqX
            have hGetEq : getMapSet lb' x = getMapSet st2b.localBorrows x := by
              dsimp only [lb', getMapSet]; exact wdGetD_wdSet_ne _ _ _ _ _ hne
            rw [hGetEq] at htb
            exact hP2b.2.2.2.2.2.2.2.2.1 x b hx hb htb
          | true =>
            have hEq := (wdEqNat_true _ _).mp hEqX
            subst hEq
            have hGetEq : getMapSet lb' b0 = kept := by
              dsimp only [lb', getMapSet]; exact wdGetD_wdSet_eq st2b.localBorrows b0 kept [] (by rw [hP2b.1]; exact hx)
            rw [hGetEq] at htb
            let .intro _ hFit := filterTagsForLocal_mem htb
            let .intro o ho := hFit b hb rfl
            have hInAbs : memNat b.loanId (getMapSet absNext.originLoans o) = true :=
              subsetMap_get hP2b.2.2.2.2.2.1 o b.loanId ho.2
            exact And.intro (Exists.intro o (And.intro ho.1 hInAbs)) (fun hlv => by rw [hb0NotPat] at hlv; cases hlv)
        . intro x t hx ht
          cases hEqX : wdEqNat b0 x with
          | false =>
            have hne : Not (b0 = x) := fun h0 => by rw [h0, wdEqNat_refl] at hEqX; cases hEqX
            have hGetEq : getMapSet lb' x = getMapSet st2b.localBorrows x := by
              dsimp only [lb', getMapSet]; exact wdGetD_wdSet_ne _ _ _ _ _ hne
            rw [hGetEq] at ht
            exact hP2b.2.2.2.2.2.2.2.2.2.2.2.1 x t hx ht
          | true =>
            have hEq := (wdEqNat_true _ _).mp hEqX
            subst hEq
            have hGetEq : getMapSet lb' b0 = kept := by
              dsimp only [lb', getMapSet]; exact wdGetD_wdSet_eq st2b.localBorrows b0 kept [] (by rw [hP2b.1]; exact hx)
            rw [hGetEq] at ht
            exact hSrcBound t (filterTagsForLocal_mem ht).1
      have hOldLiveNext : forall x bo, x < cfg.locals.length -> List.Mem bo st2.borrows ->
          memNat x livePat = true -> memNat bo.tag (getMapSet stNext.localBorrows x) = true ->
          (Exists fun o => List.Mem o (localAt cfg x).origins /\ memNat bo.loanId (getMapSet abs.originLoans o) = true) /\
          bo.poisoned = none := by
        intro x bo hx hbo hlv ht
        have hne : Not (b0 = x) := fun h0 => by rw [h0, hlv] at hb0NotPat; cases hb0NotPat
        have hGetEq : getMapSet stNext.localBorrows x = getMapSet stCur.localBorrows x := by
          dsimp only [stNext, lb', st2b, markConcreteLocalInit, st1, getMapSet]
          exact wdGetD_wdSet_ne _ _ _ _ _ hne
        rw [hGetEq] at ht
        exact hOldLive x bo hx hbo hlv ht
      have hDoneNext : forall x b, x < cfg.locals.length -> List.Mem b stNext.borrows ->
          memNat b.tag (getMapSet stNext.localBorrows x) = true ->
          memNat x liveAfter = true -> memNat x livePat = false -> Not (List.Mem x bs) ->
          memNat b.tag srcTags = true /\
          (Exists fun o => List.Mem o (localAt cfg x).origins /\ memNat b.loanId (getMapSet stPost.originLoans o) = true) := by
        intro x b hx hb htb hlvA hNotP hNotInBs
        cases hEqX : wdEqNat b0 x with
        | true =>
          have hEq := (wdEqNat_true _ _).mp hEqX
          subst hEq
          have hGetEq : getMapSet stNext.localBorrows b0 = kept := by
            dsimp only [stNext, lb', getMapSet]
            exact wdGetD_wdSet_eq st2b.localBorrows b0 kept [] (by rw [hP2b.1]; exact hx)
          rw [hGetEq] at htb
          let .intro hInSrc hFit := filterTagsForLocal_mem htb
          let .intro o ho := hFit b hb rfl
          have hInPost : memNat b.loanId (getMapSet stPost.originLoans o) = true := by
            rw [<- hMapsEq.1]
            exact subsetMap_get hP2b.2.2.2.2.2.1 o b.loanId ho.2
          exact And.intro hInSrc (Exists.intro o (And.intro ho.1 hInPost))
        | false =>
          have hne : Not (b0 = x) := fun h0 => by rw [h0, wdEqNat_refl] at hEqX; cases hEqX
          have hGetEq : getMapSet stNext.localBorrows x = getMapSet stCur.localBorrows x := by
            dsimp only [stNext, lb', st2b, markConcreteLocalInit, st1, getMapSet]
            exact wdGetD_wdSet_ne _ _ _ _ _ hne
          rw [hGetEq] at htb
          let .intro bc hbc := (wdMap_mem _ _ _).mp hb
          have hF := poisonBorrowOne_fields none .write (evalPlace stCur.cellVal (mkLocalPlace b0)) bc
          rw [<- hbc.2, hF.1] at htb
          have hNotInCons : Not (List.Mem x (b0 :: bs)) := fun hm => by
            cases hm with
            | head _ => exact hne rfl
            | tail _ ht => exact hNotInBs ht
          let .intro hSrc hOrig := hDone x bc hx hbc.1 htb hlvA hNotP hNotInCons
          rw [<- hbc.2, hF.1, hF.2.1]
          exact And.intro hSrc hOrig
      let .intro stFin hFin := ih (absCur := absNext) (stCur := stNext) (valStep := valStep + 1)
        hbsLt hbsDisj hMapsEq hActEq hBindsChk hPNext hMap1 hOldLiveNext hOldEsc hSrcBound hDoneNext
      refine Exists.intro stFin (And.intro ?_ hFin.2)
      unfold stepBindsConcrete
      change (match checkEscapedUnpoisoned st1 with
        | some r => Except.error r
        | none => stepBindsConcrete cfg stNext srcTags (valStep + 1) bs) = .ok stFin
      rw [hEsc1]; exact hFin.1

theorem step_matchPattern_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {p : Place} {binds : List LocalId}
    {outs : List OutlivesEdge} {rd : Bool}
    (hValid : ValidAnalysis cfg ann)
    (hWfP : wfPlace cfg.locals.length p = true)
    (hBindsLt : wdAll (fun b => wdLtNat b cfg.locals.length) binds = true)
    (hP : PointRel cfg abs (liveStmtBefore cfg (.matchPattern p binds outs rd) liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter (.matchPattern p binds outs rd) = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st (.matchPattern p binds outs rd) = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hUnivEq := verifyUniv_eq_closure cfg ann hValid
  have hEqAbs := checkStmtAbs_eq_transfer cfg ann.univ abs abs' liveAfter (.matchPattern p binds outs rd) hChk
  let livePat := diffNat liveAfter (natSetOfList binds)
  let stPost := propagateEdgesAbs cfg abs outs
  let patSrc := match wdOr rd (placeDerefNonEmpty p) with
    | true => localOrigLoans cfg abs.originLoans p.localId
    | false => []
  let escLoans := interNat patSrc (liveLoans cfg stPost.originLoans liveAfter)
  have hSubPat : subsetNat livePat (liveStmtBefore cfg (.matchPattern p binds outs rd) liveAfter) = true :=
    (subsetNat_iff _ _).mpr fun x hx => (memNat_unionNat _ _ _).mpr (Or.inl hx)
  have hDisj : wdAll (fun b => wdNot (memNat b livePat)) binds = true := by
    refine (wdAll_iff _ _).mpr fun b hb => (wdNot_true _).mpr ?_
    cases hp : memNat b livePat with
    | false => rfl
    | true =>
      have hNotIn := ((memNat_diffNat _ _ _).mp hp).2
      rw [(memNat_natSetOfList _ _).mpr hb] at hNotIn; cases hNotIn
  change (match checkPlaceAux cfg abs livePat escLoans none true p with
    | .error e => Except.error e
    | .ok () =>
      let rdChk : Except CfgFailCode Unit := match (generalizing := false) rd with
        | false => Except.ok ()
        | true => match isDefInit abs p with
          | false => Except.error CfgFailCode.uninitRead
          | true => checkAccessWith cfg abs livePat escLoans none .read p
      match rdChk with
      | .error e => Except.error e
      | .ok () => match checkOriginGate cfg ann.univ stPost with
        | .error e => Except.error e
        | .ok () => match checkBindsWrite cfg abs livePat escLoans binds with
          | .error e => Except.error e
          | .ok () => Except.ok (wdFoldl (fun a b => markLocalInit a b) stPost binds)) = Except.ok abs' at hChk
  cases hAux : checkPlaceAux cfg abs livePat escLoans none true p with
  | error _ => rw [hAux] at hChk; cases hChk
  | ok u0 =>
    cases u0; simp only [hAux] at hChk
    have hInitAux := checkPlaceInitConcrete_of_abs cfg st abs livePat escLoans none true p hP.2.2.2.1 hP.2.2.2.2.1 hAux
    have hUnpAux : checkPlaceUnpoisonedConcrete st p = none := by
      refine pointRel_checkPlaceUnpoisoned hP p hWfP (fun idx hi => ?_) (fun hd => ?_)
      . simp only [liveStmtBefore]
        refine (memNat_unionNat _ _ _).mpr (Or.inr ?_)
        cases wdOr rd (placeDerefNonEmpty p)
        . exact (memNat_natSetOfList _ _).mpr hi
        . exact (memNat_insertNat _ _ _).mpr (Or.inr ((memNat_natSetOfList _ _).mpr hi))
      . simp only [liveStmtBefore]
        have hor : wdOr rd (placeDerefNonEmpty p) = true := (wdOr_true _ _).mpr (Or.inr hd)
        rw [hor]
        exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl)))
    have hRdPhase :
        (match (generalizing := false) rd with | false => true | true => concreteIsDefInit st p) = true /\
        (match (generalizing := false) rd with | false => none | true => checkLocalUnpoisoned st p.localId) = none /\
        (match (generalizing := false) rd with | false => Except.ok () | true => checkAccessWith cfg abs livePat escLoans none .read p) = .ok () /\
        checkOriginGate cfg ann.univ stPost = .ok () /\
        checkBindsWrite cfg abs livePat escLoans binds = .ok () := by
      cases rd with
      | false =>
        simp only [] at hChk
        cases hG : checkOriginGate cfg ann.univ stPost with
        | error _ => rw [hG] at hChk; cases hChk
        | ok u1 =>
          cases u1; simp only [hG] at hChk
          cases hBW : checkBindsWrite cfg abs livePat escLoans binds with
          | error _ => simp only [hBW] at hChk; cases hChk
          | ok u2 => cases u2; exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))
      | true =>
        simp only [] at hChk
        cases hDef : isDefInit abs p with
        | false => simp only [hDef] at hChk; cases hChk
        | true =>
          simp only [hDef] at hChk
          cases hAccR : checkAccessWith cfg abs livePat escLoans none .read p with
          | error _ => simp only [hAccR] at hChk; cases hChk
          | ok u1 =>
            cases u1; simp only [hAccR] at hChk
            cases hG : checkOriginGate cfg ann.univ stPost with
            | error _ => simp only [hG] at hChk; cases hChk
            | ok u2 =>
              cases u2; simp only [hG] at hChk
              cases hBW : checkBindsWrite cfg abs livePat escLoans binds with
              | error _ => simp only [hBW] at hChk; cases hChk
              | ok u3 =>
                cases u3
                have hInitP := concreteIsDefInit_of_abs st abs p hP.2.2.2.1 hP.2.2.2.2.1 hDef
                have hUnpP : checkLocalUnpoisoned st p.localId = none :=
                  pointRel_checkLocalUnpoisoned hP p.localId (wfPlace_local_lt cfg.locals.length p hWfP)
                    (by simp only [liveStmtBefore, wdOr]; exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl))))
                exact And.intro hInitP (And.intro hUnpP (And.intro rfl (And.intro rfl rfl)))
    let .intro hRdInit hR1 := hRdPhase
    let .intro hRdUnp hR2 := hR1
    let .intro hRdAcc hR3 := hR2
    let .intro hGate hBindsChk := hR3
    let srcTags := match wdOr rd (placeDerefNonEmpty p) with
      | true => getMapSet st.localBorrows p.localId
      | false => []
    let st1 := poisonPlaceAuxConcrete st none p
    let .intro hP1 hMap1 := pointRel_poisonPlaceAux hP hAux hSubPat
    let st2 := match rd with
      | false => st1
      | true => { st1 with borrows := poisonBorrows st1.borrows none .read (evalPlace st1.cellVal p) }
    have hP2AndMap :
        PointRel cfg abs livePat st2 /\
        (forall b, List.Mem b st2.borrows -> memNat b.tag srcTags = true ->
          memNat b.loanId patSrc = true /\ (memNat b.loanId escLoans = true -> b.poisoned = none)) := by
      have hSrcSt : forall b0, List.Mem b0 st.borrows -> memNat b0.tag srcTags = true ->
          memNat b0.loanId patSrc = true /\ b0.poisoned = none := by
        intro b0 hb0 htb0
        cases hOr : wdOr rd (placeDerefNonEmpty p) with
        | false => dsimp only [srcTags] at htb0; rw [hOr] at htb0; cases htb0
        | true =>
          dsimp only [srcTags] at htb0; rw [hOr] at htb0
          have hL0 := hP.2.2.2.2.2.2.2.2.1 p.localId b0 (wfPlace_local_lt cfg.locals.length p hWfP) hb0 htb0
          have hInPat : memNat b0.loanId patSrc = true := by
            dsimp only [patSrc]; rw [hOr]
            exact (memNat_localOrigLoans cfg abs.originLoans p.localId b0.loanId).mpr hL0.1
          have hLiveP : memNat p.localId (liveStmtBefore cfg (.matchPattern p binds outs rd) liveAfter) = true := by
            simp only [liveStmtBefore]; rw [hOr]
            exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_insertNat _ _ _).mpr (Or.inl rfl)))
          exact And.intro hInPat (hL0.2 hLiveP)
      cases hRd : rd with
      | false =>
        dsimp only [st2]; rw [hRd]
        refine And.intro hP1 (fun b1 hb1 htb1 => ?_)
        let .intro b0 hb0 := hMap1 b1 hb1
        let .intro hInP hNp0 := hSrcSt b0 hb0.1 (by rw [<- hb0.2.1]; exact htb1)
        refine And.intro (by rw [hb0.2.2.1]; exact hInP) (fun hEsc => hb0.2.2.2.2 hNp0 (by rw [<- hb0.2.2.1]; exact hEsc))
      | true =>
        rw [hRd] at hRdAcc
        let .intro hP2 hMap2 := pointRel_poisonBorrows hP1 hRdAcc (subsetNat_refl _)
        dsimp only [st2]; rw [hRd]
        refine And.intro hP2 (fun b2 hb2 htb2 => ?_)
        let .intro b1 hb1 := hMap2 b2 hb2
        let .intro b0 hb0 := hMap1 b1 hb1.1
        let .intro hInP hNp0 := hSrcSt b0 hb0.1 (by rw [<- hb0.2.1, <- hb1.2.1]; exact htb2)
        refine And.intro (by rw [hb1.2.2.1, hb0.2.2.1]; exact hInP) (fun hEsc => ?_)
        have hEsc0 : memNat b0.loanId escLoans = true := by rw [<- hb0.2.2.1, <- hb1.2.2.1]; exact hEsc
        exact hb1.2.2.2.2 (hb0.2.2.2.2 hNp0 hEsc0) (by rw [<- hb1.2.2.1]; exact hEsc)
    let .intro hP2 hSrc2 := hP2AndMap
    let st3 := propagateConcreteEdges cfg st2 outs
    have hP3 : PointRel cfg stPost livePat st3 := pointRel_propagateEdges hP2 outs
    have hGate3 : checkConcreteOriginGate cfg st3 = true :=
      checkConcreteOriginGate_of_abs cfg ann st3 stPost hUnivEq hP3.2.2.2.2.2.1 hP3.2.2.2.2.2.2.1 hGate
    have hSrcBound : forall t, memNat t srcTags = true -> t < st3.nextTag := by
      intro t ht
      cases hOr : wdOr rd (placeDerefNonEmpty p) with
      | false => dsimp only [srcTags] at ht; rw [hOr] at ht; cases ht
      | true =>
        dsimp only [srcTags] at ht; rw [hOr] at ht
        have hEqNt : st3.nextTag = st.nextTag := by dsimp only [st3, propagateConcreteEdges, st2]; cases rd <;> rfl
        rw [hEqNt]
        exact hP.2.2.2.2.2.2.2.2.2.2.2.1 p.localId t (wfPlace_local_lt cfg.locals.length p hWfP) ht
    have hInitDone : forall x b, x < cfg.locals.length -> List.Mem b st3.borrows ->
        memNat b.tag (getMapSet st3.localBorrows x) = true ->
        memNat x liveAfter = true -> memNat x livePat = false -> Not (List.Mem x binds) ->
        memNat b.tag srcTags = true /\
        (Exists fun o => List.Mem o (localAt cfg x).origins /\ memNat b.loanId (getMapSet stPost.originLoans o) = true) := by
      intro x _ _ _ _ hlvA hNotP hNotInB
      exfalso
      have hInPat : memNat x livePat = true := by
        refine (memNat_diffNat _ _ _).mpr (And.intro hlvA ?_)
        cases hm : memNat x (natSetOfList binds) with
        | false => rfl
        | true => exfalso; exact hNotInB ((memNat_natSetOfList _ _).mp hm)
      rw [hInPat] at hNotP; cases hNotP
    have hInitMap : forall b, List.Mem b st3.borrows ->
        Exists fun b0 => List.Mem b0 st2.borrows /\
          b.tag = b0.tag /\ b.loanId = b0.loanId /\ b.origin = b0.origin /\
          b.place = b0.place /\ b.kind = b0.kind /\ b.isActive = b0.isActive /\
          (b.poisoned = none -> b0.poisoned = none) /\
          (b0.poisoned = none ->
            memNat b0.loanId (unionNat (liveLoans cfg abs.originLoans livePat) escLoans) = true ->
            b.poisoned = none) := by
      intro b hb
      exact Exists.intro b (And.intro hb (And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro rfl (And.intro rfl (And.intro rfl (And.intro (fun h => h) (fun h _ => h)))))))))
    have hInitOldLive : forall x b0, x < cfg.locals.length -> List.Mem b0 st2.borrows ->
        memNat x livePat = true -> memNat b0.tag (getMapSet st3.localBorrows x) = true ->
        (Exists fun o => List.Mem o (localAt cfg x).origins /\ memNat b0.loanId (getMapSet abs.originLoans o) = true) /\
        b0.poisoned = none := by
      intro x b0 hx hb0 hlv htb0
      have hL2 := hP2.2.2.2.2.2.2.2.2.1 x b0 hx hb0 htb0
      exact And.intro hL2.1 (hL2.2 hlv)
    have hInitOldEsc : forall b0, List.Mem b0 st2.borrows -> memNat b0.tag st3.escapedTags = true ->
        (Exists fun u => u < cfg.origins.length /\ isNonLocalOrigin cfg u = true /\
          memNat b0.loanId (getMapSet abs.originLoans u) = true) /\
        b0.poisoned = none := by
      intro b0 hb0 hte0
      exact hP2.2.2.2.2.2.2.2.2.2.1 b0 hb0 hte0
    let .intro st4 hBindsFin := stepBindsConcrete_sound (abs := abs) (stPost := stPost) (absCur := stPost) (valStep := st.stepCount)
      hBindsLt hDisj (And.intro rfl rfl) (And.intro rfl rfl)
      hBindsChk hP3 hInitMap hInitOldLive hInitOldEsc hSrcBound hInitDone
    let .intro hStepBinds hBF1 := hBindsFin
    let .intro hHalt4 hBF2 := hBF1
    let .intro hBb4 hBF3 := hBF2
    let .intro hIdx4 hBF4 := hBF3
    let .intro hOL4 hBF5 := hBF4
    let .intro hOR4 hBF6 := hBF5
    let .intro hEsc4Eq hBF7 := hBF6
    let .intro hNt4Eq hBF8 := hBF7
    let .intro hP4 hBF9 := hBF8
    let .intro hMap4 hDone4 := hBF9
    let absFin := wdFoldl (fun a b => markLocalInit a b) stPost binds
    have hAbsFinMaps : absFin.originLoans = stPost.originLoans := by
      have hAux : forall (bs : List LocalId) (a : AbsState),
          (wdFoldl (fun acc b => markLocalInit acc b) a bs).originLoans = a.originLoans := by
        intro bs; induction bs with
        | nil => intro _; rfl
        | cons _ rs ih => intro a; exact ih (markLocalInit a _)
      exact hAux binds stPost
    let st5 := addEscapedFromTags cfg st4 srcTags
    have hP5 : PointRel cfg absFin liveAfter st5 := by
      refine And.intro hP4.1 (And.intro hP4.2.1 (And.intro hP4.2.2.1
        (And.intro hP4.2.2.2.1 (And.intro hP4.2.2.2.2.1 (And.intro hP4.2.2.2.2.2.1
          (And.intro hP4.2.2.2.2.2.2.1 (And.intro hP4.2.2.2.2.2.2.2.1
            (And.intro ?_ (And.intro ?_ (And.intro hP4.2.2.2.2.2.2.2.2.2.2.1
              (And.intro hP4.2.2.2.2.2.2.2.2.2.2.2.1 (And.intro ?_ hP4.2.2.2.2.2.2.2.2.2.2.2.2.2))))))))))))
      . intro x b hx hb htb
        have hL4 := hP4.2.2.2.2.2.2.2.2.1 x b hx hb htb
        refine And.intro hL4.1 (fun hlvA => ?_)
        cases hPat : memNat x livePat with
        | true => exact hL4.2 hPat
        | false =>
          let .intro hInSrc hOrig := hDone4 x b hx hb htb hlvA hPat
          let .intro o ho := hOrig
          let .intro b0 hb0 := hMap4 b hb
          have hTag0 : memNat b0.tag srcTags = true := by rw [<- hb0.2.1]; exact hInSrc
          let .intro hInPatSrc hNp0 := hSrc2 b0 hb0.1 hTag0
          have hInLL : memNat b0.loanId (liveLoans cfg stPost.originLoans liveAfter) = true := by
            rw [<- hb0.2.2.1]
            exact (memNat_liveLoans _ _ _ _).mpr (Exists.intro o
              (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inr (Exists.intro x (And.intro hlvA ho.1)))) ho.2))
          have hEsc0 : memNat b0.loanId escLoans = true := (memNat_interNat _ _ _).mpr (And.intro hInPatSrc hInLL)
          exact hb0.2.2.2.2 (hNp0 hEsc0) ((memNat_unionNat _ _ _).mpr (Or.inr hEsc0))
      . intro b hb hte
        cases addEscapedFromTags_mem hte with
        | inl hOld => exact hP4.2.2.2.2.2.2.2.2.2.1 b hb hOld
        | inr hNew =>
          let .intro u hu := hNew.2 b hb rfl
          have hInAbs : memNat b.loanId (getMapSet absFin.originLoans u) = true :=
            subsetMap_get hP4.2.2.2.2.2.1 u b.loanId hu.2.2
          refine And.intro (Exists.intro u (And.intro hu.1 (And.intro hu.2.1 hInAbs))) ?_
          let .intro b0 hb0 := hMap4 b hb
          have hTag0 : memNat b0.tag srcTags = true := by rw [<- hb0.2.1]; exact hNew.1
          let .intro hInPatSrc hNp0 := hSrc2 b0 hb0.1 hTag0
          have hInPost : memNat b0.loanId (getMapSet stPost.originLoans u) = true := by
            rw [<- hb0.2.2.1, <- hAbsFinMaps]; exact hInAbs
          have hInLL : memNat b0.loanId (liveLoans cfg stPost.originLoans liveAfter) = true :=
            (memNat_liveLoans _ _ _ _).mpr (Exists.intro u
              (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inl (And.intro hu.1 hu.2.1))) hInPost))
          have hEsc0 : memNat b0.loanId escLoans = true := (memNat_interNat _ _ _).mpr (And.intro hInPatSrc hInLL)
          exact hb0.2.2.2.2 (hNp0 hEsc0) ((memNat_unionNat _ _ _).mpr (Or.inr hEsc0))
      . intro t ht
        cases addEscapedFromTags_mem ht with
        | inl hOld => exact hP4.2.2.2.2.2.2.2.2.2.2.2.2.1 t hOld
        | inr hNew => change t < st4.nextTag; rw [hNt4Eq]; exact hSrcBound t hNew.1
    have hEsc5 : checkEscapedUnpoisoned st5 = none := pointRel_checkEscapedUnpoisoned hP5
    have hStep : stepStmtConcrete cfg st (.matchPattern p binds outs rd) = .ok st5 := by
      unfold stepStmtConcrete
      dsimp only []
      change (match checkPlaceInitConcrete st p with
        | false => Except.error StuckReason.uninitDeref
        | true => match checkPlaceUnpoisonedConcrete st p with
          | some r => Except.error r
          | none => match (match (generalizing := false) rd with | false => true | true => concreteIsDefInit st p) with
            | false => Except.error StuckReason.uninitDeref
            | true => match (match (generalizing := false) rd with | false => none | true => checkLocalUnpoisoned st p.localId) with
              | some r => Except.error r
              | none => match checkConcreteOriginGate cfg st3 with
                | false => Except.error StuckReason.danglingOrigin
                | true => match stepBindsConcrete cfg st3 srcTags st.stepCount binds with
                  | .error r => Except.error r
                  | .ok st4x =>
                    let st5x := addEscapedFromTags cfg st4x srcTags
                    match checkEscapedUnpoisoned st5x with | some r => Except.error r | none => Except.ok st5x) = Except.ok st5
      rw [hInitAux, hUnpAux, hRdInit, hRdUnp, hGate3, hStepBinds]
      change (match checkEscapedUnpoisoned st5 with | some r => Except.error r | none => Except.ok st5) = Except.ok st5
      rw [hEsc5]
    have hHalt5 : st5.halted = st.halted := by
      dsimp only [st5, addEscapedFromTags]; rw [hHalt4]; dsimp only [st3, propagateConcreteEdges, st2]; cases rd <;> rfl
    have hBb5 : st5.bb = st.bb := by
      dsimp only [st5, addEscapedFromTags]; rw [hBb4]; dsimp only [st3, propagateConcreteEdges, st2]; cases rd <;> rfl
    have hIdx5 : st5.stmtIdx = st.stmtIdx := by
      dsimp only [st5, addEscapedFromTags]; rw [hIdx4]; dsimp only [st3, propagateConcreteEdges, st2]; cases rd <;> rfl
    refine Exists.intro st5 (And.intro hStep (And.intro hHalt5 (And.intro hBb5 (And.intro hIdx5 ?_))))
    rw [hEqAbs]; exact hP5

end MiniRustTy.WallD

