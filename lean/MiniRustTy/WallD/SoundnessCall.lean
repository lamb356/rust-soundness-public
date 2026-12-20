/-
  MiniRustTy.WallD.SoundnessCall
  Statement soundness for `call`, unified `stepStmtConcrete_sound` (all 10
  statements), and `stepTermConcrete_sound` (all 3 terminators).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.SoundnessBorrow
import MiniRustTy.WallD.SoundnessMatch

namespace MiniRustTy.WallD

/- Statement 10: `call` -/

theorem stepCallArgsConcrete_sound {cfg : CfgProg} {abs absCur absEnd : AbsState}
    {baseLive escLoans allArgsLoans : NatSet} {stCur : CfgState} {accTags : NatSet}
    {args : List Place} {moves : List Bool}
    (hLen : args.length = moves.length)
    (hWfArgs : wdAll (wfPlace cfg.locals.length) args = true)
    (hSubAll : forall a, List.Mem a args ->
      forall l, memNat l (localOrigLoans cfg abs.originLoans a.localId) = true ->
        memNat l allArgsLoans = true)
    (hMapsEq : absCur.originLoans = abs.originLoans /\ absCur.originReach = abs.originReach)
    (hChk : checkCallArgs cfg absCur baseLive escLoans args moves = .ok absEnd)
    (hPCur : PointRel cfg absCur (unionNat baseLive (argsLocals args)) stCur)
    (hAccBound : forall t, memNat t accTags = true -> t < stCur.nextTag)
    (hAccProp : forall b, List.Mem b stCur.borrows -> memNat b.tag accTags = true ->
      memNat b.loanId allArgsLoans = true /\ (memNat b.loanId escLoans = true -> b.poisoned = none)) :
    Exists fun stFin => Exists fun argTags =>
      stepCallArgsConcrete stCur accTags args moves = .ok (stFin, argTags) /\
      stFin.halted = stCur.halted /\ stFin.bb = stCur.bb /\ stFin.stmtIdx = stCur.stmtIdx /\
      stFin.nextTag = stCur.nextTag /\
      absEnd.originLoans = abs.originLoans /\ absEnd.originReach = abs.originReach /\
      PointRel cfg absEnd baseLive stFin /\
      (forall t, memNat t argTags = true -> t < stFin.nextTag) /\
      (forall b, List.Mem b stFin.borrows -> memNat b.tag argTags = true ->
        memNat b.loanId allArgsLoans = true /\ (memNat b.loanId escLoans = true -> b.poisoned = none)) := by
  induction args generalizing absCur stCur accTags moves with
  | nil =>
    cases moves with
    | nil =>
      cases hChk
      have hSubBase : subsetNat baseLive (unionNat baseLive (argsLocals [])) = true :=
        (subsetNat_iff _ _).mpr fun x hx => (memNat_unionNat _ _ _).mpr (Or.inl hx)
      exact Exists.intro stCur (Exists.intro accTags
        (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
          (And.intro hMapsEq.1 (And.intro hMapsEq.2
            (And.intro (pointRel_absLe_mono hPCur (absLe_refl absEnd) hSubBase)
              (And.intro hAccBound hAccProp))))))))))
    | cons _ _ => cases hLen
  | cons a ra ih =>
    cases moves with
    | nil => cases hLen
    | cons m rm =>
      have hLen' : ra.length = rm.length := Nat.succ.inj hLen
      let .intro hWfA hWfRa := (wdAnd_true _ _).mp hWfArgs
      have hSubRa : forall x, List.Mem x ra ->
          forall l, memNat l (localOrigLoans cfg abs.originLoans x.localId) = true ->
            memNat l allArgsLoans = true :=
        fun x hx => hSubAll x (List.Mem.tail _ hx)
      let liveI := unionNat baseLive (argsLocals ra)
      have hSubLiveI : subsetNat liveI (unionNat baseLive (argsLocals (a :: ra))) = true := by
        refine (subsetNat_iff _ _).mpr fun x hx => ?_
        cases (memNat_unionNat _ _ _).mp hx with
        | inl hb => exact (memNat_unionNat _ _ _).mpr (Or.inl hb)
        | inr hr =>
          let .intro a0 ha0 := (memNat_argsLocals ra x).mp hr
          exact (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_argsLocals (a :: ra) x).mpr
            (Exists.intro a0 (And.intro (List.Mem.tail _ ha0.1) ha0.2))))
      have hALive : memNat a.localId (unionNat baseLive (argsLocals (a :: ra))) = true :=
        (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_argsLocals (a :: ra) a.localId).mpr
          (Exists.intro a (And.intro (List.Mem.head _) (Or.inl rfl)))))
      have hIdxLive : forall idx, List.Mem idx (indexReads a) ->
          memNat idx (unionNat baseLive (argsLocals (a :: ra))) = true := fun idx hi =>
        (memNat_unionNat _ _ _).mpr (Or.inr ((memNat_argsLocals (a :: ra) idx).mpr
          (Exists.intro a (And.intro (List.Mem.head _) (Or.inr hi)))))
      simp only [checkCallArgs] at hChk
      cases hAux : checkPlaceAux cfg absCur liveI escLoans none true a with
      | error _ => rw [hAux] at hChk; cases hChk
      | ok u0 =>
        cases u0; rw [hAux] at hChk
        cases hDef : isDefInit absCur a with
        | false => rw [hDef] at hChk; cases hChk
        | true =>
          rw [hDef] at hChk
          have hInitAux := checkPlaceInitConcrete_of_abs cfg stCur absCur liveI escLoans none true a hPCur.2.2.2.1 hPCur.2.2.2.2.1 hAux
          have hInitA := concreteIsDefInit_of_abs stCur absCur a hPCur.2.2.2.1 hPCur.2.2.2.2.1 hDef
          have hUnpAux : checkPlaceUnpoisonedConcrete stCur a = none :=
            pointRel_checkPlaceUnpoisoned hPCur a hWfA hIdxLive (fun _ => hALive)
          have hUnpLoc : checkLocalUnpoisoned stCur a.localId = none :=
            pointRel_checkLocalUnpoisoned hPCur a.localId (wfPlace_local_lt cfg.locals.length a hWfA) hALive
          let acc' := unionNat accTags (getMapSet stCur.localBorrows a.localId)
          let st1 := poisonPlaceAuxConcrete stCur none a
          let .intro hP1 hMap1 := pointRel_poisonPlaceAux hPCur hAux hSubLiveI
          have hAcc'Bound : forall t, memNat t acc' = true -> t < stCur.nextTag := by
            intro t ht
            cases (memNat_unionNat _ _ _).mp ht with
            | inl h1 => exact hAccBound t h1
            | inr h2 => exact hPCur.2.2.2.2.2.2.2.2.2.2.2.1 a.localId t (wfPlace_local_lt cfg.locals.length a hWfA) h2
          have hAcc'Cur : forall b, List.Mem b stCur.borrows -> memNat b.tag acc' = true ->
              memNat b.loanId allArgsLoans = true /\ (memNat b.loanId escLoans = true -> b.poisoned = none) := by
            intro b hb htb
            cases (memNat_unionNat _ _ _).mp htb with
            | inl h1 => exact hAccProp b hb h1
            | inr h2 =>
              have hL := hPCur.2.2.2.2.2.2.2.2.1 a.localId b (wfPlace_local_lt cfg.locals.length a hWfA) hb h2
              have hInLoc : memNat b.loanId (localOrigLoans cfg abs.originLoans a.localId) = true := by
                rw [<- hMapsEq.1]
                exact (memNat_localOrigLoans cfg absCur.originLoans a.localId b.loanId).mpr hL.1
              exact And.intro (hSubAll a (List.Mem.head _) b.loanId hInLoc) (fun _ => hL.2 hALive)
          cases m with
          | true =>
            simp only [] at hChk
            cases hAccW : checkAccessWith cfg absCur liveI escLoans none .write a with
            | error _ => rw [hAccW] at hChk; cases hChk
            | ok u1 =>
              cases u1; rw [hAccW] at hChk; dsimp only [] at hChk
              let st2b := { st1 with borrows := poisonBorrows st1.borrows none .write (evalPlace st1.cellVal a) }
              let st2 := markConcreteUninit st2b a
              let absNext := markPlaceUninit absCur a
              let .intro hP2b hMap2 := pointRel_poisonBorrows hP1 hAccW (subsetNat_refl _)
              have hP2 : PointRel cfg absNext liveI st2 := pointRel_markUninit hP2b a
              have hEsc2 : checkEscapedUnpoisoned st2 = none := pointRel_checkEscapedUnpoisoned hP2
              have hAcc'2 : forall b, List.Mem b st2.borrows -> memNat b.tag acc' = true ->
                  memNat b.loanId allArgsLoans = true /\ (memNat b.loanId escLoans = true -> b.poisoned = none) := by
                intro b2 hb2 htb2
                let .intro b1 hb1 := hMap2 b2 hb2
                let .intro b0 hb0 := hMap1 b1 hb1.1
                let .intro hAll0 hNp0 := hAcc'Cur b0 hb0.1 (by rw [<- hb0.2.1, <- hb1.2.1]; exact htb2)
                refine And.intro (by rw [hb1.2.2.1, hb0.2.2.1]; exact hAll0) (fun hEsc => ?_)
                have hEsc0 : memNat b0.loanId escLoans = true := by rw [<- hb0.2.2.1, <- hb1.2.2.1]; exact hEsc
                exact hb1.2.2.2.2 (hb0.2.2.2.2 (hNp0 hEsc0) hEsc0) (by rw [<- hb1.2.2.1]; exact hEsc)
              let .intro stFin hF1 := ih (absCur := absNext) (stCur := st2) (accTags := acc')
                hLen' hWfRa hSubRa hMapsEq hChk hP2 hAcc'Bound hAcc'2
              let .intro argTags hF := hF1
              refine Exists.intro stFin (Exists.intro argTags (And.intro ?_ hF.2))
              unfold stepCallArgsConcrete
              dsimp only []
              change (match checkPlaceInitConcrete stCur a with
                | false => Except.error StuckReason.uninitDeref
                | true => match concreteIsDefInit stCur a with
                  | false => Except.error StuckReason.uninitDeref
                  | true => match checkPlaceUnpoisonedConcrete stCur a with
                    | some r => Except.error r
                    | none => match checkLocalUnpoisoned stCur a.localId with
                      | some r => Except.error r
                      | none => match checkEscapedUnpoisoned st2 with
                        | some r => Except.error r
                        | none => stepCallArgsConcrete st2 acc' ra rm) = Except.ok (stFin, argTags)
              simp only [hInitAux, hInitA, hUnpAux, hUnpLoc, hEsc2]
              exact hF.1
          | false =>
            simp only [] at hChk
            cases hAccR : checkAccessWith cfg absCur liveI escLoans none .read a with
            | error _ => rw [hAccR] at hChk; cases hChk
            | ok u1 =>
              cases u1; rw [hAccR] at hChk; dsimp only [] at hChk
              let st2 := { st1 with borrows := poisonBorrows st1.borrows none .read (evalPlace st1.cellVal a) }
              let .intro hP2 hMap2 := pointRel_poisonBorrows hP1 hAccR (subsetNat_refl _)
              have hEsc2 : checkEscapedUnpoisoned st2 = none := pointRel_checkEscapedUnpoisoned hP2
              have hAcc'2 : forall b, List.Mem b st2.borrows -> memNat b.tag acc' = true ->
                  memNat b.loanId allArgsLoans = true /\ (memNat b.loanId escLoans = true -> b.poisoned = none) := by
                intro b2 hb2 htb2
                let .intro b1 hb1 := hMap2 b2 hb2
                let .intro b0 hb0 := hMap1 b1 hb1.1
                let .intro hAll0 hNp0 := hAcc'Cur b0 hb0.1 (by rw [<- hb0.2.1, <- hb1.2.1]; exact htb2)
                refine And.intro (by rw [hb1.2.2.1, hb0.2.2.1]; exact hAll0) (fun hEsc => ?_)
                have hEsc0 : memNat b0.loanId escLoans = true := by rw [<- hb0.2.2.1, <- hb1.2.2.1]; exact hEsc
                exact hb1.2.2.2.2 (hb0.2.2.2.2 (hNp0 hEsc0) hEsc0) (by rw [<- hb1.2.2.1]; exact hEsc)
              let .intro stFin hF1 := ih (absCur := absCur) (stCur := st2) (accTags := acc')
                hLen' hWfRa hSubRa hMapsEq hChk hP2 hAcc'Bound hAcc'2
              let .intro argTags hF := hF1
              refine Exists.intro stFin (Exists.intro argTags (And.intro ?_ hF.2))
              unfold stepCallArgsConcrete
              dsimp only []
              change (match checkPlaceInitConcrete stCur a with
                | false => Except.error StuckReason.uninitDeref
                | true => match concreteIsDefInit stCur a with
                  | false => Except.error StuckReason.uninitDeref
                  | true => match checkPlaceUnpoisonedConcrete stCur a with
                    | some r => Except.error r
                    | none => match checkLocalUnpoisoned stCur a.localId with
                      | some r => Except.error r
                      | none => match checkEscapedUnpoisoned st2 with
                        | some r => Except.error r
                        | none => stepCallArgsConcrete st2 acc' ra rm) = Except.ok (stFin, argTags)
              simp only [hInitAux, hInitA, hUnpAux, hUnpLoc, hEsc2]
              exact hF.1

theorem step_call_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {ck : CalleeKind} {args : List Place}
    {moves : List Bool} {retLoc : LocalId} {subs : List OutlivesEdge}
    {caps : List OpaqueCapture} {hrtb : List OutlivesEdge}
    (hValid : ValidAnalysis cfg ann)
    (hLen : args.length = moves.length)
    (hWfArgs : wdAll (wfPlace cfg.locals.length) args = true)
    (hP : PointRel cfg abs (liveStmtBefore cfg (.call ck args moves retLoc subs caps hrtb) liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter (.call ck args moves retLoc subs caps hrtb) = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st (.call ck args moves retLoc subs caps hrtb) = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hUnivEq := verifyUniv_eq_closure cfg ann hValid
  have hEqAbs := checkStmtAbs_eq_transfer cfg ann.univ abs abs' liveAfter (.call ck args moves retLoc subs caps hrtb) hChk
  let baseLive := removeNat retLoc liveAfter
  let allEdges := callAllEdges subs caps hrtb
  let stPost := propagateEdgesAbs cfg abs allEdges
  let allArgsLoans := argsOrigLoans cfg abs.originLoans args
  let escLoans := interNat allArgsLoans (liveLoans cfg stPost.originLoans liveAfter)
  change (match checkCallArgs cfg abs baseLive escLoans args moves with
    | .error e => Except.error e
    | .ok st2 =>
      match checkAccessWith cfg st2 baseLive escLoans none .write (mkLocalPlace retLoc) with
      | .error e => Except.error e
      | .ok () =>
        let st3 := propagateEdgesAbs cfg (markLocalInit st2 retLoc) allEdges
        match checkOriginGate cfg ann.univ st3 with
        | .error e => Except.error e
        | .ok () => Except.ok st3) = Except.ok abs' at hChk
  cases hArgs : checkCallArgs cfg abs baseLive escLoans args moves with
  | error _ => rw [hArgs] at hChk; cases hChk
  | ok abs2 =>
    simp only [hArgs] at hChk
    cases hAccW : checkAccessWith cfg abs2 baseLive escLoans none .write (mkLocalPlace retLoc) with
    | error _ => simp only [hAccW] at hChk; cases hChk
    | ok u0 =>
      cases u0; simp only [hAccW] at hChk
      cases hGate : checkOriginGate cfg ann.univ (propagateEdgesAbs cfg (markLocalInit abs2 retLoc) allEdges) with
      | error _ => simp only [hGate] at hChk; cases hChk
      | ok u1 =>
        cases u1
        have hSubAll : forall a, List.Mem a args ->
            forall l, memNat l (localOrigLoans cfg abs.originLoans a.localId) = true ->
              memNat l allArgsLoans = true := fun a ha l hl =>
          (memNat_argsOrigLoans cfg abs.originLoans args l).mpr (Exists.intro a (And.intro ha hl))
        let .intro st1 hCA1 := stepCallArgsConcrete_sound (abs := abs) (absCur := abs) (accTags := []) (allArgsLoans := allArgsLoans)
          hLen hWfArgs hSubAll (And.intro rfl rfl) hArgs hP (fun _ ht => by cases ht) (fun _ _ ht => by cases ht)
        let .intro argTags hCA := hCA1
        let .intro hStepArgs hC1 := hCA
        let .intro hHalt1 hC2 := hC1
        let .intro hBb1 hC3 := hC2
        let .intro hIdx1 hC4 := hC3
        let .intro hNt1 hC5 := hC4
        let .intro hOL2 hC6 := hC5
        let .intro hOR2 hC7 := hC6
        let .intro hP1 hC8 := hC7
        let .intro hArgBound hArgProp := hC8
        let st2 := { st1 with borrows := poisonBorrows st1.borrows none .write (evalPlace st1.cellVal (mkLocalPlace retLoc)) }
        let .intro hP2 hMap2 := pointRel_poisonBorrows hP1 hAccW (subsetNat_refl _)
        let st3 := propagateConcreteEdges cfg (markConcreteLocalInit st2 retLoc) allEdges
        let abs3 := propagateEdgesAbs cfg (markLocalInit abs2 retLoc) allEdges
        have hP3 : PointRel cfg abs3 baseLive st3 := pointRel_propagateEdges (pointRel_markLocalInit hP2 retLoc) allEdges
        have hAbs3Post : abs3.originLoans = stPost.originLoans :=
          (propagateEdgesAbs_maps_eq cfg (markLocalInit abs2 retLoc) abs allEdges hOL2 hOR2).1
        have hGate3 : checkConcreteOriginGate cfg st3 = true :=
          checkConcreteOriginGate_of_abs cfg ann st3 abs3 hUnivEq hP3.2.2.2.2.2.1 hP3.2.2.2.2.2.2.1 hGate
        let kept := filterTagsForLocal cfg st3 retLoc argTags
        let lb' := wdSet st3.localBorrows retLoc kept
        let cv' := fun l => match wdEqNat l retLoc with | true => st3.oracle st.stepCount | false => st3.cellVal l
        let st4 := addEscapedFromTags cfg { st3 with localBorrows := lb', cellVal := cv' } argTags
        have hArgUnp3 : forall b, List.Mem b st3.borrows -> memNat b.tag argTags = true ->
            memNat b.loanId (liveLoans cfg stPost.originLoans liveAfter) = true -> b.poisoned = none := by
          intro b hb htb hll
          let .intro b1 hb1 := hMap2 b hb
          let .intro hAll1 hNp1 := hArgProp b1 hb1.1 (by rw [<- hb1.2.1]; exact htb)
          have hEsc1 : memNat b1.loanId escLoans = true :=
            (memNat_interNat _ _ _).mpr (And.intro hAll1 (by rw [<- hb1.2.2.1]; exact hll))
          exact hb1.2.2.2.2 (hNp1 hEsc1) hEsc1
        have hP4 : PointRel cfg abs3 liveAfter st4 := by
          refine And.intro (by dsimp only [st4, addEscapedFromTags, lb']; rw [wdSet_length]; exact hP3.1)
            (And.intro hP3.2.1 (And.intro hP3.2.2.1 (And.intro hP3.2.2.2.1
              (And.intro hP3.2.2.2.2.1 (And.intro hP3.2.2.2.2.2.1 (And.intro hP3.2.2.2.2.2.2.1
                (And.intro hP3.2.2.2.2.2.2.2.1 (And.intro ?_ (And.intro ?_
                  (And.intro hP3.2.2.2.2.2.2.2.2.2.2.1 (And.intro ?_ (And.intro ?_ hP3.2.2.2.2.2.2.2.2.2.2.2.2.2))))))))))))
          . intro x b hx hb htb
            change memNat b.tag (getMapSet lb' x) = true at htb
            cases hEqX : wdEqNat retLoc x with
            | false =>
              have hne : Not (retLoc = x) := fun h0 => by rw [h0, wdEqNat_refl] at hEqX; cases hEqX
              have hGetEq : getMapSet lb' x = getMapSet st3.localBorrows x := by
                dsimp only [lb', getMapSet]; exact wdGetD_wdSet_ne _ _ _ _ _ hne
              rw [hGetEq] at htb
              have hL3 := hP3.2.2.2.2.2.2.2.2.1 x b hx hb htb
              exact And.intro hL3.1 (fun hlv => hL3.2 ((memNat_removeNat _ _ _).mpr (And.intro (fun h => hne h.symm) hlv)))
            | true =>
              have hEq := (wdEqNat_true _ _).mp hEqX
              subst hEq
              have hGetEq : getMapSet lb' retLoc = kept := by
                dsimp only [lb', getMapSet]; exact wdGetD_wdSet_eq st3.localBorrows retLoc kept [] (by rw [hP3.1]; exact hx)
              rw [hGetEq] at htb
              let .intro hInArg hFit := filterTagsForLocal_mem htb
              let .intro o ho := hFit b hb rfl
              have hInAbs : memNat b.loanId (getMapSet abs3.originLoans o) = true :=
                subsetMap_get hP3.2.2.2.2.2.1 o b.loanId ho.2
              refine And.intro (Exists.intro o (And.intro ho.1 hInAbs)) (fun hlv => ?_)
              have hll : memNat b.loanId (liveLoans cfg stPost.originLoans liveAfter) = true := by
                rw [<- hAbs3Post]
                exact (memNat_liveLoans _ _ _ _).mpr (Exists.intro o
                  (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inr (Exists.intro retLoc (And.intro hlv ho.1)))) hInAbs))
              exact hArgUnp3 b hb hInArg hll
          . intro b hb hte
            cases addEscapedFromTags_mem hte with
            | inl hOld => exact hP3.2.2.2.2.2.2.2.2.2.1 b hb hOld
            | inr hNew =>
              let .intro u hu := hNew.2 b hb rfl
              have hInAbs : memNat b.loanId (getMapSet abs3.originLoans u) = true :=
                subsetMap_get hP3.2.2.2.2.2.1 u b.loanId hu.2.2
              refine And.intro (Exists.intro u (And.intro hu.1 (And.intro hu.2.1 hInAbs))) ?_
              have hll : memNat b.loanId (liveLoans cfg stPost.originLoans liveAfter) = true := by
                rw [<- hAbs3Post]
                exact (memNat_liveLoans _ _ _ _).mpr (Exists.intro u
                  (And.intro ((memNat_liveOrigins _ _ _).mpr (Or.inl (And.intro hu.1 hu.2.1))) hInAbs))
              exact hArgUnp3 b hb hNew.1 hll
          . intro x t hx ht
            change memNat t (getMapSet lb' x) = true at ht
            cases hEqX : wdEqNat retLoc x with
            | false =>
              have hne : Not (retLoc = x) := fun h0 => by rw [h0, wdEqNat_refl] at hEqX; cases hEqX
              have hGetEq : getMapSet lb' x = getMapSet st3.localBorrows x := by
                dsimp only [lb', getMapSet]; exact wdGetD_wdSet_ne _ _ _ _ _ hne
              rw [hGetEq] at ht
              exact hP3.2.2.2.2.2.2.2.2.2.2.2.1 x t hx ht
            | true =>
              have hEq := (wdEqNat_true _ _).mp hEqX
              subst hEq
              have hGetEq : getMapSet lb' retLoc = kept := by
                dsimp only [lb', getMapSet]; exact wdGetD_wdSet_eq st3.localBorrows retLoc kept [] (by rw [hP3.1]; exact hx)
              rw [hGetEq] at ht
              exact hArgBound t (filterTagsForLocal_mem ht).1
          . intro t ht
            cases addEscapedFromTags_mem ht with
            | inl hOld => exact hP3.2.2.2.2.2.2.2.2.2.2.2.2.1 t hOld
            | inr hNew => exact hArgBound t hNew.1
        have hEsc4 : checkEscapedUnpoisoned st4 = none := pointRel_checkEscapedUnpoisoned hP4
        have hStep : stepStmtConcrete cfg st (.call ck args moves retLoc subs caps hrtb) = .ok st4 := by
          unfold stepStmtConcrete
          dsimp only []
          change (match stepCallArgsConcrete st [] args moves with
            | .error r => Except.error r
            | .ok (st1x, argTagsx) =>
              let st2x := { st1x with borrows := poisonBorrows st1x.borrows none .write (evalPlace st1x.cellVal (mkLocalPlace retLoc)) }
              let st3x := propagateConcreteEdges cfg (markConcreteLocalInit st2x retLoc) allEdges
              match checkConcreteOriginGate cfg st3x with
              | false => Except.error StuckReason.danglingOrigin
              | true =>
                let keptx := filterTagsForLocal cfg st3x retLoc argTagsx
                let lbx := wdSet st3x.localBorrows retLoc keptx
                let cvx := fun l => match wdEqNat l retLoc with | true => st3x.oracle st.stepCount | false => st3x.cellVal l
                let st4x := addEscapedFromTags cfg { st3x with localBorrows := lbx, cellVal := cvx } argTagsx
                match checkEscapedUnpoisoned st4x with | some r => Except.error r | none => Except.ok st4x) = Except.ok st4
          rw [hStepArgs]
          change (match checkConcreteOriginGate cfg st3 with
            | false => Except.error StuckReason.danglingOrigin
            | true => match checkEscapedUnpoisoned st4 with | some r => Except.error r | none => Except.ok st4) = Except.ok st4
          rw [hGate3, hEsc4]
        have hAbs'Eq : abs' = abs3 := by
          rw [hEqAbs]
          dsimp only [transferStmtAbs, abs3, allEdges]
          rw [checkCallArgs_eq_transfer cfg abs abs2 baseLive escLoans args moves hArgs]
        refine Exists.intro st4 (And.intro hStep (And.intro hHalt1 (And.intro hBb1 (And.intro hIdx1 ?_))))
        rw [hAbs'Eq]; exact hP4

/- Unified statement soundness (all 10 statements) -/

theorem stepStmtConcrete_sound {cfg : CfgProg} {ann : CfgAnalysis} {abs abs' : AbsState}
    {liveAfter : NatSet} {st : CfgState} {stmt : CfgStmt}
    (hValid : ValidAnalysis cfg ann)
    (hWfStmt : wfStmt cfg.locals.length cfg.origins.length cfg.loans.length stmt = true)
    (hP : PointRel cfg abs (liveStmtBefore cfg stmt liveAfter) st)
    (hChk : checkStmtAbs cfg ann.univ abs liveAfter stmt = .ok abs') :
    Exists fun st' => stepStmtConcrete cfg st stmt = .ok st' /\
      st'.halted = st.halted /\ st'.bb = st.bb /\ st'.stmtIdx = st.stmtIdx /\
      PointRel cfg abs' liveAfter st' := by
  have hWf := (verifyAnalysis_unpack cfg ann hValid).1
  cases stmt with
  | storageLive x => exact step_storageLive_sound hP hChk
  | storageDead x => exact step_storageDead_sound hP hChk
  | drop x => exact step_drop_sound ((wdLtNat_true _ _).mp hWfStmt) hP hChk
  | assign lhs rhs outs =>
    let .intro hWfL hR := (wdAnd_true _ _).mp hWfStmt
    let .intro hWfR _ := (wdAnd_true _ _).mp hR
    exact step_assign_sound hValid hWfL hWfR hP hChk
  | borrow dst lid outs =>
    let .intro hDst hR := (wdAnd_true _ _).mp hWfStmt
    let .intro hLid _ := (wdAnd_true _ _).mp hR
    exact step_borrow_sound hValid ((wdLtNat_true _ _).mp hDst) ((wdLtNat_true _ _).mp hLid) hP hChk
  | activateTwoPhase lid =>
    exact step_activateTwoPhase_sound hWf ((wdLtNat_true _ _).mp hWfStmt) hP hChk
  | placeMention p => exact step_placeMention_sound hWfStmt hP hChk
  | matchPattern p binds outs rd =>
    let .intro hWfP hR := (wdAnd_true _ _).mp hWfStmt
    let .intro hBinds _ := (wdAnd_true _ _).mp hR
    exact step_matchPattern_sound hValid hWfP hBinds hP hChk
  | call ck args moves retLoc subs caps hrtb =>
    let .intro hLen h1 := (wdAnd_true _ _).mp hWfStmt
    let .intro hWfA _ := (wdAnd_true _ _).mp h1
    exact step_call_sound hValid ((wdEqNat_true _ _).mp hLen) hWfA hP hChk
  | usePlace p => exact step_usePlace_sound hWfStmt hP hChk

/- Terminator soundness (`goto`, `branch`, `ret`) -/

theorem wfCfg_block_term (cfg : CfgProg) (bb : BlockId)
    (hWf : wfCfgBool cfg = true) (hBb : bb < cfg.blocks.length) :
    wfTerm cfg.locals.length cfg.origins.length cfg.blocks.length (blockAt cfg bb).term = true := by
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
  let .intro _ hTerm := (wdAnd_true _ _).mp hBlkOk
  have hEqBlk : blockAt cfg bb = blk := by simp [blockAt, wdGetD, hBlk]
  rw [hEqBlk]
  exact hTerm

theorem stepTermConcrete_sound {cfg : CfgProg} {ann : CfgAnalysis} {sEnd sTerm : AbsState}
    {st : CfgState} {bb : BlockId}
    (hValid : ValidAnalysis cfg ann)
    (hReach : memNat bb ann.reachable = true)
    (hHalt : st.halted = false)
    (hP : PointRel cfg sEnd (liveTerm ann.liveEntry (blockAt cfg bb).term) st)
    (hChk : checkTermAbs cfg ann.univ ann.liveEntry sEnd (blockAt cfg bb).term = .ok sTerm)
    (hSuccLe : wdAll (fun succ => absLe sEnd (blockEntryAt cfg ann succ)) (termSuccs (blockAt cfg bb).term) = true) :
    (stepTermConcrete cfg st (blockAt cfg bb).term = .halted) \/
    (Exists fun st' => stepTermConcrete cfg st (blockAt cfg bb).term = .stepped st' /\ StateRel cfg ann st') := by
  have hU := verifyAnalysis_unpack cfg ann hValid
  have hUnivEq := verifyUniv_eq_closure cfg ann hValid
  have hBbLt : bb < cfg.blocks.length := wfCfg_reach_lt cfg ann bb hValid hReach
  have hWfT := wfCfg_block_term cfg bb hU.1 hBbLt
  have hSuccReach : forall succ, List.Mem succ (termSuccs (blockAt cfg bb).term) -> memNat succ ann.reachable = true := by
    intro succ hs
    let .intro _ h1 := (wdAnd_true _ _).mp hU.2.1
    let .intro _ h2 := (wdAnd_true _ _).mp h1
    exact (wdAll_iff _ _).mp ((wdAll_iff _ _).mp h2 bb ((memNat_iff bb _).mp hReach)) succ hs
  have hLiveSucc : forall succ, memNat succ ann.reachable = true ->
      subsetNat (liveAt cfg ann succ 0) (getMapSet ann.liveEntry succ) = true := by
    intro succ hsr
    let .intro _ hAll := (wdAnd_true _ _).mp hU.2.2.2.1
    have hBlk := (wdAll_iff _ _).mp hAll succ ((memNat_iff succ _).mp hsr)
    unfold liveAt
    exact hBlk
  cases hTerm : (blockAt cfg bb).term with
  | goto t =>
    have htReach : memNat t ann.reachable = true := hSuccReach t (by rw [hTerm]; exact List.Mem.head _)
    have htLe : absLe sEnd (blockEntryAt cfg ann t) = true := (wdAll_iff _ _).mp hSuccLe t (by rw [hTerm]; exact List.Mem.head _)
    have htLive : subsetNat (liveAt cfg ann t 0) (liveTerm ann.liveEntry (.goto t)) = true := hLiveSucc t htReach
    rw [hTerm] at hP
    have hPNext : PointRel cfg (absAt cfg ann t 0) (liveAt cfg ann t 0)
        { st with bb := t, stmtIdx := 0, stepCount := st.stepCount + 1 } :=
      pointRel_absLe_mono hP htLe htLive
    refine Or.inr (Exists.intro _ (And.intro (by unfold stepTermConcrete; rfl) ?_))
    exact pointRel_to_stateRel cfg ann _ hHalt htReach (Nat.zero_le _) hPNext
  | branch c t e =>
    rw [hTerm] at hWfT hP hChk hSuccLe
    have hcLt : c < cfg.locals.length := (wdLtNat_true _ _).mp ((wdAnd_true _ _).mp hWfT).1
    let liveNext := unionNat (getMapSet ann.liveEntry t) (getMapSet ann.liveEntry e)
    simp only [checkTermAbs] at hChk
    cases hDef : isDefInit sEnd (mkLocalPlace c) with
    | false => rw [hDef] at hChk; cases hChk
    | true =>
      rw [hDef] at hChk
      cases hAcc : checkAccess cfg sEnd liveNext none .read (mkLocalPlace c) with
      | error _ => rw [hAcc] at hChk; cases hChk
      | ok u0 =>
        cases u0
        have hInitC := concreteIsDefInit_of_abs st sEnd (mkLocalPlace c) hP.2.2.2.1 hP.2.2.2.2.1 hDef
        have hUnpC : checkLocalUnpoisoned st c = none :=
          pointRel_checkLocalUnpoisoned hP c hcLt ((memNat_insertNat _ _ _).mpr (Or.inl rfl))
        have hSubNext : subsetNat liveNext (liveTerm ann.liveEntry (.branch c t e)) = true :=
          (subsetNat_iff _ _).mpr fun x hx => (memNat_insertNat _ _ _).mpr (Or.inr hx)
        let st1 := { st with borrows := poisonBorrows st.borrows none .read (evalPlace st.cellVal (mkLocalPlace c)) }
        have hP1 : PointRel cfg sEnd liveNext st1 := (pointRel_poisonBorrows hP (checkAccess_to_with hAcc) hSubNext).1
        have hEsc1 : checkEscapedUnpoisoned st1 = none := pointRel_checkEscapedUnpoisoned hP1
        let nxt := match wdEqNat (st1.cellVal c) 0 with | true => e | false => t
        have hNxtMem : List.Mem nxt (termSuccs (.branch c t e)) := by
          dsimp only [nxt, termSuccs]
          cases wdEqNat (st1.cellVal c) 0 with
          | true => exact List.Mem.tail _ (List.Mem.head _)
          | false => exact List.Mem.head _
        have hNxtReach : memNat nxt ann.reachable = true := hSuccReach nxt (by rw [hTerm]; exact hNxtMem)
        have hNxtLe : absLe sEnd (blockEntryAt cfg ann nxt) = true := (wdAll_iff _ _).mp hSuccLe nxt hNxtMem
        have hNxtSub : subsetNat (getMapSet ann.liveEntry nxt) liveNext = true := by
          refine (subsetNat_iff _ _).mpr fun x hx => ?_
          dsimp only [nxt] at hx
          cases hZ : wdEqNat (st1.cellVal c) 0 with
          | true => rw [hZ] at hx; exact (memNat_unionNat _ _ _).mpr (Or.inr hx)
          | false => rw [hZ] at hx; exact (memNat_unionNat _ _ _).mpr (Or.inl hx)
        have hNxtLive : subsetNat (liveAt cfg ann nxt 0) liveNext = true :=
          subsetNat_trans (hLiveSucc nxt hNxtReach) hNxtSub
        have hPNext : PointRel cfg (absAt cfg ann nxt 0) (liveAt cfg ann nxt 0)
            { st1 with bb := nxt, stmtIdx := 0, stepCount := st1.stepCount + 1 } :=
          pointRel_absLe_mono hP1 hNxtLe hNxtLive
        refine Or.inr (Exists.intro { st1 with bb := nxt, stmtIdx := 0, stepCount := st1.stepCount + 1 }
          (And.intro ?_ (pointRel_to_stateRel cfg ann { st1 with bb := nxt, stmtIdx := 0, stepCount := st1.stepCount + 1 } hHalt hNxtReach (Nat.zero_le _) hPNext)))
        unfold stepTermConcrete
        dsimp only []
        change (match concreteIsDefInit st (mkLocalPlace c) with
          | false => StepOutcome.stuck StuckReason.uninitDeref
          | true => match checkLocalUnpoisoned st c with
            | some r => StepOutcome.stuck r
            | none => match checkEscapedUnpoisoned st1 with
              | some r => StepOutcome.stuck r
              | none => StepOutcome.stepped { st1 with bb := nxt, stmtIdx := 0, stepCount := st1.stepCount + 1 }) = _
        rw [hInitC, hUnpC, hEsc1]
  | ret r outs =>
    rw [hTerm] at hWfT hP hChk
    have hrLt : r < cfg.locals.length := (wdLtNat_true _ _).mp ((wdAnd_true _ _).mp hWfT).1
    let abs1 := propagateEdgesAbs cfg sEnd outs
    simp only [checkTermAbs] at hChk
    cases hGate : checkOriginGate cfg ann.univ abs1 with
    | error _ => rw [hGate] at hChk; cases hChk
    | ok u0 =>
      cases u0; rw [hGate] at hChk
      cases hDef : isDefInit abs1 (mkLocalPlace r) with
      | false => rw [hDef] at hChk; cases hChk
      | true =>
        rw [hDef] at hChk
        cases hAcc : checkAccess cfg abs1 [r] none .read (mkLocalPlace r) with
        | error _ => rw [hAcc] at hChk; cases hChk
        | ok u1 =>
          cases u1
          have hInitR := concreteIsDefInit_of_abs st sEnd (mkLocalPlace r) hP.2.2.2.1 hP.2.2.2.2.1 hDef
          have hUnpR : checkLocalUnpoisoned st r = none :=
            pointRel_checkLocalUnpoisoned hP r hrLt (by simp [liveTerm, memNat, wdEqNat_refl])
          have hAbsLenEq : sEnd.originLoans.length = sEnd.originReach.length := by
            have h1 := ((subsetMap_iff _ _).mp hP.2.2.2.2.2.1).1
            have h2 := ((subsetMap_iff _ _).mp hP.2.2.2.2.2.2.1).1
            rw [<- h1, <- h2, hP.2.1, hP.2.2.1]
          have hSupOL : subsetMap sEnd.originLoans abs1.originLoans = true :=
            (propagateEdgesAbs_supset cfg sEnd outs hAbsLenEq).1
          have hAccEnd : checkAccessWith cfg sEnd [r] [] none .read (mkLocalPlace r) = .ok () := by
            have hList : forall ls, (forall lid, List.Mem lid ls -> List.Mem lid (liveLoans cfg abs1.originLoans [r])) ->
                checkAccessList cfg sEnd none .read (mkLocalPlace r) ls = .ok () := by
              intro ls
              induction ls with
              | nil => intro _; rfl
              | cons l0 rs ih =>
                intro hSub
                let .intro hA hR := checkAccessList_no_conflict cfg abs1 none .read (mkLocalPlace r) _ hAcc l0 (hSub l0 (List.Mem.head _)) rfl
                simp only [checkAccessList, skipMatch]
                change (match wdAnd (memNat l0 abs1.active) (loanConflicts (loanAt cfg l0) true .read (mkLocalPlace r)) with
                  | true => Except.error (accessErrCode .read false)
                  | false => match wdAnd (memNat l0 abs1.reserved) (loanConflicts (loanAt cfg l0) false .read (mkLocalPlace r)) with
                    | true => Except.error (accessErrCode .read (isStrictPrefix (mkLocalPlace r) (loanAt cfg l0).place))
                    | false => checkAccessList cfg sEnd none .read (mkLocalPlace r) rs) = Except.ok ()
                rw [hA, hR]
                exact ih (fun l hl => hSub l (List.Mem.tail _ hl))
            refine hList _ fun lid hl => ?_
            cases (memNat_unionNat lid _ []).mp ((memNat_iff _ _).mpr hl) with
            | inr hc => cases hc
            | inl h1 =>
              let .intro o ho := (memNat_liveLoans _ _ _ _).mp h1
              exact (memNat_iff _ _).mp ((memNat_liveLoans _ _ _ _).mpr
                (Exists.intro o (And.intro ho.1 (subsetMap_get hSupOL o lid ho.2))))
          let st1 := { st with borrows := poisonBorrows st.borrows none .read (evalPlace st.cellVal (mkLocalPlace r)) }
          have hP1 : PointRel cfg sEnd [r] st1 := (pointRel_poisonBorrows hP hAccEnd (subsetNat_refl _)).1
          let st2 := propagateConcreteEdges cfg st1 outs
          have hP2 : PointRel cfg abs1 [r] st2 := pointRel_propagateEdges hP1 outs
          have hGate2 : checkConcreteOriginGate cfg st2 = true :=
            checkConcreteOriginGate_of_abs cfg ann st2 abs1 hUnivEq hP2.2.2.2.2.2.1 hP2.2.2.2.2.2.2.1 hGate
          let st3 := addEscapedFromTags cfg st2 (getMapSet st2.localBorrows r)
          have hEsc3 : checkEscapedUnpoisoned st3 = none := by
            refine findPoisonedInTags_none st3.borrows st3.escapedTags fun b hb hte => ?_
            cases addEscapedFromTags_mem hte with
            | inl hOld => exact (hP2.2.2.2.2.2.2.2.2.2.1 b hb hOld).2
            | inr hNew =>
              exact (hP2.2.2.2.2.2.2.2.2.1 r b hrLt hb hNew.1).2 (by simp [memNat, wdEqNat_refl])
          refine Or.inl ?_
          unfold stepTermConcrete
          dsimp only []
          change (match concreteIsDefInit st (mkLocalPlace r) with
            | false => StepOutcome.stuck StuckReason.uninitDeref
            | true => match checkLocalUnpoisoned st r with
              | some rsn => StepOutcome.stuck rsn
              | none => match checkConcreteOriginGate cfg st2 with
                | false => StepOutcome.stuck StuckReason.danglingOrigin
                | true => match checkEscapedUnpoisoned st3 with | some rsn => StepOutcome.stuck rsn | none => StepOutcome.halted) = StepOutcome.halted
          rw [hInitR, hUnpR, hGate2, hEsc3]

end MiniRustTy.WallD
