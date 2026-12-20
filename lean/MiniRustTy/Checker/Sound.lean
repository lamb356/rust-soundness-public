/-
  MiniRustTy.Checker.Sound
  End-to-end soundness of MiniRustTy.Checker.Engine against
  MiniRustTy.Rules.ValidProg p (defaultTraitSystem p).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, complete).
-/
import MiniRustTy.Checker.SoundCore

namespace MiniRustTy

/- 4. Drop, statements, items, obligations, and top-level checker_sound -/
private theorem dropClauses_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D a g} (hd : dropClausesOk p ts r1 G D a g) :
    dropClausesOk p ts r2 G D a g := by
  dsimp only [dropClausesOk] at hd |-; cases hdo : a.dropOpt with
  | none => trivial | some _ => simp only [hdo] at hd; let .intro l (.intro t hx) := hd; exact Exists.intro l (Exists.intro t (And.intro hx.1 (And.intro hx.2.1 (And.intro hx.2.2.1 (And.intro hx.2.2.2.1 (listAll_imp (fun _ => ent_mono h) hx.2.2.2.2))))))
private theorem dropImpl_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D dl a g} (hd : dropImplOk p ts r1 G D dl a g) :
    dropImplOk p ts r2 G D dl a g := by
  dsimp only [dropImplOk] at hd |-; cases hdo : a.dropOpt with
  | none => trivial
  | some _ =>
    simp only [hdo] at hd
    let .intro l (.intro t hx) := hd.1
    exact And.intro (Exists.intro l (Exists.intro t (And.intro hx.1 (And.intro hx.2.1 (And.intro hx.2.2.1 (And.intro hx.2.2.2.1 (listAll_imp (fun _ => ent_mono h) hx.2.2.2.2)))))))
      (And.intro hd.2.1 fun i u hi hn => let y := hd.2.2 i u hi hn; And.intro (wf_mono h y.1) (let .intro lo hl := y.2; Exists.intro lo (And.intro (ent_mono h hl.1) hl.2)))
mutual
  private theorem slotOk_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D dl} : forall {st}, SlotOk p ts r1 G D dl st -> SlotOk p ts r2 G D dl st
    | .plain ty, hs => And.intro (wf_mono h hs.1) (match ty, hs.2 with | .adt .., .intro a ha => Exists.intro a (And.intro ha.1 (dropImpl_mono h ha.2)) | .prim _, x | .ref .., x | .rawPtr .., x | .tvar _, x | .proj .., x | .dynTrait .., x | .fnPtr .., x | .opaqueRef .., x | .closureRef .., x => x)
    | .adtState .., .intro a (.intro gd hs) => Exists.intro a (Exists.intro gd (And.intro hs.1 (And.intro hs.2.1 (And.intro hs.2.2.1
      (And.intro (fun fi fty hf => let .intro s hx := hs.2.2.2.1 fi fty hf; Exists.intro s (And.intro hx.1 (sub_mono h hx.2)))
        (And.intro (slotsOk_mono h hs.2.2.2.2.1) (And.intro (listAll_imp (fun _ => ent_mono h) hs.2.2.2.2.2.1) (dropImpl_mono h hs.2.2.2.2.2.2))))))))
  private theorem slotsOk_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D dl} : forall {sl}, SlotsOk p ts r1 G D dl sl -> SlotsOk p ts r2 G D dl sl
    | [], _ => trivial | _ :: _, hs => And.intro (slotOk_mono h hs.1) (slotsOk_mono h hs.2)
end
private theorem dropRem_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) : forall {G D L}, dropRemaining p ts r1 G D L -> dropRemaining p ts r2 G D L
  | _, _, [], _ => trivial | _, _, _ :: _, hd => And.intro (slotOk_mono h hd.1) (dropRem_mono h hd.2)
mutual
  private theorem slotsFit_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D} : forall {st}, slotsFitOuter p ts r1 G D st -> slotsFitOuter p ts r2 G D st
    | .plain _, _ => trivial
    | .adtState .., .intro a ha => Exists.intro a (And.intro ha.1 (And.intro (fun fi fty fst hf hl => sub_mono h (ha.2.1 fi fty fst hf hl)) (slotsListFit_mono h ha.2.2)))
  private theorem slotsListFit_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D} : forall {sl}, slotsListFitOuter p ts r1 G D sl -> slotsListFitOuter p ts r2 G D sl
    | [], _ => trivial | _ :: _, hs => And.intro (slotsFit_mono h hs.1) (slotsListFit_mono h hs.2)
end
private theorem subAnc_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D t1 t2} (hs : subAnchored p ts r1 G D t1 t2) : subAnchored p ts r2 G D t1 t2 :=
  And.intro (sub_mono h hs.1) hs.2
private theorem checkStmt_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D rt L s L'} (hc : CheckStmt p ts r1 G D rt L s L') :
    CheckStmt p ts r2 G D rt L s L' := by
  cases hc with
  | @letVar _ _ srcOpt hw hs => exact .letVar (wf_mono h hw) (by cases srcOpt with | none => trivial | some _ => let .intro st hx := hs; exact Exists.intro st (And.intro hx.1 (And.intro (slotsFit_mono h hx.2.1) (sub_mono h hx.2.2))))
  | borrow hm hl hw => exact .borrow hm hl (wf_mono h hw)
  | construct ha har hw hbd hf hd => exact .construct ha har (wf_mono h hw) hbd (fun fi fty hfi => let .intro loc (.intro st hx) := hf fi fty hfi; Exists.intro loc (Exists.intro st (And.intro hx.1 (And.intro hx.2.1 (And.intro (sub_mono h hx.2.2.1) hx.2.2.2))))) (dropClauses_mono h hd)
  | readLocal hl hf hw => exact .readLocal hl hf (wf_mono h hw)
  | @projectField _ _ _ tyOpt _ _ _ hl hf ht => exact .projectField hl hf (by cases tyOpt with | none => exact And.intro ht.1 (wf_mono h ht.2) | some _ => exact And.intro ht.1 (And.intro (slotsFit_mono h ht.2.1) (And.intro (wf_mono h ht.2.2.1) (sub_mono h ht.2.2.2))))
  | readConst hc ha hcl hw => exact .readConst hc (argsOk_mono (fun _ => wf_mono h) ha) (listAll_imp (fun _ => ent_mono h) hcl) (wf_mono h hw)
  | writeField ht ha hf hv hw he => exact .writeField ht ha hf hv (wf_mono h hw) he
  | subCoerce hl hf hw hs => exact .subCoerce hl (slotsFit_mono h hf) (wf_mono h hw) (subAnc_mono h hs)
  | castPtr hl h1 h2 hw hm nu nv hs1 hs2 => exact .castPtr hl h1 h2 (wf_mono h hw) hm (nu.imp id (norm_mono h)) (nv.imp id (norm_mono h)) (sub_mono h hs1) (fun e => sub_mono h (hs2 e))
  | call hf ha hcl hca hr => exact .call hf (argsOk_mono (fun _ => wf_mono h) ha) (listAll_imp (fun _ => ent_mono h) hcl) (listAll2_imp (fun _ _ (.intro st hx) => Exists.intro st (And.intro hx.1 (And.intro (slotsFit_mono h hx.2.1) (subAnc_mono h hx.2.2)))) hca) (wf_mono h hr)
  | dynAnyDowncast hl hd hg hw he => exact .dynAnyDowncast hl hd hg (wf_mono h hw) (ent_mono h he)
  | dropLocal hl hs => exact .dropLocal hl (slotOk_mono h hs)
  | @ret srcOpt hs => exact .ret (by cases srcOpt with | none => trivial | some _ => let .intro st hx := hs; exact Exists.intro st (And.intro hx.1 (sub_mono h hx.2)))
private theorem checkStmts_mono {p : Prog} {ts : TraitSystem p} {r1 r2} (h : r1 <= r2) {G D rt L ss} (hc : CheckStmts p ts r1 G D rt L ss) :
    CheckStmts p ts r2 G D rt L ss := by
  induction hc with
  | nil hd => exact .nil (dropRem_mono h hd)
  | retStop hs hd => exact .retStop (checkStmt_mono h hs) (dropRem_mono h hd)
  | cons hs _ ih => exact .cons (checkStmt_mono h hs) ih

private theorem engCheckDropInst {di : DropImpl} {gArgs : List GenericArg} {dl : List Lt} {dt : List Ty}
    (h : (match di.selfArgs with
      | [] => match engArityEq di.arityLt di.arityTy gArgs with | true => some (engArgsLts gArgs, engArgsTys gArgs) | false => none
      | _ :: _ =>
        let hh := maArgs (engItemOnLt di.arityLt) (engItemOnTy di.arityTy) 0 ([], []) di.selfArgs gArgs
        let l := engBuildSubst hh.1 (engArgsLts gArgs) .static 0 di.arityLt
        let t := engBuildSubst hh.2 (engArgsTys gArgs) (.prim .unit) 0 di.arityTy
        match beqGenericArgs (substItemArgs l t di.selfArgs) gArgs with | true => some (l, t) | false => none) = some (dl, dt)) :
    dl.length = di.arityLt /\ dt.length = di.arityTy /\ (di.selfArgs = [] -> dl = argsLts gArgs /\ dt = argsTys gArgs) /\
    (Not (di.selfArgs = []) -> substItemArgs dl dt di.selfArgs = gArgs) := by
  cases hsa : di.selfArgs with
  | nil =>
    simp only [hsa] at h; cases ha : engArityEq di.arityLt di.arityTy gArgs with | false => simp only [ha] at h; exact nomatch h | true =>
    simp only [ha] at h; cases h; let .intro a c := engArityEq_sound ha
    exact And.intro a (And.intro c (And.intro (fun _ => And.intro rfl rfl) fun hn => False.elim (hn rfl)))
  | cons _ _ =>
    simp only [hsa] at h; split at h
    . rename_i hb; cases h
      exact And.intro (engBuildSubst_len _ _ _ 0 di.arityLt) (And.intro (engBuildSubst_len _ _ _ 0 di.arityTy)
        (And.intro (fun e => nomatch e) fun _ => beqArgs_eq _ _ hb))
    . exact nomatch h
private theorem cDropClauses_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D a gArgs rem}
    (h : (engCheckDropClausesOk c G D a gArgs rem).val = .t) : exists r, dropClausesOk p ts r G D a gArgs := by
  dsimp only [engCheckDropClausesOk, dropClausesOk] at h |-; cases hdo : a.dropOpt with
  | none => exact Exists.intro 0 trivial
  | some di =>
    simp only [hdo] at h; generalize hi : (match di.selfArgs with
      | [] => match engArityEq di.arityLt di.arityTy gArgs with | true => some (engArgsLts gArgs, engArgsTys gArgs) | false => none
      | _ :: _ => let hh := maArgs (engItemOnLt di.arityLt) (engItemOnTy di.arityTy) 0 ([], []) di.selfArgs gArgs
        let l := engBuildSubst hh.1 (engArgsLts gArgs) .static 0 di.arityLt
        let t := engBuildSubst hh.2 (engArgsTys gArgs) (.prim .unit) 0 di.arityTy
        match beqGenericArgs (substItemArgs l t di.selfArgs) gArgs with | true => some (l, t) | false => none) = instRes
    have hi' : (match instRes with | none => engKFail .dropWf rem | some (dl, dt) => engKSetCode .dropWf (engKAll (fun cl r => c.entails [] 2 G D .soundness (substItemPred dl dt cl) r) rem (di.clauses ++ di.reqWf))).val = .t := by rw [<- hi]; exact h
    cases instRes with
    | none => exact nomatch hi'
    | some pair => cases pair with | mk dl dt =>
      let .intro a1 (.intro a2 (.intro a3 a4)) := engCheckDropInst hi
      let .intro r hr := rank_ent_of (p := p) (ts := ts) (G := G) (D := D) (b := .soundness) (fun cl => substItemPred dl dt cl) fun cl m => let .intro k hk := engKAll_t (engKSetCode_t hi') cl m; hc.2.1 _ _ _ _ _ _ k hk
      exact Exists.intro r (Exists.intro dl (Exists.intro dt (And.intro a1 (And.intro a2 (And.intro a3 (And.intro a4 hr))))))
private theorem cLtDrop_sound {G D mayD dl} :
    forall idx ls, engCheckLtDrop G D mayD dl idx ls = true -> forall i rLt, listGetOpt ls i = some rLt -> Not (List.Mem (idx + i) mayD) -> LtGt G D rLt dl
  | _, [], _, i, _, hi, _ => by cases i <;> exact nomatch hi
  | idx, l :: r, h, i, rLt, hi, hn => by
    let .intro h1 h2 := andB_true h; cases i with
    | zero =>
      cases hi; cases hm : memNat idx mayD with
      | true => exact False.elim (hn (by rw [Nat.add_zero]; exact memNat_mem _ _ hm))
      | false => simp only [hm] at h1; exact checkLtGt_sound h1
    | succ i' => exact cLtDrop_sound (idx + 1) r h2 i' rLt hi (fun mx => hn (by rw [show idx + (i' + 1) = idx + 1 + i' from Nat.add_right_comm idx i' 1]; exact mx))
private theorem cTyDrop_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D mayD dl} :
    forall idx rem ts0, (engCheckTyDrop c G D mayD dl idx rem ts0).val = .t ->
      forall i u, listGetOpt ts0 i = some u -> Not (List.Mem (idx + i) mayD) -> exists r, HasWf p ts r G D u /\ TyGt p ts r G D u dl
  | _, _, [], _, i, _, hi, _ => by cases i <;> exact nomatch hi
  | idx, rem, u0 :: r, h, i, u, hi, hn => by
    let .intro h1 h2 := engKAnd_t h; cases i with
    | succ i' => exact cTyDrop_sound hc (idx + 1) _ r h2 i' u hi (fun mx => hn (by rw [show idx + (i' + 1) = idx + 1 + i' from Nat.add_right_comm idx i' 1]; exact mx))
    | zero =>
      cases hi; cases hm : memNat idx mayD with | true => exact False.elim (hn (by rw [Nat.add_zero]; exact memNat_mem _ _ hm)) | false =>
      simp only [hm] at h1; let .intro hw hg := engKAnd_t h1; let .intro r1 hr1 := hc.1 _ _ _ _ (engKSetCode_t hw)
      let .intro l (.intro _ (.intro _ hl)) := engKAny_t hg
      cases hgt : checkLtGt G D l dl with | false => simp only [hgt] at hl; exact nomatch hl | true =>
      simp only [hgt] at hl; let .intro r2 hr2 := hc.2.1 _ _ _ _ _ _ _ hl
      exact Exists.intro (max r1 r2) (And.intro (wf_mono (by omega) hr1) (Exists.intro l (And.intro (ent_mono (by omega) hr2) (checkLtGt_sound hgt))))
private theorem cDropImpl_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D dl a gDrop rem}
    (h : (engCheckDropImplOk c G D dl a gDrop rem).val = .t) : exists r, dropImplOk p ts r G D dl a gDrop := by
  dsimp only [engCheckDropImplOk, dropImplOk] at h |-; cases hdo : a.dropOpt with
  | none => exact Exists.intro 0 trivial
  | some di =>
    simp only [hdo] at h; generalize hi : (match di.selfArgs with
      | [] => match engArityEq di.arityLt di.arityTy gDrop with | true => some (engArgsLts gDrop, engArgsTys gDrop) | false => none
      | _ :: _ => let hh := maArgs (engItemOnLt di.arityLt) (engItemOnTy di.arityTy) 0 ([], []) di.selfArgs gDrop
        let l := engBuildSubst hh.1 (engArgsLts gDrop) .static 0 di.arityLt
        let t := engBuildSubst hh.2 (engArgsTys gDrop) (.prim .unit) 0 di.arityTy
        match beqGenericArgs (substItemArgs l t di.selfArgs) gDrop with | true => some (l, t) | false => none) = instRes
    have hi' : (match instRes with | none => engKFail .dropWf rem | some (dls, dts) => engKAnd (engKSetCode .dropWf (engKAll (fun cl r => c.entails [] 2 G D .soundness (substItemPred dls dts cl) r) rem (di.clauses ++ di.reqWf))) fun r1 => engKAnd (engKBool (engCheckLtDrop G D di.mayDangleLt dl 0 (engArgsLts gDrop)) .dropWf r1) fun r2 => engCheckTyDrop c G D di.mayDangleTy dl 0 r2 (engArgsTys gDrop)).val = .t := by rw [<- hi]; exact h
    cases instRes with
    | none => exact nomatch hi'
    | some pair => cases pair with | mk dls dts =>
      let .intro a1 (.intro a2 (.intro a3 a4)) := engCheckDropInst hi
      let .intro h1 h := engKAnd_t hi'; let .intro h2 h3 := engKAnd_t h
      let .intro r1 hr1 := rank_ent_of (p := p) (ts := ts) (G := G) (D := D) (b := .soundness) (fun cl => substItemPred dls dts cl) fun cl m => let .intro k hk := engKAll_t (engKSetCode_t h1) cl m; hc.2.1 _ _ _ _ _ _ k hk
      let .intro r2 hr2 := listGetOpt_rank (P := fun r i u => Not (List.Mem i di.mayDangleTy) -> HasWf p ts r G D u /\ TyGt p ts r G D u dl)
        (fun _ _ _ _ hl hx hn => let y := hx hn; And.intro (wf_mono hl y.1) (let .intro lo lo' := y.2; Exists.intro lo (And.intro (ent_mono hl lo'.1) lo'.2)))
        (argsTys gDrop) 0 fun i u hiu => by
          cases hm : memNat i di.mayDangleTy with
          | true => exact Exists.intro 0 fun hx => False.elim (hx (by rw [Nat.zero_add]; exact memNat_mem i _ hm))
          | false =>
            have hn : Not (List.Mem (0 + i) di.mayDangleTy) := fun mx => by rw [Nat.zero_add] at mx; rw [mem_memNat mx] at hm; exact nomatch hm
            let .intro r hr := cTyDrop_sound hc 0 _ _ h3 i u hiu hn; exact Exists.intro r fun _ => hr
      exact Exists.intro (max r1 r2) (And.intro
        (Exists.intro dls (Exists.intro dts (And.intro a1 (And.intro a2 (And.intro a3 (And.intro a4 (listAll_imp (fun _ => ent_mono (by omega)) hr1)))))))
        (And.intro (fun i rLt hi' hn => cLtDrop_sound 0 _ (engKBool_t h2) i rLt hi' (by rw [Nat.zero_add]; exact hn))
          fun i u hiu hn => let y := hr2 i u hiu (by rw [Nat.zero_add]; exact hn); And.intro (wf_mono (by omega) y.1) (let .intro lo lo' := y.2; Exists.intro lo (And.intro (ent_mono (by omega) lo'.1) lo'.2))))
private theorem cFieldsFit_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D gd sl} :
    forall idx rem fts, (engCheckFieldsFit c G D gd sl idx rem fts).val = .t ->
      exists r, forall i ft, listGetOpt fts i = some ft -> exists st, assocLookup sl (idx + i) = some st /\ SubTy p ts r G D .pos st.outerTy (instTy gd ft) := fun idx rem fts h => by
  have per : forall idx rem fts, (engCheckFieldsFit c G D gd sl idx rem fts).val = .t ->
      forall i ft, listGetOpt fts i = some ft -> exists r st, assocLookup sl (idx + i) = some st /\ SubTy p ts r G D .pos st.outerTy (instTy gd ft) := by
    intro idx rem fts; induction fts generalizing idx rem with
    | nil => intro _ i _ hi; cases i <;> exact nomatch hi
    | cons ft fs ih =>
      intro h i f hi; dsimp only [engCheckFieldsFit] at h; rw [engAssocGet_eq] at h
      cases hg : assocLookup sl idx with | none => simp only [hg] at h; exact nomatch h | some st =>
      simp only [hg] at h; let .intro h1 h2 := engKAnd_t h
      cases i with
      | zero => cases hi; let .intro r hr := hc.2.2.1 _ _ _ _ _ _ (engKSetCode_t h1); exact Exists.intro r (Exists.intro st (And.intro (by rw [Nat.add_zero]; exact hg) hr))
      | succ i' => rw [show idx + (i' + 1) = idx + 1 + i' from Nat.add_right_comm idx i' 1]; exact ih (idx + 1) _ h2 i' f hi
  exact listGetOpt_rank (P := fun r i ft => exists st, assocLookup sl i = some st /\ SubTy p ts r G D .pos st.outerTy (instTy gd ft)) (fun _ _ _ _ hl (.intro st hx) => Exists.intro st (And.intro hx.1 (sub_mono hl hx.2))) fts idx (per idx rem fts h)
private theorem cAdtGDrop_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D dl a sl gd rem}
    (h : (engCheckAdtGDrop c G D dl a sl gd rem).val = .t) :
    exists r, argsMatchArity a.arityLt a.arityTy gd /\ listAll (DropLtWf G) (argsLts gd) /\
      (forall fi fty, listGetOpt a.fields fi = some fty -> exists st, assocLookup sl fi = some st /\ SubTy p ts r G D .pos st.outerTy (instTy gd fty)) /\
      listAll (fun cl => Entails p ts r G D .soundness (instPred gd cl)) a.clauses /\ dropImplOk p ts r G D dl a gd := by
  dsimp only [engCheckAdtGDrop] at h; cases hb : engAndB (engArityEq a.arityLt a.arityTy gd) (engAllDropLtWf G (engArgsLts gd)) with
  | false => simp only [hb] at h; exact nomatch h
  | true =>
    simp only [hb] at h; let .intro har hdw := andB_true hb
    let .intro h1 h := engKAnd_t h; let .intro h2 h3 := engKAnd_t h
    let .intro r1 hr1 := cFieldsFit_sound hc 0 rem a.fields h1
    let .intro r2 hr2 := rank_ent_of _ fun cl m => let .intro k hk := engKAll_t (engKSetCode_t h2) cl m; hc.2.1 _ _ _ _ _ _ k hk
    let .intro r3 hr3 := cDropImpl_sound hc h3
    let R := max r1 (max r2 r3)
    exact Exists.intro R (And.intro (engArityEq_sound har) (And.intro (engAllDropLtWf_sound G hdw)
      (And.intro (fun fi fty hf => let .intro st hx := hr1 fi fty hf; Exists.intro st (And.intro (by rw [Nat.zero_add] at hx; exact hx.1) (sub_mono (by omega) hx.2)))
        (And.intro (listAll_imp (fun _ => ent_mono (by omega)) hr2) (dropImpl_mono (by omega) hr3)))))
mutual
  private theorem cSlotOk_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D dl} :
      forall st rem, (cSlotOk p c G D dl rem st).val = .t -> exists r, SlotOk p ts r G D dl st
    | .plain ty, rem, h => by
      let .intro h1 h2 := engKAnd_t h; let .intro r1 hr1 := hc.1 _ _ _ _ (engKSetCode_t h1)
      cases ty with
      | adt id args =>
        dsimp only [engAdt] at h2; rw [engArrOpt_eq] at h2
        cases ha : arrGet? p.adts id with | none => simp only [ha] at h2; exact nomatch h2 | some a =>
        simp only [ha] at h2; let .intro r2 hr2 := cDropImpl_sound hc h2
        exact Exists.intro (max r1 r2) (And.intro (wf_mono (by omega) hr1) (Exists.intro a (And.intro ha (dropImpl_mono (by omega) hr2))))
      | prim _ | ref | rawPtr | tvar _ | proj | dynTrait | fnPtr | opaqueRef | closureRef => exact Exists.intro r1 (And.intro hr1 trivial)
    | .adtState id args sl, rem, h => by
      dsimp only [cSlotOk, engAdt] at h; rw [engArrOpt_eq] at h
      cases ha : arrGet? p.adts id with | none => simp only [ha] at h; exact nomatch h | some a =>
      simp only [ha] at h; let .intro h1 h2 := engKAnd_t h; let .intro rs hrs := cSlotsOk_sound hc sl rem h1
      have hgd : exists gd r0, (engCheckAdtGDrop c G D dl a sl gd r0).val = .t := match engKOr_t h2 with
        | .inl x => Exists.intro args (Exists.intro _ x)
        | .inr y => let .intro dl' (.intro r0 (.intro _ (.intro _ ht))) := engSearchThetaWith_t (P := fun _ => True) .dropWf _ (fun _ _ _ => trivial) _ a.arityLt 0 [] _ (fun _ _ => trivial) y
                    Exists.intro _ (Exists.intro r0 ht)
      let .intro gd (.intro _ hgd') := hgd; let .intro rg (.intro b1 (.intro b2 (.intro b3 (.intro b4 b5)))) := cAdtGDrop_sound hc hgd'
      exact Exists.intro (max rs rg) (Exists.intro a (Exists.intro gd (And.intro ha (And.intro b1 (And.intro b2
        (And.intro (fun fi fty hf => let .intro st hx := b3 fi fty hf; Exists.intro st (And.intro hx.1 (sub_mono (by omega) hx.2)))
          (And.intro (slotsOk_mono (by omega) hrs) (And.intro (listAll_imp (fun _ => ent_mono (by omega)) b4) (dropImpl_mono (by omega) b5)))))))))
  private theorem cSlotsOk_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D dl} :
      forall sl rem, (cSlotsOk p c G D dl rem sl).val = .t -> exists r, SlotsOk p ts r G D dl sl
    | [], _, _ => Exists.intro 0 trivial
    | (_, st) :: rest, rem, h =>
      let .intro h1 h2 := engKAnd_t h; let .intro r1 hr1 := cSlotOk_sound hc st rem h1; let .intro r2 hr2 := cSlotsOk_sound hc rest _ h2
      Exists.intro (max r1 r2) (And.intro (slotOk_mono (by omega) hr1) (slotsOk_mono (by omega) hr2))
end
private theorem cDropRem_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) :
    forall G D L rem, (cDropRem p c G D rem L).val = .t -> exists r, dropRemaining p ts r G D L
  | _, _, [], _, _ => Exists.intro 0 trivial
  | G, D, (_, st) :: rest, rem, h =>
    let .intro h1 h2 := engKAnd_t h; let .intro r1 hr1 := cSlotOk_sound hc st rem h1; let .intro r2 hr2 := cDropRem_sound hc _ D rest _ h2
    Exists.intro (max r1 r2) (And.intro (slotOk_mono (by omega) hr1) (dropRem_mono (by omega) hr2))
private theorem assocLookup_mem {a : Type} : forall {xs : List (Prod Nat a)} {k v}, assocLookup xs k = some v -> List.Mem (k, v) xs
  | [], _, _, h => nomatch h
  | (k0, v0) :: r, k, v, h => by
    dsimp only [assocLookup] at h; cases hb : Nat.beq k0 k with
    | true => simp only [hb] at h; cases h; rw [Nat.eq_of_beq_eq_true hb]; exact List.Mem.head r
    | false => simp only [hb] at h; exact List.Mem.tail _ (assocLookup_mem h)
mutual
  private theorem cSlotsFit_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D} :
      forall st rem, (cSlotsFitOuter p c G D rem st).val = .t -> exists r, slotsFitOuter p ts r G D st
    | .plain _, _, _ => Exists.intro 0 trivial
    | .adtState aid args sl, rem, h => by
      dsimp only [cSlotsFitOuter, engAdt] at h; rw [engArrOpt_eq] at h
      cases ha : arrGet? p.adts aid with | none => simp only [ha] at h; exact nomatch h | some a =>
      simp only [ha] at h; let .intro r hr := cSlotListFit_sound hc args a.fields sl rem h
      exact Exists.intro r (Exists.intro a (And.intro ha (And.intro (fun fi fty fst hf hl => hr.1 fi fty fst (assocLookup_mem hl) hf) hr.2)))
  private theorem cSlotListFit_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) (args : List GenericArg) (fields : List Ty) {G D} :
      forall sl rem, (cSlotListFit p c G D args fields rem sl).val = .t ->
        exists r, (forall fi fty fst, List.Mem (fi, fst) sl -> listGetOpt fields fi = some fty -> SubTy p ts r G D .pos fst.outerTy (instTy args fty)) /\
          slotsListFitOuter p ts r G D sl
    | [], _, _ => Exists.intro 0 (And.intro (fun _ _ _ m _ => nomatch m) trivial)
    | (fi0, fst0) :: rest, rem, h => by
      dsimp only [cSlotListFit] at h; rw [engGetOpt_eq] at h
      cases hf : listGetOpt fields fi0 with | none => simp only [hf] at h; exact nomatch h | some fty0 =>
      simp only [hf] at h; let .intro h1 h := engKAnd_t h; let .intro h2 h3 := engKAnd_t h
      let .intro r1 hr1 := cSlotsFit_sound hc fst0 rem h1; let .intro r2 hr2 := hc.2.2.1 _ _ _ _ _ _ h2
      let .intro r3 hr3 := cSlotListFit_sound hc args fields rest _ h3
      refine Exists.intro (max r1 (max r2 r3)) (And.intro (fun fi fty fst m hfi => ?_) (And.intro (slotsFit_mono (by omega) hr1) (slotsListFit_mono (by omega) hr3.2)))
      cases m with
      | head => rw [hf] at hfi; cases hfi; exact sub_mono (by omega) hr2
      | tail _ mt => exact sub_mono (by omega) (hr3.1 fi fty fst mt hfi)
end
private theorem engFieldStateOpt_sound {p : Prog} {st fi fst} (h : engFieldStateOpt p st fi = some fst) : fieldStateOf p st fi fst := by
  have hAdt : forall id args, engOptPlain (engAdtFieldTy p id args fi) = some fst ->
      (exists a r0, arrGet? p.adts id = some a /\ listGetOpt a.fields fi = some r0 /\ fst = .plain (instTy args r0)) := by
    intro id args ho; dsimp only [engAdtFieldTy, engAdt] at ho; rw [engArrOpt_eq] at ho
    cases ha : arrGet? p.adts id with | none => simp only [ha] at ho; exact nomatch ho | some a =>
    simp only [ha, engGetOpt_eq] at ho; cases hf : listGetOpt a.fields fi with | none => simp only [hf] at ho; exact nomatch ho | some r0 =>
    simp only [hf, engOptPlain] at ho; exact Exists.intro a (Exists.intro r0 (And.intro rfl (And.intro hf (Option.some.inj ho).symm)))
  cases st with
  | adtState id args sl =>
    dsimp only [engFieldStateOpt, fieldStateOf] at h |-; rw [engAssocGet_eq] at h
    cases hg : assocLookup sl fi with | some x => simp only [hg] at h; cases h; rfl | none => simp only [hg] at h; exact hAdt id args h
  | plain ty => cases ty with
    | adt id args => exact hAdt id args h
    | prim _ | ref | rawPtr | tvar _ | proj | dynTrait | fnPtr | opaqueRef | closureRef => exact nomatch h
private theorem engBuildCSlots_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D L args fields} :
    forall fts idx rem acc, (engBuildCSlots c G D L args fields idx rem acc fts).1.val = .t ->
      exists built, (engBuildCSlots c G D L args fields idx rem acc fts).2 = acc.reverse ++ built /\
        (forall k st, assocLookup built k = some st -> idx <= k /\ exists fty, listGetOpt fts (k - idx) = some fty) /\
        (forall d fty, listGetOpt fts d = some fty -> exists loc st, assocLookup fields (idx + d) = some loc /\
          L.lookup loc = some st /\ ExSub p ts G D .pos st.outerTy (instTy args fty) /\ assocLookup built (idx + d) = some st)
  | [], _, _, acc, _ => Exists.intro [] (And.intro (by simp only [engBuildCSlots, engRev_eq, List.append_nil])
      (And.intro (fun _ _ h => nomatch h) fun d _ h => by cases d <;> exact nomatch h))
  | ft :: fs, idx, rem, acc, h => by
    dsimp only [engBuildCSlots] at h |-; rw [engAssocGet_eq] at h |-
    cases hf : assocLookup fields idx with | none => simp only [hf] at h; exact nomatch h | some loc =>
    simp only [hf] at h |-; cases hl : L.lookup loc with | none => simp only [hl] at h; exact nomatch h | some st =>
    simp only [hl] at h |-; cases hsr : c.subTy G D .pos st.outerTy (engInstTy args ft) rem with | mk vs _ rs =>
    simp only [hsr] at h |-; cases vs with | f | unknown => exact nomatch h | t =>
    let .intro built (.intro h2 (.intro hbd hfit)) := engBuildCSlots_sound hc fs (idx + 1) rs ((idx, st) :: acc) h
    refine Exists.intro ((idx, st) :: built) (And.intro (by rw [h2, List.reverse_cons, List.append_assoc]; rfl) (And.intro ?_ ?_))
    . intro k st0 hk; dsimp only [assocLookup] at hk; cases hb : Nat.beq idx k with
      | true => have e := Nat.eq_of_beq_eq_true hb; subst e; exact And.intro (Nat.le_refl _) (Exists.intro ft (by rw [Nat.sub_self]; rfl))
      | false =>
        simp only [hb] at hk; let .intro hle (.intro fty hfty) := hbd k st0 hk
        refine And.intro (by omega) (Exists.intro fty ?_)
        have he : k - idx = (k - (idx + 1)) + 1 := by omega
        rw [he]; exact hfty
    . intro d fty hfty; cases d with
      | zero =>
        cases hfty; exact Exists.intro loc (Exists.intro st (And.intro (by rw [Nat.add_zero]; exact hf)
          (And.intro hl (And.intro (hc.2.2.1 G D .pos st.outerTy (engInstTy args ft) rem (by rw [hsr])) (by simp only [assocLookup, Nat.add_zero, Nat.beq_refl, ite_true])))))
      | succ d' =>
        have he : idx + (d' + 1) = idx + 1 + d' := by omega
        let .intro loc' (.intro st' hx) := hfit d' fty hfty
        refine Exists.intro loc' (Exists.intro st' (And.intro (by rw [he]; exact hx.1) (And.intro hx.2.1 (And.intro hx.2.2.1 ?_))))
        dsimp only [assocLookup]; have hne : Nat.beq idx (idx + (d' + 1)) = false := by cases h0 : Nat.beq idx (idx + (d' + 1)) <;> first | rfl | (have := Nat.eq_of_beq_eq_true h0; omega)
        simp only [hne, Bool.false_eq_true, ite_false]; rw [he]; exact hx.2.2.2
private theorem engNormOptTy_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D t rem} :
    exists r, normStar p ts r G D t (engNormOptTy c G D t rem).1 := by
  dsimp only [engNormOptTy]; cases engTyHasProj t with
  | false => exact Exists.intro 0 (Or.inl rfl)
  | true => cases hn : c.norm [] G D t rem with
    | miss _ | unk _ => exact Exists.intro 0 (Or.inl rfl)
    | hit x _ => let .intro r hr := hc.2.2.2 _ _ _ _ _ _ _ hn; exact Exists.intro r (Or.inr hr)

private theorem asRawPtr_eq : forall {t m u}, engAsRawPtr t = some (m, u) -> t = .rawPtr m u
  | .rawPtr _ _, _, _, h => by cases h; rfl
  | .prim _, _, _, h | .ref .., _, _, h | .adt .., _, _, h | .tvar _, _, _, h | .proj .., _, _, h
  | .dynTrait .., _, _, h | .fnPtr .., _, _, h | .opaqueRef .., _, _, h | .closureRef .., _, _, h => nomatch h
private theorem asDynLt_eq : forall {t l}, engAsDynLt t = some l -> exists ptr, t = .dynTrait ptr l
  | .dynTrait ptr _, _, h => by cases h; exact Exists.intro ptr rfl
  | .prim _, _, h | .ref .., _, h | .rawPtr .., _, h | .adt .., _, h | .tvar _, _, h
  | .proj .., _, h | .fnPtr .., _, h | .opaqueRef .., _, h | .closureRef .., _, h => nomatch h
private theorem isRet_eq : forall {s}, engIsRet s = true -> exists x, s = .ret x
  | .ret x, _ => Exists.intro x rfl
  | .letVar .., h | .borrow .., h | .construct .., h | .readLocal .., h | .projectField .., h | .readConst .., h
  | .writeField .., h | .subCoerce .., h | .castPtr .., h | .call .., h | .dynAnyDowncast .., h | .dropLocal .., h => nomatch h
private theorem cStmt_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D rt L s rem}
    (h : (cStmt p c G D rt L s rem).1.val = .t) : exists r, CheckStmt p ts r G D rt L s (cStmt p c G D rt L s rem).2 := by
  cases s with
  | letVar dst ty srcOpt =>
    dsimp only [cStmt] at h |-; let .intro h1 h2 := engKAnd_t h; let .intro r1 hr1 := hc.1 _ _ _ _ h1
    cases srcOpt with
    | none => exact Exists.intro r1 (.letVar hr1 trivial)
    | some src => cases hl : L.lookup src with | none => simp only [hl] at h2; exact nomatch h2 | some st =>
      simp only [hl] at h2; let .intro a b := engKAnd_t h2; let .intro r2 hr2 := cSlotsFit_sound hc st _ a; let .intro r3 hr3 := hc.2.2.1 _ _ _ _ _ _ b
      exact Exists.intro (max r1 (max r2 r3)) (.letVar (wf_mono (by omega) hr1) (Exists.intro st (And.intro hl (And.intro (slotsFit_mono (by omega) hr2) (sub_mono (by omega) hr3)))))
  | borrow dst m src loc =>
    dsimp only [cStmt] at h |-; cases hm : memNat loc G.localLts with | false => simp only [hm] at h; exact nomatch h | true =>
    simp only [hm] at h |-; cases hl : L.lookup src with | none => simp only [hl] at h; exact nomatch h | some st =>
    simp only [hl] at h |-; let .intro _ h2 := engKAnd_t h; let .intro r hr := hc.1 _ _ _ _ (engKSetCode_t h2)
    exact Exists.intro r (.borrow (memNat_mem _ _ hm) hl hr)
  | construct dst aid args fields =>
    dsimp only [cStmt, engAdt] at h |-; rw [engArrOpt_eq] at h |-
    cases ha : arrGet? p.adts aid with | none => simp only [ha] at h; exact nomatch h | some a =>
    simp only [ha] at h |-
    cases hhr : engKAnd (engKBool (engArityEq a.arityLt a.arityTy args) .wfAdt rem) (fun r1 => engKAnd (c.wf G D (.adt aid args) r1) (fun r2 => engCheckDropClausesOk c G D a args r2)) with | mk vh _ rh =>
    simp only [hhr] at h |-; cases vh with | f | unknown => exact nomatch h | t =>
    have hhr' : (engKAnd (engKBool (engArityEq a.arityLt a.arityTy args) .wfAdt rem) (fun r1 => engKAnd (c.wf G D (.adt aid args) r1) (fun r2 => engCheckDropClausesOk c G D a args r2))).val = .t := by rw [hhr]
    let .intro har hwd := engKAnd_t hhr'; let .intro hw hd := engKAnd_t hwd
    let .intro r1 hr1 := hc.1 _ _ _ _ hw; let .intro r2 hr2 := cDropClauses_sound hc hd
    let .intro built (.intro hb2 (.intro hbd hfit)) := engBuildCSlots_sound hc a.fields 0 rh [] h
    rw [List.reverse_nil, List.nil_append] at hb2
    let .intro r3 hr3 := listGetOpt_rank (P := fun r i f => exists loc st, assocLookup fields i = some loc /\ L.lookup loc = some st /\ SubTy p ts r G D .pos st.outerTy (instTy args f) /\ assocLookup built i = some st) (fun _ _ _ _ hle (.intro loc (.intro st hx)) => Exists.intro loc (Exists.intro st (And.intro hx.1 (And.intro hx.2.1 (And.intro (sub_mono hle hx.2.2.1) hx.2.2.2)))))
      a.fields 0 fun i f hf => let .intro loc (.intro st hx) := hfit i f hf; let .intro r hr := hx.2.2.1; Exists.intro r (Exists.intro loc (Exists.intro st (And.intro hx.1 (And.intro hx.2.1 (And.intro hr hx.2.2.2)))))
    let R := max r1 (max r2 r3)
    exact Exists.intro R (.construct ha (engArityEq_sound (engKBool_t har)) (wf_mono (by omega) hr1)
      (fun fi fst hlk => let x := hbd fi fst (by rwa [<- hb2]); by rw [Nat.sub_zero] at x; exact x.2)
      (fun fi fty hfi => let .intro loc (.intro st hx) := hr3 fi fty hfi; Exists.intro loc (Exists.intro st (And.intro (by rw [Nat.zero_add] at hx; exact hx.1)
        (And.intro hx.2.1 (And.intro (sub_mono (by omega) hx.2.2.1) (by rw [hb2, Nat.zero_add] at *; exact hx.2.2.2))))))
      (dropClauses_mono (by omega) hr2))
  | readLocal dst src fo =>
    dsimp only [cStmt] at h |-; cases hl : L.lookup src with | none => simp only [hl] at h; exact nomatch h | some st =>
    simp only [hl] at h |-; cases fo with
    | none => let .intro r hr := hc.1 _ _ _ _ h; exact Exists.intro r (.readLocal hl rfl hr)
    | some fi => cases hf : engFieldStateOpt p st fi with | none => simp only [hf] at h; exact nomatch h | some fst =>
      simp only [hf] at h |-; let .intro r hr := hc.1 _ _ _ _ h; exact Exists.intro r (.readLocal hl (engFieldStateOpt_sound hf) hr)
  | projectField dst src fi tyOpt =>
    dsimp only [cStmt] at h |-; cases hl : L.lookup src with | none => simp only [hl] at h; exact nomatch h | some st =>
    simp only [hl] at h |-; cases hf : engFieldStateOpt p st fi with | none => simp only [hf] at h; exact nomatch h | some fst =>
    simp only [hf] at h |-; cases tyOpt with
    | none => let .intro r hr := hc.1 _ _ _ _ h; exact Exists.intro r (.projectField hl (engFieldStateOpt_sound hf) (And.intro rfl hr))
    | some ty =>
      let .intro a h := engKAnd_t h; let .intro b d := engKAnd_t h
      let .intro r1 hr1 := cSlotsFit_sound hc fst _ a; let .intro r2 hr2 := hc.1 _ _ _ _ b; let .intro r3 hr3 := hc.2.2.1 _ _ _ _ _ _ d
      exact Exists.intro (max r1 (max r2 r3)) (.projectField hl (engFieldStateOpt_sound hf) (And.intro rfl (And.intro (slotsFit_mono (by omega) hr1) (And.intro (wf_mono (by omega) hr2) (sub_mono (by omega) hr3)))))
  | readConst dst cid args =>
    dsimp only [cStmt, engConst] at h |-; rw [engArrOpt_eq] at h |-
    cases hco : arrGet? p.consts cid with | none => simp only [hco] at h; exact nomatch h | some cd =>
    simp only [hco] at h |-; let .intro h1 h := engKAnd_t h; let .intro h2 h3 := engKAnd_t h
    let .intro r1 hr1 := cArgsOk_sound hc h1
    let .intro r2 hr2 := rank_ent_of _ fun q m => let .intro k hk := engKAll_t h2 q m; hc.2.1 _ _ _ _ _ _ k hk
    let .intro r3 hr3 := hc.1 _ _ _ _ h3
    exact Exists.intro (max r1 (max r2 r3)) (.readConst hco (argsOk_mono (fun _ => wf_mono (by omega)) hr1) (listAll_imp (fun _ => ent_mono (by omega)) hr2) (wf_mono (by omega) hr3))
  | writeField target fi val =>
    dsimp only [cStmt] at h |-; cases ht : L.lookup target with | none => simp only [ht] at h; exact nomatch h | some tst =>
    simp only [ht] at h |-; cases hv : L.lookup val with | none => simp only [hv] at h; exact nomatch h | some vst =>
    simp only [hv] at h |-; cases hu : engUnpackAdt p tst with | none => simp only [hu] at h; exact nomatch h | some tup =>
    cases tup with | mk aid p2 => cases p2 with | mk args sl =>
    simp only [hu] at h |-; cases hf : engAdtFieldTy p aid args fi with | none => simp only [hf] at h; exact nomatch h | some fty =>
    simp only [hf] at h |-; rw [engAssocUpd_eq, engAssocSet_eq]
    dsimp only [engAdtFieldTy, engAdt] at hf; rw [engArrOpt_eq] at hf
    cases ha : arrGet? p.adts aid with | none => simp only [ha] at hf; exact nomatch hf | some a =>
    simp only [ha, engGetOpt_eq] at hf; cases hfi : listGetOpt a.fields fi with | none => simp only [hfi] at hf; exact nomatch hf | some raw =>
    simp only [hfi] at hf; cases hf; let .intro h1 h2 := engKAnd_t h; let .intro r hr := hc.1 _ _ _ _ h1
    have hsrc : L.lookup target = some (.adtState aid args sl) \/ (L.lookup target = some (.plain (.adt aid args)) /\ sl = plainSlots args 0 a.fields) := by
      cases tst with
      | adtState => cases hu; exact Or.inl ht
      | plain ty => cases ty with
        | adt id0 a0 => dsimp only [engUnpackAdt, engAdt] at hu; rw [engArrOpt_eq] at hu; cases h0 : arrGet? p.adts id0 with
          | none => simp only [h0] at hu; exact nomatch hu
          | some a' => simp only [h0] at hu; cases hu; rw [ha] at h0; cases h0; rw [engPlainSlots_eq]; exact Or.inr (And.intro ht rfl)
        | _ => exact nomatch hu
    exact Exists.intro r (.writeField hsrc ha hfi hv hr (beqErasedTy_eq _ _ (engKBool_t h2)))
  | subCoerce dst src targetTy =>
    dsimp only [cStmt] at h |-; cases hl : L.lookup src with | none => simp only [hl] at h; exact nomatch h | some st =>
    simp only [hl] at h |-; let .intro h1 h := engKAnd_t h; let .intro h2 h3 := engKAnd_t h
    let .intro r1 hr1 := cSlotsFit_sound hc st _ h1; let .intro r2 hr2 := hc.1 _ _ _ _ h2; let .intro r3 hr3 := hc.2.2.1 _ _ _ _ _ _ h3
    exact Exists.intro (max r1 (max r2 r3)) (.subCoerce hl (slotsFit_mono (by omega) hr1) (wf_mono (by omega) hr2)
      (And.intro (sub_mono (by omega) hr3) (implAnchor_of_erased ts)))
  | castPtr dst src targetTy =>
    dsimp only [cStmt] at h |-; cases hl : L.lookup src with | none => simp only [hl] at h; exact nomatch h | some st =>
    simp only [hl] at h |-; cases h1 : engAsRawPtr st.outerTy with | none => simp only [h1] at h; exact nomatch h | some p1 =>
    cases p1 with
    | mk m1 u =>
      simp only [h1] at h |-; cases h2 : engAsRawPtr targetTy with | none => simp only [h2] at h; exact nomatch h | some p2 =>
      cases p2 with
      | mk m2 v =>
        simp only [h2] at h |-
        have e1 := asRawPtr_eq h1; have e2 := asRawPtr_eq h2
        let .intro hm h := engKAnd_t h; let .intro hw h := engKAnd_t h; let .intro hs1 hs2 := engKAnd_t h
        have hmOk : m1 = m2 \/ (m1 = .mut /\ m2 = .imm) := match orB_true (engKBool_t hm) with
          | .inl x => Or.inl (beqMut_eq _ _ x) | .inr x => let .intro a b := andB_true x; Or.inr (And.intro (beqMut_eq _ _ a) (beqMut_eq _ _ b))
        let r2b := (c.wf G D targetTy (engKBool (engOrB (beqMut m1 m2) (engAndB (beqMut m1 .mut) (beqMut m2 .imm))) .stmtErr rem).rem).rem
        let .intro r1 hr1 := hc.1 _ _ _ _ hw; let .intro r2 hr2 := engNormOptTy_sound hc (G := G) (D := D) (t := u) (rem := r2b)
        let .intro r3 hr3 := engNormOptTy_sound hc (G := G) (D := D) (t := v) (rem := (engNormOptTy c G D u r2b).2); let .intro r4 hr4 := hc.2.2.1 _ _ _ _ _ _ hs1
        have hinv : exists r5, m2 = .mut -> SubTy p ts r5 G D .neg (engNormOptTy c G D v (engNormOptTy c G D u r2b).2).1 (engNormOptTy c G D u r2b).1 := by
          cases m2
          . exact Exists.intro 0 fun e => nomatch e
          . let .intro r5 hr5 := hc.2.2.1 _ _ _ _ _ _ hs2; exact Exists.intro r5 fun _ => hr5
        let .intro r5 hr5 := hinv; let R := max r1 (max r2 (max r3 (max r4 r5)))
        exact Exists.intro R (.castPtr hl e1 e2 (wf_mono (by omega) hr1) hmOk (hr2.imp id (norm_mono (by omega))) (hr3.imp id (norm_mono (by omega)))
          (sub_mono (by omega) hr4) fun e => sub_mono (by omega) (hr5 e))
  | call dstOpt callee args callArgs =>
    dsimp only [cStmt, engFn] at h |-; rw [engArrOpt_eq] at h |-
    cases hf : arrGet? p.fns callee with | none => simp only [hf] at h; exact nomatch h | some f =>
    simp only [hf] at h |-; let .intro h1 h := engKAnd_t h; let .intro h2 h := engKAnd_t h; let .intro h3 h4 := engKAnd_t h
    let .intro r1 hr1 := cArgsOk_sound hc h1
    let .intro r2 hr2 := rank_ent_of _ fun q m => let .intro k hk := engKAll_t h2 q m; hc.2.1 _ _ _ _ _ _ k hk
    let .intro r3 hr3 := listAll2_rank (P := fun r loc pty => exists st, L.lookup loc = some st /\ slotsFitOuter p ts r G D st /\ subAnchored p ts r G D st.outerTy (instTy args pty)) (fun _ _ _ _ hl (.intro st hx) => Exists.intro st (And.intro hx.1 (And.intro (slotsFit_mono hl hx.2.1) (subAnc_mono hl hx.2.2))))
      (listAll2_imp (fun loc pty (.intro k hk) => by
        cases hl : L.lookup loc with | none => simp only [hl] at hk; exact nomatch hk | some st =>
        simp only [hl] at hk; let .intro a b := engKAnd_t hk; let .intro ra hra := cSlotsFit_sound hc st _ a; let .intro rb hrb := hc.2.2.1 _ _ _ _ _ _ b
        exact Exists.intro (max ra rb) (Exists.intro st (And.intro rfl (And.intro (slotsFit_mono (by omega) hra) (And.intro (sub_mono (by omega) hrb) (implAnchor_of_erased ts)))))) (engKAll2_t h3))
    let .intro r4 hr4 := hc.1 _ _ _ _ h4; let R := max r1 (max r2 (max r3 r4))
    exact Exists.intro R (.call hf (argsOk_mono (fun _ => wf_mono (by omega)) hr1) (listAll_imp (fun _ => ent_mono (by omega)) hr2)
      (listAll2_imp (fun _ _ (.intro st hx) => Exists.intro st (And.intro hx.1 (And.intro (slotsFit_mono (by omega) hx.2.1) (subAnc_mono (by omega) hx.2.2)))) hr3) (wf_mono (by omega) hr4))
  | dynAnyDowncast dst src targetTy =>
    dsimp only [cStmt] at h |-; cases hl : L.lookup src with | none => simp only [hl] at h; exact nomatch h | some st =>
    simp only [hl] at h |-; cases hd : engAsDynLt st.outerTy with | none => simp only [hd] at h; exact nomatch h | some lObj =>
    simp only [hd] at h |-; have ed := asDynLt_eq hd
    let .intro ptr hptr := ed; let .intro h1 h := engKAnd_t h; let .intro h2 h3 := engKAnd_t h
    let .intro r1 hr1 := hc.1 _ _ _ _ h2; let .intro r2 hr2 := hc.2.1 _ _ _ _ _ _ _ h3
    exact Exists.intro (max r1 r2) (.dynAnyDowncast hl hptr (checkLtGe_sound (engKBool_t h1)) (wf_mono (by omega) hr1) (ent_mono (by omega) hr2))
  | dropLocal src =>
    dsimp only [cStmt] at h |-; cases hl : L.lookup src with | none => simp only [hl] at h; exact nomatch h | some st =>
    simp only [hl] at h |-; let .intro r hr := cSlotOk_sound hc st rem h; exact Exists.intro r (.dropLocal hl hr)
  | ret srcOpt =>
    dsimp only [cStmt] at h |-; cases srcOpt with
    | none => exact Exists.intro 0 (.ret trivial)
    | some src => cases hl : L.lookup src with | none => simp only [hl] at h; exact nomatch h | some st =>
      simp only [hl] at h |-; let .intro _ h2 := engKAnd_t h; let .intro r hr := hc.2.2.1 _ _ _ _ _ _ h2
      exact Exists.intro r (.ret (Exists.intro st (And.intro hl hr)))

private theorem cStmts_sound {p : Prog} {ts : TraitSystem p} {c : EngCore} (hc : ExCore p ts c) {G D rt} :
    forall ss L rem, (cStmts p c G D rt L rem ss).val = .t -> exists r, CheckStmts p ts r G D rt L ss
  | [], L, rem, h => let .intro r hr := cDropRem_sound hc G D L rem h; Exists.intro r (.nil hr)
  | s :: rest, L, rem, h => by
    dsimp only [cStmts] at h; cases hr : engIsRet s with
    | true =>
      simp only [hr] at h; let .intro h1 h2 := engKAnd_t h
      let .intro r1 hr1 := cStmt_sound hc h1; let .intro r2 hr2 := cDropRem_sound hc G D _ _ h2
      let .intro _ hsr := isRet_eq hr; subst hsr; exact Exists.intro (max r1 r2) (.retStop (checkStmt_mono (by omega) hr1) (dropRem_mono (by omega) hr2))
    | false =>
      simp only [hr] at h; let .intro h1 h2 := engKAnd_t h
      let .intro r1 hr1 := cStmt_sound hc h1; let .intro r2 hr2 := cStmts_sound hc rest _ _ h2
      exact Exists.intro (max r1 r2) (.cons (checkStmt_mono (by omega) hr1) (checkStmts_mono (by omega) hr2))

theorem arrGet_of_all {a : Type} {arr : Array a} {d : a} {f : Nat -> a -> Nat -> KRes}
    (h : forall k, 0 <= k -> k < 0 + arr.size -> exists r, (f k (arr.getD k d) r).val = .t) (i : Nat) (x : a) (hg : arrGet? arr i = some x) : exists r, (f i x r).val = .t := by
  dsimp only [arrGet?] at hg; split at hg
  . rename_i hlt; cases hg; have := h i (Nat.zero_le i) (by omega); simp only [Array.getD, hlt, dite_true] at this; exact this
  . exact nomatch hg
private theorem cFn_sound {p : Prog} {ts : TraitSystem p} {cf : EngCore} (hcf : ExCore p ts cf) {fid f rem}
    (hg : arrGet? p.fns fid = some f) (h : (cFn p cf f rem).val = .t) : ValidFn p ts fid := by
  dsimp only [ValidFn]; rw [hg]; dsimp only [cFn] at h
  have h' := engNoImp_t h; rw [engCollectBorrowLts_eq, engMaxSucc_eq, engImpliedFnBounds_eq, engFrameDelta_eq, engInitFnLocals_eq] at h'
  let .intro h1 h' := engKAnd_t h'; let .intro h2 h3 := engKAnd_t h'
  let .intro r1 hr1 := rank_wf_of _ fun pt m => let .intro k hk := engKAll_t (engKSetCode_t h1) pt m; hcf.1 _ _ _ k hk
  let .intro r2 hr2 := hcf.1 _ _ _ _ (engKSetCode_t h2); let .intro r3 hr3 := cStmts_sound hcf f.body _ _ h3
  exact Exists.intro (max r1 (max r2 r3)) (And.intro (listAll_imp (fun _ => wf_mono (by omega)) hr1)
    (And.intro (wf_mono (by omega) hr2) (checkStmts_mono (by omega) hr3)))
private theorem cObWith_sound {p : Prog} {ts : TraitSystem p} {res : EngResolver}
    {toId : Nat -> Ty -> List GenericArg -> ts.ImplId} (hrs : ResolverSound p ts res toId)
    {c cf : EngCore} (hc : ExCore p ts c) (hcf : ExCore p ts cf) {coh : KRes}
    (hcoh : CoherentTraitSystem p ts) {ob : Obligation} {rem : Nat} (h : (cObWith p res c cf coh ob rem).val = .t) : ValidOb p ts ob := by
  cases ob with
  | outlivesLt | outlivesTy | traitBound => exact hc.2.1 _ _ _ _ _ _ _ (engNoImp_t h)
  | wf => exact hc.1 _ _ _ _ (engNoImp_t h)
  | subTy => exact hc.2.2.1 _ _ _ _ _ _ (engNoImp_t h)
  | checkCoherence _ => exact hcoh
  | normalize _ _ _ _ _ _ exp =>
    have h' := engNoImp_t h; split at h'
    . exact nomatch h'
    . exact nomatch h'
    . rename_i u _ hn; let .intro r hr := hc.2.2.2 _ _ _ _ _ _ _ hn
      exact Exists.intro r (Exists.intro u (And.intro hr (by cases exp with | none => trivial | some x => exact beqTy_eq u x (engKBool_t h'))))
  | selectImpl e s tr ta =>
    have h' := (engKAnd_t (engNoImp_t h)).2
    cases hres : res.resolve (Ctx.ofArities e.arityLt e.arityTy false) e.assumptions .soundness s tr ta with
    | none => simp only [hres] at h'; exact nomatch h'
    | some ii =>
    simp only [hres, engImpl, engArrOpt_eq] at h'; cases hi : arrGet? p.impls ii with | none => simp only [hi] at h'; exact nomatch h' | some im =>
    simp only [hi] at h'; split at h'
    . rename_i ls tys _ hm; let .intro r hr := engMatchImpl_sound hc hm
      exact And.intro hcoh (Exists.intro (toId ii s ta) (Exists.intro r (Exists.intro ii (Exists.intro im (Exists.intro ls (Exists.intro tys (And.intro (hrs.1 _ _ _ _ _ _ ii hres) (And.intro hi hr))))))))
    . exact nomatch h'
    . exact nomatch h'
  | checkDrop aid =>
    dsimp only [cObWith, ValidOb, engAdt] at h |-; rw [engArrOpt_eq] at h
    cases ha : arrGet? p.adts aid with | none => simp only [ha] at h; exact nomatch h | some a =>
    simp only [ha] at h |-; have h' := engNoImp_t h; rw [engFrameDelta_eq, engSelfArgs_eq] at h'; exact cDropImpl_sound hcf h'
  | checkFn fid =>
    dsimp only [cObWith, ValidOb, engFn] at h |-; rw [engArrOpt_eq] at h
    cases hf : arrGet? p.fns fid with | none => simp only [hf] at h; exact nomatch h | some f =>
    simp only [hf] at h
    have hlt : fid < p.fns.size := by dsimp only [arrGet?] at hf; split at hf; assumption; exact nomatch hf
    exact And.intro hlt (cFn_sound hcf hf h)

theorem validProg_of_checks_with {p : Prog} {ts : TraitSystem p} {res : EngResolver}
    {toId : Nat -> Ty -> List GenericArg -> ts.ImplId} (hrs : ResolverSound p ts res toId)
    {core coreFn : EngCore} (hc : ExCore p ts core) (hcf : ExCore p ts coreFn)
    {rCoh : KRes} {rem : Nat} (hCoh : CoherentTraitSystem p ts)
    (hfin : (let r1 := engCheckArr p.adts engDAdt (fun _ a r => cAdt core a r) 0 rem rCoh p.adts.size
      let r2 := engCheckArr p.traits engDTrait (fun _ t r => cTrait p core t r) 0 r1.rem r1 p.traits.size
      let r3 := engCheckArr p.impls engDImpl (fun _ im r => cImpl p core im r) 0 r2.rem r2 p.impls.size
      let r4 := engCheckArr p.opaques engDOpaq (fun i o r => cOpaque core i o r) 0 r3.rem r3 p.opaques.size
      let r5 := engCheckArr p.consts engDConst (fun _ c r => cConst core c r) 0 r4.rem r4 p.consts.size
      let r6 := engCheckArr p.fns engDFn (fun _ fn r => cFn p coreFn fn r) 0 r5.rem r5 p.fns.size
      (engCheckObsWith p res core coreFn rCoh r6.rem r6 [] p.obligations).1).val = .t) :
    ValidProg p ts := by
  let .intro h6 hObs := engCheckObsWith_t _ _ _ _ _ _ _ _ _ hfin
  let .intro h5 hFns := engCheckArr_t _ _ _ _ _ _ _ h6
  let .intro h4 hCst := engCheckArr_t _ _ _ _ _ _ _ h5
  let .intro h3 hOpq := engCheckArr_t _ _ _ _ _ _ _ h4
  let .intro h2 hImp := engCheckArr_t _ _ _ _ _ _ _ h3
  let .intro h1 hTrs := engCheckArr_t _ _ _ _ _ _ _ h2
  let .intro _ hAdt := engCheckArr_t _ _ _ _ _ _ _ h1
  refine And.intro hCoh (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
  . intro aid; dsimp only [ValidAdt]; cases hg : arrGet? p.adts aid with | none => trivial | some a =>
      let .intro _ ha := arrGet_of_all hAdt aid a hg; have ha' := engNoImp_t ha; rw [engExtractRefWfTys_eq] at ha'
      exact rank_wf_of _ fun t m => let .intro k hk := engKAll_t (engKSetCode_t ha') t m; hc.1 _ _ _ k hk
  . intro tid; dsimp only [ValidTrait]; cases hg : arrGet? p.traits tid with | none => trivial | some tr =>
      let .intro _ ht := arrGet_of_all hTrs tid tr hg; have ht' := engNoImp_t ht
      refine listAll_rank (fun _ _ sup hl hs => by cases sup; let .intro st hst := hs; exact Exists.intro st (And.intro hst.1 (argsOk_mono (fun _ => wf_mono hl) hst.2))) fun sup m => ?_
      cases sup with | mk bd sid sa _ =>
      let .intro k hk := engKAll_t ht' _ m; dsimp only [engTrait] at hk; rw [engArrOpt_eq] at hk
      cases hs : arrGet? p.traits sid with | none => simp only [hs] at hk; exact nomatch hk | some st =>
      simp only [hs, engOpenEnv_eq] at hk; let .intro r hr := cArgsOk_sound hc hk; exact Exists.intro r (Exists.intro st (And.intro hs hr))
  . intro iid; dsimp only [ValidImpl]; cases hg : arrGet? p.impls iid with | none => trivial | some im =>
      let .intro _ hi := arrGet_of_all hImp iid im hg; have hi' := engNoImp_t hi; dsimp only [engTrait] at hi'; rw [engArrOpt_eq] at hi'
      cases ht : arrGet? p.traits im.traitId with | none => simp only [ht] at hi'; exact nomatch hi' | some tr =>
      simp only [ht, engExtractRefWfTys_eq] at hi'; let .intro a1 hi' := engKAnd_t hi'; let .intro a2 a3 := engKAnd_t hi'
      let .intro r1 hr1 := hc.1 _ _ _ _ a1; let .intro r2 hr2 := cArgsOk_sound hc a2
      let D := im.clauses ++ extractRefWfTys (im.selfTy :: argsTys im.targs)
      let .intro r3 hr3 := listAll_rank (P := fun r ab =>
        match ab with
        | ImplAssocBind.mk aid gl gt rhs _ =>
          exists ad, listGetOpt tr.assocs aid = some ad /\ gl = ad.arityLt /\ gt = ad.arityTy /\
            let Ga := Ctx.ofArities (im.arityLt + gl) (im.arityTy + gt) false
            let gatLts := argsLts im.targs ++ fvars (rangeList im.arityLt gl)
            let gatTys := traitSubstTys im.selfTy im.targs ++ (rangeList im.arityTy gt).map Ty.tvar
            let Da := D ++ substItemPreds gatLts gatTys ad.gatClauses
            HasWf p ts r Ga Da rhs /\
            listAll (fun ib => Entails p ts r Ga Da .soundness
              (replaceProjPred im.selfTy im.traitId im.targs aid rhs (substItemPred gatLts gatTys ib))) ad.itemBounds)
        (fun _ _ ab hl hab => by cases ab; let .intro ad had := hab; exact Exists.intro ad (And.intro had.1 (And.intro had.2.1 (And.intro had.2.2.1 (And.intro (wf_mono hl had.2.2.2.1) (listAll_imp (fun _ => ent_mono hl) had.2.2.2.2))))))
        (xs := im.abinds) fun ab m => by
        cases ab with | mk aid gl gt rhs isDef =>
        let .intro k hk := engKAll_t a3 _ m; rw [engGetOpt_eq] at hk
        cases had : listGetOpt tr.assocs aid with | none => simp only [had] at hk; exact nomatch hk | some ad =>
        simp only [had] at hk; cases hb : engAndB (Nat.beq gl ad.arityLt) (Nat.beq gt ad.arityTy) with | false => simp only [hb] at hk; exact nomatch hk | true =>
        simp only [hb] at hk; let .intro e1 e2 := andB_true hb; have hk' := engNoImp_t hk; rw [engFvars_eq, engMap_eq] at hk'
        let .intro hw hib := engKAnd_t hk'
        let .intro rw0 hrw := hc.1 _ _ _ _ hw
        let .intro rib hrib := rank_ent_of _ fun ib mib => let .intro j hj := engKAll_t (engKSetCode_t hib) ib mib; hc.2.1 _ _ _ _ _ _ j hj
        exact Exists.intro (max rw0 rib) (Exists.intro ad (And.intro had (And.intro (Nat.eq_of_beq_eq_true e1) (And.intro (Nat.eq_of_beq_eq_true e2)
          (And.intro (wf_mono (by omega) hrw) (listAll_imp (fun _ => ent_mono (by omega)) hrib))))))
      let R := max r1 (max r2 r3)
      exact Exists.intro R (Exists.intro tr (And.intro ht (And.intro (wf_mono (by omega) hr1) (And.intro (argsOk_mono (fun _ => wf_mono (by omega)) hr2)
        (listAll_imp (fun ab hab => by cases ab; let .intro ad had := hab; exact Exists.intro ad (And.intro had.1 (And.intro had.2.1 (And.intro had.2.2.1 (And.intro (wf_mono (by omega) had.2.2.2.1) (listAll_imp (fun _ => ent_mono (by omega)) had.2.2.2.2)))))) hr3)))))
  . intro oid; dsimp only [ValidOpaque]; cases hg : arrGet? p.opaques oid with | none => trivial | some o =>
      let .intro _ ho := arrGet_of_all hOpq oid o hg; dsimp only [cOpaque] at ho
      cases hil : o.isInline with
      | true => simp only [hil, ite_true]
      | false =>
        simp only [hil] at ho; simp only [hil, Bool.false_eq_true, ite_false]; rw [engSelfArgs_eq, engMap_eq] at ho
        let .intro a1 ho := engKAnd_t ho; let .intro a2 a3 := engKAnd_t ho
        let .intro r1 hr1 := hc.1 _ _ _ _ (engKSetCode_t a1)
        let .intro r2 hr2 := rank_ent_of _ fun lo m => let .intro k hk := engKAll_t (engKSetCode_t a2) lo m; hc.2.1 _ _ _ _ _ _ k hk
        let .intro r3 hr3 := rank_ent_of _ fun pt m => let .intro k hk := engKAll_t (engKSetCode_t a3) pt m; hc.2.1 _ _ _ _ _ _ k hk
        exact Exists.intro (max r1 (max r2 r3)) (And.intro (wf_mono (by omega) hr1) (And.intro (listAll_imp (fun _ => ent_mono (by omega)) hr2) (listAll_imp (fun _ => ent_mono (by omega)) hr3)))
  . intro cid; dsimp only [ValidConst]; cases hg : arrGet? p.consts cid with | none => trivial | some cd =>
      let .intro _ hc0 := arrGet_of_all hCst cid cd hg; exact hc.1 _ _ _ _ (engNoImp_t hc0)
  . intro fid; cases hg : arrGet? p.fns fid with
    | none => dsimp only [ValidFn]; rw [hg]; trivial
    | some fn => let .intro _ hf := arrGet_of_all hFns fid fn hg; exact cFn_sound hcf hg hf
  . intro ob m; let .intro _ hob := hObs ob m; exact cObWith_sound hrs hc hcf hCoh hob

/-- Fail-closed zero-fuel guarantee: `checkProg 0 p` always returns `.error .fuelExhausted`. -/
theorem checkProg_zero_err (p : Prog) : checkProg 0 p = .error .fuelExhausted := rfl

/-- End-to-end checker soundness: any program accepted by `checkProg` satisfies `ValidProg`. -/
theorem checker_sound (fuel : Nat) (p : Prog) (h : checkProg fuel p = .ok ()) :
    ValidProg p (defaultTraitSystem p) := by
  cases fuel with
  | zero => exact nomatch h
  | succ f =>
    dsimp only [checkProg] at h
    cases hok : (checkProgDetailed (f + 1) p).ok with
    | false =>
      simp only [hok] at h
      cases hfe : (checkProgDetailed (f + 1) p).fuelExhausted with
      | true => simp only [hfe] at h; exact nomatch h
      | false => simp only [hfe] at h; cases hre : (checkProgDetailed (f + 1) p).reason <;> simp only [hre] at h <;> exact nomatch h
    | true =>
      dsimp only [checkProgDetailed] at hok
      have k3pos : forall k : K3, K3.collapse .pos k = true -> k = .t := by intro k hk; cases k <;> first | rfl | cases hk
      have hfin := k3pos _ hok
      exact validProg_of_checks_with (defaultResolverSound p)
        (engCoreLoop_sound p false (engNatMin (f + 1) 256))
        (engCoreLoop_sound p true (engNatMin (f + 1) 256))
        (coherentTraitSystem_of_ts (defaultTraitSystem p)) hfin

end MiniRustTy
