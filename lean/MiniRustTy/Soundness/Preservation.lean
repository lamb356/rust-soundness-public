/-
  MiniRustTy.Soundness.Preservation
  Preservation theorem (Theorem 6) covering all 13 Stmt constructors:
  letVar, borrow, construct, readLocal, projectField, readConst (#164506),
  writeField (covariance narrowing #164250), subCoerce, castPtr (#165174),
  call, dynAnyDowncast, dropLocal (#164250), and ret.
  Pure core Lean v4.34.0 (pure ASCII, LF-only, 0 sorry, zero Mathlib).
-/
import MiniRustTy.Poset
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.Variance
import MiniRustTy.TraitSystem
import MiniRustTy.Rules
import MiniRustTy.Semantics
import MiniRustTy.Soundness.Retag

namespace MiniRustTy

private theorem localWf_of_val {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} {v : RVal} {t : Ty} (h : ValWf P ts M rho now st v t) :
    LocalStateWf P ts M rho now st (.plain t) v := by
  dsimp only [LocalStateWf]; unfold LocalStateWfAux; exact h

private theorem val_of_localWf {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} {v : RVal} {t : Ty} (h : LocalStateWf P ts M rho now st (.plain t) v) :
    ValWf P ts M rho now st v t := by
  dsimp only [LocalStateWf] at h; unfold LocalStateWfAux at h; exact h

/-! 5. `erasedCompat`, `RetagCov`, `TyRel`, variance-sound retagging, and `SubTy` -/

private theorem beqErasedTy_prim_refl : forall p : Prim, beqErasedTy (.prim p) (.prim p) = true
  | .i32 | .bool | .unit | .str => rfl

theorem erasedCompat_refl (P : Prog) (dir : Nat) : forall e, erasedCompat P dir e e = true
  | .prim p => beqErasedTy_prim_refl p
  | .tvar _ | .adt .. | .fnPtr .. | .opaqueRef .. | .closureRef .. => Nat.beq_refl _
  | .ref .imm u | .rawPtr .imm u => by dsimp [erasedCompat, mutEqSem]; rw [erasedCompat_refl P dir u]; rfl
  | .ref .mut u | .rawPtr .mut u => by dsimp [erasedCompat, mutEqSem]; rw [erasedCompat_refl P 2 u]; rfl
  | .dynTrait t _ _ => by
    dsimp [erasedCompat]; cases dir with
    | zero => exact decSuper_refl P t
    | succ d => cases d with | zero => exact decSuper_refl P t | succ _ => rw [decSuper_refl P t]; rfl
  | .proj .. => rfl

theorem erasedCompat_inv_of (P : Prog) (e1 e2 : ErasedTy)
    (h1 : erasedCompat P 0 e1 e2 = true) (h2 : erasedCompat P 0 e2 e1 = true) :
    erasedCompat P 2 e1 e2 = true := by
  cases e1 with
  | proj _ _ _ _ _ => rfl
  | ref m1 u1 =>
    cases e2 with
    | proj _ _ _ _ _ => rfl
    | ref m2 u2 =>
      cases m1 <;> cases m2
      . dsimp [erasedCompat, mutEqSem] at h1 h2; dsimp [erasedCompat, mutEqSem]
        simp only [Bool.true_and] at h1 h2; simp only [Bool.true_and]; exact erasedCompat_inv_of P u1 u2 h1 h2
      . exact nomatch h1
      . exact nomatch h1
      . exact h1
    | _ => exact nomatch h1
  | rawPtr m1 u1 =>
    cases e2 with
    | proj _ _ _ _ _ => rfl
    | rawPtr m2 u2 =>
      cases m1 <;> cases m2
      . dsimp [erasedCompat, mutEqSem] at h1 h2; dsimp [erasedCompat, mutEqSem]
        simp only [Bool.true_and] at h1 h2; simp only [Bool.true_and]; exact erasedCompat_inv_of P u1 u2 h1 h2
      . exact nomatch h1
      . exact nomatch h1
      . exact h1
    | _ => exact nomatch h1
  | dynTrait _ _ _ =>
    cases e2 with
    | proj _ _ _ _ _ => rfl
    | dynTrait _ _ _ => simp only [erasedCompat] at h1 h2; simp only [erasedCompat, h1, h2]; rfl
    | _ => exact nomatch h1
  | _ => cases e2 <;> exact h1

private theorem rvalDepth_cons (aid : AdtId) (a : List ErasedArg) (x : Prod FieldId RVal) (r : List (Prod FieldId RVal)) :
    rvalDepth (.adt aid a (x :: r)) = 1 + rvalDepthList (x :: r) := rfl

private theorem rvalDepthList_cons (fi : FieldId) (fv : RVal) (r : List (Prod FieldId RVal)) :
    rvalDepthList ((fi, fv) :: r) = Nat.max (rvalDepth fv) (rvalDepthList r) := by
  conv => lhs; unfold rvalDepthList
  cases fv with | adt _ _ l => cases l <;> rfl | _ => rfl

private theorem rvalDepth_cons_le (fi : FieldId) (fv : RVal) (r : List (Prod FieldId RVal)) :
    rvalDepth fv <= rvalDepthList ((fi, fv) :: r) /\ rvalDepthList r <= rvalDepthList ((fi, fv) :: r) := by
  rw [rvalDepthList_cons]; exact And.intro (Nat.le_max_left ..) (Nat.le_max_right ..)

def RetagCov (P : Prog) (ts : TraitSystem P) (M : Poset) (rho : Val M) (now : M.Carrier)
    (d : Nat) (t1 t2 : Ty) : Prop :=
  erasedCompat P 0 (eraseTy t1) (eraseTy t2) = true /\
  (forall k, k <= d -> tyHeadsOk P t2 -> forall st v, StoreBounds st -> rvalDepth v <= k ->
    ValWf P ts M rho now st v t1 ->
    Exists fun st' => Exists fun v' =>
      retagRValAux P ts st k v (eraseTy t2) = .ok (st', v') /\
      StoreExt st st' /\ ValWf P ts M rho now st' v' t2 /\ rvalDepth v' <= k)

def TyRel (P : Prog) (ts : TraitSystem P) (M : Poset) (rho : Val M) (now : M.Carrier)
    (amb : Variance) (d : Nat) (t1 t2 : Ty) : Prop :=
  match amb with
  | .bivar => True | .cov => RetagCov P ts M rho now d t1 t2
  | .contra => RetagCov P ts M rho now d t2 t1
  | .inv => RetagCov P ts M rho now d t1 t2 /\ RetagCov P ts M rho now d t2 t1

def LtRel (M : Poset) (amb : Variance) (x y : M.Carrier) : Prop :=
  match amb with | .bivar => True | .cov => M.ge x y | .contra => M.ge y x | .inv => M.ge x y /\ M.ge y x

private theorem retagCov_mono_d {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {d1 d2 : Nat} (hle : d1 <= d2) {t1 t2 : Ty} (h : RetagCov P ts M rho now d2 t1 t2) :
    RetagCov P ts M rho now d1 t1 t2 :=
  And.intro h.1 fun k hk => h.2 k (Nat.le_trans hk hle)

private theorem tyRel_mono_d {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {amb : Variance} {d1 d2 : Nat} (hle : d1 <= d2) {t1 t2 : Ty} (h : TyRel P ts M rho now amb d2 t1 t2) :
    TyRel P ts M rho now amb d1 t1 t2 := by
  cases amb with
  | bivar => exact trivial
  | cov => exact retagCov_mono_d hle h
  | contra => exact retagCov_mono_d hle h
  | inv => exact And.intro (retagCov_mono_d hle h.1) (retagCov_mono_d hle h.2)

private theorem ltRel_weaken {M : Poset} {a b : Variance} (hle : varLe a b) {x y} (h : LtRel M a x y) : LtRel M b x y := by
  cases a <;> cases b <;> simp_all [varLe, Variance.glb, LtRel]

private theorem tyRel_weaken {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {a b : Variance} (hle : varLe a b) {d t1 t2} (h : TyRel P ts M rho now a d t1 t2) : TyRel P ts M rho now b d t1 t2 := by
  cases a <;> cases b <;> simp_all [varLe, Variance.glb, TyRel]

private theorem tyRel_flip {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {a : Variance} {d t1 t2} (h : TyRel P ts M rho now a d t1 t2) : TyRel P ts M rho now a.flip d t2 t1 := by
  cases a with
  | bivar => exact trivial
  | cov => exact h
  | contra => exact h
  | inv => exact And.intro h.2 h.1

private theorem ltRel_flip {M : Poset} {a : Variance} {x y} (h : LtRel M a x y) : LtRel M a.flip y x := by
  cases a with
  | bivar => exact trivial
  | cov => exact h
  | contra => exact h
  | inv => exact And.intro h.2 h.1

private theorem retagFieldsAux_plain {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {k : Nat} (ft : List Ty) (asA asB : List GenericArg)
    (hrc : forall fi raw, listGetSem ft fi = some raw -> RetagCov P ts M rho now k (instTy asA raw) (instTy asB raw))
    (hhd : forall fi raw, listGetSem ft fi = some raw -> tyHeadsOk P (instTy asB raw)) :
    forall (fs : List (Prod FieldId RVal)) (s0 : Store M),
      StoreBounds s0 -> rvalDepthList fs <= k -> PlainFieldsWf P ts M rho now s0 ft asA fs ->
      Exists fun s' => Exists fun fs' =>
        retagFieldsAux P ts s0 k ft (erasedArgsTys (eraseArgs asB)) fs = .ok (s', fs') /\
        StoreExt s0 s' /\ PlainFieldsWf P ts M rho now s' ft asB fs' /\ rvalDepthList fs' <= k
  | [], s0, hs0, _, _ =>
    Exists.intro s0 (Exists.intro [] (And.intro (by unfold retagFieldsAux; rfl) (And.intro (StoreExt.refl hs0) (And.intro trivial (by unfold rvalDepthList; exact Nat.zero_le _)))))
  | (fi, fv) :: qr, s0, hs0, hdq, hpw => by
    have hds := rvalDepth_cons_le fi fv qr
    unfold retagFieldsAux
    cases hraw : listGetSem ft fi with
    | none =>
      cases retagFieldsAux_plain ft asA asB hrc hhd qr s0 hs0 (Nat.le_trans hds.2 hdq) hpw.2 with
      | intro s' h1 => cases h1 with | intro r' h2 =>
      rw [h2.1]
      refine Exists.intro s' (Exists.intro ((fi, fv) :: r') (And.intro rfl (And.intro h2.2.1
        (And.intro (And.intro (fun _ hr => by rw [hraw] at hr; exact nomatch hr) h2.2.2.1) ?_))))
      rw [rvalDepthList_cons]; exact Nat.max_le.mpr (And.intro (Nat.le_trans hds.1 hdq) h2.2.2.2)
    | some raw =>
      dsimp only; rw [substErasedTy_instTy]
      cases (hrc fi raw hraw).2 k (Nat.le_refl k) (hhd fi raw hraw) s0 fv hs0 (Nat.le_trans hds.1 hdq) (hpw.1 raw hraw) with
      | intro s1 h1 => cases h1 with | intro fv' h2 =>
      rw [h2.1]; dsimp only
      have hpw_r := plainFieldsWf_ext h2.2.1.2.2.1 ft asA qr hpw.2
      cases retagFieldsAux_plain ft asA asB hrc hhd qr s1 h2.2.1.2.1 (Nat.le_trans hds.2 hdq) hpw_r with
      | intro s2 h3 => cases h3 with | intro r' h4 =>
      rw [h4.1]; dsimp only
      refine Exists.intro s2 (Exists.intro ((fi, fv') :: r') (And.intro rfl (And.intro (h2.2.1.trans h4.2.1)
        (And.intro (And.intro (fun raw' hr' => by rw [hraw] at hr'; cases Option.some.inj hr'; exact valWf_ext h4.2.1.2.2.1 fv' _ h2.2.2.1) h4.2.2.1) ?_))))
      rw [rvalDepthList_cons]; exact Nat.max_le.mpr (And.intro h2.2.2.2 h4.2.2.2)

private theorem retagCov_of_adt {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (hP : ValidProg P ts) {d : Nat} (aid : AdtId) (args1 args2 : List GenericArg)
    (hfields : aid < P.adts.size -> forall k, k + 1 <= d ->
      forall fi raw, listGetSem (P.adts.getD aid default).fields fi = some raw ->
        RetagCov P ts M rho now k (instTy args1 raw) (instTy args1 raw) /\
        RetagCov P ts M rho now k (instTy args1 raw) (instTy args2 raw)) :
    RetagCov P ts M rho now d (.adt aid args1) (.adt aid args2) := by
  refine And.intro (Nat.beq_refl aid) fun k hk ht2 st v hb hd hv => ?_
  have hva := valWf_erased v (.adt aid args1) hv
  cases v with
  | adt i1 a1 fvs =>
    have hp := ErasedTy.adt.inj hva.1; cases hp.1; cases hp.2
    cases fvs with
    | nil =>
      dsimp only [eraseTy]; unfold retagRValAux; simp only [Nat.beq_refl, ite_true]
      exact Exists.intro st (Exists.intro _ (And.intro rfl (And.intro (StoreExt.refl hb) (And.intro (And.intro rfl (And.intro ht2 trivial)) (Nat.zero_le _)))))
    | cons p rest =>
      cases k with
      | zero => rw [rvalDepth_cons] at hd; omega
      | succ k' =>
        have hdl : rvalDepthList (p :: rest) <= k' := by rw [rvalDepth_cons] at hd; omega
        have hf := hfields ht2.1 k' hk
        have hh1 : forall fi raw, listGetSem (P.adts.getD aid default).fields fi = some raw -> tyHeadsOk P (instTy args1 raw) := fun _ _ hr => validProg_field_headsOk hP hva.2.1 hva.2.2 hr
        have hh2 : forall fi raw, listGetSem (P.adts.getD aid default).fields fi = some raw -> tyHeadsOk P (instTy args2 raw) := fun _ _ hr => validProg_field_headsOk hP ht2.1 ht2.2 hr
        cases retagFieldsAux_plain _ args1 args1 (fun fi raw hr => (hf fi raw hr).1) hh1 (p :: rest) st hb hdl hv.2.2 with
        | intro s1 r1 => cases r1 with | intro f1 p1 =>
        cases retagFieldsAux_plain _ args1 args2 (fun fi raw hr => (hf fi raw hr).2) hh2 f1 s1 p1.2.1.2.1 p1.2.2.2 p1.2.2.1 with
        | intro s2 r2 => cases r2 with | intro f2 p2 =>
        dsimp only [eraseTy]; unfold retagRValAux; simp only [Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ite_false, p1.1, p2.1]
        refine Exists.intro s2 (Exists.intro (.adt aid (eraseArgs args2) f2)
          (And.intro rfl (And.intro (p1.2.1.trans p2.2.1) (And.intro (And.intro rfl (And.intro ht2 p2.2.2.1)) ?_))))
        cases f2 with | nil => exact Nat.zero_le _ | cons _ _ => rw [rvalDepth_cons]; omega
  | _ => exact False.elim (by dsimp [RVal.erasedTy, eraseTy] at hva; exact nomatch hva.1)

private theorem retagCov_ref {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (hP : ValidProg P ts) {d : Nat} {l1 l2 : Lt} {m : Mut} {u1 u2 : Ty}
    (hl : M.ge (evalLt rho l1) (evalLt rho l2))
    (hu : erasedCompat P (match m with | .imm => 0 | .mut => 2) (eraseTy u1) (eraseTy u2) = true) :
    RetagCov P ts M rho now d (.ref l1 m u1) (.ref l2 m u2) := by
  have hcomp : erasedCompat P 0 (.ref m (eraseTy u1)) (.ref m (eraseTy u2)) = true := by
    cases m <;> simp [erasedCompat, mutEqSem, hu]
  refine And.intro hcomp fun k _ ht2 st v hb hd hv => ?_
  have hva := valWf_erased v (.ref l1 m u1) hv
  match v, hv, hva with
  | .ref a m1 eu1, hv, hva =>
    have hp := ErasedTy.ref.inj hva.1; cases hp.1; cases hp.2
    have hpin : checkPinCompat ts st a (.ref m (eraseTy u1)) (.ref m (eraseTy u2)) = true := by
      dsimp [checkPinCompat]
      cases hpi : st.pinImpl a with
      | none => rfl
      | some tag => cases hv.2.2.2.2.2 tag.1 tag.2.1 tag.2.2 hpi with | intro _ hid => simp only [hid.1, hcomp]; rfl
    dsimp only [eraseTy]; unfold retagRValAux; simp only [hv.2.2.1, hpin, hcomp, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    refine Exists.intro st (Exists.intro (.ref a m (eraseTy u2)) (And.intro rfl (And.intro (StoreExt.refl hb)
      (And.intro (And.intro rfl (And.intro ht2 (And.intro hv.2.2.1 (And.intro (M.trans _ _ _ hv.2.2.2.1 hl) (And.intro hv.2.2.2.2.1 ?_))))) hd))))
    intro tr origTy targs hpi
    cases hv.2.2.2.2.2 tr origTy targs hpi with | intro id hid =>
    exact Exists.intro id (And.intro hid.1 fun her id2 hid2 =>
      hP.1.2 Ctx.empty [] origTy (.ref l2 m u2) tr targs id id2 her hid.1 hid2)
  | .prim _, _, h | .ptr _ _ _, _, h | .adt _ _ _, _, h | .dyn _ _ _ _, _, h
  | .fnPtr _ _, _, h | .opaque _ _, _, h | .closure _ _, _, h | .tvar _, _, h | .proj _ _ _ _ _, _, h => cases h.1

private theorem retagCov_rawPtr {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {d : Nat} {m : Mut} {u1 u2 : Ty}
    (hu : erasedCompat P (match m with | .imm => 0 | .mut => 2) (eraseTy u1) (eraseTy u2) = true) :
    RetagCov P ts M rho now d (.rawPtr m u1) (.rawPtr m u2) := by
  have hcomp : erasedCompat P 0 (.rawPtr m (eraseTy u1)) (.rawPtr m (eraseTy u2)) = true := by
    cases m <;> simp [erasedCompat, mutEqSem, hu]
  refine And.intro hcomp fun _ _ ht2 st v hb hd hv => ?_
  have hva := valWf_erased v (.rawPtr m u1) hv
  cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
  have hp := ErasedTy.rawPtr.inj hva.1; cases hp.1; cases hp.2
  dsimp only [eraseTy]; unfold retagRValAux; simp only [hcomp, ite_true]
  exact Exists.intro st (Exists.intro _ (And.intro rfl (And.intro (StoreExt.refl hb) (And.intro (And.intro rfl ht2) hd))))

private theorem retagCov_dyn {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {d : Nat} {p1 p2 : PolyTraitRef} {l1 l2 : Lt}
    (hds : decSuper P p1.traitId p2.traitId = true) (hl : M.ge (evalLt rho l1) (evalLt rho l2)) :
    RetagCov P ts M rho now d (.dynTrait p1 l1) (.dynTrait p2 l2) := by
  cases p1 with | mk b1 t1 a1 ab1 =>
  cases p2 with | mk b2 t2 a2 ab2 =>
  refine And.intro hds fun _ _ ht2 st v hb _ hv => ?_
  have hva := valWf_erased v (.dynTrait (.mk b1 t1 a1 ab1) l1) hv
  cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
  cases (ErasedTy.dynTrait.inj hva.1).1
  rename_i a _
  let rr := allocCell st (st.allocReg a) (st.heap a) (some (t2, (eraseArgs a2, eraseABinds ab2)))
  have hc := allocCell_ext st (st.allocReg a) (st.heap a) (some (t2, (eraseArgs a2, eraseABinds ab2))) hb
  refine Exists.intro rr.1 (Exists.intro (.dyn rr.2 t2 (eraseArgs a2) (eraseABinds ab2)) (And.intro ?_ (And.intro hc.1
    (And.intro (And.intro rfl (And.intro ht2 (And.intro hc.2.1
      (And.intro (by rw [hc.2.2.1]; exact M.trans _ _ _ hv.2.2.2.1 hl) hc.2.2.2.1)))) (Nat.zero_le _)))))
  have hds' : decSuper P t1 t2 = true := hds
  dsimp only [eraseTy]; unfold retagRValAux
  simp only [hv.2.2.1, hv.2.2.2.2, Nat.beq_refl, hds', Bool.not_true, Bool.false_eq_true, Bool.and_self, ite_false, ite_true]; rfl

private theorem retagCov_proj_l {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (d : Nat) (s : Ty) (tr : TraitId) (ta : List GenericArg) (a : AssocId) (ga : List GenericArg) (t2 : Ty) :
    RetagCov P ts M rho now d (.proj s tr ta a ga) t2 := by
  refine And.intro rfl fun _ _ ht2 st v hb _ hv => ?_
  have hva := valWf_erased v (.proj s tr ta a ga) hv
  cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
  have ha := allocDefault_ok (ts := ts) (rho := rho) (now := now) hb ht2
  exact Exists.intro _ (Exists.intro _ (And.intro (by unfold retagRValAux; rfl) (And.intro ha.1 (And.intro ha.2.1 (by rw [ha.2.2]; exact Nat.zero_le _)))))

private theorem retagCov_proj_r {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (d : Nat) (t1 s : Ty) (tr : TraitId) (ta : List GenericArg) (a : AssocId) (ga : List GenericArg) :
    RetagCov P ts M rho now d t1 (.proj s tr ta a ga) := by
  refine And.intro (by cases t1 with | dynTrait ptr _ => cases ptr; rfl | _ => rfl) fun _ _ ht2 st v hb _ hv => ?_
  have hlive := (localStateWf_erased (.plain t1) v (localWf_of_val hv)).2.2
  have ha := allocDefault_ok (ts := ts) (rho := rho) (now := now) hb ht2
  cases v with
  | proj _ _ _ _ _ => exact Exists.intro _ (Exists.intro _ (And.intro (by unfold retagRValAux; rfl) (And.intro ha.1 (And.intro ha.2.1 (by rw [ha.2.2]; exact Nat.zero_le _)))))
  | _ =>
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro ha.1 (And.intro ha.2.1 (by rw [ha.2.2]; exact Nat.zero_le _)))))
    dsimp only [eraseTy]; unfold retagRValAux; simp only [isLiveVal] at hlive; simp only [isLiveVal, hlive, Bool.not_true, Bool.false_eq_true, ite_false]

private theorem eraseTys_len : forall xs, (eraseTys xs).length = xs.length
  | [] => rfl | _ :: r => congrArg Nat.succ (eraseTys_len r)

private theorem mapAstTys_len (step : Nat -> Nat -> Nat) (fl : Nat -> Lt -> Lt) (ft : TyVarId -> Ty) :
    forall xs k, (mapAstTys step fl ft xs k).length = xs.length
  | [], _ => rfl | _ :: r, k => congrArg Nat.succ (mapAstTys_len step fl ft r k)

private theorem retagCov_simple {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier} (d : Nat) :
    (forall p, RetagCov P ts M rho now d (.prim p) (.prim p)) /\
    (forall i, RetagCov P ts M rho now d (.tvar i) (.tvar i)) /\
    (forall b1 b2 ps1 ps2 r1 r2, ps1.length = ps2.length -> RetagCov P ts M rho now d (.fnPtr b1 ps1 r1) (.fnPtr b2 ps2 r2)) /\
    (forall id a1 a2, RetagCov P ts M rho now d (.opaqueRef id a1) (.opaqueRef id a2)) /\
    (forall id a1 a2, RetagCov P ts M rho now d (.closureRef id a1) (.closureRef id a2)) := by
  refine And.intro (fun p => And.intro (beqErasedTy_prim_refl p) fun _ _ ht2 st v hb hd hv => ?_)
    (And.intro (fun i => And.intro (Nat.beq_refl i) fun _ _ ht2 st v hb hd hv => ?_)
    (And.intro (fun b1 b2 ps1 ps2 r1 r2 hl => ?_)
    (And.intro (fun id a1 a2 => And.intro (Nat.beq_refl id) fun _ _ ht2 st v hb hd hv => ?_)
      (fun id a1 a2 => And.intro (Nat.beq_refl id) fun _ _ ht2 st v hb hd hv => ?_))))
  . have hva := valWf_erased v (.prim p) hv; cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
    cases ErasedTy.prim.inj hva.1; dsimp only [eraseTy]; unfold retagRValAux; simp only [beqErasedTy_prim_refl, ite_true]
    exact Exists.intro st (Exists.intro _ (And.intro rfl (And.intro (StoreExt.refl hb) (And.intro (And.intro rfl ht2) hd))))
  . have hva := valWf_erased v (.tvar i) hv; cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
    cases ErasedTy.tvar.inj hva.1; dsimp only [eraseTy]; unfold retagRValAux; simp only [Nat.beq_refl, ite_true]
    exact Exists.intro st (Exists.intro _ (And.intro rfl (And.intro (StoreExt.refl hb) (And.intro (And.intro rfl ht2) hd))))
  . have hlb : Nat.beq (eraseTys ps1).length (eraseTys ps2).length = true := by rw [eraseTys_len, eraseTys_len, hl, Nat.beq_refl]
    refine And.intro hlb fun _ _ ht2 st v hb hd hv => ?_
    have hva := valWf_erased v (.fnPtr b1 ps1 r1) hv; cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
    rw [(ErasedTy.fnPtr.inj hva.1).1]; dsimp only [eraseTy]; unfold retagRValAux; simp only [hlb, ite_true]
    exact Exists.intro st (Exists.intro _ (And.intro rfl (And.intro (StoreExt.refl hb) (And.intro (And.intro rfl ht2) hd))))
  . have hva := valWf_erased v (.opaqueRef id a1) hv; cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
    rw [(ErasedTy.opaqueRef.inj hva.1).1]; dsimp only [eraseTy]; unfold retagRValAux; simp only [Nat.beq_refl, ite_true]
    exact Exists.intro st (Exists.intro _ (And.intro rfl (And.intro (StoreExt.refl hb) (And.intro (And.intro rfl ht2) hd))))
  . have hva := valWf_erased v (.closureRef id a1) hv; cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
    rw [(ErasedTy.closureRef.inj hva.1).1]; dsimp only [eraseTy]; unfold retagRValAux; simp only [Nat.beq_refl, ite_true]
    exact Exists.intro st (Exists.intro _ (And.intro rfl (And.intro (StoreExt.refl hb) (And.intro (And.intro rfl ht2) hd))))

private theorem retagCov_refl {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (hP : ValidProg P ts) : forall d t, RetagCov P ts M rho now d t t
  | _, .prim p => (retagCov_simple _).1 p
  | _, .tvar i => (retagCov_simple _).2.1 i
  | _, .ref _ m _ => retagCov_ref hP (M.refl _) (erasedCompat_refl P _ _)
  | _, .rawPtr m _ => retagCov_rawPtr (erasedCompat_refl P _ _)
  | _, .dynTrait ptr _ => retagCov_dyn (decSuper_refl P ptr.traitId) (M.refl _)
  | _, .proj s tr ta a ga => retagCov_proj_l _ s tr ta a ga _
  | _, .fnPtr _ _ _ => (retagCov_simple _).2.2.1 _ _ _ _ _ _ rfl
  | _, .opaqueRef _ _ => (retagCov_simple _).2.2.2.1 _ _ _
  | _, .closureRef _ _ => (retagCov_simple _).2.2.2.2 _ _ _
  | d, .adt aid args =>
    retagCov_of_adt hP aid args args fun _ k _ _ _ _ =>
      And.intro (retagCov_refl hP k _) (retagCov_refl hP k _)

private theorem ltRel_refl (M : Poset) (a : Variance) (x : M.Carrier) : LtRel M a x x := by
  cases a <;> first | exact trivial | exact M.refl x | exact And.intro (M.refl x) (M.refl x)

private theorem tyRel_refl {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (hP : ValidProg P ts) (a : Variance) (d : Nat) (t : Ty) : TyRel P ts M rho now a d t t := by
  cases a <;> first | exact trivial | exact retagCov_refl hP d t | exact And.intro (retagCov_refl hP d t) (retagCov_refl hP d t)

private theorem instLt_ltRel {M : Poset} {rho : Val M} {a1 a2 : List GenericArg} {ltB : Nat -> Variance}
    (hlt : forall i, LtRel M (ltB i) (evalLt rho (listGet (argsLts a1) i (.fvar i)))
      (evalLt rho (listGet (argsLts a2) i (.fvar i)))) :
    forall amb l, ltBound ltB amb l ->
      LtRel M amb (evalLt rho (instLt a1 l)) (evalLt rho (instLt a2 l))
  | amb, .static, _ | amb, .fnBody, _ | amb, .bvar _, _ => ltRel_refl M amb _
  | _, .fvar id, hb => ltRel_weaken hb (hlt id)

private theorem xform_cov (v : Variance) : Variance.xform v .cov = v := by cases v <;> rfl
private theorem xform_contra_eq (v : Variance) : Variance.xform .contra v = v.flip := by cases v <;> rfl
private theorem flip_flip (v : Variance) : v.flip.flip = v := by cases v <;> rfl
private theorem xform_inv_le_self (v : Variance) : varLe (Variance.xform .inv v) v := by cases v <;> rfl
private theorem xform_inv_le_flip (v : Variance) : varLe (Variance.xform .inv v) v.flip := by cases v <;> rfl

private theorem tyRel_ref {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (hP : ValidProg P ts) {d : Nat} (amb : Variance) (l1 l2 : Lt) (m : Mut) (u1 u2 : Ty)
    (hl : LtRel M (Variance.xform amb .cov) (evalLt rho l1) (evalLt rho l2))
    (hu : TyRel P ts M rho now (Variance.xform amb (match m with | .imm => .cov | .mut => .inv)) d u1 u2) :
    TyRel P ts M rho now amb d (.ref l1 m u1) (.ref l2 m u2) := by
  rw [xform_cov] at hl
  cases amb with
  | bivar => exact trivial
  | cov =>
    cases m
    . exact retagCov_ref hP hl hu.1
    . exact retagCov_ref hP hl (erasedCompat_inv_of P _ _ hu.1.1 hu.2.1)
  | contra =>
    cases m
    . exact retagCov_ref hP hl hu.1
    . exact retagCov_ref hP hl (erasedCompat_inv_of P _ _ hu.2.1 hu.1.1)
  | inv =>
    cases m
    . exact And.intro (retagCov_ref hP hl.1 hu.1.1) (retagCov_ref hP hl.2 hu.2.1)
    . exact And.intro (retagCov_ref hP hl.1 (erasedCompat_inv_of P _ _ hu.1.1 hu.2.1))
        (retagCov_ref hP hl.2 (erasedCompat_inv_of P _ _ hu.2.1 hu.1.1))

private theorem tyRel_rawPtr {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {d : Nat} (amb : Variance) (m : Mut) (u1 u2 : Ty)
    (hu : TyRel P ts M rho now (Variance.xform amb (match m with | .imm => .cov | .mut => .inv)) d u1 u2) :
    TyRel P ts M rho now amb d (.rawPtr m u1) (.rawPtr m u2) := by
  cases amb with
  | bivar => exact trivial
  | cov =>
    cases m
    . exact retagCov_rawPtr hu.1
    . exact retagCov_rawPtr (erasedCompat_inv_of P _ _ hu.1.1 hu.2.1)
  | contra =>
    cases m
    . exact retagCov_rawPtr hu.1
    . exact retagCov_rawPtr (erasedCompat_inv_of P _ _ hu.2.1 hu.1.1)
  | inv =>
    cases m
    . exact And.intro (retagCov_rawPtr hu.1.1) (retagCov_rawPtr hu.2.1)
    . exact And.intro (retagCov_rawPtr (erasedCompat_inv_of P _ _ hu.1.1 hu.2.1))
        (retagCov_rawPtr (erasedCompat_inv_of P _ _ hu.2.1 hu.1.1))

private theorem tyRel_dyn {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {d : Nat} (amb : Variance) (p1 p2 : PolyTraitRef) (htr : p1.traitId = p2.traitId) (l1 l2 : Lt)
    (hl : LtRel M (Variance.xform amb .cov) (evalLt rho l1) (evalLt rho l2)) :
    TyRel P ts M rho now amb d (.dynTrait p1 l1) (.dynTrait p2 l2) := by
  rw [xform_cov] at hl
  have h12 : decSuper P p1.traitId p2.traitId = true := by rw [htr]; exact decSuper_refl P _
  have h21 : decSuper P p2.traitId p1.traitId = true := by rw [htr]; exact decSuper_refl P _
  cases amb with
  | bivar => exact trivial
  | cov => exact retagCov_dyn h12 hl
  | contra => exact retagCov_dyn h21 hl
  | inv => exact And.intro (retagCov_dyn h12 hl.1) (retagCov_dyn h21 hl.2)

private abbrev InstTyAt (P : Prog) (ts : TraitSystem P) (M : Poset) (rho : Val M) (now : M.Carrier) (k : Nat) : Prop :=
  forall (a1 a2 : List GenericArg) (ltB tyB : Nat -> Variance) (amb : Variance) (t : Ty),
    TyVarSound (computeAdtVariances P true) true ltB tyB amb t ->
    (forall i, LtRel M (ltB i) (evalLt rho (listGet (argsLts a1) i (.fvar i))) (evalLt rho (listGet (argsLts a2) i (.fvar i)))) ->
    (forall i, TyRel P ts M rho now (tyB i) k (listGet (argsTys a1) i (.tvar i)) (listGet (argsTys a2) i (.tvar i))) ->
    TyRel P ts M rho now amb k (instTy a1 t) (instTy a2 t)

private theorem adtField_cov {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (hP : ValidProg P ts) {d : Nat} (aid : AdtId) (b1 b2 : List GenericArg)
    (hprev : forall k, k + 1 <= d -> InstTyAt P ts M rho now k)
    (hL : forall j, LtRel M (adtLtVariance (computeAdtVariances P true) aid j)
      (evalLt rho (listGet (argsLts b1) j (.fvar j))) (evalLt rho (listGet (argsLts b2) j (.fvar j))))
    (hT : forall j, TyRel P ts M rho now (adtTyVariance (computeAdtVariances P true) aid j) d
      (listGet (argsTys b1) j (.tvar j)) (listGet (argsTys b2) j (.tvar j))) :
    RetagCov P ts M rho now d (.adt aid b1) (.adt aid b2) :=
  retagCov_of_adt hP aid b1 b2 fun ha k hk _ raw hr => by
    have hget : P.adts.getD aid default = P.adts[aid]'ha := by simp [Array.getD, ha]
    rw [hget] at hr
    exact And.intro (retagCov_refl hP k _)
      (hprev k hk b1 b2 _ _ .cov raw (computeAdtVariances_field_sound P true ha (listGetSem_mem hr)) hL
        fun j => tyRel_mono_d (by omega) (hT j))

private theorem adtField_contra {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (hP : ValidProg P ts) {d : Nat} (aid : AdtId) (b1 b2 : List GenericArg)
    (hprev : forall k, k + 1 <= d -> InstTyAt P ts M rho now k)
    (hL : forall j, LtRel M (adtLtVariance (computeAdtVariances P true) aid j).flip
      (evalLt rho (listGet (argsLts b1) j (.fvar j))) (evalLt rho (listGet (argsLts b2) j (.fvar j))))
    (hT : forall j, TyRel P ts M rho now (adtTyVariance (computeAdtVariances P true) aid j).flip d
      (listGet (argsTys b1) j (.tvar j)) (listGet (argsTys b2) j (.tvar j))) :
    RetagCov P ts M rho now d (.adt aid b2) (.adt aid b1) :=
  adtField_cov hP aid b2 b1 hprev
    (fun j => by have := ltRel_flip (hL j); rwa [flip_flip] at this)
    (fun j => by have := tyRel_flip (hT j); rwa [flip_flip] at this)

private theorem tyRel_of_both {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {amb : Variance} {d : Nat} {t1 t2 : Ty}
    (h1 : RetagCov P ts M rho now d t1 t2) (h2 : RetagCov P ts M rho now d t2 t1) :
    TyRel P ts M rho now amb d t1 t2 := by
  cases amb with
  | bivar => exact trivial
  | cov => exact h1
  | contra => exact h2
  | inv => exact And.intro h1 h2

mutual
  private theorem instTy_step_ty {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
      (hP : ValidProg P ts) (d : Nat) (hprev : forall k, k + 1 <= d -> InstTyAt P ts M rho now k)
      (a1 a2 : List GenericArg) (ltB tyB : Nat -> Variance)
      (hlt : forall i, LtRel M (ltB i) (evalLt rho (listGet (argsLts a1) i (.fvar i))) (evalLt rho (listGet (argsLts a2) i (.fvar i))))
      (hty : forall i, TyRel P ts M rho now (tyB i) d (listGet (argsTys a1) i (.tvar i)) (listGet (argsTys a2) i (.tvar i))) :
      forall amb t, TyVarSound (computeAdtVariances P true) true ltB tyB amb t ->
        TyRel P ts M rho now amb d (instTy a1 t) (instTy a2 t)
    | _, .prim p, _ => tyRel_of_both ((retagCov_simple d).1 p) ((retagCov_simple d).1 p)
    | _, .tvar i, h => tyRel_weaken h (hty i)
    | amb, .ref l m u, h => tyRel_ref hP amb _ _ m _ _ (instLt_ltRel hlt _ l h.1) (instTy_step_ty hP d hprev a1 a2 ltB tyB hlt hty _ u h.2)
    | amb, .rawPtr m u, h => tyRel_rawPtr amb m _ _ (instTy_step_ty hP d hprev a1 a2 ltB tyB hlt hty _ u h)
    | amb, .dynTrait (.mk b tr ta ab) l, h => tyRel_dyn amb (instPTR a1 (.mk b tr ta ab)) (instPTR a2 (.mk b tr ta ab)) rfl (instLt a1 l) (instLt a2 l) (instLt_ltRel hlt _ l h.1)
    | _, .proj _ _ _ _ _, _ => tyRel_of_both (retagCov_proj_l d _ _ _ _ _ _) (retagCov_proj_l d _ _ _ _ _ _)
    | _, .fnPtr _ _ _, _ => by
      dsimp only [instTy, substItemTy, mapAstTy]
      exact tyRel_of_both ((retagCov_simple d).2.2.1 _ _ _ _ _ _ (by rw [mapAstTys_len, mapAstTys_len]))
        ((retagCov_simple d).2.2.1 _ _ _ _ _ _ (by rw [mapAstTys_len, mapAstTys_len]))
    | _, .opaqueRef _ _, _ => tyRel_of_both ((retagCov_simple d).2.2.2.1 _ _ _) ((retagCov_simple d).2.2.2.1 _ _ _)
    | _, .closureRef _ _, _ => tyRel_of_both ((retagCov_simple d).2.2.2.2 _ _ _) ((retagCov_simple d).2.2.2.2 _ _ _)
    | amb, .adt aid gs, h => by
      have ha := instTy_step_args hP d hprev a1 a2 ltB tyB hlt hty amb aid 0 0 gs h
      change TyRel P ts M rho now amb d (.adt aid (instArgs a1 gs)) (.adt aid (instArgs a2 gs))
      cases amb with
      | bivar => exact trivial
      | cov =>
        exact adtField_cov hP aid (instArgs a1 gs) (instArgs a2 gs) hprev
          (fun j => by simpa [Variance.xform] using ha.1 j (.fvar j))
          (fun j => by simpa [Variance.xform] using ha.2 j (.tvar j))
      | contra =>
        exact adtField_contra hP aid (instArgs a1 gs) (instArgs a2 gs) hprev
          (fun j => by have hj := ha.1 j (.fvar j); rwa [Nat.zero_add, xform_contra_eq] at hj)
          (fun j => by have hj := ha.2 j (.tvar j); rwa [Nat.zero_add, xform_contra_eq] at hj)
      | inv =>
        exact And.intro
          (adtField_cov hP aid (instArgs a1 gs) (instArgs a2 gs) hprev
            (fun j => ltRel_weaken (xform_inv_le_self _) (by simpa using ha.1 j (.fvar j)))
            (fun j => tyRel_weaken (xform_inv_le_self _) (by simpa using ha.2 j (.tvar j))))
          (adtField_contra hP aid (instArgs a1 gs) (instArgs a2 gs) hprev
            (fun j => ltRel_weaken (xform_inv_le_flip _) (by simpa using ha.1 j (.fvar j)))
            (fun j => tyRel_weaken (xform_inv_le_flip _) (by simpa using ha.2 j (.tvar j))))

  private theorem instTy_step_args {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
      (hP : ValidProg P ts) (d : Nat) (hprev : forall k, k + 1 <= d -> InstTyAt P ts M rho now k)
      (a1 a2 : List GenericArg) (ltB tyB : Nat -> Variance)
      (hlt : forall i, LtRel M (ltB i) (evalLt rho (listGet (argsLts a1) i (.fvar i))) (evalLt rho (listGet (argsLts a2) i (.fvar i))))
      (hty : forall i, TyRel P ts M rho now (tyB i) d (listGet (argsTys a1) i (.tvar i)) (listGet (argsTys a2) i (.tvar i)))
      (amb : Variance) (aid : AdtId) :
      forall li ti gs, ArgsVarSoundAdt (computeAdtVariances P true) true ltB tyB amb aid li ti gs ->
        (forall j dl, LtRel M (Variance.xform amb (adtLtVariance (computeAdtVariances P true) aid (li + j)))
          (evalLt rho (listGet (argsLts (instArgs a1 gs)) j dl))
          (evalLt rho (listGet (argsLts (instArgs a2 gs)) j dl))) /\
        (forall j dt, TyRel P ts M rho now (Variance.xform amb (adtTyVariance (computeAdtVariances P true) aid (ti + j))) d
          (listGet (argsTys (instArgs a1 gs)) j dt)
          (listGet (argsTys (instArgs a2 gs)) j dt))
    | _, _, [], _ => And.intro (fun _ _ => ltRel_refl M _ _) (fun _ _ => tyRel_refl hP _ d _)
    | li, ti, .lt l :: r, h => by
      have ih := instTy_step_args hP d hprev a1 a2 ltB tyB hlt hty amb aid (li + 1) ti r h.2
      refine And.intro (fun j dl => ?_) ih.2
      cases j with
      | zero => rw [Nat.add_zero]; exact instLt_ltRel hlt _ l h.1
      | succ j' =>
        have he : li + 1 + j' = li + (j' + 1) := by omega
        have h0 := ih.1 j' dl; rw [he] at h0; exact h0
    | li, ti, .ty u :: r, h => by
      have ih := instTy_step_args hP d hprev a1 a2 ltB tyB hlt hty amb aid li (ti + 1) r h.2
      refine And.intro ih.1 (fun j dt => ?_)
      cases j with
      | zero => rw [Nat.add_zero]; exact instTy_step_ty hP d hprev a1 a2 ltB tyB hlt hty _ u h.1
      | succ j' =>
        have he : ti + 1 + j' = ti + (j' + 1) := by omega
        have h0 := ih.2 j' dt; rw [he] at h0; exact h0
    | li, ti, .const _ :: r, h => instTy_step_args hP d hprev a1 a2 ltB tyB hlt hty amb aid li ti r h
end

private theorem instTy_tyRel {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (hP : ValidProg P ts) (d : Nat) : InstTyAt P ts M rho now d :=
  Nat.strongRecOn d fun n ih a1 a2 ltB tyB amb t hs hlt hty =>
    instTy_step_ty hP n (fun k hk => ih k hk) a1 a2 ltB tyB hlt hty amb t hs

private theorem subAdtArgs_rel {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {r : Nat} {G : Ctx} {D : Delta} {p : Polarity} (hP : ValidProg P ts) (hCtx : SatCtx M G rho)
    (hD : SatDelta P ts M rho D) (aid d : Nat)
    (ih : forall p' u1 u2, SubTy P ts r G D p' u1 u2 -> RetagCov P ts M rho now d u1 u2) :
    forall li ti a1 a2, subAdtArgs (rulesAt P ts true r) G D p (computeAdtVariances P true) aid li ti a1 a2 ->
      (forall j dl, LtRel M (adtLtVariance (computeAdtVariances P true) aid (li + j))
        (evalLt rho (listGet (argsLts a1) j dl)) (evalLt rho (listGet (argsLts a2) j dl))) /\
      (forall j dt, TyRel P ts M rho now (adtTyVariance (computeAdtVariances P true) aid (ti + j)) d
        (listGet (argsTys a1) j dt) (listGet (argsTys a2) j dt))
  | _, _, [], [], _ => And.intro (fun _ _ => ltRel_refl M _ _) (fun _ _ => tyRel_refl hP _ d _)
  | li, ti, .lt x :: r1, .lt y :: r2, h => by
    have rsub := subAdtArgs_rel hP hCtx hD aid d ih (li + 1) ti r1 r2 h.2
    refine And.intro (fun j dl => ?_) rsub.2
    cases j with
    | succ j' =>
      have he : li + 1 + j' = li + (j' + 1) := by omega
      have h0 := rsub.1 j' dl; rw [he] at h0; exact h0
    | zero =>
      rw [Nat.add_zero]; have h1 := h.1
      cases hvr : adtLtVariance (computeAdtVariances P true) aid li with
      | bivar => exact trivial
      | cov => dsimp only [subLtByVar, subTyByVar] at h1; rw [hvr] at h1; dsimp only at h1; exact pres_ltGe_sound hCtx hD h1
      | contra => dsimp only [subLtByVar, subTyByVar] at h1; rw [hvr] at h1; dsimp only at h1; exact pres_ltGe_sound hCtx hD h1
      | inv => dsimp only [subLtByVar, subTyByVar] at h1; rw [hvr] at h1; dsimp only at h1; exact And.intro (pres_ltGe_sound hCtx hD h1.1) (pres_ltGe_sound hCtx hD h1.2)
  | li, ti, .ty x :: r1, .ty y :: r2, h => by
    have rsub := subAdtArgs_rel hP hCtx hD aid d ih li (ti + 1) r1 r2 h.2
    refine And.intro rsub.1 (fun j dt => ?_)
    cases j with
    | succ j' =>
      have he : ti + 1 + j' = ti + (j' + 1) := by omega
      have h0 := rsub.2 j' dt; rw [he] at h0; exact h0
    | zero =>
      rw [Nat.add_zero]; have h1 := h.1
      cases hvr : adtTyVariance (computeAdtVariances P true) aid ti with
      | bivar => exact trivial
      | cov => dsimp only [subLtByVar, subTyByVar] at h1; rw [hvr] at h1; dsimp only at h1; exact ih p x y h1
      | contra => dsimp only [subLtByVar, subTyByVar] at h1; rw [hvr] at h1; dsimp only at h1; exact ih p.flip y x h1
      | inv => dsimp only [subLtByVar, subTyByVar] at h1; rw [hvr] at h1; dsimp only at h1; exact And.intro (ih p x y h1.1) (ih p.flip y x h1.2)
  | li, ti, .const _ :: r1, .const _ :: r2, h => subAdtArgs_rel hP hCtx hD aid d ih li ti r1 r2 h.2
  | _, _, [], _ :: _, h | _, _, .lt _ :: _, [], h | _, _, .ty _ :: _, [], h | _, _, .const _ :: _, [], h | _, _, .lt _ :: _, .ty _ :: _, h | _, _, .lt _ :: _, .const _ :: _, h
  | _, _, .ty _ :: _, .lt _ :: _, h | _, _, .ty _ :: _, .const _ :: _, h | _, _, .const _ :: _, .lt _ :: _, h
  | _, _, .const _ :: _, .ty _ :: _, h => False.elim h

theorem subTy_retagCov {P : Prog} {ts : TraitSystem P} {M : Poset} {G : Ctx} {D : Delta}
    {rho : Val M} {now : M.Carrier} (hP : ValidProg P ts) (hCtx : SatCtx M G rho)
    (hD : SatDelta P ts M rho D) :
    forall r p d t1 t2, SubTy P ts r G D p t1 t2 -> RetagCov P ts M rho now d t1 t2
  | 0, _, _, _, _, h => False.elim h
  | r + 1, p, d, t1, t2, h => by
    have ih : forall p' d' u1 u2, SubTy P ts r G D p' u1 u2 -> RetagCov P ts M rho now d' u1 u2 := fun p' d' u1 u2 hu => subTy_retagCov hP hCtx hD r p' d' u1 u2 hu
    cases t1 <;> cases t2
    all_goals try exact False.elim h
    all_goals try exact retagCov_proj_l d ..
    all_goals try exact retagCov_proj_r d ..
    . cases h; exact (retagCov_simple d).1 _
    . rename_i _ m1 _ _ m2 _; cases h.1; cases m1
      . exact retagCov_ref hP (pres_ltGe_sound hCtx hD h.2.1) (ih p 0 _ _ h.2.2).1
      . exact retagCov_ref hP (pres_ltGe_sound hCtx hD h.2.1) (erasedCompat_inv_of P _ _ (ih p 0 _ _ h.2.2.1).1 (ih p.flip 0 _ _ h.2.2.2).1)
    . rename_i m1 _ m2 _; cases h.1; cases m1
      . exact retagCov_rawPtr (ih p 0 _ _ h.2).1
      . exact retagCov_rawPtr (erasedCompat_inv_of P _ _ (ih p 0 _ _ h.2.1).1 (ih p.flip 0 _ _ h.2.2).1)
    . cases h.1
      have ha := subAdtArgs_rel hP hCtx hD _ d (fun p' u1 u2 => ih p' d u1 u2) 0 0 _ _ h.2
      exact adtField_cov hP _ _ _ (fun k _ => instTy_tyRel hP k)
        (fun j => by have := ha.1 j (.fvar j); rwa [Nat.zero_add] at this)
        (fun j => by have := ha.2 j (.tvar j); rwa [Nat.zero_add] at this)
    . cases h; exact (retagCov_simple d).2.1 _
    . rename_i p1 _ p2 _
      cases p1; cases p2
      have hwf1 := hasWf_tyHeadsOk r G D _ h.2.1
      exact retagCov_dyn (decSuper_of_isSupertrait hP hwf1.1 h.2.2.2.1) (pres_ltGe_sound hCtx hD h.1)
    . cases h with | intro th hth =>
      have hl := listAll2_len _ _ hth.2.1; dsimp [openLtTys, openLtAtTys] at hl; rw [mapAstTys_len, mapAstTys_len] at hl
      exact (retagCov_simple d).2.2.1 _ _ _ _ _ _ hl.symm
    . cases h.1; exact (retagCov_simple d).2.2.2.1 _ _ _
    . cases h.1; exact (retagCov_simple d).2.2.2.2 _ _ _

/-! 6. State-aware retagging, field access, construct, writeField, and `preservation` -/

private theorem retagFieldsAux_slot {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    (hP : ValidProg P ts) {k : Nat} (ft : List Ty) (args : List GenericArg)
    (slots : List (Prod FieldId LocalState))
    (hslot : forall fi raw fst, listGetSem ft fi = some raw -> lookupAssoc fi slots = some fst ->
      forall s0 fv, StoreBounds s0 -> rvalDepth fv <= k -> LocalStateWf P ts M rho now s0 fst fv ->
        Exists fun s' => Exists fun fv' =>
          retagRValAux P ts s0 k fv (eraseTy (instTy args raw)) = .ok (s', fv') /\
          StoreExt s0 s' /\ ValWf P ts M rho now s' fv' (instTy args raw) /\ rvalDepth fv' <= k)
    (hhd : forall fi raw, listGetSem ft fi = some raw -> tyHeadsOk P (instTy args raw)) :
    forall fs s0, StoreBounds s0 -> rvalDepthList fs <= k -> SlotFieldsWf P ts M rho now s0 ft args slots fs ->
      Exists fun s' => Exists fun fs' =>
        retagFieldsAux P ts s0 k ft (erasedArgsTys (eraseArgs args)) fs = .ok (s', fs') /\
        StoreExt s0 s' /\ PlainFieldsWf P ts M rho now s' ft args fs' /\ rvalDepthList fs' <= k
  | [], s0, hs0, _, _ => Exists.intro s0 (Exists.intro [] (And.intro (by unfold retagFieldsAux; rfl) (And.intro (StoreExt.refl hs0) (And.intro trivial (by unfold rvalDepthList; exact Nat.zero_le _)))))
  | (fi, fv) :: qr, s0, hs0, hdq, hsw => by
    have hds := rvalDepth_cons_le fi fv qr
    unfold retagFieldsAux
    cases hraw : listGetSem ft fi with
    | none =>
      cases retagFieldsAux_slot hP ft args slots hslot hhd qr s0 hs0 (Nat.le_trans hds.2 hdq) hsw.2 with
      | intro s' h1 => cases h1 with | intro r' h2 =>
      rw [h2.1]
      refine Exists.intro s' (Exists.intro ((fi, fv) :: r') (And.intro rfl (And.intro h2.2.1
        (And.intro (And.intro (fun _ hr => by rw [hraw] at hr; exact nomatch hr) h2.2.2.1) ?_))))
      rw [rvalDepthList_cons]; exact Nat.max_le.mpr (And.intro (Nat.le_trans hds.1 hdq) h2.2.2.2)
    | some raw =>
      dsimp only; rw [substErasedTy_instTy]
      have hone : Exists fun s1 => Exists fun fv' =>
          retagRValAux P ts s0 k fv (eraseTy (instTy args raw)) = .ok (s1, fv') /\
          StoreExt s0 s1 /\ ValWf P ts M rho now s1 fv' (instTy args raw) /\ rvalDepth fv' <= k := by
        have hi := hsw.1 raw hraw
        cases hsl : lookupAssoc fi slots with
        | some fst => rw [hsl] at hi; exact hslot fi raw fst hraw hsl s0 fv hs0 (Nat.le_trans hds.1 hdq) hi
        | none => rw [hsl] at hi; exact (retagCov_refl hP k _).2 k (Nat.le_refl k) (hhd fi raw hraw) s0 fv hs0 (Nat.le_trans hds.1 hdq) hi
      cases hone with | intro s1 h1 => cases h1 with | intro fv' h2 =>
      rw [h2.1]; dsimp only
      cases retagFieldsAux_slot hP ft args slots hslot hhd qr s1 h2.2.1.2.1 (Nat.le_trans hds.2 hdq) (slotFieldsWf_ext h2.2.1.2.2.1 ft args slots qr hsw.2) with
      | intro s2 h3 => cases h3 with | intro r' h4 =>
      rw [h4.1]; dsimp only
      refine Exists.intro s2 (Exists.intro ((fi, fv') :: r') (And.intro rfl (And.intro (h2.2.1.trans h4.2.1)
        (And.intro (And.intro (fun raw' hr' => by rw [hraw] at hr'; cases Option.some.inj hr'; exact valWf_ext h4.2.1.2.2.1 fv' _ h2.2.2.1) h4.2.2.1) ?_))))
      rw [rvalDepthList_cons]; exact Nat.max_le.mpr (And.intro h2.2.2.2 h4.2.2.2)

private theorem retagRValAux_state_sound {P : Prog} {ts : TraitSystem P} {r : Nat} {M : Poset} {G : Ctx} {D : Delta}
    {rho : Val M} {now : M.Carrier} (hP : ValidProg P ts) (hCtx : SatCtx M G rho) (hD : SatDelta P ts M rho D) :
    forall d lst t2, slotsFitOuter P ts r G D lst -> SubTy P ts r G D .pos lst.outerTy t2 -> tyHeadsOk P t2 ->
      forall st v, StoreBounds st -> rvalDepth v <= d -> LocalStateWf P ts M rho now st lst v ->
        Exists fun st' => Exists fun v' =>
          retagRValAux P ts st d v (eraseTy t2) = .ok (st', v') /\
          StoreExt st st' /\ ValWf P ts M rho now st' v' t2 /\ rvalDepth v' <= d
  | d, .plain t1, t2, _, hsub, ht2, st, v, hb, hd, hv =>
    (subTy_retagCov hP hCtx hD r .pos d t1 t2 hsub).2 d (Nat.le_refl d) ht2 st v hb hd (val_of_localWf hv)
  | d, .adtState aid args slots, t2, hfit, hsub, ht2, st, v, hb, hd, hv => by
    cases v with
    | adt aid' eargs fvs =>
      dsimp only [LocalStateWf] at hv; unfold LocalStateWfAux at hv
      cases hv.1; cases hv.2.1
      cases t2 with
      | proj s tr ta a ga =>
        have ha := allocDefault_ok (ts := ts) (rho := rho) (now := now) hb ht2
        exact Exists.intro _ (Exists.intro _ (And.intro (by unfold retagRValAux; rfl) (And.intro ha.1 (And.intro ha.2.1 (by rw [ha.2.2]; exact Nat.zero_le _)))))
      | adt aid2 args2 =>
        have hrc := @subTy_retagCov P ts M G D rho now hP hCtx hD r .pos d (.adt aid args) (.adt aid2 args2) hsub
        cases Nat.eq_of_beq_eq_true hrc.1
        cases fvs with
        | nil =>
          dsimp only [eraseTy]; unfold retagRValAux; simp only [Nat.beq_refl, ite_true]
          exact Exists.intro st (Exists.intro _ (And.intro rfl (And.intro (StoreExt.refl hb) (And.intro (And.intro rfl (And.intro ht2 trivial)) (Nat.zero_le _)))))
        | cons p rest =>
          cases d with
          | zero => rw [rvalDepth_cons] at hd; omega
          | succ d' =>
            have hdl : rvalDepthList (p :: rest) <= d' := by rw [rvalDepth_cons] at hd; omega
            cases hfit with | intro ad had =>
            have hget := (arrGet?_spec had.1).2
            have hh1 : forall fi raw, listGetSem (P.adts.getD aid default).fields fi = some raw -> tyHeadsOk P (instTy args raw) := fun _ _ hr => validProg_field_headsOk hP hv.2.2.1.1 hv.2.2.1.2 hr
            have hslot : forall fi raw fst, listGetSem (P.adts.getD aid default).fields fi = some raw ->
                lookupAssoc fi slots = some fst -> forall s0 fv, StoreBounds s0 -> rvalDepth fv <= d' ->
                LocalStateWf P ts M rho now s0 fst fv -> Exists fun s' => Exists fun fv' =>
                  retagRValAux P ts s0 d' fv (eraseTy (instTy args raw)) = .ok (s', fv') /\
                  StoreExt s0 s' /\ ValWf P ts M rho now s' fv' (instTy args raw) /\ rvalDepth fv' <= d' :=
              fun fi raw fst hraw hsl => retagRValAux_state_sound hP hCtx hD d' fst (instTy args raw)
                (slotsListFitOuter_lookup slots had.2.2 hsl)
                (had.2.1 fi raw fst (by rw [<- listGetSem_eq_listGetOpt, <- hget]; exact hraw) (by rw [<- lookupAssoc_eq_assocLookup]; exact hsl))
                (hh1 fi raw hraw)
            cases retagFieldsAux_slot hP _ args slots hslot hh1 (p :: rest) st hb hdl hv.2.2.2.2.2 with
            | intro s1 r1 => cases r1 with | intro f1 p1 =>
            have hh2 : forall fi raw, listGetSem (P.adts.getD aid default).fields fi = some raw -> tyHeadsOk P (instTy args2 raw) := fun _ _ hr => validProg_field_headsOk hP ht2.1 ht2.2 hr
            have hrcf : forall fi raw, listGetSem (P.adts.getD aid default).fields fi = some raw ->
                RetagCov P ts M rho now d' (instTy args raw) (instTy args2 raw) := by
              cases r with
              | zero => exact False.elim hsub
              | succ r' =>
                intro fi raw hr
                have ha := subAdtArgs_rel (now := now) hP hCtx hD aid d' (fun p' u1 u2 => subTy_retagCov hP hCtx hD r' p' d' u1 u2) 0 0 args args2 hsub.2
                have hgt : P.adts.getD aid default = P.adts[aid]'ht2.1 := by simp [Array.getD, ht2.1]
                rw [hgt] at hr
                exact instTy_tyRel hP d' args args2 _ _ .cov raw (computeAdtVariances_field_sound P true ht2.1 (listGetSem_mem hr))
                  (fun j => by have := ha.1 j (.fvar j); rwa [Nat.zero_add] at this)
                  (fun j => by have := ha.2 j (.tvar j); rwa [Nat.zero_add] at this)
            cases retagFieldsAux_plain _ args args2 hrcf hh2 f1 s1 p1.2.1.2.1 p1.2.2.2 p1.2.2.1 with
            | intro s2 r2 => cases r2 with | intro f2 p2 =>
            dsimp only [eraseTy]; unfold retagRValAux; simp only [Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ite_false, p1.1, p2.1]
            refine Exists.intro s2 (Exists.intro (.adt aid (eraseArgs args2) f2)
              (And.intro rfl (And.intro (p1.2.1.trans p2.2.1) (And.intro (And.intro rfl (And.intro ht2 p2.2.2.1)) ?_))))
            cases f2 with | nil => exact Nat.zero_le _ | cons _ _ => rw [rvalDepth_cons]; omega
      | _ => exact False.elim (by cases r <;> exact hsub)
    | _ => exact False.elim hv

theorem retagRVal_state_sound {P : Prog} {ts : TraitSystem P} {r : Nat} {M : Poset} {G : Ctx} {D : Delta}
    {rho : Val M} {now : M.Carrier} (hP : ValidProg P ts) (hCtx : SatCtx M G rho) (hD : SatDelta P ts M rho D)
    {lst : LocalState} {t2 : Ty} (hfit : slotsFitOuter P ts r G D lst) (hsub : SubTy P ts r G D .pos lst.outerTy t2)
    (ht2 : tyHeadsOk P t2) {st : Store M} {v : RVal} (hb : StoreBounds st) (hv : LocalStateWf P ts M rho now st lst v) :
    Exists fun st' => Exists fun v' =>
      retagRVal P ts st v (eraseTy t2) = .ok (st', v') /\ StoreExt st st' /\ ValWf P ts M rho now st' v' t2 := by
  cases retagRValAux_state_sound hP hCtx hD (rvalDepth v) lst t2 hfit hsub ht2 st v hb (Nat.le_refl _) hv with
  | intro s' h1 => cases h1 with | intro v' h2 => exact Exists.intro s' (Exists.intro v' (And.intro h2.1 (And.intro h2.2.1 h2.2.2.1)))

theorem fieldStateOf_adt {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} {lst fst : LocalState} {fid : FieldId} {v : RVal}
    (hf : fieldStateOf P lst fid fst) (hv : LocalStateWf P ts M rho now st lst v) :
    Exists fun aid => Exists fun eargs => Exists fun fvs => v = .adt aid eargs fvs /\
      (forall fv, lookupAssoc fid fvs = some fv -> LocalStateWf P ts M rho now st fst fv) /\
      (lookupAssoc fid fvs = none -> Exists fun args => Exists fun raw =>
        aid < P.adts.size /\ eargs = eraseArgs args /\
        listGetSem (P.adts.getD aid default).fields fid = some raw /\ fst = .plain (instTy args raw)) := by
  cases lst with
  | plain t =>
    cases t with
    | adt aid0 args0 =>
    cases hf with | intro a ha => cases ha with | intro raw hr =>
    have hva := valWf_erased v (.adt aid0 args0) (val_of_localWf hv)
    cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
    have hp := ErasedTy.adt.inj hva.1; cases hp.1; cases hp.2
    have hsp := arrGet?_spec hr.1
    have hrg : listGetSem (P.adts.getD aid0 default).fields fid = some raw := by rw [hsp.2, listGetSem_eq_listGetOpt]; exact hr.2.1
    refine Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro rfl (And.intro ?_ ?_))))
    . intro fv hfv; rw [hr.2.2]; exact localWf_of_val (plainFieldsWf_lookup _ (val_of_localWf hv).2.2 hfv raw hrg)
    . intro _; exact Exists.intro _ (Exists.intro raw (And.intro hsp.1 (And.intro rfl (And.intro hrg hr.2.2))))
    | _ => exact False.elim hf
  | adtState aid args slots =>
    cases v with
    | adt aid' eargs fvs =>
    dsimp only [LocalStateWf] at hv; unfold LocalStateWfAux at hv
    cases hv.1; cases hv.2.1
    refine Exists.intro aid (Exists.intro (eraseArgs args) (Exists.intro _ (And.intro rfl (And.intro ?_ ?_))))
    . intro fv hfv; dsimp [fieldStateOf] at hf; rw [<- lookupAssoc_eq_assocLookup] at hf
      cases hsl : lookupAssoc fid slots with
      | some s0 =>
        rw [hsl] at hf; rw [hf]
        cases hv.2.2.2.1 fid s0 hsl with | intro raw hraw =>
        have h := slotFieldsWf_lookup _ hv.2.2.2.2.2 hfv raw hraw; rwa [hsl] at h
      | none =>
        rw [hsl] at hf; cases hf with | intro a ha => cases ha with | intro raw hr =>
        have hrg : listGetSem (P.adts.getD aid default).fields fid = some raw := by rw [(arrGet?_spec hr.1).2, listGetSem_eq_listGetOpt]; exact hr.2.1
        rw [hr.2.2]; have h := slotFieldsWf_lookup _ hv.2.2.2.2.2 hfv raw hrg; rw [hsl] at h; exact localWf_of_val h
    . intro hnone; dsimp [fieldStateOf] at hf; rw [<- lookupAssoc_eq_assocLookup] at hf
      cases hsl : lookupAssoc fid slots with
      | some s0 =>
        rw [hsl] at hf; cases hv.2.2.2.1 fid s0 hsl with | intro raw hraw =>
        exact Exists.intro args (Exists.intro raw (And.intro hv.2.2.1.1 (And.intro rfl (And.intro hraw (Eq.trans hf (hv.2.2.2.2.1 fid raw s0 hraw hsl hnone))))))
      | none =>
        rw [hsl] at hf; cases hf with | intro a ha => cases ha with | intro raw hr =>
        have hsp := arrGet?_spec hr.1
        exact Exists.intro args (Exists.intro raw (And.intro hsp.1 (And.intro rfl (And.intro (by rw [hsp.2, listGetSem_eq_listGetOpt]; exact hr.2.1) hr.2.2))))
    | _ => exact False.elim hv

theorem stepReadField_ok {P : Prog} {ts : TraitSystem P} {r : Nat} {M : Poset} {G : Ctx} {D : Delta}
    {rho : Val M} {now : M.Carrier} (hP : ValidProg P ts) (hCtx : SatCtx M G rho) (hD : SatDelta P ts M rho D)
    {st : Store M} {L : LocalEnv} {dst : LocalId} {aid : AdtId} {eargs : List ErasedArg}
    {fvs : List (Prod FieldId RVal)} {fid : FieldId} {tyOpt : Option Ty} {fst resSt : LocalState}
    (hWf : StoreWf P ts M rho now st L)
    (hsome : forall fv, lookupAssoc fid fvs = some fv -> LocalStateWf P ts M rho now st fst fv)
    (hnone : lookupAssoc fid fvs = none -> Exists fun args => Exists fun raw =>
      aid < P.adts.size /\ eargs = eraseArgs args /\
      listGetSem (P.adts.getD aid default).fields fid = some raw /\ fst = .plain (instTy args raw))
    (hty : match tyOpt with
      | none => resSt = fst /\ HasWf P ts r G D fst.outerTy
      | some ty => resSt = .plain ty /\ slotsFitOuter P ts r G D fst /\ HasWf P ts r G D ty /\ SubTy P ts r G D .pos fst.outerTy ty) :
    Exists fun st' => stepReadField P ts st dst aid eargs fvs fid tyOpt = .stepped st' /\
      StoreWf P ts M rho now st' (L.insert dst resSt) := by
  dsimp [stepReadField]
  cases hlk : lookupAssoc fid fvs with
  | some fv =>
    cases tyOpt with
    | none => rw [hty.1]; exact Exists.intro _ (And.intro rfl (storeWf_ext_insert hWf (StoreExt.refl hWf.2) (hsome fv hlk)))
    | some ty =>
      rw [hty.1]; dsimp [stepSubCoerce]
      cases retagRVal_state_sound hP hCtx hD hty.2.1 hty.2.2.2 (hasWf_tyHeadsOk r G D ty hty.2.2.1) hWf.2 (hsome fv hlk) with
      | intro s1 h1 => cases h1 with | intro v' h2 =>
      simp only [h2.1]; exact Exists.intro _ (And.intro rfl (storeWf_ext_insert hWf h2.2.1 (localWf_of_val h2.2.2)))
  | none =>
    cases tyOpt with
    | some ty =>
      rw [hty.1]; have ha := allocDefault_ok (ts := ts) (rho := rho) (now := now) hWf.2 (hasWf_tyHeadsOk r G D ty hty.2.2.1)
      exact Exists.intro _ (And.intro rfl (storeWf_ext_insert hWf ha.1 (localWf_of_val ha.2.1)))
    | none =>
      cases hnone hlk with | intro args h1 => cases h1 with | intro raw h2 =>
      have hblt : Nat.blt aid P.adts.size = true := Nat.blt_eq.mpr h2.1
      simp only [hblt, h2.2.2.1, h2.2.1, substErasedTy_instTy]; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have ha := allocDefault_ok (ts := ts) (rho := rho) (now := now) hWf.2
        (by have := hasWf_tyHeadsOk r G D fst.outerTy hty.2; rw [h2.2.2.2] at this; exact this)
      rw [hty.1, h2.2.2.2]; exact Exists.intro _ (And.intro rfl (storeWf_ext_insert hWf ha.1 (localWf_of_val ha.2.1)))

theorem lookupAdtFields_ok {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} {L : LocalEnv} {ft : List Ty} {args : List GenericArg}
    {fields : List (Prod FieldId LocalId)} {slots : List (Prod FieldId LocalState)}
    (hWf : StoreWf P ts M rho now st L)
    (hf : forall fi fty, listGetOpt ft fi = some fty ->
      exists loc lst, assocLookup fields fi = some loc /\ L.lookup loc = some lst /\ assocLookup slots fi = some lst) :
    forall base rem, base + rem <= ft.length ->
      Exists fun fvs => lookupAdtFields st.locals fields base rem = some fvs /\
        (forall fi, base <= fi -> fi < base + rem -> Exists fun fv => lookupAssoc fi fvs = some fv) /\
        SlotFieldsWf P ts M rho now st ft args slots fvs
  | _, 0, _ => Exists.intro [] (And.intro rfl (And.intro (fun _ _ _ => by omega) trivial))
  | base, rem + 1, hle => by
    cases listGetSem_of_lt ft base (by omega) with | intro fty hfty =>
    rw [listGetSem_eq_listGetOpt] at hfty
    cases hf base fty hfty with | intro loc hl => cases hl with | intro lst hlst =>
    have hfl := hlst.1; rw [<- lookupAssoc_eq_assocLookup] at hfl
    have hll := hlst.2.1; rw [<- lookupAssoc_eq_localLookup] at hll
    have hsl := hlst.2.2; rw [<- lookupAssoc_eq_assocLookup] at hsl
    cases hWf.1 loc lst hll with | intro v hv =>
    cases lookupAdtFields_ok hWf hf (base + 1) rem (by omega) with | intro rest hr =>
    have hrec := hr.1; dsimp only [lookupAdtFields]; rw [hfl]; dsimp only; rw [hv.1, hrec]; dsimp only
    refine Exists.intro ((base, v) :: rest) (And.intro rfl (And.intro ?_ (And.intro (fun _ _ => by rw [hsl]; exact hv.2) hr.2.2)))
    intro fi h1 h2
    by_cases he : fi = base
    . subst he; exact Exists.intro v (lookupAssoc_cons_eq ..)
    . rw [lookupAssoc_cons_ne he]; exact hr.2.1 fi (by omega) (by omega)

private theorem slotFieldsWf_remove_set {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} {ft : List Ty} {args : List GenericArg} {slots : List (Prod FieldId LocalState)}
    (fi : FieldId) (vst : LocalState) :
    forall fvs, SlotFieldsWf P ts M rho now st ft args slots fvs ->
      SlotFieldsWf P ts M rho now st ft args (assocSet slots fi vst) (removeAssoc fi fvs)
  | [], _ => trivial
  | (fk, fv) :: r, h => by
    dsimp [removeAssoc]
    cases hb : Nat.beq fk fi with
    | true => exact slotFieldsWf_remove_set fi vst r h.2
    | false =>
      have hne : Not (fk = fi) := fun hc => by subst hc; rw [Nat.beq_refl] at hb; exact nomatch hb
      refine And.intro (fun raw hr => ?_) (slotFieldsWf_remove_set fi vst r h.2)
      rw [lookupAssoc_assocSet, ite_eq_right (fun hc => False.elim (hne hc))]; exact h.1 raw hr

private theorem slotFieldsWf_of_plain {P : Prog} {ts : TraitSystem P} {M : Poset} {rho : Val M} {now : M.Carrier}
    {st : Store M} {ft : List Ty} {args : List GenericArg} :
    forall fvs, PlainFieldsWf P ts M rho now st ft args fvs ->
      SlotFieldsWf P ts M rho now st ft args (plainSlots args 0 ft) fvs
  | [], _ => trivial
  | (fk, fv) :: r, h => And.intro (fun raw hr => by
      rw [lookupAssoc_plainSlots, ite_eq_right (fun hc => False.elim (Nat.not_lt_zero _ hc)), Nat.sub_zero, hr]
      exact localWf_of_val (h.1 raw hr)) (slotFieldsWf_of_plain r h.2)

/-- Preservation (Theorem 6): well-typed statements preserve `StoreWf` across all 13 `Stmt` forms. -/
theorem preservation {P : Prog} {ts : TraitSystem P} {r : Nat} {M : Poset} {G : Ctx} {D : Delta}
    {retTy : Ty} {L : LocalEnv} {s : Stmt} {L' : LocalEnv} {rho : Val M} {now : M.Carrier}
    {st st' : Store M}
    (hP : ValidProg P ts) (hCtx : SatCtx M G rho) (hD : SatDelta P ts M rho D)
    (hChk : CheckStmt P ts r G D retTy L s L')
    (hWf : StoreWf P ts M rho now st L)
    (hStep : Step P ts st s = .stepped st') :
    StoreWf P ts M rho now st' L' := by
  cases hChk with
  | @letVar dst ty srcOpt hwf hsrc =>
    cases srcOpt with
      | none =>
        have ha := allocDefault_ok (ts := ts) (rho := rho) (now := now) hWf.2 (hasWf_tyHeadsOk r G D ty hwf)
        cases StepResult.stepped.inj hStep; exact storeWf_ext_insert hWf ha.1 (localWf_of_val ha.2.1)
      | some src =>
        cases hsrc with | intro lst hl =>
        have hll := hl.1; rw [<- lookupAssoc_eq_localLookup] at hll
        cases hWf.1 src lst hll with | intro v hv =>
        cases retagRVal_state_sound hP hCtx hD hl.2.1 hl.2.2 (hasWf_tyHeadsOk r G D ty hwf) hWf.2 hv.2 with
        | intro s1 h1 => cases h1 with | intro v' h2 =>
        simp only [Step, withLocal, stepSubCoerce, hv.1, h2.1] at hStep
        cases StepResult.stepped.inj hStep; exact storeWf_ext_insert hWf h2.2.1 (localWf_of_val h2.2.2)
  | @borrow dst m src loc lst _ hsrc hwf =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    simp only [Step, withLocal, hv.1] at hStep
    cases StepResult.stepped.inj hStep
    have hc := allocCell_ext st M.top (some v) none hWf.2
    have he := localStateWf_erased lst v hv.2
    refine storeWf_ext_insert hWf hc.1 (localWf_of_val (And.intro (by rw [he.1]; rfl) (And.intro (hasWf_tyHeadsOk r G D _ hwf)
      (And.intro hc.2.1 (And.intro (by rw [hc.2.2.1]; exact M.top_ge _) (And.intro (by rw [hc.2.2.1]; exact M.top_ge _) ?_))))))
    intro _ _ _ hp; rw [hc.2.2.2.2] at hp; exact nomatch hp
  | @construct dst aid args fields a slots ha _ hwf hsb hf _ =>
    have hsp := arrGet?_spec ha
    have hblt : Nat.blt aid P.adts.size = true := Nat.blt_eq.mpr hsp.1
    cases lookupAdtFields_ok (args := args) hWf (fun fi fty h => by
      cases hf fi fty h with | intro loc hl => cases hl with | intro lst hlst =>
      exact Exists.intro loc (Exists.intro lst (And.intro hlst.1 (And.intro hlst.2.1 hlst.2.2.2)))) 0 a.fields.length (by omega) with
    | intro fvs hfvs =>
    simp only [Step, hblt, hsp.2, hfvs.1] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hStep
    cases StepResult.stepped.inj hStep
    refine storeWf_ext_insert hWf (StoreExt.refl hWf.2) (And.intro rfl (And.intro rfl (And.intro (hasWf_tyHeadsOk r G D _ hwf)
      (And.intro ?_ (And.intro ?_ (by rw [hsp.2]; exact hfvs.2.2))))))
    . intro fi fst hsl; rw [lookupAssoc_eq_assocLookup] at hsl
      cases hsb fi fst hsl with | intro fty hfty => exact Exists.intro fty (by rw [hsp.2, listGetSem_eq_listGetOpt]; exact hfty)
    . intro fi raw _ hraw _ hnone; rw [hsp.2] at hraw
      cases hfvs.2.1 fi (Nat.zero_le _) (by have := listGetSem_lt hraw; omega) with | intro _ hv => rw [hv] at hnone; exact nomatch hnone
  | @readLocal dst src fOpt lst resSt hsrc hf hwf =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    have hlive := (localStateWf_erased lst v hv.2).2.2
    simp only [Step, withLocal, hv.1, hlive] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hStep
    cases fOpt with
    | none => rw [hf]; cases StepResult.stepped.inj hStep; exact storeWf_ext_insert hWf (StoreExt.refl hWf.2) hv.2
    | some fid =>
      cases fieldStateOf_adt hf hv.2 with | intro aid h1 => cases h1 with | intro eargs h2 => cases h2 with | intro fvs h3 =>
      simp only [h3.1] at hStep
      cases stepReadField_ok (tyOpt := none) (dst := dst) hP hCtx hD hWf h3.2.1 h3.2.2 (And.intro rfl hwf) with
      | intro s1 hs1 => simp only [hs1.1] at hStep; cases StepResult.stepped.inj hStep; exact hs1.2
  | @projectField dst src fi tyOpt lst fst resSt hsrc hf hty =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    cases fieldStateOf_adt hf hv.2 with | intro aid h1 => cases h1 with | intro eargs h2 => cases h2 with | intro fvs h3 =>
    simp only [Step, withLocal, hv.1, h3.1] at hStep
    cases stepReadField_ok hP hCtx hD hWf h3.2.1 h3.2.2 hty with
    | intro s1 hs1 => rw [hs1.1] at hStep; cases StepResult.stepped.inj hStep; exact hs1.2
  | @readConst dst cid args c hc _ _ hwf =>
    have hsp := arrGet?_spec hc
    have hblt : Nat.blt cid P.consts.size = true := Nat.blt_eq.mpr hsp.1
    simp only [Step, hblt, hsp.2] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hStep
    have ha := allocDefault_ok (ts := ts) (rho := rho) (now := now) hWf.2 (hasWf_tyHeadsOk r G D _ hwf)
    cases StepResult.stepped.inj hStep; exact storeWf_ext_insert hWf ha.1 (localWf_of_val ha.2.1)
  | @writeField target fi val aid args curSlots a fty vst htgt ha hfi hval _ _ =>
    have hsp := arrGet?_spec ha
    rw [<- lookupAssoc_eq_localLookup] at hval
    cases hWf.1 val vst hval with | intro vv hvv =>
    have hprep : Exists fun ex => lookupAssoc target L = some ex /\ Exists fun eargs => Exists fun fvs =>
        lookupAssoc target st.locals = some (.adt aid eargs fvs) /\ eargs = eraseArgs args /\ tyHeadsOk P (.adt aid args) /\
        (forall fk fst, lookupAssoc fk curSlots = some fst -> Exists fun raw => listGetSem a.fields fk = some raw) /\
        (forall fk raw fst, listGetSem a.fields fk = some raw -> lookupAssoc fk curSlots = some fst ->
          lookupAssoc fk fvs = none -> fst = .plain (instTy args raw)) /\
        SlotFieldsWf P ts M rho now st a.fields args curSlots fvs := by
      cases htgt with
      | inl h =>
        rw [<- lookupAssoc_eq_localLookup] at h
        cases hWf.1 target _ h with | intro tv htv =>
        cases tv <;> try exact False.elim htv.2
        cases htv.2.1; rw [<- hsp.2]
        exact Exists.intro _ (And.intro h (Exists.intro _ (Exists.intro _ (And.intro htv.1 (And.intro htv.2.2.1
          (And.intro htv.2.2.2.1 (And.intro htv.2.2.2.2.1 (And.intro htv.2.2.2.2.2.1 htv.2.2.2.2.2.2))))))))
      | inr h =>
        have hl := h.1; rw [<- lookupAssoc_eq_localLookup] at hl
        cases hWf.1 target _ hl with | intro tv htv =>
        have hva := valWf_erased tv (.adt aid args) (val_of_localWf htv.2)
        cases tv <;> try (dsimp [RVal.erasedTy, eraseTy] at hva; cases hva.1)
        have hp := ErasedTy.adt.inj hva.1; cases hp.1; cases hp.2; rw [h.2]
        refine Exists.intro _ (And.intro hl (Exists.intro (eraseArgs args) (Exists.intro _ (And.intro htv.1 (And.intro rfl (And.intro hva.2
          (And.intro ?_ (And.intro ?_ (by rw [<- hsp.2]; exact slotFieldsWf_of_plain _ (val_of_localWf htv.2).2.2)))))))))
        . intro fk fst hpl; rw [lookupAssoc_plainSlots, ite_eq_right (fun hc => False.elim (Nat.not_lt_zero _ hc)), Nat.sub_zero] at hpl
          cases hr : listGetSem a.fields fk with | none => rw [hr] at hpl; exact nomatch hpl | some raw => exact Exists.intro raw rfl
        . intro fk raw fst hr hpl _
          rw [lookupAssoc_plainSlots, ite_eq_right (fun hc => False.elim (Nat.not_lt_zero _ hc)), Nat.sub_zero, hr] at hpl
          exact (Option.some.inj hpl).symm
    cases hprep with | intro ex hex => cases hex.2 with | intro eargs he2 => cases he2 with | intro fvs hfvs =>
    simp only [Step, withLocal, hfvs.1, hvv.1] at hStep
    cases StepResult.stepped.inj hStep
    have hnew : LocalStateWf P ts M rho now st (.adtState aid args (assocSet curSlots fi vst)) (.adt aid eargs ((fi, vv) :: removeAssoc fi fvs)) := by
      refine And.intro rfl (And.intro hfvs.2.1 (And.intro hfvs.2.2.1 (And.intro ?_ (And.intro ?_ ?_))))
      . intro fk fst hsl; rw [lookupAssoc_assocSet] at hsl
        by_cases hk : fk = fi
        . subst hk; exact Exists.intro fty (by rw [hsp.2, listGetSem_eq_listGetOpt]; exact hfi)
        . rw [ite_eq_right (fun hc => False.elim (hk hc))] at hsl; rw [hsp.2]; exact hfvs.2.2.2.1 fk fst hsl
      . intro fk raw fst hraw hsl hnone
        by_cases hk : fk = fi
        . subst hk; rw [lookupAssoc_cons_eq] at hnone; exact nomatch hnone
        . rw [lookupAssoc_cons_ne hk, lookupAssoc_remove_ne hk] at hnone
          rw [lookupAssoc_assocSet, ite_eq_right (fun hc => False.elim (hk hc))] at hsl
          rw [hsp.2] at hraw; exact hfvs.2.2.2.2.1 fk raw fst hraw hsl hnone
      . rw [hsp.2]
        refine And.intro (fun _ _ => by rw [lookupAssoc_assocSet]; simp only [ite_true]; exact hvv.2)
          (slotFieldsWf_remove_set fi vst fvs hfvs.2.2.2.2.2)
    refine And.intro (fun x lx hx => ?_) hWf.2
    rw [lookupAssoc_assocUpdate x target _ L (Exists.intro ex hex.1)] at hx
    by_cases hxt : x = target
    . subst hxt; simp only [ite_true] at hx; cases Option.some.inj hx
      exact Exists.intro _ (And.intro (lookupAssoc_cons_eq ..) (localStateWf_setLocal hnew))
    . rw [ite_eq_right (fun hc => False.elim (hxt hc))] at hx
      cases hWf.1 x lx hx with | intro vx hvx =>
      exact Exists.intro vx (And.intro (by dsimp [Store.setLocal]; rw [lookupAssoc_cons_ne hxt]; exact hvx.1) (localStateWf_setLocal hvx.2))
  | @subCoerce dst src targetTy lst hsrc hfit hwf hsub =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    cases retagRVal_state_sound hP hCtx hD hfit hsub.1 (hasWf_tyHeadsOk r G D targetTy hwf) hWf.2 hv.2 with
    | intro s1 h1 => cases h1 with | intro v' h2 =>
    simp only [Step, withLocal, stepSubCoerce, hv.1, h2.1] at hStep
    cases StepResult.stepped.inj hStep; exact storeWf_ext_insert hWf h2.2.1 (localWf_of_val h2.2.2)
  | @castPtr dst src targetTy lst m1 u m2 tv u' v' hsrc ho ht hwf _ _ _ _ _ =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    have he := localStateWf_erased lst v hv.2; rw [ho] at he
    cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at he; cases he.1)
    simp only [Step, withLocal, hv.1, ht] at hStep
    cases StepResult.stepped.inj hStep
    rw [ht]; exact storeWf_ext_insert hWf (StoreExt.refl hWf.2) (localWf_of_val (And.intro rfl (by have := hasWf_tyHeadsOk r G D targetTy hwf; rwa [ht] at this)))
  | @call dstOpt callee args callArgs f hf _ _ hargs hwf =>
    have hsp := arrGet?_spec hf
    have hblt : Nat.blt callee P.fns.size = true := Nat.blt_eq.mpr hsp.1
    have hab := allBound_of_listAll2 hWf callArgs f.params hargs
    simp only [Step, hblt, hab] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hStep
    cases dstOpt with
    | none => cases StepResult.stepped.inj hStep; exact hWf
    | some dst =>
      rw [hsp.2] at hStep
      have ha := allocDefault_ok (ts := ts) (rho := rho) (now := now) hWf.2 (hasWf_tyHeadsOk r G D _ hwf)
      cases StepResult.stepped.inj hStep; exact storeWf_ext_insert hWf ha.1 (localWf_of_val ha.2.1)
  | @dynAnyDowncast dst src targetTy lst ptr lObj hsrc ho _ hwf _ =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    have he := localStateWf_erased lst v hv.2; rw [ho] at he; cases ptr
    cases v <;> try (dsimp [RVal.erasedTy, eraseTy] at he; cases he.1)
    have hlive : st.alive _ = true := he.2.2
    simp only [Step, withLocal, hv.1, hlive] at hStep; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hStep
    have ha := allocDefault_ok (ts := ts) (rho := rho) (now := now) hWf.2 (hasWf_tyHeadsOk r G D targetTy hwf)
    cases StepResult.stepped.inj hStep; exact storeWf_ext_insert hWf ha.1 (localWf_of_val ha.2.1)
  | @dropLocal src lst hsrc _ =>
    rw [<- lookupAssoc_eq_localLookup] at hsrc
    cases hWf.1 src lst hsrc with | intro v hv =>
    have he := localStateWf_erased lst v hv.2
    simp only [Step, withLocal, hv.1] at hStep
    have hrm : st.removeLocal src = st' := by
      cases v
      all_goals try exact StepResult.stepped.inj hStep
      . have hlive : st.alive _ = true := he.2.2; simp only [hlive, ite_true] at hStep; exact StepResult.stepped.inj hStep
      . cases ho : lst.outerTy with
        | adt aid2 args2 => rw [ho] at he; cases (ErasedTy.adt.inj he.1).1; have hblt : Nat.blt _ P.adts.size = true := Nat.blt_eq.mpr he.2.1.1; simp only [hblt, ite_true] at hStep; exact StepResult.stepped.inj hStep
        | dynTrait ptr _ => cases ptr; rw [ho] at he; cases he.1
        | _ => rw [ho] at he; dsimp [RVal.erasedTy, eraseTy] at he; cases he.1
    rw [<- hrm]
    refine And.intro (fun x lx hx => ?_) hWf.2
    rw [lookupAssoc_eq_localRemove] at hx
    by_cases hxs : x = src
    . simp only [hxs, ite_true] at hx; exact nomatch hx
    . rw [ite_eq_right (fun hc => False.elim (hxs hc))] at hx
      cases hWf.1 x lx hx with | intro vx hvx =>
      exact Exists.intro vx (And.intro (by dsimp [Store.removeLocal]; rw [lookupAssoc_remove_ne hxs]; exact hvx.1)
        (@localStateWfAux_ext P ts M rho now st (st.removeLocal src) (fun _ ha => And.intro ha (And.intro rfl (And.intro rfl rfl))) vx lx hvx.2))
  | @ret srcOpt hret =>
    cases srcOpt with
    | none => exact nomatch hStep
    | some src =>
      cases hret with | intro lst hl =>
      have hll := hl.1; rw [<- lookupAssoc_eq_localLookup] at hll
      cases hWf.1 src lst hll with | intro _ hv =>
      simp only [Step, withLocal, hv.1] at hStep; exact nomatch hStep

end MiniRustTy
