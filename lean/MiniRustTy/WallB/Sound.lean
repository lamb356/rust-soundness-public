/-
  MiniRustTy.WallB.Sound
  End-to-end soundness of the zero-axiom computable Wall B checker
  (`checkProgWallB_zero_err`, `checkWallBCoherence_sound`,
  `wallB_checker_sound`) and lifting of Wall A's untouched `Soundness/*`
  theorems (`wallB_entails_sound`, `wallB_impl_anchor_invariance`,
  `wallB_preservation_and_progress`, `wallB_no_ex_falso`,
  `wallB_no_static_forgery`) to every accepted Wall B program.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallB.Checker
import MiniRustTy.Checker.Sound
import MiniRustTy.Soundness.NonVacuity
import MiniRustTy.Soundness.Anchor
import MiniRustTy.Soundness.Preservation
import MiniRustTy.Soundness.Progress

namespace MiniRustTy

/- 1. Fail-closed zero-fuel guarantee (`[]` axioms) & `ResolverSound` -/
theorem checkProgWallB_zero_err (p : Prog) : checkProgWallB 0 p = .error .fuelExhausted := rfl

theorem wallBResolverSound (p : Prog) :
    ResolverSound p (wallBTraitSystem p) (wallBResolver p) (fun n s ta => (n, (eraseTy s, eraseArgs ta))) :=
  And.intro
    (fun _ _ _ _ _ _ _ h => by dsimp only [wallBTraitSystem, wallBResolver] at h |-; rw [h])
    (fun _ _ _ _ _ u h => Exists.intro u h)

/- 2. Bridge between `wbApplyE*` and `SoundCoh.applyE*`, plus disjointness -/
section
variable (sig : Nat -> ErasedTy)
mutual
  private theorem wbApplyEArg_eq : forall a, wbApplyEArg sig a = applyEArg sig a
    | .const _ => rfl | .ty t => congrArg ErasedArg.ty (wbApplyETy_eq t)
  private theorem wbApplyEArgs_eq : forall xs, wbApplyEArgs sig xs = applyEArgs sig xs
    | [] => rfl | a :: r => by dsimp only [wbApplyEArgs, applyEArgs]; rw [wbApplyEArg_eq a, wbApplyEArgs_eq r]
  private theorem wbApplyEAb_eq : forall xs, wbApplyEAb sig xs = applyEAb sig xs
    | [] => rfl | (_, (_, t)) :: r => by dsimp only [wbApplyEAb, applyEAb]; rw [wbApplyETy_eq t, wbApplyEAb_eq r]
  private theorem wbApplyETy_eq : forall t, wbApplyETy sig t = applyETy sig t
    | .prim _ | .tvar _ => rfl
    | .ref _ u => congrArg _ (wbApplyETy_eq u)
    | .rawPtr _ u => congrArg _ (wbApplyETy_eq u)
    | .adt _ a => congrArg _ (wbApplyEArgs_eq a)
    | .opaqueRef _ a => congrArg _ (wbApplyEArgs_eq a)
    | .closureRef _ a => congrArg _ (wbApplyEArgs_eq a)
    | .proj s _ ta _ ga => by dsimp only [wbApplyETy, applyETy]; rw [wbApplyETy_eq s, wbApplyEArgs_eq ta, wbApplyEArgs_eq ga]
    | .dynTrait _ ta ab => by dsimp only [wbApplyETy, applyETy]; rw [wbApplyEArgs_eq ta, wbApplyEAb_eq ab]
    | .fnPtr ps r => by dsimp only [wbApplyETy, applyETy]; rw [wbApplyETys_eq ps, wbApplyETy_eq r]
  private theorem wbApplyETys_eq : forall ts, wbApplyETys sig ts = applyETys sig ts
    | [] => rfl | t :: r => by dsimp only [wbApplyETys, applyETys]; rw [wbApplyETy_eq t, wbApplyETys_eq r]
end
end

private theorem matchNegImplHeader_inst {im : ImplDef} {es : ErasedTy} {tr : TraitId} {ea : List ErasedArg}
    (h : matchNegImplHeader im es tr ea = true) :
    im.isNeg = true /\ im.traitId = tr /\
    exists sig : Nat -> ErasedTy, (forall k, im.arityTy <= k -> sig k = .tvar k) /\
      wbApplyETy sig (eraseTy im.selfTy) = es /\ wbApplyEArgs sig (eraseArgs im.targs) = ea := by
  dsimp only [matchNegImplHeader] at h
  cases hn : im.isNeg with | false => simp only [hn] at h; exact nomatch h | true =>
  simp only [hn] at h; cases htr : Nat.beq im.traitId tr with | false => simp only [htr] at h; exact nomatch h | true =>
  simp only [htr] at h; cases hm1 : matchErasedTy im.arityTy (eraseTy im.selfTy) es [] with
  | none => simp only [hm1] at h; exact nomatch h
  | some e1 =>
    simp only [hm1] at h; cases hm2 : matchErasedArgs im.arityTy (eraseArgs im.targs) ea e1 with
    | none => simp only [hm2] at h; exact nomatch h
    | some e2 =>
      let r1 := wbMET im.arityTy (eraseTy im.selfTy) es [] e1 hm1
      let r2 := wbMEAs im.arityTy (eraseArgs im.targs) ea e1 e2 hm2
      exact And.intro rfl (And.intro (Nat.eq_of_beq_eq_true htr) (Exists.intro (wbEnvLookup im.arityTy e2)
        (And.intro (fun k hk => by dsimp only [wbEnvLookup]; rw [wbBlt_false_of_le hk])
          (And.intro (r1.2 e2 r2.1) (r2.2 e2 (fun _ _ x => x))))))

private theorem wbPairDisjoint_false {d rem : Nat} {c : FailCode} {im1 im2 : ImplDef}
    {es : ErasedTy} {ea : List ErasedArg}
    (hd : (engCheckPairDisjoint d c im1.arityTy im2.arityTy im1.selfTy im1.targs im2.selfTy im2.targs rem).val = .t)
    {s1 s2 : Nat -> ErasedTy}
    (hr1 : forall k, im1.arityTy <= k -> s1 k = .tvar k)
    (hs1 : wbApplyETy s1 (eraseTy im1.selfTy) = es) (ha1 : wbApplyEArgs s1 (eraseArgs im1.targs) = ea)
    (hr2 : forall k, im2.arityTy <= k -> s2 k = .tvar k)
    (hs2 : wbApplyETy s2 (eraseTy im2.selfTy) = es) (ha2 : wbApplyEArgs s2 (eraseArgs im2.targs) = ea) :
    False :=
  pairDisjoint_inst_false hd hr1
    ((wbApplyETy_eq s1 _).symm.trans hs1) ((wbApplyEArgs_eq s1 _).symm.trans ha1) hr2
    ((wbApplyETy_eq s2 _).symm.trans hs2) ((wbApplyEArgs_eq s2 _).symm.trans ha2)

/- 3. MGU unification soundness for Wall B lattice meets -/
private def WbEnvSat (tau : Nat -> ErasedTy) (env : List (Prod Nat ErasedTy)) : Prop :=
  forall k u, wbLookup env k = some u -> tau k = wbApplyETy tau u

private theorem wbWalkETy_sat {tau : Nat -> ErasedTy} {env : List (Prod Nat ErasedTy)}
    (hs : WbEnvSat tau env) : forall f t t', wbWalkETy env f t = some t' -> wbApplyETy tau t = wbApplyETy tau t'
  | 0, _, _, h => nomatch h
  | f + 1, .tvar k, t', h => by
    dsimp only [wbWalkETy] at h
    cases hl : wbLookup env k with
    | none => simp only [hl] at h; cases h; rfl
    | some u => simp only [hl] at h; exact (hs k u hl).trans (wbWalkETy_sat hs f u t' h)
  | _ + 1, .prim _, _, h | _ + 1, .ref .., _, h | _ + 1, .rawPtr .., _, h | _ + 1, .adt .., _, h
  | _ + 1, .proj .., _, h | _ + 1, .dynTrait .., _, h | _ + 1, .fnPtr .., _, h
  | _ + 1, .opaqueRef .., _, h | _ + 1, .closureRef .., _, h => by dsimp only [wbWalkETy] at h; cases h; rfl

private theorem wbUnifyBind_sat {tau : Nat -> ErasedTy} {env e' : List (Prod Nat ErasedTy)}
    {k : Nat} {t : ErasedTy} {f : Nat}
    (hs : WbEnvSat tau env) (heq : tau k = wbApplyETy tau t)
    (h : wbUnifyBind k t env f = .ok e') : WbEnvSat tau e' := by
  have hcons : WbEnvSat tau ((k, t) :: env) := fun j u hl => by
    dsimp only [wbLookup] at hl
    cases hkj : Nat.beq k j with
    | true => simp only [hkj] at hl; cases hl; rw [<- Nat.eq_of_beq_eq_true hkj]; exact heq
    | false => simp only [hkj] at hl; exact hs j u hl
  cases t with
  | tvar j =>
    dsimp only [wbUnifyBind] at h
    cases hkj : Nat.beq k j with
    | true => simp only [hkj] at h; cases h; exact hs
    | false => simp only [hkj] at h; cases h; exact hcons
  | _ =>
    dsimp only [wbUnifyBind] at h
    split at h
    . exact nomatch h
    . exact nomatch h
    . cases h; exact hcons

private theorem wbUnifyList_sat {a : Type} {tau : Nat -> ErasedTy}
    {step : a -> a -> List (Prod Nat ErasedTy) -> WbUnifyRes} {eqA : a -> a -> Prop}
    (hstep : forall x y env e', WbEnvSat tau env -> eqA x y -> step x y env = .ok e' -> WbEnvSat tau e') :
    forall xs ys env e', WbEnvSat tau env -> listAll2 eqA xs ys -> wbUnifyList step xs ys env = .ok e' -> WbEnvSat tau e'
  | [], [], _, _, hs, _, h => by cases h; exact hs
  | x :: r1, y :: r2, env, e', hs, hall, h => by
    dsimp only [wbUnifyList] at h
    cases hu : step x y env with
    | ok e1 => simp only [hu] at h; exact wbUnifyList_sat hstep r1 r2 e1 e' (hstep x y env e1 hs hall.1 hu) hall.2 h
    | disj | unk => simp only [hu] at h; exact nomatch h
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => nomatch h

private theorem wbUnifyArgWith_sat {tau : Nat -> ErasedTy}
    {step : ErasedTy -> ErasedTy -> List (Prod Nat ErasedTy) -> WbUnifyRes}
    (hstep : forall x y env e', WbEnvSat tau env -> wbApplyETy tau x = wbApplyETy tau y -> step x y env = .ok e' -> WbEnvSat tau e') :
    forall a b env e', WbEnvSat tau env -> wbApplyEArg tau a = wbApplyEArg tau b -> wbUnifyArgWith step a b env = .ok e' -> WbEnvSat tau e'
  | .ty a, .ty b, env, e', hs, heq, h => hstep a b env e' hs (ErasedArg.ty.inj heq) h
  | .const a, .const b, env, e', hs, _, h => by
    dsimp only [wbUnifyArgWith] at h
    cases hb : beqErasedArg (.const a) (.const b) with
    | true => simp only [hb] at h; cases h; exact hs | false => simp only [hb] at h; exact nomatch h
  | .ty _, .const _, _, _, _, _, h | .const _, .ty _, _, _, _, _, h => nomatch h

private theorem wbUnifyAbWith_sat {tau : Nat -> ErasedTy}
    {step : ErasedTy -> ErasedTy -> List (Prod Nat ErasedTy) -> WbUnifyRes}
    (hstep : forall x y env e', WbEnvSat tau env -> wbApplyETy tau x = wbApplyETy tau y -> step x y env = .ok e' -> WbEnvSat tau e') :
    forall a b env e', WbEnvSat tau env -> (wbApplyETy tau a.2.2 = wbApplyETy tau b.2.2) -> wbUnifyAbWith step a b env = .ok e' -> WbEnvSat tau e'
  | (d1, (a1, t1)), (d2, (a2, t2)), env, e', hs, heq, h => by
    dsimp only [wbUnifyAbWith] at h
    cases hb : wbAnd (Nat.beq d1 d2) (Nat.beq a1 a2) with
    | false => simp only [hb] at h; exact nomatch h | true => simp only [hb] at h; exact hstep t1 t2 env e' hs heq h

private theorem listAll2_of_applyEArgs {tau : Nat -> ErasedTy} :
    forall xs ys, wbApplyEArgs tau xs = wbApplyEArgs tau ys -> listAll2 (fun a b => wbApplyEArg tau a = wbApplyEArg tau b) xs ys
  | [], [], _ => trivial
  | _ :: r1, _ :: r2, h => let .intro h1 h2 := List.cons.inj h; And.intro h1 (listAll2_of_applyEArgs r1 r2 h2)
  | [], _ :: _, h | _ :: _, [], h => nomatch h

private theorem listAll2_of_applyEAb {tau : Nat -> ErasedTy} :
    forall xs ys, wbApplyEAb tau xs = wbApplyEAb tau ys -> listAll2 (fun a b => wbApplyETy tau a.2.2 = wbApplyETy tau b.2.2) xs ys
  | [], [], _ => trivial
  | (_, (_, _)) :: r1, (_, (_, _)) :: r2, h =>
    let .intro hp h2 := List.cons.inj h; And.intro (congrArg (fun p => p.2.2) hp) (listAll2_of_applyEAb r1 r2 h2)
  | [], _ :: _, h | _ :: _, [], h => nomatch h

private theorem listAll2_of_applyETys {tau : Nat -> ErasedTy} :
    forall xs ys, wbApplyETys tau xs = wbApplyETys tau ys -> listAll2 (fun a b => wbApplyETy tau a = wbApplyETy tau b) xs ys
  | [], [], _ => trivial
  | _ :: r1, _ :: r2, h => let .intro h1 h2 := List.cons.inj h; And.intro h1 (listAll2_of_applyETys r1 r2 h2)
  | [], _ :: _, h | _ :: _, [], h => nomatch h

private theorem wbUnifyVarRight_sat {tau : Nat -> ErasedTy} {mf f j : Nat} {a : ErasedTy} {env e' : List (Prod Nat ErasedTy)}
    (hs : WbEnvSat tau env) (hab : wbApplyETy tau a = tau j) (h : wbUnifyVarRight mf f a j env = .ok e') : WbEnvSat tau e' := by
  dsimp only [wbUnifyVarRight] at h
  cases hlt : Nat.blt j mf with | true => simp only [hlt] at h; exact wbUnifyBind_sat hs hab.symm h | false => simp only [hlt] at h; exact nomatch h

private theorem wbUnifyVarLeft_sat {tau : Nat -> ErasedTy} {mf f i : Nat} {b : ErasedTy} {env e' : List (Prod Nat ErasedTy)}
    (hs : WbEnvSat tau env) (hab : tau i = wbApplyETy tau b) (h : wbUnifyVarLeft mf f i b env = .ok e') : WbEnvSat tau e' := by
  dsimp only [wbUnifyVarLeft] at h
  cases hlt : Nat.blt i mf with | true => simp only [hlt] at h; exact wbUnifyBind_sat hs hab h | false => simp only [hlt] at h; exact nomatch h

private theorem wbUnifyHead_sat {tau : Nat -> ErasedTy} {mf f : Nat}
    {step : ErasedTy -> ErasedTy -> List (Prod Nat ErasedTy) -> WbUnifyRes}
    (hstep : forall x y env e', WbEnvSat tau env -> wbApplyETy tau x = wbApplyETy tau y -> step x y env = .ok e' -> WbEnvSat tau e')
    {a b : ErasedTy} {env e' : List (Prod Nat ErasedTy)}
    (hs : WbEnvSat tau env) (hab : wbApplyETy tau a = wbApplyETy tau b)
    (h : wbUnifyHead mf f step env a b = .ok e') : WbEnvSat tau e' := by
  have hArgs := wbUnifyList_sat (wbUnifyArgWith_sat hstep)
  have hAb := wbUnifyList_sat (wbUnifyAbWith_sat hstep)
  have hTys := wbUnifyList_sat hstep
  cases a with
  | tvar i =>
    cases b with
    | tvar j =>
      dsimp only [wbUnifyHead] at h
      cases hij : Nat.beq i j with
      | true => simp only [hij] at h; cases h; exact hs
      | false =>
        simp only [hij] at h
        cases hlt1 : Nat.blt i mf with
        | true => simp only [hlt1] at h; exact wbUnifyBind_sat hs hab h
        | false => simp only [hlt1] at h; exact wbUnifyVarRight_sat hs hab h
    | _ => exact wbUnifyVarLeft_sat hs hab h
  | prim p1 =>
    cases b with
    | tvar _ => exact wbUnifyVarRight_sat hs hab h
    | prim p2 => dsimp only [wbUnifyHead] at h; cases hp : wbUnifyPrim p1 p2 with | true => simp only [hp] at h; cases h; exact hs | false => simp only [hp] at h; exact nomatch h
    | _ => exact nomatch h
  | ref m1 u1 =>
    cases b with
    | tvar _ => exact wbUnifyVarRight_sat hs hab h
    | ref m2 u2 => dsimp only [wbUnifyHead] at h; cases hm : wbUnifyMut m1 m2 with | true => simp only [hm] at h; exact hstep u1 u2 env e' hs (ErasedTy.ref.inj hab).2 h | false => simp only [hm] at h; exact nomatch h
    | _ => exact nomatch h
  | rawPtr m1 u1 =>
    cases b with
    | tvar _ => exact wbUnifyVarRight_sat hs hab h
    | rawPtr m2 u2 => dsimp only [wbUnifyHead] at h; cases hm : wbUnifyMut m1 m2 with | true => simp only [hm] at h; exact hstep u1 u2 env e' hs (ErasedTy.rawPtr.inj hab).2 h | false => simp only [hm] at h; exact nomatch h
    | _ => exact nomatch h
  | adt i1 a1 =>
    cases b with
    | tvar _ => exact wbUnifyVarRight_sat hs hab h
    | adt i2 a2 => dsimp only [wbUnifyHead] at h; cases hi : Nat.beq i1 i2 with | true => simp only [hi] at h; exact hArgs a1 a2 env e' hs (listAll2_of_applyEArgs a1 a2 (ErasedTy.adt.inj hab).2) h | false => simp only [hi] at h; exact nomatch h
    | _ => exact nomatch h
  | opaqueRef i1 a1 =>
    cases b with
    | tvar _ => exact wbUnifyVarRight_sat hs hab h
    | opaqueRef i2 a2 => dsimp only [wbUnifyHead] at h; cases hi : Nat.beq i1 i2 with | true => simp only [hi] at h; exact hArgs a1 a2 env e' hs (listAll2_of_applyEArgs a1 a2 (ErasedTy.opaqueRef.inj hab).2) h | false => simp only [hi] at h; exact nomatch h
    | _ => exact nomatch h
  | closureRef i1 a1 =>
    cases b with
    | tvar _ => exact wbUnifyVarRight_sat hs hab h
    | closureRef i2 a2 => dsimp only [wbUnifyHead] at h; cases hi : Nat.beq i1 i2 with | true => simp only [hi] at h; exact hArgs a1 a2 env e' hs (listAll2_of_applyEArgs a1 a2 (ErasedTy.closureRef.inj hab).2) h | false => simp only [hi] at h; exact nomatch h
    | _ => exact nomatch h
  | proj s1 tr1 ta1 as1 ga1 =>
    cases b with
    | tvar _ => exact wbUnifyVarRight_sat hs hab h
    | proj s2 tr2 ta2 as2 ga2 =>
      dsimp only [wbUnifyHead] at h
      cases hp : wbAnd (Nat.beq tr1 tr2) (Nat.beq as1 as2) with
      | false => simp only [hp] at h; exact nomatch h
      | true =>
        simp only [hp] at h
        let .intro hps (.intro _ (.intro hpta (.intro _ hpga))) := ErasedTy.proj.inj hab
        cases hu1 : step s1 s2 env with
        | ok e1 =>
          simp only [hu1] at h; have hs1 := hstep s1 s2 env e1 hs hps hu1
          cases hu2 : wbUnifyList (wbUnifyArgWith step) ta1 ta2 e1 with
          | ok e2 => simp only [hu2] at h; exact hArgs ga1 ga2 e2 e' (hArgs ta1 ta2 e1 e2 hs1 (listAll2_of_applyEArgs ta1 ta2 hpta) hu2) (listAll2_of_applyEArgs ga1 ga2 hpga) h
          | disj | unk => simp only [hu2] at h; exact nomatch h
        | disj | unk => simp only [hu1] at h; exact nomatch h
    | _ => exact nomatch h
  | dynTrait tr1 ta1 ab1 =>
    cases b with
    | tvar _ => exact wbUnifyVarRight_sat hs hab h
    | dynTrait tr2 ta2 ab2 =>
      dsimp only [wbUnifyHead] at h
      cases htr : Nat.beq tr1 tr2 with
      | false => simp only [htr] at h; exact nomatch h
      | true =>
        simp only [htr] at h; let .intro _ (.intro hta hab0) := ErasedTy.dynTrait.inj hab
        cases hu1 : wbUnifyList (wbUnifyArgWith step) ta1 ta2 env with
        | ok e1 => simp only [hu1] at h; exact hAb ab1 ab2 e1 e' (hArgs ta1 ta2 env e1 hs (listAll2_of_applyEArgs ta1 ta2 hta) hu1) (listAll2_of_applyEAb ab1 ab2 hab0) h
        | disj | unk => simp only [hu1] at h; exact nomatch h
    | _ => exact nomatch h
  | fnPtr ps1 r1 =>
    cases b with
    | tvar _ => exact wbUnifyVarRight_sat hs hab h
    | fnPtr ps2 r2 =>
      dsimp only [wbUnifyHead] at h
      let .intro hps hr := ErasedTy.fnPtr.inj hab
      cases hu1 : wbUnifyList step ps1 ps2 env with
      | ok e1 => simp only [hu1] at h; exact hstep r1 r2 e1 e' (hTys ps1 ps2 env e1 hs (listAll2_of_applyETys ps1 ps2 hps) hu1) hr h
      | disj | unk => simp only [hu1] at h; exact nomatch h
    | _ => exact nomatch h

private theorem wbUnifyTy_sat (tau : Nat -> ErasedTy) (mf : Nat) :
    forall f t1 t2 env e', WbEnvSat tau env -> wbApplyETy tau t1 = wbApplyETy tau t2 ->
      wbUnifyTy mf f t1 t2 env = .ok e' -> WbEnvSat tau e'
  | 0, _, _, _, _, _, _, h => nomatch h
  | f + 1, t1, t2, env, e', hs, heq, h => by
    dsimp only [wbUnifyTy] at h
    cases hw1 : wbWalkETy env (f + 1) t1 with
    | none => simp only [hw1] at h; exact nomatch h
    | some a =>
      simp only [hw1] at h
      cases hw2 : wbWalkETy env (f + 1) t2 with
      | none => simp only [hw2] at h; exact nomatch h
      | some b =>
        simp only [hw2] at h
        have hab := (wbWalkETy_sat hs (f + 1) t1 a hw1).symm.trans (heq.trans (wbWalkETy_sat hs (f + 1) t2 b hw2))
        exact wbUnifyHead_sat (wbUnifyTy_sat tau mf f) hs hab h

private theorem wbUnifyArgs_sat (tau : Nat -> ErasedTy) (mf f : Nat)
    (a b : List ErasedArg) (env e' : List (Prod Nat ErasedTy))
    (hs : WbEnvSat tau env) (heq : wbApplyEArgs tau a = wbApplyEArgs tau b)
    (h : wbUnifyArgs mf f a b env = .ok e') : WbEnvSat tau e' :=
  wbUnifyList_sat (wbUnifyArgWith_sat (wbUnifyTy_sat tau mf f)) a b env e' hs (listAll2_of_applyEArgs a b heq) h

private theorem wbNormMapArgs_sat {tau : Nat -> ErasedTy} {f : ErasedTy -> ErasedTy}
    (hf : forall t, wbApplyETy tau (f t) = wbApplyETy tau t) :
    forall xs, wbApplyEArgs tau (wbNormMapArgs f xs) = wbApplyEArgs tau xs
  | [] => rfl
  | .const c :: r => by dsimp only [wbNormMapArgs, wbNormMapArg, wbApplyEArgs, wbApplyEArg]; exact congrArg (List.cons (.const c)) (wbNormMapArgs_sat hf r)
  | .ty t :: r => by dsimp only [wbNormMapArgs, wbNormMapArg, wbApplyEArgs, wbApplyEArg]; rw [hf t, wbNormMapArgs_sat hf r]

private theorem wbNormMapAb_sat {tau : Nat -> ErasedTy} {f : ErasedTy -> ErasedTy}
    (hf : forall t, wbApplyETy tau (f t) = wbApplyETy tau t) :
    forall xs, wbApplyEAb tau (wbNormMapAb f xs) = wbApplyEAb tau xs
  | [] => rfl
  | (_, (_, t)) :: r => by dsimp only [wbNormMapAb, wbApplyEAb]; rw [hf t, wbNormMapAb_sat hf r]

private theorem wbNormMapTys_sat {tau : Nat -> ErasedTy} {f : ErasedTy -> ErasedTy}
    (hf : forall t, wbApplyETy tau (f t) = wbApplyETy tau t) :
    forall xs, wbApplyETys tau (wbNormMapTys f xs) = wbApplyETys tau xs
  | [] => rfl
  | t :: r => by dsimp only [wbNormMapTys, wbApplyETys]; rw [hf t, wbNormMapTys_sat hf r]

private theorem wbNormETy_sat (tau : Nat -> ErasedTy) (env : List (Prod Nat ErasedTy)) (hs : WbEnvSat tau env) :
    forall d t, wbApplyETy tau (wbNormETy env d t) = wbApplyETy tau t
  | 0, _ => rfl
  | d + 1, t => by
    dsimp only [wbNormETy]
    cases hw : wbWalkETy env (d + 1) t with
    | none => rfl
    | some w =>
      have hwt := (wbWalkETy_sat hs (d + 1) t w hw).symm
      have ih := wbNormETy_sat tau env hs d
      cases w with
      | prim _ | tvar _ => exact hwt
      | ref _ u => dsimp only [wbApplyETy]; rw [ih u]; exact hwt
      | rawPtr _ u => dsimp only [wbApplyETy]; rw [ih u]; exact hwt
      | adt _ xs | opaqueRef _ xs | closureRef _ xs => dsimp only [wbApplyETy]; rw [wbNormMapArgs_sat ih xs]; exact hwt
      | proj s _ ta _ ga => dsimp only [wbApplyETy]; rw [ih s, wbNormMapArgs_sat ih ta, wbNormMapArgs_sat ih ga]; exact hwt
      | dynTrait _ ta ab => dsimp only [wbApplyETy]; rw [wbNormMapArgs_sat ih ta, wbNormMapAb_sat ih ab]; exact hwt
      | fnPtr ps r => dsimp only [wbApplyETy]; rw [wbNormMapTys_sat ih ps, ih r]; exact hwt

private theorem wbNormEArgs_sat (tau : Nat -> ErasedTy) (env : List (Prod Nat ErasedTy)) (hs : WbEnvSat tau env) (d : Nat)
    (xs : List ErasedArg) : wbApplyEArgs tau (wbNormEArgs env d xs) = wbApplyEArgs tau xs :=
  wbNormMapArgs_sat (wbNormETy_sat tau env hs d) xs

/- 4. `checkWallBSpecEdge_sound`, `checkWallBMeet_sound`, `checkWallBCoherence_sound` -/
private theorem checkWallBSpecEdge_sound {p : Prog} {sIdx gIdx rem : Nat}
    (h : (checkWallBSpecEdge p sIdx gIdx rem).val = .t) : SpecEdgeOk p sIdx gIdx := by
  dsimp only [checkWallBSpecEdge] at h
  cases hd : (implAt p gIdx).isDefault with | false => simp only [hd] at h; exact nomatch h | true =>
  simp only [hd] at h; cases hi : wbNoImpossible (implAt p sIdx).clauses with | false => simp only [hi] at h; exact nomatch h | true =>
  simp only [hi] at h; cases hs : wbFindNonErasedSubst (implAt p gIdx) (implAt p sIdx) with
  | none => simp only [hs] at h; exact nomatch h
  | some th =>
    cases th with | mk thL thT =>
    simp only [hs] at h; cases ha : checkSubstAlwaysAppWith (implAt p gIdx) (implAt p sIdx) thL thT with
    | false => simp only [ha] at h; exact nomatch h
    | true =>
      simp only [ha] at h; cases ho : wbAssocOverrideOk (implAt p gIdx) (implAt p sIdx) thL thT with
      | false => simp only [ho] at h; exact nomatch h
      | true =>
        simp only [ho] at h; cases he : wbExtraClausesOk p (implAt p gIdx) (implAt p sIdx) thL thT with
        | false => simp only [he] at h; exact nomatch h
        | true =>
          dsimp only [wbFindNonErasedSubst] at hs
          split at hs
          . rename_i hbq; cases hs
            let .intro hts hta := wbAnd_true hbq
            let .intro hHdr ha1 := wbAnd_true ha; let .intro hActL ha2 := wbAnd_true ha1
            let .intro hActT ha3 := wbAnd_true ha2; let .intro hNdL hNdT := wbAnd_true ha3
            let .intro hnp1 hhdr2 := wbAnd_true hHdr; let .intro hnpS hnpA := wbAnd_true hnp1
            let .intro hng hnp2 := wbAnd_true hhdr2; let .intro hngS hngA := wbAnd_true hng
            let .intro hspS hspA := wbAnd_true hnp2
            exact And.intro hd (And.intro hi (Exists.intro _ (Exists.intro _
              (And.intro (And.intro (wbBuildList_len _ _ 0 _) (And.intro (wbBuildList_len _ _ 0 _)
                (And.intro (beqTy_eq _ _ hts) (And.intro (beqArgs_eq _ _ hta)
                  (And.intro hnpS (And.intro hnpA (And.intro hngS (And.intro hngA (And.intro hspS (And.intro hspA
                    (And.intro (wbAll_true hActL) (And.intro (wbAll_true hActT) (And.intro hNdL hNdT)))))))))))))
                (And.intro ho he)))))
          . exact nomatch hs

private theorem wbMguClausePool_mem {im : ImplDef} {off mf : Nat} {env : List (Prod Nat ErasedTy)}
    {ep : ErasedPred} (m : List.Mem ep (wbMguClausePool im off mf env)) :
    exists c, List.Mem c im.clauses /\
      wbApplyEPred (fun k => wbNormETy env 32 (.tvar (wbShiftVar im.arityTy off mf k))) (erasePred c) = ep := by
  let .intro c (.intro mc heq) := List.mem_map.mp m
  exact Exists.intro c (And.intro mc heq)

private theorem checkWallBMeet_sound {p : Prog} (hHyg : ImplFlagHygiene p)
    {i j rem : Nat} (hi : i < p.impls.size) (hj : j < p.impls.size)
    {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg}
    (hmI : matchImplHeader (implAt p i) es tr ea = true)
    (hmJ : matchImplHeader (implAt p j) es tr ea = true)
    (h : (checkWallBMeet p i j rem).val = .t) :
    (implAt p i).isDefault = true /\ (implAt p j).isDefault = true /\
    exists m, m < p.impls.size /\ SpecLt p m i /\ SpecLt p m j /\
      SpecEdgeOk p m i /\ SpecEdgeOk p m j /\
      matchImplHeader (implAt p m) es tr ea = true /\
      MeetClausesCovered (implAt p i) (implAt p j) (implAt p m) es ea := by
  let im1 := implAt p i; let im2 := implAt p j; let mf := im1.arityTy + im2.arityTy
  dsimp only [checkWallBMeet] at h
  cases hdef : wbAnd (implAt p i).isDefault (implAt p j).isDefault with
  | false => simp only [hdef] at h; exact nomatch h
  | true =>
    simp only [hdef] at h; let .intro hd1 hd2 := wbAnd_true hdef
    cases hu : wbUnifyHdrPair (implAt p i).arityTy (eraseTy (implAt p i).selfTy) (eraseArgs (implAt p i).targs)
                              (implAt p j).arityTy (eraseTy (implAt p j).selfTy) (eraseArgs (implAt p j).targs) 64 with
    | unk | disj => simp only [hu] at h; exact nomatch h
    | ok env =>
      simp only [hu] at h
      let .intro m (.intro _ (.intro mm hmc)) := engKAny_t h
      have hmSz : m < p.impls.size := by
        have hr := (mem_rangeList_iff_s 0 p.impls.size m).mp mm; omega
      let imM := implAt p m
      dsimp only [checkWallBMeetCand] at hmc
      cases hlt : wbAnd (checkSpecLt p m i) (checkSpecLt p m j) with
      | false => simp only [hlt] at hmc; exact nomatch hmc
      | true =>
        simp only [hlt] at hmc; let .intro hmi hmj := wbAnd_true hlt
        have hSmi : SpecLt p m i := (checkSpecLt_iff (hHyg m hmSz).2.2 (hHyg i hi).2.2).mp hmi
        have hSmj : SpecLt p m j := (checkSpecLt_iff (hHyg m hmSz).2.2 (hHyg j hj).2.2).mp hmj
        let mguS := wbNormETy env 32 (wbShiftETy im1.arityTy 0 mf (eraseTy im1.selfTy))
        let mguA := wbNormEArgs env 32 (wbShiftEArgs im1.arityTy 0 mf (eraseArgs im1.targs))
        split at hmc
        . exact nomatch hmc
        . rename_i e1 hm1
          split at hmc
          . exact nomatch hmc
          . rename_i eM hm2
            split at hmc
            . exact nomatch hmc
            . rename_i hcl
              let .intro heI heJ := engKAnd_t hmc
              let .intro _ (.intro htr1 (.intro s1 (.intro hr1 (.intro hs1 ha1)))) := wbMatchImplHeader_inst hmI
              let .intro _ (.intro _ (.intro s2 (.intro hr2 (.intro hs2 ha2)))) := wbMatchImplHeader_inst hmJ
              let tau : Nat -> ErasedTy := fun v =>
                if v < im1.arityTy then s1 v else if v < mf then s2 (v - im1.arityTy) else .tvar (v - mf)
              have ht1 : forall k, tau (wbShiftVar im1.arityTy 0 mf k) = s1 k := fun k => by
                dsimp only [wbShiftVar, tau]
                cases hb : Nat.blt k im1.arityTy with
                | true => have hlt1 := Nat.blt_eq.mp hb; simp only [Nat.zero_add, hlt1, ite_true]
                | false =>
                  have hge := wbBlt_false_le hb
                  have hn1 : Not (mf + k < im1.arityTy) := by omega
                  have hn2 : Not (mf + k < mf) := by omega
                  simp only [hn1, hn2, ite_false, show mf + k - mf = k by omega]; exact (hr1 k hge).symm
              have ht2 : forall k, tau (wbShiftVar im2.arityTy im1.arityTy mf k) = s2 k := fun k => by
                dsimp only [wbShiftVar, tau]
                cases hb : Nat.blt k im2.arityTy with
                | true =>
                  have hlt2 := Nat.blt_eq.mp hb
                  have hn1 : Not (im1.arityTy + k < im1.arityTy) := by omega
                  have hltm : im1.arityTy + k < mf := by omega
                  simp only [hn1, hltm, ite_false, ite_true, show im1.arityTy + k - im1.arityTy = k by omega]
                | false =>
                  have hge := wbBlt_false_le hb
                  have hn1 : Not (mf + k < im1.arityTy) := by omega
                  have hn2 : Not (mf + k < mf) := by omega
                  simp only [hn1, hn2, ite_false, show mf + k - mf = k by omega]; exact (hr2 k hge).symm
              have hs1' : wbApplyETy tau (wbShiftETy im1.arityTy 0 mf (eraseTy im1.selfTy)) = es := by
                dsimp only [wbShiftETy]; rw [wbApplyETy_comp]; exact (wbApplyETy_agree_tvars _ s1 _ fun v _ => ht1 v).trans hs1
              have hs2' : wbApplyETy tau (wbShiftETy im2.arityTy im1.arityTy mf (eraseTy im2.selfTy)) = es := by
                dsimp only [wbShiftETy]; rw [wbApplyETy_comp]; exact (wbApplyETy_agree_tvars _ s2 _ fun v _ => ht2 v).trans hs2
              have ha1' : wbApplyEArgs tau (wbShiftEArgs im1.arityTy 0 mf (eraseArgs im1.targs)) = ea := by
                dsimp only [wbShiftEArgs]; rw [wbApplyEArgs_comp]; exact (wbApplyEArgs_agree_tvars _ s1 _ fun v _ => ht1 v).trans ha1
              have ha2' : wbApplyEArgs tau (wbShiftEArgs im2.arityTy im1.arityTy mf (eraseArgs im2.targs)) = ea := by
                dsimp only [wbShiftEArgs]; rw [wbApplyEArgs_comp]; exact (wbApplyEArgs_agree_tvars _ s2 _ fun v _ => ht2 v).trans ha2
              have hSat : WbEnvSat tau env := by
                dsimp only [wbUnifyHdrPair] at hu
                split at hu
                . rename_i e0 hu1
                  exact wbUnifyArgs_sat tau mf 64 _ _ e0 env
                    (wbUnifyTy_sat tau mf 64 _ _ [] e0 (fun _ _ h => nomatch h) (hs1'.trans hs2'.symm) hu1)
                    (ha1'.trans ha2'.symm) hu
                . exact nomatch hu
                . exact nomatch hu
              have hMguS : wbApplyETy tau mguS = es := (wbNormETy_sat tau env hSat 32 _).trans hs1'
              have hMguA : wbApplyEArgs tau mguA = ea := (wbNormEArgs_sat tau env hSat 32 _).trans ha1'
              let r1 := wbMET imM.arityTy (eraseTy imM.selfTy) mguS [] e1 hm1
              let r2 := wbMEAs imM.arityTy (eraseArgs imM.targs) mguA e1 eM hm2
              let sigM0 : Nat -> ErasedTy := fun k =>
                match Nat.blt k imM.arityTy with
                | true => wbApplyETy tau (wbEnvLookup imM.arityTy eM k)
                | false => .tvar k
              have hClM := (hHyg m hmSz).2.1
              let .intro hClMs hClM2 := wbAnd_true hClM; let .intro hClMa _ := wbAnd_true hClM2
              have hMS : wbApplyETy sigM0 (eraseTy imM.selfTy) = es := by
                rw [wbApplyETy_agree imM.arityTy sigM0 (fun k => wbApplyETy tau (wbEnvLookup imM.arityTy eM k))
                    (fun k hk => by dsimp only [sigM0]; rw [Nat.blt_eq.mpr hk]) _ hClMs,
                    <- wbApplyETy_comp, r1.2 eM r2.1, hMguS]
              have hMA : wbApplyEArgs sigM0 (eraseArgs imM.targs) = ea := by
                rw [wbApplyEArgs_agree imM.arityTy sigM0 (fun k => wbApplyETy tau (wbEnvLookup imM.arityTy eM k))
                    (fun k hk => by dsimp only [sigM0]; rw [Nat.blt_eq.mpr hk]) _ hClMa,
                    <- wbApplyEArgs_comp, r2.2 eM (fun _ _ x => x), hMguA]
              have hmMatch : matchImplHeader imM es tr ea = true :=
                wbMatchImplHeader_of_inst hSmi.2.2.1.1 (hSmi.2.2.1.2.2.1.trans htr1) sigM0
                  (fun k hk => by dsimp only [sigM0]; rw [wbBlt_false_of_le hk]) hMS hMA
              refine And.intro hd1 (And.intro hd2 (Exists.intro m (And.intro hmSz
                (And.intro hSmi (And.intro hSmj (And.intro (checkWallBSpecEdge_sound heI)
                  (And.intro (checkWallBSpecEdge_sound heJ) (And.intro hmMatch ?_))))))))
              intro sigM _ hMs' hMa' q mq hsp
              have hqIn := wbAll_true hcl q mq
              simp only [hsp] at hqIn
              have hEqM : wbApplyEPred sigM (erasePred q) = wbApplyEPred tau (wbApplyEPred (wbEnvLookup imM.arityTy eM) (erasePred q)) := by
                rw [wbApplyEPred_comp]
                refine wbApplyEPred_agree_tvars (erasePred q) fun v mv => ?_
                have hmv := wbMemNat_mem v _ (wbAll_true (wbAll_true (hHyg m hmSz).2.2 q mq) v mv)
                have hvs : sigM v = sigM0 v := by
                  cases List.mem_append.mp hmv with
                  | inl m1 => exact wbApplyETy_inj_tvars sigM sigM0 (eraseTy imM.selfTy) (hMs'.trans hMS.symm) v m1
                  | inr m2 => exact wbApplyEArgs_inj_tvars sigM sigM0 (eraseArgs imM.targs) (hMa'.trans hMA.symm) v m2
                have hvlt : v < imM.arityTy := by
                  have hcp := wbEPredsClosed_mem (wbAnd_true hClM2).2 q mq
                  cases hqp : erasePred q with
                  | other => rw [hqp] at mv; exact nomatch mv
                  | sized u => rw [hqp] at hcp mv; exact wbClosed_tvar_lt imM.arityTy u hcp v mv
                  | traitBound s0 _ a0 =>
                    rw [hqp] at hcp mv; let .intro hc1 hc2 := wbAnd_true hcp
                    cases List.mem_append.mp mv with
                    | inl m1 => exact wbClosed_tvar_lt imM.arityTy s0 hc1 v m1
                    | inr m2 => exact wbClosed_args_lt imM.arityTy a0 hc2 v m2
                rw [hvs]; dsimp only [sigM0]; rw [Nat.blt_eq.mpr hvlt]
              cases List.mem_append.mp (wbEPredIn_iff.mp hqIn) with
              | inl mp1 =>
                let .intro ci (.intro mci heq1) := wbMguClausePool_mem mp1
                refine Or.inl (Exists.intro s1 (Exists.intro ci (And.intro hr1 (And.intro hs1 (And.intro ha1 (And.intro mci ?_))))))
                rw [hEqM, <- heq1, wbApplyEPred_comp]
                exact wbApplyEPred_agree_tvars (erasePred ci) fun k _ => (wbNormETy_sat tau env hSat 32 _).trans (ht1 k)
              | inr mp2 =>
                let .intro cj (.intro mcj heq2) := wbMguClausePool_mem mp2
                refine Or.inr (Exists.intro s2 (Exists.intro cj (And.intro hr2 (And.intro hs2 (And.intro ha2 (And.intro mcj ?_))))))
                rw [hEqM, <- heq2, wbApplyEPred_comp]
                exact wbApplyEPred_agree_tvars (erasePred cj) fun k _ => (wbNormETy_sat tau env hSat 32 _).trans (ht2 k)
where
  mem_rangeList_iff_s (start n x : Nat) : List.Mem x (rangeList start n) <-> start <= x /\ x < start + n := by
    induction n generalizing start with
    | zero => exact Iff.intro (fun m => nomatch m) fun (.intro h1 h2) => False.elim (Nat.not_lt_of_ge h1 (by rw [Nat.add_zero] at h2; exact h2))
    | succ k ih =>
      dsimp only [rangeList]
      refine Iff.intro (fun m => ?_) (fun (.intro h1 h2) => ?_)
      . cases m with
        | head => exact And.intro (Nat.le_refl _) (by omega)
        | tail _ mt => let .intro a b := (ih (start + 1)).mp mt; exact And.intro (by omega) (by omega)
      . cases Nat.eq_or_lt_of_le h1 with
        | inl heq => subst heq; exact List.Mem.head _
        | inr hlt => exact List.Mem.tail _ ((ih (start + 1)).mpr (And.intro hlt (by omega)))
  wbClosed_arg_lt (ar : Nat) : forall a, wbEArgClosed ar a = true -> forall v, List.Mem v (wbCollectEArgTvars a) -> v < ar
    | .const _, _, _, m => nomatch m | .ty t, h, v, m => wbClosed_tvar_lt ar t h v m
  wbClosed_args_lt (ar : Nat) : forall xs, wbEArgsClosed ar xs = true -> forall v, List.Mem v (wbCollectEArgsTvars xs) -> v < ar
    | [], _, _, m => nomatch m
    | a :: r, h, v, m =>
      let .intro h1 h2 := wbAnd_true h
      match List.mem_append.mp m with | .inl m1 => wbClosed_arg_lt ar a h1 v m1 | .inr m2 => wbClosed_args_lt ar r h2 v m2
  wbClosed_ab_lt (ar : Nat) : forall xs, wbEAbClosed ar xs = true -> forall v, List.Mem v (wbCollectEAbTvars xs) -> v < ar
    | [], _, _, m => nomatch m
    | (_, (_, t)) :: r, h, v, m =>
      let .intro h1 h2 := wbAnd_true h
      match List.mem_append.mp m with | .inl m1 => wbClosed_tvar_lt ar t h1 v m1 | .inr m2 => wbClosed_ab_lt ar r h2 v m2
  wbClosed_tys_lt (ar : Nat) : forall xs, wbETysClosed ar xs = true -> forall v, List.Mem v (wbCollectETysTvars xs) -> v < ar
    | [], _, _, m => nomatch m
    | t :: r, h, v, m =>
      let .intro h1 h2 := wbAnd_true h
      match List.mem_append.mp m with | .inl m1 => wbClosed_tvar_lt ar t h1 v m1 | .inr m2 => wbClosed_tys_lt ar r h2 v m2
  wbClosed_tvar_lt (ar : Nat) : forall t, wbETyClosed ar t = true -> forall v, List.Mem v (wbCollectETyTvars t) -> v < ar
    | .prim _, _, _, m => nomatch m
    | .tvar k, h, v, m => by cases m with | head => exact Nat.blt_eq.mp h | tail _ mt => exact nomatch mt
    | .ref _ u, h, v, m | .rawPtr _ u, h, v, m => wbClosed_tvar_lt ar u h v m
    | .adt _ a, h, v, m | .opaqueRef _ a, h, v, m | .closureRef _ a, h, v, m => wbClosed_args_lt ar a h v m
    | .proj s _ ta _ ga, h, v, m =>
      let .intro h1 h23 := wbAnd_true h; let .intro h2 h3 := wbAnd_true h23
      match List.mem_append.mp m with
      | .inl m12 => match List.mem_append.mp m12 with | .inl m1 => wbClosed_tvar_lt ar s h1 v m1 | .inr m2 => wbClosed_args_lt ar ta h2 v m2
      | .inr m3 => wbClosed_args_lt ar ga h3 v m3
    | .dynTrait _ ta ab, h, v, m =>
      let .intro h1 h2 := wbAnd_true h
      match List.mem_append.mp m with | .inl m1 => wbClosed_args_lt ar ta h1 v m1 | .inr m2 => wbClosed_ab_lt ar ab h2 v m2
    | .fnPtr ps r, h, v, m =>
      let .intro h1 h2 := wbAnd_true h
      match List.mem_append.mp m with | .inl m1 => wbClosed_tys_lt ar ps h1 v m1 | .inr m2 => wbClosed_tvar_lt ar r h2 v m2

private theorem checkWallBPairsInner_at (p : Prog) (core : EngCore) (depth i : Nat) :
    forall j cnt rem, (checkWallBPairsInner p core depth i j rem cnt).val = .t ->
      forall k, j <= k -> k < j + cnt -> exists r, (checkWallBPair p core depth i k r).val = .t
  | _, 0, _, _, _, h1, h2 => False.elim (Nat.not_lt_of_ge h1 (by rw [Nat.add_zero] at h2; exact h2))
  | j, cnt + 1, rem, h, k, h1, h2 => by
    let .intro ha hb := engKAnd_t h
    cases Nat.eq_or_lt_of_le h1 with
    | inl heq => subst heq; exact Exists.intro rem ha
    | inr hlt => exact checkWallBPairsInner_at p core depth i (j + 1) cnt _ hb k hlt (by omega)

private theorem checkWallBPairsOuter_at (p : Prog) (core : EngCore) (depth : Nat) :
    forall i cnt rem, (checkWallBPairsOuter p core depth i rem cnt).val = .t ->
      forall a b, i <= a -> a < b -> b < i + cnt -> exists r, (checkWallBPair p core depth a b r).val = .t
  | _, 0, _, _, _, _, h1, h2, h3 => False.elim (Nat.not_lt_of_ge h1 (by omega))
  | i, cnt + 1, rem, h, a, b, h1, h2, h3 => by
    let .intro ha hb := engKAnd_t h
    cases Nat.eq_or_lt_of_le h1 with
    | inl heq => subst heq; exact checkWallBPairsInner_at p core depth i (i + 1) cnt rem ha b h2 (by omega)
    | inr hlt => exact checkWallBPairsOuter_at p core depth (i + 1) cnt _ hb a b hlt h2 (by omega)

private theorem checkWallBPair_posNeg {p : Prog} {core : EngCore} {depth i j rem : Nat}
    {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg}
    (hp : (checkWallBPair p core depth i j rem).val = .t)
    (h1 : matchImplHeader (implAt p i) es tr ea = true)
    (h2 : matchNegImplHeader (implAt p j) es tr ea = true) : False := by
  let .intro hn1 (.intro htr1 (.intro s1 (.intro hr1 (.intro hs1 ha1)))) := wbMatchImplHeader_inst h1
  let .intro hn2 (.intro htr2 (.intro s2 (.intro hr2 (.intro hs2 ha2)))) := matchNegImplHeader_inst h2
  dsimp only [checkWallBPair] at hp
  have htr : Nat.beq (implAt p i).traitId (implAt p j).traitId = true := by rw [htr1, htr2, Nat.beq_refl]
  simp only [hn1, hn2, htr, wbAnd, wbNot, wbOr] at hp
  cases hr : (engCheckPairDisjoint depth FailCode.coherenceNegOverlap (implAt p i).arityTy (implAt p j).arityTy (implAt p i).selfTy (implAt p i).targs (implAt p j).selfTy (implAt p j).targs rem).val with
  | t => exact wbPairDisjoint_false hr hr1 hs1 ha1 hr2 hs2 ha2
  | f | unknown => simp only [hr] at hp; exact nomatch hp

private theorem checkWallBPair_negPos {p : Prog} {core : EngCore} {depth i j rem : Nat}
    {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg}
    (hp : (checkWallBPair p core depth i j rem).val = .t)
    (h1 : matchNegImplHeader (implAt p i) es tr ea = true)
    (h2 : matchImplHeader (implAt p j) es tr ea = true) : False := by
  let .intro hn1 (.intro htr1 (.intro s1 (.intro hr1 (.intro hs1 ha1)))) := matchNegImplHeader_inst h1
  let .intro hn2 (.intro htr2 (.intro s2 (.intro hr2 (.intro hs2 ha2)))) := wbMatchImplHeader_inst h2
  dsimp only [checkWallBPair] at hp
  have htr : Nat.beq (implAt p i).traitId (implAt p j).traitId = true := by rw [htr1, htr2, Nat.beq_refl]
  simp only [hn1, hn2, htr, wbAnd, wbNot, wbOr] at hp
  cases hr : (engCheckPairDisjoint depth FailCode.coherenceNegOverlap (implAt p i).arityTy (implAt p j).arityTy (implAt p i).selfTy (implAt p i).targs (implAt p j).selfTy (implAt p j).targs rem).val with
  | t => exact wbPairDisjoint_false hr hr1 hs1 ha1 hr2 hs2 ha2
  | f | unknown => simp only [hr] at hp; exact nomatch hp

private theorem checkWallBPair_posPos {p : Prog} (hHyg : ImplFlagHygiene p)
    {core : EngCore} {depth i j rem : Nat} (hi : i < p.impls.size) (hj : j < p.impls.size)
    {tr : TraitId} {es : ErasedTy} {ea : List ErasedArg}
    (hp : (checkWallBPair p core depth i j rem).val = .t)
    (h1 : matchImplHeader (implAt p i) es tr ea = true)
    (h2 : matchImplHeader (implAt p j) es tr ea = true) :
    (implAt p i).isBuiltin = false /\ (implAt p j).isBuiltin = false /\
    ((SpecLt p i j /\ SpecEdgeOk p i j) \/
     (SpecLt p j i /\ SpecEdgeOk p j i) \/
     (Not (SpecLt p i j) /\ Not (SpecLt p j i) /\
      (implAt p i).isDefault = true /\ (implAt p j).isDefault = true /\
      exists m, m < p.impls.size /\ SpecLt p m i /\ SpecLt p m j /\
        SpecEdgeOk p m i /\ SpecEdgeOk p m j /\
        matchImplHeader (implAt p m) es tr ea = true /\
        MeetClausesCovered (implAt p i) (implAt p j) (implAt p m) es ea)) := by
  let .intro hn1 (.intro htr1 (.intro s1 (.intro hr1 (.intro hs1 ha1)))) := wbMatchImplHeader_inst h1
  let .intro hn2 (.intro htr2 (.intro s2 (.intro hr2 (.intro hs2 ha2)))) := wbMatchImplHeader_inst h2
  dsimp only [checkWallBPair] at hp
  have htr : Nat.beq (implAt p i).traitId (implAt p j).traitId = true := by rw [htr1, htr2, Nat.beq_refl]
  simp only [hn1, hn2, htr, wbAnd, wbNot, wbOr] at hp
  cases hr : (engCheckPairDisjoint depth FailCode.coherenceOverlap (implAt p i).arityTy (implAt p j).arityTy (implAt p i).selfTy (implAt p i).targs (implAt p j).selfTy (implAt p j).targs rem).val with
  | t => exact False.elim (wbPairDisjoint_false hr hr1 hs1 ha1 hr2 hs2 ha2)
  | unknown => simp only [hr] at hp; exact nomatch hp
  | f =>
    simp only [hr] at hp; dsimp only [checkWallBPairOverlap] at hp
    cases hb1 : (implAt p i).isBuiltin with
    | true => simp only [hb1, wbOr] at hp; exact nomatch hp
    | false =>
      cases hb2 : (implAt p j).isBuiltin with
      | true => simp only [hb1, hb2, wbOr] at hp; exact nomatch hp
      | false =>
        simp only [hb1, hb2, wbOr] at hp
        refine And.intro rfl (And.intro rfl ?_)
        cases hlt1 : checkSpecLt p i j with
        | true =>
          simp only [hlt1] at hp
          exact Or.inl (And.intro ((checkSpecLt_iff (hHyg i hi).2.2 (hHyg j hj).2.2).mp hlt1) (checkWallBSpecEdge_sound hp))
        | false =>
          simp only [hlt1] at hp
          have hn12 : Not (SpecLt p i j) := fun h => Bool.false_ne_true (hlt1.symm.trans ((checkSpecLt_iff (hHyg i hi).2.2 (hHyg j hj).2.2).mpr h))
          cases hlt2 : checkSpecLt p j i with
          | true =>
            simp only [hlt2] at hp
            exact Or.inr (Or.inl (And.intro ((checkSpecLt_iff (hHyg j hj).2.2 (hHyg i hi).2.2).mp hlt2) (checkWallBSpecEdge_sound hp)))
          | false =>
            simp only [hlt2] at hp
            have hn21 : Not (SpecLt p j i) := fun h => Bool.false_ne_true (hlt2.symm.trans ((checkSpecLt_iff (hHyg j hj).2.2 (hHyg i hi).2.2).mpr h))
            exact Or.inr (Or.inr (And.intro hn12 (And.intro hn21 (checkWallBMeet_sound hHyg hi hj h1 h2 hp))))

theorem checkWallBCoherence_sound {p : Prog} {core : EngCore} {depth rem : Nat}
    (h : (checkWallBCoherence p core depth rem).val = .t) : CoherentWallBProg p := by
  let .intro hFl h2 := engKAnd_t h
  let .intro hPr hSy := engKAnd_t h2
  have hMemRange : forall idx, idx < p.impls.size -> List.Mem idx (rangeList 0 p.impls.size) := fun idx hidx => by
    have go : forall s n x, s <= x -> x < s + n -> List.Mem x (rangeList s n) := by
      intro s n; induction n generalizing s with
      | zero => intro x h1 h2; omega
      | succ k ih =>
        intro x h1 h2; dsimp only [rangeList]
        cases Nat.eq_or_lt_of_le h1 with
        | inl heq => subst heq; exact List.Mem.head _
        | inr hlt => exact List.Mem.tail _ (ih (s + 1) x hlt (by omega))
    exact go 0 p.impls.size idx (Nat.zero_le idx) (by rw [Nat.zero_add]; exact hidx)
  have hHyg : ImplFlagHygiene p := fun idx hidx => by
    let .intro _ hfi := engKAll_t hFl idx (hMemRange idx hidx)
    cases hok : wbAnd (wbImplFlagsOk (implAt p idx)) (wbAnd (wbHeaderClosed (implAt p idx)) (wbHeaderCoversClauses (implAt p idx))) with
    | false => simp only [hok] at hfi; exact nomatch hfi
    | true =>
      let .intro a bc := wbAnd_true hok; let .intro b c := wbAnd_true bc
      exact And.intro a (And.intro b c)
  have hPairAt : forall a b, a < b -> b < p.impls.size -> exists r, (checkWallBPair p core depth a b r).val = .t :=
    fun a b hab hb => checkWallBPairsOuter_at p core depth 0 p.impls.size _ hPr a b (Nat.zero_le a) hab (by rw [Nat.zero_add]; exact hb)
  refine And.intro hHyg (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . intro i j tr es ea hi hj hneg (.intro h1 h2)
    have hne : Not (i = j) := fun heq => by subst heq; exact Bool.false_ne_true ((wbMatchImplHeader_inst h1).1.symm.trans hneg)
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt => let .intro _ hp := hPairAt i j hlt hj; exact checkWallBPair_posNeg hp h1 h2
    | inr hgt => let .intro _ hp := hPairAt j i hgt hi; exact checkWallBPair_negPos hp h2 h1
  . intro i j tr es ea hi hj hne hbui (.intro h1 h2)
    cases h2 with
    | inl hp2 =>
      cases Nat.lt_or_gt_of_ne hne with
      | inl hlt => let .intro _ hp := hPairAt i j hlt hj; exact Bool.false_ne_true ((checkWallBPair_posPos hHyg hi hj hp h1 hp2).1.symm.trans hbui)
      | inr hgt => let .intro _ hp := hPairAt j i hgt hi; exact Bool.false_ne_true ((checkWallBPair_posPos hHyg hj hi hp hp2 h1).2.1.symm.trans hbui)
    | inr hn2 =>
      cases Nat.lt_or_gt_of_ne hne with
      | inl hlt => let .intro _ hp := hPairAt i j hlt hj; exact checkWallBPair_posNeg hp h1 hn2
      | inr hgt => let .intro _ hp := hPairAt j i hgt hi; exact checkWallBPair_negPos hp hn2 h1
  . intro dt sup j es ea mdt msup hj hnb hns
    dsimp only; intro (.intro hsd hjm)
    let .intro _ hdt := engKAll_t hSy dt mdt
    rw [engCollectSuperTraits_eq] at hdt
    let .intro _ hsp := engKAll_t hdt sup msup
    let .intro _ hjo := engKAll_t hsp j (hMemRange j hj)
    let .intro _ (.intro _ (.intro s1 (.intro hr1 (.intro hs1 ha1)))) := wbMatchImplHeader_inst hsd
    cases hjm with
    | inl hpj =>
      let .intro _ (.intro htrj (.intro s2 (.intro hr2 (.intro hs2 ha2)))) := wbMatchImplHeader_inst hpj
      have htq : Nat.beq (implAt p j).traitId sup.1 = true := by rw [htrj, Nat.beq_refl]
      simp only [hnb, htq, hns, wbNot, wbAnd] at hjo
      exact wbPairDisjoint_false (engKAnd_t hjo).1 hr1 hs1 ha1 hr2 hs2 ha2
    | inr hnj =>
      let .intro _ (.intro htrj (.intro s2 (.intro hr2 (.intro hs2 ha2)))) := matchNegImplHeader_inst hnj
      have htq : Nat.beq (implAt p j).traitId sup.1 = true := by rw [htrj, Nat.beq_refl]
      simp only [hnb, htq, hns, wbNot, wbAnd] at hjo
      exact wbPairDisjoint_false (engKAnd_t hjo).1 hr1 hs1 ha1 hr2 hs2 ha2
  . intro i j tr es ea hi hj hne h1 h2
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt => let .intro _ hp := hPairAt i j hlt hj; exact (checkWallBPair_posPos hHyg hi hj hp h1 h2).2.2
    | inr hgt =>
      let .intro _ hp := hPairAt j i hgt hi
      cases (checkWallBPair_posPos hHyg hj hi hp h2 h1).2.2 with
      | inl ha => exact Or.inr (Or.inl ha)
      | inr hbc => cases hbc with
        | inl hb => exact Or.inl hb
        | inr hc =>
          let .intro hnji (.intro hnij (.intro hdj (.intro hdi (.intro m (.intro hmSz (.intro hmj (.intro hmi (.intro hej (.intro hei (.intro hmm hcov)))))))))) := hc
          refine Or.inr (Or.inr (And.intro hnij (And.intro hnji (And.intro hdi (And.intro hdj
            (Exists.intro m (And.intro hmSz (And.intro hmi (And.intro hmj (And.intro hei (And.intro hej (And.intro hmm ?_))))))))))))
          intro sigM hrM hMs hMa q mq hsp
          cases hcov sigM hrM hMs hMa q mq hsp with
          | inl x => exact Or.inr x
          | inr y => exact Or.inl y

/- 5. Headline Wall B Checker Soundness & Lifted End-to-End Soundness Theorems -/
theorem wallB_checker_sound (fuel : Nat) (p : Prog) (h : checkProgWallB fuel p = .ok ()) :
    CoherentWallBProg p /\ ValidProg p (wallBTraitSystem p) := by
  cases fuel with
  | zero => exact nomatch h
  | succ f =>
    dsimp only [checkProgWallB] at h
    cases hok : (checkProgWallBDetailed (f + 1) p).ok with
    | false =>
      simp only [hok] at h
      cases hfe : (checkProgWallBDetailed (f + 1) p).fuelExhausted with
      | true => simp only [hfe] at h; exact nomatch h
      | false =>
        simp only [hfe] at h
        cases hre : (checkProgWallBDetailed (f + 1) p).reason <;> simp only [hre] at h <;> exact nomatch h
    | true =>
      dsimp only [checkProgWallBDetailed] at hok
      have k3pos : forall k : K3, K3.collapse .pos k = true -> k = .t := by intro k hk; cases k <;> first | rfl | cases hk
      have hfin := k3pos _ hok
      let .intro h6 _ := engCheckObsWith_t _ _ _ _ _ _ _ _ _ hfin
      let .intro h5 _ := engCheckArr_t _ _ _ _ _ _ _ h6
      let .intro h4 _ := engCheckArr_t _ _ _ _ _ _ _ h5
      let .intro h3 _ := engCheckArr_t _ _ _ _ _ _ _ h4
      let .intro h2 _ := engCheckArr_t _ _ _ _ _ _ _ h3
      let .intro h1 _ := engCheckArr_t _ _ _ _ _ _ _ h2
      let .intro hCohT _ := engCheckArr_t _ _ _ _ _ _ _ h1
      exact And.intro (checkWallBCoherence_sound hCohT)
        (validProg_of_checks_with (wallBResolverSound p)
          (engCoreLoopWith_sound p (wallBTraitSystem p) (wallBResolver p) _ (wallBResolverSound p) false (engNatMin (f + 1) 256))
          (engCoreLoopWith_sound p (wallBTraitSystem p) (wallBResolver p) _ (wallBResolverSound p) true (engNatMin (f + 1) 256))
          (coherentTraitSystem_of_ts (wallBTraitSystem p)) hfin)

theorem wallB_entails_sound {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
    {G : Ctx} {D : Delta} {q : Pred}
    (hChk : checkProgWallB fuel p = .ok ())
    (hPC : ProgClosed p (wallBTraitSystem p)) (hF : CtxFresh G)
    (hDcl : listAll (fun c => predClosed G.nextFresh c 0) D) (hqcl : predClosed G.nextFresh q 0)
    (hE : Entails p (wallBTraitSystem p) r G D .soundness q) (rho : Val M)
    (hCtx : SatCtx M G rho) (hProg : SatProg p (wallBTraitSystem p) M rho)
    (hD : SatDelta p (wallBTraitSystem p) M rho D) :
    CoherentWallBProg p /\ ValidProg p (wallBTraitSystem p) /\
    SatPred p (wallBTraitSystem p) M rho q :=
  let hS := wallB_checker_sound fuel p hChk
  And.intro hS.1 (And.intro hS.2 (entails_sound hPC hF hDcl hqcl hE rho hCtx hProg hD))

theorem wallB_impl_anchor_invariance {fuel : Nat} {p : Prog} {G : Ctx} {D : Delta} {t1 t2 : Ty}
    (hChk : checkProgWallB fuel p = .ok ())
    (hSameHead : eraseTy t1 = eraseTy t2) :
    ImplAnchor p (wallBTraitSystem p) G D t1 t2 :=
  impl_anchor_of_valid_erased (wallB_checker_sound fuel p hChk).2 hSameHead

theorem wallB_preservation_and_progress {fuel : Nat} {p : Prog} {M : Poset} {r : Nat}
    {G : Ctx} {D : Delta} {retTy : Ty} {L L' : LocalEnv} {s : Stmt}
    {rho : Val M} {now : M.Carrier} {st : Store M}
    (hChk : checkProgWallB fuel p = .ok ())
    (hCtx : SatCtx M G rho) (hD : SatDelta p (wallBTraitSystem p) M rho D)
    (hStmt : CheckStmt p (wallBTraitSystem p) r G D retTy L s L')
    (hWf : StoreWf p (wallBTraitSystem p) M rho now st L) :
    (forall st', Step p (wallBTraitSystem p) st s = .stepped st' ->
      StoreWf p (wallBTraitSystem p) M rho now st' L') /\
    (forall reason, Not (Step p (wallBTraitSystem p) st s = .stuck reason)) :=
  let hV := (wallB_checker_sound fuel p hChk).2
  And.intro
    (fun _ hStep => preservation hV hCtx hD hStmt hWf hStep)
    (progress_erased hV hCtx hD hStmt hWf)

theorem wallB_no_ex_falso {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {b : Bias} (t : TyVarId)
    (hChk : checkProgWallB fuel p = .ok ()) :
    CoherentWallBProg p /\
    Not (Entails p (wallBTraitSystem p) r G
      [Pred.forAll (.mk 1 []) (Pred.outlivesTy (.tvar (t + 1)) (.bvar 0))] b
      (Pred.outlivesTy (.tvar t) .static)) :=
  And.intro (wallB_checker_sound fuel p hChk).1 (no_ex_falso t)

theorem wallB_no_static_forgery {fuel : Nat} {p : Prog} {r : Nat} {G : Ctx} {D : Delta}
    {a : LtId} {t : Ty}
    (hChk : checkProgWallB fuel p = .ok ())
    (hSub : SubTy p (wallBTraitSystem p) r G D .pos (.ref (.fvar a) .imm t) (.ref .static .imm t)) :
    CoherentWallBProg p /\
    forall (M : Poset) (rho : Val M),
      SatCtx M G rho -> SatDelta p (wallBTraitSystem p) M rho D -> rho.lt a = M.top :=
  And.intro (wallB_checker_sound fuel p hChk).1 (no_static_forgery hSub)

end MiniRustTy
