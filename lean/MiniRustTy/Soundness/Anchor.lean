/-
  MiniRustTy.Soundness.Anchor
  Theorem 4 (impl_anchor_invariance): erasure-invariant impl selection,
  Pin/Deref target coherence, CastPtr fiber coherence, and closure under
  lifetime substitution and binder opening.
  Pure core Lean v4.34.0 (pure ASCII, LF-only, zero sorry, zero Mathlib).
-/
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.TraitSystem
import MiniRustTy.Rules

namespace MiniRustTy

/-- Evidence fiber `(id, assocOf id aid gargs)` returned by a trait query. -/
def FiberEq {P : Prog} (ts : TraitSystem P) (G : Ctx) (D : Delta)
    (t1 t2 : Ty) (tr : TraitId) (args : List GenericArg) : Prop :=
  forall (id1 id2 : ts.ImplId),
    ts.resolve G D .soundness t1 tr args = some id1 ->
    ts.resolve G D .soundness t2 tr args = some id2 ->
    id1 = id2 /\ (forall (aid : AssocId) (gargs : List GenericArg),
      ts.assocOf id1 aid gargs = ts.assocOf id2 aid gargs)

theorem implAnchor_refl {P : Prog} (ts : TraitSystem P) (G : Ctx) (D : Delta) (t : Ty) :
    ImplAnchor P ts G D t t :=
  { erased_eq := rfl
    fiber_eq := fun tr args id1 id2 h1 h2 =>
      ts.erasureCompat G D .soundness t t tr args id1 id2 rfl h1 h2
    assoc_eq := fun tr args id1 id2 aid gargs h1 h2 =>
      ts.anchorCoherent G D t t tr args id1 id2 aid gargs h1 h2
        (ts.erasureCompat G D .soundness t t tr args id1 id2 rfl h1 h2) }

theorem implAnchor_symm {P : Prog} {ts : TraitSystem P} {G : Ctx} {D : Delta}
    {t1 t2 : Ty} (h : ImplAnchor P ts G D t1 t2) : ImplAnchor P ts G D t2 t1 :=
  { erased_eq := h.erased_eq.symm
    fiber_eq := fun tr args id1 id2 h1 h2 => (h.fiber_eq tr args id2 id1 h2 h1).symm
    assoc_eq := fun tr args id1 id2 aid gargs h1 h2 => (h.assoc_eq tr args id2 id1 aid gargs h2 h1).symm }

theorem implAnchor_trans {P : Prog} (ts : TraitSystem P) {G : Ctx} {D : Delta}
    {t1 t2 t3 : Ty} (h12 : ImplAnchor P ts G D t1 t2) (h23 : ImplAnchor P ts G D t2 t3) :
    ImplAnchor P ts G D t1 t3 :=
  let he := Eq.trans h12.erased_eq h23.erased_eq
  { erased_eq := he
    fiber_eq := fun tr args id1 id3 r1 r3 =>
      ts.erasureCompat G D .soundness t1 t3 tr args id1 id3 he r1 r3
    assoc_eq := fun tr args id1 id3 aid gargs r1 r3 =>
      ts.anchorCoherent G D t1 t3 tr args id1 id3 aid gargs r1 r3
        (ts.erasureCompat G D .soundness t1 t3 tr args id1 id3 he r1 r3) }

theorem implAnchor_fiberEq {P : Prog} {ts : TraitSystem P} {G : Ctx} {D : Delta}
    {t1 t2 : Ty} (h : ImplAnchor P ts G D t1 t2) (tr : TraitId) (args : List GenericArg) :
    FiberEq ts G D t1 t2 tr args :=
  fun id1 id2 h1 h2 =>
    And.intro (h.fiber_eq tr args id1 id2 h1 h2)
      (fun aid gargs => h.assoc_eq tr args id1 id2 aid gargs h1 h2)

/-- Headline Theorem 4: erasure-invariant impl selection and associated-type anchoring.
    Directly exercises `ValidProg`'s `CoherentErased` witness together with both
    `TraitSystem.erasureCompat` and `TraitSystem.anchorCoherent`. -/
theorem impl_anchor_invariance {P : Prog} {ts : TraitSystem P} {r : Nat}
    {G : Ctx} {D : Delta} {t1 t2 : Ty}
    (hP : ValidProg P ts)
    (_hSub : SubTy P ts r G D .pos t1 t2)
    (hSameHead : eraseTy t1 = eraseTy t2) :
    ImplAnchor P ts G D t1 t2 :=
  { erased_eq := hSameHead
    fiber_eq := fun tr args id1 id2 h1 h2 =>
      ts.erasureCompat G D .soundness t1 t2 tr args id1 id2 hSameHead h1 h2
    assoc_eq := fun tr args id1 id2 aid gargs h1 h2 =>
      ts.anchorCoherent G D t1 t2 tr args id1 id2 aid gargs h1 h2
        (hP.1.2 G D t1 t2 tr args id1 id2 hSameHead h1 h2).1 }

/-- Direct corollary from erased equality under `ValidProg` (no subtyping derivation needed). -/
theorem impl_anchor_of_valid_erased {P : Prog} {ts : TraitSystem P}
    {G : Ctx} {D : Delta} {t1 t2 : Ty}
    (hP : ValidProg P ts) (he : eraseTy t1 = eraseTy t2) :
    ImplAnchor P ts G D t1 t2 :=
  { erased_eq := he
    fiber_eq := fun tr args id1 id2 h1 h2 =>
      ts.erasureCompat G D .soundness t1 t2 tr args id1 id2 he h1 h2
    assoc_eq := fun tr args id1 id2 aid gargs h1 h2 =>
      ts.anchorCoherent G D t1 t2 tr args id1 id2 aid gargs h1 h2
        (hP.1.2 G D t1 t2 tr args id1 id2 he h1 h2).1 }

/-- Lifetime-only transformations preserve `ImplAnchor`. -/
theorem impl_anchor_openLtAt {P : Prog} (ts : TraitSystem P) (G : Ctx) (D : Delta)
    (k : Nat) (us : List Lt) (t : Ty) :
    ImplAnchor P ts G D (openLtAtTy k us t) t :=
  implAnchor_of_erased ts (eraseTy_openLtAt k us t)

theorem impl_anchor_substFvarLt {P : Prog} (ts : TraitSystem P) (G : Ctx) (D : Delta)
    (f : LtId -> Lt) (t : Ty) :
    ImplAnchor P ts G D (substFvarLtTy f t) t :=
  implAnchor_of_erased ts (eraseTy_substFvarLt f t)

theorem impl_anchor_substItem_nil {P : Prog} (ts : TraitSystem P) (G : Ctx) (D : Delta)
    (lts : List Lt) (t : Ty) :
    ImplAnchor P ts G D (substItemTy lts [] t) t :=
  implAnchor_of_erased ts (eraseTy_substItem_nil lts t)

/-- `Pin`/`Deref` invariance (#134407): two references `&'a T1` and `&'b T2` (or wrapped
    ADTs `Pin<P1>`, `Pin<P2>`) with equal erased inner types resolve to the same `Deref`
    impl and identical `Target` associated type for any GAT instantiation. -/
theorem pin_deref_ref_coherent {P : Prog} (ts : TraitSystem P) {G : Ctx} {D : Delta}
    {l1 l2 : Lt} {m : Mut} {t1 t2 : Ty} (he : eraseTy t1 = eraseTy t2)
    (derefTr : TraitId) (targetAid : AssocId) :
    forall (id1 id2 : ts.ImplId),
      ts.resolve G D .soundness (.ref l1 m t1) derefTr [] = some id1 ->
      ts.resolve G D .soundness (.ref l2 m t2) derefTr [] = some id2 ->
      id1 = id2 /\ ts.assocOf id1 targetAid [] = ts.assocOf id2 targetAid [] :=
  fun id1 id2 h1 h2 =>
    let anc := implAnchor_of_erased ts (t1 := .ref l1 m t1) (t2 := .ref l2 m t2)
      (congrArg (ErasedTy.ref m) he)
    And.intro (anc.fiber_eq derefTr [] id1 id2 h1 h2)
      (anc.assoc_eq derefTr [] id1 id2 targetAid [] h1 h2)

theorem pin_deref_adt_coherent {P : Prog} (ts : TraitSystem P) {G : Ctx} {D : Delta}
    {pinId : AdtId} {p1 p2 : Ty} (he : eraseTy p1 = eraseTy p2)
    (derefTr : TraitId) (targetAid : AssocId) :
    forall (id1 id2 : ts.ImplId),
      ts.resolve G D .soundness (.adt pinId [.ty p1]) derefTr [] = some id1 ->
      ts.resolve G D .soundness (.adt pinId [.ty p2]) derefTr [] = some id2 ->
      id1 = id2 /\ ts.assocOf id1 targetAid [] = ts.assocOf id2 targetAid [] :=
  fun id1 id2 h1 h2 =>
    let hePin : eraseTy (.adt pinId [.ty p1]) = eraseTy (.adt pinId [.ty p2]) :=
      congrArg (fun e => ErasedTy.adt pinId [ErasedArg.ty e]) he
    let anc := implAnchor_of_erased ts hePin
    And.intro (anc.fiber_eq derefTr [] id1 id2 h1 h2)
      (anc.assoc_eq derefTr [] id1 id2 targetAid [] h1 h2)

/-- `SubCoerce` preserves trait-impl fibers whenever the erased heads match. -/
theorem subCoerce_anchor {P : Prog} {ts : TraitSystem P} {r : Nat}
    {G : Ctx} {D : Delta} {retTy : Ty} {L L' : LocalEnv} {dst src : LocalId}
    {targetTy : Ty} {st : LocalState}
    (hStmt : CheckStmt P ts r G D retTy L (.subCoerce dst src targetTy) L')
    (hSrc : L.lookup src = some st)
    (he : eraseTy st.outerTy = eraseTy targetTy) :
    ImplAnchor P ts G D st.outerTy targetTy := by
  cases hStmt with
  | subCoerce hLook _ _ hSub =>
    have hEq := Option.some.inj (Eq.trans hLook.symm hSrc)
    subst hEq
    exact hSub.2 he

/-- `CastPtr` fiber coherence (#165174): every checked raw-pointer cast enforces
    `SubTy` (and invariance when casting to `*mut`) on its normalized pointees with
    no `Sized` bypass, so equal-erasure normalized pointees carry an `ImplAnchor`
    guaranteeing identical impl resolution and GAT associated types. -/
theorem castPtr_fiber_coherent {P : Prog} {ts : TraitSystem P} {r : Nat}
    {G : Ctx} {D : Delta} {retTy : Ty} {L L' : LocalEnv} {dst src : LocalId}
    {targetTy : Ty} {st : LocalState}
    (hStmt : CheckStmt P ts r G D retTy L (.castPtr dst src targetTy) L')
    (hSrc : L.lookup src = some st) :
    exists m1 u m2 v u' v',
      st.outerTy = .rawPtr m1 u /\ targetTy = .rawPtr m2 v /\
      normStar P ts r G D u u' /\ normStar P ts r G D v v' /\
      SubTy P ts r G D .pos u' v' /\
      (m2 = .mut -> SubTy P ts r G D .neg v' u') /\
      (eraseTy u' = eraseTy v' ->
        ImplAnchor P ts G D u' v' /\ forall tr args, FiberEq ts G D u' v' tr args) := by
  cases hStmt with
  | @castPtr _ _ _ _ m1 u m2 v u' v' hLook hOut hTgt _ _ hNu hNv hSub hMut =>
    have hEq := Option.some.inj (Eq.trans hLook.symm hSrc)
    subst hEq
    exact Exists.intro m1 (Exists.intro u (Exists.intro m2 (Exists.intro v
      (Exists.intro u' (Exists.intro v' (And.intro hOut (And.intro hTgt
        (And.intro hNu (And.intro hNv (And.intro hSub (And.intro hMut
          (fun he =>
            let hAnc := implAnchor_of_erased ts he
            And.intro hAnc (fun tr args => implAnchor_fiberEq hAnc tr args)))))))))))))

/-- `defaultTraitSystem` resolves equal-erasure `selfTy` and `args` to the same impl
    and same associated type for every `aid` and `gargs`. -/
theorem defaultTraitSystem_fiber_erasure (P : Prog) (G : Ctx) (D : Delta)
    {t1 t2 : Ty} {tr : TraitId} {a1 a2 : List GenericArg}
    {id1 id2 : Nat} (ht : eraseTy t1 = eraseTy t2) (ha : eraseArgs a1 = eraseArgs a2)
    (h1 : (defaultTraitSystem P).resolve G D .soundness t1 tr a1 = some id1)
    (h2 : (defaultTraitSystem P).resolve G D .soundness t2 tr a2 = some id2)
    (aid : AssocId) (gargs : List GenericArg) :
    id1 = id2 /\
    (defaultTraitSystem P).assocOf id1 aid gargs = (defaultTraitSystem P).assocOf id2 aid gargs := by
  have hRes := resolveImplIdx_erasure P (tr := tr) ht ha
  have hid : id1 = id2 := Option.some.inj (Eq.trans h1.symm (Eq.trans hRes h2))
  exact And.intro hid (congrArg (fun id => defaultAssocOf P id aid gargs) hid)

/-- Under `CoherentErased P (defaultTraitSystem P)`, any matching positive impl resolves
    to its own index (no accidental ambiguity or cross-lifetime hijack). -/
theorem coherent_default_unique {P : Prog}
    (hcoh : CoherentErased P (defaultTraitSystem P))
    {i : Nat} (hi : i < P.impls.size) {t : Ty} {tr : TraitId} {args : List GenericArg}
    (hm : matchImplHeader P.impls[i] (eraseTy t) tr (eraseArgs args) = true) :
    resolveImplIdx P t tr args = some i := by
  refine resolveImplIdx_of_coherent hcoh.1 hi ?_
  simpa [Array.getD, hi] using hm

end MiniRustTy
