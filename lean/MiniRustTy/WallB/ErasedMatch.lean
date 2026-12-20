/-
  MiniRustTy.WallB.ErasedMatch
  Zero-axiom Bool/List primitives, erased substitution, closedness, and
  matchErasedTy soundness & completeness for MiniRustTy.WallB.
  Imports ONLY Syntax, Subst, TraitSystem (zero Checker/Soundness imports).
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.Syntax
import MiniRustTy.Subst
import MiniRustTy.TraitSystem

namespace MiniRustTy

/- 1. Zero-axiom Bool/Nat/List primitives -/
def wbAnd (a b : Bool) : Bool := match a with | true => b | false => false
def wbOr (a b : Bool) : Bool := match a with | true => true | false => b
def wbNot (a : Bool) : Bool := match a with | true => false | false => true
def wbOptSome {a : Type} : Option a -> Bool | none => false | some _ => true

def wbLookup {a : Type} : List (Prod Nat a) -> Nat -> Option a
  | [], _ => none
  | (k, v) :: r, x => match Nat.beq k x with | true => some v | false => wbLookup r x

def wbNoDup : List Nat -> Bool
  | [] => true
  | x :: r => wbAnd (wbNot (memNat x r)) (wbNoDup r)

def wbDedup : List Nat -> List Nat
  | [] => []
  | x :: r => match memNat x r with | true => wbDedup r | false => x :: wbDedup r

def wbBuildList {a : Type} (ps : List (Prod Nat a)) (d : a) : Nat -> Nat -> List a
  | _, 0 => []
  | i, n + 1 =>
    let v := match wbLookup ps i with | some x => x | none => d
    v :: wbBuildList ps d (i + 1) n

theorem wbAnd_true {a b : Bool} (h : wbAnd a b = true) : a = true /\ b = true :=
  match a, h with | true, hb => And.intro rfl hb
theorem wbOr_true {a b : Bool} (h : wbOr a b = true) : a = true \/ b = true :=
  match a, h with | true, _ => Or.inl rfl | false, hb => Or.inr hb
theorem wbNot_true {a : Bool} (h : wbNot a = true) : a = false :=
  match a, h with | false, _ => rfl
theorem wbOptSome_eq {a : Type} : forall o : Option a, wbOptSome o = true -> exists x, o = some x
  | none, h => nomatch h | some x, _ => Exists.intro x rfl
theorem wbBlt_false_le {a b : Nat} (h : Nat.blt a b = false) : b <= a :=
  Nat.le_of_not_lt fun hlt => Bool.false_ne_true (h.symm.trans (Nat.blt_eq.mpr hlt))
theorem wbBlt_false_of_le {a b : Nat} (h : b <= a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge h (Nat.blt_eq.mp hb))

theorem wbMemNat_mem (x : Nat) : forall xs, memNat x xs = true -> List.Mem x xs
  | [], h => nomatch h
  | y :: ys, h => by
    dsimp only [memNat] at h
    cases hy : Nat.beq x y with
    | true => rw [Nat.eq_of_beq_eq_true hy]; exact List.Mem.head ys
    | false => rw [hy] at h; exact List.Mem.tail y (wbMemNat_mem x ys h)
theorem wbMem_memNat {x : Nat} {xs : List Nat} (h : List.Mem x xs) : memNat x xs = true := by
  induction h with
  | head _ => dsimp only [memNat]; rw [Nat.beq_refl]
  | tail _ _ ih => dsimp only [memNat]; cases Nat.beq x _ <;> first | exact ih | rfl

theorem wbBuildList_len {a : Type} (ps : List (Prod Nat a)) (d : a) :
    forall i n, (wbBuildList ps d i n).length = n
  | _, 0 => rfl | i, n + 1 => congrArg Nat.succ (wbBuildList_len ps d (i + 1) n)

theorem wbBuildList_get {a : Type} (ps : List (Prod Nat a)) (d : a) :
    forall i n k, k < n ->
      listGet (wbBuildList ps d i n) k d =
        match wbLookup ps (i + k) with | some x => x | none => d
  | _, 0, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | i, _ + 1, 0, _ => by dsimp only [wbBuildList, listGet]; rw [Nat.add_zero]
  | i, n + 1, k + 1, hk => by
    dsimp only [wbBuildList, listGet]
    rw [wbBuildList_get ps d (i + 1) n k (Nat.lt_of_succ_lt_succ hk), show i + 1 + k = i + (k + 1) by omega]

theorem wbLookup_of_noDup {a : Type} :
    forall (ps : List (Prod Nat a)),
      wbNoDup (ps.map Prod.fst) = true ->
      forall k v, List.Mem (k, v) ps -> wbLookup ps k = some v
  | [], _, _, _, m => nomatch m
  | (k0, v0) :: r, hnd, k, v, m => by
    dsimp only [List.map, wbNoDup] at hnd
    let .intro hnm hr := wbAnd_true hnd
    have hnf := wbNot_true hnm
    cases m with
    | head => dsimp only [wbLookup]; rw [Nat.beq_refl]
    | tail _ mt =>
      dsimp only [wbLookup]
      cases hb : Nat.beq k0 k with
      | true =>
        have heq := Nat.eq_of_beq_eq_true hb; subst heq
        have hmem : List.Mem k0 (r.map Prod.fst) := List.mem_map.mpr (Exists.intro (k0, v) (And.intro mt rfl))
        rw [wbMem_memNat hmem] at hnf; exact nomatch hnf
      | false => exact wbLookup_of_noDup r hr k v mt

theorem wbDedup_mem {x : Nat} : forall {xs}, List.Mem x xs -> List.Mem x (wbDedup xs)
  | [], m => nomatch m
  | y :: r, m => by
    dsimp only [wbDedup]
    cases hm : memNat y r with
    | true =>
      cases m with
      | head => exact wbDedup_mem (wbMemNat_mem _ r hm)
      | tail _ mt => exact wbDedup_mem mt
    | false =>
      cases m with
      | head => exact List.Mem.head _
      | tail _ mt => exact List.Mem.tail _ (wbDedup_mem mt)

theorem wbMem_of_dedup {x : Nat} : forall {xs}, List.Mem x (wbDedup xs) -> List.Mem x xs
  | [], m => nomatch m
  | y :: r, m => by
    dsimp only [wbDedup] at m
    cases hm : memNat y r with
    | true => rw [hm] at m; exact List.Mem.tail y (wbMem_of_dedup m)
    | false =>
      rw [hm] at m
      cases m with
      | head => exact List.Mem.head r
      | tail _ mt => exact List.Mem.tail y (wbMem_of_dedup mt)

theorem wbNoDup_append_left {xs ys : List Nat} (h : wbNoDup (xs ++ ys) = true) : wbNoDup xs = true := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
    dsimp only [List.cons_append, wbNoDup] at h |-
    let .intro h1 h2 := wbAnd_true h; have hnf := wbNot_true h1
    have hnr : memNat x r = false := by
      cases hm : memNat x r with
      | false => rfl
      | true => rw [wbMem_memNat (List.mem_append_left ys (wbMemNat_mem x r hm))] at hnf; exact nomatch hnf
    rw [hnr]; exact ih h2

theorem wbNoDup_append_right {xs ys : List Nat} (h : wbNoDup (xs ++ ys) = true) : wbNoDup ys = true := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => dsimp only [List.cons_append, wbNoDup] at h; exact ih (wbAnd_true h).2

theorem wbNoDup_disjoint {xs ys : List Nat} (h : wbNoDup (xs ++ ys) = true) :
    forall x, List.Mem x xs -> Not (List.Mem x ys) := by
  induction xs with
  | nil => intro _ m; exact nomatch m
  | cons a r ih =>
    dsimp only [List.cons_append, wbNoDup] at h; let .intro h1 h2 := wbAnd_true h
    intro x mx my
    cases mx with
    | head => rw [wbMem_memNat (List.mem_append_right r my)] at h1; exact nomatch h1
    | tail _ mt => exact ih h2 x mt my

theorem wbNoDup_sub_append {xs1 ys1 xs2 ys2 : List Nat}
    (hnd1 : wbNoDup xs1 = true) (hnd2 : wbNoDup ys1 = true)
    (hs1 : forall x, List.Mem x xs1 -> List.Mem x xs2)
    (hs2 : forall y, List.Mem y ys1 -> List.Mem y ys2)
    (hdisj : forall x, List.Mem x xs2 -> Not (List.Mem x ys2)) :
    wbNoDup (xs1 ++ ys1) = true := by
  induction xs1 with
  | nil => exact hnd2
  | cons x r ih =>
    dsimp only [wbNoDup] at hnd1; let .intro h1 h2 := wbAnd_true hnd1; have hnf := wbNot_true h1
    have hnm : memNat x (r ++ ys1) = false := by
      cases hm : memNat x (r ++ ys1) with
      | false => rfl
      | true => cases List.mem_append.mp (wbMemNat_mem x _ hm) with
        | inl m1 => rw [wbMem_memNat m1] at hnf; exact nomatch hnf
        | inr m2 => exact False.elim (hdisj x (hs1 x (List.Mem.head r)) (hs2 x m2))
    dsimp only [List.cons_append, wbNoDup]; rw [hnm]
    exact ih h2 (fun z mz => hs1 z (List.Mem.tail x mz))

/- 2. Erased substitution, closedness, and matching soundness/completeness -/
section
variable (f : Nat -> ErasedTy)
mutual
  def wbApplyEArg : ErasedArg -> ErasedArg | .ty t => .ty (wbApplyETy t) | .const c => .const c
  def wbApplyEArgs : List ErasedArg -> List ErasedArg | [] => [] | a :: r => wbApplyEArg a :: wbApplyEArgs r
  def wbApplyEAb : List ErasedAbind -> List ErasedAbind | [] => [] | (d, (a, t)) :: r => (d, (a, wbApplyETy t)) :: wbApplyEAb r
  def wbApplyETy : ErasedTy -> ErasedTy
    | .prim p => .prim p | .ref m t => .ref m (wbApplyETy t) | .rawPtr m t => .rawPtr m (wbApplyETy t)
    | .adt i xs => .adt i (wbApplyEArgs xs) | .tvar i => f i
    | .proj s tr ta a ga => .proj (wbApplyETy s) tr (wbApplyEArgs ta) a (wbApplyEArgs ga)
    | .dynTrait tr ta ab => .dynTrait tr (wbApplyEArgs ta) (wbApplyEAb ab)
    | .fnPtr ps r => .fnPtr (wbApplyETys ps) (wbApplyETy r)
    | .opaqueRef i xs => .opaqueRef i (wbApplyEArgs xs) | .closureRef i xs => .closureRef i (wbApplyEArgs xs)
  def wbApplyETys : List ErasedTy -> List ErasedTy | [] => [] | t :: r => wbApplyETy t :: wbApplyETys r
end
end

section
variable (ar : Nat)
mutual
  def wbEArgClosed : ErasedArg -> Bool | .ty t => wbETyClosed t | .const _ => true
  def wbEArgsClosed : List ErasedArg -> Bool | [] => true | a :: r => wbAnd (wbEArgClosed a) (wbEArgsClosed r)
  def wbEAbClosed : List ErasedAbind -> Bool | [] => true | (_, (_, t)) :: r => wbAnd (wbETyClosed t) (wbEAbClosed r)
  def wbETyClosed : ErasedTy -> Bool
    | .prim _ => true | .tvar i => Nat.blt i ar
    | .ref _ t | .rawPtr _ t => wbETyClosed t
    | .adt _ xs | .opaqueRef _ xs | .closureRef _ xs => wbEArgsClosed xs
    | .proj s _ ta _ ga => wbAnd (wbETyClosed s) (wbAnd (wbEArgsClosed ta) (wbEArgsClosed ga))
    | .dynTrait _ ta ab => wbAnd (wbEArgsClosed ta) (wbEAbClosed ab)
    | .fnPtr ps r => wbAnd (wbETysClosed ps) (wbETyClosed r)
  def wbETysClosed : List ErasedTy -> Bool | [] => true | t :: r => wbAnd (wbETyClosed t) (wbETysClosed r)
end
end

mutual
  theorem wbApplyEArg_id : forall a, wbApplyEArg ErasedTy.tvar a = a
    | .const _ => rfl | .ty t => congrArg ErasedArg.ty (wbApplyETy_id t)
  theorem wbApplyEArgs_id : forall xs, wbApplyEArgs ErasedTy.tvar xs = xs
    | [] => rfl | a :: r => by dsimp only [wbApplyEArgs]; rw [wbApplyEArg_id a, wbApplyEArgs_id r]
  theorem wbApplyEAb_id : forall xs, wbApplyEAb ErasedTy.tvar xs = xs
    | [] => rfl | (_, (_, t)) :: r => by dsimp only [wbApplyEAb]; rw [wbApplyETy_id t, wbApplyEAb_id r]
  theorem wbApplyETy_id : forall t, wbApplyETy ErasedTy.tvar t = t
    | .prim _ => rfl | .tvar _ => rfl
    | .ref m t => congrArg (ErasedTy.ref m) (wbApplyETy_id t)
    | .rawPtr m t => congrArg (ErasedTy.rawPtr m) (wbApplyETy_id t)
    | .adt i xs => congrArg (ErasedTy.adt i) (wbApplyEArgs_id xs)
    | .proj s tr ta a ga => by dsimp only [wbApplyETy]; rw [wbApplyETy_id s, wbApplyEArgs_id ta, wbApplyEArgs_id ga]
    | .dynTrait tr ta ab => by dsimp only [wbApplyETy]; rw [wbApplyEArgs_id ta, wbApplyEAb_id ab]
    | .fnPtr ps r => by dsimp only [wbApplyETy]; rw [wbApplyETys_id ps, wbApplyETy_id r]
    | .opaqueRef i xs => congrArg (ErasedTy.opaqueRef i) (wbApplyEArgs_id xs)
    | .closureRef i xs => congrArg (ErasedTy.closureRef i) (wbApplyEArgs_id xs)
  theorem wbApplyETys_id : forall xs, wbApplyETys ErasedTy.tvar xs = xs
    | [] => rfl | t :: r => by dsimp only [wbApplyETys]; rw [wbApplyETy_id t, wbApplyETys_id r]
end

section
variable (f g : Nat -> ErasedTy)
mutual
  theorem wbApplyEArg_comp : forall a, wbApplyEArg f (wbApplyEArg g a) = wbApplyEArg (fun k => wbApplyETy f (g k)) a
    | .const _ => rfl | .ty t => congrArg ErasedArg.ty (wbApplyETy_comp t)
  theorem wbApplyEArgs_comp : forall xs, wbApplyEArgs f (wbApplyEArgs g xs) = wbApplyEArgs (fun k => wbApplyETy f (g k)) xs
    | [] => rfl | a :: r => by dsimp only [wbApplyEArgs]; rw [wbApplyEArg_comp a, wbApplyEArgs_comp r]
  theorem wbApplyEAb_comp : forall xs, wbApplyEAb f (wbApplyEAb g xs) = wbApplyEAb (fun k => wbApplyETy f (g k)) xs
    | [] => rfl | (_, (_, t)) :: r => by dsimp only [wbApplyEAb]; rw [wbApplyETy_comp t, wbApplyEAb_comp r]
  theorem wbApplyETy_comp : forall t, wbApplyETy f (wbApplyETy g t) = wbApplyETy (fun k => wbApplyETy f (g k)) t
    | .prim _ => rfl | .tvar _ => rfl
    | .ref m t => congrArg (ErasedTy.ref m) (wbApplyETy_comp t)
    | .rawPtr m t => congrArg (ErasedTy.rawPtr m) (wbApplyETy_comp t)
    | .adt i xs => congrArg (ErasedTy.adt i) (wbApplyEArgs_comp xs)
    | .proj s tr ta a ga => by dsimp only [wbApplyETy]; rw [wbApplyETy_comp s, wbApplyEArgs_comp ta, wbApplyEArgs_comp ga]
    | .dynTrait tr ta ab => by dsimp only [wbApplyETy]; rw [wbApplyEArgs_comp ta, wbApplyEAb_comp ab]
    | .fnPtr ps r => by dsimp only [wbApplyETy]; rw [wbApplyETys_comp ps, wbApplyETy_comp r]
    | .opaqueRef i xs => congrArg (ErasedTy.opaqueRef i) (wbApplyEArgs_comp xs)
    | .closureRef i xs => congrArg (ErasedTy.closureRef i) (wbApplyEArgs_comp xs)
  theorem wbApplyETys_comp : forall xs, wbApplyETys f (wbApplyETys g xs) = wbApplyETys (fun k => wbApplyETy f (g k)) xs
    | [] => rfl | t :: r => by dsimp only [wbApplyETys]; rw [wbApplyETy_comp t, wbApplyETys_comp r]
end
end

section
variable (ar : Nat) (f g : Nat -> ErasedTy)
mutual
  theorem wbApplyEArg_agree (hag : forall k, k < ar -> f k = g k) : forall a, wbEArgClosed ar a = true -> wbApplyEArg f a = wbApplyEArg g a
    | .const _, _ => rfl | .ty t, h => congrArg ErasedArg.ty (wbApplyETy_agree hag t h)
  theorem wbApplyEArgs_agree (hag : forall k, k < ar -> f k = g k) : forall xs, wbEArgsClosed ar xs = true -> wbApplyEArgs f xs = wbApplyEArgs g xs
    | [], _ => rfl
    | a :: r, h => let .intro h1 h2 := wbAnd_true h; by dsimp only [wbApplyEArgs]; rw [wbApplyEArg_agree hag a h1, wbApplyEArgs_agree hag r h2]
  theorem wbApplyEAb_agree (hag : forall k, k < ar -> f k = g k) : forall xs, wbEAbClosed ar xs = true -> wbApplyEAb f xs = wbApplyEAb g xs
    | [], _ => rfl
    | (_, (_, t)) :: r, h => let .intro h1 h2 := wbAnd_true h; by dsimp only [wbApplyEAb]; rw [wbApplyETy_agree hag t h1, wbApplyEAb_agree hag r h2]
  theorem wbApplyETy_agree (hag : forall k, k < ar -> f k = g k) : forall t, wbETyClosed ar t = true -> wbApplyETy f t = wbApplyETy g t
    | .prim _, _ => rfl | .tvar i, h => hag i (Nat.blt_eq.mp h)
    | .ref m t, h => congrArg (ErasedTy.ref m) (wbApplyETy_agree hag t h)
    | .rawPtr m t, h => congrArg (ErasedTy.rawPtr m) (wbApplyETy_agree hag t h)
    | .adt i xs, h => congrArg (ErasedTy.adt i) (wbApplyEArgs_agree hag xs h)
    | .proj s tr ta a ga, h =>
      let .intro h1 h23 := wbAnd_true h; let .intro h2 h3 := wbAnd_true h23
      by dsimp only [wbApplyETy]; rw [wbApplyETy_agree hag s h1, wbApplyEArgs_agree hag ta h2, wbApplyEArgs_agree hag ga h3]
    | .dynTrait tr ta ab, h =>
      let .intro h1 h2 := wbAnd_true h
      by dsimp only [wbApplyETy]; rw [wbApplyEArgs_agree hag ta h1, wbApplyEAb_agree hag ab h2]
    | .fnPtr ps r, h =>
      let .intro h1 h2 := wbAnd_true h
      by dsimp only [wbApplyETy]; rw [wbApplyETys_agree hag ps h1, wbApplyETy_agree hag r h2]
    | .opaqueRef i xs, h => congrArg (ErasedTy.opaqueRef i) (wbApplyEArgs_agree hag xs h)
    | .closureRef i xs, h => congrArg (ErasedTy.closureRef i) (wbApplyEArgs_agree hag xs h)
  theorem wbApplyETys_agree (hag : forall k, k < ar -> f k = g k) : forall xs, wbETysClosed ar xs = true -> wbApplyETys f xs = wbApplyETys g xs
    | [], _ => rfl
    | t :: r, h => let .intro h1 h2 := wbAnd_true h; by dsimp only [wbApplyETys]; rw [wbApplyETy_agree hag t h1, wbApplyETys_agree hag r h2]
end
end

def wbEnvLookup (ar : Nat) (env : List (Prod Nat ErasedTy)) (k : Nat) : ErasedTy :=
  match Nat.blt k ar with
  | true => match wbLookup env k with | some u => u | none => .tvar k
  | false => .tvar k

def WbBindExt (e1 e2 : List (Prod Nat ErasedTy)) : Prop :=
  forall k u, wbLookup e1 k = some u -> wbLookup e2 k = some u

def WbEnvAgree (sig : Nat -> ErasedTy) (env : List (Prod Nat ErasedTy)) : Prop :=
  forall k u, wbLookup env k = some u -> sig k = u

private theorem wbBindExt_trans {a b c : List (Prod Nat ErasedTy)}
    (h1 : WbBindExt a b) (h2 : WbBindExt b c) : WbBindExt a c := fun k u h => h2 k u (h1 k u h)

private theorem wbMatchTvar_eq (ar i : Nat) (tgt : ErasedTy) (env : List (Prod Nat ErasedTy))
    (hlt : Nat.blt i ar = true) :
    matchErasedTy ar (.tvar i) tgt env =
      match wbLookup env i with
      | none => some ((i, tgt) :: env)
      | some prev => match beqErasedTy prev tgt with | true => some env | false => none := by
  dsimp only [matchErasedTy]; rw [hlt]
  suffices h : forall e, wbLookup e i = _ by
    exact congrArg (fun o => match o with | none => some ((i, tgt) :: env) | some prev => match beqErasedTy prev tgt with | true => some env | false => none) (h env).symm
  intro e; induction e with
  | nil => rfl
  | cons p r ih =>
    cases p with | mk j v =>
    change (match Nat.beq j i with | true => some v | false => wbLookup r i) =
           (match Nat.beq j i with | true => some v | false => _)
    cases Nat.beq j i with | true => rfl | false => exact ih

section
variable (ar : Nat)
mutual
  theorem wbMEA : forall a b e1 e2, matchErasedArg ar a b e1 = some e2 ->
      WbBindExt e1 e2 /\ forall ef, WbBindExt e2 ef -> wbApplyEArg (wbEnvLookup ar ef) a = b
    | .ty a, .ty b, e1, e2, h => let r := wbMET a b e1 e2 h; And.intro r.1 fun ef hf => congrArg ErasedArg.ty (r.2 ef hf)
    | .const a, .const b, e1, e2, h => by
      change (match beqErasedArg (.const a) (.const b) with | true => some e1 | false => none) = some e2 at h
      cases hb : beqErasedArg (.const a) (.const b) with
      | false => simp only [hb] at h; exact nomatch h
      | true => simp only [hb] at h; cases h; exact And.intro (fun _ _ x => x) fun _ _ => beqErasedArg_eq _ _ hb
    | .ty _, .const _, _, _, h | .const _, .ty _, _, _, h => nomatch h
  theorem wbMEAs : forall a b e1 e2, matchErasedArgs ar a b e1 = some e2 ->
      WbBindExt e1 e2 /\ forall ef, WbBindExt e2 ef -> wbApplyEArgs (wbEnvLookup ar ef) a = b
    | [], [], e1, e2, h => by cases h; exact And.intro (fun _ _ x => x) fun _ _ => rfl
    | a :: r1, b :: r2, e1, e2, h => by
      change (match matchErasedArg ar a b e1 with | none => none | some em => matchErasedArgs ar r1 r2 em) = some e2 at h
      cases hm : matchErasedArg ar a b e1 with
      | none => simp only [hm] at h; exact nomatch h
      | some em =>
        simp only [hm] at h; let x := wbMEA a b e1 em hm; let y := wbMEAs r1 r2 em e2 h
        exact And.intro (wbBindExt_trans x.1 y.1) fun ef hf => by dsimp only [wbApplyEArgs]; rw [x.2 ef (wbBindExt_trans y.1 hf), y.2 ef hf]
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => nomatch h
  theorem wbMEAb : forall a b e1 e2, matchErasedAbinds ar a b e1 = some e2 ->
      WbBindExt e1 e2 /\ forall ef, WbBindExt e2 ef -> wbApplyEAb (wbEnvLookup ar ef) a = b
    | [], [], e1, e2, h => by cases h; exact And.intro (fun _ _ x => x) fun _ _ => rfl
    | (d1, (a1, t1)) :: r1, (d2, (a2, t2)) :: r2, e1, e2, h => by
      change (match Nat.beq d1 d2 with | false => none | true => match Nat.beq a1 a2 with | false => none | true => match matchErasedTy ar t1 t2 e1 with | none => none | some em => matchErasedAbinds ar r1 r2 em) = some e2 at h
      cases hd : Nat.beq d1 d2 with | false => simp only [hd] at h; exact nomatch h | true =>
      simp only [hd] at h; cases ha : Nat.beq a1 a2 with | false => simp only [ha] at h; exact nomatch h | true =>
      simp only [ha] at h; cases hm : matchErasedTy ar t1 t2 e1 with | none => simp only [hm] at h; exact nomatch h | some em =>
      simp only [hm] at h; let x := wbMET t1 t2 e1 em hm; let y := wbMEAb r1 r2 em e2 h
      exact And.intro (wbBindExt_trans x.1 y.1) fun ef hf => by
        dsimp only [wbApplyEAb]; rw [Nat.eq_of_beq_eq_true hd, Nat.eq_of_beq_eq_true ha, x.2 ef (wbBindExt_trans y.1 hf), y.2 ef hf]
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => nomatch h
  theorem wbMETs : forall a b e1 e2, matchErasedTys ar a b e1 = some e2 ->
      WbBindExt e1 e2 /\ forall ef, WbBindExt e2 ef -> wbApplyETys (wbEnvLookup ar ef) a = b
    | [], [], e1, e2, h => by cases h; exact And.intro (fun _ _ x => x) fun _ _ => rfl
    | a :: r1, b :: r2, e1, e2, h => by
      change (match matchErasedTy ar a b e1 with | none => none | some em => matchErasedTys ar r1 r2 em) = some e2 at h
      cases hm : matchErasedTy ar a b e1 with
      | none => simp only [hm] at h; exact nomatch h
      | some em =>
        simp only [hm] at h; let x := wbMET a b e1 em hm; let y := wbMETs r1 r2 em e2 h
        exact And.intro (wbBindExt_trans x.1 y.1) fun ef hf => by dsimp only [wbApplyETys]; rw [x.2 ef (wbBindExt_trans y.1 hf), y.2 ef hf]
    | [], _ :: _, _, _, h | _ :: _, [], _, _, h => nomatch h
  theorem wbMET : forall a b e1 e2, matchErasedTy ar a b e1 = some e2 ->
      WbBindExt e1 e2 /\ forall ef, WbBindExt e2 ef -> wbApplyETy (wbEnvLookup ar ef) a = b
    | .tvar i, tgt, e1, e2, h => by
      cases hlt : Nat.blt i ar with
      | true =>
        rw [wbMatchTvar_eq ar i tgt e1 hlt] at h
        cases hg : wbLookup e1 i with
        | none =>
          simp only [hg] at h; cases h
          refine And.intro (fun k u hk => ?_) fun ef hf => ?_
          . dsimp only [wbLookup]
            cases hik : Nat.beq i k with
            | true => rw [Nat.eq_of_beq_eq_true hik, hk] at hg; exact nomatch hg
            | false => exact hk
          . dsimp only [wbApplyETy, wbEnvLookup]; rw [hlt, hf i tgt (by dsimp only [wbLookup]; rw [Nat.beq_refl])]
        | some prev =>
          simp only [hg] at h; cases hb : beqErasedTy prev tgt with
          | false => simp only [hb] at h; exact nomatch h
          | true =>
            simp only [hb] at h; cases h
            exact And.intro (fun _ _ x => x) fun ef hf => by
              dsimp only [wbApplyETy, wbEnvLookup]; rw [hlt, hf i prev hg]; exact beqErasedTy_eq _ _ hb
      | false =>
        match tgt, h with
        | .tvar j, h =>
          change (match Nat.blt i ar with | true => _ | false => match Nat.beq i j with | true => some e1 | false => none) = some e2 at h
          simp only [hlt] at h; cases hb : Nat.beq i j with
          | false => simp only [hb] at h; exact nomatch h
          | true =>
            simp only [hb] at h; cases h
            exact And.intro (fun _ _ x => x) fun _ _ => by
              have heq := Nat.eq_of_beq_eq_true hb; subst heq; dsimp only [wbApplyETy, wbEnvLookup]; rw [hlt]
        | .prim .., h | .ref .., h | .rawPtr .., h | .adt .., h | .proj .., h
        | .dynTrait .., h | .fnPtr .., h | .opaqueRef .., h | .closureRef .., h =>
          dsimp only [matchErasedTy] at h; simp only [hlt] at h; exact nomatch h
    | .prim p1, .prim p2, e1, e2, h => by
      change (match beqErasedTy (.prim p1) (.prim p2) with | true => some e1 | false => none) = some e2 at h
      cases hb : beqErasedTy (.prim p1) (.prim p2) with
      | false => simp only [hb] at h; exact nomatch h
      | true => simp only [hb] at h; cases h; exact And.intro (fun _ _ x => x) fun _ _ => beqErasedTy_eq _ _ hb
    | .ref m1 t1, .ref m2 t2, e1, e2, h => by
      cases m1 <;> cases m2 <;> try (dsimp only [matchErasedTy] at h; cases h)
      all_goals (let r := wbMET t1 t2 e1 e2 h; exact And.intro r.1 fun ef hf => congrArg _ (r.2 ef hf))
    | .rawPtr m1 t1, .rawPtr m2 t2, e1, e2, h => by
      cases m1 <;> cases m2 <;> try (dsimp only [matchErasedTy] at h; cases h)
      all_goals (let r := wbMET t1 t2 e1 e2 h; exact And.intro r.1 fun ef hf => congrArg _ (r.2 ef hf))
    | .adt i1 a1, .adt i2 a2, e1, e2, h => by
      change (match Nat.beq i1 i2 with | true => matchErasedArgs ar a1 a2 e1 | false => none) = some e2 at h
      cases hb : Nat.beq i1 i2 with | false => simp only [hb] at h; exact nomatch h | true =>
      simp only [hb] at h; let r := wbMEAs a1 a2 e1 e2 h
      exact And.intro r.1 fun ef hf => by dsimp only [wbApplyETy]; rw [Nat.eq_of_beq_eq_true hb, r.2 ef hf]
    | .opaqueRef i1 a1, .opaqueRef i2 a2, e1, e2, h => by
      change (match Nat.beq i1 i2 with | true => matchErasedArgs ar a1 a2 e1 | false => none) = some e2 at h
      cases hb : Nat.beq i1 i2 with | false => simp only [hb] at h; exact nomatch h | true =>
      simp only [hb] at h; let r := wbMEAs a1 a2 e1 e2 h
      exact And.intro r.1 fun ef hf => by dsimp only [wbApplyETy]; rw [Nat.eq_of_beq_eq_true hb, r.2 ef hf]
    | .closureRef i1 a1, .closureRef i2 a2, e1, e2, h => by
      change (match Nat.beq i1 i2 with | true => matchErasedArgs ar a1 a2 e1 | false => none) = some e2 at h
      cases hb : Nat.beq i1 i2 with | false => simp only [hb] at h; exact nomatch h | true =>
      simp only [hb] at h; let r := wbMEAs a1 a2 e1 e2 h
      exact And.intro r.1 fun ef hf => by dsimp only [wbApplyETy]; rw [Nat.eq_of_beq_eq_true hb, r.2 ef hf]
    | .proj s1 tr1 ta1 as1 ga1, .proj s2 tr2 ta2 as2 ga2, e1, e2, h => by
      change (match Nat.beq tr1 tr2 with | false => none | true => match Nat.beq as1 as2 with | false => none | true => match matchErasedTy ar s1 s2 e1 with | none => none | some ea => match matchErasedArgs ar ta1 ta2 ea with | none => none | some eb => matchErasedArgs ar ga1 ga2 eb) = some e2 at h
      cases ht : Nat.beq tr1 tr2 with | false => simp only [ht] at h; exact nomatch h | true =>
      simp only [ht] at h; cases ha : Nat.beq as1 as2 with | false => simp only [ha] at h; exact nomatch h | true =>
      simp only [ha] at h; cases hs : matchErasedTy ar s1 s2 e1 with | none => simp only [hs] at h; exact nomatch h | some ea =>
      simp only [hs] at h; cases hta : matchErasedArgs ar ta1 ta2 ea with | none => simp only [hta] at h; exact nomatch h | some eb =>
      simp only [hta] at h; let rs := wbMET s1 s2 e1 ea hs; let rt := wbMEAs ta1 ta2 ea eb hta; let rg := wbMEAs ga1 ga2 eb e2 h
      exact And.intro (wbBindExt_trans rs.1 (wbBindExt_trans rt.1 rg.1)) fun ef hf => by
        dsimp only [wbApplyETy]; rw [Nat.eq_of_beq_eq_true ht, Nat.eq_of_beq_eq_true ha, rs.2 ef (wbBindExt_trans rt.1 (wbBindExt_trans rg.1 hf)), rt.2 ef (wbBindExt_trans rg.1 hf), rg.2 ef hf]
    | .dynTrait tr1 ta1 ab1, .dynTrait tr2 ta2 ab2, e1, e2, h => by
      change (match Nat.beq tr1 tr2 with | false => none | true => match matchErasedArgs ar ta1 ta2 e1 with | none => none | some ea => matchErasedAbinds ar ab1 ab2 ea) = some e2 at h
      cases ht : Nat.beq tr1 tr2 with | false => simp only [ht] at h; exact nomatch h | true =>
      simp only [ht] at h; cases hta : matchErasedArgs ar ta1 ta2 e1 with | none => simp only [hta] at h; exact nomatch h | some ea =>
      simp only [hta] at h; let rt := wbMEAs ta1 ta2 e1 ea hta; let rb := wbMEAb ab1 ab2 ea e2 h
      exact And.intro (wbBindExt_trans rt.1 rb.1) fun ef hf => by dsimp only [wbApplyETy]; rw [Nat.eq_of_beq_eq_true ht, rt.2 ef (wbBindExt_trans rb.1 hf), rb.2 ef hf]
    | .fnPtr ps1 r1, .fnPtr ps2 r2, e1, e2, h => by
      change (match matchErasedTys ar ps1 ps2 e1 with | none => none | some ea => matchErasedTy ar r1 r2 ea) = some e2 at h
      cases hp : matchErasedTys ar ps1 ps2 e1 with | none => simp only [hp] at h; exact nomatch h | some ea =>
      simp only [hp] at h; let rp := wbMETs ps1 ps2 e1 ea hp; let rr := wbMET r1 r2 ea e2 h
      exact And.intro (wbBindExt_trans rp.1 rr.1) fun ef hf => by dsimp only [wbApplyETy]; rw [rp.2 ef (wbBindExt_trans rr.1 hf), rr.2 ef hf]
    | .prim _, .ref .., _, _, h | .prim _, .rawPtr .., _, _, h | .prim _, .adt .., _, _, h | .prim _, .tvar _, _, _, h | .prim _, .proj .., _, _, h | .prim _, .dynTrait .., _, _, h | .prim _, .fnPtr .., _, _, h | .prim _, .opaqueRef .., _, _, h | .prim _, .closureRef .., _, _, h
    | .ref .., .prim _, _, _, h | .ref .., .rawPtr .., _, _, h | .ref .., .adt .., _, _, h | .ref .., .tvar _, _, _, h | .ref .., .proj .., _, _, h | .ref .., .dynTrait .., _, _, h | .ref .., .fnPtr .., _, _, h | .ref .., .opaqueRef .., _, _, h | .ref .., .closureRef .., _, _, h
    | .rawPtr .., .prim _, _, _, h | .rawPtr .., .ref .., _, _, h | .rawPtr .., .adt .., _, _, h | .rawPtr .., .tvar _, _, _, h | .rawPtr .., .proj .., _, _, h | .rawPtr .., .dynTrait .., _, _, h | .rawPtr .., .fnPtr .., _, _, h | .rawPtr .., .opaqueRef .., _, _, h | .rawPtr .., .closureRef .., _, _, h
    | .adt .., .prim _, _, _, h | .adt .., .ref .., _, _, h | .adt .., .rawPtr .., _, _, h | .adt .., .tvar _, _, _, h | .adt .., .proj .., _, _, h | .adt .., .dynTrait .., _, _, h | .adt .., .fnPtr .., _, _, h | .adt .., .opaqueRef .., _, _, h | .adt .., .closureRef .., _, _, h
    | .proj .., .prim _, _, _, h | .proj .., .ref .., _, _, h | .proj .., .rawPtr .., _, _, h | .proj .., .adt .., _, _, h | .proj .., .tvar _, _, _, h | .proj .., .dynTrait .., _, _, h | .proj .., .fnPtr .., _, _, h | .proj .., .opaqueRef .., _, _, h | .proj .., .closureRef .., _, _, h
    | .dynTrait .., .prim _, _, _, h | .dynTrait .., .ref .., _, _, h | .dynTrait .., .rawPtr .., _, _, h | .dynTrait .., .adt .., _, _, h | .dynTrait .., .tvar _, _, _, h | .dynTrait .., .proj .., _, _, h | .dynTrait .., .fnPtr .., _, _, h | .dynTrait .., .opaqueRef .., _, _, h | .dynTrait .., .closureRef .., _, _, h
    | .fnPtr .., .prim _, _, _, h | .fnPtr .., .ref .., _, _, h | .fnPtr .., .rawPtr .., _, _, h | .fnPtr .., .adt .., _, _, h | .fnPtr .., .tvar _, _, _, h | .fnPtr .., .proj .., _, _, h | .fnPtr .., .dynTrait .., _, _, h | .fnPtr .., .opaqueRef .., _, _, h | .fnPtr .., .closureRef .., _, _, h
    | .opaqueRef .., .prim _, _, _, h | .opaqueRef .., .ref .., _, _, h | .opaqueRef .., .rawPtr .., _, _, h | .opaqueRef .., .adt .., _, _, h | .opaqueRef .., .tvar _, _, _, h | .opaqueRef .., .proj .., _, _, h | .opaqueRef .., .dynTrait .., _, _, h | .opaqueRef .., .fnPtr .., _, _, h | .opaqueRef .., .closureRef .., _, _, h
    | .closureRef .., .prim _, _, _, h | .closureRef .., .ref .., _, _, h | .closureRef .., .rawPtr .., _, _, h | .closureRef .., .adt .., _, _, h | .closureRef .., .tvar _, _, _, h | .closureRef .., .proj .., _, _, h | .closureRef .., .dynTrait .., _, _, h | .closureRef .., .fnPtr .., _, _, h | .closureRef .., .opaqueRef .., _, _, h => nomatch h
end
end

section
variable (ar : Nat) (sig : Nat -> ErasedTy)
mutual
  theorem wbMEA_comp (hRig : forall k, ar <= k -> sig k = .tvar k) : forall p env, WbEnvAgree sig env ->
      exists e2, matchErasedArg ar p (wbApplyEArg sig p) env = some e2 /\ WbEnvAgree sig e2
    | .const c, env, he => Exists.intro env (And.intro (by
        change (match beqErasedArg (.const c) (.const c) with | true => some env | false => none) = some env
        rw [beqErasedArg_refl (.const c)]) he)
    | .ty t, env, he => wbMET_comp hRig t env he
  theorem wbMEAs_comp (hRig : forall k, ar <= k -> sig k = .tvar k) : forall ps env, WbEnvAgree sig env ->
      exists e2, matchErasedArgs ar ps (wbApplyEArgs sig ps) env = some e2 /\ WbEnvAgree sig e2
    | [], env, he => Exists.intro env (And.intro rfl he)
    | a :: r, env, he =>
      let .intro e1 h1 := wbMEA_comp hRig a env he
      let .intro e2 h2 := wbMEAs_comp hRig r e1 h1.2
      Exists.intro e2 (And.intro (by
        change (match matchErasedArg ar a (wbApplyEArg sig a) env with | none => none | some em => matchErasedArgs ar r (wbApplyEArgs sig r) em) = some e2
        rw [h1.1]; exact h2.1) h2.2)
  theorem wbMEAb_comp (hRig : forall k, ar <= k -> sig k = .tvar k) : forall ps env, WbEnvAgree sig env ->
      exists e2, matchErasedAbinds ar ps (wbApplyEAb sig ps) env = some e2 /\ WbEnvAgree sig e2
    | [], env, he => Exists.intro env (And.intro rfl he)
    | (d, (a, t)) :: r, env, he =>
      let .intro e1 h1 := wbMET_comp hRig t env he
      let .intro e2 h2 := wbMEAb_comp hRig r e1 h1.2
      Exists.intro e2 (And.intro (by
        change (match Nat.beq d d with | false => none | true => match Nat.beq a a with | false => none | true => match matchErasedTy ar t (wbApplyETy sig t) env with | none => none | some em => matchErasedAbinds ar r (wbApplyEAb sig r) em) = some e2
        simp only [Nat.beq_refl, h1.1]; exact h2.1) h2.2)
  theorem wbMETs_comp (hRig : forall k, ar <= k -> sig k = .tvar k) : forall ps env, WbEnvAgree sig env ->
      exists e2, matchErasedTys ar ps (wbApplyETys sig ps) env = some e2 /\ WbEnvAgree sig e2
    | [], env, he => Exists.intro env (And.intro rfl he)
    | t :: r, env, he =>
      let .intro e1 h1 := wbMET_comp hRig t env he
      let .intro e2 h2 := wbMETs_comp hRig r e1 h1.2
      Exists.intro e2 (And.intro (by
        change (match matchErasedTy ar t (wbApplyETy sig t) env with | none => none | some em => matchErasedTys ar r (wbApplyETys sig r) em) = some e2
        rw [h1.1]; exact h2.1) h2.2)
  theorem wbMET_comp (hRig : forall k, ar <= k -> sig k = .tvar k) : forall p env, WbEnvAgree sig env ->
      exists e2, matchErasedTy ar p (wbApplyETy sig p) env = some e2 /\ WbEnvAgree sig e2
    | .tvar i, env, he => by
      cases hlt : Nat.blt i ar with
      | true =>
        rw [wbMatchTvar_eq ar i (wbApplyETy sig (.tvar i)) env hlt]
        cases hg : wbLookup env i with
        | none =>
          refine Exists.intro ((i, sig i) :: env) (And.intro rfl fun k u hk => ?_)
          dsimp only [wbLookup] at hk
          cases hik : Nat.beq i k with
          | true => simp only [hik] at hk; cases hk; rw [Nat.eq_of_beq_eq_true hik]
          | false => simp only [hik] at hk; exact he k u hk
        | some prev =>
          have hp : sig i = prev := he i prev hg
          refine Exists.intro env (And.intro ?_ he)
          dsimp only [wbApplyETy]; rw [hp, beqErasedTy_refl prev]
      | false =>
        refine Exists.intro env (And.intro ?_ he)
        dsimp only [wbApplyETy]; rw [hRig i (wbBlt_false_le hlt)]
        change (match Nat.blt i ar with | true => _ | false => match Nat.beq i i with | true => some env | false => none) = some env
        rw [hlt, Nat.beq_refl i]
    | .prim p1, env, he => Exists.intro env (And.intro (by
        change (match beqErasedTy (.prim p1) (.prim p1) with | true => some env | false => none) = some env
        rw [beqErasedTy_refl (.prim p1)]) he)
    | .ref m t, env, he => by cases m <;> exact wbMET_comp hRig t env he
    | .rawPtr m t, env, he => by cases m <;> exact wbMET_comp hRig t env he
    | .adt i xs, env, he =>
      let .intro e2 h2 := wbMEAs_comp hRig xs env he
      Exists.intro e2 (And.intro (by
        change (match Nat.beq i i with | true => matchErasedArgs ar xs (wbApplyEArgs sig xs) env | false => none) = some e2
        rw [Nat.beq_refl i]; exact h2.1) h2.2)
    | .opaqueRef i xs, env, he =>
      let .intro e2 h2 := wbMEAs_comp hRig xs env he
      Exists.intro e2 (And.intro (by
        change (match Nat.beq i i with | true => matchErasedArgs ar xs (wbApplyEArgs sig xs) env | false => none) = some e2
        rw [Nat.beq_refl i]; exact h2.1) h2.2)
    | .closureRef i xs, env, he =>
      let .intro e2 h2 := wbMEAs_comp hRig xs env he
      Exists.intro e2 (And.intro (by
        change (match Nat.beq i i with | true => matchErasedArgs ar xs (wbApplyEArgs sig xs) env | false => none) = some e2
        rw [Nat.beq_refl i]; exact h2.1) h2.2)
    | .proj s tr ta a ga, env, he =>
      let .intro e1 h1 := wbMET_comp hRig s env he
      let .intro e2 h2 := wbMEAs_comp hRig ta e1 h1.2
      let .intro e3 h3 := wbMEAs_comp hRig ga e2 h2.2
      Exists.intro e3 (And.intro (by
        change (match Nat.beq tr tr with | false => none | true => match Nat.beq a a with | false => none | true => match matchErasedTy ar s (wbApplyETy sig s) env with | none => none | some ea => match matchErasedArgs ar ta (wbApplyEArgs sig ta) ea with | none => none | some eb => matchErasedArgs ar ga (wbApplyEArgs sig ga) eb) = some e3
        simp only [Nat.beq_refl, h1.1, h2.1]; exact h3.1) h3.2)
    | .dynTrait tr ta ab, env, he =>
      let .intro e1 h1 := wbMEAs_comp hRig ta env he
      let .intro e2 h2 := wbMEAb_comp hRig ab e1 h1.2
      Exists.intro e2 (And.intro (by
        change (match Nat.beq tr tr with | false => none | true => match matchErasedArgs ar ta (wbApplyEArgs sig ta) env with | none => none | some ea => matchErasedAbinds ar ab (wbApplyEAb sig ab) ea) = some e2
        simp only [Nat.beq_refl, h1.1]; exact h2.1) h2.2)
    | .fnPtr ps r, env, he =>
      let .intro e1 h1 := wbMETs_comp hRig ps env he
      let .intro e2 h2 := wbMET_comp hRig r e1 h1.2
      Exists.intro e2 (And.intro (by
        change (match matchErasedTys ar ps (wbApplyETys sig ps) env with | none => none | some ea => matchErasedTy ar r (wbApplyETy sig r) ea) = some e2
        rw [h1.1]; exact h2.1) h2.2)
end
end

theorem wbMatchImplHeader_inst {im : ImplDef} {es : ErasedTy} {tr : TraitId} {ea : List ErasedArg}
    (h : matchImplHeader im es tr ea = true) :
    im.isNeg = false /\ im.traitId = tr /\
    exists sig : Nat -> ErasedTy, (forall k, im.arityTy <= k -> sig k = .tvar k) /\
      wbApplyETy sig (eraseTy im.selfTy) = es /\ wbApplyEArgs sig (eraseArgs im.targs) = ea := by
  dsimp only [matchImplHeader] at h
  cases hn : im.isNeg with | true => simp only [hn] at h; exact nomatch h | false =>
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

theorem wbMatchImplHeader_of_inst {im : ImplDef} {es : ErasedTy} {tr : TraitId} {ea : List ErasedArg}
    (hn : im.isNeg = false) (htr : im.traitId = tr)
    (sig : Nat -> ErasedTy) (hr : forall k, im.arityTy <= k -> sig k = .tvar k)
    (hs : wbApplyETy sig (eraseTy im.selfTy) = es) (ha : wbApplyEArgs sig (eraseArgs im.targs) = ea) :
    matchImplHeader im es tr ea = true := by
  dsimp only [matchImplHeader]
  let .intro e1 h1 := wbMET_comp im.arityTy sig hr (eraseTy im.selfTy) [] (fun _ _ h => nomatch h)
  let .intro e2 h2 := wbMEAs_comp im.arityTy sig hr (eraseArgs im.targs) e1 h1.2
  simp only [hn, htr, Nat.beq_refl, <- hs, <- ha, h1.1, h2.1]

end MiniRustTy
