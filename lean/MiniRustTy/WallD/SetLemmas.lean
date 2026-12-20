/-
  MiniRustTy.WallD.SetLemmas
  Pure-ASCII set, list, PlaceSet, and OriginMap monotonicity lemmas
  for `MiniRustTy.WallD.Soundness`.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.Semantics

namespace MiniRustTy.WallD

/- 1. Generic list primitive lemmas -/
theorem wdAll_iff {a : Type} (p : a -> Bool) (xs : List a) :
    wdAll p xs = true <-> (forall x, List.Mem x xs -> p x = true) := by
  induction xs with
  | nil =>
    constructor
    . intro _ _ h; cases h
    . intro _; rfl
  | cons y ys ih =>
    constructor
    . intro h x hx
      let .intro h1 h2 := (wdAnd_true _ _).mp h
      cases hx with
      | head _ => exact h1
      | tail _ ht => exact ih.mp h2 x ht
    . intro h
      exact (wdAnd_true _ _).mpr
        (And.intro (h y (List.Mem.head _)) (ih.mpr (fun x hx => h x (List.Mem.tail _ hx))))

theorem wdAny_iff {a : Type} (p : a -> Bool) (xs : List a) :
    wdAny p xs = true <-> Exists fun x => List.Mem x xs /\ p x = true := by
  induction xs with
  | nil =>
    constructor
    . intro h; cases h
    . intro h; let .intro _ h2 := h; cases h2.1
  | cons y ys ih =>
    constructor
    . intro h
      cases (wdOr_true _ _).mp h with
      | inl h1 => exact Exists.intro y (And.intro (List.Mem.head _) h1)
      | inr h2 =>
        let .intro x hx := ih.mp h2
        exact Exists.intro x (And.intro (List.Mem.tail _ hx.1) hx.2)
    . intro h
      let .intro x h2 := h
      cases h2.1 with
      | head _ => exact (wdOr_true _ _).mpr (Or.inl h2.2)
      | tail _ ht => exact (wdOr_true _ _).mpr (Or.inr (ih.mpr (Exists.intro x (And.intro ht h2.2))))

theorem wdMap_mem {a b : Type} (f : a -> b) (xs : List a) (y : b) :
    List.Mem y (wdMap f xs) <-> Exists fun x => List.Mem x xs /\ f x = y := by
  induction xs with
  | nil =>
    constructor
    . intro h; cases h
    . intro h; let .intro _ h2 := h; cases h2.1
  | cons x r ih =>
    constructor
    . intro h
      cases h with
      | head _ => exact Exists.intro x (And.intro (List.Mem.head _) rfl)
      | tail _ ht =>
        let .intro z hz := ih.mp ht
        exact Exists.intro z (And.intro (List.Mem.tail _ hz.1) hz.2)
    . intro h
      let .intro z hz := h
      cases hz.1 with
      | head _ => simp only [wdMap]; rw [hz.2]; exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih.mpr (Exists.intro z (And.intro ht hz.2)))

theorem wdFilter_mem {a : Type} (p : a -> Bool) (xs : List a) (x : a) :
    List.Mem x (wdFilter p xs) <-> List.Mem x xs /\ p x = true := by
  induction xs with
  | nil =>
    constructor
    . intro h; cases h
    . intro h; cases h.1
  | cons y r ih =>
    simp only [wdFilter]
    cases hp : p y with
    | true =>
      constructor
      . intro h
        cases h with
        | head _ => exact And.intro (List.Mem.head _) hp
        | tail _ ht =>
          let .intro hm hpx := ih.mp ht
          exact And.intro (List.Mem.tail _ hm) hpx
      . intro h
        cases h.1 with
        | head _ => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail _ (ih.mpr (And.intro ht h.2))
    | false =>
      constructor
      . intro h
        let .intro hm hpx := ih.mp h
        exact And.intro (List.Mem.tail _ hm) hpx
      . intro h
        cases h.1 with
        | head _ => rw [hp] at h; cases h.2
        | tail _ ht => exact ih.mpr (And.intro ht h.2)

theorem wdFoldl_append {s a : Type} (f : s -> a -> s) (acc : s) (xs ys : List a) :
    wdFoldl f acc (xs ++ ys) = wdFoldl f (wdFoldl f acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x r ih => exact ih (f acc x)

theorem wdRange_length (start n : Nat) : (wdRange start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih => simp [wdRange, ih]

theorem wdRange_mem (start n x : Nat) :
    List.Mem x (wdRange start n) <-> start <= x /\ x < start + n := by
  induction n generalizing start with
  | zero =>
    constructor
    . intro h; cases h
    . intro h; omega
  | succ k ih =>
    simp only [wdRange]
    constructor
    . intro h
      cases h with
      | head _ => omega
      | tail _ ht =>
        let .intro h1 h2 := (ih (start + 1)).mp ht
        omega
    . intro h
      cases Nat.eq_or_lt_of_le h.1 with
      | inl heq => subst heq; exact List.Mem.head _
      | inr hlt => exact List.Mem.tail _ ((ih (start + 1)).mpr (And.intro hlt (by omega)))

theorem wdReplicate_length {a : Type} (n : Nat) (v : a) : (wdReplicate n v).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [wdReplicate, ih]

theorem wdGetOpt_wdReplicate {a : Type} (n i : Nat) (v : a) (hi : i < n) :
    wdGetOpt (wdReplicate n v) i = some v := by
  induction n generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem wdGetD_wdReplicate {a : Type} (n i : Nat) (v d : a) (hi : i < n) :
    wdGetD (wdReplicate n v) i d = v := by
  simp [wdGetD, wdGetOpt_wdReplicate n i v hi]

theorem wdGetOpt_none_ge {a : Type} (xs : List a) (i : Nat) (h : xs.length <= i) :
    wdGetOpt xs i = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ r ih =>
    cases i with
    | zero => simp at h
    | succ j => exact ih j (Nat.le_of_succ_le_succ h)

theorem wdGetOpt_some_lt {a : Type} (xs : List a) (i : Nat) (x : a)
    (h : wdGetOpt xs i = some x) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases h
  | cons _ r ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ j => exact Nat.succ_lt_succ (ih j h)

theorem wdGetOpt_mem {a : Type} (xs : List a) (i : Nat) (x : a)
    (h : wdGetOpt xs i = some x) : List.Mem x xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons y r ih =>
    cases i with
    | zero => cases h; exact List.Mem.head _
    | succ j => exact List.Mem.tail _ (ih j h)

theorem wdGetOpt_wdMap {a b : Type} (f : a -> b) (xs : List a) (i : Nat) :
    wdGetOpt (wdMap f xs) i = Option.map f (wdGetOpt xs i) := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ r ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem wdGetOpt_wdRange (start n i : Nat) (hi : i < n) :
    wdGetOpt (wdRange start n) i = some (start + i) := by
  induction n generalizing start i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [wdRange, wdGetOpt]
    | succ j =>
      simp only [wdRange, wdGetOpt]
      rw [ih (start + 1) j (Nat.lt_of_succ_lt_succ hi)]
      have h : start + 1 + j = start + (j + 1) := by omega
      rw [h]

theorem wdGetD_wdMap_range {b : Type} (f : Nat -> b) (n i : Nat) (d : b) (hi : i < n) :
    wdGetD (wdMap f (wdRange 0 n)) i d = f i := by
  simp only [wdGetD, wdGetOpt_wdMap, wdGetOpt_wdRange 0 n i hi, Option.map, Nat.zero_add]

theorem wdSet_length {a : Type} (xs : List a) (i : Nat) (v : a) :
    (wdSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ r ih =>
    cases i with
    | zero => rfl
    | succ j => simp [wdSet, ih]

theorem wdGetOpt_wdSet_eq {a : Type} (xs : List a) (i : Nat) (v : a) (hi : i < xs.length) :
    wdGetOpt (wdSet xs i v) i = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ r ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

theorem wdGetOpt_wdSet_ne {a : Type} (xs : List a) (i j : Nat) (v : a) (hne : Not (i = j)) :
    wdGetOpt (wdSet xs i v) j = wdGetOpt xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons _ r ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ _ => rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' => exact ih i' j' (fun h => hne (congrArg Nat.succ h))

theorem wdGetD_wdSet_eq {a : Type} (xs : List a) (i : Nat) (v d : a) (hi : i < xs.length) :
    wdGetD (wdSet xs i v) i d = v := by
  simp [wdGetD, wdGetOpt_wdSet_eq xs i v hi]

theorem wdGetD_wdSet_ne {a : Type} (xs : List a) (i j : Nat) (v d : a) (hne : Not (i = j)) :
    wdGetD (wdSet xs i v) j d = wdGetD xs j d := by
  simp [wdGetD, wdGetOpt_wdSet_ne xs i j v hne]

theorem wdGetOpt_take_succ {a : Type} (xs : List a) (i : Nat) (x : a)
    (h : wdGetOpt xs i = some x) : xs.take (i + 1) = xs.take i ++ [x] := by
  induction xs generalizing i with
  | nil => cases h
  | cons y r ih =>
    cases i with
    | zero => cases h; rfl
    | succ j =>
      simp only [List.take, List.cons_append]
      exact congrArg (List.cons y) (ih j h)

theorem wdGetOpt_drop {a : Type} (xs : List a) (i : Nat) (x : a)
    (h : wdGetOpt xs i = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases h
  | cons y r ih =>
    cases i with
    | zero => cases h; rfl
    | succ j => exact ih j h

/- 2. NatSet lemmas -/
theorem memNat_iff (x : Nat) (s : NatSet) : memNat x s = true <-> List.Mem x s := by
  induction s with
  | nil =>
    constructor
    . intro h; cases h
    . intro h; cases h
  | cons y ys ih =>
    simp only [memNat]
    cases hEq : wdEqNat x y with
    | true =>
      have hxy := (wdEqNat_true x y).mp hEq
      subst hxy
      exact Iff.intro (fun _ => List.Mem.head _) (fun _ => rfl)
    | false =>
      constructor
      . intro h; exact List.Mem.tail _ (ih.mp h)
      . intro h
        cases h with
        | head _ => rw [wdEqNat_refl] at hEq; cases hEq
        | tail _ ht => exact ih.mpr ht

theorem memNat_insertNat (x y : Nat) (s : NatSet) :
    memNat x (insertNat y s) = true <-> x = y \/ memNat x s = true := by
  induction s with
  | nil =>
    simp only [insertNat, memNat]
    cases h : wdEqNat x y with
    | true => exact Iff.intro (fun _ => Or.inl ((wdEqNat_true _ _).mp h)) (fun _ => rfl)
    | false =>
      constructor
      . intro hc; cases hc
      . intro ho
        cases ho with
        | inl hxy => rw [hxy, wdEqNat_refl] at h; cases h
        | inr hc => cases hc
  | cons z zs ih =>
    simp only [insertNat]
    cases hyz : wdEqNat y z with
    | true =>
      have heq := (wdEqNat_true y z).mp hyz
      subst heq
      constructor
      . intro h; exact Or.inr h
      . intro ho
        cases ho with
        | inl hxy => subst hxy; simp [memNat, wdEqNat_refl]
        | inr h => exact h
    | false =>
      cases wdLtNat y z with
      | true =>
        simp only [memNat]
        cases hxy : wdEqNat x y with
        | true => exact Iff.intro (fun _ => Or.inl ((wdEqNat_true _ _).mp hxy)) (fun _ => rfl)
        | false =>
          constructor
          . intro h; exact Or.inr h
          . intro ho
            cases ho with
            | inl h => rw [h, wdEqNat_refl] at hxy; cases hxy
            | inr h => exact h
      | false =>
        simp only [memNat]
        cases wdEqNat x z with
        | true => exact Iff.intro (fun _ => Or.inr rfl) (fun _ => rfl)
        | false => exact ih

theorem memNat_removeNat (x y : Nat) (s : NatSet) :
    memNat x (removeNat y s) = true <-> Not (x = y) /\ memNat x s = true := by
  induction s with
  | nil =>
    constructor
    . intro h; cases h
    . intro h; cases h.2
  | cons z zs ih =>
    simp only [removeNat]
    cases hyz : wdEqNat y z with
    | true =>
      have heq := (wdEqNat_true y z).mp hyz
      subst heq
      constructor
      . intro h
        let .intro hne hm := ih.mp h
        exact And.intro hne (by simp [memNat]; cases wdEqNat x y; exact hm; rfl)
      . intro h
        let .intro hne hm := h
        simp only [memNat] at hm
        cases hxy : wdEqNat x y with
        | true => exact False.elim (hne ((wdEqNat_true _ _).mp hxy))
        | false => rw [hxy] at hm; exact ih.mpr (And.intro hne hm)
    | false =>
      simp only [memNat]
      cases hxz : wdEqNat x z with
      | true =>
        have hxzeq := (wdEqNat_true x z).mp hxz
        subst hxzeq
        constructor
        . intro _
          refine And.intro (fun hxy => ?_) rfl
          rw [hxy, wdEqNat_refl] at hyz; cases hyz
        . intro _; rfl
      | false => exact ih

theorem memNat_unionNat (x : Nat) (a b : NatSet) :
    memNat x (unionNat a b) = true <-> memNat x a = true \/ memNat x b = true := by
  unfold unionNat
  induction b generalizing a with
  | nil =>
    simp only [wdFoldl, memNat]
    constructor
    . intro h; exact Or.inl h
    . intro h; cases h with | inl h1 => exact h1 | inr h2 => cases h2
  | cons y ys ih =>
    simp only [wdFoldl]
    rw [ih (insertNat y a), memNat_insertNat]
    simp only [memNat]
    cases hxy : wdEqNat x y with
    | true =>
      have heq := (wdEqNat_true x y).mp hxy
      exact Iff.intro (fun _ => Or.inr rfl) (fun _ => Or.inl (Or.inl heq))
    | false =>
      constructor
      . intro h
        cases h with
        | inl h1 =>
          cases h1 with
          | inl heq => rw [heq, wdEqNat_refl] at hxy; cases hxy
          | inr ha => exact Or.inl ha
        | inr hb => exact Or.inr hb
      . intro h
        cases h with
        | inl ha => exact Or.inl (Or.inr ha)
        | inr hb => exact Or.inr hb

theorem memNat_interNat (x : Nat) (a b : NatSet) :
    memNat x (interNat a b) = true <-> memNat x a = true /\ memNat x b = true := by
  rw [memNat_iff, interNat, wdFilter_mem, <- memNat_iff]

theorem memNat_diffNat (x : Nat) (a b : NatSet) :
    memNat x (diffNat a b) = true <-> memNat x a = true /\ memNat x b = false := by
  rw [memNat_iff, diffNat, wdFilter_mem, <- memNat_iff, wdNot_true]

theorem subsetNat_iff (a b : NatSet) :
    subsetNat a b = true <-> (forall x, memNat x a = true -> memNat x b = true) := by
  rw [subsetNat, wdAll_iff]
  constructor
  . intro h x hx; exact h x ((memNat_iff x a).mp hx)
  . intro h x hx; exact h x ((memNat_iff x a).mpr hx)

theorem subsetNat_refl (a : NatSet) : subsetNat a a = true :=
  (subsetNat_iff a a).mpr (fun _ h => h)

theorem subsetNat_trans {a b c : NatSet}
    (h1 : subsetNat a b = true) (h2 : subsetNat b c = true) :
    subsetNat a c = true :=
  (subsetNat_iff a c).mpr (fun x hx => (subsetNat_iff b c).mp h2 x ((subsetNat_iff a b).mp h1 x hx))

theorem memNat_natSetOfList (x : Nat) (xs : List Nat) :
    memNat x (natSetOfList xs) = true <-> List.Mem x xs := by
  have hAux : forall acc, memNat x (wdFoldl (fun a y => insertNat y a) acc xs) = true <->
      memNat x acc = true \/ List.Mem x xs := by
    induction xs with
    | nil =>
      intro acc; simp only [wdFoldl]
      constructor
      . intro h; exact Or.inl h
      . intro h; cases h with | inl h1 => exact h1 | inr h2 => cases h2
    | cons y ys ih =>
      intro acc
      simp only [wdFoldl]
      rw [ih (insertNat y acc), memNat_insertNat]
      constructor
      . intro h
        cases h with
        | inl h1 =>
          cases h1 with
          | inl heq => subst heq; exact Or.inr (List.Mem.head _)
          | inr ha => exact Or.inl ha
        | inr hm => exact Or.inr (List.Mem.tail _ hm)
      . intro h
        cases h with
        | inl ha => exact Or.inl (Or.inr ha)
        | inr hm =>
          cases hm with
          | head _ => exact Or.inl (Or.inl rfl)
          | tail _ ht => exact Or.inr ht
  unfold natSetOfList
  rw [hAux []]
  constructor
  . intro h; cases h with | inl h1 => cases h1 | inr h2 => exact h2
  . intro h; exact Or.inr h

theorem memNat_nonLocalOrigins (cfg : CfgProg) (o : OriginId) :
    memNat o (nonLocalOrigins cfg) = true <->
    o < cfg.origins.length /\ isNonLocalOrigin cfg o = true := by
  rw [memNat_iff, nonLocalOrigins, wdFilter_mem, wdRange_mem, Nat.zero_add]
  constructor
  . intro h; exact And.intro h.1.2 h.2
  . intro h; exact And.intro (And.intro (Nat.zero_le _) h.1) h.2

/- 3. PlaceSet lemmas -/
theorem projsPrefix_len_eq (p1 p2 : List ProjElem)
    (hPfx : projsPrefix p1 p2 = true) (hLen : p1.length = p2.length) : p1 = p2 := by
  induction p1 generalizing p2 with
  | nil => cases p2 with | nil => rfl | cons _ _ => simp at hLen
  | cons e1 r1 ih =>
    cases p2 with
    | nil => simp at hLen
    | cons e2 r2 =>
      let .intro he hr := (wdAnd_true _ _).mp hPfx
      rw [projElemEq_true e1 e2 he, ih r2 hr (Nat.succ.inj hLen)]

theorem placeEq_true (p1 p2 : Place) : placeEq p1 p2 = true -> p1 = p2 := by
  cases p1 with | mk l1 ps1 =>
  cases p2 with | mk l2 ps2 =>
  intro h
  let .intro hPfx hLen := (wdAnd_true _ _).mp h
  let .intro hLoc hPs := (wdAnd_true _ _).mp hPfx
  have hl := (wdEqNat_true l1 l2).mp hLoc
  have hps := projsPrefix_len_eq ps1 ps2 hPs ((wdEqNat_true _ _).mp hLen)
  rw [hl, hps]

theorem projsPrefix_refl (ps : List ProjElem) : projsPrefix ps ps = true := by
  induction ps with
  | nil => rfl
  | cons e r ih => exact (wdAnd_true _ _).mpr (And.intro (projElemEq_refl e) ih)

theorem placeEq_refl (p : Place) : placeEq p p = true := by
  exact (wdAnd_true _ _).mpr
    (And.intro ((wdAnd_true _ _).mpr (And.intro (wdEqNat_refl p.localId) (projsPrefix_refl p.projs))) (wdEqNat_refl _))

theorem memPlace_iff (p : Place) (ps : PlaceSet) : memPlace p ps = true <-> List.Mem p ps := by
  induction ps with
  | nil =>
    constructor
    . intro h; cases h
    . intro h; cases h
  | cons q qs ih =>
    simp only [memPlace]
    cases hEq : placeEq p q with
    | true =>
      have hpq := placeEq_true p q hEq
      subst hpq
      exact Iff.intro (fun _ => List.Mem.head _) (fun _ => rfl)
    | false =>
      constructor
      . intro h; exact List.Mem.tail _ (ih.mp h)
      . intro h
        cases h with
        | head _ => rw [placeEq_refl] at hEq; cases hEq
        | tail _ ht => exact ih.mpr ht

theorem memPlace_insertPlace (p q : Place) (ps : PlaceSet) :
    List.Mem p (insertPlace q ps) <-> p = q \/ List.Mem p ps := by
  induction ps with
  | nil =>
    simp only [insertPlace]
    constructor
    . intro h; cases h with | head _ => exact Or.inl rfl | tail _ ht => cases ht
    . intro h; cases h with | inl heq => subst heq; exact List.Mem.head _ | inr hm => cases hm
  | cons r rs ih =>
    simp only [insertPlace]
    cases hqr : placeEq q r with
    | true =>
      have heq := placeEq_true q r hqr
      subst heq
      constructor
      . intro h; exact Or.inr h
      . intro h; cases h with | inl he => subst he; exact List.Mem.head _ | inr hm => exact hm
    | false =>
      cases placeLt q r with
      | true =>
        constructor
        . intro h; cases h with | head _ => exact Or.inl rfl | tail _ ht => exact Or.inr ht
        . intro h; cases h with | inl he => subst he; exact List.Mem.head _ | inr hm => exact List.Mem.tail _ hm
      | false =>
        constructor
        . intro h
          cases h with
          | head _ => exact Or.inr (List.Mem.head _)
          | tail _ ht =>
            cases ih.mp ht with
            | inl he => exact Or.inl he
            | inr hm => exact Or.inr (List.Mem.tail _ hm)
        . intro h
          cases h with
          | inl he => exact List.Mem.tail _ (ih.mpr (Or.inl he))
          | inr hm =>
            cases hm with
            | head _ => exact List.Mem.head _
            | tail _ ht => exact List.Mem.tail _ (ih.mpr (Or.inr ht))

theorem subsetPlace_iff (a b : PlaceSet) :
    subsetPlace a b = true <-> (forall p, List.Mem p a -> List.Mem p b) := by
  rw [subsetPlace, wdAll_iff]
  constructor
  . intro h p hp; exact (memPlace_iff p b).mp (h p hp)
  . intro h p hp; exact (memPlace_iff p b).mpr (h p hp)

/- 4. OriginMap monotonicity & closure lemmas -/
theorem subsetMapAux_iff (a b : OriginMap) (idxs : List Nat) :
    subsetMapAux a b idxs = true <->
    (forall i, List.Mem i idxs -> subsetNat (getMapSet a i) (getMapSet b i) = true) := by
  induction idxs with
  | nil =>
    constructor
    . intro _ _ h; cases h
    . intro _; rfl
  | cons k ks ih =>
    constructor
    . intro h i hi
      let .intro h1 h2 := (wdAnd_true _ _).mp h
      cases hi with
      | head _ => exact h1
      | tail _ ht => exact ih.mp h2 i ht
    . intro h
      exact (wdAnd_true _ _).mpr
        (And.intro (h k (List.Mem.head _)) (ih.mpr (fun i hi => h i (List.Mem.tail _ hi))))

theorem subsetMap_iff (a b : OriginMap) :
    subsetMap a b = true <->
    a.length = b.length /\
    (forall i, i < a.length -> subsetNat (getMapSet a i) (getMapSet b i) = true) := by
  rw [subsetMap, wdAnd_true, wdEqNat_true, subsetMapAux_iff]
  constructor
  . intro h
    refine And.intro h.1 (fun i hi => h.2 i ((wdRange_mem 0 a.length i).mpr (And.intro (Nat.zero_le _) ?_)))
    rw [Nat.zero_add]; exact hi
  . intro h
    refine And.intro h.1 (fun i hi => h.2 i ?_)
    let .intro _ h2 := (wdRange_mem 0 a.length i).mp hi
    rw [Nat.zero_add] at h2; exact h2

theorem getMapSet_ge_nil (m : OriginMap) (i : Nat) (h : m.length <= i) :
    getMapSet m i = [] := by
  simp [getMapSet, wdGetD, wdGetOpt_none_ge m i h]

theorem subsetMap_get {a b : OriginMap} (h : subsetMap a b = true) (i x : Nat)
    (hx : memNat x (getMapSet a i) = true) : memNat x (getMapSet b i) = true := by
  let .intro _ hAll := (subsetMap_iff a b).mp h
  cases Nat.lt_or_ge i a.length with
  | inl hlt => exact (subsetNat_iff _ _).mp (hAll i hlt) x hx
  | inr hge => rw [getMapSet_ge_nil a i hge] at hx; cases hx

theorem subsetMap_trans {a b c : OriginMap}
    (h1 : subsetMap a b = true) (h2 : subsetMap b c = true) :
    subsetMap a c = true := by
  let .intro hl1 ha1 := (subsetMap_iff a b).mp h1
  let .intro hl2 ha2 := (subsetMap_iff b c).mp h2
  refine (subsetMap_iff a c).mpr (And.intro (Eq.trans hl1 hl2) (fun i hi => ?_))
  exact subsetNat_trans (ha1 i hi) (ha2 i (by rw [<- hl1]; exact hi))

theorem initEmptyMap_length (n : Nat) : (initEmptyMap n).length = n := wdReplicate_length n []

theorem initReflMap_length (n : Nat) : (initReflMap n).length = n := by
  rw [initReflMap, wdMap_length, wdRange_length]

theorem getMapSet_initEmptyMap (n i : Nat) : getMapSet (initEmptyMap n) i = [] := by
  cases Nat.lt_or_ge i n with
  | inl hlt => exact wdGetD_wdReplicate n i [] [] hlt
  | inr hge => exact getMapSet_ge_nil _ i (by rw [initEmptyMap_length]; exact hge)

theorem getMapSet_initReflMap (n i : Nat) (hi : i < n) : getMapSet (initReflMap n) i = [i] := by
  exact wdGetD_wdMap_range (fun k => [k]) n i [] hi

theorem addEdgeRaw_length (m : OriginMap) (sub sup : OriginId) :
    (addEdgeRaw m sub sup).length = m.length := wdSet_length m sub _

theorem addEdgeRaw_mono {a b : OriginMap} (h : subsetMap a b = true) (sub sup : OriginId) :
    subsetMap (addEdgeRaw a sub sup) (addEdgeRaw b sub sup) = true := by
  let .intro hLen hAll := (subsetMap_iff a b).mp h
  refine (subsetMap_iff _ _).mpr (And.intro (by rw [addEdgeRaw_length, addEdgeRaw_length, hLen]) (fun i hi => ?_))
  rw [addEdgeRaw_length] at hi
  refine (subsetNat_iff _ _).mpr fun x hx => ?_
  unfold addEdgeRaw getMapSet at hx
  unfold addEdgeRaw getMapSet
  cases hEq : wdEqNat sub i with
  | true =>
    have heq := (wdEqNat_true sub i).mp hEq
    subst heq
    rw [wdGetD_wdSet_eq a sub _ [] hi] at hx
    rw [wdGetD_wdSet_eq b sub _ [] (by rw [<- hLen]; exact hi)]
    cases (memNat_insertNat _ _ _).mp hx with
    | inl hxs => exact (memNat_insertNat _ _ _).mpr (Or.inl hxs)
    | inr hm => exact (memNat_insertNat _ _ _).mpr (Or.inr ((subsetNat_iff _ _).mp (hAll sub hi) x hm))
  | false =>
    have hne : Not (sub = i) := fun h0 => by rw [h0, wdEqNat_refl] at hEq; cases hEq
    rw [wdGetD_wdSet_ne a sub i _ [] hne] at hx
    rw [wdGetD_wdSet_ne b sub i _ [] hne]
    exact (subsetNat_iff _ _).mp (hAll i hi) x hx

theorem addEdgeRaw_supset (m : OriginMap) (sub sup : OriginId) :
    subsetMap m (addEdgeRaw m sub sup) = true := by
  refine (subsetMap_iff _ _).mpr (And.intro (addEdgeRaw_length m sub sup).symm (fun i hi => ?_))
  refine (subsetNat_iff _ _).mpr fun x hx => ?_
  unfold addEdgeRaw getMapSet
  cases hEq : wdEqNat sub i with
  | true =>
    have heq := (wdEqNat_true sub i).mp hEq
    subst heq
    rw [wdGetD_wdSet_eq m sub _ [] hi]
    exact (memNat_insertNat _ _ _).mpr (Or.inr hx)
  | false =>
    have hne : Not (sub = i) := fun h0 => by rw [h0, wdEqNat_refl] at hEq; cases hEq
    rw [wdGetD_wdSet_ne m sub i _ [] hne]
    exact hx

theorem foldl_addEdgeRaw_length (m : OriginMap) (edges : List OutlivesEdge) :
    (wdFoldl (fun acc e => addEdgeRaw acc e.sub e.sup) m edges).length = m.length := by
  induction edges generalizing m with
  | nil => rfl
  | cons e rs ih => rw [wdFoldl, ih, addEdgeRaw_length]

theorem foldl_addEdgeRaw_mono {a b : OriginMap} (h : subsetMap a b = true)
    (edges : List OutlivesEdge) :
    subsetMap (wdFoldl (fun acc e => addEdgeRaw acc e.sub e.sup) a edges)
              (wdFoldl (fun acc e => addEdgeRaw acc e.sub e.sup) b edges) = true := by
  induction edges generalizing a b with
  | nil => exact h
  | cons e rs ih => exact ih (addEdgeRaw_mono h e.sub e.sup)

theorem foldl_addEdgeRaw_supset (m : OriginMap) (edges : List OutlivesEdge) :
    subsetMap m (wdFoldl (fun acc e => addEdgeRaw acc e.sub e.sup) m edges) = true := by
  induction edges generalizing m with
  | nil => exact (subsetMap_iff m m).mpr (And.intro rfl (fun _ _ => subsetNat_refl _))
  | cons e rs ih => exact subsetMap_trans (addEdgeRaw_supset m e.sub e.sup) (ih _)

theorem foldl_addEdgeRaw_mem (m : OriginMap) (edges : List OutlivesEdge) (e : OutlivesEdge)
    (he : List.Mem e edges) (hSub : e.sub < m.length) :
    memNat e.sup (getMapSet (wdFoldl (fun acc ed => addEdgeRaw acc ed.sub ed.sup) m edges) e.sub) = true := by
  induction edges generalizing m with
  | nil => cases he
  | cons e0 rs ih =>
    simp only [wdFoldl]
    cases he with
    | head _ =>
      have h1 : memNat e.sup (getMapSet (addEdgeRaw m e.sub e.sup) e.sub) = true := by
        unfold addEdgeRaw getMapSet
        rw [wdGetD_wdSet_eq m e.sub _ [] hSub]
        exact (memNat_insertNat _ _ _).mpr (Or.inl rfl)
      exact subsetMap_get (foldl_addEdgeRaw_supset _ rs) e.sub e.sup h1
    | tail _ ht =>
      exact ih (addEdgeRaw m e0.sub e0.sup) ht (by rw [addEdgeRaw_length]; exact hSub)

theorem foldl_unionNat_mem (f : Nat -> NatSet) (xs : List Nat) (acc : NatSet) (z : Nat) :
    memNat z (wdFoldl (fun a x => unionNat a (f x)) acc xs) = true <->
    memNat z acc = true \/ Exists fun x => List.Mem x xs /\ memNat z (f x) = true := by
  induction xs generalizing acc with
  | nil =>
    simp only [wdFoldl]
    constructor
    . intro h; exact Or.inl h
    . intro h
      cases h with
      | inl h1 => exact h1
      | inr h2 => let .intro _ hm := h2; cases hm.1
  | cons y ys ih =>
    simp only [wdFoldl]
    rw [ih (unionNat acc (f y)), memNat_unionNat]
    constructor
    . intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl ha => exact Or.inl ha
        | inr hfy => exact Or.inr (Exists.intro y (And.intro (List.Mem.head _) hfy))
      | inr h2 =>
        let .intro x hx := h2
        exact Or.inr (Exists.intro x (And.intro (List.Mem.tail _ hx.1) hx.2))
    . intro h
      cases h with
      | inl ha => exact Or.inl (Or.inl ha)
      | inr h2 =>
        let .intro x hx := h2
        cases hx.1 with
        | head _ => exact Or.inl (Or.inr hx.2)
        | tail _ ht => exact Or.inr (Exists.intro x (And.intro ht hx.2))

theorem closeReachStep_length (m : OriginMap) : (closeReachStep m).length = m.length := by
  rw [closeReachStep, wdMap_length, wdRange_length]

theorem closeReachStep_mem (m : OriginMap) (i z : Nat) (hi : i < m.length) :
    memNat z (getMapSet (closeReachStep m) i) = true <->
    memNat z (getMapSet m i) = true \/
    Exists fun mid => memNat mid (getMapSet m i) = true /\ memNat z (getMapSet m mid) = true := by
  change memNat z (wdGetD (wdMap (fun j => wdFoldl (fun acc mid => unionNat acc (getMapSet m mid)) (getMapSet m j) (getMapSet m j)) (wdRange 0 m.length)) i []) = true <-> _
  rw [wdGetD_wdMap_range _ m.length i [] hi]
  rw [foldl_unionNat_mem (fun mid => getMapSet m mid) (getMapSet m i) (getMapSet m i) z]
  constructor
  . intro h
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      let .intro mid hm := h2
      exact Or.inr (Exists.intro mid (And.intro ((memNat_iff mid _).mpr hm.1) hm.2))
  . intro h
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      let .intro mid hm := h2
      exact Or.inr (Exists.intro mid (And.intro ((memNat_iff mid _).mp hm.1) hm.2))

theorem closeReachStep_supset (m : OriginMap) : subsetMap m (closeReachStep m) = true := by
  refine (subsetMap_iff _ _).mpr (And.intro (closeReachStep_length m).symm (fun i hi => ?_))
  refine (subsetNat_iff _ _).mpr fun z hz => ?_
  exact (closeReachStep_mem m i z hi).mpr (Or.inl hz)

theorem closeReachStep_mono {a b : OriginMap} (h : subsetMap a b = true) :
    subsetMap (closeReachStep a) (closeReachStep b) = true := by
  let .intro hLen _ := (subsetMap_iff a b).mp h
  refine (subsetMap_iff _ _).mpr (And.intro (by rw [closeReachStep_length, closeReachStep_length, hLen]) (fun i hi => ?_))
  rw [closeReachStep_length] at hi
  refine (subsetNat_iff _ _).mpr fun z hz => ?_
  rw [closeReachStep_mem b i z (by rw [<- hLen]; exact hi)]
  cases (closeReachStep_mem a i z hi).mp hz with
  | inl h1 => exact Or.inl (subsetMap_get h i z h1)
  | inr h2 =>
    let .intro mid hm := h2
    exact Or.inr (Exists.intro mid (And.intro (subsetMap_get h i mid hm.1) (subsetMap_get h mid z hm.2)))

theorem closeReachAux_length (f : Nat) (m : OriginMap) : (closeReachAux f m).length = m.length := by
  induction f generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [closeReachAux]
    cases eqMap m (closeReachStep m)
    . rw [ih, closeReachStep_length]
    . rfl

theorem closeReachAux_supset (f : Nat) (m : OriginMap) : subsetMap m (closeReachAux f m) = true := by
  induction f generalizing m with
  | zero => exact (subsetMap_iff m m).mpr (And.intro rfl (fun _ _ => subsetNat_refl _))
  | succ k ih =>
    simp only [closeReachAux]
    cases eqMap m (closeReachStep m)
    . exact subsetMap_trans (closeReachStep_supset m) (ih (closeReachStep m))
    . exact (subsetMap_iff m m).mpr (And.intro rfl (fun _ _ => subsetNat_refl _))

theorem closeReachAux_fixed_sub (f : Nat) {a b : OriginMap}
    (hSub : subsetMap a b = true) (hFix : subsetMap (closeReachStep b) b = true) :
    subsetMap (closeReachAux f a) b = true := by
  induction f generalizing a with
  | zero => exact hSub
  | succ k ih =>
    simp only [closeReachAux]
    cases eqMap a (closeReachStep a)
    . exact ih (subsetMap_trans (closeReachStep_mono hSub) hFix)
    . exact hSub

theorem closeReachAux_mono (f : Nat) {a b : OriginMap} (h : subsetMap a b = true) :
    subsetMap (closeReachAux f a) (closeReachAux f b) = true := by
  induction f generalizing a b with
  | zero => exact h
  | succ k ih =>
    simp only [closeReachAux]
    cases hb : eqMap b (closeReachStep b) with
    | true =>
      let .intro _ hFix := (wdAnd_true _ _).mp hb
      cases eqMap a (closeReachStep a)
      . exact closeReachAux_fixed_sub k (subsetMap_trans (closeReachStep_mono h) hFix) hFix
      . exact h
    | false =>
      cases eqMap a (closeReachStep a) with
      | true =>
        exact subsetMap_trans (subsetMap_trans h (closeReachStep_supset b)) (closeReachAux_supset k _)
      | false =>
        exact ih (closeReachStep_mono h)

theorem propagateLoansAlongReach_length (loans reach : OriginMap) :
    (propagateLoansAlongReach loans reach).length = reach.length := by
  rw [propagateLoansAlongReach, wdMap_length, wdRange_length]

theorem propagateLoansAlongReach_mem (loans reach : OriginMap) (y lid : Nat)
    (hy : y < reach.length) :
    memNat lid (getMapSet (propagateLoansAlongReach loans reach) y) = true <->
    memNat lid (getMapSet loans y) = true \/
    Exists fun x => x < reach.length /\
      memNat y (getMapSet reach x) = true /\ memNat lid (getMapSet loans x) = true := by
  change memNat lid (wdGetD (wdMap (fun y0 => wdFoldl (fun acc x =>
    match memNat y0 (getMapSet reach x) with
    | true => unionNat acc (getMapSet loans x)
    | false => acc) (getMapSet loans y0) (wdRange 0 reach.length)) (wdRange 0 reach.length)) y []) = true <-> _
  rw [wdGetD_wdMap_range _ reach.length y [] hy]
  have hAux : forall xs acc,
      memNat lid (wdFoldl (fun a x => match memNat y (getMapSet reach x) with
        | true => unionNat a (getMapSet loans x)
        | false => a) acc xs) = true <->
      memNat lid acc = true \/
      Exists fun x => List.Mem x xs /\ memNat y (getMapSet reach x) = true /\
        memNat lid (getMapSet loans x) = true := by
    intro xs
    induction xs with
    | nil =>
      intro acc; simp only [wdFoldl]
      constructor
      . intro h; exact Or.inl h
      . intro h
        cases h with
        | inl h1 => exact h1
        | inr h2 => let .intro _ hm := h2; cases hm.1
    | cons x0 r ih =>
      intro acc
      simp only [wdFoldl]
      cases hmx : memNat y (getMapSet reach x0) with
      | true =>
        rw [ih (unionNat acc (getMapSet loans x0)), memNat_unionNat]
        constructor
        . intro h
          cases h with
          | inl h1 =>
            cases h1 with
            | inl ha => exact Or.inl ha
            | inr hl => exact Or.inr (Exists.intro x0 (And.intro (List.Mem.head _) (And.intro hmx hl)))
          | inr h2 =>
            let .intro x hx := h2
            exact Or.inr (Exists.intro x (And.intro (List.Mem.tail _ hx.1) hx.2))
        . intro h
          cases h with
          | inl ha => exact Or.inl (Or.inl ha)
          | inr h2 =>
            let .intro x hx := h2
            cases hx.1 with
            | head _ => exact Or.inl (Or.inr hx.2.2)
            | tail _ ht => exact Or.inr (Exists.intro x (And.intro ht hx.2))
      | false =>
        rw [ih acc]
        constructor
        . intro h
          cases h with
          | inl ha => exact Or.inl ha
          | inr h2 =>
            let .intro x hx := h2
            exact Or.inr (Exists.intro x (And.intro (List.Mem.tail _ hx.1) hx.2))
        . intro h
          cases h with
          | inl ha => exact Or.inl ha
          | inr h2 =>
            let .intro x hx := h2
            cases hx.1 with
            | head _ => rw [hmx] at hx; cases hx.2.1
            | tail _ ht => exact Or.inr (Exists.intro x (And.intro ht hx.2))
  rw [hAux (wdRange 0 reach.length) (getMapSet loans y)]
  constructor
  . intro h
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      let .intro x hx := h2
      let .intro _ hlt := (wdRange_mem 0 reach.length x).mp hx.1
      rw [Nat.zero_add] at hlt
      exact Or.inr (Exists.intro x (And.intro hlt hx.2))
  . intro h
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      let .intro x hx := h2
      exact Or.inr (Exists.intro x (And.intro
        ((wdRange_mem 0 reach.length x).mpr (And.intro (Nat.zero_le _) (by rw [Nat.zero_add]; exact hx.1))) hx.2))

theorem propagateLoansAlongReach_supset (loans reach : OriginMap)
    (hLen : loans.length = reach.length) :
    subsetMap loans (propagateLoansAlongReach loans reach) = true := by
  refine (subsetMap_iff _ _).mpr (And.intro (by rw [propagateLoansAlongReach_length, hLen]) (fun i hi => ?_))
  refine (subsetNat_iff _ _).mpr fun lid h => ?_
  exact (propagateLoansAlongReach_mem loans reach i lid (by rw [<- hLen]; exact hi)).mpr (Or.inl h)

theorem propagateLoansAlongReach_mono {l1 l2 r1 r2 : OriginMap}
    (hl : subsetMap l1 l2 = true) (hr : subsetMap r1 r2 = true) :
    subsetMap (propagateLoansAlongReach l1 r1) (propagateLoansAlongReach l2 r2) = true := by
  let .intro hrLen _ := (subsetMap_iff r1 r2).mp hr
  refine (subsetMap_iff _ _).mpr
    (And.intro (by rw [propagateLoansAlongReach_length, propagateLoansAlongReach_length, hrLen]) (fun i hi => ?_))
  rw [propagateLoansAlongReach_length] at hi
  refine (subsetNat_iff _ _).mpr fun lid h => ?_
  rw [propagateLoansAlongReach_mem l2 r2 i lid (by rw [<- hrLen]; exact hi)]
  cases (propagateLoansAlongReach_mem l1 r1 i lid hi).mp h with
  | inl h1 => exact Or.inl (subsetMap_get hl i lid h1)
  | inr h2 =>
    let .intro x hx := h2
    exact Or.inr (Exists.intro x (And.intro (by rw [<- hrLen]; exact hx.1)
      (And.intro (subsetMap_get hr x i hx.2.1) (subsetMap_get hl x lid hx.2.2))))

theorem propagateEdges_subsetMap (cfg : CfgProg) (st : CfgState) (abs : AbsState)
    (edges : List OutlivesEdge)
    (hl : subsetMap st.originLoans abs.originLoans = true)
    (hr : subsetMap st.originReach abs.originReach = true) :
    subsetMap (propagateConcreteEdges cfg st edges).originLoans
              (propagateEdgesAbs cfg abs edges).originLoans = true /\
    subsetMap (propagateConcreteEdges cfg st edges).originReach
              (propagateEdgesAbs cfg abs edges).originReach = true := by
  have hr1 := foldl_addEdgeRaw_mono hr edges
  have hr2 := closeReachAux_mono (cfg.origins.length + 1) hr1
  have hl2 := propagateLoansAlongReach_mono hl hr2
  exact And.intro hl2 hr2

theorem propagateEdgesAbs_supset (cfg : CfgProg) (abs : AbsState) (edges : List OutlivesEdge)
    (hLenL : abs.originLoans.length = abs.originReach.length) :
    subsetMap abs.originLoans (propagateEdgesAbs cfg abs edges).originLoans = true /\
    subsetMap abs.originReach (propagateEdgesAbs cfg abs edges).originReach = true := by
  have hr1 := foldl_addEdgeRaw_supset abs.originReach edges
  have hr2 := subsetMap_trans hr1 (closeReachAux_supset (cfg.origins.length + 1) _)
  have hLenR : (closeReach cfg.origins.length (wdFoldl (fun m e => addEdgeRaw m e.sub e.sup) abs.originReach edges)).length = abs.originReach.length := by
    rw [closeReach, closeReachAux_length, foldl_addEdgeRaw_length]
  have hl2 := propagateLoansAlongReach_supset abs.originLoans _ (by rw [hLenR, hLenL])
  exact And.intro hl2 hr2

end MiniRustTy.WallD
