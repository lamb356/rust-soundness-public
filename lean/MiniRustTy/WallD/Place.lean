/-
  MiniRustTy.WallD.Place
  Wall D place projections, overlap relation (`placeOverlaps`), `indexReads`,
  `derefPrefixes`, `isPrefix`, `isStrictPrefix`, `hasDynamicIndex`, concrete
  place/address evaluation, and mechanized proofs of:
  - `placeOverlaps_refl`
  - `placeOverlaps_symm`
  - `wall_d_place_overlap_sound` (covering `Index x ConstantIndex x Subslice`)
  - `concretePlaceOverlaps_sound`, `indexReads_sound`, `derefPrefixes_sound`.
  Pure core Lean v4.34.0 (zero Mathlib, pure ASCII, LF-only, 0 sorry).
-/
import MiniRustTy.WallD.Cfg

namespace MiniRustTy.WallD

/- Computable projection and place operations (strictly `[]` axioms) -/

def projElemEq : ProjElem -> ProjElem -> Bool
  | .field i, .field j => wdEqNat i j
  | .deref, .deref => true
  | .index a, .index b => wdEqNat a b
  | .constIndex a, .constIndex b => wdEqNat a b
  | .subslice lo1 hi1, .subslice lo2 hi2 => wdAnd (wdEqNat lo1 lo2) (wdEqNat hi1 hi2)
  | .field _, .deref => false
  | .field _, .index _ => false
  | .field _, .constIndex _ => false
  | .field _, .subslice _ _ => false
  | .deref, .field _ => false
  | .deref, .index _ => false
  | .deref, .constIndex _ => false
  | .deref, .subslice _ _ => false
  | .index _, .field _ => false
  | .index _, .deref => false
  | .index _, .constIndex _ => false
  | .index _, .subslice _ _ => false
  | .constIndex _, .field _ => false
  | .constIndex _, .deref => false
  | .constIndex _, .index _ => false
  | .constIndex _, .subslice _ _ => false
  | .subslice _ _, .field _ => false
  | .subslice _ _, .deref => false
  | .subslice _ _, .index _ => false
  | .subslice _ _, .constIndex _ => false

def projElemTag : ProjElem -> Nat
  | .field _ => 0
  | .deref => 1
  | .index _ => 2
  | .constIndex _ => 3
  | .subslice _ _ => 4

def projElemLt (e1 e2 : ProjElem) : Bool :=
  let t1 := projElemTag e1
  let t2 := projElemTag e2
  match wdLtNat t1 t2 with
  | true => true
  | false =>
    match wdLtNat t2 t1 with
    | true => false
    | false =>
      match e1, e2 with
      | .field i, .field j => wdLtNat i j
      | .deref, .deref => false
      | .index a, .index b => wdLtNat a b
      | .constIndex a, .constIndex b => wdLtNat a b
      | .subslice lo1 hi1, .subslice lo2 hi2 =>
        match wdLtNat lo1 lo2 with
        | true => true
        | false =>
          match wdEqNat lo1 lo2 with
          | true => wdLtNat hi1 hi2
          | false => false
      | .field _, .deref | .field _, .index _ | .field _, .constIndex _ | .field _, .subslice _ _
      | .deref, .field _ | .deref, .index _ | .deref, .constIndex _ | .deref, .subslice _ _
      | .index _, .field _ | .index _, .deref | .index _, .constIndex _ | .index _, .subslice _ _
      | .constIndex _, .field _ | .constIndex _, .deref | .constIndex _, .index _ | .constIndex _, .subslice _ _
      | .subslice _ _, .field _ | .subslice _ _, .deref | .subslice _ _, .index _ | .subslice _ _, .constIndex _ =>
        false

def projsLt : List ProjElem -> List ProjElem -> Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | e1 :: r1, e2 :: r2 =>
    match projElemLt e1 e2 with
    | true => true
    | false =>
      match projElemEq e1 e2 with
      | true => projsLt r1 r2
      | false => false

def placeLt (p1 p2 : Place) : Bool :=
  match wdLtNat p1.localId p2.localId with
  | true => true
  | false =>
    match wdEqNat p1.localId p2.localId with
    | true => projsLt p1.projs p2.projs
    | false => false

def projsPrefix : List ProjElem -> List ProjElem -> Bool
  | [], _ => true
  | _ :: _, [] => false
  | e1 :: r1, e2 :: r2 => wdAnd (projElemEq e1 e2) (projsPrefix r1 r2)

def isPrefix (p1 p2 : Place) : Bool :=
  wdAnd (wdEqNat p1.localId p2.localId) (projsPrefix p1.projs p2.projs)

def isStrictPrefix (p1 p2 : Place) : Bool :=
  wdAnd (isPrefix p1 p2) (wdLtNat p1.projs.length p2.projs.length)

def placeEq (p1 p2 : Place) : Bool :=
  wdAnd (isPrefix p1 p2) (wdEqNat p1.projs.length p2.projs.length)

def projElemOverlaps : ProjElem -> ProjElem -> Bool
  | .field i, .field j => wdEqNat i j
  | .deref, .deref => true
  | .constIndex k1, .constIndex k2 => wdEqNat k1 k2
  | .index _, .index _ => true
  | .index _, .constIndex _ => true
  | .constIndex _, .index _ => true
  | .index _, .subslice _ _ => true
  | .subslice _ _, .index _ => true
  | .constIndex k, .subslice lo hi => wdAnd (wdLeNat lo k) (wdLtNat k hi)
  | .subslice lo hi, .constIndex k => wdAnd (wdLeNat lo k) (wdLtNat k hi)
  | .subslice lo1 hi1, .subslice lo2 hi2 =>
    wdOr (wdAnd (wdEqNat lo1 lo2) (wdEqNat hi1 hi2))
         (wdAnd (wdLtNat lo1 hi2) (wdLtNat lo2 hi1))
  | .field _, .deref => true
  | .field _, .index _ => true
  | .field _, .constIndex _ => true
  | .field _, .subslice _ _ => true
  | .deref, .field _ => true
  | .deref, .index _ => true
  | .deref, .constIndex _ => true
  | .deref, .subslice _ _ => true
  | .index _, .field _ => true
  | .index _, .deref => true
  | .constIndex _, .field _ => true
  | .constIndex _, .deref => true
  | .subslice _ _, .field _ => true
  | .subslice _ _, .deref => true

def projsOverlap : List ProjElem -> List ProjElem -> Bool
  | [], _ => true
  | _ :: _, [] => true
  | e1 :: r1, e2 :: r2 =>
    match projElemOverlaps e1 e2 with
    | true => projsOverlap r1 r2
    | false => false

def placeOverlaps (p1 p2 : Place) : Bool :=
  match wdEqNat p1.localId p2.localId with
  | false => false
  | true => projsOverlap p1.projs p2.projs

def indexReadsProjs : List ProjElem -> List LocalId
  | [] => []
  | .field _ :: r => indexReadsProjs r
  | .deref :: r => indexReadsProjs r
  | .index idxLoc :: r => idxLoc :: indexReadsProjs r
  | .constIndex _ :: r => indexReadsProjs r
  | .subslice _ _ :: r => indexReadsProjs r

def indexReads (p : Place) : List LocalId :=
  indexReadsProjs p.projs

def derefPrefixesAux (loc : LocalId) (pfx : List ProjElem) : List ProjElem -> List Place
  | [] => []
  | .deref :: r =>
    Place.mk loc pfx :: derefPrefixesAux loc (wdAppend pfx [.deref]) r
  | .field i :: r => derefPrefixesAux loc (wdAppend pfx [.field i]) r
  | .index l :: r => derefPrefixesAux loc (wdAppend pfx [.index l]) r
  | .constIndex k :: r => derefPrefixesAux loc (wdAppend pfx [.constIndex k]) r
  | .subslice lo hi :: r => derefPrefixesAux loc (wdAppend pfx [.subslice lo hi]) r

def derefPrefixes (p : Place) : List Place :=
  derefPrefixesAux p.localId [] p.projs

def hasDynamicIndex (p : Place) : Bool :=
  match indexReads p with
  | [] => false
  | _ :: _ => true

/- Concrete addresses and evaluated places -/
inductive ConcreteProj where
  | cField (idx : Nat)
  | cDeref
  | cIndex (k : Nat)
  deriving Repr

structure ConcreteAddr where
  localId : LocalId
  projs   : List ConcreteProj
  deriving Repr

inductive ConcreteElem where
  | cField (idx : Nat)
  | cDeref
  | cIndex (k : Nat)
  | cSubslice (lo : Nat) (hi : Nat)
  deriving Repr

structure ConcretePlace where
  localId : LocalId
  projs   : List ConcreteElem
  deriving Repr

def evalProjElem (env : LocalId -> Nat) : ProjElem -> ConcreteElem
  | .field i => .cField i
  | .deref => .cDeref
  | .index idxLoc => .cIndex (env idxLoc)
  | .constIndex k => .cIndex k
  | .subslice lo hi => .cSubslice lo hi

def evalPlace (env : LocalId -> Nat) (p : Place) : ConcretePlace :=
  { localId := p.localId, projs := wdMap (evalProjElem env) p.projs }

def concreteElemEq : ConcreteElem -> ConcreteElem -> Bool
  | .cField i, .cField j => wdEqNat i j
  | .cDeref, .cDeref => true
  | .cIndex k1, .cIndex k2 => wdEqNat k1 k2
  | .cSubslice lo1 hi1, .cSubslice lo2 hi2 => wdAnd (wdEqNat lo1 lo2) (wdEqNat hi1 hi2)
  | .cField _, .cDeref => false
  | .cField _, .cIndex _ => false
  | .cField _, .cSubslice _ _ => false
  | .cDeref, .cField _ => false
  | .cDeref, .cIndex _ => false
  | .cDeref, .cSubslice _ _ => false
  | .cIndex _, .cField _ => false
  | .cIndex _, .cDeref => false
  | .cIndex _, .cSubslice _ _ => false
  | .cSubslice _ _, .cField _ => false
  | .cSubslice _ _, .cDeref => false
  | .cSubslice _ _, .cIndex _ => false

def concreteElemOverlaps : ConcreteElem -> ConcreteElem -> Bool
  | .cField i, .cField j => wdEqNat i j
  | .cDeref, .cDeref => true
  | .cIndex k1, .cIndex k2 => wdEqNat k1 k2
  | .cIndex k, .cSubslice lo hi => wdAnd (wdLeNat lo k) (wdLtNat k hi)
  | .cSubslice lo hi, .cIndex k => wdAnd (wdLeNat lo k) (wdLtNat k hi)
  | .cSubslice lo1 hi1, .cSubslice lo2 hi2 =>
    wdOr (wdAnd (wdEqNat lo1 lo2) (wdEqNat hi1 hi2))
         (wdAnd (wdLtNat lo1 hi2) (wdLtNat lo2 hi1))
  | .cField _, .cDeref => true
  | .cField _, .cIndex _ => true
  | .cField _, .cSubslice _ _ => true
  | .cDeref, .cField _ => true
  | .cDeref, .cIndex _ => true
  | .cDeref, .cSubslice _ _ => true
  | .cIndex _, .cField _ => true
  | .cIndex _, .cDeref => true
  | .cSubslice _ _, .cField _ => true
  | .cSubslice _ _, .cDeref => true

def concreteProjsOverlap : List ConcreteElem -> List ConcreteElem -> Bool
  | [], _ => true
  | _ :: _, [] => true
  | e1 :: r1, e2 :: r2 =>
    match concreteElemOverlaps e1 e2 with
    | true => concreteProjsOverlap r1 r2
    | false => false

def concretePlaceOverlaps (p1 p2 : ConcretePlace) : Bool :=
  match wdEqNat p1.localId p2.localId with
  | false => false
  | true => concreteProjsOverlap p1.projs p2.projs

def concreteProjsPrefix : List ConcreteElem -> List ConcreteElem -> Bool
  | [], _ => true
  | _ :: _, [] => false
  | e1 :: r1, e2 :: r2 => wdAnd (concreteElemEq e1 e2) (concreteProjsPrefix r1 r2)

def concreteIsPrefix (p1 p2 : ConcretePlace) : Bool :=
  wdAnd (wdEqNat p1.localId p2.localId) (concreteProjsPrefix p1.projs p2.projs)

def concreteIsStrictPrefix (p1 p2 : ConcretePlace) : Bool :=
  wdAnd (concreteIsPrefix p1 p2) (wdLtNat p1.projs.length p2.projs.length)

/- Concrete address matching relation (`MatchesConcrete`) -/
inductive ProjElemMatches (env : LocalId -> Nat) : ProjElem -> ConcreteProj -> Prop where
  | mField (i : Nat) : ProjElemMatches env (.field i) (.cField i)
  | mDeref : ProjElemMatches env .deref .cDeref
  | mIndex (idxLoc : LocalId) : ProjElemMatches env (.index idxLoc) (.cIndex (env idxLoc))
  | mConstIndex (k : Nat) : ProjElemMatches env (.constIndex k) (.cIndex k)
  | mSubslice (lo hi k : Nat) (hLo : lo <= k) (hHi : k < hi) :
      ProjElemMatches env (.subslice lo hi) (.cIndex k)

inductive ProjsMatch (env : LocalId -> Nat) : List ProjElem -> List ConcreteProj -> Prop where
  | nil (cs : List ConcreteProj) : ProjsMatch env [] cs
  | cons {e : ProjElem} {es : List ProjElem} {c : ConcreteProj} {cs : List ConcreteProj}
      (he : ProjElemMatches env e c) (hr : ProjsMatch env es cs) :
      ProjsMatch env (e :: es) (c :: cs)

def MatchesConcrete (env : LocalId -> Nat) (p : Place) (addr : ConcreteAddr) : Prop :=
  p.localId = addr.localId /\ ProjsMatch env p.projs addr.projs

/- Basic helper lemmas for Bool/Nat/List primitives -/
theorem wdAnd_true (a b : Bool) : wdAnd a b = true <-> a = true /\ b = true := by
  cases a <;> cases b <;> simp [wdAnd]

theorem wdOr_true (a b : Bool) : wdOr a b = true <-> a = true \/ b = true := by
  cases a <;> cases b <;> simp [wdOr]

theorem wdNot_true (a : Bool) : wdNot a = true <-> a = false := by
  cases a <;> simp [wdNot]

theorem wdEqNat_true (a b : Nat) : wdEqNat a b = true <-> a = b :=
  Iff.of_eq (@Nat.beq_eq a b)

theorem wdEqNat_refl (a : Nat) : wdEqNat a a = true := by
  exact (wdEqNat_true a a).mpr rfl

theorem wdEqNat_symm (a b : Nat) : wdEqNat a b = wdEqNat b a := by
  cases h : wdEqNat a b with
  | true =>
    have hab : a = b := (wdEqNat_true a b).mp h
    rw [hab, wdEqNat_refl]
  | false =>
    cases h2 : wdEqNat b a with
    | false => rfl
    | true =>
      have hba : b = a := (wdEqNat_true b a).mp h2
      rw [hba, wdEqNat_refl] at h
      cases h

theorem wdLeNat_true (a b : Nat) : wdLeNat a b = true <-> a <= b :=
  Iff.of_eq (@Nat.ble_eq a b)

theorem wdLtNat_true (a b : Nat) : wdLtNat a b = true <-> a < b :=
  Iff.of_eq (@Nat.blt_eq a b)

theorem wdAppend_eq (xs ys : List a) : wdAppend xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x r ih => simp [wdAppend, ih]

theorem wdMap_length (f : a -> b) (xs : List a) : (wdMap f xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ r ih => simp [wdMap, ih]

/- Place overlap reflexivity, symmetry, and concrete address soundness -/
theorem projElemEq_true (e1 e2 : ProjElem) : projElemEq e1 e2 = true -> e1 = e2 := by
  cases e1 <;> cases e2 <;> intro h <;> simp [projElemEq] at h
  . rw [(wdEqNat_true _ _).mp h]
  . rfl
  . rw [(wdEqNat_true _ _).mp h]
  . rw [(wdEqNat_true _ _).mp h]
  . let .intro h1 h2 := (wdAnd_true _ _).mp h
    rw [(wdEqNat_true _ _).mp h1, (wdEqNat_true _ _).mp h2]

theorem projElemEq_refl (e : ProjElem) : projElemEq e e = true := by
  cases e <;> simp [projElemEq, wdEqNat_refl, wdAnd]

theorem projElemOverlaps_refl (e : ProjElem) : projElemOverlaps e e = true := by
  cases e <;> simp [projElemOverlaps, wdEqNat_refl, wdAnd, wdOr]

theorem projElemOverlaps_symm (e1 e2 : ProjElem) :
    projElemOverlaps e1 e2 = projElemOverlaps e2 e1 := by
  cases e1 with
  | field i =>
    cases e2 <;> simp [projElemOverlaps]
    exact wdEqNat_symm _ _
  | deref => cases e2 <;> rfl
  | index _ => cases e2 <;> rfl
  | constIndex k =>
    cases e2 <;> simp [projElemOverlaps]
    exact wdEqNat_symm _ _
  | subslice lo1 hi1 =>
    cases e2 with
    | subslice lo2 hi2 =>
      simp only [projElemOverlaps]
      rw [wdEqNat_symm lo1 lo2, wdEqNat_symm hi1 hi2]
      cases wdEqNat lo2 lo1 <;> cases wdEqNat hi2 hi1 <;> cases wdLtNat lo1 hi2 <;> cases wdLtNat lo2 hi1 <;> rfl
    | field _ => rfl
    | deref => rfl
    | index _ => rfl
    | constIndex _ => rfl

theorem projsOverlap_refl (ps : List ProjElem) : projsOverlap ps ps = true := by
  induction ps with
  | nil => rfl
  | cons e r ih => simp [projsOverlap, projElemOverlaps_refl, ih]

theorem projsOverlap_symm (p1 p2 : List ProjElem) :
    projsOverlap p1 p2 = projsOverlap p2 p1 := by
  induction p1 generalizing p2 with
  | nil => cases p2 <;> rfl
  | cons e1 r1 ih =>
    cases p2 with
    | nil => rfl
    | cons e2 r2 =>
      simp only [projsOverlap]
      rw [projElemOverlaps_symm e1 e2]
      cases projElemOverlaps e2 e1
      . rfl
      . exact ih r2

theorem placeOverlaps_refl (p : Place) : placeOverlaps p p = true := by
  simp [placeOverlaps, wdEqNat_refl, projsOverlap_refl]

theorem placeOverlaps_symm (p1 p2 : Place) : placeOverlaps p1 p2 = placeOverlaps p2 p1 := by
  simp only [placeOverlaps]
  rw [wdEqNat_symm p1.localId p2.localId]
  cases wdEqNat p2.localId p1.localId
  . rfl
  . exact projsOverlap_symm p1.projs p2.projs

theorem projElemMatches_overlaps {env : LocalId -> Nat} {e1 e2 : ProjElem} {c : ConcreteProj}
    (h1 : ProjElemMatches env e1 c) (h2 : ProjElemMatches env e2 c) :
    projElemOverlaps e1 e2 = true := by
  cases h1 with
  | mField i =>
    cases h2 with
    | mField _ => exact wdEqNat_refl i
  | mDeref =>
    cases h2 with
    | mDeref => rfl
  | mIndex l1 =>
    cases e2 <;> rfl
  | mConstIndex k =>
    cases e2 with
    | field _ => cases h2
    | deref => cases h2
    | index _ => rfl
    | constIndex k2 =>
      cases h2
      exact wdEqNat_refl k
    | subslice lo hi =>
      cases h2 with
      | mSubslice _ _ _ hLo hHi =>
        exact (wdAnd_true _ _).mpr (And.intro ((wdLeNat_true _ _).mpr hLo) ((wdLtNat_true _ _).mpr hHi))
  | mSubslice lo1 hi1 k hLo1 hHi1 =>
    cases e2 with
    | field _ => cases h2
    | deref => cases h2
    | index _ => rfl
    | constIndex k2 =>
      cases h2
      exact (wdAnd_true _ _).mpr (And.intro ((wdLeNat_true _ _).mpr hLo1) ((wdLtNat_true _ _).mpr hHi1))
    | subslice lo2 hi2 =>
      cases h2 with
      | mSubslice _ _ _ hLo2 hHi2 =>
        have h12 : lo1 < hi2 := Nat.lt_of_le_of_lt hLo1 hHi2
        have h21 : lo2 < hi1 := Nat.lt_of_le_of_lt hLo2 hHi1
        exact (wdOr_true _ _).mpr (Or.inr ((wdAnd_true _ _).mpr
          (And.intro ((wdLtNat_true _ _).mpr h12) ((wdLtNat_true _ _).mpr h21))))

theorem projsMatch_overlap {env : LocalId -> Nat} {p1 p2 : List ProjElem} {cs : List ConcreteProj}
    (h1 : ProjsMatch env p1 cs) (h2 : ProjsMatch env p2 cs) :
    projsOverlap p1 p2 = true := by
  induction h1 generalizing p2 with
  | nil _ => rfl
  | cons he1 hr1 ih =>
    cases h2 with
    | nil _ => rfl
    | cons he2 hr2 =>
      simp only [projsOverlap, projElemMatches_overlaps he1 he2]
      exact ih hr2

theorem wall_d_place_overlap_sound (env : LocalId -> Nat) (p1 p2 : Place) (addr : ConcreteAddr)
    (h1 : MatchesConcrete env p1 addr) (h2 : MatchesConcrete env p2 addr) :
    placeOverlaps p1 p2 = true := by
  have hLoc : p1.localId = p2.localId := Eq.trans h1.1 h2.1.symm
  simp only [placeOverlaps, (wdEqNat_true _ _).mpr hLoc]
  exact projsMatch_overlap h1.2 h2.2

/- Concrete evaluated place overlap bridge (even across different runtime envs!) -/
theorem concreteElemOverlaps_sound (env1 env2 : LocalId -> Nat) (e1 e2 : ProjElem)
    (h : concreteElemOverlaps (evalProjElem env1 e1) (evalProjElem env2 e2) = true) :
    projElemOverlaps e1 e2 = true := by
  cases e1 <;> cases e2 <;> simp only [evalProjElem, concreteElemOverlaps] at h <;>
    simp only [projElemOverlaps] <;> try exact h

theorem concreteProjsOverlap_sound (env1 env2 : LocalId -> Nat) (p1 p2 : List ProjElem)
    (h : concreteProjsOverlap (wdMap (evalProjElem env1) p1) (wdMap (evalProjElem env2) p2) = true) :
    projsOverlap p1 p2 = true := by
  induction p1 generalizing p2 with
  | nil => rfl
  | cons e1 r1 ih =>
    cases p2 with
    | nil => rfl
    | cons e2 r2 =>
      simp only [wdMap, concreteProjsOverlap] at h
      cases hc : concreteElemOverlaps (evalProjElem env1 e1) (evalProjElem env2 e2) with
      | false => rw [hc] at h; cases h
      | true =>
        rw [hc] at h
        simp only [projsOverlap, concreteElemOverlaps_sound env1 env2 e1 e2 hc]
        exact ih r2 h

theorem concretePlaceOverlaps_sound (env1 env2 : LocalId -> Nat) (p1 p2 : Place)
    (h : concretePlaceOverlaps (evalPlace env1 p1) (evalPlace env2 p2) = true) :
    placeOverlaps p1 p2 = true := by
  simp only [evalPlace, concretePlaceOverlaps] at h
  simp only [placeOverlaps]
  cases hLoc : wdEqNat p1.localId p2.localId with
  | false => rw [hLoc] at h; cases h
  | true =>
    rw [hLoc] at h
    exact concreteProjsOverlap_sound env1 env2 p1.projs p2.projs h

theorem concreteElemEq_overlaps (e1 e2 : ConcreteElem)
    (h : concreteElemEq e1 e2 = true) : concreteElemOverlaps e2 e1 = true := by
  cases e1 <;> cases e2 <;> simp only [concreteElemEq] at h <;> try cases h
  . simp only [concreteElemOverlaps]; rw [(wdEqNat_true _ _).mp h, wdEqNat_refl]
  . rfl
  . simp only [concreteElemOverlaps]; rw [(wdEqNat_true _ _).mp h, wdEqNat_refl]
  . simp only [concreteElemOverlaps]
    let .intro h1 h2 := (wdAnd_true _ _).mp h
    rw [(wdEqNat_true _ _).mp h1, (wdEqNat_true _ _).mp h2]
    exact (wdOr_true _ _).mpr (Or.inl ((wdAnd_true _ _).mpr (And.intro (wdEqNat_refl _) (wdEqNat_refl _))))

theorem concreteProjsPrefix_overlap (c1 c2 : List ConcreteElem)
    (h : concreteProjsPrefix c1 c2 = true) : concreteProjsOverlap c2 c1 = true := by
  induction c1 generalizing c2 with
  | nil => cases c2 <;> rfl
  | cons e1 r1 ih =>
    cases c2 with
    | nil => cases h
    | cons e2 r2 =>
      let .intro he hr := (wdAnd_true _ _).mp h
      simp only [concreteProjsOverlap, concreteElemEq_overlaps e1 e2 he]
      exact ih r2 hr

theorem concreteIsPrefix_overlap (cp1 cp2 : ConcretePlace)
    (h : concreteIsPrefix cp1 cp2 = true) : concretePlaceOverlaps cp2 cp1 = true := by
  let .intro hLoc hPfx := (wdAnd_true _ _).mp h
  have hLoc' : wdEqNat cp2.localId cp1.localId = true := by
    rw [wdEqNat_symm]; exact hLoc
  simp only [concretePlaceOverlaps, hLoc']
  exact concreteProjsPrefix_overlap cp1.projs cp2.projs hPfx

theorem concreteIsStrictPrefix_sound (env1 env2 : LocalId -> Nat) (p1 p2 : Place)
    (h : concreteIsStrictPrefix (evalPlace env1 p1) (evalPlace env2 p2) = true) :
    placeOverlaps p2 p1 = true := by
  let .intro hPfx _ := (wdAnd_true _ _).mp h
  exact concretePlaceOverlaps_sound env2 env1 p2 p1 (concreteIsPrefix_overlap _ _ hPfx)

/- Prefix & non-dynamic index lemmas -/
theorem projsPrefix_matches {env : LocalId -> Nat} {p1 p2 : List ProjElem} {cs : List ConcreteProj}
    (hPfx : projsPrefix p1 p2 = true) (h2 : ProjsMatch env p2 cs) :
    ProjsMatch env p1 cs := by
  induction p1 generalizing p2 cs with
  | nil => exact ProjsMatch.nil cs
  | cons e1 r1 ih =>
    cases p2 with
    | nil => cases hPfx
    | cons e2 r2 =>
      let .intro he hr := (wdAnd_true _ _).mp hPfx
      have heq := projElemEq_true e1 e2 he
      cases h2 with
      | cons hm2 hmr2 =>
        rw [heq]
        exact ProjsMatch.cons hm2 (ih hr hmr2)

theorem isPrefix_matches (env : LocalId -> Nat) (p1 p2 : Place) (addr : ConcreteAddr)
    (hPfx : isPrefix p1 p2 = true) (h2 : MatchesConcrete env p2 addr) :
    MatchesConcrete env p1 addr := by
  let .intro hLoc hP := (wdAnd_true _ _).mp hPfx
  exact And.intro (Eq.trans ((wdEqNat_true _ _).mp hLoc) h2.1) (projsPrefix_matches hP h2.2)

theorem projsPrefix_overlaps (p1 p2 : List ProjElem)
    (h : projsPrefix p1 p2 = true) : projsOverlap p1 p2 = true := by
  induction p1 generalizing p2 with
  | nil => rfl
  | cons e1 r1 ih =>
    cases p2 with
    | nil => cases h
    | cons e2 r2 =>
      let .intro he hr := (wdAnd_true _ _).mp h
      rw [projElemEq_true e1 e2 he]
      simp only [projsOverlap, projElemOverlaps_refl]
      exact ih r2 hr

theorem isPrefix_overlaps (p1 p2 : Place) (h : isPrefix p1 p2 = true) :
    placeOverlaps p1 p2 = true := by
  let .intro hLoc hP := (wdAnd_true _ _).mp h
  simp only [placeOverlaps, hLoc]
  exact projsPrefix_overlaps p1.projs p2.projs hP

theorem concreteElemEq_refl (e : ConcreteElem) : concreteElemEq e e = true := by
  cases e <;> simp [concreteElemEq, wdEqNat_refl, wdAnd]

theorem projsPrefix_concrete_noDyn (env1 env2 : LocalId -> Nat) (p u : List ProjElem)
    (hNoDyn : indexReadsProjs p = []) (hPfx : projsPrefix p u = true) :
    concreteProjsPrefix (wdMap (evalProjElem env1) p) (wdMap (evalProjElem env2) u) = true := by
  induction p generalizing u with
  | nil => rfl
  | cons e1 r1 ih =>
    cases u with
    | nil => cases hPfx
    | cons e2 r2 =>
      let .intro he hr := (wdAnd_true _ _).mp hPfx
      have heq := projElemEq_true e1 e2 he
      rw [heq] at hNoDyn
      rw [heq]
      cases e2 with
      | index _ => simp [indexReadsProjs] at hNoDyn
      | field i =>
        simp [wdMap, evalProjElem, concreteProjsPrefix, concreteElemEq, wdEqNat_refl, wdAnd]
        exact ih r2 hNoDyn hr
      | deref =>
        simp [wdMap, evalProjElem, concreteProjsPrefix, concreteElemEq, wdAnd]
        exact ih r2 hNoDyn hr
      | constIndex k =>
        simp [wdMap, evalProjElem, concreteProjsPrefix, concreteElemEq, wdEqNat_refl, wdAnd]
        exact ih r2 hNoDyn hr
      | subslice lo hi =>
        simp [wdMap, evalProjElem, concreteProjsPrefix, concreteElemEq, wdEqNat_refl, wdAnd]
        exact ih r2 hNoDyn hr

theorem concreteIsPrefix_of_isPrefix_noDyn (env1 env2 : LocalId -> Nat) (p u : Place)
    (hNoDyn : hasDynamicIndex p = false) (hPfx : isPrefix p u = true) :
    concreteIsPrefix (evalPlace env1 p) (evalPlace env2 u) = true := by
  have hEmpty : indexReadsProjs p.projs = [] := by
    unfold hasDynamicIndex indexReads at hNoDyn
    cases h : indexReadsProjs p.projs with
    | nil => rfl
    | cons _ _ => rw [h] at hNoDyn; cases hNoDyn
  let .intro hLoc hP := (wdAnd_true _ _).mp hPfx
  exact (wdAnd_true _ _).mpr (And.intro hLoc (projsPrefix_concrete_noDyn env1 env2 p.projs u.projs hEmpty hP))

/- Soundness helpers for `indexReads` and `derefPrefixes` -/
theorem indexReadsProjs_sound (ps : List ProjElem) (idxLoc : LocalId)
    (h : List.Mem (.index idxLoc) ps) : List.Mem idxLoc (indexReadsProjs ps) := by
  induction ps with
  | nil => cases h
  | cons e r ih =>
    cases h with
    | head _ => exact List.Mem.head _
    | tail _ hMem =>
      cases e with
      | index _ => exact List.Mem.tail _ (ih hMem)
      | field _ => exact ih hMem
      | deref => exact ih hMem
      | constIndex _ => exact ih hMem
      | subslice _ _ => exact ih hMem

theorem indexReads_sound (p : Place) (idxLoc : LocalId)
    (h : List.Mem (.index idxLoc) p.projs) : List.Mem idxLoc (indexReads p) :=
  indexReadsProjs_sound p.projs idxLoc h

theorem derefPrefixesAux_sound (loc : LocalId) (acc pre suf : List ProjElem) :
    List.Mem (Place.mk loc (acc ++ pre)) (derefPrefixesAux loc acc (pre ++ (.deref :: suf))) := by
  induction pre generalizing acc with
  | nil =>
    simp [derefPrefixesAux]
    exact List.Mem.head _
  | cons e r ih =>
    have hEq : (acc ++ [e]) ++ r = acc ++ (e :: r) := by simp [List.append_assoc]
    cases e with
    | deref =>
      simp only [List.cons_append, derefPrefixesAux, wdAppend_eq]
      have hSub := ih (acc ++ [.deref])
      rw [hEq] at hSub
      exact List.Mem.tail _ hSub
    | field i =>
      simp only [List.cons_append, derefPrefixesAux, wdAppend_eq]
      have hSub := ih (acc ++ [.field i])
      rw [hEq] at hSub
      exact hSub
    | index l =>
      simp only [List.cons_append, derefPrefixesAux, wdAppend_eq]
      have hSub := ih (acc ++ [.index l])
      rw [hEq] at hSub
      exact hSub
    | constIndex k =>
      simp only [List.cons_append, derefPrefixesAux, wdAppend_eq]
      have hSub := ih (acc ++ [.constIndex k])
      rw [hEq] at hSub
      exact hSub
    | subslice lo hi =>
      simp only [List.cons_append, derefPrefixesAux, wdAppend_eq]
      have hSub := ih (acc ++ [.subslice lo hi])
      rw [hEq] at hSub
      exact hSub

theorem derefPrefixes_sound (loc : LocalId) (pre suf : List ProjElem) :
    List.Mem (Place.mk loc pre) (derefPrefixes (Place.mk loc (pre ++ (.deref :: suf)))) := by
  exact derefPrefixesAux_sound loc [] pre suf

theorem projsPrefix_append_left (xs ys : List ProjElem) : projsPrefix xs (xs ++ ys) = true := by
  induction xs with
  | nil => rfl
  | cons e r ih => exact (wdAnd_true _ _).mpr (And.intro (projElemEq_refl e) ih)

theorem derefPrefixesAux_strictPrefix (loc : LocalId) (acc rest : List ProjElem) (q : Place)
    (h : List.Mem q (derefPrefixesAux loc acc rest)) :
    isStrictPrefix q (Place.mk loc (acc ++ rest)) = true := by
  induction rest generalizing acc with
  | nil => cases h
  | cons e r ih =>
    have hEq : (acc ++ [e]) ++ r = acc ++ (e :: r) := by simp [List.append_assoc]
    cases e with
    | deref =>
      simp only [derefPrefixesAux, wdAppend_eq] at h
      cases h with
      | head _ =>
        have hPfx : projsPrefix acc (acc ++ (.deref :: r)) = true := projsPrefix_append_left acc (.deref :: r)
        have hLen : acc.length < (acc ++ (.deref :: r)).length := by simp
        exact (wdAnd_true _ _).mpr
          (And.intro ((wdAnd_true _ _).mpr (And.intro (wdEqNat_refl loc) hPfx)) ((wdLtNat_true _ _).mpr hLen))
      | tail _ hTail =>
        have hSub := ih (acc ++ [.deref]) hTail
        rw [hEq] at hSub
        exact hSub
    | field i =>
      simp only [derefPrefixesAux, wdAppend_eq] at h
      have hSub := ih (acc ++ [.field i]) h
      rw [hEq] at hSub
      exact hSub
    | index l =>
      simp only [derefPrefixesAux, wdAppend_eq] at h
      have hSub := ih (acc ++ [.index l]) h
      rw [hEq] at hSub
      exact hSub
    | constIndex k =>
      simp only [derefPrefixesAux, wdAppend_eq] at h
      have hSub := ih (acc ++ [.constIndex k]) h
      rw [hEq] at hSub
      exact hSub
    | subslice lo hi =>
      simp only [derefPrefixesAux, wdAppend_eq] at h
      have hSub := ih (acc ++ [.subslice lo hi]) h
      rw [hEq] at hSub
      exact hSub

theorem derefPrefixes_strictPrefix (p q : Place) (h : List.Mem q (derefPrefixes p)) :
    isStrictPrefix q p = true := by
  cases p with
  | mk loc projs => exact derefPrefixesAux_strictPrefix loc [] projs q h

end MiniRustTy.WallD
