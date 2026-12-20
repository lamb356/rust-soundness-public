/-
  MiniRustTy.Variance
  Exact variance lattice and bounded fixed-point ADT variance computation.
  Pure core Lean v4.34.0 (strictly zero axioms, pure ASCII, LF-only).
-/

import MiniRustTy.Syntax
import MiniRustTy.Subst

namespace MiniRustTy

/-- Standard Rust variance lattice: `bivar` (top) > `cov`, `contra` > `inv` (bottom). -/
inductive Variance where
  | bivar
  | cov
  | contra
  | inv
  deriving DecidableEq, Repr, Inhabited

/-- Constructive equality on `Variance` (zero axioms). -/
def beqVariance (a b : Variance) : Bool :=
  match a with
  | .bivar => match b with | .bivar => true | .cov => false | .contra => false | .inv => false
  | .cov => match b with | .bivar => false | .cov => true | .contra => false | .inv => false
  | .contra => match b with | .bivar => false | .cov => false | .contra => true | .inv => false
  | .inv => match b with | .bivar => false | .cov => false | .contra => false | .inv => true

instance : BEq Variance := { beq := beqVariance }

/-- Greatest lower bound (meet) combining two occurrences of a parameter. -/
def Variance.glb (a b : Variance) : Variance :=
  match a with
  | .bivar => b
  | .inv => .inv
  | .cov => match b with | .bivar => .cov | .cov => .cov | .contra => .inv | .inv => .inv
  | .contra => match b with | .bivar => .contra | .cov => .inv | .contra => .contra | .inv => .inv

/-- Ambient-variance composition (RFC 738 `xform`). -/
def Variance.xform (a b : Variance) : Variance :=
  match a with
  | .bivar => .bivar
  | .inv => match b with | .bivar => .bivar | .cov => .inv | .contra => .inv | .inv => .inv
  | .cov => b
  | .contra => match b with | .bivar => .bivar | .cov => .contra | .contra => .cov | .inv => .inv

/-- Negate polarity (`cov` <-> `contra`, fixing `bivar` and `inv`). -/
def Variance.flip : Variance -> Variance
  | .bivar => .bivar
  | .cov => .contra
  | .contra => .cov
  | .inv => .inv

/-- Convert a typing `Polarity` into its corresponding `Variance`. -/
def Variance.ofPolarity : Polarity -> Variance
  | .pos => .cov
  | .neg => .contra

/-- Variance entry `(ltVariances, tyVariances)` for a single ADT. -/
abbrev AdtVarEntry := Prod (List Variance) (List Variance)

/-- Variance table indexed by `AdtId`. -/
abbrev AdtVarTable := Array AdtVarEntry

private def varGetD : List Variance -> Nat -> Variance -> Variance
  | [], _, d => d
  | v :: _, 0, _ => v
  | _ :: vs, i + 1, d => varGetD vs i d

private def varReplicate : Nat -> Variance -> List Variance
  | 0, _ => []
  | n + 1, v => v :: varReplicate n v

private def varUpdateAt : List Variance -> Nat -> Variance -> List Variance
  | [], _, _ => []
  | cur :: vs, 0, v => Variance.glb cur v :: vs
  | cur :: vs, i + 1, v => cur :: varUpdateAt vs i v

private def beqVarList (a b : List Variance) : Bool :=
  match a with
  | [] => match b with | [] => true | _ :: _ => false
  | x :: xs => match b with | [] => false | y :: ys => if beqVariance x y then beqVarList xs ys else false

private def beqVarEntry (a b : AdtVarEntry) : Bool :=
  if beqVarList a.1 b.1 then beqVarList a.2 b.2 else false

private def beqVarTableAux (a b : AdtVarTable) (i : Nat) : Nat -> Bool
  | 0 => true
  | rem + 1 =>
    if beqVarEntry (a.getD i ([], [])) (b.getD i ([], [])) then
      beqVarTableAux a b (i + 1) rem
    else
      false

private def beqVarTable (a b : AdtVarTable) : Bool :=
  if a.size == b.size then beqVarTableAux a b 0 a.size else false

private def collectLt (amb : Variance) (acc : AdtVarEntry) : Lt -> AdtVarEntry
  | .fvar id => (varUpdateAt acc.1 id amb, acc.2)
  | .static => acc
  | .fnBody => acc
  | .bvar _ => acc

mutual
  private def collectTy (tbl : AdtVarTable) (rawConstCov : Bool)
      (amb : Variance) (acc : AdtVarEntry) : Ty -> AdtVarEntry
    | .prim _ => acc
    | .ref l m inner =>
      let acc1 := collectLt (Variance.xform amb .cov) acc l
      let innerVar := match m with
        | .imm => Variance.xform amb .cov
        | .mut => Variance.xform amb .inv
      collectTy tbl rawConstCov innerVar acc1 inner
    | .rawPtr m inner =>
      let innerVar := match m with
        | .imm => Variance.xform amb (if rawConstCov then .cov else .inv)
        | .mut => Variance.xform amb .inv
      collectTy tbl rawConstCov innerVar acc inner
    | .adt id args =>
      let entry := tbl.getD id ([], [])
      collectAdtArgs tbl rawConstCov amb entry.1 entry.2 0 0 acc args
    | .tvar id =>
      (acc.1, varUpdateAt acc.2 id amb)
    | .proj selfTy _ traitArgs _ gatArgs =>
      let iv := Variance.xform amb .inv
      let acc1 := collectTy tbl rawConstCov iv acc selfTy
      let acc2 := collectArgsConst tbl rawConstCov iv acc1 traitArgs
      collectArgsConst tbl rawConstCov iv acc2 gatArgs
    | .dynTrait principal l =>
      let acc1 := collectLt (Variance.xform amb .cov) acc l
      let iv := Variance.xform amb .inv
      collectPolyTraitRef tbl rawConstCov iv acc1 principal
    | .fnPtr _ params ret =>
      let acc1 := collectTysConst tbl rawConstCov (Variance.xform amb .contra) acc params
      collectTy tbl rawConstCov (Variance.xform amb .cov) acc1 ret
    | .opaqueRef _ args =>
      collectArgsConst tbl rawConstCov (Variance.xform amb .inv) acc args
    | .closureRef _ args =>
      collectArgsConst tbl rawConstCov (Variance.xform amb .inv) acc args

  private def collectTysConst (tbl : AdtVarTable) (rawConstCov : Bool)
      (amb : Variance) (acc : AdtVarEntry) : List Ty -> AdtVarEntry
    | [] => acc
    | t :: ts =>
      collectTysConst tbl rawConstCov amb (collectTy tbl rawConstCov amb acc t) ts

  private def collectArg (tbl : AdtVarTable) (rawConstCov : Bool)
      (amb : Variance) (acc : AdtVarEntry) : GenericArg -> AdtVarEntry
    | .lt l => collectLt amb acc l
    | .ty t => collectTy tbl rawConstCov amb acc t
    | .const _ => acc

  private def collectArgsConst (tbl : AdtVarTable) (rawConstCov : Bool)
      (amb : Variance) (acc : AdtVarEntry) : List GenericArg -> AdtVarEntry
    | [] => acc
    | a :: as_ =>
      collectArgsConst tbl rawConstCov amb (collectArg tbl rawConstCov amb acc a) as_

  private def collectAdtArgs (tbl : AdtVarTable) (rawConstCov : Bool)
      (amb : Variance) (ltVars tyVars : List Variance)
      (ltIdx tyIdx : Nat) (acc : AdtVarEntry) : List GenericArg -> AdtVarEntry
    | [] => acc
    | .lt l :: rest =>
      let v := Variance.xform amb (varGetD ltVars ltIdx .inv)
      collectAdtArgs tbl rawConstCov amb ltVars tyVars (ltIdx + 1) tyIdx
        (collectLt v acc l) rest
    | .ty t :: rest =>
      let v := Variance.xform amb (varGetD tyVars tyIdx .inv)
      collectAdtArgs tbl rawConstCov amb ltVars tyVars ltIdx (tyIdx + 1)
        (collectTy tbl rawConstCov v acc t) rest
    | .const _ :: rest =>
      collectAdtArgs tbl rawConstCov amb ltVars tyVars ltIdx tyIdx acc rest

  private def collectAssocBindings (tbl : AdtVarTable) (rawConstCov : Bool)
      (amb : Variance) (acc : AdtVarEntry) : List AssocBinding -> AdtVarEntry
    | [] => acc
    | .mk _ _ ty :: rest =>
      collectAssocBindings tbl rawConstCov amb (collectTy tbl rawConstCov amb acc ty) rest

  private def collectPolyTraitRef (tbl : AdtVarTable) (rawConstCov : Bool)
      (amb : Variance) (acc : AdtVarEntry) : PolyTraitRef -> AdtVarEntry
    | .mk _ _ args abinds =>
      let acc1 := collectArgsConst tbl rawConstCov amb acc args
      collectAssocBindings tbl rawConstCov amb acc1 abinds
end

private def emptyAdt : AdtDef :=
  { arityLt := 0, arityTy := 0, clauses := [], fields := [], phantom := [], dropOpt := none }

private def initTableAux (adts : Array AdtDef) (i : Nat) (acc : AdtVarTable) : Nat -> AdtVarTable
  | 0 => acc
  | rem + 1 =>
    let a := adts.getD i emptyAdt
    let entry := (varReplicate a.arityLt .bivar, varReplicate a.arityTy .bivar)
    initTableAux adts (i + 1) (acc.push entry) rem

private def totalParamsAux (adts : Array AdtDef) (i acc : Nat) : Nat -> Nat
  | 0 => acc
  | rem + 1 =>
    let a := adts.getD i emptyAdt
    totalParamsAux adts (i + 1) (acc + a.arityLt + a.arityTy) rem

private def stepAdt (tbl : AdtVarTable) (rawConstCov : Bool) (a : AdtDef) : AdtVarEntry :=
  let init := (varReplicate a.arityLt .bivar, varReplicate a.arityTy .bivar)
  let acc1 := collectTysConst tbl rawConstCov .cov init a.fields
  collectTysConst tbl rawConstCov .cov acc1 a.phantom

private def stepTableAux (adts : Array AdtDef) (tbl : AdtVarTable) (rawConstCov : Bool)
    (i : Nat) (acc : AdtVarTable) : Nat -> AdtVarTable
  | 0 => acc
  | rem + 1 =>
    let a := adts.getD i emptyAdt
    stepTableAux adts tbl rawConstCov (i + 1) (acc.push (stepAdt tbl rawConstCov a)) rem

private def fixTable (adts : Array AdtDef) (rawConstCov : Bool) (cur : AdtVarTable) :
    Nat -> AdtVarTable
  | 0 => cur
  | fuel + 1 =>
    let next := stepTableAux adts cur rawConstCov 0 #[] adts.size
    if beqVarTable next cur then cur else fixTable adts rawConstCov next fuel

/-- Compute exact greatest-fixed-point `(ltVariances, tyVariances)` for every ADT in `P`
    over `fields` and `phantom`. Raw `*const` is covariant iff `rawConstCov = true`. -/
def computeAdtVariances (P : Prog) (rawConstCov : Bool := true) :
    Array (Prod (List Variance) (List Variance)) :=
  let init := initTableAux P.adts 0 #[] P.adts.size
  let fuel := 2 * totalParamsAux P.adts 0 0 P.adts.size + 1
  fixTable P.adts rawConstCov init fuel

/-- Lookup lifetime parameter variance at index `idx` (defaults to `.inv`). -/
def adtLtVariance (tbl : AdtVarTable) (aid idx : Nat) : Variance :=
  varGetD (tbl.getD aid ([], [])).1 idx .inv

/-- Lookup type parameter variance at index `idx` (defaults to `.inv`). -/
def adtTyVariance (tbl : AdtVarTable) (aid idx : Nat) : Variance :=
  varGetD (tbl.getD aid ([], [])).2 idx .inv

/-! Post-fixpoint soundness of `computeAdtVariances` (original defs stay `[]` axioms). -/

/-- Lattice order `inv <= {cov, contra} <= bivar`. -/
def varLe (a b : Variance) : Prop := Variance.glb a b = a

theorem varLe_refl (a : Variance) : varLe a a := by cases a <;> rfl
theorem varLe_inv (a : Variance) : varLe .inv a := by cases a <;> rfl
theorem varLe_bivar (a : Variance) : varLe a .bivar := by cases a <;> rfl
theorem varLe_trans {a b c : Variance} (h1 : varLe a b) (h2 : varLe b c) : varLe a c := by
  cases a <;> cases b <;> cases c <;> simp_all [varLe, Variance.glb]
theorem varLe_glb_left (a b : Variance) : varLe (Variance.glb a b) a := by cases a <;> cases b <;> rfl
theorem varLe_glb_right (a b : Variance) : varLe (Variance.glb a b) b := by cases a <;> cases b <;> rfl
theorem varLe_glb_mono {a1 a2 b1 b2 : Variance} (h1 : varLe a1 a2) (h2 : varLe b1 b2) :
    varLe (Variance.glb a1 b1) (Variance.glb a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [varLe, Variance.glb]
theorem varLe_xform_mono {a1 a2 b1 b2 : Variance} (h1 : varLe a1 a2) (h2 : varLe b1 b2) :
    varLe (Variance.xform a1 b1) (Variance.xform a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [varLe, Variance.glb, Variance.xform]
theorem xform_assoc (a b c : Variance) :
    Variance.xform (Variance.xform a b) c = Variance.xform a (Variance.xform b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private def varRank : Variance -> Nat | .inv => 0 | .cov => 1 | .contra => 1 | .bivar => 2
private def listRank : List Variance -> Nat | [] => 0 | v :: vs => varRank v + listRank vs
private def listLe (xs ys : List Variance) : Prop :=
  xs.length = ys.length /\ forall i, varLe (varGetD xs i .inv) (varGetD ys i .inv)
private def entryLe (a b : AdtVarEntry) : Prop := listLe a.1 b.1 /\ listLe a.2 b.2
private def tableLe (a b : AdtVarTable) : Prop :=
  a.size = b.size /\ forall i, i < a.size -> entryLe (a.getD i ([], [])) (b.getD i ([], []))
private def tableRankAux (t : AdtVarTable) (i : Nat) : Nat -> Nat
  | 0 => 0 | rem + 1 => listRank (t.getD i ([], [])).1 + listRank (t.getD i ([], [])).2 + tableRankAux t (i + 1) rem

private theorem varRank_le {a b : Variance} (h : varLe a b) : varRank a <= varRank b := by
  cases a <;> cases b <;> simp_all [varLe, Variance.glb, varRank]
private theorem varEq_of_le_rank {a b : Variance} (h : varLe a b) (hr : varRank a = varRank b) : a = b := by
  cases a <;> cases b <;> simp_all [varLe, Variance.glb, varRank]
private theorem beqVar_refl (a : Variance) : beqVariance a a = true := by cases a <;> rfl
private theorem beqVar_eq {a b : Variance} (h : beqVariance a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [beqVariance]
private theorem beqVarList_refl : forall xs, beqVarList xs xs = true
  | [] => rfl | x :: xs => by simp [beqVarList, beqVar_refl, beqVarList_refl]
private theorem beqVarList_eq : forall {xs ys}, beqVarList xs ys = true -> xs = ys
  | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    dsimp [beqVarList] at h
    cases hb : beqVariance x y with
    | false => rw [hb] at h; simp at h
    | true => rw [hb] at h; simp at h; rw [beqVar_eq hb, beqVarList_eq h]
private theorem beqVarEntry_eq {a b : AdtVarEntry} (h : beqVarEntry a b = true) : a = b := by
  cases a; cases b; dsimp [beqVarEntry] at h
  cases h1 : beqVarList _ _ with
  | false => rw [h1] at h; exact nomatch h
  | true => rw [h1] at h; dsimp at h; exact Prod.ext (beqVarList_eq h1) (beqVarList_eq h)
private theorem listRank_le : forall {xs ys}, listLe xs ys -> listRank xs <= listRank ys
  | [], [], _ => Nat.le_refl 0
  | [], _ :: _, h | _ :: _, [], h => nomatch h.1
  | _ :: _, _ :: _, h =>
    Nat.add_le_add (varRank_le (h.2 0)) (listRank_le (And.intro (Nat.succ.inj h.1) fun i => h.2 (i + 1)))
private theorem listEq_of_le_rank : forall {xs ys}, listLe xs ys -> listRank xs = listRank ys -> xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h.1
  | x :: xs, y :: ys, h, hr => by
    have h0 : varLe x y := h.2 0
    have htl : listLe xs ys := And.intro (Nat.succ.inj h.1) fun i => h.2 (i + 1)
    have hrl := listRank_le htl
    have hr0 := varRank_le h0
    dsimp [listRank] at hr
    rw [varEq_of_le_rank h0 (by omega), listEq_of_le_rank htl (by omega)]
private theorem beqVarTableAux_eq : forall (a b : AdtVarTable) (i rem : Nat),
    beqVarTableAux a b i rem = true ->
    forall j, i <= j -> j < i + rem -> a.getD j ([], []) = b.getD j ([], [])
  | _, _, _, 0, _, _, _, _ => by omega
  | a, b, i, rem + 1, h, j, hlo, _ => by
    dsimp [beqVarTableAux] at h
    cases he : beqVarEntry (a.getD i ([], [])) (b.getD i ([], [])) with
    | false => rw [he] at h; dsimp at h; exact nomatch h
    | true =>
      rw [he] at h; dsimp at h
      cases Nat.eq_or_lt_of_le hlo with
      | inl hji => subst hji; exact beqVarEntry_eq he
      | inr hlt => exact beqVarTableAux_eq a b (i + 1) rem h j hlt (by omega)
private theorem tableRankAux_le_eq : forall (a b : AdtVarTable) (i rem : Nat),
    (forall j, i <= j -> j < i + rem -> entryLe (a.getD j ([], [])) (b.getD j ([], []))) ->
    tableRankAux a i rem <= tableRankAux b i rem /\
    (tableRankAux a i rem = tableRankAux b i rem -> beqVarTableAux a b i rem = true)
  | _, _, _, 0, _ => And.intro (Nat.le_refl 0) fun _ => rfl
  | a, b, i, rem + 1, hle => by
    have hi := hle i (Nat.le_refl i) (by omega)
    have hrest := tableRankAux_le_eq a b (i + 1) rem fun j _ _ => hle j (by omega) (by omega)
    have r1 := listRank_le hi.1
    have r2 := listRank_le hi.2
    refine And.intro (by dsimp [tableRankAux]; omega) fun heq => ?_
    dsimp [tableRankAux] at heq
    have e1 := listEq_of_le_rank hi.1 (by omega)
    have e2 := listEq_of_le_rank hi.2 (by omega)
    have he : beqVarEntry (a.getD i ([], [])) (b.getD i ([], [])) = true := by
      dsimp [beqVarEntry]; rw [e1, e2, beqVarList_refl, beqVarList_refl]; rfl
    dsimp [beqVarTableAux]; rw [he]; exact hrest.2 (by omega)
private theorem listLe_refl (xs : List Variance) : listLe xs xs := And.intro rfl fun _ => varLe_refl _
private theorem listLe_trans {a b c : List Variance} (h1 : listLe a b) (h2 : listLe b c) : listLe a c :=
  And.intro (Eq.trans h1.1 h2.1) fun i => varLe_trans (h1.2 i) (h2.2 i)
private theorem entryLe_refl (e : AdtVarEntry) : entryLe e e := And.intro (listLe_refl e.1) (listLe_refl e.2)
private theorem entryLe_trans {a b c : AdtVarEntry} (h1 : entryLe a b) (h2 : entryLe b c) : entryLe a c :=
  And.intro (listLe_trans h1.1 h2.1) (listLe_trans h1.2 h2.2)
private theorem varUpdateAt_spec : forall (xs : List Variance) (k : Nat) (v : Variance),
    (varUpdateAt xs k v).length = xs.length /\
    (forall i, varLe (varGetD (varUpdateAt xs k v) i .inv) (varGetD xs i .inv)) /\
    varLe (varGetD (varUpdateAt xs k v) k .inv) v
  | [], _, v => And.intro rfl (And.intro (fun _ => varLe_inv _) (varLe_inv v))
  | c :: _, 0, v => And.intro rfl (And.intro (fun | 0 => varLe_glb_left c v | _ + 1 => varLe_refl _) (varLe_glb_right c v))
  | c :: xs, k + 1, v =>
    let ih := varUpdateAt_spec xs k v
    And.intro (congrArg Nat.succ ih.1) (And.intro (fun | 0 => varLe_refl c | i + 1 => ih.2.1 i) ih.2.2)
private theorem varUpdateAt_mono : forall {xs ys : List Variance} (k : Nat) {v1 v2 : Variance},
    listLe xs ys -> varLe v1 v2 -> listLe (varUpdateAt xs k v1) (varUpdateAt ys k v2)
  | [], [], _, _, _, _, _ => listLe_refl []
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => nomatch h.1
  | _ :: _, _ :: _, 0, _, _, h, hv =>
    And.intro h.1 (fun | 0 => varLe_glb_mono (h.2 0) hv | i + 1 => h.2 (i + 1))
  | _ :: _, _ :: _, k + 1, _, _, h, hv =>
    let ih := varUpdateAt_mono k (And.intro (Nat.succ.inj h.1) fun i => h.2 (i + 1)) hv
    And.intro (congrArg Nat.succ ih.1) (fun | 0 => h.2 0 | i + 1 => ih.2 i)
private theorem collectLt_decr (amb : Variance) (acc : AdtVarEntry) : forall l, entryLe (collectLt amb acc l) acc
  | .fvar id => let hs := varUpdateAt_spec acc.1 id amb; And.intro (And.intro hs.1 hs.2.1) (listLe_refl acc.2)
  | .static | .fnBody | .bvar _ => entryLe_refl acc
private theorem collectLt_mono {a1 a2 : Variance} {e1 e2 : AdtVarEntry}
    (ha : varLe a1 a2) (he : entryLe e1 e2) : forall l, entryLe (collectLt a1 e1 l) (collectLt a2 e2 l)
  | .fvar id => And.intro (varUpdateAt_mono id he.1 ha) he.2
  | .static | .fnBody | .bvar _ => he
private theorem tbl_var_mono {t1 t2 : AdtVarTable} (ht : tableLe t1 t2) (id idx : Nat) :
    varLe (varGetD (t1.getD id ([], [])).1 idx .inv) (varGetD (t2.getD id ([], [])).1 idx .inv) /\
    varLe (varGetD (t1.getD id ([], [])).2 idx .inv) (varGetD (t2.getD id ([], [])).2 idx .inv) := by
  by_cases h : id < t1.size
  . exact And.intro ((ht.2 id h).1.2 idx) ((ht.2 id h).2.2 idx)
  . have h1 : t1.getD id ([], []) = ([], []) := by simp [Array.getD, h]
    rw [h1]; exact And.intro (varLe_inv _) (varLe_inv _)

private def DmTy (rcc : Bool) (t : Ty) : Prop :=
  forall t1 t2 a1 a2 e1 e2, tableLe t1 t2 -> varLe a1 a2 -> entryLe e1 e2 ->
    entryLe (collectTy t1 rcc a1 e1 t) e1 /\ entryLe (collectTy t1 rcc a1 e1 t) (collectTy t2 rcc a2 e2 t)
private def DmTys (rcc : Bool) (ts : List Ty) : Prop :=
  forall t1 t2 a1 a2 e1 e2, tableLe t1 t2 -> varLe a1 a2 -> entryLe e1 e2 ->
    entryLe (collectTysConst t1 rcc a1 e1 ts) e1 /\ entryLe (collectTysConst t1 rcc a1 e1 ts) (collectTysConst t2 rcc a2 e2 ts)
private def DmArgs (rcc : Bool) (gs : List GenericArg) : Prop :=
  forall t1 t2 a1 a2 e1 e2, tableLe t1 t2 -> varLe a1 a2 -> entryLe e1 e2 ->
    entryLe (collectArgsConst t1 rcc a1 e1 gs) e1 /\ entryLe (collectArgsConst t1 rcc a1 e1 gs) (collectArgsConst t2 rcc a2 e2 gs)
private def DmAdt (rcc : Bool) (gs : List GenericArg) : Prop :=
  forall t1 t2 a1 a2 l1 v1 l2 v2 li ti e1 e2, tableLe t1 t2 -> varLe a1 a2 ->
    (forall i, varLe (varGetD l1 i .inv) (varGetD l2 i .inv)) ->
    (forall i, varLe (varGetD v1 i .inv) (varGetD v2 i .inv)) -> entryLe e1 e2 ->
    entryLe (collectAdtArgs t1 rcc a1 l1 v1 li ti e1 gs) e1 /\
    entryLe (collectAdtArgs t1 rcc a1 l1 v1 li ti e1 gs) (collectAdtArgs t2 rcc a2 l2 v2 li ti e2 gs)
private def DmAb (rcc : Bool) (ab : List AssocBinding) : Prop :=
  forall t1 t2 a1 a2 e1 e2, tableLe t1 t2 -> varLe a1 a2 -> entryLe e1 e2 ->
    entryLe (collectAssocBindings t1 rcc a1 e1 ab) e1 /\ entryLe (collectAssocBindings t1 rcc a1 e1 ab) (collectAssocBindings t2 rcc a2 e2 ab)

mutual
  private theorem dmTy (rcc : Bool) : forall t, DmTy rcc t
    | .prim _, _, _, _, _, e1, _, _, _, he => And.intro (entryLe_refl e1) he
    | .ref l .imm u, t1, t2, a1, a2, e1, _, ht, ha, he =>
      let hl := collectLt_decr (Variance.xform a1 .cov) e1 l
      let hlm := collectLt_mono (varLe_xform_mono ha (varLe_refl .cov)) he l
      let hu := dmTy rcc u t1 t2 (a1.xform .cov) (a2.xform .cov) _ _ ht (varLe_xform_mono ha (varLe_refl .cov)) hlm
      And.intro (entryLe_trans hu.1 hl) hu.2
    | .ref l .mut u, t1, t2, a1, a2, e1, _, ht, ha, he =>
      let hl := collectLt_decr (Variance.xform a1 .cov) e1 l
      let hlm := collectLt_mono (varLe_xform_mono ha (varLe_refl .cov)) he l
      let hu := dmTy rcc u t1 t2 (a1.xform .inv) (a2.xform .inv) _ _ ht (varLe_xform_mono ha (varLe_refl .inv)) hlm
      And.intro (entryLe_trans hu.1 hl) hu.2
    | .rawPtr .imm u, t1, t2, _, _, e1, e2, ht, ha, he =>
      dmTy rcc u t1 t2 _ _ e1 e2 ht (varLe_xform_mono ha (varLe_refl (if rcc then .cov else .inv))) he
    | .rawPtr .mut u, t1, t2, _, _, e1, e2, ht, ha, he =>
      dmTy rcc u t1 t2 _ _ e1 e2 ht (varLe_xform_mono ha (varLe_refl .inv)) he
    | .adt id gs, t1, t2, a1, a2, e1, e2, ht, ha, he =>
      dmAdt rcc gs t1 t2 a1 a2 _ _ _ _ 0 0 e1 e2 ht ha (fun i => (tbl_var_mono ht id i).1) (fun i => (tbl_var_mono ht id i).2) he
    | .tvar id, _, _, a1, _, e1, _, _, ha, he =>
      let hs := varUpdateAt_spec e1.2 id a1
      And.intro (And.intro (listLe_refl e1.1) (And.intro hs.1 hs.2.1)) (And.intro he.1 (varUpdateAt_mono id he.2 ha))
    | .proj s _ ta _ ga, t1, t2, _, _, e1, e2, ht, ha, he =>
      let hiv := varLe_xform_mono ha (varLe_refl .inv)
      let h1 := dmTy rcc s t1 t2 _ _ e1 e2 ht hiv he
      let h2 := dmArgs rcc ta t1 t2 _ _ _ _ ht hiv h1.2
      let h3 := dmArgs rcc ga t1 t2 _ _ _ _ ht hiv h2.2
      And.intro (entryLe_trans h3.1 (entryLe_trans h2.1 h1.1)) h3.2
    | .dynTrait (.mk _ _ ta ab) l, t1, t2, a1, _, e1, _, ht, ha, he =>
      let hl := collectLt_decr (Variance.xform a1 .cov) e1 l
      let hlm := collectLt_mono (varLe_xform_mono ha (varLe_refl .cov)) he l
      let hiv := varLe_xform_mono ha (varLe_refl .inv)
      let h1 := dmArgs rcc ta t1 t2 _ _ _ _ ht hiv hlm
      let h2 := dmAb rcc ab t1 t2 _ _ _ _ ht hiv h1.2
      And.intro (entryLe_trans h2.1 (entryLe_trans h1.1 hl)) h2.2
    | .fnPtr _ ps r, t1, t2, _, _, e1, e2, ht, ha, he =>
      let h1 := dmTys rcc ps t1 t2 _ _ e1 e2 ht (varLe_xform_mono ha (varLe_refl .contra)) he
      let h2 := dmTy rcc r t1 t2 _ _ _ _ ht (varLe_xform_mono ha (varLe_refl .cov)) h1.2
      And.intro (entryLe_trans h2.1 h1.1) h2.2
    | .opaqueRef _ gs, t1, t2, _, _, e1, e2, ht, ha, he =>
      dmArgs rcc gs t1 t2 _ _ e1 e2 ht (varLe_xform_mono ha (varLe_refl .inv)) he
    | .closureRef _ gs, t1, t2, _, _, e1, e2, ht, ha, he =>
      dmArgs rcc gs t1 t2 _ _ e1 e2 ht (varLe_xform_mono ha (varLe_refl .inv)) he
  private theorem dmTys (rcc : Bool) : forall ts, DmTys rcc ts
    | [], _, _, _, _, e1, _, _, _, he => And.intro (entryLe_refl e1) he
    | t :: ts, t1, t2, a1, a2, e1, e2, ht, ha, he =>
      let h1 := dmTy rcc t t1 t2 a1 a2 e1 e2 ht ha he
      let h2 := dmTys rcc ts t1 t2 a1 a2 _ _ ht ha h1.2
      And.intro (entryLe_trans h2.1 h1.1) h2.2
  private theorem dmArgs (rcc : Bool) : forall gs, DmArgs rcc gs
    | [], _, _, _, _, e1, _, _, _, he => And.intro (entryLe_refl e1) he
    | .lt l :: gs, t1, t2, a1, a2, e1, _, ht, ha, he =>
      let h2 := dmArgs rcc gs t1 t2 a1 a2 _ _ ht ha (collectLt_mono ha he l)
      And.intro (entryLe_trans h2.1 (collectLt_decr a1 e1 l)) h2.2
    | .ty t :: gs, t1, t2, a1, a2, e1, e2, ht, ha, he =>
      let h1 := dmTy rcc t t1 t2 a1 a2 e1 e2 ht ha he
      let h2 := dmArgs rcc gs t1 t2 a1 a2 _ _ ht ha h1.2
      And.intro (entryLe_trans h2.1 h1.1) h2.2
    | .const _ :: gs, t1, t2, a1, a2, e1, e2, ht, ha, he => dmArgs rcc gs t1 t2 a1 a2 e1 e2 ht ha he
  private theorem dmAdt (rcc : Bool) : forall gs, DmAdt rcc gs
    | [], _, _, _, _, _, _, _, _, _, _, e1, _, _, _, _, _, he => And.intro (entryLe_refl e1) he
    | .lt l :: gs, t1, t2, a1, a2, l1, v1, l2, v2, li, ti, e1, _, ht, ha, hl, hv, he =>
      let h2 := dmAdt rcc gs t1 t2 a1 a2 l1 v1 l2 v2 (li + 1) ti _ _ ht ha hl hv (collectLt_mono (varLe_xform_mono ha (hl li)) he l)
      And.intro (entryLe_trans h2.1 (collectLt_decr _ e1 l)) h2.2
    | .ty t :: gs, t1, t2, a1, a2, l1, v1, l2, v2, li, ti, e1, e2, ht, ha, hl, hv, he =>
      let h1 := dmTy rcc t t1 t2 _ _ e1 e2 ht (varLe_xform_mono ha (hv ti)) he
      let h2 := dmAdt rcc gs t1 t2 a1 a2 l1 v1 l2 v2 li (ti + 1) _ _ ht ha hl hv h1.2
      And.intro (entryLe_trans h2.1 h1.1) h2.2
    | .const _ :: gs, t1, t2, a1, a2, l1, v1, l2, v2, li, ti, e1, e2, ht, ha, hl, hv, he =>
      dmAdt rcc gs t1 t2 a1 a2 l1 v1 l2 v2 li ti e1 e2 ht ha hl hv he
  private theorem dmAb (rcc : Bool) : forall ab, DmAb rcc ab
    | [], _, _, _, _, e1, _, _, _, he => And.intro (entryLe_refl e1) he
    | .mk _ _ t :: ab, t1, t2, a1, a2, e1, e2, ht, ha, he =>
      let h1 := dmTy rcc t t1 t2 a1 a2 e1 e2 ht ha he
      let h2 := dmAb rcc ab t1 t2 a1 a2 _ _ ht ha h1.2
      And.intro (entryLe_trans h2.1 h1.1) h2.2
end

/-! Structural variance soundness predicate for ADT field types. -/
def ltBound (ltB : Nat -> Variance) (amb : Variance) : Lt -> Prop
  | .fvar id => varLe (ltB id) amb | .static | .fnBody | .bvar _ => True
private theorem ltBound_mono {l1 l2 : Nat -> Variance} (hl : forall i, varLe (l1 i) (l2 i)) {amb} :
    forall l, ltBound l2 amb l -> ltBound l1 amb l
  | .fvar id, h => varLe_trans (hl id) h
  | .static, _ | .fnBody, _ | .bvar _, _ => trivial

mutual
  def TyVarSound (tbl : AdtVarTable) (rcc : Bool) (ltB tyB : Nat -> Variance) : Variance -> Ty -> Prop
    | _, .prim _ => True
    | amb, .ref l m u =>
      ltBound ltB (Variance.xform amb .cov) l /\
      TyVarSound tbl rcc ltB tyB (Variance.xform amb (match m with | .imm => .cov | .mut => .inv)) u
    | amb, .rawPtr m u =>
      TyVarSound tbl rcc ltB tyB (Variance.xform amb (match m with | .imm => if rcc then .cov else .inv | .mut => .inv)) u
    | amb, .adt id gs => ArgsVarSoundAdt tbl rcc ltB tyB amb id 0 0 gs
    | amb, .tvar id => varLe (tyB id) amb
    | amb, .proj s _ ta _ ga =>
      let iv := Variance.xform amb .inv
      TyVarSound tbl rcc ltB tyB iv s /\ ArgsVarSoundConst tbl rcc ltB tyB iv ta /\ ArgsVarSoundConst tbl rcc ltB tyB iv ga
    | amb, .dynTrait (.mk _ _ ta ab) l =>
      ltBound ltB (Variance.xform amb .cov) l /\
      ArgsVarSoundConst tbl rcc ltB tyB (Variance.xform amb .inv) ta /\ ABindsVarSound tbl rcc ltB tyB (Variance.xform amb .inv) ab
    | amb, .fnPtr _ ps r =>
      TysVarSoundConst tbl rcc ltB tyB (Variance.xform amb .contra) ps /\ TyVarSound tbl rcc ltB tyB (Variance.xform amb .cov) r
    | amb, .opaqueRef _ gs | amb, .closureRef _ gs => ArgsVarSoundConst tbl rcc ltB tyB (Variance.xform amb .inv) gs
  def TysVarSoundConst (tbl : AdtVarTable) (rcc : Bool) (ltB tyB : Nat -> Variance) (amb : Variance) : List Ty -> Prop
    | [] => True | t :: ts => TyVarSound tbl rcc ltB tyB amb t /\ TysVarSoundConst tbl rcc ltB tyB amb ts
  def ArgsVarSoundConst (tbl : AdtVarTable) (rcc : Bool) (ltB tyB : Nat -> Variance) (amb : Variance) : List GenericArg -> Prop
    | [] => True
    | .lt l :: gs => ltBound ltB amb l /\ ArgsVarSoundConst tbl rcc ltB tyB amb gs
    | .ty t :: gs => TyVarSound tbl rcc ltB tyB amb t /\ ArgsVarSoundConst tbl rcc ltB tyB amb gs
    | .const _ :: gs => ArgsVarSoundConst tbl rcc ltB tyB amb gs
  def ArgsVarSoundAdt (tbl : AdtVarTable) (rcc : Bool) (ltB tyB : Nat -> Variance) (amb : Variance) (id li ti : Nat) : List GenericArg -> Prop
    | [] => True
    | .lt l :: gs => ltBound ltB (Variance.xform amb (adtLtVariance tbl id li)) l /\ ArgsVarSoundAdt tbl rcc ltB tyB amb id (li + 1) ti gs
    | .ty t :: gs => TyVarSound tbl rcc ltB tyB (Variance.xform amb (adtTyVariance tbl id ti)) t /\ ArgsVarSoundAdt tbl rcc ltB tyB amb id li (ti + 1) gs
    | .const _ :: gs => ArgsVarSoundAdt tbl rcc ltB tyB amb id li ti gs
  def ABindsVarSound (tbl : AdtVarTable) (rcc : Bool) (ltB tyB : Nat -> Variance) (amb : Variance) : List AssocBinding -> Prop
    | [] => True | .mk _ _ t :: r => TyVarSound tbl rcc ltB tyB amb t /\ ABindsVarSound tbl rcc ltB tyB amb r
end

mutual
  theorem tyVarSound_mono {tbl : AdtVarTable} {rcc : Bool} {l1 t1 l2 t2 : Nat -> Variance}
      (hl : forall i, varLe (l1 i) (l2 i)) (ht : forall i, varLe (t1 i) (t2 i)) :
      forall amb t, TyVarSound tbl rcc l2 t2 amb t -> TyVarSound tbl rcc l1 t1 amb t
    | _, .prim _, _ => trivial
    | _, .ref l _ u, h => And.intro (ltBound_mono hl l h.1) (tyVarSound_mono hl ht _ u h.2)
    | _, .rawPtr _ u, h => tyVarSound_mono hl ht _ u h
    | amb, .adt id gs, h => argsAdt_mono hl ht amb id 0 0 gs h
    | _, .tvar _, h => varLe_trans (ht _) h
    | _, .proj s _ ta _ ga, h => And.intro (tyVarSound_mono hl ht _ s h.1) (And.intro (argsConst_mono hl ht _ ta h.2.1) (argsConst_mono hl ht _ ga h.2.2))
    | _, .dynTrait (.mk _ _ ta ab) l, h => And.intro (ltBound_mono hl l h.1) (And.intro (argsConst_mono hl ht _ ta h.2.1) (ab_mono hl ht _ ab h.2.2))
    | _, .fnPtr _ ps r, h => And.intro (tysConst_mono hl ht _ ps h.1) (tyVarSound_mono hl ht _ r h.2)
    | _, .opaqueRef _ gs, h => argsConst_mono hl ht _ gs h
    | _, .closureRef _ gs, h => argsConst_mono hl ht _ gs h
  private theorem tysConst_mono {tbl : AdtVarTable} {rcc : Bool} {l1 t1 l2 t2 : Nat -> Variance}
      (hl : forall i, varLe (l1 i) (l2 i)) (ht : forall i, varLe (t1 i) (t2 i)) :
      forall amb ts, TysVarSoundConst tbl rcc l2 t2 amb ts -> TysVarSoundConst tbl rcc l1 t1 amb ts
    | _, [], _ => trivial | amb, t :: ts, h => And.intro (tyVarSound_mono hl ht amb t h.1) (tysConst_mono hl ht amb ts h.2)
  private theorem argsConst_mono {tbl : AdtVarTable} {rcc : Bool} {l1 t1 l2 t2 : Nat -> Variance}
      (hl : forall i, varLe (l1 i) (l2 i)) (ht : forall i, varLe (t1 i) (t2 i)) :
      forall amb gs, ArgsVarSoundConst tbl rcc l2 t2 amb gs -> ArgsVarSoundConst tbl rcc l1 t1 amb gs
    | _, [], _ => trivial
    | amb, .lt l :: gs, h => And.intro (ltBound_mono hl l h.1) (argsConst_mono hl ht amb gs h.2)
    | amb, .ty t :: gs, h => And.intro (tyVarSound_mono hl ht amb t h.1) (argsConst_mono hl ht amb gs h.2)
    | amb, .const _ :: gs, h => argsConst_mono hl ht amb gs h
  private theorem argsAdt_mono {tbl : AdtVarTable} {rcc : Bool} {l1 t1 l2 t2 : Nat -> Variance}
      (hl : forall i, varLe (l1 i) (l2 i)) (ht : forall i, varLe (t1 i) (t2 i)) :
      forall amb id li ti gs, ArgsVarSoundAdt tbl rcc l2 t2 amb id li ti gs -> ArgsVarSoundAdt tbl rcc l1 t1 amb id li ti gs
    | _, _, _, _, [], _ => trivial
    | amb, id, li, ti, .lt l :: gs, h => And.intro (ltBound_mono hl l h.1) (argsAdt_mono hl ht amb id (li + 1) ti gs h.2)
    | amb, id, li, ti, .ty t :: gs, h => And.intro (tyVarSound_mono hl ht _ t h.1) (argsAdt_mono hl ht amb id li (ti + 1) gs h.2)
    | amb, id, li, ti, .const _ :: gs, h => argsAdt_mono hl ht amb id li ti gs h
  private theorem ab_mono {tbl : AdtVarTable} {rcc : Bool} {l1 t1 l2 t2 : Nat -> Variance}
      (hl : forall i, varLe (l1 i) (l2 i)) (ht : forall i, varLe (t1 i) (t2 i)) :
      forall amb ab, ABindsVarSound tbl rcc l2 t2 amb ab -> ABindsVarSound tbl rcc l1 t1 amb ab
    | _, [], _ => trivial | amb, .mk _ _ t :: r, h => And.intro (tyVarSound_mono hl ht amb t h.1) (ab_mono hl ht amb r h.2)
end

private theorem tableLe_refl (t : AdtVarTable) : tableLe t t := And.intro rfl fun _ _ => entryLe_refl _
private theorem ltBound_collectLt (amb : Variance) (acc : AdtVarEntry) :
    forall l, ltBound (fun i => varGetD (collectLt amb acc l).1 i .inv) amb l
  | .fvar id => (varUpdateAt_spec acc.1 id amb).2.2 | .static | .fnBody | .bvar _ => trivial

mutual
  private theorem sTy (tbl : AdtVarTable) (rcc : Bool) : forall t amb acc,
      let o := collectTy tbl rcc amb acc t
      TyVarSound tbl rcc (fun i => varGetD o.1 i .inv) (fun i => varGetD o.2 i .inv) amb t
    | .prim _, _, _ => trivial
    | .ref l .imm u, amb, acc =>
      let d := (dmTy rcc u tbl tbl (amb.xform .cov) (amb.xform .cov) _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      And.intro (ltBound_mono d.1.2 l (ltBound_collectLt _ acc l)) (sTy tbl rcc u _ _)
    | .ref l .mut u, amb, acc =>
      let d := (dmTy rcc u tbl tbl (amb.xform .inv) (amb.xform .inv) _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      And.intro (ltBound_mono d.1.2 l (ltBound_collectLt _ acc l)) (sTy tbl rcc u _ _)
    | .rawPtr .imm u, _, acc => sTy tbl rcc u _ acc
    | .rawPtr .mut u, _, acc => sTy tbl rcc u _ acc
    | .adt id gs, amb, acc => sAdt tbl rcc gs amb id 0 0 acc
    | .tvar id, amb, acc => (varUpdateAt_spec acc.2 id amb).2.2
    | .proj s _ ta _ ga, _, acc =>
      let d2 := (dmArgs rcc ta tbl tbl _ _ _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      let d3 := (dmArgs rcc ga tbl tbl _ _ _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      let d23 := entryLe_trans d3 d2
      And.intro (tyVarSound_mono d23.1.2 d23.2.2 _ s (sTy tbl rcc s _ acc))
        (And.intro (argsConst_mono d3.1.2 d3.2.2 _ ta (sArgs tbl rcc ta _ _)) (sArgs tbl rcc ga _ _))
    | .dynTrait (.mk _ _ ta ab) l, _, acc =>
      let d1 := (dmArgs rcc ta tbl tbl _ _ _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      let d2 := (dmAb rcc ab tbl tbl _ _ _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      let d12 := entryLe_trans d2 d1
      And.intro (ltBound_mono d12.1.2 l (ltBound_collectLt _ acc l))
        (And.intro (argsConst_mono d2.1.2 d2.2.2 _ ta (sArgs tbl rcc ta _ _)) (sAb tbl rcc ab _ _))
    | .fnPtr _ ps r, _, acc =>
      let d2 := (dmTy rcc r tbl tbl _ _ _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      And.intro (tysConst_mono d2.1.2 d2.2.2 _ ps (sTys tbl rcc ps _ acc)) (sTy tbl rcc r _ _)
    | .opaqueRef _ gs, _, _ => sArgs tbl rcc gs _ _
    | .closureRef _ gs, _, _ => sArgs tbl rcc gs _ _
  private theorem sTys (tbl : AdtVarTable) (rcc : Bool) : forall ts amb acc,
      let o := collectTysConst tbl rcc amb acc ts
      TysVarSoundConst tbl rcc (fun i => varGetD o.1 i .inv) (fun i => varGetD o.2 i .inv) amb ts
    | [], _, _ => trivial
    | t :: ts, amb, acc =>
      let d := (dmTys rcc ts tbl tbl amb amb _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      And.intro (tyVarSound_mono d.1.2 d.2.2 amb t (sTy tbl rcc t amb acc)) (sTys tbl rcc ts amb _)
  private theorem sArgs (tbl : AdtVarTable) (rcc : Bool) : forall gs amb acc,
      let o := collectArgsConst tbl rcc amb acc gs
      ArgsVarSoundConst tbl rcc (fun i => varGetD o.1 i .inv) (fun i => varGetD o.2 i .inv) amb gs
    | [], _, _ => trivial
    | .lt l :: gs, amb, acc =>
      let d := (dmArgs rcc gs tbl tbl amb amb _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      And.intro (ltBound_mono d.1.2 l (ltBound_collectLt amb acc l)) (sArgs tbl rcc gs amb _)
    | .ty t :: gs, amb, acc =>
      let d := (dmArgs rcc gs tbl tbl amb amb _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      And.intro (tyVarSound_mono d.1.2 d.2.2 amb t (sTy tbl rcc t amb acc)) (sArgs tbl rcc gs amb _)
    | .const _ :: gs, amb, acc => sArgs tbl rcc gs amb acc
  private theorem sAdt (tbl : AdtVarTable) (rcc : Bool) : forall gs amb id li ti acc,
      let o := collectAdtArgs tbl rcc amb (tbl.getD id ([], [])).1 (tbl.getD id ([], [])).2 li ti acc gs
      ArgsVarSoundAdt tbl rcc (fun i => varGetD o.1 i .inv) (fun i => varGetD o.2 i .inv) amb id li ti gs
    | [], _, _, _, _, _ => trivial
    | .lt l :: gs, amb, id, li, ti, acc =>
      let d := (dmAdt rcc gs tbl tbl amb amb _ _ _ _ (li + 1) ti _ _ (tableLe_refl tbl) (varLe_refl _) (fun _ => varLe_refl _) (fun _ => varLe_refl _) (entryLe_refl _)).1
      And.intro (ltBound_mono d.1.2 l (ltBound_collectLt _ acc l)) (sAdt tbl rcc gs amb id (li + 1) ti _)
    | .ty t :: gs, amb, id, li, ti, acc =>
      let d := (dmAdt rcc gs tbl tbl amb amb _ _ _ _ li (ti + 1) _ _ (tableLe_refl tbl) (varLe_refl _) (fun _ => varLe_refl _) (fun _ => varLe_refl _) (entryLe_refl _)).1
      And.intro (tyVarSound_mono d.1.2 d.2.2 _ t (sTy tbl rcc t _ acc)) (sAdt tbl rcc gs amb id li (ti + 1) _)
    | .const _ :: gs, amb, id, li, ti, acc => sAdt tbl rcc gs amb id li ti acc
  private theorem sAb (tbl : AdtVarTable) (rcc : Bool) : forall ab amb acc,
      let o := collectAssocBindings tbl rcc amb acc ab
      ABindsVarSound tbl rcc (fun i => varGetD o.1 i .inv) (fun i => varGetD o.2 i .inv) amb ab
    | [], _, _ => trivial
    | .mk _ _ t :: ab, amb, acc =>
      let d := (dmAb rcc ab tbl tbl amb amb _ _ (tableLe_refl tbl) (varLe_refl _) (entryLe_refl _)).1
      And.intro (tyVarSound_mono d.1.2 d.2.2 amb t (sTy tbl rcc t amb acc)) (sAb tbl rcc ab amb _)
end

private theorem array_push_getD (arr : AdtVarTable) (x : AdtVarEntry) (j : Nat) :
    (arr.push x).getD j ([], []) = if j = arr.size then x else arr.getD j ([], []) := by
  simp only [Array.getD, Array.size_push]
  by_cases hj : j < arr.size
  . simp [hj, Nat.lt_succ_of_lt hj, Nat.ne_of_lt hj, Array.getElem_push_lt hj]
  . by_cases he : j = arr.size
    . subst he; simp
    . have hge : Not (j < arr.size + 1) := by omega
      simp [hj, he, hge]

private theorem initTableAux_spec (adts : Array AdtDef) :
    forall rem i acc, acc.size = i -> i + rem = adts.size ->
      let res := initTableAux adts i acc rem
      res.size = adts.size /\
      (forall j, j < i -> res.getD j ([], []) = acc.getD j ([], [])) /\
      (forall j, i <= j -> j < adts.size ->
        let a := adts.getD j emptyAdt
        res.getD j ([], []) = (varReplicate a.arityLt .bivar, varReplicate a.arityTy .bivar))
  | 0, _, _, hi, hsz => And.intro (by dsimp [initTableAux]; omega) (And.intro (fun _ _ => rfl) (fun _ _ _ => by omega))
  | rem + 1, i, acc, hi, hsz => by
    let e := (varReplicate (adts.getD i emptyAdt).arityLt .bivar, varReplicate (adts.getD i emptyAdt).arityTy .bivar)
    have ih := initTableAux_spec adts rem (i + 1) (acc.push e) (by rw [Array.size_push, hi]) (by omega)
    dsimp [initTableAux]; refine And.intro ih.1 (And.intro (fun j hj => ?_) (fun j h1 h2 => ?_))
    . rw [ih.2.1 j (by omega), array_push_getD]; split; omega; rfl
    . cases Nat.eq_or_lt_of_le h1 with
      | inl heq => rw [<- heq, ih.2.1 i (by omega), array_push_getD, hi]; simp only [ite_true]; rfl
      | inr hlt => exact ih.2.2 j hlt h2

private theorem stepTableAux_spec (adts : Array AdtDef) (tbl : AdtVarTable) (rcc : Bool) :
    forall rem i acc, acc.size = i -> i + rem = adts.size ->
      let res := stepTableAux adts tbl rcc i acc rem
      res.size = adts.size /\
      (forall j, j < i -> res.getD j ([], []) = acc.getD j ([], [])) /\
      (forall j, i <= j -> j < adts.size ->
        res.getD j ([], []) = stepAdt tbl rcc (adts.getD j emptyAdt))
  | 0, _, _, hi, hsz => And.intro (by dsimp [stepTableAux]; omega) (And.intro (fun _ _ => rfl) (fun _ _ _ => by omega))
  | rem + 1, i, acc, hi, hsz => by
    let e := stepAdt tbl rcc (adts.getD i emptyAdt)
    have ih := stepTableAux_spec adts tbl rcc rem (i + 1) (acc.push e) (by rw [Array.size_push, hi]) (by omega)
    dsimp [stepTableAux]; refine And.intro ih.1 (And.intro (fun j hj => ?_) (fun j h1 h2 => ?_))
    . rw [ih.2.1 j (by omega), array_push_getD]; split; omega; rfl
    . cases Nat.eq_or_lt_of_le h1 with
      | inl heq => rw [<- heq, ih.2.1 i (by omega), array_push_getD, hi]; simp only [ite_true]; rfl
      | inr hlt => exact ih.2.2 j hlt h2

private theorem stepTable_mono (adts : Array AdtDef) (rcc : Bool) {t1 t2 : AdtVarTable} (ht : tableLe t1 t2) :
    tableLe (stepTableAux adts t1 rcc 0 #[] adts.size) (stepTableAux adts t2 rcc 0 #[] adts.size) := by
  have s1 := stepTableAux_spec adts t1 rcc adts.size 0 #[] rfl (Nat.zero_add _)
  have s2 := stepTableAux_spec adts t2 rcc adts.size 0 #[] rfl (Nat.zero_add _)
  have hs1 : (stepTableAux adts t1 rcc 0 #[] adts.size).size = adts.size := s1.1
  have hs2 : (stepTableAux adts t2 rcc 0 #[] adts.size).size = adts.size := s2.1
  refine And.intro (by omega) fun i hi => ?_
  rw [s1.2.2 i (Nat.zero_le i) (by omega), s2.2.2 i (Nat.zero_le i) (by omega)]
  dsimp [stepAdt]
  let a := adts.getD i emptyAdt
  let e0 := (varReplicate a.arityLt .bivar, varReplicate a.arityTy .bivar)
  have h1 := (dmTys rcc a.fields t1 t2 .cov .cov e0 e0 ht (varLe_refl .cov) (entryLe_refl e0)).2
  exact (dmTys rcc a.phantom t1 t2 .cov .cov _ _ ht (varLe_refl .cov) h1).2

private theorem fixTable_postfix (adts : Array AdtDef) (rcc : Bool) :
    forall fuel cur, cur.size = adts.size ->
      tableLe (stepTableAux adts cur rcc 0 #[] adts.size) cur ->
      tableRankAux cur 0 adts.size <= fuel ->
      let res := fixTable adts rcc cur fuel
      res.size = adts.size /\ tableLe res (stepTableAux adts res rcc 0 #[] adts.size)
  | 0, cur, hsz, hle, hrk => by
    have hst := stepTableAux_spec adts cur rcc adts.size 0 #[] rfl (Nat.zero_add _)
    have hrl := tableRankAux_le_eq (stepTableAux adts cur rcc 0 #[] adts.size) cur 0 adts.size
      fun j _ hj => hle.2 j (by have := hle.1; omega)
    have hbeq := hrl.2 (by have := hrl.1; omega)
    dsimp [fixTable]
    refine And.intro hsz (And.intro (by have := hst.1; omega) fun j hj => ?_)
    have heq := beqVarTableAux_eq (stepTableAux adts cur rcc 0 #[] adts.size) cur 0 adts.size hbeq j (Nat.zero_le j) (by omega)
    rw [heq]; exact entryLe_refl _
  | fuel + 1, cur, hsz, hle, hrk => by
    dsimp [fixTable]
    have hst := stepTableAux_spec adts cur rcc adts.size 0 #[] rfl (Nat.zero_add _)
    have hst1 : (stepTableAux adts cur rcc 0 #[] adts.size).size = adts.size := hst.1
    cases hb : beqVarTable (stepTableAux adts cur rcc 0 #[] adts.size) cur with
    | true =>
      dsimp; dsimp [beqVarTable] at hb
      have hszB : (stepTableAux adts cur rcc 0 #[] adts.size).size = cur.size := by omega
      rw [hszB, beq_self_eq_true] at hb; dsimp at hb; rw [hsz] at hb
      refine And.intro hsz (And.intro (by omega) fun j hj => ?_)
      have heq := beqVarTableAux_eq (stepTableAux adts cur rcc 0 #[] adts.size) cur 0 adts.size hb j (Nat.zero_le j) (by omega)
      rw [heq]; exact entryLe_refl _
    | false =>
      dsimp
      have hrl := tableRankAux_le_eq (stepTableAux adts cur rcc 0 #[] adts.size) cur 0 adts.size
        fun j _ hj => hle.2 j (by omega)
      have hlt : tableRankAux (stepTableAux adts cur rcc 0 #[] adts.size) 0 adts.size < tableRankAux cur 0 adts.size := by
        cases Nat.eq_or_lt_of_le hrl.1 with
        | inr h => exact h
        | inl heq =>
          dsimp [beqVarTable] at hb
          have hszB : (stepTableAux adts cur rcc 0 #[] adts.size).size = cur.size := by omega
          rw [hszB, beq_self_eq_true] at hb; dsimp at hb; rw [hsz, hrl.2 heq] at hb; exact Bool.noConfusion hb
      exact fixTable_postfix adts rcc fuel _ hst1 (stepTable_mono adts rcc hle) (by omega)

private theorem repBivar_rank : forall n, listRank (varReplicate n .bivar) = 2 * n
  | 0 => rfl | n + 1 => by dsimp [varReplicate, listRank, varRank]; rw [repBivar_rank n]; omega

private theorem totalParams_shift (adts : Array AdtDef) :
    forall rem i a1 a2, totalParamsAux adts i (a1 + a2) rem = a1 + totalParamsAux adts i a2 rem
  | 0, _, _, _ => rfl
  | rem + 1, i, a1, a2 => by
    dsimp [totalParamsAux]
    rw [Nat.add_assoc a1 a2, Nat.add_assoc a1 (a2 + _)]
    exact totalParams_shift adts rem (i + 1) a1 _

private theorem initRank_eq (adts : Array AdtDef) (t : AdtVarTable)
    (ht : forall j, j < adts.size ->
      t.getD j ([], []) = (varReplicate (adts.getD j emptyAdt).arityLt .bivar, varReplicate (adts.getD j emptyAdt).arityTy .bivar)) :
    forall rem i, i + rem = adts.size -> tableRankAux t i rem = 2 * totalParamsAux adts i 0 rem
  | 0, _, _ => rfl
  | rem + 1, i, h => by
    dsimp [tableRankAux, totalParamsAux]
    rw [ht i (by omega), repBivar_rank, repBivar_rank, Nat.zero_add,
        <- Nat.add_zero ((adts.getD i emptyAdt).arityLt + (adts.getD i emptyAdt).arityTy),
        totalParams_shift, initRank_eq adts t ht rem (i + 1) (by omega)]
    omega

private theorem tysSound_mem (tbl : AdtVarTable) (rcc : Bool) (lB tB : Nat -> Variance) (amb : Variance) :
    forall ts fty, TysVarSoundConst tbl rcc lB tB amb ts -> List.Mem fty ts -> TyVarSound tbl rcc lB tB amb fty
  | [], _, _, h => nomatch h
  | _ :: _, _, hs, List.Mem.head _ => hs.1
  | _ :: ts, fty, hs, List.Mem.tail _ ht => tysSound_mem tbl rcc lB tB amb ts fty hs.2 ht

/-- Every field of every ADT in `P` satisfies `TyVarSound` under `computeAdtVariances P rcc`. -/
theorem computeAdtVariances_field_sound (P : Prog) (rcc : Bool)
    {aid : AdtId} (ha : aid < P.adts.size) {fty : Ty}
    (hf : List.Mem fty (P.adts[aid]'ha).fields) :
    TyVarSound (computeAdtVariances P rcc) rcc
      (adtLtVariance (computeAdtVariances P rcc) aid)
      (adtTyVariance (computeAdtVariances P rcc) aid) .cov fty := by
  have hi := initTableAux_spec P.adts P.adts.size 0 #[] rfl (Nat.zero_add _)
  have hs := stepTableAux_spec P.adts (initTableAux P.adts 0 #[] P.adts.size) rcc P.adts.size 0 #[] rfl (Nat.zero_add _)
  have hle0 : tableLe (stepTableAux P.adts (initTableAux P.adts 0 #[] P.adts.size) rcc 0 #[] P.adts.size)
      (initTableAux P.adts 0 #[] P.adts.size) := by
    have hi1 : (initTableAux P.adts 0 #[] P.adts.size).size = P.adts.size := hi.1
    have hs1 : (stepTableAux P.adts (initTableAux P.adts 0 #[] P.adts.size) rcc 0 #[] P.adts.size).size = P.adts.size := hs.1
    refine And.intro (by omega) fun j hj => ?_
    rw [hs.2.2 j (Nat.zero_le j) (by omega), hi.2.2 j (Nat.zero_le j) (by omega)]
    dsimp [stepAdt]
    let t0 := initTableAux P.adts 0 #[] P.adts.size
    let a := P.adts.getD j emptyAdt
    let e0 := (varReplicate a.arityLt .bivar, varReplicate a.arityTy .bivar)
    let e1 := collectTysConst t0 rcc .cov e0 a.fields
    have d1 := (dmTys rcc a.fields t0 t0 .cov .cov e0 e0 (tableLe_refl t0) (varLe_refl _) (entryLe_refl e0)).1
    have d2 := (dmTys rcc a.phantom t0 t0 .cov .cov e1 e1 (tableLe_refl t0) (varLe_refl _) (entryLe_refl e1)).1
    exact entryLe_trans d2 d1
  have hrk := initRank_eq P.adts (initTableAux P.adts 0 #[] P.adts.size)
    (fun j hj => hi.2.2 j (Nat.zero_le j) hj) P.adts.size 0 (Nat.zero_add _)
  have hfp := fixTable_postfix P.adts rcc (2 * totalParamsAux P.adts 0 0 P.adts.size + 1) _ hi.1 hle0 (by omega)
  have hfp1 : (computeAdtVariances P rcc).size = P.adts.size := hfp.1
  have hstep := stepTableAux_spec P.adts (computeAdtVariances P rcc) rcc P.adts.size 0 #[] rfl (Nat.zero_add _)
  have hrow := hfp.2.2 aid (Eq.subst (motive := fun n => aid < n) hfp1.symm ha)
  have hgetStep : (stepTableAux P.adts (computeAdtVariances P rcc) rcc 0 #[] P.adts.size).getD aid ([], []) =
      stepAdt (computeAdtVariances P rcc) rcc (P.adts.getD aid emptyAdt) := hstep.2.2 aid (Nat.zero_le aid) ha
  dsimp [computeAdtVariances] at hgetStep
  dsimp [computeAdtVariances]
  rw [hgetStep] at hrow
  have hgetAdt : P.adts.getD aid emptyAdt = P.adts[aid]'ha := by simp [Array.getD, ha]
  rw [hgetAdt] at hrow
  let tbl := computeAdtVariances P rcc
  let e0 := (varReplicate (P.adts[aid]'ha).arityLt .bivar, varReplicate (P.adts[aid]'ha).arityTy .bivar)
  let e1 := collectTysConst tbl rcc .cov e0 (P.adts[aid]'ha).fields
  have dph := (dmTys rcc (P.adts[aid]'ha).phantom tbl tbl .cov .cov e1 e1 (tableLe_refl tbl) (varLe_refl _) (entryLe_refl e1)).1
  have hcomb := entryLe_trans hrow dph
  exact tyVarSound_mono hcomb.1.2 hcomb.2.2 .cov fty
    (tysSound_mem tbl rcc _ _ .cov (P.adts[aid]'ha).fields fty (sTys tbl rcc (P.adts[aid]'ha).fields .cov e0) hf)

end MiniRustTy
