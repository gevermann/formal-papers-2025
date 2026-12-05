module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ares Fabregat-Hernández, Javier Palanca,
   Vicent Botti, "Transparent Semantic Spaces: A Categorical Approach to Explainable Word
   Embeddings", arXiv:2508.20701 (v1), https://arxiv.org/abs/2508.20701. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.UnitInterval

/-!
# Core Definitions for Transparent Semantic Spaces (`arXiv:2508.20701v1`)

Shared carriers and definitions for the formalization of Fabregat-Hernández, Palanca, and Botti
(`arXiv:2508.20701v1`):
1. The symmetric monoidal category `([0,1], ≤, *)` on `unitInterval`.
2. Sub-expression posets `TextExpr T` with length grading and empirical occurrence counts.
3. `[0,1]`-enriched syntax categories `SyntaxObj T w` (`\C_T`).
4. Configurations (`Config`, `\Conf`) and probabilistic / row-stochastic matrices (`\P_T`).

## Main declarations

* `Papers.«arxiv-2508.20701».instMonoidalCategoryUnitInterval`: symmetric monoidal structure on
  `unitInterval`.
* `Papers.«arxiv-2508.20701».TextExpr`: contiguous sub-expressions (`n`-grams and `<eos>`) of a
  text `T`.
* `Papers.«arxiv-2508.20701».occCount`: contiguous occurrence count of an expression in `T`.
* `Papers.«arxiv-2508.20701».SyntaxWeights`: valid `[0,1]`-valued conditional extension
  probabilities on `TextExpr T`, canonically instantiated by `empiricalSyntaxWeights`.
* `Papers.«arxiv-2508.20701».SyntaxObj`: wrapper carrying the `EnrichedCategory unitInterval`
  instance.
* `Papers.«arxiv-2508.20701».Config`: configurations `(X, C_X)` forming the category `Conf`.
* `Papers.«arxiv-2508.20701».ProbMatrix`, `Papers.«arxiv-2508.20701».IsRectRowStochastic`:
  `[0,1]`-valued and row-stochastic matrices.

## Source correspondence

* Section 2.1 (`Explainability_W2V.tex:177-225`): `TextExpr`, `eosExpr`, `exprLen`,
  `gradedPiece`, `alexandrovNbhd`, `filteredNbhd`, `filteredNbhdLe`.
* Section 2.2 (`Explainability_W2V.tex:229-290`): `instMonoidalCategoryUnitInterval`,
  `occCount`, `empiricalCondProb`, `SyntaxWeights`, `SyntaxObj`.
* Section 3 (`Explainability_W2V.tex:395-411`): `ProbMatrix`, `IsRectRowStochastic`.
* Section 4 (`Explainability_W2V.tex:581-593`): `Config`, `ConfigHom`.

## Source notes

See `## Formalization Notes` and `## Refuted Key Results` in
`Papers/arxiv-2508.20701/README.md` for formal refutations of downstream claims in Sections 2.3, 3,
and 4.
-/

public section

namespace Papers.arxiv_2508_20701

open CategoryTheory MonoidalCategory

section UnitIntervalMonoidal

/-- Symmetric monoidal category structure on `unitInterval` given by multiplication `a * b` with
monoidal unit `1` and preorder morphisms `a ≤ b`. -/
scoped instance instMonoidalCategoryUnitInterval : MonoidalCategory unitInterval where
  tensorObj a b := a * b
  whiskerLeft a _ _ f := homOfLE (mul_le_mul_of_nonneg_left (leOfHom f) a.2.1)
  whiskerRight f b := homOfLE (mul_le_mul_of_nonneg_right (leOfHom f) b.2.1)
  tensorHom f g :=
    homOfLE (mul_le_mul (leOfHom f) (leOfHom g) unitInterval.nonneg' unitInterval.nonneg')
  tensorUnit := 1
  associator a b c := ⟨homOfLE (mul_assoc a b c).le, homOfLE (mul_assoc a b c).symm.le,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  leftUnitor a := ⟨homOfLE (one_mul a).le, homOfLE (one_mul a).symm.le,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rightUnitor a := ⟨homOfLE (mul_one a).le, homOfLE (mul_one a).symm.le,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Braided monoidal structure on `(unitInterval, ≤, *)`. -/
scoped instance instBraidedCategoryUnitInterval : BraidedCategory unitInterval where
  braiding a b := ⟨homOfLE (mul_comm a b).le, homOfLE (mul_comm a b).symm.le,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  braiding_naturality_left _ _ := Subsingleton.elim _ _
  braiding_naturality_right := by intros; exact Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _

/-- `unitInterval` is a symmetric monoidal category under `≤` and multiplication. -/
scoped instance instSymmetricCategoryUnitInterval : SymmetricCategory unitInterval where
  symmetry _ _ := Subsingleton.elim _ _

@[simp]
lemma unitInterval_tensorObj (a b : unitInterval) : a ⊗ b = a * b := by rfl

@[simp]
lemma unitInterval_tensorUnit : (𝟙_ unitInterval) = 1 := by rfl

end UnitIntervalMonoidal

section Expressions

/-- Contiguous sub-expressions (`n`-grams, together with the empty `<eos>` expression `[]`)
occurring in a text `T : List α`. -/
@[ext]
structure TextExpr {α : Type*} (T : List α) where
  /-- The underlying word list of the expression. -/
  val : List α
  /-- Witness that the expression appears contiguously in `T`. -/
  isInfix : val <:+: T
  deriving DecidableEq

/-- `TextExpr T` is ordered by the sub-expression (`List.IsInfix`) relation. -/
instance instPartialOrderTextExpr {α : Type*} (T : List α) : PartialOrder (TextExpr T) where
  le x y := x.val <:+: y.val
  le_refl x := List.infix_refl x.val
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm x y h₁ h₂ := by
    ext1
    exact List.IsInfix.eq_of_length h₁ (Nat.le_antisymm h₁.length_le h₂.length_le)

@[simp]
lemma textExpr_le_iff {α : Type*} {T : List α} (x y : TextExpr T) :
    x ≤ y ↔ x.val <:+: y.val := by rfl

/-- The `0`-th graded `<eos>` expression `[]` in `TextExpr T`. -/
def eosExpr {α : Type*} (T : List α) : TextExpr T :=
  ⟨[], List.nil_infix⟩

@[simp]
lemma eosExpr_val {α : Type*} (T : List α) : (eosExpr T).val = [] := by rfl

/-- `eosExpr T` is the least element of `TextExpr T`. -/
instance instOrderBotTextExpr {α : Type*} (T : List α) : OrderBot (TextExpr T) where
  bot := eosExpr T
  bot_le x := by
    rw [textExpr_le_iff, eosExpr_val]
    exact List.nil_infix

/-- Length `ℓ(x)` of an expression in `T`. -/
def exprLen {α : Type*} {T : List α} (x : TextExpr T) : ℕ :=
  x.val.length

lemma exprLen_def {α : Type*} {T : List α} (x : TextExpr T) :
    exprLen x = x.val.length := by rfl

@[simp]
lemma exprLen_eos {α : Type*} (T : List α) : exprLen (eosExpr T) = 0 := by rfl

lemma exprLen_mono {α : Type*} {T : List α} : Monotone (exprLen (T := T)) :=
  fun _ _ h => List.IsInfix.length_le h

/-- `TextExpr T` is finite for every finite list `T`. -/
noncomputable instance instFiniteTextExpr {α : Type*} (T : List α) : Finite (TextExpr T) := by
  classical
  have hSub : {l : List α | l <:+: T}.Finite :=
    Set.Finite.subset (List.sublists T).finite_toSet
      (fun _ hl => List.mem_sublists.mpr hl.sublist)
  have : Finite {l : List α // l <:+: T} := hSub.to_subtype
  exact Finite.of_injective
    (fun x : TextExpr T => (⟨x.val, x.isInfix⟩ : {l : List α // l <:+: T}))
    (fun x y h => by cases x; cases y; cases h; rfl)

/-- The `n`-th graded piece `X_T^n` of expressions of length `n`. -/
def gradedPiece {α : Type*} (T : List α) (n : ℕ) : Set (TextExpr T) :=
  {x | exprLen x = n}

@[simp]
lemma mem_gradedPiece {α : Type*} {T : List α} {n : ℕ} {x : TextExpr T} :
    x ∈ gradedPiece T n ↔ exprLen x = n := by rfl

/-- Smallest Alexandrov open neighborhood `U_x = {t ∈ X_T | x ≤ t}` of `x`. -/
def alexandrovNbhd {α : Type*} {T : List α} (x : TextExpr T) : Set (TextExpr T) :=
  Set.Ici x

@[simp]
lemma mem_alexandrovNbhd {α : Type*} {T : List α} {x t : TextExpr T} :
    t ∈ alexandrovNbhd x ↔ x ≤ t := by rfl

/-- Length-filtered neighborhood `U_x^n = {t ∈ X_T | x ≤ t ∧ ℓ(t) = n}`. -/
def filteredNbhd {α : Type*} {T : List α} (x : TextExpr T) (n : ℕ) : Set (TextExpr T) :=
  alexandrovNbhd x ∩ gradedPiece T n

@[simp]
lemma mem_filteredNbhd {α : Type*} {T : List α} {x t : TextExpr T} {n : ℕ} :
    t ∈ filteredNbhd x n ↔ x ≤ t ∧ exprLen t = n := by rfl

/-- Cumulative length-filtered neighborhood `U_x^{\le n}`. -/
def filteredNbhdLe {α : Type*} {T : List α} (x : TextExpr T) (n : ℕ) : Set (TextExpr T) :=
  {t | x ≤ t ∧ exprLen t ≤ n}

@[simp]
lemma mem_filteredNbhdLe {α : Type*} {T : List α} {x t : TextExpr T} {n : ℕ} :
    t ∈ filteredNbhdLe x n ↔ x ≤ t ∧ exprLen t ≤ n := by rfl

end Expressions

section CountsAndSyntax

/-- Number of contiguous occurrences of `x` in `T`. -/
def occCount {α : Type*} [DecidableEq α] (T x : List α) : ℕ :=
  (List.range (T.length + 1 - x.length)).countP (fun i => (T.drop i).take x.length = x)

lemma occCount_def {α : Type*} [DecidableEq α] (T x : List α) :
    occCount T x =
      (List.range (T.length + 1 - x.length)).countP (fun i => (T.drop i).take x.length = x) := by
  rfl

/-- A list `x` is a contiguous infix of `T` iff it has at least one occurrence in `T`. -/
lemma occCount_pos_iff_isInfix {α : Type*} [DecidableEq α] {T x : List α} :
    0 < occCount T x ↔ x <:+: T := by
  rw [occCount_def, List.countP_pos_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    simp only [List.mem_range] at hi
    have htake := decide_eq_true_eq.mp heq
    refine ⟨T.take i, T.drop (i + x.length), ?_⟩
    have hd : T.drop i = x ++ T.drop (i + x.length) := by
      conv_lhs => rw [← List.take_append_drop x.length (T.drop i)]
      rw [htake, List.drop_drop, add_comm]
    rw [List.append_assoc, ← hd, List.take_append_drop]
  · rintro ⟨p, s, hps⟩
    refine ⟨p.length, List.mem_range.mpr ?_, decide_eq_true_eq.mpr ?_⟩
    · have hlen : T.length = p.length + x.length + s.length := by
        simpa [List.length_append, add_assoc] using congrArg List.length hps.symm
      omega
    · have hd : T.drop p.length = x ++ s := by
        rw [← hps, List.append_assoc, List.drop_left]
      rw [hd, List.take_left]

lemma occCount_pos {α : Type*} [DecidableEq α] {T : List α} (x : TextExpr T) :
    0 < occCount T x.val :=
  occCount_pos_iff_isInfix.mpr x.isInfix

/-- Computable decidability of sub-expression order on `TextExpr T`. -/
instance instDecidableLeTextExpr {α : Type*} [DecidableEq α] {T : List α} :
    DecidableRel (· ≤ · : TextExpr T → TextExpr T → Prop) :=
  fun x y => decidable_of_iff (0 < occCount y.val x.val) occCount_pos_iff_isInfix

/-- Occurrence counts are antitone along sub-expressions: if `x <:+: y`, then every occurrence of
`y` in `T` embeds injectively into an occurrence of `x` in `T`. -/
lemma occCount_le_of_isInfix {α : Type*} [DecidableEq α] {T x y : List α}
    (hxy : x <:+: y) : occCount T y ≤ occCount T x := by
  rcases hxy with ⟨p, s, rfl⟩
  let rY := List.range (T.length + 1 - (p ++ x ++ s).length)
  let rX := List.range (T.length + 1 - x.length)
  let pY : ℕ → Bool := fun i => decide ((T.drop i).take (p ++ x ++ s).length = p ++ x ++ s)
  let pX : ℕ → Bool := fun j => decide ((T.drop j).take x.length = x)
  change rY.countP pY ≤ rX.countP pX
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hinj : Function.Injective (fun i : ℕ => i + p.length) := fun _ _ h => Nat.add_right_cancel h
  have hsub : ∀ j ∈ (rY.filter pY).map (· + p.length), j ∈ rX.filter pX := by
    intro j hj
    rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
    rcases List.mem_filter.mp hi with ⟨hiR, hip⟩
    have hi_lt : i < T.length + 1 - (p ++ x ++ s).length := List.mem_range.mp hiR
    have heq : (T.drop i).take (p ++ x ++ s).length = p ++ x ++ s := decide_eq_true_eq.mp hip
    have hlen_y : (p ++ x ++ s).length = p.length + x.length + s.length := by
      simp [List.length_append, add_assoc]
    have hx_range : i + p.length < T.length + 1 - x.length := by
      rw [hlen_y] at hi_lt
      omega
    have hdrop_take : (T.drop (i + p.length)).take x.length = x := by
      have hd := congrArg (fun l => (l.drop p.length).take x.length) heq
      have hlhs : ((T.drop i).take (p ++ x ++ s).length).drop p.length =
          (T.drop (i + p.length)).take (x.length + s.length) := by
        rw [List.drop_take, List.drop_drop, add_comm]
        congr 2
        rw [hlen_y]
        omega
      have hrhs : (p ++ x ++ s).drop p.length = x ++ s := by
        rw [List.append_assoc, List.drop_left]
      rw [hlhs, hrhs, List.take_take, min_eq_left (Nat.le_add_right _ _), List.take_left] at hd
      exact hd
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hx_range, decide_eq_true_eq.mpr hdrop_take⟩
  have hnodup : ((rY.filter pY).map (· + p.length)).Nodup :=
    (List.nodup_range.filter pY).map hinj
  calc (rY.filter pY).length
      = ((rY.filter pY).map (· + p.length)).length := (List.length_map _).symm
    _ = ((rY.filter pY).map (· + p.length)).toFinset.card :=
        (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (rX.filter pX).toFinset.card :=
        Finset.card_le_card (fun j hj =>
          List.mem_toFinset.mpr (hsub j (List.mem_toFinset.mp hj)))
    _ ≤ (rX.filter pX).length := List.toFinset_card_le _

/-- Empirical conditional probability `p(y | x) = C(y) / C(x)` if `x ≤ y`, else `0`, in `[0,1]`. -/
noncomputable def empiricalCondProb {α : Type*} [DecidableEq α] {T : List α}
    (y x : TextExpr T) : unitInterval :=
  if h : x ≤ y then
    ⟨(occCount T y.val : ℝ) / (occCount T x.val : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.mpr (occCount_le_of_isInfix h)) (Nat.cast_nonneg _)⟩
  else 0

lemma empiricalCondProb_def {α : Type*} [DecidableEq α] {T : List α} (y x : TextExpr T) :
    empiricalCondProb y x =
      if h : x ≤ y then
        ⟨(occCount T y.val : ℝ) / (occCount T x.val : ℝ),
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          div_le_one_of_le₀ (Nat.cast_le.mpr (occCount_le_of_isInfix h)) (Nat.cast_nonneg _)⟩
      else 0 := by rfl

lemma empiricalCondProb_of_le {α : Type*} [DecidableEq α] {T : List α} {x y : TextExpr T}
    (h : x ≤ y) :
    (empiricalCondProb y x : ℝ) = (occCount T y.val : ℝ) / (occCount T x.val : ℝ) := by
  simp [empiricalCondProb_def, h]

@[simp]
lemma empiricalCondProb_of_not_le {α : Type*} [DecidableEq α] {T : List α} {x y : TextExpr T}
    (h : ¬ x ≤ y) : empiricalCondProb y x = 0 := by
  simp [empiricalCondProb_def, h]

@[simp]
lemma empiricalCondProb_self {α : Type*} [DecidableEq α] {T : List α} (x : TextExpr T) :
    empiricalCondProb x x = 1 := by
  ext
  have hpos : (0 : ℝ) < occCount T x.val := Nat.cast_pos.mpr (occCount_pos x)
  simp [empiricalCondProb_of_le (le_refl x), div_self hpos.ne']

lemma empiricalCondProb_mul_le {α : Type*} [DecidableEq α] {T : List α}
    (x y z : TextExpr T) :
    empiricalCondProb y x * empiricalCondProb z y ≤ empiricalCondProb z x := by
  change ((empiricalCondProb y x * empiricalCondProb z y : unitInterval) : ℝ) ≤
    (empiricalCondProb z x : ℝ)
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · have hxz : x ≤ z := hxy.trans hyz
      have hcy : (occCount T y.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr (occCount_pos y)).ne'
      simp only [Set.Icc.coe_mul, empiricalCondProb_of_le hxy, empiricalCondProb_of_le hyz,
        empiricalCondProb_of_le hxz]
      rw [mul_comm, div_mul_div_cancel₀ hcy]
    · simp only [empiricalCondProb_of_not_le hyz, mul_zero, Set.Icc.coe_zero]
      exact unitInterval.nonneg _
  · simp only [empiricalCondProb_of_not_le hxy, zero_mul, Set.Icc.coe_zero]
    exact unitInterval.nonneg _

/-- A valid `[0,1]`-valued conditional extension probability assignment on `TextExpr T`. -/
@[ext]
structure SyntaxWeights {α : Type*} (T : List α) where
  /-- `hom x y` is the conditional probability `p(y | x)` when `x ≤ y`, and `0` otherwise. -/
  hom : TextExpr T → TextExpr T → unitInterval
  /-- Reflexive self-conditioning equals `1`. -/
  hom_self : ∀ x, hom x x = 1
  /-- Non-extensions receive probability `0`. -/
  hom_zero_of_not_le : ∀ {x y}, ¬ x ≤ y → hom x y = 0
  /-- Enriched composition inequality `p(y | x) * p(z | y) ≤ p(z | x)`. -/
  hom_mul_le : ∀ x y z, hom x y * hom y z ≤ hom x z

/-- Canonical empirical syntax weights from occurrence counts in `T`. -/
noncomputable def empiricalSyntaxWeights {α : Type*} [DecidableEq α] (T : List α) :
    SyntaxWeights T where
  hom x y := empiricalCondProb y x
  hom_self := empiricalCondProb_self
  hom_zero_of_not_le h := empiricalCondProb_of_not_le h
  hom_mul_le := empiricalCondProb_mul_le

@[simp]
lemma empiricalSyntaxWeights_hom {α : Type*} [DecidableEq α] (T : List α) (x y : TextExpr T) :
    (empiricalSyntaxWeights T).hom x y = empiricalCondProb y x := by rfl

/-- Objects of the `[0,1]`-enriched syntax category `\C_T` for weights `w`. -/
@[ext]
structure SyntaxObj {α : Type*} (T : List α) (w : SyntaxWeights T) where
  /-- Underlying sub-expression in `TextExpr T`. -/
  val : TextExpr T

/-- `\C_T` is enriched over `(unitInterval, ≤, *)`. -/
scoped instance instEnrichedCategorySyntaxObj {α : Type*} (T : List α) (w : SyntaxWeights T) :
    EnrichedCategory unitInterval (SyntaxObj T w) where
  Hom x y := w.hom x.val y.val
  id x := homOfLE (w.hom_self x.val).symm.le
  comp x y z := homOfLE (w.hom_mul_le x.val y.val z.val)
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

@[simp]
lemma syntaxObj_eHom {α : Type*} {T : List α} {w : SyntaxWeights T}
    (x y : SyntaxObj T w) : (x ⟶[unitInterval] y) = w.hom x.val y.val := by rfl

end CountsAndSyntax

section Configurations

universe u

/-- A configuration `(X, C_X)` consists of a pseudometric space `X` and a finite subset
`C_X ⊆ X` of points. -/
structure Config : Type (u + 1) where
  /-- Underlying pseudometric space. -/
  carrier : Type u
  /-- Pseudometric structure on `carrier`. -/
  [pseudoMetric : PseudoMetricSpace carrier]
  /-- Distinguished finite set of embedded points `C_X`. -/
  points : Set carrier
  /-- Finiteness of `C_X`. -/
  finitePoints : points.Finite

/-- Canonical pseudometric instance on `X.carrier` inside `Papers.«arxiv-2508.20701»`. -/
scoped instance instPseudoMetricSpaceConfigCarrier (X : Config.{u}) :
    PseudoMetricSpace X.carrier := X.pseudoMetric

/-- Morphisms in `Conf`: continuous maps preserving the distinguished point sets. -/
@[ext]
structure ConfigHom (X Y : Config.{u}) : Type u where
  /-- Continuous map between the underlying pseudometric spaces. -/
  toFun : C(X.carrier, Y.carrier)
  /-- Preservation of the configuration set `f '' C_X ⊆ C_Y`. -/
  mapsTo : Set.MapsTo toFun X.points Y.points

/-- `Conf` forms a category under continuous-map composition. -/
instance instCategoryConfig : Category Config.{u} where
  Hom := ConfigHom
  id X := ⟨ContinuousMap.id X.carrier, fun _ hx => hx⟩
  comp f g := ⟨g.toFun.comp f.toFun, g.mapsTo.comp f.mapsTo⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

@[simp]
lemma configHom_id_toFun (X : Config.{u}) :
    (𝟙 X : ConfigHom X X).toFun = ContinuousMap.id X.carrier := by rfl

@[simp]
lemma configHom_comp_toFun {X Y Z : Config.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun.comp f.toFun := by rfl

end Configurations

section Matrices

/-- A probabilistic matrix `M : X → Y → ℝ` has every entry in `[0, 1]`. -/
@[ext]
structure ProbMatrix (X Y : Type*) where
  /-- Underlying matrix of transition probabilities `M x y`. -/
  toMatrix : Matrix X Y ℝ
  /-- Lower bound `0 ≤ M x y`. -/
  nonneg : ∀ x y, 0 ≤ toMatrix x y
  /-- Upper bound `M x y ≤ 1`. -/
  le_one : ∀ x y, toMatrix x y ≤ 1

/-- A rectangular row-stochastic matrix `M : Matrix X Y ℝ` has nonnegative entries and row sums
equal to `1`. -/
def IsRectRowStochastic {X Y : Type*} [Fintype Y] (M : Matrix X Y ℝ) : Prop :=
  (∀ x y, 0 ≤ M x y) ∧ (∀ x, ∑ y, M x y = 1)

lemma isRectRowStochastic_def {X Y : Type*} [Fintype Y] (M : Matrix X Y ℝ) :
    IsRectRowStochastic M = ((∀ x y, 0 ≤ M x y) ∧ (∀ x, ∑ y, M x y = 1)) := by rfl

lemma isRectRowStochastic_iff {X Y : Type*} [Fintype Y] (M : Matrix X Y ℝ) :
    IsRectRowStochastic M ↔ (∀ x y, 0 ≤ M x y) ∧ (∀ x, ∑ y, M x y = 1) := by rfl

/-- Square `IsRectRowStochastic` agrees with Mathlib's `Matrix.rowStochastic`. -/
lemma isRectRowStochastic_iff_mem_rowStochastic {X : Type*} [Fintype X] [DecidableEq X]
    (M : Matrix X X ℝ) : IsRectRowStochastic M ↔ M ∈ Matrix.rowStochastic ℝ X := by
  rw [isRectRowStochastic_iff, Matrix.mem_rowStochastic_iff_sum]

/-- Every row-stochastic matrix has entries in `[0, 1]`. -/
lemma isRectRowStochastic_le_one {X Y : Type*} [Fintype Y] {M : Matrix X Y ℝ}
    (hM : IsRectRowStochastic M) (x : X) (y : Y) : M x y ≤ 1 := by
  have hle : M x y ≤ ∑ y', M x y' :=
    Finset.single_le_sum (fun y' _ => hM.1 x y') (Finset.mem_univ y)
  linarith [hM.2 x]

/-- Coerce a rectangular row-stochastic matrix to a `ProbMatrix`. -/
def toProbMatrix {X Y : Type*} [Fintype Y] (M : Matrix X Y ℝ)
    (hM : IsRectRowStochastic M) : ProbMatrix X Y where
  toMatrix := M
  nonneg := hM.1
  le_one := isRectRowStochastic_le_one hM

@[simp]
lemma toProbMatrix_toMatrix {X Y : Type*} [Fintype Y] (M : Matrix X Y ℝ)
    (hM : IsRectRowStochastic M) : (toProbMatrix M hM).toMatrix = M := by rfl

end Matrices

end Papers.arxiv_2508_20701
