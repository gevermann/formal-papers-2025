module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Gemaledin, Iusuf Gemaledin, "An
   Elementary Expository Study: From Metric Spaces to Hilbert Spaces", arXiv:2510.24997,
   https://arxiv.org/abs/2510.24997. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.MooreSmithNet
public import PaperLib.Topology.UniformSpace.Premetric
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Pseudo-Metric Spaces (Section 4)

Formalization of Section 4 (*Pseudo-Metric Spaces*, `main.tex` lines 483–609) of Ismail Gemaledin
and Iusuf Gemaledin, *An Elementary Expository Study: From Metric Spaces to Hilbert Spaces*
(`arXiv:2510.24997`), under standard Lean axioms.

## Main declarations

- `IsPseudoMetric`, `pseudoMetricSpaceOfIsPseudoMetric`, `isPseudoMetric_dist`:
  pseudometric axioms on a real-valued distance function (reusing the canonical
  `QuasiUniformity.IsPseudometric` predicate from `PaperLib.Topology.UniformSpace.Premetric`)
  and canonical bridge to `PseudoMetricSpace`.
- `zeroPseudoDist`, `zeroPseudoMetricSpace`, `fstCoordDist`, `fstCoordPseudoMetricSpace`,
  `listHeadDist`, `listHeadPseudoMetricSpace`, `headCharDist`, `headCharPseudoMetricSpace`:
  the trivial zero pseudometric (inducing the indiscrete topology `⊤`), the single-coordinate
  pseudometric `|x 0 - y 0|` on `Fin n → ℝ`, and the first-character pseudometric on finite lists
  and strings, each with witnesses showing failure of point separation.
- `infDist_eq_sInf_of_nonempty`, `infDist_fstCoord2_yAxis`,
  `exists_notMem_infDist_zero_fstCoord2`, `exists_notMem_infDist_zero_real_open`,
  `infDist_zero_iff_mem_closure`: distance to a subset via `Metric.infDist`, evaluation
  `Metric.infDist x {y | y 0 = 0} = |x 0|` on `Fin 2 → ℝ`, a point outside `{![0, 0]}` at zero
  distance, and the real-line open-interval counterexample showing `Metric.infDist x A = 0`
  characterizes `x ∈ closure A` rather than `x ∈ A` even in strict metric spaces.
- `pseudoMetric_firstCountable`, `pseudoMetric_secondCountable_iff_separable`: countability axioms
  for pseudometric spaces.
- `isNetTendsto_iff_tendsto_dist_zero`, `isNetTendsto_iff_forall_dist_lt`: characterization of
  Moore--Smith net convergence in pseudometric spaces via `dist (x d) a → 0`.
- `boundedPseudoDist`, `boundedPseudoMetricSpace`, `boundedPseudoMetricSpace_ediam_univ_le_one`,
  `boundedPseudoMetricSpace_toTopologicalSpace`: diameter via `Metric.ediam`/`Metric.diam`, witness
  that finite diameter is not topologically invariant, and the bounded pseudometric
  `min 1 (dist x y)` inducing the same topology.
- `prodPseudoDist`, `prodPseudoMetricSpace`, `prodPseudoMetricSpace_toTopologicalSpace`:
  countable product pseudometric `∑' n, 2⁻¹ ^ n * dist (x n) (y n)` for spaces of diameter at
  most `1`, proving agreement with `Pi.topologicalSpace`.
- `IsPseudoIsometry`, `isPseudoIsometry_iff_isometry`, `collapseTail_isPseudoIsometry`,
  `fstCoordProj_isPseudoIsometry`: pseudometric isometries and explicit non-injective examples.
- `distZeroRel`, `distZeroSetoid`, `metricQuotientEquiv`, `distZeroQuotientMetricSpace`,
  `metricQuotient_dist_eq_sInf`: metric quotient
  `Quotient (distZeroSetoid X) ≃ SeparationQuotient X` and its `MetricSpace` distance formula.

## Source correspondence

- `main.tex` (Section 4, lines 483–609):
  - Definition (L487, L504) and Remark (L500): `IsPseudoMetric`, `isPseudoMetric_of_axioms`,
    `pseudoMetricSpaceOfIsPseudoMetric`, `isPseudoMetric_dist`, `isPseudoMetric_of_metricSpace`.
  - Example (L508): `zeroPseudoDist`, `zeroPseudoMetricSpace`,
    `zeroPseudoMetricSpace_toTopologicalSpace`, `zeroPseudoMetricSpace_not_metric`.
  - Example (L512): `fstCoordDist`, `fstCoordPseudoMetricSpace`, `fstCoordDist_fin3_witness`,
    `fstCoordPseudoMetricSpace_fin3_not_metric`.
  - Example (L520): `listHeadDist`, `listHeadPseudoMetricSpace`,
    `listHeadPseudoMetricSpace_not_metric`, `headCharDist`, `headCharPseudoMetricSpace`,
    `headCharDist_witness`, `headCharPseudoMetricSpace_not_metric`.
  - Definition (L530), Example (L537), Remark (L541): `isGLB_infDist_of_nonempty`,
    `infDist_eq_sInf_of_nonempty`, `infDist_fstCoord2_yAxis`,
    `exists_notMem_infDist_zero_fstCoord2`, `exists_notMem_infDist_zero_real_open`,
    `infDist_zero_iff_mem_closure`.
  - Theorem (L545): `pseudoMetric_firstCountable`, `pseudoMetric_secondCountable_iff_separable`.
  - Theorem (L549): `isNetTendsto_iff_tendsto_dist_zero`, `isNetTendsto_iff_isNetTendsto_dist_zero`,
    `isNetTendsto_iff_forall_dist_lt`.
  - Definition (L553), Remark (L561): `ediam_eq_iSup`, `ediam_eq_top_iff_not_isBounded`,
    `isLUB_diam_of_nonempty_isBounded`, `pseudoMetric_diam_eq_sSup_of_nonempty_isBounded`,
    `not_isBounded_univ_real`, `finite_diam_not_topological_invariant`.
  - Theorem (L565), Remark (L569): `boundedPseudoDist`, `isPseudoMetric_boundedPseudoDist`,
    `boundedPseudoMetricSpace`, `boundedPseudoMetricSpace_ediam_univ_le_one`,
    `boundedPseudoMetricSpace_isBounded_univ`, `boundedPseudoMetricSpace_diam_univ_le_one`,
    `boundedPseudoMetricSpace_toUniformSpace`, `boundedPseudoMetricSpace_toTopologicalSpace`.
  - Theorem (L573): `prodPseudoDist`, `dist_le_one_of_ediam_univ_le_one`, `summable_prodPseudoDist`,
    `isPseudoMetric_prodPseudoDist`, `prodPseudoMetricSpace`,
    `prodPseudoMetricSpace_toUniformSpace`, `prodPseudoMetricSpace_toTopologicalSpace`.
  - Definition (L581), Remark (L588): `IsPseudoIsometry`, `isPseudoIsometry_iff_isometry`,
    `IsPseudoIsometry.diam_image`, `IsPseudoIsometry.isBounded_image`,
    `collapseTail_isPseudoIsometry`, `collapseTail_not_injective`, `fstCoordProj_isPseudoIsometry`,
    `fstCoordProj_not_injective`.
  - Definition (L592), Remark (L604): `distZeroRel`, `distZeroSetoid`, `metricQuotientEquiv`,
    `metricQuotient_dist_eq_sInf`, `metricQuotient_dist_eq_sInf'`, `metricQuotient_metricSpace`,
    `isometry_separationQuotient_mk`, `separationQuotient_mk_surjective_isometry`,
    `distZeroQuotientMetricSpace`, `metricQuotientEquiv_isometryEquiv`.

## Formalization Notes

- Remark (`main.tex` L541–543) states that "unlike in strict metric spaces, a point `x` with
  `D(A, x) = 0` might not belong to `A`". In strict metric spaces this implication also fails for
  non-closed subsets: `exists_notMem_infDist_zero_real_open` exhibits `0 ∉ Set.Ioo (0 : ℝ) 1` with
  `Metric.infDist (0 : ℝ) (Set.Ioo (0 : ℝ) 1) = 0`. The exact criterion is
  `infDist_zero_iff_mem_closure` (`Metric.infDist x A = 0 ↔ x ∈ closure A`), so `x ∈ A` requires
  `A` to be closed (in particular a singleton in a strict metric space).
-/

@[expose] public section

namespace Papers.arxiv_2510_24997

open Set Filter Topology

/-! ### Pseudometrics and pseudometric spaces -/

section PseudoMetricDefs

variable {X : Type*}

/-- A real-valued function `d : X → X → ℝ` is a pseudometric if it is nonnegative, vanishes on the
diagonal, is symmetric, and satisfies the triangle inequality. Transparent alias for the canonical
`QuasiUniformity.IsPseudometric` predicate. -/
abbrev IsPseudoMetric (d : X → X → ℝ) : Prop :=
  QuasiUniformity.IsPseudometric d

@[grind =]
theorem isPseudoMetric_iff {d : X → X → ℝ} :
    IsPseudoMetric d ↔
      (∀ x y : X, 0 ≤ d x y) ∧ (∀ x : X, d x x = 0) ∧ (∀ x y : X, d x y = d y x) ∧
        (∀ x y z : X, d x z ≤ d x y + d y z) :=
  ⟨fun ⟨⟨⟨hnn, hself⟩, htri⟩, hcomm⟩ ↦ ⟨hnn, hself, hcomm, htri⟩,
    fun ⟨hnn, hself, hcomm, htri⟩ ↦ ⟨⟨⟨hnn, hself⟩, htri⟩, hcomm⟩⟩

/-- Nonnegativity extracted from `IsPseudoMetric`. -/
theorem IsPseudoMetric.nonneg {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y : X) : 0 ≤ d x y :=
  hd.isQuasiPseudometric.isPremetric.nonneg x y

/-- Zero-on-diagonal property extracted from `IsPseudoMetric`. -/
theorem IsPseudoMetric.self {d : X → X → ℝ} (hd : IsPseudoMetric d) (x : X) : d x x = 0 :=
  hd.isQuasiPseudometric.isPremetric.self x

/-- Symmetry extracted from `IsPseudoMetric`. -/
theorem IsPseudoMetric.comm {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y : X) :
    d x y = d y x :=
  hd.symm x y

/-- Triangle inequality extracted from `IsPseudoMetric`. -/
theorem IsPseudoMetric.triangle {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y z : X) :
    d x z ≤ d x y + d y z :=
  hd.isQuasiPseudometric.triangle x y z

/-- Nonnegativity follows automatically from vanishing on the diagonal, symmetry, and the triangle
inequality. -/
theorem isPseudoMetric_of_axioms {d : X → X → ℝ} (hself : ∀ x : X, d x x = 0)
    (hcomm : ∀ x y : X, d x y = d y x) (htri : ∀ x y z : X, d x z ≤ d x y + d y z) :
    IsPseudoMetric d := by
  refine isPseudoMetric_iff.mpr ⟨fun x y ↦ ?_, hself, hcomm, htri⟩
  have htwo : 0 ≤ 2 * d x y := by
    calc
      0 = d x x := (hself x).symm
      _ ≤ d x y + d y x := htri x y x
      _ = 2 * d x y := by rw [two_mul, hcomm]
  linarith

/-- Canonical `PseudoMetricSpace` structure constructed from a pseudometric `d : X → X → ℝ`. -/
@[instance_reducible]
noncomputable def pseudoMetricSpaceOfIsPseudoMetric (d : X → X → ℝ) (hd : IsPseudoMetric d) :
    PseudoMetricSpace X where
  dist := d
  dist_self := hd.self
  dist_comm := hd.comm
  dist_triangle := hd.triangle

/-- The distance function of `pseudoMetricSpaceOfIsPseudoMetric d hd` is definitionally `d`. -/
@[simp]
theorem dist_pseudoMetricSpaceOfIsPseudoMetric {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y : X) :
    @dist X (pseudoMetricSpaceOfIsPseudoMetric d hd).toDist x y = d x y :=
  rfl

/-- Compatibility bridge constructing a `PseudoMetricSpace` whose topology definitionally matches
a pre-existing `TopologicalSpace` structure. -/
@[instance_reducible]
noncomputable def pseudoMetricSpaceOfIsPseudoMetricTopology [TopologicalSpace X]
    (d : X → X → ℝ) (hd : IsPseudoMetric d)
    (hopen : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y : X, d x y < ε → y ∈ s) :
    PseudoMetricSpace X :=
  PseudoMetricSpace.ofDistTopology d hd.self hd.comm hd.triangle hopen

/-- The distance function of any `PseudoMetricSpace` satisfies `IsPseudoMetric`. -/
theorem isPseudoMetric_dist (X : Type*) [PseudoMetricSpace X] :
    IsPseudoMetric (dist : X → X → ℝ) :=
  QuasiUniformity.isPseudometric_dist X

/-- Every `MetricSpace` yields a `PseudoMetricSpace` whose distance satisfies `IsPseudoMetric`. -/
theorem isPseudoMetric_of_metricSpace (X : Type*) [MetricSpace X] :
    IsPseudoMetric (dist : X → X → ℝ) :=
  isPseudoMetric_dist X

end PseudoMetricDefs

/-! ### Concrete pseudometric examples -/

section ZeroPseudoMetric

variable {X : Type*}

/-- The trivial zero pseudometric assigning distance `0` to every pair of points. -/
def zeroPseudoDist (_ _ : X) : ℝ := 0

@[simp]
theorem zeroPseudoDist_apply (x y : X) : zeroPseudoDist x y = 0 :=
  rfl

/-- The zero distance function is a pseudometric on any type `X`. -/
theorem isPseudoMetric_zeroPseudoDist (X : Type*) :
    IsPseudoMetric (zeroPseudoDist (X := X)) :=
  isPseudoMetric_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num⟩

/-- The trivial zero pseudometric space structure on `X`. -/
@[instance_reducible]
noncomputable def zeroPseudoMetricSpace (X : Type*) : PseudoMetricSpace X :=
  pseudoMetricSpaceOfIsPseudoMetric zeroPseudoDist (isPseudoMetric_zeroPseudoDist X)

/-- Every nonempty open set in `zeroPseudoMetricSpace X` equals `Set.univ`, so it induces the
indiscrete topology `⊤`. -/
theorem zeroPseudoMetricSpace_toTopologicalSpace (X : Type*) :
    (zeroPseudoMetricSpace X).toUniformSpace.toTopologicalSpace = ⊤ := by
  let pm := zeroPseudoMetricSpace X
  refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
  rw [TopologicalSpace.isOpen_top_iff]
  constructor
  · intro hs
    by_cases hne : s.Nonempty
    · right
      ext y
      simp only [Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := hne
      obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff X pm s).mp hs x hx
      exact hball (by simpa [Metric.mem_ball, pm, zeroPseudoMetricSpace] using hε)
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | rfl)
    · exact @isOpen_empty X pm.toUniformSpace.toTopologicalSpace
    · exact @isOpen_univ X pm.toUniformSpace.toTopologicalSpace

/-- `zeroPseudoMetricSpace X` carries an `IndiscreteTopology`. -/
theorem zeroPseudoMetricSpace_indiscreteTopology (X : Type*) :
    @IndiscreteTopology X (zeroPseudoMetricSpace X).toUniformSpace.toTopologicalSpace :=
  @IndiscreteTopology.mk X (zeroPseudoMetricSpace X).toUniformSpace.toTopologicalSpace
    (zeroPseudoMetricSpace_toTopologicalSpace X)

/-- Whenever `X` has at least two distinct points, `zeroPseudoDist` fails definiteness. -/
theorem zeroPseudoDist_not_metric_of_exists_ne (h : ∃ x y : X, x ≠ y) :
    ¬ (∀ x y : X, zeroPseudoDist x y = 0 → x = y) := by
  rintro hdef
  obtain ⟨x, y, hne⟩ := h
  exact hne (hdef x y rfl)

/-- On any nontrivial type `X`, `zeroPseudoMetricSpace X` is not induced by any `MetricSpace`. -/
theorem zeroPseudoMetricSpace_not_metric [Nontrivial X] :
    ¬ ∃ m : MetricSpace X, m.toPseudoMetricSpace = zeroPseudoMetricSpace X := by
  rintro ⟨m, hm⟩
  obtain ⟨x, y, hne⟩ := exists_pair_ne X
  have hdist : @dist X m.toPseudoMetricSpace.toDist x y = 0 := by
    rw [hm]
    rfl
  exact hne (@eq_of_dist_eq_zero X m x y hdist)

end ZeroPseudoMetric

section FstCoordPseudoMetric

/-- The single-coordinate pseudometric on `Fin n → ℝ` (`n ≠ 0`) given by `|x 0 - y 0|`. -/
def fstCoordDist {n : ℕ} [NeZero n] (x y : Fin n → ℝ) : ℝ :=
  |x 0 - y 0|

@[simp]
theorem fstCoordDist_apply {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    fstCoordDist x y = |x 0 - y 0| :=
  rfl

/-- `fstCoordDist` satisfies the pseudometric axioms on `Fin n → ℝ` whenever `n ≠ 0`. -/
theorem isPseudoMetric_fstCoordDist (n : ℕ) [NeZero n] :
    IsPseudoMetric (fstCoordDist (n := n)) :=
  isPseudoMetric_iff.mpr ⟨fun _ _ ↦ abs_nonneg _, fun x ↦ by simp, fun _ _ ↦ abs_sub_comm _ _,
    fun _ _ _ ↦ abs_sub_le _ _ _⟩

/-- The `PseudoMetricSpace` on `Fin n → ℝ` (`n ≠ 0`) induced by `fstCoordDist`. -/
@[instance_reducible]
noncomputable def fstCoordPseudoMetricSpace (n : ℕ) [NeZero n] : PseudoMetricSpace (Fin n → ℝ) :=
  pseudoMetricSpaceOfIsPseudoMetric fstCoordDist (isPseudoMetric_fstCoordDist n)

/-- On `Fin 3 → ℝ`, distinct vectors `![0, 0, 0]` and `![0, 1, 0]` have zero `fstCoordDist`. -/
theorem fstCoordDist_fin3_witness :
    (![0, 0, 0] : Fin 3 → ℝ) ≠ ![0, 1, 0] ∧
      fstCoordDist (![0, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] = 0 := by
  refine ⟨fun h ↦ ?_, by simp⟩
  have h1 : (0 : ℝ) = 1 := congrFun h 1
  norm_num at h1

/-- `fstCoordPseudoMetricSpace 3` is not induced by any `MetricSpace` on `Fin 3 → ℝ`. -/
theorem fstCoordPseudoMetricSpace_fin3_not_metric :
    ¬ ∃ m : MetricSpace (Fin 3 → ℝ), m.toPseudoMetricSpace = fstCoordPseudoMetricSpace 3 := by
  rintro ⟨m, hm⟩
  obtain ⟨hne, hdist0⟩ := fstCoordDist_fin3_witness
  have hdist : @dist (Fin 3 → ℝ) m.toPseudoMetricSpace.toDist ![0, 0, 0] ![0, 1, 0] = 0 := by
    rw [hm]
    exact hdist0
  exact hne (@eq_of_dist_eq_zero _ m _ _ hdist)

end FstCoordPseudoMetric

section StringHeadPseudoMetric

/-- Prefix-element pseudometric on finite lists over an alphabet `α`: `0` if `s₁.head? = s₂.head?`
and `1` otherwise. -/
def listHeadDist {α : Type*} [DecidableEq α] (s₁ s₂ : List α) : ℝ :=
  if s₁.head? = s₂.head? then 0 else 1

theorem listHeadDist_def {α : Type*} [DecidableEq α] (s₁ s₂ : List α) :
    listHeadDist s₁ s₂ = if s₁.head? = s₂.head? then 0 else 1 :=
  rfl

@[simp]
theorem listHeadDist_self {α : Type*} [DecidableEq α] (s : List α) : listHeadDist s s = 0 := by
  simp [listHeadDist]

/-- `listHeadDist` satisfies all pseudometric axioms on `List α`. -/
theorem isPseudoMetric_listHeadDist {α : Type*} [DecidableEq α] :
    IsPseudoMetric (listHeadDist (α := α)) := by
  refine isPseudoMetric_iff.mpr ⟨fun s₁ s₂ ↦ ?_, listHeadDist_self, fun s₁ s₂ ↦ ?_,
    fun s₁ s₂ s₃ ↦ ?_⟩
  · unfold listHeadDist
    split_ifs <;> norm_num
  · simp only [listHeadDist, eq_comm]
  · by_cases h12 : s₁.head? = s₂.head? <;> by_cases h23 : s₂.head? = s₃.head? <;>
      simp [listHeadDist, *]
    split_ifs <;> norm_num

/-- The `PseudoMetricSpace` on `List α` induced by `listHeadDist`. -/
@[instance_reducible]
noncomputable def listHeadPseudoMetricSpace (α : Type*) [DecidableEq α] :
    PseudoMetricSpace (List α) :=
  pseudoMetricSpaceOfIsPseudoMetric listHeadDist isPseudoMetric_listHeadDist

/-- First-character pseudometric on `String`: `0` if the leading characters (as `Option Char`)
agree, and `1` otherwise. -/
def headCharDist (s₁ s₂ : String) : ℝ :=
  if s₁.toList.head? = s₂.toList.head? then 0 else 1

theorem headCharDist_def (s₁ s₂ : String) :
    headCharDist s₁ s₂ = if s₁.toList.head? = s₂.toList.head? then 0 else 1 :=
  rfl

@[simp]
theorem headCharDist_self (s : String) : headCharDist s s = 0 := by
  simp [headCharDist]

/-- `headCharDist` satisfies all pseudometric axioms on `String`. -/
theorem isPseudoMetric_headCharDist : IsPseudoMetric headCharDist := by
  refine isPseudoMetric_iff.mpr ⟨fun s₁ s₂ ↦ ?_, headCharDist_self, fun s₁ s₂ ↦ ?_,
    fun s₁ s₂ s₃ ↦ ?_⟩
  · exact (isPseudoMetric_listHeadDist (α := Char)).nonneg s₁.toList s₂.toList
  · exact (isPseudoMetric_listHeadDist (α := Char)).comm s₁.toList s₂.toList
  · exact (isPseudoMetric_listHeadDist (α := Char)).triangle s₁.toList s₂.toList s₃.toList

/-- The `PseudoMetricSpace` on `String` induced by `headCharDist`. -/
@[instance_reducible]
noncomputable def headCharPseudoMetricSpace : PseudoMetricSpace String :=
  pseudoMetricSpaceOfIsPseudoMetric headCharDist isPseudoMetric_headCharDist

/-- Distinct strings `"ab"` and `"ac"` share their first character and have zero `headCharDist`. -/
theorem headCharDist_witness :
    ("ab" : String) ≠ "ac" ∧ headCharDist "ab" "ac" = 0 := by
  constructor
  · decide
  · simp [headCharDist]

/-- `headCharPseudoMetricSpace` is not induced by any `MetricSpace` on `String`. -/
theorem headCharPseudoMetricSpace_not_metric :
    ¬ ∃ m : MetricSpace String, m.toPseudoMetricSpace = headCharPseudoMetricSpace := by
  rintro ⟨m, hm⟩
  obtain ⟨hne, hdist0⟩ := headCharDist_witness
  have hdist : @dist String m.toPseudoMetricSpace.toDist "ab" "ac" = 0 := by
    rw [hm]
    exact hdist0
  exact hne (@eq_of_dist_eq_zero _ m _ _ hdist)

/-- Over any nonempty alphabet `α`, `listHeadPseudoMetricSpace α` is not induced by any
`MetricSpace` since `[a, a] ≠ [a]` share the same first element. -/
theorem listHeadPseudoMetricSpace_not_metric (α : Type*) [DecidableEq α] [Nonempty α] :
    ¬ ∃ m : MetricSpace (List α), m.toPseudoMetricSpace = listHeadPseudoMetricSpace α := by
  rintro ⟨m, hm⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  have hne : ([a, a] : List α) ≠ [a] := by simp
  have hdist0 : listHeadDist [a, a] [a] = 0 := by simp [listHeadDist]
  have hdist : @dist (List α) m.toPseudoMetricSpace.toDist [a, a] [a] = 0 := by
    rw [hm]
    exact hdist0
  exact hne (@eq_of_dist_eq_zero _ m _ _ hdist)

end StringHeadPseudoMetric

/-! ### Distance to a subset -/

section DistanceToSubset

/-- For a nonempty subset `A` of a pseudometric space, `Metric.infDist x A` is the greatest lower
bound of `{dist x a | a ∈ A}`. -/
theorem isGLB_infDist_of_nonempty {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Nonempty) (x : X) : IsGLB ((dist x ·) '' A) (Metric.infDist x A) :=
  Metric.isGLB_infDist hA

/-- For a nonempty subset `A`, `Metric.infDist x A` equals the infimum of distances from `x` to
points of `A`. -/
theorem infDist_eq_sInf_of_nonempty {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Nonempty) (x : X) : Metric.infDist x A = sInf {r : ℝ | ∃ a ∈ A, r = dist x a} := by
  have hset : {r : ℝ | ∃ a ∈ A, r = dist x a} = (dist x ·) '' A := by
    ext r
    simp [eq_comm]
  rw [hset]
  exact (isGLB_infDist_of_nonempty hA x).csInf_eq (hA.image _) |>.symm

private theorem infDist_le_dist_of_mem_pm {X : Type*} (pm : PseudoMetricSpace X)
    {x y : X} {A : Set X} (hy : y ∈ A) :
    @Metric.infDist X pm x A ≤ @dist X pm.toDist x y :=
  Metric.infDist_le_dist_of_mem hy

private theorem le_infDist_pm {X : Type*} (pm : PseudoMetricSpace X)
    {x : X} {A : Set X} {r : ℝ} (hA : A.Nonempty)
    (hr : ∀ y ∈ A, r ≤ @dist X pm.toDist x y) :
    r ≤ @Metric.infDist X pm x A :=
  (Metric.le_infDist hA).mpr fun _ hy ↦ hr _ hy

/-- On `Fin 2 → ℝ` with the single-coordinate pseudometric `|x 0 - y 0|`, the distance from any
point `x` to `{(0, y) | y ∈ ℝ}` equals `|x 0|`. -/
theorem infDist_fstCoord2_yAxis (x : Fin 2 → ℝ) :
    @Metric.infDist (Fin 2 → ℝ) (fstCoordPseudoMetricSpace 2) x {y : Fin 2 → ℝ | y 0 = 0} =
      |x 0| := by
  let pm := fstCoordPseudoMetricSpace 2
  let A : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | y 0 = 0}
  have h0A : (![0, 0] : Fin 2 → ℝ) ∈ A := by simp [A]
  have hne : A.Nonempty := ⟨![0, 0], h0A⟩
  refine le_antisymm ?_ ?_
  · refine (infDist_le_dist_of_mem_pm pm h0A).trans_eq ?_
    simp [pm]
  · refine le_infDist_pm pm hne fun y hy ↦ ?_
    have hy0 : y 0 = 0 := hy
    change |x 0| ≤ |x 0 - y 0|
    rw [hy0, sub_zero]

private theorem infDist_singleton_pm {X : Type*} (pm : PseudoMetricSpace X) (x y : X) :
    @Metric.infDist X pm x {y} = @dist X pm.toDist x y :=
  Metric.infDist_singleton

/-- In `Fin 2 → ℝ` with `fstCoordPseudoMetricSpace 2`, `![0, 1]` lies outside the singleton
`{![0, 0]}` yet has distance zero to it. (In a `MetricSpace`, singletons and more generally closed
sets contain every point at zero distance.) -/
theorem exists_notMem_infDist_zero_fstCoord2 :
    let pm := fstCoordPseudoMetricSpace 2
    let B : Set (Fin 2 → ℝ) := {![0, 0]}
    (![0, 1] : Fin 2 → ℝ) ∉ B ∧ @Metric.infDist (Fin 2 → ℝ) pm (![0, 1] : Fin 2 → ℝ) B = 0 := by
  intro pm B
  constructor
  · intro hmem
    have h1 : (1 : ℝ) = 0 := congrFun (Set.mem_singleton_iff.mp hmem) 1
    norm_num at h1
  · rw [infDist_singleton_pm pm]
    simp [pm]

/-- For a nonempty subset `A` of a pseudometric space, `Metric.infDist x A = 0` holds if and only
if `x ∈ closure A`. -/
theorem infDist_zero_iff_mem_closure {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Nonempty) (x : X) : Metric.infDist x A = 0 ↔ x ∈ closure A :=
  (Metric.mem_closure_iff_infDist_zero hA).symm

/-- Counterexample in the strict metric space `ℝ` to the unqualified remark in `arXiv:2510.24997`
(`main.tex` L541--543) suggesting that `D(A, x) = 0` forces `x ∈ A` in strict metric spaces:
`0 ∉ Set.Ioo (0 : ℝ) 1` yet `Metric.infDist (0 : ℝ) (Set.Ioo (0 : ℝ) 1) = 0`. In general,
`Metric.infDist x A = 0 ↔ x ∈ closure A` (`infDist_zero_iff_mem_closure`), so `x ∈ A` requires
`A` to be closed (in particular a singleton in a metric space). -/
theorem exists_notMem_infDist_zero_real_open :
    (0 : ℝ) ∉ Set.Ioo (0 : ℝ) 1 ∧ Metric.infDist (0 : ℝ) (Set.Ioo (0 : ℝ) 1) = 0 := by
  refine ⟨fun h ↦ lt_irrefl 0 h.1, ?_⟩
  have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
  rw [infDist_zero_iff_mem_closure hne, closure_Ioo zero_ne_one]
  exact left_mem_Icc.mpr zero_le_one

end DistanceToSubset

/-! ### Countability axioms -/

section CountabilityAxioms

/-- Every pseudometric space satisfies the first axiom of countability. -/
theorem pseudoMetric_firstCountable (X : Type*) [PseudoMetricSpace X] :
    FirstCountableTopology X :=
  inferInstance

/-- A pseudometric space is second countable if and only if it is separable. -/
theorem pseudoMetric_secondCountable_iff_separable (X : Type*) [PseudoMetricSpace X] :
    SecondCountableTopology X ↔ TopologicalSpace.SeparableSpace X :=
  ⟨fun _h ↦ inferInstance,
    fun h ↦ @UniformSpace.secondCountable_of_separable X _ _ h⟩

end CountabilityAxioms

/-! ### Nets and convergence -/

section NetConvergence

/-- A Moore--Smith net `x : D → X` in a pseudometric space converges to `a : X` if and only if
`dist (x d) a → 0` along the directed tail filter. -/
theorem isNetTendsto_iff_tendsto_dist_zero {D X : Type*} [PseudoMetricSpace X]
    {r : D → D → Prop} (hr : IsDirectedRel r) {x : D → X} {a : X} :
    IsNetTendsto r x a ↔ Filter.Tendsto (fun d ↦ dist (x d) a) (directedTailFilter r) (𝓝 0) :=
  (isNetTendsto_iff_tendsto hr).trans tendsto_iff_dist_tendsto_zero

/-- A Moore--Smith net `x : D → X` converges to `a` iff the real-valued net `d ↦ dist (x d) a`
converges to `0` as a Moore--Smith net. -/
theorem isNetTendsto_iff_isNetTendsto_dist_zero {D X : Type*} [PseudoMetricSpace X]
    {r : D → D → Prop} (hr : IsDirectedRel r) {x : D → X} {a : X} :
    IsNetTendsto r x a ↔ IsNetTendsto r (fun d ↦ dist (x d) a) 0 :=
  (isNetTendsto_iff_tendsto_dist_zero hr).trans (isNetTendsto_iff_tendsto hr).symm

/-- Epsilon-tail characterization of Moore--Smith net convergence in a pseudometric space. -/
theorem isNetTendsto_iff_forall_dist_lt {D X : Type*} [PseudoMetricSpace X]
    {r : D → D → Prop} (hr : IsDirectedRel r) {x : D → X} {a : X} :
    IsNetTendsto r x a ↔ ∀ ε > 0, ∃ d₀ : D, ∀ d : D, r d d₀ → dist (x d) a < ε := by
  rw [isNetTendsto_iff_tendsto_dist_zero hr, Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  simp only [Filter.Eventually, mem_directedTailFilter_iff hr, Set.mem_ofPred_eq,
    Real.dist_eq, sub_zero, abs_dist]

end NetConvergence

/-! ### Diameter and bounded pseudometrics -/

section DiameterAndBounded

/-- The extended diameter `Metric.ediam A` equals the extended supremum of pairwise distances. -/
theorem ediam_eq_iSup {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    Metric.ediam A = ⨆ x ∈ A, ⨆ y ∈ A, edist x y :=
  rfl

/-- `Metric.ediam A = ⊤` if and only if `A` is unbounded. -/
theorem ediam_eq_top_iff_not_isBounded {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    Metric.ediam A = ⊤ ↔ ¬ Bornology.IsBounded A :=
  Metric.ediam_eq_top_iff_unbounded

/-- When `A` is nonempty and bounded, `Metric.diam A` is the least upper bound of
`{dist x y | x ∈ A, y ∈ A}`. -/
theorem isLUB_diam_of_nonempty_isBounded {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Nonempty) (hbdd : Bornology.IsBounded A) :
    IsLUB (Set.image2 dist A A) (Metric.diam A) := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨x, hx, y, hy, rfl⟩
    exact Metric.dist_le_diam_of_mem hbdd hx hy
  · intro C hC
    refine Metric.diam_le_of_forall_dist_le_of_nonempty hA fun x hx y hy ↦ ?_
    exact hC ⟨x, hx, y, hy, rfl⟩

/-- When `A` is nonempty and bounded, `Metric.diam A` equals the real supremum of pairwise
distances in `A`. -/
theorem pseudoMetric_diam_eq_sSup_of_nonempty_isBounded {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA : A.Nonempty) (hbdd : Bornology.IsBounded A) :
    Metric.diam A = sSup (Set.image2 dist A A) := by
  obtain ⟨x, hx⟩ := hA
  exact ((isLUB_diam_of_nonempty_isBounded ⟨x, hx⟩ hbdd).csSup_eq
    ⟨dist x x, x, hx, x, hx, rfl⟩).symm

/-- The whole real line `Set.univ : Set ℝ` is unbounded and therefore has infinite extended
diameter. -/
theorem not_isBounded_univ_real :
    ¬ Bornology.IsBounded (Set.univ : Set ℝ) ∧ Metric.ediam (Set.univ : Set ℝ) = ⊤ := by
  have hnot : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := by
    intro hbdd
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
    have hle : |max C 0 + 1 - 0| ≤ C := hC (Set.mem_univ _) (Set.mem_univ _)
    have hpos : C < |max C 0 + 1 - 0| := by
      rw [sub_zero, abs_of_nonneg (by positivity)]
      linarith [le_max_left C 0]
    linarith
  exact ⟨hnot, Metric.ediam_eq_top_iff_unbounded.mpr hnot⟩

/-- The bounded pseudometric `e(x, y) = min 1 (dist x y)` on a pseudometric space `X`. -/
def boundedPseudoDist {X : Type*} [PseudoMetricSpace X] (x y : X) : ℝ :=
  min 1 (dist x y)

theorem boundedPseudoDist_def {X : Type*} [PseudoMetricSpace X] (x y : X) :
    boundedPseudoDist x y = min 1 (dist x y) :=
  rfl

@[simp]
theorem boundedPseudoDist_self {X : Type*} [PseudoMetricSpace X] (x : X) :
    boundedPseudoDist x x = 0 := by
  simp [boundedPseudoDist]

theorem boundedPseudoDist_le_one {X : Type*} [PseudoMetricSpace X] (x y : X) :
    boundedPseudoDist x y ≤ 1 :=
  min_le_left _ _

/-- `boundedPseudoDist` satisfies all pseudometric axioms. -/
theorem isPseudoMetric_boundedPseudoDist {X : Type*} [PseudoMetricSpace X] :
    IsPseudoMetric (boundedPseudoDist (X := X)) := by
  refine isPseudoMetric_iff.mpr ⟨fun x y ↦ le_min zero_le_one dist_nonneg,
    boundedPseudoDist_self, fun x y ↦ by simp [boundedPseudoDist, dist_comm], fun x y z ↦ ?_⟩
  simp only [boundedPseudoDist]
  have hnn_xy : 0 ≤ min 1 (dist x y) := le_min zero_le_one dist_nonneg
  have hnn_yz : 0 ≤ min 1 (dist y z) := le_min zero_le_one dist_nonneg
  rcases le_total 1 (dist x y) with hxy | hxy
  · rw [min_eq_left hxy]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hnn_yz)
  · rcases le_total 1 (dist y z) with hyz | hyz
    · rw [min_eq_left hyz]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left hnn_xy)
    · rw [min_eq_right hxy, min_eq_right hyz]
      exact (min_le_right _ _).trans (dist_triangle x y z)

/-- The `PseudoMetricSpace` on `X` induced by `boundedPseudoDist`. -/
@[instance_reducible]
noncomputable def boundedPseudoMetricSpace (X : Type*) [PseudoMetricSpace X] :
    PseudoMetricSpace X :=
  pseudoMetricSpaceOfIsPseudoMetric boundedPseudoDist isPseudoMetric_boundedPseudoDist

private theorem ediam_univ_le_one_pm {X : Type*} (pm : PseudoMetricSpace X)
    (h : ∀ x y : X, @dist X pm.toDist x y ≤ 1) :
    @Metric.ediam X pm.toEDist Set.univ ≤ 1 :=
  (Metric.ediam_le_of_forall_dist_le (s := (Set.univ : Set X)) (C := 1)
    fun x _ y _ ↦ h x y).trans_eq ENNReal.ofReal_one

private theorem isBounded_univ_pm {X : Type*} (pm : PseudoMetricSpace X)
    (h : ∀ x y : X, @dist X pm.toDist x y ≤ 1) :
    @Bornology.IsBounded X pm.toBornology Set.univ :=
  Metric.isBounded_iff.mpr ⟨1, fun x _ y _ ↦ h x y⟩

private theorem diam_univ_le_one_pm {X : Type*} (pm : PseudoMetricSpace X)
    (h : ∀ x y : X, @dist X pm.toDist x y ≤ 1) :
    @Metric.diam X pm Set.univ ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ h x y

/-- Under `boundedPseudoMetricSpace X`, `Set.univ` has extended diameter at most `1`. -/
theorem boundedPseudoMetricSpace_ediam_univ_le_one (X : Type*) [PseudoMetricSpace X] :
    @Metric.ediam X (boundedPseudoMetricSpace X).toEDist Set.univ ≤ 1 :=
  ediam_univ_le_one_pm (boundedPseudoMetricSpace X) boundedPseudoDist_le_one

/-- Under `boundedPseudoMetricSpace X`, `Set.univ` is bounded. -/
theorem boundedPseudoMetricSpace_isBounded_univ (X : Type*) [PseudoMetricSpace X] :
    @Bornology.IsBounded X (boundedPseudoMetricSpace X).toBornology Set.univ :=
  isBounded_univ_pm (boundedPseudoMetricSpace X) boundedPseudoDist_le_one

/-- Under `boundedPseudoMetricSpace X`, `Set.univ` has real diameter at most `1`. -/
theorem boundedPseudoMetricSpace_diam_univ_le_one (X : Type*) [PseudoMetricSpace X] :
    @Metric.diam X (boundedPseudoMetricSpace X) Set.univ ≤ 1 :=
  diam_univ_le_one_pm (boundedPseudoMetricSpace X) boundedPseudoDist_le_one

private theorem uniformity_basis_dist_pm {X : Type*} (pm : PseudoMetricSpace X) :
    (@uniformity X pm.toUniformSpace).HasBasis (fun ε : ℝ ↦ 0 < ε)
      fun ε ↦ {p : X × X | @dist X pm.toDist p.1 p.2 < ε} :=
  Metric.uniformity_basis_dist

private theorem mem_uniformity_dist_pm {X : Type*} (pm : PseudoMetricSpace X) {s : Set (X × X)} :
    s ∈ @uniformity X pm.toUniformSpace ↔
      ∃ ε > 0, ∀ ⦃a b : X⦄, @dist X pm.toDist a b < ε → (a, b) ∈ s :=
  Metric.mem_uniformity_dist

/-- `boundedPseudoMetricSpace X` induces the exact same `UniformSpace` as `X`. -/
theorem boundedPseudoMetricSpace_toUniformSpace (X : Type*) [m : PseudoMetricSpace X] :
    (boundedPseudoMetricSpace X).toUniformSpace = m.toUniformSpace := by
  let pm := boundedPseudoMetricSpace X
  refine UniformSpace.ext ?_
  change @uniformity X pm.toUniformSpace = @uniformity X m.toUniformSpace
  refine le_antisymm ?_ ?_
  · rw [(uniformity_basis_dist_pm m).ge_iff]
    intro ε hε
    have hδ : 0 < min ε 1 := lt_min hε zero_lt_one
    refine (mem_uniformity_dist_pm pm).mpr ⟨min ε 1, hδ, fun a b hab ↦ ?_⟩
    have hlt : min 1 (@dist X m.toDist a b) < min ε 1 := hab
    rcases lt_min_iff.mp hlt with ⟨h1, h2⟩
    have hdist_lt1 : @dist X m.toDist a b < 1 := by
      by_contra hge
      rw [not_lt] at hge
      rw [min_eq_left hge] at h2
      exact lt_irrefl 1 h2
    change @dist X m.toDist a b < ε
    rwa [min_eq_right hdist_lt1.le] at h1
  · rw [(uniformity_basis_dist_pm pm).ge_iff]
    intro ε hε
    refine (mem_uniformity_dist_pm m).mpr ⟨ε, hε, fun a b hab ↦ ?_⟩
    change min 1 (@dist X m.toDist a b) < ε
    exact (min_le_right 1 (@dist X m.toDist a b)).trans_lt hab

/-- `boundedPseudoMetricSpace X` induces the exact same `TopologicalSpace` as `X`. -/
theorem boundedPseudoMetricSpace_toTopologicalSpace (X : Type*) [m : PseudoMetricSpace X] :
    (boundedPseudoMetricSpace X).toUniformSpace.toTopologicalSpace =
      m.toUniformSpace.toTopologicalSpace := by
  rw [boundedPseudoMetricSpace_toUniformSpace X]

/-- Concrete witness that finite diameter is not a topological invariant: `ℝ` and
`boundedPseudoMetricSpace ℝ` induce the exact same topology, yet `Set.univ` has infinite extended
diameter in `ℝ` and extended diameter at most `1` in `boundedPseudoMetricSpace ℝ`. -/
theorem finite_diam_not_topological_invariant :
    (boundedPseudoMetricSpace ℝ).toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace ℝ) ∧
      Metric.ediam (Set.univ : Set ℝ) = ⊤ ∧
      @Metric.ediam ℝ (boundedPseudoMetricSpace ℝ).toEDist Set.univ ≤ 1 :=
  ⟨boundedPseudoMetricSpace_toTopologicalSpace ℝ,
    not_isBounded_univ_real.2,
    boundedPseudoMetricSpace_ediam_univ_le_one ℝ⟩

end DiameterAndBounded

/-! ### Countable products of bounded pseudometric spaces -/

section CountableProduct

/-- The weighted series pseudometric `∑' n : ℕ, 2⁻¹ ^ n * dist (x n) (y n)` on a countable
product `∀ n : ℕ, X n`. -/
noncomputable def prodPseudoDist {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)]
    (x y : ∀ n : ℕ, X n) : ℝ :=
  ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * dist (x n) (y n)

theorem prodPseudoDist_def {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)]
    (x y : ∀ n : ℕ, X n) :
    prodPseudoDist x y = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * dist (x n) (y n) :=
  rfl

/-- If `Metric.ediam (Set.univ : Set Y) ≤ 1`, then every pairwise distance in `Y` is at most
`1`. -/
theorem dist_le_one_of_ediam_univ_le_one {Y : Type*} [PseudoMetricSpace Y]
    (h : Metric.ediam (Set.univ : Set Y) ≤ 1) (a b : Y) : dist a b ≤ 1 := by
  have hed : edist a b ≤ 1 :=
    (Metric.edist_le_ediam_of_mem (Set.mem_univ a) (Set.mem_univ b)).trans h
  rw [edist_dist, ← ENNReal.ofReal_one] at hed
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hed

/-- Conversely, if every pairwise distance in `Y` is at most `1`, then
`Metric.ediam Set.univ ≤ 1`. -/
theorem ediam_univ_le_one_of_forall_dist_le_one {Y : Type*} [PseudoMetricSpace Y]
    (h : ∀ a b : Y, dist a b ≤ 1) : Metric.ediam (Set.univ : Set Y) ≤ 1 := by
  simpa using Metric.ediam_le_of_forall_dist_le (s := (Set.univ : Set Y)) (C := 1)
    fun a _ b _ ↦ h a b

/-- `Metric.ediam (Set.univ : Set Y) ≤ 1` is equivalent to `Set.univ` being bounded with real
diameter at most `1`. -/
theorem ediam_univ_le_one_iff_isBounded_and_diam_le_one {Y : Type*} [PseudoMetricSpace Y] :
    Metric.ediam (Set.univ : Set Y) ≤ 1 ↔
      Bornology.IsBounded (Set.univ : Set Y) ∧ Metric.diam (Set.univ : Set Y) ≤ 1 := by
  constructor
  · intro h
    have hle : ∀ a b : Y, dist a b ≤ 1 := dist_le_one_of_ediam_univ_le_one h
    exact ⟨Metric.isBounded_iff.mpr ⟨1, fun a _ b _ ↦ hle a b⟩,
      Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ hle a b⟩
  · rintro ⟨hbdd, hdiam⟩
    refine ediam_univ_le_one_of_forall_dist_le_one fun a b ↦ ?_
    exact (Metric.dist_le_diam_of_mem hbdd (Set.mem_univ a) (Set.mem_univ b)).trans hdiam

/-- When each coordinate space has extended diameter at most `1`, the series defining
`prodPseudoDist x y` is summable. -/
theorem summable_prodPseudoDist {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)]
    (hdiam : ∀ n : ℕ, Metric.ediam (Set.univ : Set (X n)) ≤ 1) (x y : ∀ n : ℕ, X n) :
    Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * dist (x n) (y n) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) dist_nonneg)
    (fun n ↦ ?_) (by simpa only [one_div] using summable_geometric_two)
  calc
    (2 : ℝ)⁻¹ ^ n * dist (x n) (y n) ≤ (2 : ℝ)⁻¹ ^ n * 1 :=
      mul_le_mul_of_nonneg_left (dist_le_one_of_ediam_univ_le_one (hdiam n) (x n) (y n))
        (by positivity)
    _ = (2 : ℝ)⁻¹ ^ n := mul_one _

/-- `prodPseudoDist` is bounded above by `2` when each coordinate space has diameter at most `1`. -/
theorem prodPseudoDist_le_two {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)]
    (hdiam : ∀ n : ℕ, Metric.ediam (Set.univ : Set (X n)) ≤ 1) (x y : ∀ n : ℕ, X n) :
    prodPseudoDist x y ≤ 2 := by
  have hsum : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n := by
    simpa only [one_div] using summable_geometric_two
  calc
    prodPseudoDist x y ≤ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n := by
      refine (summable_prodPseudoDist hdiam x y).tsum_le_tsum (fun n ↦ ?_) hsum
      calc
        (2 : ℝ)⁻¹ ^ n * dist (x n) (y n) ≤ (2 : ℝ)⁻¹ ^ n * 1 :=
          mul_le_mul_of_nonneg_left (dist_le_one_of_ediam_univ_le_one (hdiam n) (x n) (y n))
            (by positivity)
        _ = (2 : ℝ)⁻¹ ^ n := mul_one _
    _ = 2 := tsum_geometric_inv_two

/-- `prodPseudoDist` satisfies the pseudometric axioms when each factor has diameter at most
`1`. -/
theorem isPseudoMetric_prodPseudoDist {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)]
    (hdiam : ∀ n : ℕ, Metric.ediam (Set.univ : Set (X n)) ≤ 1) :
    IsPseudoMetric (prodPseudoDist (X := X)) := by
  refine isPseudoMetric_iff.mpr ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · exact tsum_nonneg fun n ↦ mul_nonneg (by positivity) dist_nonneg
  · simp [prodPseudoDist]
  · simp [prodPseudoDist, dist_comm]
  · have hxy := summable_prodPseudoDist hdiam x y
    have hyz := summable_prodPseudoDist hdiam y z
    have hxz := summable_prodPseudoDist hdiam x z
    calc
      prodPseudoDist x z ≤ ∑' n : ℕ,
          ((2 : ℝ)⁻¹ ^ n * dist (x n) (y n) + (2 : ℝ)⁻¹ ^ n * dist (y n) (z n)) := by
        refine hxz.tsum_le_tsum (fun n ↦ ?_) (hxy.add hyz)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (dist_triangle (x n) (y n) (z n)) (by positivity)
      _ = prodPseudoDist x y + prodPseudoDist y z := hxy.tsum_add hyz

/-- The `PseudoMetricSpace` on `∀ n : ℕ, X n` induced by `prodPseudoDist`. -/
@[instance_reducible]
noncomputable def prodPseudoMetricSpace (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    (hdiam : ∀ n : ℕ, Metric.ediam (Set.univ : Set (X n)) ≤ 1) :
    PseudoMetricSpace (∀ n : ℕ, X n) :=
  pseudoMetricSpaceOfIsPseudoMetric prodPseudoDist (isPseudoMetric_prodPseudoDist hdiam)

/-- `prodPseudoMetricSpace X hdiam` induces the exact product uniformity `Pi.uniformSpace X`. -/
theorem prodPseudoMetricSpace_toUniformSpace (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    (hdiam : ∀ n : ℕ, Metric.ediam (Set.univ : Set (X n)) ≤ 1) :
    (prodPseudoMetricSpace X hdiam).toUniformSpace = Pi.uniformSpace X := by
  let pm := prodPseudoMetricSpace X hdiam
  refine UniformSpace.ext ?_
  change @uniformity (∀ n, X n) pm.toUniformSpace = @uniformity (∀ n, X n) (Pi.uniformSpace X)
  refine le_antisymm ?_ ?_
  · rw [Pi.uniformity, le_iInf_iff]
    intro k s hs
    rw [Filter.mem_comap] at hs
    obtain ⟨U, hU, hUs⟩ := hs
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
    refine (mem_uniformity_dist_pm pm).mpr ⟨(2 : ℝ)⁻¹ ^ k * ε, by positivity, fun a b hab ↦ ?_⟩
    apply hUs
    apply hεU
    have hterm : (2 : ℝ)⁻¹ ^ k * dist (a k) (b k) ≤ prodPseudoDist a b :=
      (summable_prodPseudoDist hdiam a b).le_tsum k fun n _ ↦ mul_nonneg (by positivity) dist_nonneg
    have hmul : (2 : ℝ)⁻¹ ^ k * dist (a k) (b k) < (2 : ℝ)⁻¹ ^ k * ε := hterm.trans_lt hab
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  · rw [(uniformity_basis_dist_pm pm).ge_iff]
    intro ε hε
    have htend : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) * (2 : ℝ)⁻¹ ^ N) Filter.atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      simpa using h0.const_mul (2 : ℝ)
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
    let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    let V : Set ((∀ n, X n) × (∀ n, X n)) :=
      ⋂ n ∈ Finset.range N, {p | dist (p.1 n) (p.2 n) < δ}
    have hV : V ∈ @uniformity (∀ n, X n) (Pi.uniformSpace X) := by
      rw [Pi.uniformity]
      refine (Filter.biInter_mem (Finset.finite_toSet (Finset.range N))).mpr fun n _ ↦ ?_
      exact Filter.mem_iInf_of_mem n (Filter.preimage_mem_comap (Metric.dist_mem_uniformity hδ))
    refine Filter.mem_of_superset hV ?_
    rintro ⟨x, y⟩ hxy
    simp only [V, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hxy
    change prodPseudoDist x y < ε
    have hsplit := (summable_prodPseudoDist hdiam x y).sum_add_tsum_nat_add N
    rw [prodPseudoDist, ← hsplit]
    have hhead :
        (∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * dist (x n) (y n)) ≤ (N : ℝ) * δ := by
      calc
        ∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n * dist (x n) (y n)
            ≤ ∑ _n ∈ Finset.range N, δ := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hpow : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have hdn := (hxy n (Finset.mem_range.mp hn)).le
              nlinarith [dist_nonneg (x := x n) (y := y n)]
        _ = (N : ℝ) * δ := by simp [nsmul_eq_mul]
    have hhead_lt : (N : ℝ) * δ < ε / 2 := by
      have hpos : 0 < (N : ℝ) + 1 := by positivity
      calc
        (N : ℝ) * δ = (ε / 2) * ((N : ℝ) / ((N : ℝ) + 1)) := by
          dsimp [δ]
          field_simp
        _ < (ε / 2) * 1 := by
          gcongr
          exact (div_lt_one hpos).mpr (by linarith)
        _ = ε / 2 := mul_one _
    have htail :
        (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + N) * dist (x (k + N)) (y (k + N))) ≤
          (2 : ℝ) * (2 : ℝ)⁻¹ ^ N := by
      have hsum_tail := (summable_prodPseudoDist hdiam x y).comp_injective (add_left_injective N)
      have hsum_geom : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ k := by
        simpa only [one_div] using summable_geometric_two.mul_left ((2 : ℝ)⁻¹ ^ N)
      calc
        (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + N) * dist (x (k + N)) (y (k + N)))
            ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ k := by
              refine hsum_tail.tsum_le_tsum (fun k ↦ ?_) hsum_geom
              rw [pow_add, mul_comm ((2 : ℝ)⁻¹ ^ k) ((2 : ℝ)⁻¹ ^ N), mul_assoc]
              calc
                (2 : ℝ)⁻¹ ^ N * ((2 : ℝ)⁻¹ ^ k * dist (x (k + N)) (y (k + N)))
                    ≤ (2 : ℝ)⁻¹ ^ N * ((2 : ℝ)⁻¹ ^ k * 1) := by
                      gcongr
                      exact dist_le_one_of_ediam_univ_le_one (hdiam (k + N)) _ _
                _ = (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ k := by rw [mul_one]
        _ = (2 : ℝ)⁻¹ ^ N * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k := tsum_mul_left
        _ = (2 : ℝ) * (2 : ℝ)⁻¹ ^ N := by rw [tsum_geometric_inv_two, mul_comm]
    linarith [hhead.trans_lt hhead_lt, htail.trans_lt hN]

/-- `prodPseudoMetricSpace X hdiam` induces the product topology `Pi.topologicalSpace`. -/
theorem prodPseudoMetricSpace_toTopologicalSpace (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    (hdiam : ∀ n : ℕ, Metric.ediam (Set.univ : Set (X n)) ≤ 1) :
    (prodPseudoMetricSpace X hdiam).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
  rw [prodPseudoMetricSpace_toUniformSpace X hdiam]
  rfl

end CountableProduct

/-! ### Isometries of pseudometric spaces -/

section PseudoIsometry

/-- A map `f : X → Y` between pseudometric spaces is a pseudometric isometry if it preserves all
pairwise distances: `dist (f x) (f y) = dist x y`. -/
def IsPseudoIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∀ x y : X, dist (f x) (f y) = dist x y

@[grind =]
theorem isPseudoIsometry_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    IsPseudoIsometry f ↔ ∀ x y : X, dist (f x) (f y) = dist x y :=
  Iff.rfl

/-- `IsPseudoIsometry f` coincides with Mathlib's `Isometry f` on pseudometric spaces. -/
theorem isPseudoIsometry_iff_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} : IsPseudoIsometry f ↔ Isometry f :=
  isometry_iff_dist_eq.symm

/-- Every pseudometric isometry is continuous. -/
theorem IsPseudoIsometry.continuous {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : IsPseudoIsometry f) : Continuous f :=
  (isPseudoIsometry_iff_isometry.mp hf).continuous

/-- Every pseudometric isometry is a uniform inducing map. -/
theorem IsPseudoIsometry.isUniformInducing {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : IsPseudoIsometry f) : IsUniformInducing f :=
  (isPseudoIsometry_iff_isometry.mp hf).isUniformInducing

/-- Pseudometric isometries preserve distances to subsets. -/
theorem IsPseudoIsometry.infDist_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : IsPseudoIsometry f) (x : X) (s : Set X) :
    Metric.infDist (f x) (f '' s) = Metric.infDist x s :=
  Metric.infDist_image (isPseudoIsometry_iff_isometry.mp hf)

/-- Pseudometric isometries preserve extended diameters of subsets. -/
theorem IsPseudoIsometry.ediam_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : IsPseudoIsometry f) (s : Set X) :
    Metric.ediam (f '' s) = Metric.ediam s := by
  have hiso : Isometry f := isPseudoIsometry_iff_isometry.mp hf
  refine le_antisymm ?_ ?_
  · refine Metric.ediam_image_le_iff.mpr fun x hx y hy ↦ ?_
    rw [hiso.edist_eq]
    exact Metric.edist_le_ediam_of_mem hx hy
  · refine Metric.ediam_le fun x hx y hy ↦ ?_
    rw [← hiso.edist_eq]
    exact Metric.edist_le_ediam_of_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- Pseudometric isometries preserve real diameters of subsets. -/
theorem IsPseudoIsometry.diam_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : IsPseudoIsometry f) (s : Set X) :
    Metric.diam (f '' s) = Metric.diam s := by
  simp only [Metric.diam, hf.ediam_image]

/-- Pseudometric isometries preserve boundedness of subsets. -/
theorem IsPseudoIsometry.isBounded_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : IsPseudoIsometry f) (s : Set X) :
    Bornology.IsBounded (f '' s) ↔ Bornology.IsBounded s := by
  simp only [Metric.isBounded_iff_ediam_ne_top, hf.ediam_image]

/-- Endomorphism of `(Fin 3 → ℝ)` collapsing the second and third coordinates to zero. -/
def collapseTail (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then x 0 else 0

/-- Under `fstCoordPseudoMetricSpace 3`, `collapseTail` is a pseudometric isometry. -/
theorem collapseTail_isPseudoIsometry :
    let pm := fstCoordPseudoMetricSpace 3
    @IsPseudoIsometry (Fin 3 → ℝ) (Fin 3 → ℝ) pm pm collapseTail := by
  intro pm x y
  simp [pm, collapseTail]

/-- `collapseTail` fails to be injective since it identifies `![0, 0, 0]` and `![0, 1, 2]`. -/
theorem collapseTail_not_injective : ¬ Function.Injective collapseTail := by
  intro hinj
  have heq : collapseTail ![0, 0, 0] = collapseTail ![0, 1, 2] := by
    ext i
    fin_cases i <;> simp [collapseTail]
  have h01 : (![0, 0, 0] : Fin 3 → ℝ) = ![0, 1, 2] := hinj heq
  have h1 : (0 : ℝ) = 1 := congrFun h01 1
  norm_num at h1

/-- Projection onto the first coordinate from `Fin 3 → ℝ` to `ℝ`. -/
def fstCoordProj (x : Fin 3 → ℝ) : ℝ :=
  x 0

/-- Under `fstCoordPseudoMetricSpace 3`, `fstCoordProj` is a pseudometric isometry onto `ℝ`. -/
theorem fstCoordProj_isPseudoIsometry :
    @IsPseudoIsometry (Fin 3 → ℝ) ℝ (fstCoordPseudoMetricSpace 3) Real.pseudoMetricSpace
      fstCoordProj := by
  intro x y
  change |x 0 - y 0| = |x 0 - y 0|
  rfl

/-- `fstCoordProj` is not injective, witnessing that pseudometric isometries can collapse points
at zero distance. -/
theorem fstCoordProj_not_injective : ¬ Function.Injective fstCoordProj := by
  intro hinj
  have heq : fstCoordProj ![0, 0, 0] = fstCoordProj ![0, 1, 2] := rfl
  have h1 : (0 : ℝ) = 1 := congrFun (hinj heq) 1
  norm_num at h1

end PseudoIsometry

/-! ### Metric quotient -/

section MetricQuotient

/-- Equivalence relation identifying points at zero distance in a pseudometric space. -/
def distZeroRel {X : Type*} [PseudoMetricSpace X] (x y : X) : Prop :=
  dist x y = 0

@[grind =]
theorem distZeroRel_iff {X : Type*} [PseudoMetricSpace X] {x y : X} :
    distZeroRel x y ↔ dist x y = 0 :=
  Iff.rfl

/-- `distZeroRel` is an equivalence relation on any pseudometric space. -/
theorem equivalence_distZeroRel (X : Type*) [PseudoMetricSpace X] :
    Equivalence (distZeroRel (X := X)) where
  refl x := dist_self x
  symm h := (dist_comm _ _).trans h
  trans {x y z} hxy hyz :=
    le_antisymm ((dist_triangle x y z).trans_eq (by rw [hxy, hyz, add_zero])) dist_nonneg

/-- Setoid on `X` induced by `dist x y = 0`. -/
def distZeroSetoid (X : Type*) [PseudoMetricSpace X] : Setoid X :=
  ⟨distZeroRel, equivalence_distZeroRel X⟩

@[simp]
theorem distZeroSetoid_r {X : Type*} [PseudoMetricSpace X] {x y : X} :
    (distZeroSetoid X).r x y ↔ dist x y = 0 :=
  Iff.rfl

/-- Canonical equivalence between `Quotient (distZeroSetoid X)` and `SeparationQuotient X`. -/
def metricQuotientEquiv (X : Type*) [PseudoMetricSpace X] :
    Quotient (distZeroSetoid X) ≃ SeparationQuotient X where
  toFun := Quotient.lift SeparationQuotient.mk fun _ _ h ↦
    SeparationQuotient.mk_eq_mk.mpr (Metric.inseparable_iff.mpr h)
  invFun := SeparationQuotient.lift (Quotient.mk (distZeroSetoid X)) fun _ _ h ↦
    Quotient.sound (Metric.inseparable_iff.mp h)
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := by
    rcases SeparationQuotient.surjective_mk q with ⟨x, rfl⟩
    rfl

@[simp]
theorem metricQuotientEquiv_mk {X : Type*} [PseudoMetricSpace X] (x : X) :
    metricQuotientEquiv X (Quotient.mk (distZeroSetoid X) x) = SeparationQuotient.mk x :=
  rfl

@[simp]
theorem metricQuotientEquiv_symm_mk {X : Type*} [PseudoMetricSpace X] (x : X) :
    (metricQuotientEquiv X).symm (SeparationQuotient.mk x) = Quotient.mk (distZeroSetoid X) x :=
  rfl

/-- The quotient distance on `SeparationQuotient X` equals the infimum of pairwise distances
over the equivalence classes. -/
theorem metricQuotient_dist_eq_sInf (X : Type*) [PseudoMetricSpace X] (x y : X) :
    dist (SeparationQuotient.mk x) (SeparationQuotient.mk y) =
      sInf {d : ℝ | ∃ a b : X, dist a x = 0 ∧ dist b y = 0 ∧ d = dist a b} := by
  have hset :
      {d : ℝ | ∃ a b : X, dist a x = 0 ∧ dist b y = 0 ∧ d = dist a b} = {dist x y} := by
    ext d
    constructor
    · rintro ⟨a, b, hax, hby, rfl⟩
      exact dist_congr hax hby
    · rintro rfl
      exact ⟨x, y, dist_self x, dist_self y, rfl⟩
  rw [hset, csInf_singleton, SeparationQuotient.dist_mk]

/-- Symmetric-order variant of `metricQuotient_dist_eq_sInf` with class membership written as
`dist x a = 0` and `dist y b = 0`. -/
theorem metricQuotient_dist_eq_sInf' (X : Type*) [PseudoMetricSpace X] (x y : X) :
    dist (SeparationQuotient.mk x) (SeparationQuotient.mk y) =
      sInf {d : ℝ | ∃ a b : X, dist x a = 0 ∧ dist y b = 0 ∧ d = dist a b} := by
  simpa only [dist_comm x, dist_comm y] using metricQuotient_dist_eq_sInf X x y

/-- `SeparationQuotient X` is a genuine `MetricSpace`. -/
@[instance_reducible]
noncomputable def metricQuotient_metricSpace (X : Type*) [PseudoMetricSpace X] :
    MetricSpace (SeparationQuotient X) :=
  inferInstance

/-- The quotient projection `SeparationQuotient.mk : X → SeparationQuotient X` is an
isometry. -/
theorem isometry_separationQuotient_mk (X : Type*) [PseudoMetricSpace X] :
    Isometry (SeparationQuotient.mk : X → SeparationQuotient X) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- The quotient projection `SeparationQuotient.mk` is both surjective and an isometry. -/
theorem separationQuotient_mk_surjective_isometry (X : Type*) [PseudoMetricSpace X] :
    Function.Surjective (SeparationQuotient.mk : X → SeparationQuotient X) ∧
      Isometry (SeparationQuotient.mk : X → SeparationQuotient X) :=
  ⟨SeparationQuotient.surjective_mk, isometry_separationQuotient_mk X⟩

/-- Metric space structure on `Quotient (distZeroSetoid X)` pulled back along
`metricQuotientEquiv X`. -/
@[instance_reducible]
noncomputable def distZeroQuotientMetricSpace (X : Type*) [PseudoMetricSpace X] :
    MetricSpace (Quotient (distZeroSetoid X)) :=
  MetricSpace.induced (metricQuotientEquiv X) (metricQuotientEquiv X).injective inferInstance

/-- Distance on `Quotient (distZeroSetoid X)` under `distZeroQuotientMetricSpace X` matches the
infimum formula over equivalence classes. -/
theorem distZeroQuotient_dist_eq_sInf (X : Type*) [PseudoMetricSpace X] (x y : X) :
    @dist (Quotient (distZeroSetoid X)) (distZeroQuotientMetricSpace X).toDist
        (Quotient.mk (distZeroSetoid X) x) (Quotient.mk (distZeroSetoid X) y) =
      sInf {d : ℝ | ∃ a b : X, dist a x = 0 ∧ dist b y = 0 ∧ d = dist a b} :=
  metricQuotient_dist_eq_sInf X x y

/-- Canonical isometric equivalence between `Quotient (distZeroSetoid X)` (equipped with
`distZeroQuotientMetricSpace X`) and `SeparationQuotient X`. -/
noncomputable def metricQuotientEquiv_isometryEquiv (X : Type*) [PseudoMetricSpace X] :
    @IsometryEquiv (Quotient (distZeroSetoid X)) (SeparationQuotient X)
      (@PseudoMetricSpace.toPseudoEMetricSpace _
        (distZeroQuotientMetricSpace X).toPseudoMetricSpace)
      inferInstance :=
  let ms := distZeroQuotientMetricSpace X
  @IsometryEquiv.mk (Quotient (distZeroSetoid X)) (SeparationQuotient X)
    (@PseudoMetricSpace.toPseudoEMetricSpace _ ms.toPseudoMetricSpace)
    inferInstance (metricQuotientEquiv X)
    (@Isometry.of_dist_eq (Quotient (distZeroSetoid X)) (SeparationQuotient X)
      ms.toPseudoMetricSpace inferInstance (metricQuotientEquiv X) fun _ _ ↦ rfl)

/-- Concrete evaluation on the metric quotient of `(Fin 3 → ℝ, fstCoordDist)`: points with equal
first coordinate collapse in the quotient, while points with differing first coordinate stay at
their `|x 0 - y 0|` distance. -/
theorem fstCoord3_metricQuotient_witness :
    let pm := fstCoordPseudoMetricSpace 3
    (@SeparationQuotient.mk (Fin 3 → ℝ) pm.toUniformSpace.toTopologicalSpace ![0, 0, 0] =
        @SeparationQuotient.mk (Fin 3 → ℝ) pm.toUniformSpace.toTopologicalSpace ![0, 1, 2]) ∧
      @dist (@SeparationQuotient (Fin 3 → ℝ) pm.toUniformSpace.toTopologicalSpace)
          (@SeparationQuotient.instDist _ pm)
          (@SeparationQuotient.mk (Fin 3 → ℝ) pm.toUniformSpace.toTopologicalSpace ![0, 0, 0])
          (@SeparationQuotient.mk (Fin 3 → ℝ) pm.toUniformSpace.toTopologicalSpace ![3, 1, 2]) =
        3 := by
  intro pm
  constructor
  · apply (@SeparationQuotient.mk_eq_mk (Fin 3 → ℝ) pm.toUniformSpace.toTopologicalSpace).mpr
    refine (@Metric.inseparable_iff _ pm _ _).mpr ?_
    simp [pm]
  · change @dist (Fin 3 → ℝ) pm.toDist ![0, 0, 0] ![3, 1, 2] = 3
    norm_num [pm]

end MetricQuotient

end Papers.arxiv_2510_24997
