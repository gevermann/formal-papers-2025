module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Luschgy, Gilles Pagès, "Locally
   Optimal Functional Quantization", arXiv:2504.08681, https://arxiv.org/abs/2504.08681.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import PaperLib.Analysis.Calculus.Gateaux
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Convex.StrictConvexSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Functional Quantization Error, Voronoi Partitions, and $L^r$-Distortion

This module formalizes Section 1 of Harald Luschgy and Gilles Pagès, *Locally Optimal Functional
Quantization* (`arXiv:2504.08681`, compiled `main.tex` lines 108–187), in a real Banach (or normed)
space `E` equipped with a Borel probability (or finite) measure `P`.

## Main declarations

- `Papers.arxiv_2504_08681.quantizerError`,
  `Papers.arxiv_2504_08681.integrable_infDist_rpow_of_integrable`,
  `Papers.arxiv_2504_08681.quantizationError`,
  `Papers.arxiv_2504_08681.IsOptimalQuantizer`,
  `Papers.arxiv_2504_08681.optimalQuantizers`:
  $L^r$-quantization error of a finite codebook, $n$-th level quantization error, and the set of
  optimal $n$-quantizers.
- `Papers.arxiv_2504_08681.IsVoronoiPartition`,
  `Papers.arxiv_2504_08681.exists_isVoronoiPartition`,
  `Papers.arxiv_2504_08681.voronoiProj`,
  `Papers.arxiv_2504_08681.quantizerError_eq_integral_voronoiProj`,
  `Papers.arxiv_2504_08681.quantizerError_eq_integral_voronoiProj_comp`:
  Borel Voronoi partitions, open-cell containment, existence of Borel Voronoi partitions, Voronoi
  nearest-neighbor projections, and quantization-error identities.
- `Papers.arxiv_2504_08681.distortion`,
  `Papers.arxiv_2504_08681.lipschitzWith_distortion_rpow`,
  `Papers.arxiv_2504_08681.continuous_distortion`,
  `Papers.arxiv_2504_08681.convexOn_distortion_one`:
  the $L^r$-distortion function $G_{r,n}^P$ on $E^n$, $1$-Lipschitzness of $(G_{r,n}^P)^{1/r}$
  for $r \ge 1$, continuity for $r > 0$, and convexity for $n = 1, r \ge 1$.
- `Papers.arxiv_2504_08681.IsAdmissible`,
  `Papers.arxiv_2504_08681.IsAdmissibleTuple`,
  `Papers.arxiv_2504_08681.norm_gateauxDeriv_norm_le_one`,
  `Papers.arxiv_2504_08681.norm_gateauxDeriv_norm_eq_one`,
  `Papers.arxiv_2504_08681.hasDerivAt_norm_sub_rpow_of_gateauxDifferentiableAt`,
  `Papers.arxiv_2504_08681.hasDerivAt_norm_zero_rpow`:
  $P$-admissible quantizers and $n$-tuples, along with Gâteaux derivative bounds and power-norm
  differentiation formulas.

## Source correspondence

- `main.tex` (`arXiv:2504.08681`, compiled lines 108–187):
  - `\label{eq:e_r(Gamma)}`, Definition 1.1: `quantizerError`, `quantizerError_def`,
    `quantizerError_nonneg`, `quantizerError_rpow_eq_integral`, `quantizerError_eq_of_map`,
    `integrable_infDist_rpow_of_integrable`, `quantizationError`, `quantizationError_def`,
    `quantizationError_nonneg`, `quantizationError_le_quantizerError`,
    `quantizationError_le_integral_norm_rpow`, `IsOptimalQuantizer`, `optimalQuantizers`.
  - Definition 1.2, `\label{eq:WsubseC}`: `IsVoronoiPartition`,
    `IsVoronoiPartition.openVoronoiCell_subset`, `IsVoronoiPartition.mem_iff_unique`,
    `exists_isVoronoiPartition_with_cell`, `exists_isVoronoiPartition`, `voronoiProj`,
    `voronoiProj_eq_of_mem`, `voronoiProj_mem`, `norm_sub_voronoiProj_eq_infDist`,
    `measurable_voronoiProj`, `quantizerError_eq_integral_voronoiProj`,
    `quantizerError_eq_integral_voronoiProj_comp`.
  - `\label{eq:r-distor}`: `distortion`, `distortion_def`, `distortion_nonneg`,
    `distortion_eq_integral_iInf`, `distortion_eq_quantizerError_rpow_of_range`,
    `distortion_eq_quantizerError_rpow`, `quantizationError_rpow_eq_iInf_distortion`,
    `lipschitzWith_distortion_rpow`, `continuous_distortion`, `convexOn_distortion_one`.
  - `\label{eq:admissible}` and norm Gâteaux calculus: `IsAdmissible`, `IsAdmissibleTuple`,
    `IsAdmissible.measure_openVoronoiCell_diff`, `IsAdmissibleTuple.measure_openVoronoiCell_diff`,
    `norm_gateauxDeriv_norm_le_one`, `gateauxDeriv_norm_apply_self`,
    `norm_gateauxDeriv_norm_eq_one`, `hasDerivAt_norm_sub_rpow_of_gateauxDifferentiableAt`,
    `hasDerivAt_norm_zero_rpow`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_08681

/-! ### Quantization Error and Optimal Quantizers -/

section QuantizationError

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The $L^r$-quantization error $e_r(\Gamma, P) = (\int_E d(x, \Gamma)^r \, dP(x))^{1/r}$ of a
finite quantizer $\Gamma \subseteq E$ with respect to a measure $P$. -/
noncomputable def quantizerError (P : Measure E) (r : ℝ) (Γ : Finset E) : ℝ :=
  (∫ x, (Metric.infDist x (Γ : Set E)) ^ r ∂P) ^ r⁻¹

/-- Definitional unfolding of `quantizerError`. -/
lemma quantizerError_def (P : Measure E) (r : ℝ) (Γ : Finset E) :
    quantizerError P r Γ = (∫ x, (Metric.infDist x (Γ : Set E)) ^ r ∂P) ^ r⁻¹ := by rfl

/-- The quantization error `quantizerError P r Γ` is always nonnegative. -/
lemma quantizerError_nonneg (P : Measure E) (r : ℝ) (Γ : Finset E) :
    0 ≤ quantizerError P r Γ := by
  rw [quantizerError_def]
  exact Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg Metric.infDist_nonneg _) _

/-- Raising `quantizerError P r Γ` to the $r$-th power recovers the $L^r$-distortion integral when
$r \ne 0$. -/
lemma quantizerError_rpow_eq_integral (P : Measure E) {r : ℝ} (hr : r ≠ 0) (Γ : Finset E) :
    (quantizerError P r Γ) ^ r = ∫ x, (Metric.infDist x (Γ : Set E)) ^ r ∂P := by
  rw [quantizerError_def]
  exact Real.rpow_inv_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _) hr

/-- The quantization error of the singleton `{0}` equals `(∫ x, ‖x‖ ^ r ∂P) ^ r⁻¹`. -/
lemma quantizerError_singleton_zero (P : Measure E) (r : ℝ) :
    quantizerError P r {0} = (∫ x, ‖x‖ ^ r ∂P) ^ r⁻¹ := by
  rw [quantizerError_def]
  simp only [Finset.coe_singleton, Metric.infDist_singleton, dist_zero_right]

/-- Random-variable pullback formula for `quantizerError`: if $P = \mathbb{P}_X$ is the pushforward
of a measure $\mu$ along a measurable map $X : \Omega \to E$, then
$e_r(\Gamma, P) = (\int d(X(\omega), \Gamma)^r \, d\mu(\omega))^{1/r}$. -/
theorem quantizerError_eq_of_map [OpensMeasurableSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Measure E} {X : Ω → E}
    (hX : Measurable X) (hP : P = Measure.map X μ) (r : ℝ) (Γ : Finset E) :
    quantizerError P r Γ = (∫ ω, (Metric.infDist (X ω) (Γ : Set E)) ^ r ∂μ) ^ r⁻¹ := by
  rw [quantizerError_def, hP, integral_map hX.aemeasurable]
  exact ((Metric.continuous_infDist_pt _).measurable.pow_const r).aestronglyMeasurable

private lemma rpow_add_le_two_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hmax_le : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ r ≤ (2 * max a b) ^ r :=
    Real.rpow_le_rpow (add_nonneg ha hb) hmax_le hr
  have h2 : (2 * max a b) ^ r = (2 : ℝ) ^ r * (max a b) ^ r :=
    Real.mul_rpow (by positivity) (le_max_of_le_left ha)
  have h3 : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left hba]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  calc (a + b) ^ r ≤ (2 : ℝ) ^ r * (max a b) ^ r := h1.trans_eq h2
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by positivity) r)

/-- If $\int \lVert x \rVert^r \, dP(x) < \infty$ with $0 < r$ and $P$ is a finite measure, then
$x \mapsto \lVert x - a \rVert^r$ is $P$-integrable for every $a \in E$. -/
theorem integrable_norm_sub_rpow_of_integrable [OpensMeasurableSpace E] {P : Measure E}
    [IsFiniteMeasure P] {r : ℝ} (hr : 0 < r) (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P)
    (a : E) :
    Integrable (fun x : E ↦ ‖x - a‖ ^ r) P := by
  have hmeas : AEStronglyMeasurable (fun x : E ↦ ‖x - a‖ ^ r) P :=
    (((continuous_id.sub continuous_const).norm).measurable.pow_const r).aestronglyMeasurable
  have hdom : Integrable (fun x : E ↦ (2 : ℝ) ^ r * (‖x‖ ^ r + ‖a‖ ^ r)) P :=
    (hInt.add (integrable_const (‖a‖ ^ r))).const_mul ((2 : ℝ) ^ r)
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
  calc ‖x - a‖ ^ r ≤ (‖x‖ + ‖a‖) ^ r :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le x a) hr.le
    _ ≤ (2 : ℝ) ^ r * (‖x‖ ^ r + ‖a‖ ^ r) :=
        rpow_add_le_two_rpow (norm_nonneg x) (norm_nonneg a) hr.le

/-- If $\int \lVert x \rVert^r \, dP(x) < \infty$ with $0 < r$, $P$ is a finite measure, and
$\Gamma$ is a nonempty finite quantizer, then $x \mapsto d(x, \Gamma)^r$ is $P$-integrable. -/
theorem integrable_infDist_rpow_of_integrable [OpensMeasurableSpace E] {P : Measure E}
    [IsFiniteMeasure P] {r : ℝ} (hr : 0 < r) {Γ : Finset E} (hΓ : Γ.Nonempty)
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) :
    Integrable (fun x : E ↦ (Metric.infDist x (Γ : Set E)) ^ r) P := by
  obtain ⟨a₀, ha₀⟩ := hΓ
  have hmeas : AEStronglyMeasurable (fun x : E ↦ (Metric.infDist x (Γ : Set E)) ^ r) P :=
    ((Metric.continuous_infDist_pt (Γ : Set E)).measurable.pow_const r).aestronglyMeasurable
  refine (integrable_norm_sub_rpow_of_integrable hr hInt a₀).mono' hmeas
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg r)]
  refine Real.rpow_le_rpow Metric.infDist_nonneg ?_ hr.le
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ha₀

/-- The $n$-th level $L^r$-quantization error $e_{r,n}(P, E)$ of $P$, defined as the infimum of
$e_r(\Gamma, P)$ over nonempty finite quantizers $\Gamma \subseteq E$ of cardinality at most $n$.
-/
noncomputable def quantizationError (P : Measure E) (r : ℝ) (n : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ Γ : Finset E, Γ.Nonempty ∧ Γ.card ≤ n ∧ e = quantizerError P r Γ }

/-- Definitional unfolding of `quantizationError`. -/
lemma quantizationError_def (P : Measure E) (r : ℝ) (n : ℕ) :
    quantizationError P r n =
      sInf { e : ℝ | ∃ Γ : Finset E, Γ.Nonempty ∧ Γ.card ≤ n ∧ e = quantizerError P r Γ } := by
  rfl

/-- The $n$-th level quantization error `quantizationError P r n` is nonnegative. -/
lemma quantizationError_nonneg (P : Measure E) (r : ℝ) (n : ℕ) :
    0 ≤ quantizationError P r n := by
  rw [quantizationError_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨Γ, _, _, rfl⟩
  exact quantizerError_nonneg P r Γ

/-- Every nonempty quantizer $\Gamma$ of cardinality at most $n$ bounds `quantizationError P r n`
from above. -/
theorem quantizationError_le_quantizerError (P : Measure E) (r : ℝ) {n : ℕ} {Γ : Finset E}
    (hΓ : Γ.Nonempty) (hcard : Γ.card ≤ n) :
    quantizationError P r n ≤ quantizerError P r Γ := by
  rw [quantizationError_def]
  refine csInf_le ⟨0, ?_⟩ ⟨Γ, hΓ, hcard, rfl⟩
  rintro _ ⟨Γ', _, _, rfl⟩
  exact quantizerError_nonneg P r Γ'

/-- For $1 \le n$, the $n$-th level quantization error is bounded above by the $L^r$-norm
$(\int \lVert x \rVert^r \, dP(x))^{1/r}$, attained by the singleton quantizer `{0}`. -/
theorem quantizationError_le_integral_norm_rpow (P : Measure E) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    quantizationError P r n ≤ (∫ x, ‖x‖ ^ r ∂P) ^ r⁻¹ := by
  rw [← quantizerError_singleton_zero P r]
  exact quantizationError_le_quantizerError P r (Finset.singleton_nonempty 0)
    (by simpa using hn)

/-- Predicate asserting that $\Gamma$ is an $L^r$-optimal $n$-quantizer for $P$: $\Gamma$ is
nonempty, has cardinality at most $n$, and achieves `quantizationError P r n`. -/
def IsOptimalQuantizer (P : Measure E) (r : ℝ) (n : ℕ) (Γ : Finset E) : Prop :=
  Γ.Nonempty ∧ Γ.card ≤ n ∧ quantizerError P r Γ = quantizationError P r n

/-- Definitional equality for `IsOptimalQuantizer`. -/
lemma isOptimalQuantizer_def (P : Measure E) (r : ℝ) (n : ℕ) (Γ : Finset E) :
    IsOptimalQuantizer P r n Γ =
      (Γ.Nonempty ∧ Γ.card ≤ n ∧ quantizerError P r Γ = quantizationError P r n) := by rfl

/-- Membership characterization for `IsOptimalQuantizer`. -/
@[simp, grind =]
lemma isOptimalQuantizer_iff {P : Measure E} {r : ℝ} {n : ℕ} {Γ : Finset E} :
    IsOptimalQuantizer P r n Γ ↔
      Γ.Nonempty ∧ Γ.card ≤ n ∧ quantizerError P r Γ = quantizationError P r n := by
  exact Iff.rfl

/-- The set $\mathcal{C}_{r,n}(P, E)$ of all $L^r$-optimal $n$-quantizers for $P$. -/
def optimalQuantizers (P : Measure E) (r : ℝ) (n : ℕ) : Set (Finset E) :=
  { Γ | IsOptimalQuantizer P r n Γ }

/-- Definitional equality for `optimalQuantizers`. -/
lemma optimalQuantizers_def (P : Measure E) (r : ℝ) (n : ℕ) :
    optimalQuantizers P r n = { Γ | IsOptimalQuantizer P r n Γ } := by rfl

/-- Membership characterization for `optimalQuantizers`. -/
@[simp, grind =]
lemma mem_optimalQuantizers_iff {P : Measure E} {r : ℝ} {n : ℕ} {Γ : Finset E} :
    Γ ∈ optimalQuantizers P r n ↔ IsOptimalQuantizer P r n Γ := by exact Iff.rfl

end QuantizationError

/-! ### Voronoi Partitions and Nearest-Neighbor Projections -/

section VoronoiPartition

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Predicate asserting that $\{C_a : a \in \Gamma\}$ is a Borel measurable Voronoi partition of
$E$ induced by the site set $\Gamma \subseteq E$: each $C_a$ is measurable and contained in the
closed Voronoi cell $V_a(\Gamma)$, the cells are pairwise disjoint on $\Gamma$, and their union
covers $E$. -/
def IsVoronoiPartition (Γ : Set E) (C : E → Set E) : Prop :=
  (∀ a ∈ Γ, MeasurableSet (C a)) ∧
    (∀ a ∈ Γ, C a ⊆ Metric.voronoiCell Γ a) ∧
    Γ.PairwiseDisjoint C ∧
    (⋃ a ∈ Γ, C a) = Set.univ

/-- Definitional equality for `IsVoronoiPartition`. -/
lemma isVoronoiPartition_def (Γ : Set E) (C : E → Set E) :
    IsVoronoiPartition Γ C =
      ((∀ a ∈ Γ, MeasurableSet (C a)) ∧
        (∀ a ∈ Γ, C a ⊆ Metric.voronoiCell Γ a) ∧
        Γ.PairwiseDisjoint C ∧
        (⋃ a ∈ Γ, C a) = Set.univ) := by rfl

/-- Characterization of `IsVoronoiPartition`. -/
@[simp, grind =]
lemma isVoronoiPartition_iff {Γ : Set E} {C : E → Set E} :
    IsVoronoiPartition Γ C ↔
      (∀ a ∈ Γ, MeasurableSet (C a)) ∧
        (∀ a ∈ Γ, C a ⊆ Metric.voronoiCell Γ a) ∧
        Γ.PairwiseDisjoint C ∧
        (⋃ a ∈ Γ, C a) = Set.univ := by exact Iff.rfl

/-- Measurability projection of `IsVoronoiPartition`. -/
lemma IsVoronoiPartition.measurableSet {Γ : Set E} {C : E → Set E}
    (hC : IsVoronoiPartition Γ C) {a : E} (ha : a ∈ Γ) : MeasurableSet (C a) :=
  hC.1 a ha

/-- Closed Voronoi cell inclusion projection of `IsVoronoiPartition`. -/
lemma IsVoronoiPartition.subset_voronoiCell {Γ : Set E} {C : E → Set E}
    (hC : IsVoronoiPartition Γ C) {a : E} (ha : a ∈ Γ) : C a ⊆ Metric.voronoiCell Γ a :=
  hC.2.1 a ha

/-- Pairwise disjointness projection of `IsVoronoiPartition`. -/
lemma IsVoronoiPartition.pairwiseDisjoint {Γ : Set E} {C : E → Set E}
    (hC : IsVoronoiPartition Γ C) : Γ.PairwiseDisjoint C :=
  hC.2.2.1

/-- Space-covering projection of `IsVoronoiPartition`. -/
lemma IsVoronoiPartition.iUnion_eq_univ {Γ : Set E} {C : E → Set E}
    (hC : IsVoronoiPartition Γ C) : (⋃ a ∈ Γ, C a) = Set.univ :=
  hC.2.2.2

/-- Any site set $\Gamma$ admitting a Voronoi partition of a normed group $E$ is nonempty. -/
lemma IsVoronoiPartition.nonempty {Γ : Set E} {C : E → Set E}
    (hC : IsVoronoiPartition Γ C) : Γ.Nonempty := by
  have h0 : (0 : E) ∈ ⋃ a ∈ Γ, C a := by
    rw [hC.iUnion_eq_univ]
    exact Set.mem_univ 0
  obtain ⟨a, ha, _⟩ := Set.mem_iUnion₂.1 h0
  exact ⟨a, ha⟩

/-- Any two sites in $\Gamma$ whose Voronoi partition cells intersect at a point must coincide. -/
lemma IsVoronoiPartition.eq_of_mem {Γ : Set E} {C : E → Set E}
    (hC : IsVoronoiPartition Γ C) {a b x : E} (ha : a ∈ Γ) (hb : b ∈ Γ)
    (hxa : x ∈ C a) (hxb : x ∈ C b) : a = b := by
  by_contra hab
  exact Set.disjoint_left.1 (hC.pairwiseDisjoint ha hb hab) hxa hxb

/-- Every point $x \in E$ lies in the cell $C_a$ for a unique site $a \in \Gamma$. -/
theorem IsVoronoiPartition.existsUnique_mem {Γ : Set E} {C : E → Set E}
    (hC : IsVoronoiPartition Γ C) (x : E) : ∃! a, a ∈ Γ ∧ x ∈ C a := by
  have hx : x ∈ ⋃ a ∈ Γ, C a := by
    rw [hC.iUnion_eq_univ]
    exact Set.mem_univ x
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 hx
  exact ⟨a, ⟨ha, hxa⟩, fun b ⟨hb, hxb⟩ ↦ hC.eq_of_mem hb ha hxb hxa⟩

/-- Uniqueness characterization of membership in a Voronoi partition cell: for $a \in \Gamma$,
$x \in C_a$ holds if and only if $a$ is the only site in $\Gamma$ whose cell contains $x$. -/
theorem IsVoronoiPartition.mem_iff_unique {Γ : Set E} {C : E → Set E}
    (hC : IsVoronoiPartition Γ C) {a x : E} (ha : a ∈ Γ) :
    x ∈ C a ↔ ∀ b ∈ Γ, x ∈ C b → b = a := by
  refine ⟨fun hxa b hb hxb ↦ hC.eq_of_mem hb ha hxb hxa, fun h ↦ ?_⟩
  obtain ⟨b, ⟨hb, hxb⟩, _⟩ := hC.existsUnique_mem x
  rwa [← h b hb hxb]

/-- Every open Voronoi cell $W_a(\Gamma)$ is contained in the corresponding cell $C_a(\Gamma)$ of
any Voronoi partition induced by $\Gamma$. -/
theorem IsVoronoiPartition.openVoronoiCell_subset {Γ : Set E} {C : E → Set E}
    (hC : IsVoronoiPartition Γ C) {a : E} (ha : a ∈ Γ) :
    Metric.openVoronoiCell Γ a ⊆ C a := by
  intro x hx
  obtain ⟨b, ⟨hb, hxb⟩, _⟩ := hC.existsUnique_mem x
  by_cases hba : b = a
  · rwa [← hba]
  · exfalso
    have hV : x ∈ Metric.voronoiCell Γ b := hC.subset_voronoiCell hb hxb
    have hle : dist x b ≤ dist x a := (Metric.mem_voronoiCell_iff.1 hV) a ha
    have hlt : dist x a < dist x b := (Metric.mem_openVoronoiCell_iff.1 hx) b hb hba
    exact hlt.not_ge hle

/-- On the open Voronoi cell $W_a(\Gamma)$, membership in $C_b$ for $b \in \Gamma$ holds if and
only if $b = a$. -/
theorem IsVoronoiPartition.mem_iff_eq_of_mem_openVoronoiCell {Γ : Set E} {C : E → Set E}
    (hC : IsVoronoiPartition Γ C) {a b x : E} (ha : a ∈ Γ) (hb : b ∈ Γ)
    (hx : x ∈ Metric.openVoronoiCell Γ a) : x ∈ C b ↔ b = a :=
  ⟨fun hxb ↦ hC.eq_of_mem hb ha hxb (hC.openVoronoiCell_subset ha hx),
    fun hba ↦ hba ▸ hC.openVoronoiCell_subset ha hx⟩

/-- Given a finite site set $\Gamma \subseteq E$, a site $a_0 \in \Gamma$, and a Borel set
$C_0$ satisfying $W_{a_0}(\Gamma) \subseteq C_0 \subseteq V_{a_0}(\Gamma)$, there exists a
Borel Voronoi partition $\{C_a : a \in \Gamma\}$ induced by $\Gamma$ with $C_{a_0} = C_0$. -/
theorem exists_isVoronoiPartition_with_cell [OpensMeasurableSpace E]
    (Γ : Finset E) {a₀ : E} (ha₀ : a₀ ∈ Γ) {C₀ : Set E} (hC₀_meas : MeasurableSet C₀)
    (hW : Metric.openVoronoiCell (Γ : Set E) a₀ ⊆ C₀)
    (hV : C₀ ⊆ Metric.voronoiCell (Γ : Set E) a₀) :
    ∃ C : E → Set E, IsVoronoiPartition (Γ : Set E) C ∧ C a₀ = C₀ := by
  classical
  let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
  let idx : E → ℕ := fun b ↦ if h : b ∈ Γ then (e ⟨b, h⟩).val else 0
  let C : E → Set E := fun b ↦
    if b = a₀ then C₀
    else if b ∈ Γ then
      (Metric.voronoiCell (Γ : Set E) b \ C₀) \
        ⋃ c ∈ (Γ.erase a₀).filter (fun c ↦ idx c < idx b), Metric.voronoiCell (Γ : Set E) c
    else ∅
  have hCa₀ : C a₀ = C₀ := by simp only [C, ↓reduceIte]
  have hCne : ∀ {b : E}, b ∈ Γ → b ≠ a₀ →
      C b = (Metric.voronoiCell (Γ : Set E) b \ C₀) \
        ⋃ c ∈ (Γ.erase a₀).filter (fun c ↦ idx c < idx b),
          Metric.voronoiCell (Γ : Set E) c := fun {b} hb hba₀ ↦ by
    simp only [C, hba₀, hb, ↓reduceIte]
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩, hCa₀⟩
  · intro b hb
    by_cases hba₀ : b = a₀
    · simpa [hba₀, hCa₀] using hC₀_meas
    · rw [hCne hb hba₀]
      refine ((Metric.isClosed_voronoiCell _ _).measurableSet.diff hC₀_meas).diff ?_
      exact Finset.measurableSet_biUnion _ fun c _ ↦
        (Metric.isClosed_voronoiCell _ _).measurableSet
  · intro b hb
    by_cases hba₀ : b = a₀
    · simpa [hba₀, hCa₀] using hV
    · rw [hCne hb hba₀]
      exact Set.sdiff_subset.trans Set.sdiff_subset
  · intro b hb c hc hbc
    dsimp only [Function.onFun]
    rcases eq_or_ne b a₀ with rfl | hba₀
    · rw [hCa₀, hCne hc hbc.symm]
      refine Set.disjoint_left.2 fun x hx hxc ↦ hxc.1.2 hx
    · rcases eq_or_ne c a₀ with rfl | hca₀
      · rw [hCa₀, hCne hb hbc]
        refine Set.disjoint_right.2 fun x hxc hxb ↦ hxb.1.2 hxc
      · have hidx : idx b ≠ idx c := by
          intro heq
          apply hbc
          have hb' : b ∈ Γ := hb
          have hc' : c ∈ Γ := hc
          have h1 : e ⟨b, hb'⟩ = e ⟨c, hc'⟩ := Fin.ext (by simpa [idx, hb', hc'] using heq)
          exact congrArg Subtype.val (e.injective h1)
        rcases lt_or_gt_of_ne hidx with hlt | hlt
        · refine Set.disjoint_left.2 fun x hxb hxc ↦ ?_
          rw [hCne hc hca₀] at hxc
          have hxbV : x ∈ Metric.voronoiCell (Γ : Set E) b := by
            rw [hCne hb hba₀] at hxb
            exact hxb.1.1
          apply hxc.2
          refine Set.mem_iUnion₂.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hba₀, hb⟩, hlt⟩,
            hxbV⟩
        · refine Set.disjoint_right.2 fun x hxc hxb ↦ ?_
          rw [hCne hb hba₀] at hxb
          have hxcV : x ∈ Metric.voronoiCell (Γ : Set E) c := by
            rw [hCne hc hca₀] at hxc
            exact hxc.1.1
          apply hxb.2
          refine Set.mem_iUnion₂.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hca₀, hc⟩, hlt⟩,
            hxcV⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxC₀ : x ∈ C₀
    · exact ⟨a₀, ha₀, hCa₀.symm ▸ hxC₀⟩
    · have hxW : x ∉ Metric.openVoronoiCell (Γ : Set E) a₀ := fun hxW ↦ hxC₀ (hW hxW)
      simp only [Metric.mem_openVoronoiCell_iff, Finset.mem_coe, not_forall, not_lt] at hxW
      obtain ⟨b₀, hb₀, hb₀a₀, hb₀le⟩ := hxW
      have hcov : (⋃ d ∈ (Γ : Set E), Metric.voronoiCell (Γ : Set E) d) = Set.univ :=
        Metric.iUnion_voronoiCell_of_finite Γ.finite_toSet ⟨a₀, ha₀⟩
      have hx_cov : x ∈ ⋃ d ∈ (Γ : Set E), Metric.voronoiCell (Γ : Set E) d :=
        hcov ▸ Set.mem_univ x
      obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.1 hx_cov
      let S : Finset E := (Γ.erase a₀).filter (fun b ↦ x ∈ Metric.voronoiCell (Γ : Set E) b)
      have hS_ne : S.Nonempty := by
        by_cases hda₀ : d = a₀
        · subst hda₀
          refine ⟨b₀, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hb₀a₀, hb₀⟩, ?_⟩⟩
          exact Metric.mem_voronoiCell_iff.2 fun z hz ↦
            hb₀le.trans ((Metric.mem_voronoiCell_iff.1 hxd) z hz)
        · exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hda₀, hd⟩, hxd⟩⟩
      obtain ⟨b, hbS, hb_min⟩ := S.exists_min_image idx hS_ne
      have hb_erase : b ∈ Γ.erase a₀ := (Finset.mem_filter.1 hbS).1
      have hba₀ : b ≠ a₀ := (Finset.mem_erase.1 hb_erase).1
      have hbΓ : b ∈ Γ := (Finset.mem_erase.1 hb_erase).2
      have hxbV : x ∈ Metric.voronoiCell (Γ : Set E) b := (Finset.mem_filter.1 hbS).2
      refine ⟨b, hbΓ, ?_⟩
      rw [hCne hbΓ hba₀]
      refine ⟨⟨hxbV, hxC₀⟩, ?_⟩
      intro hxU
      obtain ⟨c, hcF, hxcV⟩ := Set.mem_iUnion₂.1 hxU
      rw [Finset.mem_filter] at hcF
      have hcS : c ∈ S := Finset.mem_filter.2 ⟨hcF.1, hxcV⟩
      exact absurd (hb_min c hcS) (not_le_of_gt hcF.2)

/-- Every nonempty finite site set $\Gamma \subseteq E$ induces at least one Borel Voronoi
partition of $E$. -/
theorem exists_isVoronoiPartition [OpensMeasurableSpace E]
    (Γ : Finset E) (hΓ : Γ.Nonempty) :
    ∃ C : E → Set E, IsVoronoiPartition (Γ : Set E) C := by
  obtain ⟨a₀, ha₀⟩ := hΓ
  obtain ⟨C, hC, _⟩ := exists_isVoronoiPartition_with_cell Γ ha₀
    (Metric.isClosed_voronoiCell (Γ : Set E) a₀).measurableSet
    (Metric.openVoronoiCell_subset_voronoiCell (Γ : Set E) a₀) Subset.rfl
  exact ⟨C, hC⟩

/-- The Voronoi nearest-neighbor projection $\mathrm{Proj}_\Gamma(x) = \sum_{a \in \Gamma}
\mathbf{1}_{C_a}(x) \, a$ associated with a finite quantizer $\Gamma$ and a Voronoi partition
$\{C_a : a \in \Gamma\}$ (the source display omits the summand vector factor $a$ in the sum). -/
noncomputable def voronoiProj (Γ : Finset E) (C : E → Set E) (x : E) : E :=
  ∑ a ∈ Γ, (C a).indicator (fun _ ↦ a) x

omit [MeasurableSpace E] in
/-- Definitional unfolding of `voronoiProj`. -/
lemma voronoiProj_def (Γ : Finset E) (C : E → Set E) (x : E) :
    voronoiProj Γ C x = ∑ a ∈ Γ, (C a).indicator (fun _ ↦ a) x := by rfl

/-- If $x \in C_a$ for a Voronoi partition $C$ of $\Gamma$ and $a \in \Gamma$, then
$\mathrm{Proj}_\Gamma(x) = a$. -/
theorem voronoiProj_eq_of_mem {Γ : Finset E} {C : E → Set E}
    (hC : IsVoronoiPartition (Γ : Set E) C) {a x : E} (ha : a ∈ Γ) (hx : x ∈ C a) :
    voronoiProj Γ C x = a := by
  rw [voronoiProj_def]
  rw [Finset.sum_eq_single a]
  · exact Set.indicator_of_mem hx _
  · intro b hb hba
    have hdisj : Disjoint (C a) (C b) := hC.pairwiseDisjoint ha hb hba.symm
    exact Set.indicator_of_notMem (Set.disjoint_left.1 hdisj hx) _
  · intro hna
    exact absurd ha hna

/-- For any Voronoi partition $C$ of $\Gamma$, `voronoiProj Γ C x` belongs to $\Gamma$ for every
$x \in E$. -/
theorem voronoiProj_mem {Γ : Finset E} {C : E → Set E}
    (hC : IsVoronoiPartition (Γ : Set E) C) (x : E) :
    voronoiProj Γ C x ∈ Γ := by
  obtain ⟨a, ⟨ha, hxa⟩, _⟩ := hC.existsUnique_mem x
  rwa [voronoiProj_eq_of_mem hC ha hxa]

/-- For any Voronoi partition $C$ of $\Gamma$ and every $x \in E$,
$\lVert x - \mathrm{Proj}_\Gamma(x) \rVert = d(x, \Gamma)$. -/
theorem norm_sub_voronoiProj_eq_infDist {Γ : Finset E} {C : E → Set E}
    (hC : IsVoronoiPartition (Γ : Set E) C) (x : E) :
    ‖x - voronoiProj Γ C x‖ = Metric.infDist x (Γ : Set E) := by
  obtain ⟨a, ⟨ha, hxa⟩, _⟩ := hC.existsUnique_mem x
  rw [voronoiProj_eq_of_mem hC ha hxa, ← dist_eq_norm]
  exact Metric.dist_eq_infDist_of_mem_voronoiCell ha (hC.subset_voronoiCell ha hxa)

/-- Any Voronoi projection `voronoiProj Γ C` induced by a Voronoi partition is measurable. -/
theorem measurable_voronoiProj {Γ : Finset E} {C : E → Set E}
    (hC : IsVoronoiPartition (Γ : Set E) C) :
    Measurable (voronoiProj Γ C) := by
  classical
  intro s _
  have hpre : voronoiProj Γ C ⁻¹' s = ⋃ a ∈ Γ, if a ∈ s then C a else ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨a, ⟨ha, hxa⟩, _⟩ := hC.existsUnique_mem x
      rw [voronoiProj_eq_of_mem hC ha hxa] at hx
      exact ⟨a, ha, by simpa [hx]⟩
    · rintro ⟨a, ha, hxa⟩
      by_cases has : a ∈ s
      · simp only [has, ↓reduceIte] at hxa
        rwa [voronoiProj_eq_of_mem hC ha hxa]
      · simp only [has, ↓reduceIte, Set.mem_empty_iff_false] at hxa
  rw [hpre]
  refine Finset.measurableSet_biUnion Γ fun a ha ↦ ?_
  split_ifs
  · exact hC.measurableSet ha
  · exact MeasurableSet.empty

/-- Quantization error expressed via any Voronoi projection:
$e_r(\Gamma, P) = (\int \lVert x - \mathrm{Proj}_\Gamma(x) \rVert^r \, dP(x))^{1/r}$. -/
theorem quantizerError_eq_integral_voronoiProj (P : Measure E) (r : ℝ)
    {Γ : Finset E} {C : E → Set E} (hC : IsVoronoiPartition (Γ : Set E) C) :
    quantizerError P r Γ = (∫ x, ‖x - voronoiProj Γ C x‖ ^ r ∂P) ^ r⁻¹ := by
  rw [quantizerError_def]
  simp_rw [norm_sub_voronoiProj_eq_infDist hC]

/-- Random-variable Voronoi quantization identity: if $P = \mathbb{P}_X$ for a measurable map
$X : \Omega \to E$, then $e_r(\Gamma, P)$ equals
$(\int \lVert X(\omega) - \mathrm{Proj}_\Gamma(X(\omega)) \rVert^r \, d\mu(\omega))^{1/r}$. -/
theorem quantizerError_eq_integral_voronoiProj_comp [OpensMeasurableSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Measure E} {X : Ω → E}
    (hX : Measurable X) (hP : P = Measure.map X μ) (r : ℝ)
    {Γ : Finset E} {C : E → Set E} (hC : IsVoronoiPartition (Γ : Set E) C) :
    quantizerError P r Γ = (∫ ω, ‖X ω - voronoiProj Γ C (X ω)‖ ^ r ∂μ) ^ r⁻¹ := by
  rw [quantizerError_eq_of_map hX hP r Γ]
  simp_rw [norm_sub_voronoiProj_eq_infDist hC]

end VoronoiPartition

/-! ### $L^r$-Distortion Function -/

section Distortion

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The $L^r$-distortion function of level $n$,
$G_{r,n}^P(a_1, \dots, a_n) = \int_E \min_{1 \le i \le n} \lVert x - a_i \rVert^r \, dP(x)$
on $E^n$. -/
noncomputable def distortion (P : Measure E) (r : ℝ) (n : ℕ) (a : Fin n → E) : ℝ :=
  ∫ x, (Metric.infDist x (Set.range a)) ^ r ∂P

/-- Definitional unfolding of `distortion`. -/
lemma distortion_def (P : Measure E) (r : ℝ) (n : ℕ) (a : Fin n → E) :
    distortion P r n a = ∫ x, (Metric.infDist x (Set.range a)) ^ r ∂P := by rfl

/-- The $L^r$-distortion function `distortion P r n` is nonnegative everywhere. -/
lemma distortion_nonneg (P : Measure E) (r : ℝ) (n : ℕ) (a : Fin n → E) :
    0 ≤ distortion P r n a := by
  rw [distortion_def]
  exact integral_nonneg fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _

/-- Pointwise expression of `distortion` as the integral of the finite infimum
$\inf_{i} \lVert x - a_i \rVert^r$ when $n > 0$ and $r > 0$. -/
theorem distortion_eq_integral_iInf (P : Measure E) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n)
    (a : Fin n → E) :
    distortion P r n a = ∫ x, (⨅ i : Fin n, ‖x - a i‖ ^ r) ∂P := by
  rw [distortion_def]
  congr 1
  ext x
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : (Set.range a).Nonempty := ⟨a ⟨0, hn⟩, Set.mem_range_self _⟩
  obtain ⟨y, hy, hmin⟩ := (Set.finite_range a).isCompact.exists_infDist_eq_dist hne x
  obtain ⟨i₀, rfl⟩ := hy
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun i ↦ ?_
    refine Real.rpow_le_rpow Metric.infDist_nonneg ?_ hr.le
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (Set.mem_range_self i)
  · calc ⨅ i : Fin n, ‖x - a i‖ ^ r ≤ ‖x - a i₀‖ ^ r :=
          ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i₀
      _ = (Metric.infDist x (Set.range a)) ^ r := by rw [← dist_eq_norm, hmin]

/-- For $n = 1$, the distortion function simplifies to $\int \lVert x - a_0 \rVert^r \, dP(x)$. -/
theorem distortion_eq_integral_norm_sub_rpow_one (P : Measure E) (r : ℝ) (a : Fin 1 → E) :
    distortion P r 1 a = ∫ x, ‖x - a 0‖ ^ r ∂P := by
  have hrange : Set.range a = {a 0} := by
    ext y
    simp [Unique.exists_iff, eq_comm]
  rw [distortion_def, hrange]
  simp only [Metric.infDist_singleton, dist_eq_norm]

/-- Relation between tuple distortion and set quantization error for any finite quantizer
$\Gamma$ equal to $\mathrm{range}(a)$ whenever $r \ne 0$. -/
theorem distortion_eq_quantizerError_rpow_of_range (P : Measure E) {r : ℝ} (hr : r ≠ 0) {n : ℕ}
    {a : Fin n → E} {Γ : Finset E} (hΓ : (Γ : Set E) = Set.range a) :
    distortion P r n a = (quantizerError P r Γ) ^ r := by
  rw [quantizerError_rpow_eq_integral P hr, distortion_def, hΓ]

/-- Relation between tuple distortion and set quantization error:
$G_{r,n}^P(a) = e_r(\mathrm{range}(a), P)^r$ whenever $r \ne 0$. -/
theorem distortion_eq_quantizerError_rpow [DecidableEq E] (P : Measure E) {r : ℝ} (hr : r ≠ 0)
    (n : ℕ) (a : Fin n → E) :
    distortion P r n a = (quantizerError P r (Finset.image a Finset.univ)) ^ r :=
  distortion_eq_quantizerError_rpow_of_range P hr (by simp)

/-- The $r$-th power of the $n$-th level quantization error equals the infimum of the distortion
function: $e_{r,n}(P, E)^r = \inf_{a \in E^n} G_{r,n}^P(a)$ for $n > 0$ and $r > 0$. -/
theorem quantizationError_rpow_eq_iInf_distortion (P : Measure E) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) :
    (quantizationError P r n) ^ r = ⨅ a : Fin n → E, distortion P r n a := by
  classical
  have hne_E : Nonempty (Fin n → E) := ⟨0⟩
  have hbdd : BddBelow (Set.range (distortion P r n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact distortion_nonneg P r n a
  refine le_antisymm ?_ ?_
  · have h_rpow_le : ∀ a : Fin n → E, (quantizationError P r n) ^ r ≤ distortion P r n a := by
      intro a
      let Γ : Finset E := Finset.image a Finset.univ
      have hΓ_ne : Γ.Nonempty := ⟨a ⟨0, hn⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
      have hΓ_card : Γ.card ≤ n := by
        simpa [Γ] using (Finset.card_image_le (f := a) (s := Finset.univ))
      have hle : quantizationError P r n ≤ quantizerError P r Γ :=
        quantizationError_le_quantizerError P r hΓ_ne hΓ_card
      rw [distortion_eq_quantizerError_rpow P hr.ne' n a]
      exact Real.rpow_le_rpow (quantizationError_nonneg P r n) hle hr.le
    exact le_ciInf h_rpow_le
  · have hinf_nonneg : 0 ≤ ⨅ a : Fin n → E, distortion P r n a :=
      le_ciInf fun a ↦ distortion_nonneg P r n a
    have hle_e : (⨅ a : Fin n → E, distortion P r n a) ^ r⁻¹ ≤ quantizationError P r n := by
      rw [quantizationError_def]
      refine le_csInf ?_ ?_
      · exact ⟨quantizerError P r {0}, {0}, Finset.singleton_nonempty 0,
          by simp; omega, rfl⟩
      · rintro _ ⟨Γ, hΓ_ne, hΓ_card, rfl⟩
        obtain ⟨a₀, ha₀⟩ := hΓ_ne
        have hsurj : ∃ f : Fin n → E, Set.range f = (Γ : Set E) := by
          let e := Γ.equivFin
          let f : Fin n → E := fun i ↦
            if hi : i.val < Γ.card then (e.symm ⟨i.val, hi⟩).1 else a₀
          refine ⟨f, ?_⟩
          ext y
          constructor
          · rintro ⟨i, rfl⟩
            dsimp [f]
            split_ifs with hi
            · exact (e.symm ⟨i.val, hi⟩).2
            · exact ha₀
          · intro hy
            let k := e ⟨y, hy⟩
            have hk_lt_n : k.val < n := lt_of_lt_of_le k.isLt hΓ_card
            refine ⟨⟨k.val, hk_lt_n⟩, ?_⟩
            dsimp [f]
            simp only [k.isLt]
            exact congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)
        obtain ⟨a, ha_range⟩ := hsurj
        have hdist_le : (⨅ b : Fin n → E, distortion P r n b) ≤ distortion P r n a :=
          ciInf_le hbdd a
        have hdist_eq : distortion P r n a = (quantizerError P r Γ) ^ r := by
          rw [distortion_def, quantizerError_rpow_eq_integral P hr.ne', ha_range]
        rw [hdist_eq] at hdist_le
        calc (⨅ b : Fin n → E, distortion P r n b) ^ r⁻¹
          _ ≤ ((quantizerError P r Γ) ^ r) ^ r⁻¹ :=
            Real.rpow_le_rpow hinf_nonneg hdist_le (inv_nonneg.2 hr.le)
          _ = quantizerError P r Γ :=
            Real.rpow_rpow_inv (quantizerError_nonneg P r Γ) hr.ne'
    calc ⨅ a : Fin n → E, distortion P r n a
      _ = ((⨅ a : Fin n → E, distortion P r n a) ^ r⁻¹) ^ r :=
        (Real.rpow_inv_rpow hinf_nonneg hr.ne').symm
      _ ≤ (quantizationError P r n) ^ r :=
        Real.rpow_le_rpow (Real.rpow_nonneg hinf_nonneg _) hle_e hr.le

omit [MeasurableSpace E] in
private lemma infDist_range_le_add_dist {n : ℕ} (hn : 0 < n) (a b : Fin n → E) (x : E) :
    Metric.infDist x (Set.range a) ≤ Metric.infDist x (Set.range b) + dist a b := by
  have hne : (Set.range b).Nonempty := ⟨b ⟨0, hn⟩, Set.mem_range_self _⟩
  obtain ⟨y, hy, hmin⟩ := (Set.finite_range b).isCompact.exists_infDist_eq_dist hne x
  obtain ⟨i, rfl⟩ := hy
  calc Metric.infDist x (Set.range a) ≤ dist x (a i) :=
        Metric.infDist_le_dist_of_mem (Set.mem_range_self i)
    _ ≤ dist x (b i) + dist (b i) (a i) := dist_triangle x (b i) (a i)
    _ ≤ Metric.infDist x (Set.range b) + dist a b := by
      rw [hmin, dist_comm (b i) (a i)]
      gcongr
      exact dist_le_pi_dist a b i

/-- For $n > 0$, $r \ge 1$, and a probability measure $P$ with
$\int \lVert x \rVert^r \, dP(x) < \infty$, the map $a \mapsto (G_{r,n}^P(a))^{1/r}$ on $E^n$
($\ell^\infty$-metric) is $1$-Lipschitz. -/
theorem lipschitzWith_distortion_rpow [OpensMeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 0 < n)
    (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) :
    LipschitzWith 1 (fun a : Fin n → E ↦ (distortion P r n a) ^ r⁻¹) := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let p : ℝ≥0∞ := ENNReal.ofReal r
  have hp0 : p ≠ 0 := by simp [p, hr_pos]
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_ge_one : 1 ≤ p := ENNReal.one_le_ofReal.2 hr
  have hp_toReal : p.toReal = r := ENNReal.toReal_ofReal hr_pos.le
  let f : (Fin n → E) → E → ℝ := fun a x ↦ Metric.infDist x (Set.range a)
  have hf_meas : ∀ a, AEStronglyMeasurable (f a) P := fun a ↦
    (Metric.continuous_infDist_pt (Set.range a)).measurable.aestronglyMeasurable
  have hf_memLp : ∀ a, MemLp (f a) p P := by
    intro a
    rw [← integrable_norm_rpow_iff (hf_meas a) hp0 hp_top, hp_toReal]
    let Γ : Finset E := Finset.image a Finset.univ
    have hΓ_ne : Γ.Nonempty := ⟨a ⟨0, hn⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
    have hΓ_coe : (Γ : Set E) = Set.range a := by simp [Γ]
    have hInt_Γ := integrable_infDist_rpow_of_integrable hr_pos hΓ_ne hInt
    refine hInt_Γ.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp [f]
    rw [hΓ_coe, abs_of_nonneg Metric.infDist_nonneg]
  have h_lp_eq : ∀ a, lpNorm (f a) p P = (distortion P r n a) ^ r⁻¹ := by
    intro a
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp_top (hf_meas a), hp_toReal, distortion_def]
    congr 2
    ext x
    rw [Real.norm_of_nonneg Metric.infDist_nonneg]
  have h_one_side : ∀ a b : Fin n → E,
      (distortion P r n a) ^ r⁻¹ ≤ (distortion P r n b) ^ r⁻¹ + dist a b := by
    intro a b
    let g : E → ℝ := fun _ ↦ dist a b
    have hg_memLp : MemLp g p P := memLp_const (dist a b)
    have hle_pt : ∀ x, ‖f a x‖ ≤ (f b + g) x := fun x ↦ by
      rw [Real.norm_of_nonneg Metric.infDist_nonneg]
      exact infDist_range_le_add_dist hn a b x
    have h1 : lpNorm (f a) p P ≤ lpNorm (f b + g) p P :=
      lpNorm_mono_real ((hf_memLp b).add hg_memLp) hle_pt
    have h2 : lpNorm (f b + g) p P ≤ lpNorm (f b) p P + lpNorm g p P :=
      lpNorm_add_le (hf_memLp b) hp_ge_one
    have h3 : lpNorm g p P = dist a b := by
      rw [lpNorm_const' hp0 hp_top (dist a b), hp_toReal, Real.norm_of_nonneg dist_nonneg,
        probReal_univ, Real.one_rpow, mul_one]
    linarith [h_lp_eq a, h_lp_eq b]
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [h_one_side a b]
  · rw [dist_comm] at *
    linarith [h_one_side b a]

/-- For $n > 0$ and $r > 0$, if $P$ is a finite measure with
$\int \lVert x \rVert^r \, dP(x) < \infty$, then the distortion function
$G_{r,n}^P : E^n \to \mathbb{R}$ is continuous. -/
theorem continuous_distortion [OpensMeasurableSpace E] {P : Measure E} [IsFiniteMeasure P]
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) :
    Continuous (distortion P r n) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  let i₀ : Fin n := ⟨0, hn⟩
  let F : (Fin n → E) → E → ℝ := fun a x ↦ (Metric.infDist x (Set.range a)) ^ r
  let bound : E → ℝ := fun x ↦ (2 : ℝ) ^ r * (‖x‖ ^ r + (‖a₀ i₀‖ + 1) ^ r)
  have hF_meas : ∀ a, AEStronglyMeasurable (F a) P := fun a ↦
    ((Metric.continuous_infDist_pt (Set.range a)).measurable.pow_const r).aestronglyMeasurable
  have hbound_int : Integrable bound P :=
    (hInt.add (integrable_const ((‖a₀ i₀‖ + 1) ^ r))).const_mul ((2 : ℝ) ^ r)
  have h_bound : ∀ᶠ a in 𝓝 a₀, ∀ᵐ x ∂P, ‖F a x‖ ≤ bound x := by
    refine Metric.eventually_nhds_iff_ball.2 ⟨1, zero_lt_one, fun a ha ↦ ?_⟩
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg r)]
    have hai₀ : ‖a i₀‖ ≤ ‖a₀ i₀‖ + 1 := by
      have hd : dist (a i₀) (a₀ i₀) < 1 := (dist_le_pi_dist a a₀ i₀).trans_lt (mem_ball.1 ha)
      rw [dist_eq_norm] at hd
      calc ‖a i₀‖ = ‖(a i₀ - a₀ i₀) + a₀ i₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖a i₀ - a₀ i₀‖ + ‖a₀ i₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖a₀ i₀‖ := by gcongr
        _ = ‖a₀ i₀‖ + 1 := add_comm _ _
    have hinf_le : Metric.infDist x (Set.range a) ≤ ‖x‖ + (‖a₀ i₀‖ + 1) := by
      calc Metric.infDist x (Set.range a) ≤ dist x (a i₀) :=
            Metric.infDist_le_dist_of_mem (Set.mem_range_self i₀)
        _ = ‖x - a i₀‖ := dist_eq_norm x (a i₀)
        _ ≤ ‖x‖ + ‖a i₀‖ := norm_sub_le x (a i₀)
        _ ≤ ‖x‖ + (‖a₀ i₀‖ + 1) := by gcongr
    calc (Metric.infDist x (Set.range a)) ^ r ≤ (‖x‖ + (‖a₀ i₀‖ + 1)) ^ r :=
          Real.rpow_le_rpow Metric.infDist_nonneg hinf_le hr.le
      _ ≤ bound x :=
          rpow_add_le_two_rpow (norm_nonneg x) (by positivity) hr.le
  have h_cont : ∀ᵐ x ∂P, ContinuousAt (fun a ↦ F a x) a₀ := by
    filter_upwards with x
    have h_lip : LipschitzWith 1 (fun a : Fin n → E ↦ Metric.infDist x (Set.range a)) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
      refine ⟨?_, ?_⟩
      · linarith [infDist_range_le_add_dist hn a b x]
      · rw [dist_comm] at *
        linarith [infDist_range_le_add_dist hn b a x]
    exact (h_lip.continuous.rpow_const fun _ ↦ Or.inr hr.le).continuousAt
  exact continuousAt_of_dominated (Eventually.of_forall hF_meas) h_bound hbound_int h_cont

/-- For $r \ge 1$, the $1$-point $L^r$-distortion function $G_{r,1}^P$ is convex on $E^1$. -/
theorem convexOn_distortion_one [NormedSpace ℝ E] [OpensMeasurableSpace E] {P : Measure E}
    [IsFiniteMeasure P] {r : ℝ} (hr : 1 ≤ r) (hInt : Integrable (fun x : E ↦ ‖x‖ ^ r) P) :
    ConvexOn ℝ Set.univ (distortion P r 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
  simp only [distortion_eq_integral_norm_sub_rpow_one, smul_eq_mul]
  have ha_int : Integrable (fun x : E ↦ ‖x - a 0‖ ^ r) P :=
    integrable_norm_sub_rpow_of_integrable hr_pos hInt (a 0)
  have hb_int : Integrable (fun x : E ↦ ‖x - b 0‖ ^ r) P :=
    integrable_norm_sub_rpow_of_integrable hr_pos hInt (b 0)
  have h_rhs_int : Integrable (fun x : E ↦ s * ‖x - a 0‖ ^ r + t * ‖x - b 0‖ ^ r) P :=
    (ha_int.const_mul s).add (hb_int.const_mul t)
  have h_lhs_int : Integrable (fun x : E ↦ ‖x - (s • a + t • b) 0‖ ^ r) P :=
    integrable_norm_sub_rpow_of_integrable hr_pos hInt ((s • a + t • b) 0)
  have hpt : ∀ x : E,
      ‖x - (s • a + t • b) 0‖ ^ r ≤ s * ‖x - a 0‖ ^ r + t * ‖x - b 0‖ ^ r := by
    intro x
    have hlin : x - (s • a + t • b) 0 = s • (x - a 0) + t • (x - b 0) := by
      simp only [Pi.add_apply, Pi.smul_apply]
      calc x - (s • a 0 + t • b 0)
        _ = (1 : ℝ) • x - (s • a 0 + t • b 0) := by rw [one_smul]
        _ = (s + t) • x - (s • a 0 + t • b 0) := by rw [hst]
        _ = s • (x - a 0) + t • (x - b 0) := by module
    rw [hlin]
    simpa only [smul_eq_mul] using
      (TauCeti.convexOn_norm_rpow hr).2 (Set.mem_univ (x - a 0))
        (Set.mem_univ (x - b 0)) hs ht hst
  calc ∫ x, ‖x - (s • a + t • b) 0‖ ^ r ∂P
    _ ≤ ∫ x, s * ‖x - a 0‖ ^ r + t * ‖x - b 0‖ ^ r ∂P :=
      integral_mono h_lhs_int h_rhs_int hpt
    _ = (∫ x, s * ‖x - a 0‖ ^ r ∂P) + ∫ x, t * ‖x - b 0‖ ^ r ∂P :=
      integral_add (ha_int.const_mul s) (hb_int.const_mul t)
    _ = s * (∫ x, ‖x - a 0‖ ^ r ∂P) + t * ∫ x, ‖x - b 0‖ ^ r ∂P := by
      rw [integral_const_mul, integral_const_mul]

end Distortion

/-! ### Admissibility and Norm Gâteaux Derivative Helpers -/

section AdmissibilityAndGateaux

variable {E : Type*} [NormedAddCommGroup E]

section Admissible

variable [MeasurableSpace E]

/-- A quantizer $\Gamma \subseteq E$ is $P$-admissible if the union of its open Voronoi cells has
$P$-measure $1$. -/
def IsAdmissible (P : Measure E) (Γ : Set E) : Prop :=
  P (⋃ a ∈ Γ, Metric.openVoronoiCell Γ a) = 1

/-- Definitional equality for `IsAdmissible`. -/
lemma isAdmissible_def (P : Measure E) (Γ : Set E) :
    IsAdmissible P Γ = (P (⋃ a ∈ Γ, Metric.openVoronoiCell Γ a) = 1) := by rfl

/-- Characterization of `IsAdmissible`. -/
@[simp, grind =]
lemma isAdmissible_iff {P : Measure E} {Γ : Set E} :
    IsAdmissible P Γ ↔ P (⋃ a ∈ Γ, Metric.openVoronoiCell Γ a) = 1 := by exact Iff.rfl

/-- An $n$-tuple $a \in E^n$ is $P$-admissible if its components are pairwise distinct and the
associated quantizer $\mathrm{range}(a)$ is $P$-admissible. -/
def IsAdmissibleTuple (P : Measure E) {n : ℕ} (a : Fin n → E) : Prop :=
  Function.Injective a ∧ IsAdmissible P (Set.range a)

/-- Definitional equality for `IsAdmissibleTuple`. -/
lemma isAdmissibleTuple_def (P : Measure E) {n : ℕ} (a : Fin n → E) :
    IsAdmissibleTuple P a = (Function.Injective a ∧ IsAdmissible P (Set.range a)) := by rfl

/-- Characterization of `IsAdmissibleTuple`. -/
@[simp, grind =]
lemma isAdmissibleTuple_iff {P : Measure E} {n : ℕ} {a : Fin n → E} :
    IsAdmissibleTuple P a ↔ Function.Injective a ∧ IsAdmissible P (Set.range a) := by
  exact Iff.rfl

/-- For a $P$-admissible finite quantizer $\Gamma$ and any Voronoi partition
$\{C_a : a \in \Gamma\}$, the difference $C_a \setminus W_a(\Gamma)$ is $P$-null for every
$a \in \Gamma$. -/
theorem IsAdmissible.measure_openVoronoiCell_diff [OpensMeasurableSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {Γ : Set E} (hΓ_fin : Γ.Finite)
    (hΓ : IsAdmissible P Γ) {C : E → Set E} (hC : IsVoronoiPartition Γ C)
    {a : E} (ha : a ∈ Γ) :
    P (C a \ Metric.openVoronoiCell Γ a) = 0 := by
  let U : Set E := ⋃ b ∈ Γ, Metric.openVoronoiCell Γ b
  have hU_open : IsOpen U :=
    isOpen_biUnion fun b _ ↦ Metric.isOpen_openVoronoiCell_of_finite hΓ_fin b
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_compl : P Uᶜ = 0 := by
    rw [measure_compl hU_meas (measure_ne_top P U), measure_univ, isAdmissible_iff.1 hΓ, tsub_self]
  have hsub : C a \ Metric.openVoronoiCell Γ a ⊆ Uᶜ := by
    intro x ⟨hxCa, hxWa⟩
    simp only [U, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro b hb hxWb
    by_cases hba : b = a
    · subst hba; exact hxWa hxWb
    · exact Set.disjoint_left.1 (hC.pairwiseDisjoint ha hb (Ne.symm hba)) hxCa
        (hC.openVoronoiCell_subset hb hxWb)
  exact measure_mono_null hsub hU_compl

/-- For a $P$-admissible $n$-tuple $a \in E^n$ and any Voronoi partition
$\{C_b : b \in \mathrm{range}(a)\}$, the difference $C_{a_i} \setminus W_{a_i}(\mathrm{range}(a))$
is $P$-null for every $i$. -/
theorem IsAdmissibleTuple.measure_openVoronoiCell_diff [OpensMeasurableSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {n : ℕ} {a : Fin n → E}
    (ha : IsAdmissibleTuple P a) {C : E → Set E} (hC : IsVoronoiPartition (Set.range a) C)
    (i : Fin n) :
    P (C (a i) \ Metric.openVoronoiCell (Set.range a) (a i)) = 0 :=
  (isAdmissibleTuple_iff.1 ha).2.measure_openVoronoiCell_diff (Set.finite_range a) hC
    (Set.mem_range_self i)

end Admissible

section NormGateaux

variable [NormedSpace ℝ E]

/-- The Gâteaux derivative of the norm $\lVert \cdot \rVert$ at any point $u \in E$ has operator
norm at most $1$. -/
theorem norm_gateauxDeriv_norm_le_one (u : E) :
    ‖gateauxDeriv ℝ (norm : E → ℝ) u‖ ≤ 1 := by
  by_cases h : GateauxDifferentiableAt ℝ (norm : E → ℝ) u
  · have hlip : LipschitzWith 1 (norm : E → ℝ) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      simpa only [dist_eq_norm] using abs_norm_sub_norm_le x y
    simpa using h.hasGateauxDerivAt.opNorm_le_of_lipschitzOn
      Filter.univ_mem hlip.lipschitzOnWith
  · rw [gateauxDeriv_zero_of_not_gateauxDifferentiableAt h, norm_zero]
    exact zero_le_one

/-- Whenever the norm is Gâteaux differentiable at $u \in E$, evaluating its Gâteaux derivative at
$u$ gives $\lVert u \rVert$. -/
theorem gateauxDeriv_norm_apply_self {u : E}
    (hu : GateauxDifferentiableAt ℝ (norm : E → ℝ) u) :
    gateauxDeriv ℝ (norm : E → ℝ) u u = ‖u‖ := by
  have hline : HasLineDerivAt ℝ (norm : E → ℝ) ‖u‖ u u := by
    rw [HasLineDerivAt]
    have hconst : HasDerivAt (fun t : ℝ ↦ (1 + t) * ‖u‖) ‖u‖ 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      simpa using hd.mul_const ‖u‖
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t (ht : -1 < t)
    have hpos : 0 < 1 + t := by linarith
    have heq : u + t • u = (1 + t) • u := by module
    rw [heq, norm_smul, Real.norm_of_nonneg hpos.le]
  exact (hu.hasGateauxDerivAt u).unique hline

/-- Whenever the norm is Gâteaux differentiable at $u \ne 0$, its Gâteaux derivative belongs to
the unit sphere of $E^*$. -/
theorem norm_gateauxDeriv_norm_eq_one {u : E} (hu0 : u ≠ 0)
    (hu : GateauxDifferentiableAt ℝ (norm : E → ℝ) u) :
    ‖gateauxDeriv ℝ (norm : E → ℝ) u‖ = 1 := by
  refine le_antisymm (norm_gateauxDeriv_norm_le_one u) ?_
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have h1 : ‖u‖ ≤ ‖gateauxDeriv ℝ (norm : E → ℝ) u‖ * ‖u‖ := by
    calc ‖u‖ = gateauxDeriv ℝ (norm : E → ℝ) u u := (gateauxDeriv_norm_apply_self hu).symm
      _ ≤ ‖gateauxDeriv ℝ (norm : E → ℝ) u u‖ := le_abs_self _
      _ ≤ ‖gateauxDeriv ℝ (norm : E → ℝ) u‖ * ‖u‖ :=
        (gateauxDeriv ℝ (norm : E → ℝ) u).le_opNorm u
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using h1) hnorm_pos

/-- Directional derivative of $t \mapsto \lVert x - (b + t v) \rVert^r$ at $t = 0$ when $x \ne b$
and the norm is Gâteaux differentiable at $b - x$. -/
theorem hasDerivAt_norm_sub_rpow_of_gateauxDifferentiableAt
    {r : ℝ} {x b v : E} (hxb : x ≠ b)
    (hu : GateauxDifferentiableAt ℝ (norm : E → ℝ) (b - x)) :
    HasDerivAt (fun t : ℝ ↦ ‖x - (b + t • v)‖ ^ r)
      (r * ‖x - b‖ ^ (r - 1) * gateauxDeriv ℝ (norm : E → ℝ) (b - x) v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ ‖(b - x) + t • v‖)
      (gateauxDeriv ℝ (norm : E → ℝ) (b - x) v) 0 := by
    simpa only [HasLineDerivAt] using hu.hasGateauxDerivAt v
  have heq : (fun t : ℝ ↦ ‖x - (b + t • v)‖ ^ r) = fun t : ℝ ↦ ‖(b - x) + t • v‖ ^ r := by
    ext t
    rw [← norm_neg (x - (b + t • v))]
    congr 2
    module
  have hnorm_ne : ‖(b - x) + (0 : ℝ) • v‖ ≠ 0 := by
    simp only [zero_smul, add_zero, ne_eq, norm_eq_zero]
    exact sub_ne_zero.2 hxb.symm
  have hrpow := hline.rpow_const (p := r) (Or.inl hnorm_ne)
  have hderiv_eq :
      gateauxDeriv ℝ (norm : E → ℝ) (b - x) v * r * ‖(b - x) + (0 : ℝ) • v‖ ^ (r - 1) =
        r * ‖x - b‖ ^ (r - 1) * gateauxDeriv ℝ (norm : E → ℝ) (b - x) v := by
    simp only [zero_smul, add_zero, norm_sub_rev]
    ring
  rw [heq]
  exact hderiv_eq ▸ hrpow

/-- For $r > 1$ and any direction $v \in E$, the map $t \mapsto \lVert t v \rVert^r$ has
derivative $0$ at $t = 0$. -/
theorem hasDerivAt_norm_zero_rpow {r : ℝ} (hr : 1 < r) (v : E) :
    HasDerivAt (fun t : ℝ ↦ ‖t • v‖ ^ r) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_smul, norm_zero, Real.zero_rpow (zero_lt_one.trans hr).ne', sub_zero]
  have hr1_pos : 0 < r - 1 := sub_pos.2 hr
  have hlim_abs : Tendsto (fun t : ℝ ↦ |t| ^ (r - 1) * ‖v‖ ^ r) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ |t| ^ (r - 1) * ‖v‖ ^ r) 0 :=
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hr1_pos.le).mul continuous_const).continuousAt
    have h0 : |(0 : ℝ)| ^ (r - 1) * ‖v‖ ^ r = 0 := by
      simp [Real.zero_rpow hr1_pos.ne']
    exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hlim_abs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [zero_add, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg t) (norm_nonneg v),
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg t) r)
      (Real.rpow_nonneg (norm_nonneg v) r))]
  have hpow : |t|⁻¹ * |t| ^ r = |t| ^ (r - 1) := by
    rw [Real.rpow_sub (abs_pos.2 ht), Real.rpow_one, div_eq_inv_mul]
  rw [← mul_assoc, hpow]

end NormGateaux

end AdmissibilityAndGateaux

end Papers.arxiv_2504_08681
