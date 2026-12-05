module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Duan, Dongmei Chen, "Cosine-Similarity
   Methods for Efficient Training and Sampling in High-Dimensional Latent Spaces",
   arXiv:2512.00684 (v1), https://arxiv.org/abs/2512.00684v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00684.Cosine
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Cost.BoundedBelow
public import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Cosine-Similarity Optimal Transport

Formalization of the cosine-similarity optimal transport formulation from Section 5 and
Appendix A of Xu Duan and Dongmei Chen, *Cosine-Similarity Methods for Efficient Training and
Sampling in High-Dimensional Latent Spaces* (`arXiv:2512.00684v1`).

We define the cosine transport cost `c(x, y) = -cos(x, y)` and the expected cosine similarity
and cost functionals on couplings, establish the equivalence between maximizing expected cosine
similarity and minimizing expected cosine cost over `TauCeti.IsCoupling γ μ ν`, bridge the
problem to both `TauCeti.planCostBddBelow` and `TauCeti.IsOptimalCoupling` for the shifted
nonnegative cost `1 - cos(x, y)`, prove existence of an optimal coupling whenever the marginals
give zero mass to the origin via a lower semicontinuous envelope, and verify non-vacuity on both
a standard 2D Gaussian and a discrete two-point example.

## Main declarations

- `Papers.arxiv_2512_00684.cosineCost`, `Papers.arxiv_2512_00684.expectedCosineSimilarity`,
  `Papers.arxiv_2512_00684.expectedCosineCost`: cosine transport cost and expected objectives.
- `Papers.arxiv_2512_00684.integrable_cosSimilarity_of_isCoupling`: automatic integrability
  under finite marginals on second-countable inner product spaces.
- `Papers.arxiv_2512_00684.isCoupling_and_isMaxOn_expectedCosineSimilarity_iff`,
  `Papers.arxiv_2512_00684.setOf_isCoupling_and_isMaxOn_expectedCosineSimilarity_eq`:
  equivalence of cosine similarity maximization and cosine cost minimization over couplings.
- `Papers.arxiv_2512_00684.cosineERealCost`,
  `Papers.arxiv_2512_00684.cosineSplitLowerBound`,
  `Papers.arxiv_2512_00684.planCostBddBelow_cosineERealCost_eq`: bridge to
  `TauCeti.planCostBddBelow`.
- `Papers.arxiv_2512_00684.cosineShiftedCost`,
  `Papers.arxiv_2512_00684.isOptimalCoupling_cosineShiftedCost_iff`: bridge to
  `TauCeti.IsOptimalCoupling`.
- `Papers.arxiv_2512_00684.cosineShiftedLscCost`,
  `Papers.arxiv_2512_00684.lowerSemicontinuous_cosineShiftedLscCost`,
  `Papers.arxiv_2512_00684.exists_isOptimalCoupling_cosineShiftedCost`,
  `Papers.arxiv_2512_00684.exists_isMaxOn_expectedCosineSimilarity`: primal attainment on
  complete second-countable inner product spaces when `μ {0} = 0` and `ν {0} = 0`.
- `Papers.arxiv_2512_00684.stdGaussian_fin_two_optimal_witness`,
  `Papers.arxiv_2512_00684.discrete_two_point_witness`: non-degenerate intended-domain
  witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `main.tex`:

- Section 5 and Appendix A:
  `cosineCost`, `expectedCosineSimilarity`, `expectedCosineCost`,
  `expectedCosineCost_eq_neg_expectedCosineSimilarity`,
  `isCoupling_and_isMaxOn_expectedCosineSimilarity_iff`,
  `setOf_isCoupling_and_isMaxOn_expectedCosineSimilarity_eq`,
  `prop_cos_euclidean`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_00684

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Part 1: Cosine Cost, Expected Objectives, and Optimality Equivalence -/

section CosineCost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cosine transport cost `c(x, y) = -cosSimilarity x y` between vectors in a real inner product
space. -/
def cosineCost (x y : E) : ℝ :=
  -cosSimilarity x y

/-- Unfolding lemma for `cosineCost`. -/
theorem cosineCost_def (x y : E) : cosineCost x y = -cosSimilarity x y :=
  rfl

/-- Symmetry of the cosine transport cost. -/
theorem cosineCost_comm (x y : E) : cosineCost x y = cosineCost y x := by
  rw [cosineCost_def, cosineCost_def, cosSimilarity_comm]

/-- Cosine cost vanishes when the first vector is zero. -/
@[simp, grind =]
theorem cosineCost_zero_left (y : E) : cosineCost (0 : E) y = 0 := by
  simp [cosineCost_def]

/-- Cosine cost vanishes when the second vector is zero. -/
@[simp, grind =]
theorem cosineCost_zero_right (x : E) : cosineCost x (0 : E) = 0 := by
  simp [cosineCost_def]

/-- Uniform bound `|cosineCost x y| ≤ 1`. -/
theorem abs_cosineCost_le_one (x y : E) : |cosineCost x y| ≤ 1 := by
  rw [cosineCost_def, abs_neg]
  exact abs_cosSimilarity_le_one x y

/-- Lower bound `-1 ≤ cosineCost x y`. -/
theorem neg_one_le_cosineCost (x y : E) : (-1 : ℝ) ≤ cosineCost x y :=
  (abs_le.mp (abs_cosineCost_le_one x y)).1

end CosineCost

section ExpectedObjectives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Expected cosine similarity of a measure `γ` on `E × E`. -/
def expectedCosineSimilarity (γ : Measure (E × E)) : ℝ :=
  ∫ p, cosSimilarity p.1 p.2 ∂γ

/-- Unfolding lemma for `expectedCosineSimilarity`. -/
theorem expectedCosineSimilarity_def (γ : Measure (E × E)) :
    expectedCosineSimilarity γ = ∫ p, cosSimilarity p.1 p.2 ∂γ :=
  rfl

/-- Expected cosine transport cost of a measure `γ` on `E × E`. -/
def expectedCosineCost (γ : Measure (E × E)) : ℝ :=
  ∫ p, cosineCost p.1 p.2 ∂γ

/-- Unfolding lemma for `expectedCosineCost`. -/
theorem expectedCosineCost_def (γ : Measure (E × E)) :
    expectedCosineCost γ = ∫ p, cosineCost p.1 p.2 ∂γ :=
  rfl

/-- Expected cosine cost equals the negation of expected cosine similarity. -/
theorem expectedCosineCost_eq_neg_expectedCosineSimilarity (γ : Measure (E × E)) :
    expectedCosineCost γ = -expectedCosineSimilarity γ := by
  rw [expectedCosineCost_def, expectedCosineSimilarity_def]
  exact integral_neg (fun p : E × E => cosSimilarity p.1 p.2)

/-- `cosSimilarity` is integrable against every finite measure on `E × E` when `E` is
second-countable with opens measurable. -/
theorem integrable_cosSimilarity [OpensMeasurableSpace E] [SecondCountableTopology E]
    (γ : Measure (E × E)) [IsFiniteMeasure γ] :
    Integrable (fun p : E × E => cosSimilarity p.1 p.2) γ := by
  refine Integrable.of_bound (measurable_cosSimilarity (E := E)).aestronglyMeasurable 1 ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact abs_cosSimilarity_le_one p.1 p.2

/-- `cosSimilarity` is integrable against any coupling with a finite left marginal. -/
theorem integrable_cosSimilarity_of_isCoupling [OpensMeasurableSpace E] [SecondCountableTopology E]
    {γ : Measure (E × E)} {μ ν : Measure E} [IsFiniteMeasure μ]
    (hγ : TauCeti.IsCoupling γ μ ν) :
    Integrable (fun p : E × E => cosSimilarity p.1 p.2) γ := by
  let _ : IsFiniteMeasure γ := hγ.isFiniteMeasure
  exact integrable_cosSimilarity γ

/-- Expected cosine similarity of a probability measure lies in `[-1, 1]`. -/
theorem abs_expectedCosineSimilarity_le_one (γ : Measure (E × E)) [IsProbabilityMeasure γ] :
    |expectedCosineSimilarity γ| ≤ 1 := by
  rw [expectedCosineSimilarity_def]
  calc
    |∫ p, cosSimilarity p.1 p.2 ∂γ| ≤ ∫ p, |cosSimilarity p.1 p.2| ∂γ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ : E × E, (1 : ℝ) ∂γ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const 1) ?_
      exact ae_of_all _ fun p => abs_cosSimilarity_le_one p.1 p.2
    _ = 1 := by simp

/-- Upper bound `expectedCosineSimilarity γ ≤ 1` for a probability measure `γ`. -/
theorem expectedCosineSimilarity_le_one (γ : Measure (E × E)) [IsProbabilityMeasure γ] :
    expectedCosineSimilarity γ ≤ 1 :=
  (abs_le.mp (abs_expectedCosineSimilarity_le_one γ)).2

/-- Expected cosine similarity ordering is reversed by expected cosine cost. -/
theorem expectedCosineSimilarity_le_iff_expectedCosineCost_le (γ₁ γ₂ : Measure (E × E)) :
    expectedCosineSimilarity γ₂ ≤ expectedCosineSimilarity γ₁ ↔
      expectedCosineCost γ₁ ≤ expectedCosineCost γ₂ := by
  rw [expectedCosineCost_eq_neg_expectedCosineSimilarity,
    expectedCosineCost_eq_neg_expectedCosineSimilarity, neg_le_neg_iff]

/-- Coupling membership together with expected cosine similarity maximization over couplings
`Π(μ, ν)` is equivalent to coupling membership together with expected cosine cost minimization
(stated at natural measure generality; `integrable_cosSimilarity_of_isCoupling` ensures
integrability whenever `μ` is finite and `E` is second-countable Borel). -/
theorem isCoupling_and_isMaxOn_expectedCosineSimilarity_iff
    (μ ν : Measure E) (γStar : Measure (E × E)) :
    (TauCeti.IsCoupling γStar μ ν ∧
        IsMaxOn expectedCosineSimilarity {γ | TauCeti.IsCoupling γ μ ν} γStar) ↔
      (TauCeti.IsCoupling γStar μ ν ∧
        IsMinOn expectedCosineCost {γ | TauCeti.IsCoupling γ μ ν} γStar) := by
  refine and_congr_right fun _ => ?_
  rw [isMaxOn_iff, isMinOn_iff]
  constructor
  · intro h γ hγ
    exact (expectedCosineSimilarity_le_iff_expectedCosineCost_le γStar γ).mp (h γ hγ)
  · intro h γ hγ
    exact (expectedCosineSimilarity_le_iff_expectedCosineCost_le γStar γ).mpr (h γ hγ)

/-- The set of couplings maximizing expected cosine similarity coincides with the set of
couplings minimizing expected cosine cost. -/
theorem setOf_isCoupling_and_isMaxOn_expectedCosineSimilarity_eq
    (μ ν : Measure E) :
    {γ | TauCeti.IsCoupling γ μ ν ∧
        IsMaxOn expectedCosineSimilarity {γ' | TauCeti.IsCoupling γ' μ ν} γ} =
      {γ | TauCeti.IsCoupling γ μ ν ∧
        IsMinOn expectedCosineCost {γ' | TauCeti.IsCoupling γ' μ ν} γ} := by
  ext γ
  exact isCoupling_and_isMaxOn_expectedCosineSimilarity_iff μ ν γ

/-- Proposition 5.1 and Appendix A on
`EuclideanSpace ℝ (Fin d)`: over the set `Pi` of probability couplings of `μ` and `ν`, a
coupling `γStar` maximizes `expectedCosineSimilarity` iff it minimizes `expectedCosineCost`, and
the `argmax` and `argmin` coupling sets coincide (`ν` need not be restricted to a probability
measure for the equivalence, though Proposition 5.1 applies to probability measures). -/
theorem prop_cos_euclidean (d : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] :
    let Pi : Set (Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
      {γ | IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν}
    (∀ γStar : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        (γStar ∈ Pi ∧ IsMaxOn expectedCosineSimilarity Pi γStar) ↔
          (γStar ∈ Pi ∧ IsMinOn expectedCosineCost Pi γStar)) ∧
      {γ ∈ Pi | IsMaxOn expectedCosineSimilarity Pi γ} =
        {γ ∈ Pi | IsMinOn expectedCosineCost Pi γ} := by
  intro Pi
  have hPi : Pi = {γ | TauCeti.IsCoupling γ μ ν} := by
    ext γ
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h.isProbabilityMeasure, h.fst_eq, h.snd_eq⟩⟩
  rw [hPi]
  exact ⟨fun γStar => isCoupling_and_isMaxOn_expectedCosineSimilarity_iff μ ν γStar,
    setOf_isCoupling_and_isMaxOn_expectedCosineSimilarity_eq μ ν⟩

end ExpectedObjectives

/-! ### Part 2: Bridges to TauCeti Optimal Transport API -/

section Bridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extended-real version of `cosineCost` for use with `TauCeti.planCostBddBelow`. -/
def cosineERealCost (p : E × E) : EReal :=
  (cosineCost p.1 p.2 : EReal)

/-- Unfolding lemma for `cosineERealCost`. -/
theorem cosineERealCost_def (p : E × E) :
    cosineERealCost p = (cosineCost p.1 p.2 : EReal) :=
  rfl

/-- Nonnegative `ℝ≥0∞`-valued shifted cosine cost `1 - cosSimilarity x y`. -/
def cosineShiftedCost (p : E × E) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - cosSimilarity p.1 p.2)

/-- Unfolding lemma for `cosineShiftedCost`. -/
theorem cosineShiftedCost_def (p : E × E) :
    cosineShiftedCost p = ENNReal.ofReal (1 - cosSimilarity p.1 p.2) :=
  rfl

/-- Expressing `cosineShiftedCost` via `1 + cosineCost`. -/
theorem cosineShiftedCost_eq_ofReal_add (p : E × E) :
    cosineShiftedCost p = ENNReal.ofReal (1 + cosineCost p.1 p.2) := by
  rw [cosineShiftedCost_def, cosineCost_def, sub_eq_add_neg]

/-- `cosineShiftedCost` is bounded above by `2`. -/
theorem cosineShiftedCost_le_two (p : E × E) : cosineShiftedCost p ≤ 2 := by
  rw [cosineShiftedCost_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by linarith [neg_one_le_cosSimilarity p.1 p.2])

/-- `cosineShiftedCost` is always finite. -/
theorem cosineShiftedCost_ne_top (p : E × E) : cosineShiftedCost p ≠ ⊤ :=
  ((cosineShiftedCost_le_two p).trans_lt (by simp)).ne

/-- Joint measurability of `cosineShiftedCost` on `E × E`. -/
theorem measurable_cosineShiftedCost [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] :
    Measurable (cosineShiftedCost (E := E)) :=
  (measurable_const.sub (measurable_cosSimilarity (E := E))).ennreal_ofReal

section MeasureBridges

variable [MeasurableSpace E]

/-- Constant integrable split lower bound `(-1) + 0 ≤ cosineERealCost` for finite marginals. -/
def cosineSplitLowerBound (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    TauCeti.IntegrableSplitLowerBound (cosineERealCost (E := E)) μ ν where
  fst := fun _ => -1
  snd := fun _ => 0
  integrable_fst := integrable_const (-1 : ℝ)
  integrable_snd := integrable_const (0 : ℝ)
  le_cost x y := by
    rw [cosineERealCost_def, EReal.coe_le_coe_iff, add_zero]
    exact neg_one_le_cosineCost x y

/-- Unfolding lemma for the source component of `cosineSplitLowerBound`. -/
theorem cosineSplitLowerBound_fst (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (cosineSplitLowerBound μ ν).fst = fun _ => -1 :=
  rfl

/-- Unfolding lemma for the target component of `cosineSplitLowerBound`. -/
theorem cosineSplitLowerBound_snd (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (cosineSplitLowerBound μ ν).snd = fun _ => 0 :=
  rfl

/-- The nonnegative residual of `cosineSplitLowerBound` agrees pointwise with
`cosineShiftedCost`. -/
@[simp]
theorem residual_cosineSplitLowerBound_eq_cosineShiftedCost (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (p : E × E) :
    (cosineSplitLowerBound μ ν).residual p = cosineShiftedCost p := by
  rw [TauCeti.IntegrableSplitLowerBound.residual_def, cosineSplitLowerBound_fst,
    cosineSplitLowerBound_snd, cosineERealCost_def, add_zero, ← EReal.coe_sub,
    EReal.real_coe_toENNReal, cosineShiftedCost_eq_ofReal_add, sub_neg_eq_add, add_comm]

/-- Exact relation between `TauCeti.transportCostBddBelow` for `cosineERealCost` and
`TauCeti.transportCost` for `cosineShiftedCost`. -/
theorem transportCostBddBelow_cosineERealCost_eq (μ ν : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    TauCeti.transportCostBddBelow cosineERealCost μ ν (cosineSplitLowerBound μ ν) =
      (TauCeti.transportCost (cosineShiftedCost (E := E)) μ ν : EReal) +
        ((-(μ.real Set.univ) : ℝ) : EReal) := by
  rw [TauCeti.transportCostBddBelow_eq_transportCost_residual_add_integral_add_integral]
  have hres : (cosineSplitLowerBound μ ν).residual = cosineShiftedCost := by
    ext p
    exact residual_cosineSplitLowerBound_eq_cosineShiftedCost μ ν p
  rw [hres, cosineSplitLowerBound_fst, cosineSplitLowerBound_snd, integral_zero, add_zero,
    integral_const, smul_eq_mul, mul_neg_one]

variable [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- Lower integral of `cosineShiftedCost` against any finite measure `γ`. -/
theorem lintegral_cosineShiftedCost_eq_ofReal_sub_measureReal (γ : Measure (E × E))
    [IsFiniteMeasure γ] :
    ∫⁻ p, cosineShiftedCost p ∂γ =
      ENNReal.ofReal (γ.real Set.univ - expectedCosineSimilarity γ) := by
  have hint : Integrable (fun p : E × E => 1 - cosSimilarity p.1 p.2) γ :=
    (integrable_const 1).sub (integrable_cosSimilarity γ)
  have hnn : 0 ≤ᵐ[γ] fun p : E × E => 1 - cosSimilarity p.1 p.2 :=
    ae_of_all _ fun p => sub_nonneg.mpr (cosSimilarity_le_one p.1 p.2)
  simp only [cosineShiftedCost_def]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [integral_sub (integrable_const 1) (integrable_cosSimilarity γ), integral_const,
    smul_eq_mul, mul_one, expectedCosineSimilarity_def]

/-- Lower integral of `cosineShiftedCost` against any coupling of probability measures, expressed
via `expectedCosineSimilarity`. -/
theorem lintegral_cosineShiftedCost_eq_ofReal_sub {μ ν : Measure E} [IsProbabilityMeasure μ]
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ ν) :
    ∫⁻ p, cosineShiftedCost p ∂γ = ENNReal.ofReal (1 - expectedCosineSimilarity γ) := by
  let _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  rw [lintegral_cosineShiftedCost_eq_ofReal_sub_measureReal γ, probReal_univ]

/-- For any coupling of finite measures, `TauCeti.planCostBddBelow` with `cosineSplitLowerBound`
recovers `(expectedCosineCost γ : EReal)`. -/
theorem planCostBddBelow_cosineERealCost_eq {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ ν) :
    TauCeti.planCostBddBelow γ hγ (cosineSplitLowerBound μ ν) = (expectedCosineCost γ : EReal) := by
  let _ : IsFiniteMeasure γ := hγ.isFiniteMeasure
  rw [TauCeti.planCostBddBelow_def]
  simp_rw [residual_cosineSplitLowerBound_eq_cosineShiftedCost]
  rw [lintegral_cosineShiftedCost_eq_ofReal_sub_measureReal γ]
  have hmass : γ.real Set.univ = μ.real Set.univ := by
    rw [measureReal_def, measureReal_def, hγ.measure_univ_left]
  have hnonneg : 0 ≤ γ.real Set.univ - expectedCosineSimilarity γ := by
    rw [sub_nonneg, expectedCosineSimilarity_def]
    calc
      ∫ p, cosSimilarity p.1 p.2 ∂γ ≤ ∫ p, |cosSimilarity p.1 p.2| ∂γ :=
        integral_mono (integrable_cosSimilarity γ) (integrable_cosSimilarity γ).abs
          fun p => le_abs_self _
      _ ≤ ∫ _ : E × E, (1 : ℝ) ∂γ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const 1) ?_
        exact ae_of_all _ fun p => abs_cosSimilarity_le_one p.1 p.2
      _ = γ.real Set.univ := by simp
  rw [EReal.coe_ennreal_ofReal, max_eq_left hnonneg, cosineSplitLowerBound_fst,
    cosineSplitLowerBound_snd, integral_zero, EReal.coe_zero, add_zero, integral_const,
    smul_eq_mul, mul_neg_one, ← EReal.coe_add, hmass,
    expectedCosineCost_eq_neg_expectedCosineSimilarity]
  congr 1
  ring

/-- On a fixed pair of finite marginals, `TauCeti.planCostBddBelow` minimizes over couplings iff
`expectedCosineSimilarity` maximizes over couplings. -/
theorem isMinOn_planCostBddBelow_iff_isMaxOn_expectedCosineSimilarity
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {γStar : Measure (E × E)} (hγStar : TauCeti.IsCoupling γStar μ ν) :
    (∀ γ (hγ : TauCeti.IsCoupling γ μ ν),
        TauCeti.planCostBddBelow γStar hγStar (cosineSplitLowerBound μ ν) ≤
          TauCeti.planCostBddBelow γ hγ (cosineSplitLowerBound μ ν)) ↔
      IsMaxOn expectedCosineSimilarity {γ | TauCeti.IsCoupling γ μ ν} γStar := by
  simp_rw [planCostBddBelow_cosineERealCost_eq, EReal.coe_le_coe_iff]
  rw [isMaxOn_iff]
  constructor
  · intro h γ hγ
    exact (expectedCosineSimilarity_le_iff_expectedCosineCost_le γStar γ).mpr (h γ hγ)
  · intro h γ hγ
    exact (expectedCosineSimilarity_le_iff_expectedCosineCost_le γStar γ).mp (h γ hγ)

/-- Optimality for `cosineShiftedCost` in `TauCeti.IsOptimalCoupling` is equivalent to being a
coupling of `μ` and `ν` that maximizes `expectedCosineSimilarity`. -/
theorem isOptimalCoupling_cosineShiftedCost_iff {μ ν : Measure E} [IsProbabilityMeasure μ]
    {γStar : Measure (E × E)} :
    TauCeti.IsOptimalCoupling cosineShiftedCost γStar μ ν ↔
      TauCeti.IsCoupling γStar μ ν ∧
        IsMaxOn expectedCosineSimilarity {γ | TauCeti.IsCoupling γ μ ν} γStar := by
  rw [TauCeti.isOptimalCoupling_iff, isMaxOn_iff]
  refine and_congr_right fun hγStar => ?_
  constructor
  · intro h σ hσ
    have hle := h σ hσ
    rw [lintegral_cosineShiftedCost_eq_ofReal_sub hγStar,
      lintegral_cosineShiftedCost_eq_ofReal_sub hσ] at hle
    have hσnn : 0 ≤ 1 - expectedCosineSimilarity σ := by
      let _ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
      exact sub_nonneg.mpr (expectedCosineSimilarity_le_one σ)
    linarith [(ENNReal.ofReal_le_ofReal_iff hσnn).mp hle]
  · intro h σ hσ
    rw [lintegral_cosineShiftedCost_eq_ofReal_sub hγStar,
      lintegral_cosineShiftedCost_eq_ofReal_sub hσ]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (h σ hσ) 1)

/-- Optimality for `cosineShiftedCost` in `TauCeti.IsOptimalCoupling` is equivalent to being a
coupling of `μ` and `ν` that minimizes `expectedCosineCost`. -/
theorem isOptimalCoupling_cosineShiftedCost_iff_isMinOn {μ ν : Measure E}
    [IsProbabilityMeasure μ] {γStar : Measure (E × E)} :
    TauCeti.IsOptimalCoupling cosineShiftedCost γStar μ ν ↔
      TauCeti.IsCoupling γStar μ ν ∧
        IsMinOn expectedCosineCost {γ | TauCeti.IsCoupling γ μ ν} γStar := by
  rw [isOptimalCoupling_cosineShiftedCost_iff,
    isCoupling_and_isMaxOn_expectedCosineSimilarity_iff]

end MeasureBridges

end Bridges

/-! ### Part 3: Existence of an Optimal Cosine-Similarity Coupling -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower semicontinuous modification of `cosineShiftedCost`, setting cost `0` whenever either
argument vanishes. -/
def cosineShiftedLscCost (p : E × E) : ℝ≥0∞ :=
  @ite _ (p.1 = 0 ∨ p.2 = 0) (Classical.propDecidable _) 0
    (ENNReal.ofReal (1 - cosSimilarity p.1 p.2))

/-- Unfolding lemma for `cosineShiftedLscCost`. -/
theorem cosineShiftedLscCost_def (p : E × E) :
    cosineShiftedLscCost p =
      @ite _ (p.1 = 0 ∨ p.2 = 0) (Classical.propDecidable _) 0
        (ENNReal.ofReal (1 - cosSimilarity p.1 p.2)) :=
  rfl

/-- `cosineShiftedLscCost` is lower semicontinuous on `E × E`. -/
theorem lowerSemicontinuous_cosineShiftedLscCost :
    LowerSemicontinuous (cosineShiftedLscCost (E := E)) := by
  classical
  refine lowerSemicontinuous_iff.mpr fun p => lowerSemicontinuousAt_iff.mpr fun a ha => ?_
  by_cases hp : p.1 = 0 ∨ p.2 = 0
  · exfalso
    rw [cosineShiftedLscCost_def, ite_eq_left hp] at ha
    exact not_lt_of_ge bot_le ha
  · push Not at hp
    have hp_val : cosineShiftedLscCost p = ENNReal.ofReal (1 - cosSimilarity p.1 p.2) := by
      rw [cosineShiftedLscCost_def]
      exact ite_eq_right (not_or.mpr hp)
    rw [hp_val] at ha
    have hcont : ContinuousAt
        (fun q : E × E => ENNReal.ofReal (1 - cosSimilarity q.1 q.2)) p :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_const.sub (continuousAt_cosSimilarity hp.1 hp.2))
    have hopen : IsOpen (({0}ᶜ : Set E) ×ˢ ({0}ᶜ : Set E)) :=
      isOpen_compl_singleton.prod isOpen_compl_singleton
    have hnhds₁ : {q : E × E | a < ENNReal.ofReal (1 - cosSimilarity q.1 q.2)} ∈ 𝓝 p :=
      hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds ha)
    have hnhds₂ : (({0}ᶜ : Set E) ×ˢ ({0}ᶜ : Set E)) ∈ 𝓝 p :=
      hopen.mem_nhds ⟨hp.1, hp.2⟩
    filter_upwards [hnhds₁, hnhds₂] with q hq₁ hq₂
    have hq_eq : cosineShiftedLscCost q = ENNReal.ofReal (1 - cosSimilarity q.1 q.2) := by
      rw [cosineShiftedLscCost_def]
      exact ite_eq_right (not_or.mpr ⟨hq₂.1, hq₂.2⟩)
    rw [hq_eq]
    exact hq₁

/-- Whenever `μ {0} = 0` and `ν {0} = 0`, `cosineShiftedLscCost` agrees `γ`-almost everywhere
with `cosineShiftedCost` for every coupling `γ` of `μ` and `ν`. -/
theorem cosineShiftedLscCost_ae_eq_cosineShiftedCost [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ ν : Measure E} (hμ : μ {0} = 0) (hν : ν {0} = 0) {γ : Measure (E × E)}
    (hγ : TauCeti.IsCoupling γ μ ν) :
    (cosineShiftedLscCost (E := E)) =ᵐ[γ] cosineShiftedCost := by
  classical
  refine ae_iff.mpr (measure_mono_null (t := ({0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {0})) ?_ ?_)
  · intro p hp
    by_contra hmem
    simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
      true_and, not_or] at hmem
    have h_eq : cosineShiftedLscCost p = cosineShiftedCost p := by
      rw [cosineShiftedLscCost_def, cosineShiftedCost_def]
      exact ite_eq_right (not_or.mpr hmem)
    exact hp h_eq
  · refine le_antisymm ?_ bot_le
    calc
      γ (({0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {0}))
          ≤ γ ({0} ×ˢ Set.univ) + γ (Set.univ ×ˢ {0}) := measure_union_le _ _
      _ = μ {0} + ν {0} := by
        rw [hγ.measure_prod_univ (measurableSet_singleton 0),
          hγ.measure_univ_prod (measurableSet_singleton 0)]
      _ = 0 := by rw [hμ, hν, add_zero]

/-- Existence of an optimal coupling for `cosineShiftedCost` when `E` is complete and
second-countable and neither marginal puts mass on `0`. -/
theorem exists_isOptimalCoupling_cosineShiftedCost
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ {0} = 0) (hν : ν {0} = 0) :
    ∃ γStar : Measure (E × E), TauCeti.IsOptimalCoupling cosineShiftedCost γStar μ ν := by
  obtain ⟨γStar, hγStar⟩ :=
    TauCeti.exists_isOptimalCoupling μ ν (lowerSemicontinuous_cosineShiftedLscCost (E := E))
  refine ⟨γStar, TauCeti.isOptimalCoupling_iff.mpr ⟨hγStar.toIsCoupling, fun σ hσ => ?_⟩⟩
  calc
    ∫⁻ p, cosineShiftedCost p ∂γStar = ∫⁻ p, cosineShiftedLscCost p ∂γStar :=
      lintegral_congr_ae
        (cosineShiftedLscCost_ae_eq_cosineShiftedCost hμ hν hγStar.toIsCoupling).symm
    _ ≤ ∫⁻ p, cosineShiftedLscCost p ∂σ := hγStar.lintegral_le hσ
    _ = ∫⁻ p, cosineShiftedCost p ∂σ :=
      lintegral_congr_ae (cosineShiftedLscCost_ae_eq_cosineShiftedCost hμ hν hσ)

/-- Existence of a coupling maximizing `expectedCosineSimilarity` when `E` is complete and
second-countable and neither marginal puts mass on `0`. -/
theorem exists_isMaxOn_expectedCosineSimilarity
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ {0} = 0) (hν : ν {0} = 0) :
    ∃ γStar : Measure (E × E),
      TauCeti.IsCoupling γStar μ ν ∧
        IsMaxOn expectedCosineSimilarity {γ | TauCeti.IsCoupling γ μ ν} γStar := by
  obtain ⟨γStar, hγStar⟩ := exists_isOptimalCoupling_cosineShiftedCost μ ν hμ hν
  exact ⟨γStar, (isOptimalCoupling_cosineShiftedCost_iff).mp hγStar⟩

/-- Primal attainment for Proposition 5.1 on `EuclideanSpace ℝ (Fin d)`:
whenever `μ` and `ν` are probability measures giving zero mass to the origin, both the
cosine-similarity maximization problem and the cosine-cost minimization problem over `Pi`
admit an optimal coupling. -/
theorem prop_cos_euclidean_attainment (d : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ {0} = 0) (hν : ν {0} = 0) :
    let Pi : Set (Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
      {γ | IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν}
    {γ ∈ Pi | IsMaxOn expectedCosineSimilarity Pi γ}.Nonempty ∧
      {γ ∈ Pi | IsMinOn expectedCosineCost Pi γ}.Nonempty := by
  intro Pi
  have hPi : Pi = {γ | TauCeti.IsCoupling γ μ ν} := by
    ext γ
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h.isProbabilityMeasure, h.fst_eq, h.snd_eq⟩⟩
  rw [hPi]
  obtain ⟨γStar, hγStar⟩ := exists_isMaxOn_expectedCosineSimilarity μ ν hμ hν
  have hEq :
      {γ ∈ {γ | TauCeti.IsCoupling γ μ ν} |
          IsMaxOn expectedCosineSimilarity {γ | TauCeti.IsCoupling γ μ ν} γ} =
        {γ ∈ {γ | TauCeti.IsCoupling γ μ ν} |
          IsMinOn expectedCosineCost {γ | TauCeti.IsCoupling γ μ ν} γ} :=
    setOf_isCoupling_and_isMaxOn_expectedCosineSimilarity_eq μ ν
  refine ⟨⟨γStar, hγStar⟩, ?_⟩
  rw [← hEq]
  exact ⟨γStar, hγStar⟩

end Existence

/-! ### Part 4: Non-Vacuity and Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Under `stdGaussian E` in positive finite dimension, the singleton `{0}` has zero measure. -/
theorem stdGaussian_singleton_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 0 < Module.finrank ℝ E) :
    ProbabilityTheory.stdGaussian E ({0} : Set E) = 0 := by
  have hpre : ({0} : Set E) = (fun x : E => ‖x‖ ^ 2) ⁻¹' {0} := by
    ext x
    simp
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
    TauCeti.Probability.stdGaussian_map_norm_sq E,
    TauCeti.Probability.chiSquaredMeasure_singleton (Nat.cast_pos.mpr hd)]

/-- For any probability measure `μ` with `μ {0} = 0`, the diagonal coupling has expected cosine
similarity `1`. -/
theorem diagonalCoupling_expectedCosineSimilarity_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ {0} = 0) :
    expectedCosineSimilarity (Measure.diagonalCoupling μ) = 1 := by
  rw [expectedCosineSimilarity_def, ← μ.measurePreserving_diagonal.map_eq,
    integral_map (measurable_id'.prodMk measurable_id').aemeasurable
      (measurable_cosSimilarity (E := E)).aestronglyMeasurable]
  have hae : ∀ᵐ x ∂μ, cosSimilarity x x = (1 : ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr hμ] with x hx
    exact cosSimilarity_self hx
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- For any probability measure `μ` with `μ {0} = 0`, `Measure.diagonalCoupling μ` maximizes
`expectedCosineSimilarity` among self-couplings of `μ`. -/
theorem isMaxOn_expectedCosineSimilarity_diagonalCoupling {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ {0} = 0) :
    IsMaxOn expectedCosineSimilarity {γ | TauCeti.IsCoupling γ μ μ}
      (Measure.diagonalCoupling μ) := by
  rw [isMaxOn_iff]
  intro γ hγ
  let _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  rw [diagonalCoupling_expectedCosineSimilarity_eq_one μ hμ]
  exact expectedCosineSimilarity_le_one γ

/-- For any probability measure `μ` with `μ {0} = 0`, `Measure.diagonalCoupling μ` is an
optimal coupling for `cosineShiftedCost`. -/
theorem isOptimalCoupling_cosineShiftedCost_diagonalCoupling {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ {0} = 0) :
    TauCeti.IsOptimalCoupling cosineShiftedCost (Measure.diagonalCoupling μ) μ μ :=
  (isOptimalCoupling_cosineShiftedCost_iff).mpr
    ⟨Measure.isCoupling_diagonalCoupling μ, isMaxOn_expectedCosineSimilarity_diagonalCoupling μ hμ⟩

/-- **Gaussian optimal-transport witness on `EuclideanSpace ℝ (Fin 2)`**:
the standard 2D Gaussian `μ` gives zero mass to `{0}`, admits an optimal cosine coupling, and
its diagonal coupling attains `expectedCosineSimilarity = 1`, `expectedCosineCost = -1`,
`IsOptimalCoupling cosineShiftedCost`, and `IsMaxOn expectedCosineSimilarity`. -/
theorem stdGaussian_fin_two_optimal_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let μ := ProbabilityTheory.stdGaussian E₂
    μ {0} = 0 ∧
      (∃ γStar, TauCeti.IsCoupling γStar μ μ ∧
        IsMaxOn expectedCosineSimilarity {γ | TauCeti.IsCoupling γ μ μ} γStar) ∧
      expectedCosineSimilarity (Measure.diagonalCoupling μ) = 1 ∧
      expectedCosineCost (Measure.diagonalCoupling μ) = -1 ∧
      TauCeti.IsOptimalCoupling cosineShiftedCost (Measure.diagonalCoupling μ) μ μ ∧
      IsMaxOn expectedCosineSimilarity {γ | TauCeti.IsCoupling γ μ μ}
        (Measure.diagonalCoupling μ) := by
  intro E₂ μ
  have hd : 0 < Module.finrank ℝ E₂ := by simp [E₂]
  have h0 : μ {0} = 0 := stdGaussian_singleton_zero hd
  have hsim := diagonalCoupling_expectedCosineSimilarity_eq_one μ h0
  refine ⟨h0, exists_isMaxOn_expectedCosineSimilarity μ μ h0 h0, hsim, ?_,
    isOptimalCoupling_cosineShiftedCost_diagonalCoupling μ h0,
    isMaxOn_expectedCosineSimilarity_diagonalCoupling μ h0⟩
  rw [expectedCosineCost_eq_neg_expectedCosineSimilarity, hsim]

/-- Helper evaluating `expectedCosineSimilarity` on a balanced two-Dirac measure. -/
private theorem expectedCosineSimilarity_half_dirac_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (p q : E × E) :
    expectedCosineSimilarity
        ((1 / 2 : ℝ≥0∞) • Measure.dirac p + (1 / 2 : ℝ≥0∞) • Measure.dirac q) =
      (1 / 2 : ℝ) * cosSimilarity p.1 p.2 + (1 / 2 : ℝ) * cosSimilarity q.1 q.2 := by
  have hint1 : Integrable (fun z : E × E => cosSimilarity z.1 z.2)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac p) := by
    let _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac p) := by
      rw [MeasureTheory.isFiniteMeasure_iff]
      simp
    exact integrable_cosSimilarity _
  have hint2 : Integrable (fun z : E × E => cosSimilarity z.1 z.2)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac q) := by
    let _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac q) := by
      rw [MeasureTheory.isFiniteMeasure_iff]
      simp
    exact integrable_cosSimilarity _
  have hsm : StronglyMeasurable (fun z : E × E => cosSimilarity z.1 z.2) :=
    (measurable_cosSimilarity (E := E)).stronglyMeasurable
  rw [expectedCosineSimilarity_def, integral_add_measure hint1 hint2,
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hsm,
    integral_dirac' _ _ hsm]
  simp

/-- **Non-degenerate discrete 2-point witness on `EuclideanSpace ℝ (Fin 2)`**:
for balanced two-point marginals on orthogonal basis directions `{e₀, e₁}` and `{2 • e₀, 2 • e₁}`,
the scaled diagonal coupling achieves `expectedCosineSimilarity = 1` (optimal), strictly greater
than the anti-diagonal coupling's `0`. -/
theorem discrete_two_point_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let e₀ : E₂ := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : E₂ := EuclideanSpace.single 1 (1 : ℝ)
    let μ : Measure E₂ := (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac e₁
    let ν : Measure E₂ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ) • e₀) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ) • e₁)
    let γAligned : Measure (E₂ × E₂) :=
      (Measure.diagonalCoupling μ).map (Prod.map id (fun x : E₂ => (2 : ℝ) • x))
    let γMisaligned : Measure (E₂ × E₂) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (e₀, (2 : ℝ) • e₁) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (e₁, (2 : ℝ) • e₀)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ {0} = 0 ∧ ν {0} = 0 ∧
      TauCeti.IsCoupling γAligned μ ν ∧ TauCeti.IsCoupling γMisaligned μ ν ∧
      expectedCosineSimilarity γAligned = 1 ∧
      expectedCosineSimilarity γMisaligned = 0 ∧
      expectedCosineSimilarity γMisaligned < expectedCosineSimilarity γAligned ∧
      expectedCosineCost γAligned = -1 ∧ expectedCosineCost γMisaligned = 0 ∧
      TauCeti.IsOptimalCoupling cosineShiftedCost γAligned μ ν ∧
      IsMaxOn expectedCosineSimilarity {γ | TauCeti.IsCoupling γ μ ν} γAligned ∧
      ¬ TauCeti.IsOptimalCoupling cosineShiftedCost γMisaligned μ ν := by
  intro E₂ e₀ e₁ μ ν γAligned γMisaligned
  have horth : Orthonormal ℝ (fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have he₀_ne : e₀ ≠ 0 := horth.ne_zero 0
  have he₁_ne : e₁ ≠ 0 := horth.ne_zero 1
  have h2e₀_ne : (2 : ℝ) • e₀ ≠ 0 := smul_ne_zero (by norm_num) he₀_ne
  have h2e₁_ne : (2 : ℝ) • e₁ ≠ 0 := smul_ne_zero (by norm_num) he₁_ne
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨by simpa [μ] using ENNReal.inv_two_add_inv_two⟩
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨by simpa [ν] using ENNReal.inv_two_add_inv_two⟩
  have hμ_zero : μ {0} = 0 := by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (0 : E₂)), he₀_ne, he₁_ne]
  have hν_zero : ν {0} = 0 := by
    simp [ν, Measure.dirac_apply' _ (measurableSet_singleton (0 : E₂)), h2e₀_ne, h2e₁_ne]
  have hscale_meas : Measurable (fun x : E₂ => (2 : ℝ) • x) :=
    (continuous_const_smul (2 : ℝ)).measurable
  have hμ_map : μ.map (fun x : E₂ => (2 : ℝ) • x) = ν := by
    dsimp [μ, ν]
    rw [Measure.map_add _ _ hscale_meas,
      Measure.map_smul _ hscale_meas.aemeasurable,
      Measure.map_smul _ hscale_meas.aemeasurable,
      Measure.map_dirac' hscale_meas, Measure.map_dirac' hscale_meas]
  have hAligned_coup : TauCeti.IsCoupling γAligned μ ν := by
    dsimp [γAligned]
    rw [← hμ_map]
    exact (Measure.isCoupling_diagonalCoupling μ).map_right hscale_meas
  have hMisaligned_coup : TauCeti.IsCoupling γMisaligned μ ν := by
    have h01 := (TauCeti.isCoupling_dirac_dirac e₀ ((2 : ℝ) • e₁)).smul (1 / 2 : ℝ≥0∞)
    have h10 := (TauCeti.isCoupling_dirac_dirac e₁ ((2 : ℝ) • e₀)).smul (1 / 2 : ℝ≥0∞)
    have hsum := h01.add h10
    simpa only [γMisaligned, μ, ν, add_comm ((1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ) • e₁))]
      using hsum
  have hAligned_eq : γAligned =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (e₀, (2 : ℝ) • e₀) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (e₁, (2 : ℝ) • e₁) := by
    dsimp [γAligned]
    have hdiag_meas : Measurable (fun x : E₂ => (x, x)) :=
      measurable_id'.prodMk measurable_id'
    have hprod_meas : Measurable (Prod.map (id : E₂ → E₂) (fun x : E₂ => (2 : ℝ) • x)) :=
      measurable_id.prodMap hscale_meas
    have hcomp_meas : Measurable (fun x : E₂ => (x, (2 : ℝ) • x)) :=
      measurable_id.prodMk hscale_meas
    rw [← μ.measurePreserving_diagonal.map_eq, Measure.map_map hprod_meas hdiag_meas]
    change μ.map (fun x : E₂ => (x, (2 : ℝ) • x)) = _
    dsimp [μ]
    rw [Measure.map_add _ _ hcomp_meas,
      Measure.map_smul _ hcomp_meas.aemeasurable,
      Measure.map_smul _ hcomp_meas.aemeasurable,
      Measure.map_dirac' hcomp_meas, Measure.map_dirac' hcomp_meas]
  have hcos_00 : cosSimilarity e₀ ((2 : ℝ) • e₀) = 1 := by
    rw [cosSimilarity_smul_right_of_pos (by norm_num), cosSimilarity_self he₀_ne]
  have hcos_11 : cosSimilarity e₁ ((2 : ℝ) • e₁) = 1 := by
    rw [cosSimilarity_smul_right_of_pos (by norm_num), cosSimilarity_self he₁_ne]
  have hcos_01 : cosSimilarity e₀ ((2 : ℝ) • e₁) = 0 := by
    rw [cosSimilarity_smul_right_of_pos (by norm_num), cosSimilarity_def,
      horth.inner_eq_zero (by decide), zero_div]
  have hcos_10 : cosSimilarity e₁ ((2 : ℝ) • e₀) = 0 := by
    rw [cosSimilarity_smul_right_of_pos (by norm_num), cosSimilarity_def,
      horth.inner_eq_zero (by decide), zero_div]
  have hAligned_sim : expectedCosineSimilarity γAligned = 1 := by
    rw [hAligned_eq, expectedCosineSimilarity_half_dirac_add]
    norm_num [hcos_00, hcos_11]
  have hMisaligned_sim : expectedCosineSimilarity γMisaligned = 0 := by
    dsimp [γMisaligned]
    rw [expectedCosineSimilarity_half_dirac_add]
    norm_num [hcos_01, hcos_10]
  have hAligned_max :
      IsMaxOn expectedCosineSimilarity {γ | TauCeti.IsCoupling γ μ ν} γAligned := by
    rw [isMaxOn_iff]
    intro γ hγ
    let _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    rw [hAligned_sim]
    exact expectedCosineSimilarity_le_one γ
  have hAligned_opt : TauCeti.IsOptimalCoupling cosineShiftedCost γAligned μ ν :=
    (isOptimalCoupling_cosineShiftedCost_iff).mpr ⟨hAligned_coup, hAligned_max⟩
  have hMisaligned_not_opt : ¬ TauCeti.IsOptimalCoupling cosineShiftedCost γMisaligned μ ν := by
    intro hopt
    have hmax := isMaxOn_iff.mp ((isOptimalCoupling_cosineShiftedCost_iff).mp hopt).2
      γAligned hAligned_coup
    linarith [hAligned_sim, hMisaligned_sim]
  refine ⟨hμ_prob, hν_prob, hμ_zero, hν_zero, hAligned_coup, hMisaligned_coup,
    hAligned_sim, hMisaligned_sim, by linarith [hAligned_sim, hMisaligned_sim], ?_, ?_,
    hAligned_opt, hAligned_max, hMisaligned_not_opt⟩
  · rw [expectedCosineCost_eq_neg_expectedCosineSimilarity, hAligned_sim]
  · rw [expectedCosineCost_eq_neg_expectedCosineSimilarity, hMisaligned_sim]
    ring

end Witnesses

end Papers.arxiv_2512_00684

end
