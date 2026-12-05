module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia,
   "Team Variance Optimization of n-Player Stochastic Games with Separately Controlled Chains",
   arXiv:2507.22335 (v1, 2025-07-30), https://arxiv.org/abs/2507.22335v1.
   Original paper copyright (c) 2025 Li Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Abstract Random-Variable Team Variance, Pseudo Team Variance, and Cesàro Expectation Exchange

Abstract random-variable team variance, pseudo team variance, quadratic convexity, ANOVA
decomposition, and bounded sample-path Cesàro expectation exchange for Li Xia's preprint
*Team Variance Optimization of $n$-Player Stochastic Games with Separately Controlled Chains*
(`arXiv:2507.22335v1`), proved under standard Lean axioms:

1. **Random-variable team mean, team variance, and pseudo team variance**: for a finite family
   $X : \iota \to \Omega \to \mathbb{R}$ on a probability space $(\Omega, \mu)$, we define
   `teamMeanRV`, `teamVarRV`, and `pseudoTeamVarRV`, establish the exact quadratic expansion,
   strict convexity and convexity in the scalar pseudo mean $y$, unique global minimality at
   `teamMeanRV`, the shift identity $\sigma(y) = \sigma + n(y - \mu)^2$, and the within- and
   between-player ANOVA decomposition for $L^2$ random-variable families.
2. **Sample-path to Cesàro expectation bridge**: for any uniformly bounded integrable sequence
   $Y : \mathbb{N} \to \Omega \to \mathbb{R}$ on a probability space $(\Omega, \mu)$ whose
   sample-path Cesàro averages converge $\mu$-a.e. to $L$, dominated convergence identifies
   $\int L \, d\mu$ with $\lim_{T \to \infty} \frac{1}{T} \sum_{t=0}^{T-1} \int Y_t \, d\mu$.

## Main declarations

* `teamMeanRV`, `teamVarRV`, `pseudoTeamVarRV`, `pseudoTeamVarRV_eq_quadratic`,
  `pseudoTeamVarRV_eq_sum_variance_add`, `teamVarRV_eq_sum_variance_add_between`,
  `pseudoTeamVarRV_eq_teamVarRV_add`, `strictConvexOn_pseudoTeamVarRV`,
  `convexOn_pseudoTeamVarRV`, `teamVarRV_le_pseudoTeamVarRV`,
  `isMinOn_pseudoTeamVarRV_teamMeanRV`, `pseudoTeamVarRV_eq_teamVarRV_iff`,
  `isLeast_range_pseudoTeamVarRV`.
* `tendsto_cesaro_integral_of_ae_tendsto`, `integral_eq_limUnder_cesaro_integral`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`):
* Section `\label{section_result}`: `teamMeanRV`, `teamVarRV`, `pseudoTeamVarRV`,
  `pseudoTeamVarRV_eq_quadratic`, `pseudoTeamVarRV_eq_teamVarRV_add`,
  `strictConvexOn_pseudoTeamVarRV`, `convexOn_pseudoTeamVarRV`,
  `isMinOn_pseudoTeamVarRV_teamMeanRV`, `teamVarRV_le_pseudoTeamVarRV`,
  `pseudoTeamVarRV_eq_teamVarRV_iff`, `isLeast_range_pseudoTeamVarRV`,
  `teamVarRV_eq_sum_variance_add_between`.
* Section `\label{section_model}` and
  Section `\label{section_result}`:
  `tendsto_cesaro_integral_of_ae_tendsto`, `integral_eq_limUnder_cesaro_integral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22335

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Topology

private lemma strictConvexOn_const_add_mul_sq {c n m : ℝ} (hn : 0 < n) :
    StrictConvexOn ℝ Set.univ (fun y : ℝ ↦ c + n * (y - m) ^ 2) := by
  refine ⟨convex_univ, fun x _ z _ hxz a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff :
      a * (c + n * (x - m) ^ 2) + b * (c + n * (z - m) ^ 2) -
        (c + n * (a * x + b * z - m) ^ 2) = n * (a * b * (x - z) ^ 2) := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  have hpos : 0 < n * (a * b * (x - z) ^ 2) :=
    mul_pos hn (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxz)))
  linarith

/-! ### 1. Abstract Random-Variable Team Variance and Pseudo Team Variance -/

section AbstractTeamVariance

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Team mean `|ι|⁻¹ * ∑ i, ∫ ω, X i ω ∂μ` of a finite family of real-valued random variables. -/
noncomputable def teamMeanRV (μ : Measure Ω) (X : ι → Ω → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ ω, X i ω ∂μ

lemma teamMeanRV_def (μ : Measure Ω) (X : ι → Ω → ℝ) :
    teamMeanRV μ X = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ ω, X i ω ∂μ := rfl

/-- Team variance `∑ i, ∫ ω, (X i ω - teamMeanRV μ X) ^ 2 ∂μ` of a finite family of random
variables. -/
noncomputable def teamVarRV (μ : Measure Ω) (X : ι → Ω → ℝ) : ℝ :=
  ∑ i : ι, ∫ ω, (X i ω - teamMeanRV μ X) ^ 2 ∂μ

lemma teamVarRV_def (μ : Measure Ω) (X : ι → Ω → ℝ) :
    teamVarRV μ X = ∑ i : ι, ∫ ω, (X i ω - teamMeanRV μ X) ^ 2 ∂μ := rfl

/-- Pseudo team variance `∑ i, ∫ ω, (X i ω - y) ^ 2 ∂μ` evaluated at a scalar pseudo mean `y`. -/
noncomputable def pseudoTeamVarRV (μ : Measure Ω) (X : ι → Ω → ℝ) (y : ℝ) : ℝ :=
  ∑ i : ι, ∫ ω, (X i ω - y) ^ 2 ∂μ

lemma pseudoTeamVarRV_def (μ : Measure Ω) (X : ι → Ω → ℝ) :
    pseudoTeamVarRV μ X = fun y ↦ ∑ i : ι, ∫ ω, (X i ω - y) ^ 2 ∂μ := rfl

lemma pseudoTeamVarRV_apply (μ : Measure Ω) (X : ι → Ω → ℝ) (y : ℝ) :
    pseudoTeamVarRV μ X y = ∑ i : ι, ∫ ω, (X i ω - y) ^ 2 ∂μ := rfl

@[simp, grind =]
lemma pseudoTeamVarRV_teamMeanRV (μ : Measure Ω) (X : ι → Ω → ℝ) :
    pseudoTeamVarRV μ X (teamMeanRV μ X) = teamVarRV μ X := rfl

private lemma integral_sub_const_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) (y : ℝ) :
    ∫ ω, (f ω - y) ^ 2 ∂μ = (∫ ω, (f ω) ^ 2 ∂μ) - 2 * y * (∫ ω, f ω ∂μ) + y ^ 2 := by
  have hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ := hf.integrable_sq
  have hlin : Integrable (fun ω ↦ (2 * y) * f ω) μ := (hf.integrable one_le_two).const_mul (2 * y)
  have hsub : Integrable (fun ω ↦ (f ω) ^ 2 - (2 * y) * f ω) μ := hf2.sub hlin
  have hexp : (fun ω ↦ (f ω - y) ^ 2) = fun ω ↦ ((f ω) ^ 2 - (2 * y) * f ω) + y ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add hsub (integrable_const (y ^ 2)), integral_sub hf2 hlin,
    integral_const_mul, integral_const]
  simp

/-- Exact quadratic expansion of `pseudoTeamVarRV` in the pseudo mean `y`. -/
theorem pseudoTeamVarRV_eq_quadratic (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i : ι, MemLp (X i) 2 μ) (y : ℝ) :
    pseudoTeamVarRV μ X y =
      (Fintype.card ι : ℝ) * y ^ 2 - 2 * y * (∑ i : ι, ∫ ω, X i ω ∂μ) +
        ∑ i : ι, ∫ ω, (X i ω) ^ 2 ∂μ := by
  rw [pseudoTeamVarRV_apply]
  simp_rw [integral_sub_const_sq μ (hX _) y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- ANOVA decomposition of `pseudoTeamVarRV` into within-player variances and squared deviations
of player means from `y`. -/
theorem pseudoTeamVarRV_eq_sum_variance_add (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i : ι, MemLp (X i) 2 μ) (y : ℝ) :
    pseudoTeamVarRV μ X y =
      ∑ i : ι, variance (X i) μ + ∑ i : ι, ((∫ ω, X i ω ∂μ) - y) ^ 2 := by
  rw [pseudoTeamVarRV_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sub_const_sq μ (hX i) y, variance_eq_sub (hX i)]
  change (∫ ω, (X i ω) ^ 2 ∂μ) - 2 * y * (∫ ω, X i ω ∂μ) + y ^ 2 =
    ((∫ ω, (X i ω) ^ 2 ∂μ) - (∫ ω, X i ω ∂μ) ^ 2) + ((∫ ω, X i ω ∂μ) - y) ^ 2
  ring

/-- ANOVA / law-of-total-variance decomposition of `teamVarRV` into within-player variance plus
between-player squared mean deviations for any `L²` family of random variables. -/
theorem teamVarRV_eq_sum_variance_add_between (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i : ι, MemLp (X i) 2 μ) :
    teamVarRV μ X =
      ∑ i : ι, variance (X i) μ + ∑ i : ι, ((∫ ω, X i ω ∂μ) - teamMeanRV μ X) ^ 2 :=
  pseudoTeamVarRV_eq_sum_variance_add μ hX (teamMeanRV μ X)

/-- Decomposition `pseudoTeamVarRV μ X y = teamVarRV μ X + |ι| * (y - teamMeanRV μ X)^2`. -/
theorem pseudoTeamVarRV_eq_teamVarRV_add [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i : ι, MemLp (X i) 2 μ) (y : ℝ) :
    pseudoTeamVarRV μ X y =
      teamVarRV μ X + (Fintype.card ι : ℝ) * (y - teamMeanRV μ X) ^ 2 := by
  have h1 := pseudoTeamVarRV_eq_quadratic μ hX y
  have h2 := pseudoTeamVarRV_eq_quadratic μ hX (teamMeanRV μ X)
  rw [pseudoTeamVarRV_teamMeanRV] at h2
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ i : ι, ∫ ω, X i ω ∂μ = (Fintype.card ι : ℝ) * teamMeanRV μ X := by
    rw [teamMeanRV_def, mul_inv_cancel_left₀ hn]
  rw [h1, h2, hsum]; ring

/-- Strict convexity of `pseudoTeamVarRV μ X` as a function of the scalar pseudo mean `y`. -/
theorem strictConvexOn_pseudoTeamVarRV [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i : ι, MemLp (X i) 2 μ) :
    StrictConvexOn ℝ Set.univ (pseudoTeamVarRV μ X) := by
  have hfun : pseudoTeamVarRV μ X =
      fun y ↦ teamVarRV μ X + (Fintype.card ι : ℝ) * (y - teamMeanRV μ X) ^ 2 :=
    funext fun y ↦ pseudoTeamVarRV_eq_teamVarRV_add μ hX y
  rw [hfun]
  exact strictConvexOn_const_add_mul_sq (Nat.cast_pos.mpr Fintype.card_pos)

/-- Convexity of `pseudoTeamVarRV μ X` as a function of the scalar pseudo mean `y`. -/
theorem convexOn_pseudoTeamVarRV [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i : ι, MemLp (X i) 2 μ) :
    ConvexOn ℝ Set.univ (pseudoTeamVarRV μ X) :=
  (strictConvexOn_pseudoTeamVarRV μ hX).convexOn

/-- The true team variance is bounded above by every pseudo team variance. -/
theorem teamVarRV_le_pseudoTeamVarRV [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i : ι, MemLp (X i) 2 μ) (y : ℝ) :
    teamVarRV μ X ≤ pseudoTeamVarRV μ X y := by
  rw [pseudoTeamVarRV_eq_teamVarRV_add μ hX y]
  have hnn : 0 ≤ (Fintype.card ι : ℝ) * (y - teamMeanRV μ X) ^ 2 := by positivity
  linarith

/-- The team mean `teamMeanRV μ X` globally minimizes `pseudoTeamVarRV μ X`. -/
theorem isMinOn_pseudoTeamVarRV_teamMeanRV [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i : ι, MemLp (X i) 2 μ) :
    IsMinOn (pseudoTeamVarRV μ X) Set.univ (teamMeanRV μ X) :=
  fun y _ ↦ teamVarRV_le_pseudoTeamVarRV μ hX y

/-- Equality `pseudoTeamVarRV μ X y = teamVarRV μ X` holds if and only if `y = teamMeanRV μ X`. -/
theorem pseudoTeamVarRV_eq_teamVarRV_iff [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i : ι, MemLp (X i) 2 μ) (y : ℝ) :
    pseudoTeamVarRV μ X y = teamVarRV μ X ↔ y = teamMeanRV μ X := by
  rw [pseudoTeamVarRV_eq_teamVarRV_add μ hX y]
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro h
    have hmul : (Fintype.card ι : ℝ) * (y - teamMeanRV μ X) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hn.ne'))
  · intro hy; rw [hy, sub_self, sq, mul_zero, mul_zero, add_zero]

/-- `teamVarRV μ X` is the least element of the range of `pseudoTeamVarRV μ X`. -/
theorem isLeast_range_pseudoTeamVarRV [Nonempty ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hX : ∀ i : ι, MemLp (X i) 2 μ) :
    IsLeast (Set.range (pseudoTeamVarRV μ X)) (teamVarRV μ X) :=
  ⟨⟨teamMeanRV μ X, pseudoTeamVarRV_teamMeanRV μ X⟩,
    fun _ ⟨y, hy⟩ ↦ hy ▸ teamVarRV_le_pseudoTeamVarRV μ hX y⟩

end AbstractTeamVariance

/-! ### 2. Bounded Sample-Path Cesàro Expectation Exchange -/

section CesaroExpectationExchange

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Dominated-convergence Cesàro expectation exchange:** for any uniformly bounded integrable
sequence `Y : ℕ → Ω → ℝ` on a probability space `(Ω, μ)` whose sample-path Cesàro averages
converge `μ`-a.e. to `L`, the Cesàro averages of stage expectations converge to `∫ ω, L ω ∂μ`. -/
theorem tendsto_cesaro_integral_of_ae_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hInt : ∀ t : ℕ, Integrable (Y t) μ) {M : ℝ} (hM0 : 0 ≤ M)
    (hBdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖Y t ω‖ ≤ M) {L : Ω → ℝ}
    (hLim : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Y t ω)
      atTop (𝓝 (L ω))) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, Y t ω ∂μ)
      atTop (𝓝 (∫ ω, L ω ∂μ)) := by
  have hsum_int (T : ℕ) : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, Y t ω) μ ∧
      (∫ ω, (∑ t ∈ Finset.range T, Y t ω) ∂μ) = ∑ t ∈ Finset.range T, ∫ ω, Y t ω ∂μ := by
    induction T with
    | zero => simp
    | succ T ih =>
        simp_rw [Finset.sum_range_succ]
        exact ⟨ih.1.add (hInt T), by rw [integral_add ih.1 (hInt T), ih.2]⟩
  let F : ℕ → Ω → ℝ := fun T ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Y t ω
  have hF_meas (T : ℕ) : AEStronglyMeasurable (F T) μ :=
    ((hsum_int T).1.const_mul (1 / (T : ℝ))).aestronglyMeasurable
  have hF_bdd (T : ℕ) : ∀ᵐ ω ∂μ, ‖F T ω‖ ≤ M := by
    have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range T, ‖Y t ω‖ ≤ M :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun t _ ↦ hBdd t
    filter_upwards [hall] with ω hω
    dsimp only [F]
    by_cases hT : T = 0
    · subst hT; simp [hM0]
    · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (T : ℝ)) * |∑ t ∈ Finset.range T, Y t ω|
          ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖Y t ω‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa only [Real.norm_eq_abs] using Finset.abs_sum_le_sum_abs (fun t ↦ Y t ω) _
        _ ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hω) (by positivity)
        _ = M := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hTpos.ne']
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ ↦ M) hF_meas
    (integrable_const M) hF_bdd hLim
  refine hDCT.congr fun T ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, (hsum_int T).2]

/-- Under the hypotheses of `tendsto_cesaro_integral_of_ae_tendsto`, the expectation of the
sample-path Cesàro limit equals `limUnder atTop` of the Cesàro average of expectations. -/
theorem integral_eq_limUnder_cesaro_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hInt : ∀ t : ℕ, Integrable (Y t) μ) {M : ℝ} (hM0 : 0 ≤ M)
    (hBdd : ∀ t : ℕ, ∀ᵐ ω ∂μ, ‖Y t ω‖ ≤ M) {L : Ω → ℝ}
    (hLim : ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Y t ω)
      atTop (𝓝 (L ω))) :
    ∫ ω, L ω ∂μ =
      limUnder atTop (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, Y t ω ∂μ) :=
  (tendsto_cesaro_integral_of_ae_tendsto μ hInt hM0 hBdd hLim).limUnder_eq.symm

end CesaroExpectationExchange

end Papers.arxiv_2507_22335
