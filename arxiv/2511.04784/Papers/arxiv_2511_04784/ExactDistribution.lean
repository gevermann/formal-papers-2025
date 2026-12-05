module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, "Insights into
   Tail-Based and Order Statistics", arXiv:2511.04784, https://arxiv.org/abs/2511.04784.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04784.Defs
public import Papers.arxiv_2511_04784.OrderStatistics
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Exact Finite-Sample Distribution of Quantile Contribution

This file formalizes the exact finite-sample cumulative distribution function of the sample
quantile contribution statistic $\Lambda_n(p)$ for independent and identically distributed real
random variables with an absolutely continuous common law, together with explicit counterexamples
documenting the three boundary and sign hypotheses required by the simplex-integral representation.

## Main declarations

- `Papers.«arxiv-2511.04784».tailSimplexThreshold`: affine threshold
  $L_{k,\lambda}(y) = \frac{1-\lambda}{\lambda} \sum_{j : k \le j + 2} y_j -
  \sum_{j : j + 2 < k} y_j$ isolating the minimum order statistic $X_{(1)}^n$ in terms of
  $(X_{(2)}^n, \ldots, X_{(n)}^n)$.
- `Papers.«arxiv-2511.04784».orderSimplex`: strictly increasing open unit simplex
  $\{u : \mathrm{Fin}\, m \to \mathbb{R} \mid \mathrm{StrictMono}\, u \wedge
  \forall j, u_j \in (0, 1)\}$.
- `Papers.«arxiv-2511.04784».exactQuantileContributionIntegral`,
  `Papers.«arxiv-2511.04784».exactQuantileContributionIntegral_mem_Icc`: clamped simplex integral
  $n! \int_{\mathrm{orderSimplex}(n-1)} \min(u_0, F(L_{\lceil n p \rceil, \lambda}(F^{-1} \circ u)))
  \, du \in [0, 1]$.
- `Papers.«arxiv-2511.04784».exactQuantileContribution_cdf_same_sign`,
  `Papers.«arxiv-2511.04784».exactQuantileContribution_cdf_opp_sign`,
  `Papers.«arxiv-2511.04784».exactQuantileContribution_cdf_signed`,
  `Papers.«arxiv-2511.04784».exactQuantileContribution_cdf_of_ae_nonneg`,
  `Papers.«arxiv-2511.04784».exactQuantileContribution_cdf_of_ae_nonpos`: exact finite-sample CDF
  formulas for $\Lambda_n(p)$ under almost surely constant-sign sample sums and one-sided supports.
- `Papers.«arxiv-2511.04784».unclampedProp31Integral`,
  `Papers.«arxiv-2511.04784».prob_sum_lt_zero_pos_gaussianReal`,
  `Papers.«arxiv-2511.04784».exists_prob_sum_lt_zero_gaussianReal`,
  `Papers.«arxiv-2511.04784».exists_unclamped_prop31_lt_zero_gaussianReal`,
  `Papers.«arxiv-2511.04784».exists_unclamped_prop31_gt_one_gaussianReal`,
  `Papers.«arxiv-2511.04784».exists_ceil_one_breaks_eq_3_3`: counterexamples to the unclamped and
  unconditional statements on Gaussian laws and on the $\lceil n p \rceil = 1$ boundary.

## Source correspondence

From `Ptail.tex` (`arXiv:2511.04784`, Section 3):
- `\label{prop: F_lambda}` (Proposition 3.1, `\eqref{eq: FL_1}`, `\eqref{eq: FL_2}`,
  `\eqref{eq: ineq_lambda}`, `\eqref{eq: ineq_lambda2}`):
  `tailSimplexThreshold`, `orderSimplex`, `exactQuantileContributionIntegral`,
  `exactQuantileContribution_cdf_same_sign`, `exactQuantileContribution_cdf_opp_sign`,
  `exactQuantileContribution_cdf_signed`.

## Formalization notes

In `arXiv:2511.04784`, Section 3, Proposition 3.1 (`\label{prop: F_lambda}`, lines 484–570):
1. Lines 503 and 555 invoke the strong law of large numbers to assert the existence of a
   deterministic sample size $N_0 \ge 1$ such that $\sum_{i=1}^n X_i > 0$ (or $< 0$) almost surely
   for all $n \ge N_0$ whenever $\mathbb{E}[X] > 0$ (or $< 0$). For laws supported on all of
   $\mathbb{R}$ with an everywhere positive density (such as $\mathcal{N}(2, 1)$), the negative-sum
   event $\{\sum_{i=1}^n X_i < 0\}$ has strictly positive probability for every $n \ge 1$
   (`exists_prob_sum_lt_zero_gaussianReal`).
2. Lines 528–552 integrate out $x_1$ over $[L(x_2, \ldots, x_n), x_2)$ as $F(x_2) - F(L)$ without
   clamping at $x_1 < x_2$, omitting $\min(u_2, F(L))$. Without the $\min(u_2, \cdot)$ bound, the
   displayed right-hand side of `(3.1)` diverges to $-\infty < 0$ as $n \to \infty$ for
   $\mathcal{N}(2, 1)$, $p = 1/2$, $\lambda = 1/4$ (`exists_unclamped_prop31_lt_zero_gaussianReal`),
   and the right-hand side of `(3.2)` diverges to $+\infty > 1$ for $\mathcal{N}(-2, 1)$,
   $p = 3/4$, $\lambda = 1/2$ (`exists_unclamped_prop31_gt_one_gaussianReal`).
3. Equation `(3.3)` (`\eqref{eq: ineq_lambda}`, lines 508–510) splits
   $\sum_{i=1}^{\lceil n p \rceil - 1} X_{(i)}^n$ into $X_{(1)}^n +
   \sum_{i=2}^{\lceil n p \rceil - 1} X_{(i)}^n$, which requires $\lceil n p \rceil \ge 2$
   (i.e. $n p > 1$); at $\lceil n p \rceil = 1$ ($n = 2, p = 1/3$), $\Lambda_2(1/3) = 1$ on every
   positive-sum sample while the isolated inequality holds for $x = (1, 2)$ and $\lambda = 3/4$
   (`exists_ceil_one_breaks_eq_3_3`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2511_04784

/-! ### Section 3.1: Order Simplex, Threshold Function, and Clamped Simplex Integral -/

/-- Threshold function
$L_{k,\lambda}(y) = \frac{1-\lambda}{\lambda} \sum_{j : k \le j + 2} y_j -
\sum_{j : j + 2 < k} y_j$ isolating the minimum order statistic $X_{(1)}^n$ in terms of the
remaining ascending order statistics $y_j = X_{(j+2)}^n$ ($0 \le j < m = n - 1$). -/
def tailSimplexThreshold {m : ℕ} (k : ℕ) (lam : ℝ) (y : Fin m → ℝ) : ℝ :=
  ((1 - lam) / lam) * (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ (j : ℕ) + 2), y j) -
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) + 2 < k), y j

/-- Unfolding identity for `tailSimplexThreshold`. -/
theorem tailSimplexThreshold_def {m : ℕ} (k : ℕ) (lam : ℝ) (y : Fin m → ℝ) :
    tailSimplexThreshold k lam y =
      ((1 - lam) / lam) * (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ (j : ℕ) + 2), y j) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) + 2 < k), y j :=
  (rfl)

/-- Pointwise evaluation of `tailSimplexThreshold`. -/
@[simp, grind =]
theorem tailSimplexThreshold_apply {m : ℕ} (k : ℕ) (lam : ℝ) (y : Fin m → ℝ) :
    tailSimplexThreshold k lam y =
      ((1 - lam) / lam) * (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ (j : ℕ) + 2), y j) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) + 2 < k), y j :=
  (rfl)

/-- Borel measurability of `tailSimplexThreshold k lam` on $\mathbb{R}^m$. -/
theorem measurable_tailSimplexThreshold {m : ℕ} (k : ℕ) (lam : ℝ) :
    Measurable (tailSimplexThreshold (m := m) k lam) :=
  ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).const_mul _).sub
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)

/-- Strictly increasing open unit simplex
$\{u : \mathrm{Fin}\, m \to \mathbb{R} \mid \mathrm{StrictMono}\, u \wedge
\forall j, u_j \in (0, 1)\}$. -/
def orderSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {u : Fin m → ℝ | StrictMono u ∧ ∀ j, u j ∈ Set.Ioo 0 1}

/-- Unfolding identity for `orderSimplex`. -/
theorem orderSimplex_def (m : ℕ) :
    orderSimplex m = {u : Fin m → ℝ | StrictMono u ∧ ∀ j, u j ∈ Set.Ioo 0 1} :=
  (rfl)

/-- Membership characterization for `orderSimplex`. -/
@[simp, grind =]
theorem mem_orderSimplex_iff {m : ℕ} {u : Fin m → ℝ} :
    u ∈ orderSimplex m ↔ StrictMono u ∧ ∀ j, u j ∈ Set.Ioo 0 1 :=
  Iff.rfl

/-- Borel measurability of `orderSimplex m` in $\mathbb{R}^m$. -/
theorem measurableSet_orderSimplex (m : ℕ) : MeasurableSet (orderSimplex m) :=
  TauCeti.measurableSet_strictMono_mem_Ioo m 0 1

/-- Clamped simplex integral
$n! \int_{\mathrm{orderSimplex}(n-1)} \min(u_0, F(L_{\lceil n p \rceil, \lambda}(F^{-1} \circ u)))
\, du$ governing the exact finite-sample cumulative distribution function of $\Lambda_n(p)$. -/
def exactQuantileContributionIntegral (μ : Measure ℝ) (n : ℕ) (p lam : ℝ) : ℝ :=
  (n.factorial : ℝ) * ∫ u in orderSimplex (n - 1),
    min (if h : 0 < n - 1 then u ⟨0, h⟩ else 1)
      (cdf μ (tailSimplexThreshold ⌈(n : ℝ) * p⌉₊ lam (fun j ↦ μ.quantile (u j))))

/-- Unfolding identity for `exactQuantileContributionIntegral`. -/
theorem exactQuantileContributionIntegral_def (μ : Measure ℝ) (n : ℕ) (p lam : ℝ) :
    exactQuantileContributionIntegral μ n p lam =
      (n.factorial : ℝ) * ∫ u in orderSimplex (n - 1),
        min (if h : 0 < n - 1 then u ⟨0, h⟩ else 1)
          (cdf μ (tailSimplexThreshold ⌈(n : ℝ) * p⌉₊ lam (fun j ↦ μ.quantile (u j)))) :=
  (rfl)

/-- Pointwise evaluation of `exactQuantileContributionIntegral`. -/
@[simp, grind =]
theorem exactQuantileContributionIntegral_apply (μ : Measure ℝ) (n : ℕ) (p lam : ℝ) :
    exactQuantileContributionIntegral μ n p lam =
      (n.factorial : ℝ) * ∫ u in orderSimplex (n - 1),
        min (if h : 0 < n - 1 then u ⟨0, h⟩ else 1)
          (cdf μ (tailSimplexThreshold ⌈(n : ℝ) * p⌉₊ lam (fun j ↦ μ.quantile (u j)))) :=
  (rfl)

/-- Unclamped simplex integral omitting the upper order-statistic bound $\min(u_0, \cdot)$ on the
innermost variable. -/
def unclampedProp31Integral (μ : Measure ℝ) (n : ℕ) (p lam : ℝ) : ℝ :=
  (n.factorial : ℝ) * ∫ u in orderSimplex (n - 1),
    cdf μ (tailSimplexThreshold ⌈(n : ℝ) * p⌉₊ lam (fun j ↦ μ.quantile (u j)))

/-- Unfolding identity for `unclampedProp31Integral`. -/
theorem unclampedProp31Integral_def (μ : Measure ℝ) (n : ℕ) (p lam : ℝ) :
    unclampedProp31Integral μ n p lam =
      (n.factorial : ℝ) * ∫ u in orderSimplex (n - 1),
        cdf μ (tailSimplexThreshold ⌈(n : ℝ) * p⌉₊ lam (fun j ↦ μ.quantile (u j))) :=
  (rfl)

/-- Pointwise evaluation of `unclampedProp31Integral`. -/
@[simp, grind =]
theorem unclampedProp31Integral_apply (μ : Measure ℝ) (n : ℕ) (p lam : ℝ) :
    unclampedProp31Integral μ n p lam =
      (n.factorial : ℝ) * ∫ u in orderSimplex (n - 1),
        cdf μ (tailSimplexThreshold ⌈(n : ℝ) * p⌉₊ lam (fun j ↦ μ.quantile (u j))) :=
  (rfl)

/-! ### Section 3.2: Simplex Measure Identities and Algebraic Order-Statistic Reductions -/

private lemma volume_orderSimplex_lt_top (m : ℕ) :
    (volume : Measure (Fin m → ℝ)) (orderSimplex m) < ⊤ := by
  have hsub : orderSimplex m ⊆ Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1 :=
    fun u hu j _ ↦ hu.2 j
  have hbox : (volume : Measure (Fin m → ℝ)) (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) = 1 := by
    change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))
        (Set.univ.pi fun _ : Fin m ↦ Ioo (0 : ℝ) 1) = 1
    rw [Measure.pi_pi]
    simp
  exact (measure_mono hsub).trans_lt (hbox ▸ ENNReal.one_lt_top)

private lemma integrableOn_orderSimplex_of_bound {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg_meas : Measurable g) {C : ℝ} (hg_bound : ∀ u ∈ orderSimplex m, ‖g u‖ ≤ C) :
    IntegrableOn g (orderSimplex m) volume := by
  have _ : Fact ((volume : Measure (Fin m → ℝ)) (orderSimplex m) < ⊤) :=
    ⟨volume_orderSimplex_lt_top m⟩
  exact Integrable.of_bound hg_meas.aestronglyMeasurable C
    ((ae_restrict_iff' (measurableSet_orderSimplex m)).mpr (Filter.Eventually.of_forall hg_bound))

private lemma map_orderStatistics_pi_uniformMeasure_eq_smul (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).map (fun z j ↦ orderStatistic j z) =
      (m.factorial : ℝ≥0∞) • (volume : Measure (Fin m → ℝ)).restrict (orderSimplex m) := by
  rw [map_orderStatistics_pi_uniformMeasure m, ← orderSimplex_def,
    withDensity_indicator (measurableSet_orderSimplex m), withDensity_const]

private lemma map_orderStatistics_pi_eq_map_orderSimplex_quantile (m : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin m ↦ μ).map (fun z j ↦ orderStatistic j z) =
      ((m.factorial : ℝ≥0∞) • (volume : Measure (Fin m → ℝ)).restrict (orderSimplex m)).map
        (fun u j ↦ μ.quantile (u j)) := by
  let U := uniformMeasure 0 1
  have hU : U = volume.restrict (Ioo (0 : ℝ) 1) := by
    dsimp [U]
    rw [uniformMeasure_eq_smul]
    norm_num
    exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm
  have hquantile : U.map μ.quantile = μ := hU ▸ μ.map_quantile_volume_Ioo
  have hmemU : ∀ᵐ u ∂U, u ∈ Ioo (0 : ℝ) 1 := hU ▸ ae_restrict_mem measurableSet_Ioo
  have hmem_pi : ∀ᵐ v ∂Measure.pi (fun _ : Fin m ↦ U), ∀ j, v j ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun j ↦ Measure.tendsto_eval_ae_ae.eventually hmemU
  let S : (Fin m → ℝ) → (Fin m → ℝ) := fun z j ↦ orderStatistic j z
  have hS_meas : Measurable S := by fun_prop
  let Q : (Fin m → ℝ) → (Fin m → ℝ) := fun u j ↦ μ.quantile (u j)
  have hQ_meas : Measurable Q :=
    measurable_pi_iff.mpr fun j ↦ μ.measurable_quantile.comp (measurable_pi_apply j)
  calc
    (Measure.pi fun _ : Fin m ↦ μ).map S
        = ((Measure.pi fun _ : Fin m ↦ U).map Q).map S := by
          dsimp [Q]
          rw [Measure.pi_map_pi fun _ ↦ μ.measurable_quantile.aemeasurable]
          simp_rw [hquantile]
    _ = (Measure.pi fun _ : Fin m ↦ U).map (fun v ↦ S (Q v)) := by
          rw [Measure.map_map hS_meas hQ_meas]; rfl
    _ = (Measure.pi fun _ : Fin m ↦ U).map (fun v ↦ Q (S v)) := by
          apply Measure.map_congr
          filter_upwards [hmem_pi] with v hv
          funext j
          exact orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hv j
    _ = ((Measure.pi fun _ : Fin m ↦ U).map S).map Q := by
          rw [Measure.map_map hQ_meas hS_meas]; rfl
    _ = ((m.factorial : ℝ≥0∞) • (volume : Measure (Fin m → ℝ)).restrict (orderSimplex m)).map Q :=
          by rw [map_orderStatistics_pi_uniformMeasure_eq_smul m]

private lemma factorial_mul_setIntegral_orderSimplex_quantile {m : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {g : (Fin m → ℝ) → ℝ} (hg_meas : Measurable g) :
    (m.factorial : ℝ) * ∫ u in orderSimplex m, g (fun j ↦ μ.quantile (u j)) =
      ∫ z, g (fun j ↦ orderStatistic j z) ∂Measure.pi (fun _ : Fin m ↦ μ) := by
  let S : (Fin m → ℝ) → (Fin m → ℝ) := fun z j ↦ orderStatistic j z
  have hS_meas : Measurable S := by fun_prop
  let Q : (Fin m → ℝ) → (Fin m → ℝ) := fun u j ↦ μ.quantile (u j)
  have hQ_meas : Measurable Q :=
    measurable_pi_iff.mpr fun j ↦ μ.measurable_quantile.comp (measurable_pi_apply j)
  have hmap := map_orderStatistics_pi_eq_map_orderSimplex_quantile m μ
  have hint : ∫ y, g y ∂((Measure.pi fun _ : Fin m ↦ μ).map S) =
      ∫ y, g y ∂(((m.factorial : ℝ≥0∞) •
        (volume : Measure (Fin m → ℝ)).restrict (orderSimplex m)).map Q) := by
    rw [hmap]
  rw [integral_map hS_meas.aemeasurable hg_meas.aestronglyMeasurable,
    integral_map hQ_meas.aemeasurable hg_meas.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul] at hint
  exact hint.symm

private lemma factorial_succ_mul_setIntegral_orderSimplex_first {m : ℕ} (hm : 0 < m) :
    (((m + 1).factorial : ℕ) : ℝ) * ∫ u in orderSimplex m, u ⟨0, hm⟩ = 1 := by
  let k₀ : Fin m := ⟨0, hm⟩
  have hproj : Measurable (fun u : Fin m → ℝ ↦ u k₀) := measurable_pi_apply k₀
  have hS_meas : Measurable (fun z : Fin m → ℝ ↦ fun j : Fin m ↦ orderStatistic j z) := by
    fun_prop
  have hlaw_u0 : ((m.factorial : ℝ≥0∞) •
      (volume : Measure (Fin m → ℝ)).restrict (orderSimplex m)).map (fun u ↦ u k₀) =
      betaMeasure 1 (m : ℝ) := by
    rw [← map_orderStatistics_pi_uniformMeasure_eq_smul m, Measure.map_map hproj hS_meas]
    change (Measure.pi fun _ : Fin m ↦ uniformMeasure 0 1).map (orderStatistic k₀) = _
    rw [map_orderStatistic_pi_uniformMeasure k₀]
    congr 1 <;> simp [k₀]
  have hint : ∫ x, x ∂(((m.factorial : ℝ≥0∞) •
      (volume : Measure (Fin m → ℝ)).restrict (orderSimplex m)).map (fun u ↦ u k₀)) =
      ∫ x, x ∂betaMeasure 1 (m : ℝ) := by
    rw [hlaw_u0]
  rw [integral_map (f := fun x : ℝ ↦ x) hproj.aemeasurable aestronglyMeasurable_id,
    integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
    integral_id_betaMeasure zero_lt_one (Nat.cast_pos.mpr hm)] at hint
  have hm1_ne : (1 + (m : ℝ)) ≠ 0 := by positivity
  calc
    (((m + 1).factorial : ℕ) : ℝ) * ∫ u in orderSimplex m, u k₀
        = (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * ∫ u in orderSimplex m, u k₀ := by
          rw [Nat.factorial_succ, Nat.cast_mul]
    _ = ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * ∫ u in orderSimplex m, u k₀) := by ring
    _ = ((m + 1 : ℕ) : ℝ) * (1 / (1 + (m : ℝ))) := by rw [hint]
    _ = 1 := by push_cast; field_simp [hm1_ne]; ring

/-- For any Borel measure $\mu$ on $\mathbb{R}$ and sample size $n \ge 2$, the clamped simplex
integral `exactQuantileContributionIntegral μ n p lam` lies in $[0, 1]$. -/
theorem exactQuantileContributionIntegral_mem_Icc (μ : Measure ℝ) {n : ℕ} (hn : 2 ≤ n)
    (p lam : ℝ) :
    exactQuantileContributionIntegral μ n p lam ∈ Set.Icc 0 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  rw [exactQuantileContributionIntegral_apply, Nat.add_sub_cancel]
  simp only [dite_eq_left hm]
  let g : (Fin m → ℝ) → ℝ := fun u ↦
    min (u ⟨0, hm⟩)
      (cdf μ (tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam (fun j ↦ μ.quantile (u j))))
  have hg_meas : Measurable g := by
    refine (measurable_pi_apply (⟨0, hm⟩ : Fin m)).min ?_
    exact (cdf μ).mono.measurable.comp ((measurable_tailSimplexThreshold _ _).comp
      (measurable_pi_iff.mpr fun j ↦ μ.measurable_quantile.comp (measurable_pi_apply j)))
  have hg_nn : ∀ u ∈ orderSimplex m, 0 ≤ g u := fun u hu ↦
    le_min (hu.2 ⟨0, hm⟩).1.le (cdf_nonneg μ _)
  have hg_le : ∀ u ∈ orderSimplex m, g u ≤ u ⟨0, hm⟩ := fun u _ ↦ min_le_left _ _
  have hg_int : IntegrableOn g (orderSimplex m) volume :=
    integrableOn_orderSimplex_of_bound hg_meas (C := 1) fun u hu ↦ by
      rw [Real.norm_of_nonneg (hg_nn u hu)]
      exact (hg_le u hu).trans (hu.2 ⟨0, hm⟩).2.le
  have hu0_int : IntegrableOn (fun u : Fin m → ℝ ↦ u ⟨0, hm⟩) (orderSimplex m) volume :=
    integrableOn_orderSimplex_of_bound (measurable_pi_apply _) (C := 1) fun u hu ↦ by
      rw [Real.norm_of_nonneg (hu.2 ⟨0, hm⟩).1.le]
      exact (hu.2 ⟨0, hm⟩).2.le
  refine ⟨mul_nonneg (Nat.cast_nonneg _)
    (setIntegral_nonneg (measurableSet_orderSimplex m) hg_nn), ?_⟩
  calc
    (((m + 1).factorial : ℕ) : ℝ) * ∫ u in orderSimplex m, g u
        ≤ (((m + 1).factorial : ℕ) : ℝ) * ∫ u in orderSimplex m, u ⟨0, hm⟩ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hg_int hu0_int (measurableSet_orderSimplex m) hg_le)
            (Nat.cast_nonneg _)
    _ = 1 := factorial_succ_mul_setIntegral_orderSimplex_first hm

private lemma orderStatistic_eq_self_of_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x)
    (i : Fin n) : orderStatistic i x = x i := by
  rw [orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) (τ := Equiv.refl (Fin n)) hx) i

private lemma quantileContribution_comp_orderStatistic {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    quantileContribution p (fun i ↦ orderStatistic i x) = quantileContribution p x := by
  have hord : ∀ k : Fin n, orderStatistic k (fun i ↦ orderStatistic i x) = orderStatistic k x := by
    intro k
    have hcomp : (fun i ↦ orderStatistic i x) = x ∘ Tuple.sort x :=
      funext fun i ↦ orderStatistic_def i x
    rw [hcomp, orderStatistic_comp_perm]
  rw [quantileContribution_apply, quantileContribution_apply, orderStatTailSum_apply,
    orderStatTailSum_apply, sum_orderStatistic]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ hord k

private lemma strictMono_insertNth_zero_iff {m : ℕ} (hm : 0 < m) (x₀ : ℝ) (y : Fin m → ℝ) :
    StrictMono ((0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y) ↔
      StrictMono y ∧ x₀ < y ⟨0, hm⟩ := by
  constructor
  · intro hx
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · simpa [(0 : Fin (m + 1)).insertNth_apply_succAbove] using
        hx (Fin.strictMono_succAbove 0 hab)
    · have h := hx (Fin.succ_pos (⟨0, hm⟩ : Fin m))
      rwa [(0 : Fin (m + 1)).insertNth_apply_same,
        show (⟨0, hm⟩ : Fin m).succ = (0 : Fin (m + 1)).succAbove ⟨0, hm⟩ by simp,
        (0 : Fin (m + 1)).insertNth_apply_succAbove] at h
  · rintro ⟨hy, hx₀⟩ u v huv
    obtain rfl | ⟨u', rfl⟩ := Fin.eq_zero_or_eq_succ u
    · obtain rfl | ⟨v', rfl⟩ := Fin.eq_zero_or_eq_succ v
      · exact absurd huv (lt_irrefl 0)
      · rw [(0 : Fin (m + 1)).insertNth_apply_same,
          show v'.succ = (0 : Fin (m + 1)).succAbove v' by simp,
          (0 : Fin (m + 1)).insertNth_apply_succAbove]
        exact hx₀.trans_le (hy.monotone (Fin.le_def.mpr (Nat.zero_le _)))
    · obtain rfl | ⟨v', rfl⟩ := Fin.eq_zero_or_eq_succ v
      · exact absurd huv (Fin.not_lt_zero _)
      · rw [show u'.succ = (0 : Fin (m + 1)).succAbove u' by simp,
          show v'.succ = (0 : Fin (m + 1)).succAbove v' by simp,
          (0 : Fin (m + 1)).insertNth_apply_succAbove,
          (0 : Fin (m + 1)).insertNth_apply_succAbove]
        exact hy (Fin.succ_lt_succ_iff.mp huv)

private lemma orderStatTailSum_insertNth_zero_of_strictMono {m : ℕ} {p : ℝ}
    (hk2 : 2 ≤ ⌈((m + 1 : ℕ) : ℝ) * p⌉₊) {x₀ : ℝ} {y : Fin m → ℝ}
    (hx : StrictMono ((0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y)) :
    orderStatTailSum p ((0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ ≤ (j : ℕ) + 2), y j := by
  let k := ⌈((m + 1 : ℕ) : ℝ) * p⌉₊
  rw [orderStatTailSum_apply, Finset.sum_filter, Fin.sum_univ_succAbove _ 0]
  have h0 : ¬ (k ≤ ((0 : Fin (m + 1)) : ℕ) + 1) := by dsimp [k]; omega
  rw [ite_eq_right h0, zero_add, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : (((0 : Fin (m + 1)).succAbove j : Fin (m + 1)) : ℕ) + 1 = (j : ℕ) + 2 := by
    simp
  rw [hval]
  by_cases hj : k ≤ (j : ℕ) + 2
  · rw [ite_eq_left hj, ite_eq_left hj, orderStatistic_eq_self_of_monotone hx.monotone]
    exact (0 : Fin (m + 1)).insertNth_apply_succAbove (α := fun _ ↦ ℝ) x₀ y j
  · rw [ite_eq_right hj, ite_eq_right hj]

private lemma sum_insertNth_zero {m : ℕ} (x₀ : ℝ) (y : Fin m → ℝ) :
    (∑ i : Fin (m + 1), (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y i) =
      x₀ + ∑ j : Fin m, y j := by
  rw [Fin.sum_univ_succAbove _ 0, (0 : Fin (m + 1)).insertNth_apply_same]
  simp only [(0 : Fin (m + 1)).insertNth_apply_succAbove]

private lemma mul_sub_tailSimplexThreshold {m : ℕ} (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (x₀ : ℝ) (y : Fin m → ℝ) :
    lam * (x₀ - tailSimplexThreshold k lam y) =
      lam * (x₀ + ∑ j : Fin m, y j) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ (j : ℕ) + 2), y j := by
  have hsplit : (∑ j : Fin m, y j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ k ≤ (j : ℕ) + 2), y j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) + 2 < k), y j := by
    have hnot : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) + 2 < k) =
        Finset.univ.filter (fun j : Fin m ↦ ¬ (k ≤ (j : ℕ) + 2)) := by
      ext j; simp [not_le]
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  rw [tailSimplexThreshold_apply, hsplit]
  field_simp [hlam]
  ring

private lemma eq_insertNth_zero {m : ℕ} (x : Fin (m + 1) → ℝ) :
    x = (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) (x 0)
      (fun j ↦ x ((0 : Fin (m + 1)).succAbove j)) := by
  ext i
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · exact ((0 : Fin (m + 1)).insertNth_apply_same (α := fun _ ↦ ℝ) _ _).symm
  · rw [show j.succ = (0 : Fin (m + 1)).succAbove j by simp,
      (0 : Fin (m + 1)).insertNth_apply_succAbove]

private lemma quantileContribution_le_iff_same_sign {m : ℕ} {p lam : ℝ}
    (hk2 : 2 ≤ ⌈((m + 1 : ℕ) : ℝ) * p⌉₊)
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    (hsign : (0 < lam ∧ 0 < ∑ i, x i) ∨ (lam < 0 ∧ ∑ i, x i < 0)) :
    quantileContribution p x ≤ lam ↔
      tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam (fun j ↦ x j.succ) ≤ x 0 := by
  let x₀ := x 0
  let y : Fin m → ℝ := fun j ↦ x ((0 : Fin (m + 1)).succAbove j)
  have hx_eq : x = (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y := eq_insertNth_zero x
  have hy_eq : (fun j : Fin m ↦ x j.succ) = y := by funext j; simp [y]
  have hT : orderStatTailSum p x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ ≤ (j : ℕ) + 2), y j := by
    conv_lhs => rw [hx_eq]
    exact orderStatTailSum_insertNth_zero_of_strictMono hk2 (hx_eq ▸ hx)
  have hS : (∑ i : Fin (m + 1), x i) = x₀ + ∑ j : Fin m, y j := by
    conv_lhs => rw [hx_eq]
    exact sum_insertNth_zero x₀ y
  rw [quantileContribution_apply, hT, hy_eq]
  rcases hsign with ⟨hlam, hsum⟩ | ⟨hlam, hsum⟩
  · have hid := mul_sub_tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ hlam.ne' x₀ y
    rw [← hS] at hid
    rw [div_le_iff₀ hsum]
    constructor <;> intro h
    · have hprod : 0 ≤ lam * (x₀ - tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam y) := by
        linarith
      have hsub : 0 ≤ x₀ - tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam y := by
        by_contra hlt; nlinarith
      linarith
    · nlinarith
  · have hid := mul_sub_tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ hlam.ne x₀ y
    rw [← hS] at hid
    rw [div_le_iff_of_neg hsum]
    constructor <;> intro h
    · have hprod : lam * (x₀ - tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam y) ≤ 0 := by
        linarith
      have hsub : 0 ≤ x₀ - tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam y := by
        by_contra hlt; nlinarith
      linarith
    · nlinarith

private lemma quantileContribution_le_iff_opp_sign {m : ℕ} {p lam : ℝ}
    (hk2 : 2 ≤ ⌈((m + 1 : ℕ) : ℝ) * p⌉₊)
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    (hsign : (0 < lam ∧ ∑ i, x i < 0) ∨ (lam < 0 ∧ 0 < ∑ i, x i)) :
    quantileContribution p x ≤ lam ↔
      x 0 ≤ tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam (fun j ↦ x j.succ) := by
  let x₀ := x 0
  let y : Fin m → ℝ := fun j ↦ x ((0 : Fin (m + 1)).succAbove j)
  have hx_eq : x = (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y := eq_insertNth_zero x
  have hy_eq : (fun j : Fin m ↦ x j.succ) = y := by funext j; simp [y]
  have hT : orderStatTailSum p x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ ≤ (j : ℕ) + 2), y j := by
    conv_lhs => rw [hx_eq]
    exact orderStatTailSum_insertNth_zero_of_strictMono hk2 (hx_eq ▸ hx)
  have hS : (∑ i : Fin (m + 1), x i) = x₀ + ∑ j : Fin m, y j := by
    conv_lhs => rw [hx_eq]
    exact sum_insertNth_zero x₀ y
  rw [quantileContribution_apply, hT, hy_eq]
  rcases hsign with ⟨hlam, hsum⟩ | ⟨hlam, hsum⟩
  · have hid := mul_sub_tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ hlam.ne' x₀ y
    rw [← hS] at hid
    rw [div_le_iff_of_neg hsum]
    constructor <;> intro h
    · have hprod : lam * (x₀ - tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam y) ≤ 0 := by
        linarith
      have hsub : x₀ - tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam y ≤ 0 := by
        by_contra hgt; nlinarith
      linarith
    · nlinarith
  · have hid := mul_sub_tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ hlam.ne x₀ y
    rw [← hS] at hid
    rw [div_le_iff₀ hsum]
    constructor <;> intro h
    · have hprod : 0 ≤ lam * (x₀ - tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam y) := by
        linarith
      have hsub : x₀ - tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam y ≤ 0 := by
        by_contra hgt; nlinarith
      linarith
    · nlinarith

/-! ### Section 3.3: Core Evaluation of the Order-Statistic Threshold Event -/

private lemma measureReal_Ico_eq_cdf_sub_min (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (a b : ℝ) :
    μ.real (Ico b a) = cdf μ a - min (cdf μ a) (cdf μ b) := by
  rcases le_or_gt b a with hba | hab
  · have hae : (Ico b a : Set ℝ) =ᵐ[μ] Ioc b a := Ico_ae_eq_Ioc
    rw [measureReal_congr hae, Measure.measureReal_Ioc_eq_cdf_sub μ hba,
      min_eq_right (monotone_cdf μ hba)]
  · rw [Ico_eq_empty (not_lt.mpr hab.le), measureReal_empty,
      min_eq_left (monotone_cdf μ hab.le), sub_self]

private lemma withDensity_fullOrderStatisticPDF_threshold_ge {m : ℕ} (hm : 0 < m)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (p lam : ℝ) :
    ((Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (fullOrderStatisticPDF (m + 1) f x))).real
      {x : Fin (m + 1) → ℝ |
        tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam (fun j ↦ x j.succ) ≤ x 0} =
      1 - exactQuantileContributionIntegral μ (m + 1) p lam := by
  have hnoAtoms : NullSingletonClass μ := by rw [hμ]; infer_instance
  let k := ⌈((m + 1 : ℕ) : ℝ) * p⌉₊
  let ν₁ := Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)
  let ν₀ := Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)
  let D : Set (Fin (m + 1) → ℝ) :=
    {x | tailSimplexThreshold k lam (fun j ↦ x j.succ) ≤ x 0}
  have hD_meas : MeasurableSet D :=
    measurableSet_le ((measurable_tailSimplexThreshold k lam).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ)) (measurable_pi_apply 0)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e ν₁ (volume.prod ν₀) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0
  let Φ : (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
    D.indicator fun x ↦ ENNReal.ofReal (fullOrderStatisticPDF (m + 1) f x)
  have hpdf_meas : Measurable (fullOrderStatisticPDF (m + 1) f) := by
    rw [fullOrderStatisticPDF_def]
    exact Measurable.ite measurableSet_setOf_strictMono
      (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
        hf_meas.comp (measurable_pi_apply i))) measurable_const
  have hΦ_meas : Measurable Φ := hpdf_meas.ennreal_ofReal.indicator hD_meas
  let g : (Fin m → ℝ) → ℝ := fun y ↦
    cdf μ (y ⟨0, hm⟩) - min (cdf μ (y ⟨0, hm⟩)) (cdf μ (tailSimplexThreshold k lam y))
  have hg_meas : Measurable g := by
    have hm0 : Measurable (fun y : Fin m → ℝ ↦ cdf μ (y ⟨0, hm⟩)) :=
      (cdf μ).mono.measurable.comp (measurable_pi_apply (⟨0, hm⟩ : Fin m))
    have hmL : Measurable (fun y : Fin m → ℝ ↦ cdf μ (tailSimplexThreshold k lam y)) :=
      (cdf μ).mono.measurable.comp (measurable_tailSimplexThreshold k lam)
    exact hm0.sub (hm0.min hmL)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ sub_nonneg.mpr (min_le_left _ _)
  have hlhs_fubini :
      ((ν₁.withDensity fun x ↦ ENNReal.ofReal (fullOrderStatisticPDF (m + 1) f x)) D) =
      (((m + 1 : ℕ) : ℝ≥0∞) *
        ∫⁻ y, (∏ j : Fin m, ENNReal.ofReal (f (y j))) *
          ({y : Fin m → ℝ | StrictMono y}.indicator
            (fun y ↦ (m.factorial : ℝ≥0∞) * ENNReal.ofReal (g y)) y) ∂ν₀) := by
    rw [withDensity_apply _ hD_meas, ← lintegral_indicator hD_meas]
    change ∫⁻ x, Φ x ∂ν₁ = _
    have htrans : ∫⁻ x, Φ x ∂ν₁ = ∫⁻ q : ℝ × (Fin m → ℝ), (Φ ∘ e.symm) q ∂(volume.prod ν₀) := by
      rw [← hmp.symm.map_eq, lintegral_map hΦ_meas e.symm.measurable]; rfl
    rw [htrans, lintegral_prod_symm (Φ ∘ e.symm) (hΦ_meas.comp e.symm.measurable).aemeasurable,
      ← lintegral_const_mul (((m + 1 : ℕ) : ℝ≥0∞))]
    · refine lintegral_congr fun y ↦ ?_
      have he_symm : ∀ x₀ : ℝ,
          e.symm (x₀, y) = (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y := fun x₀ ↦ by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hy : StrictMono y
      · rw [Set.indicator_of_mem hy]
        have hprod_nn : 0 ≤ ∏ j : Fin m, f (y j) := Finset.prod_nonneg fun j _ ↦ hf_nn (y j)
        have hprod_ofReal : (∏ j : Fin m, ENNReal.ofReal (f (y j))) =
            ENNReal.ofReal (∏ j : Fin m, f (y j)) :=
          (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hf_nn (y j)).symm
        have Dinner : (∫⁻ x₀ : ℝ, (Φ ∘ e.symm) (x₀, y) ∂volume) =
            ENNReal.ofReal (((m + 1).factorial : ℝ) * ∏ j : Fin m, f (y j)) *
              ∫⁻ x₀ in Ico (tailSimplexThreshold k lam y) (y ⟨0, hm⟩),
                ENNReal.ofReal (f x₀) ∂volume := by
          rw [← lintegral_indicator measurableSet_Ico,
            ← lintegral_const_mul _ (hf_meas.ennreal_ofReal.indicator measurableSet_Ico)]
          refine lintegral_congr fun x₀ ↦ ?_
          simp only [Function.comp_apply, he_symm]
          let x := (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y
          have hsucc_eq : (fun j : Fin m ↦ x j.succ) = y := by
            funext j
            change (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y j.succ = y j
            rw [show j.succ = (0 : Fin (m + 1)).succAbove j by simp,
              (0 : Fin (m + 1)).insertNth_apply_succAbove]
          have hx0_eq : x 0 = x₀ := (0 : Fin (m + 1)).insertNth_apply_same (α := fun _ ↦ ℝ) x₀ y
          by_cases hx₀ : x₀ ∈ Ico (tailSimplexThreshold k lam y) (y ⟨0, hm⟩)
          · have hxD : x ∈ D := by
              change tailSimplexThreshold k lam (fun j ↦ x j.succ) ≤ x 0
              rw [hsucc_eq, hx0_eq]; exact hx₀.1
            have hx_mono : StrictMono x :=
              (strictMono_insertNth_zero_iff hm x₀ y).mpr ⟨hy, hx₀.2⟩
            rw [Set.indicator_of_mem hx₀]
            dsimp [Φ]
            rw [Set.indicator_of_mem hxD, fullOrderStatisticPDF_apply, ite_eq_left hx_mono,
              Fin.prod_univ_succAbove _ 0, hx0_eq]
            have htail_prod : (∏ j : Fin m, f (x ((0 : Fin (m + 1)).succAbove j))) =
                ∏ j : Fin m, f (y j) :=
              Finset.prod_congr rfl fun j _ ↦ by
                dsimp only [x]
                rw [(0 : Fin (m + 1)).insertNth_apply_succAbove (α := fun _ ↦ ℝ) x₀ y j]
            rw [htail_prod, ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hprod_nn)]
            congr 1; ring
          · rw [Set.indicator_of_notMem hx₀, mul_zero]
            dsimp [Φ]
            by_cases hxD : x ∈ D
            · have hle : tailSimplexThreshold k lam y ≤ x₀ := by
                have hd : tailSimplexThreshold k lam (fun j ↦ x j.succ) ≤ x 0 := hxD
                rwa [hsucc_eq, hx0_eq] at hd
              have hnot_lt : ¬ x₀ < y ⟨0, hm⟩ := fun hlt ↦ hx₀ ⟨hle, hlt⟩
              have hnot_mono : ¬ StrictMono x := fun hm_x ↦
                hnot_lt ((strictMono_insertNth_zero_iff hm x₀ y).mp hm_x).2
              rw [Set.indicator_of_mem hxD, fullOrderStatisticPDF_apply, ite_eq_right hnot_mono,
                ENNReal.ofReal_zero]
            · rw [Set.indicator_of_notMem hxD]
        have hIco : ∫⁻ x₀ in Ico (tailSimplexThreshold k lam y) (y ⟨0, hm⟩),
            ENNReal.ofReal (f x₀) ∂volume = ENNReal.ofReal (g y) := by
          rw [← withDensity_apply _ measurableSet_Ico, ← hμ]
          dsimp only [g]
          rw [← measureReal_Ico_eq_cdf_sub_min μ (y ⟨0, hm⟩) (tailSimplexThreshold k lam y),
            Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        rw [Dinner, hIco, hprod_ofReal, Nat.factorial_succ, Nat.cast_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        ring
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hzero : ∀ x₀ : ℝ, Φ (e.symm (x₀, y)) = 0 := fun x₀ ↦ by
          simp only [he_symm, Φ]
          by_cases hxD : (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y ∈ D
          · have hnot_mono :
                ¬ StrictMono ((0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y) :=
              fun hm_x ↦ hy ((strictMono_insertNth_zero_iff hm x₀ y).mp hm_x).1
            rw [Set.indicator_of_mem hxD, fullOrderStatisticPDF_apply, ite_eq_right hnot_mono,
              ENNReal.ofReal_zero]
          · rw [Set.indicator_of_notMem hxD]
        simp [hzero]
    · refine Measurable.mul
        (Finset.measurable_prod _ fun j _ ↦ hf_meas.ennreal_ofReal.comp (measurable_pi_apply j)) ?_
      exact (measurable_const.mul hg_meas.ennreal_ofReal).indicator measurableSet_setOf_strictMono
  have hμ_pi : Measure.pi (fun _ : Fin m ↦ μ) =
      ν₀.withDensity (fun y ↦ ∏ j : Fin m, ENNReal.ofReal (f (y j))) := by
    have hfactor : ∀ _ : Fin m, SigmaFinite
        ((volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (f t))) := fun _ ↦ by
      rw [← hμ]; infer_instance
    let _ := hfactor
    conv_lhs => rw [show (fun _ : Fin m ↦ μ) =
      fun _ : Fin m ↦ (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (f t)) from
        funext fun _ ↦ hμ]
    exact TauCeti.pi_withDensity (fun _ : Fin m ↦ (volume : Measure ℝ))
      (fun _ ↦ hf_meas.ennreal_ofReal)
  let Q : (Fin m → ℝ) → (Fin m → ℝ) := fun u j ↦ μ.quantile (u j)
  have hQ_meas : Measurable Q :=
    measurable_pi_iff.mpr fun j ↦ μ.measurable_quantile.comp (measurable_pi_apply j)
  have hrhs_simplex :
      (∫⁻ y, (∏ j : Fin m, ENNReal.ofReal (f (y j))) *
        ({y : Fin m → ℝ | StrictMono y}.indicator
          (fun y ↦ (m.factorial : ℝ≥0∞) * ENNReal.ofReal (g y)) y) ∂ν₀) =
      (m.factorial : ℝ≥0∞) *
        ∫⁻ u in orderSimplex m, ENNReal.ofReal (g (Q u)) ∂(volume : Measure (Fin m → ℝ)) := by
    have hw_meas : Measurable (fun y : Fin m → ℝ ↦ ∏ j : Fin m, ENNReal.ofReal (f (y j))) :=
      Finset.measurable_prod _ fun j _ ↦ hf_meas.ennreal_ofReal.comp (measurable_pi_apply j)
    let ψ := {y : Fin m → ℝ | StrictMono y}.indicator
      (fun y ↦ (m.factorial : ℝ≥0∞) * ENNReal.ofReal (g y))
    have hψ_meas : Measurable ψ :=
      (measurable_const.mul hg_meas.ennreal_ofReal).indicator measurableSet_setOf_strictMono
    have hwd : (∫⁻ y, (∏ j : Fin m, ENNReal.ofReal (f (y j))) * ψ y ∂ν₀) =
        ∫⁻ y, ψ y ∂Measure.pi (fun _ : Fin m ↦ μ) := by
      conv_rhs => rw [hμ_pi]
      exact (lintegral_withDensity_eq_lintegral_mul _ hw_meas hψ_meas).symm
    change (∫⁻ y, (∏ j : Fin m, ENNReal.ofReal (f (y j))) * ψ y ∂ν₀) = _
    rw [hwd]
    dsimp only [ψ]
    rw [lintegral_indicator measurableSet_setOf_strictMono,
      lintegral_const_mul _ hg_meas.ennreal_ofReal]
    have hsmul : (m.factorial : ℝ≥0∞) *
        ∫⁻ y in {y : Fin m → ℝ | StrictMono y}, ENNReal.ofReal (g y)
          ∂Measure.pi (fun _ : Fin m ↦ μ) =
        ∫⁻ y, ENNReal.ofReal (g y) ∂((Measure.pi fun _ : Fin m ↦ μ).map
          (fun z j ↦ orderStatistic j z)) := by
      rw [map_orderStatistics_pi, lintegral_smul_measure, nsmul_eq_mul]
    rw [hsmul, map_orderStatistics_pi_eq_map_orderSimplex_quantile m μ,
      lintegral_map hg_meas.ennreal_ofReal hQ_meas, lintegral_smul_measure, smul_eq_mul]
  rw [Measure.real, hlhs_fubini, hrhs_simplex, ← mul_assoc,
    show ((m + 1 : ℕ) : ℝ≥0∞) * (m.factorial : ℝ≥0∞) = (((m + 1).factorial : ℕ) : ℝ≥0∞) by
      rw [Nat.factorial_succ, Nat.cast_mul]]
  let h_int : (Fin m → ℝ) → ℝ := fun u ↦
    u ⟨0, hm⟩ - min (u ⟨0, hm⟩) (cdf μ (tailSimplexThreshold k lam (Q u)))
  have hh_meas : Measurable h_int :=
    (measurable_pi_apply (⟨0, hm⟩ : Fin m)).sub ((measurable_pi_apply (⟨0, hm⟩ : Fin m)).min
      ((cdf μ).mono.measurable.comp ((measurable_tailSimplexThreshold k lam).comp hQ_meas)))
  have hh_nn : ∀ u ∈ orderSimplex m, 0 ≤ h_int u := fun _ _ ↦ sub_nonneg.mpr (min_le_left _ _)
  have hh_eq : ∀ u ∈ orderSimplex m, g (Q u) = h_int u := fun u hu ↦ by
    have hcdf0 : cdf μ (Q u ⟨0, hm⟩) = u ⟨0, hm⟩ :=
      μ.cdf_quantile_of_noAtoms (hu.2 ⟨0, hm⟩).1 (hu.2 ⟨0, hm⟩).2
    dsimp [g, h_int]
    rw [hcdf0]
  have hl_congr : (∫⁻ u in orderSimplex m, ENNReal.ofReal (g (Q u))
      ∂(volume : Measure (Fin m → ℝ))) =
      ∫⁻ u in orderSimplex m, ENNReal.ofReal (h_int u) ∂(volume : Measure (Fin m → ℝ)) :=
    setLIntegral_congr_fun (measurableSet_orderSimplex m) fun u hu ↦ by rw [hh_eq u hu]
  have hh_integrable : IntegrableOn h_int (orderSimplex m) volume :=
    integrableOn_orderSimplex_of_bound hh_meas (C := 1) fun u hu ↦ by
      rw [Real.norm_of_nonneg (hh_nn u hu)]
      exact (sub_le_self _ (le_min (hu.2 ⟨0, hm⟩).1.le (cdf_nonneg μ _))).trans
        (hu.2 ⟨0, hm⟩).2.le
  rw [hl_congr, ← ofReal_integral_eq_lintegral_ofReal hh_integrable
    ((ae_restrict_iff' (measurableSet_orderSimplex m)).mpr (Filter.Eventually.of_forall hh_nn)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_orderSimplex m) hh_nn)]
  have hu0_int : IntegrableOn (fun u : Fin m → ℝ ↦ u ⟨0, hm⟩) (orderSimplex m) volume :=
    integrableOn_orderSimplex_of_bound (measurable_pi_apply _) (C := 1) fun u hu ↦ by
      rw [Real.norm_of_nonneg (hu.2 ⟨0, hm⟩).1.le]
      exact (hu.2 ⟨0, hm⟩).2.le
  have hmin_meas : Measurable (fun u : Fin m → ℝ ↦
      min (u ⟨0, hm⟩) (cdf μ (tailSimplexThreshold k lam (Q u)))) :=
    (measurable_pi_apply (⟨0, hm⟩ : Fin m)).min
      ((cdf μ).mono.measurable.comp ((measurable_tailSimplexThreshold k lam).comp hQ_meas))
  have hmin_int : IntegrableOn (fun u : Fin m → ℝ ↦
      min (u ⟨0, hm⟩) (cdf μ (tailSimplexThreshold k lam (Q u)))) (orderSimplex m) volume :=
    integrableOn_orderSimplex_of_bound hmin_meas (C := 1) fun u hu ↦ by
      rw [Real.norm_of_nonneg (le_min (hu.2 ⟨0, hm⟩).1.le (cdf_nonneg μ _))]
      exact (min_le_left _ _).trans (hu.2 ⟨0, hm⟩).2.le
  change (((m + 1).factorial : ℕ) : ℝ) *
      ∫ u in orderSimplex m,
        (u ⟨0, hm⟩ - min (u ⟨0, hm⟩) (cdf μ (tailSimplexThreshold k lam (Q u)))) = _
  rw [integral_sub hu0_int hmin_int, mul_sub,
    factorial_succ_mul_setIntegral_orderSimplex_first hm,
    exactQuantileContributionIntegral_apply, Nat.add_sub_cancel]
  simp only [dite_eq_left hm, k, Q]

/-! ### Section 3.4: Exact Finite-Sample CDF of Quantile Contribution -/

private lemma two_le_n_and_ceil_of_one_lt_mul {n : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hnp : 1 < (n : ℝ) * p) : 2 ≤ n ∧ 2 ≤ ⌈(n : ℝ) * p⌉₊ := by
  have hn_gt : (1 : ℝ) < (n : ℝ) := by
    have hle : (n : ℝ) * p ≤ (n : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hp.2.le (Nat.cast_nonneg n)
    linarith
  have hn2 : 2 ≤ n := by
    have hlt : 1 < n := by exact_mod_cast hn_gt
    omega
  exact ⟨hn2, Nat.lt_ceil.mpr (by simpa using hnp)⟩

private lemma ae_strictMono_withDensity_fullOrderStatisticPDF (n : ℕ) (f : ℝ → ℝ) :
    ∀ᵐ x ∂((Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
      (fun x ↦ ENNReal.ofReal (fullOrderStatisticPDF n f x))), StrictMono x := by
  rw [ae_iff]
  have hcompl : {x : Fin n → ℝ | ¬ StrictMono x} = {x : Fin n → ℝ | StrictMono x}ᶜ := rfl
  rw [withDensity_apply _ (hcompl ▸ measurableSet_setOf_strictMono.compl)]
  have h0 : ∀ x ∈ {x : Fin n → ℝ | ¬ StrictMono x},
      ENNReal.ofReal (fullOrderStatisticPDF n f x) = 0 := fun x hx ↦ by
    rw [fullOrderStatisticPDF_apply, ite_eq_right hx, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun (hcompl ▸ measurableSet_setOf_strictMono.compl)
    (fun x hx ↦ h0 x hx)]
  simp

private lemma measure_threshold_eq_zero {m : ℕ} (f : ℝ → ℝ) (k : ℕ) (lam : ℝ) :
    ((Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)).withDensity
      (fun x ↦ ENNReal.ofReal (fullOrderStatisticPDF (m + 1) f x)))
        {x : Fin (m + 1) → ℝ |
          x 0 = tailSimplexThreshold k lam (fun j ↦ x j.succ)} = 0 := by
  let ν₁ := Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)
  let ν₀ := Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)
  let E : Set (Fin (m + 1) → ℝ) :=
    {x | x 0 = tailSimplexThreshold k lam (fun j ↦ x j.succ)}
  have hE_meas : MeasurableSet E :=
    measurableSet_eq_fun (measurable_pi_apply 0)
      ((measurable_tailSimplexThreshold k lam).comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ))
  refine withDensity_absolutelyContinuous ν₁ _ ?_
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e ν₁ (volume.prod ν₀) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0
  rw [← hmp.symm.map_eq, Measure.map_apply e.symm.measurable hE_meas]
  let S : Set (ℝ × (Fin m → ℝ)) := {q | q.1 = tailSimplexThreshold k lam q.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun measurable_fst
      ((measurable_tailSimplexThreshold k lam).comp measurable_snd)
  have hpre : e.symm ⁻¹' E = S := by
    ext ⟨x₀, y⟩
    change e.symm (x₀, y) 0 =
        tailSimplexThreshold k lam (fun j ↦ e.symm (x₀, y) j.succ) ↔
      x₀ = tailSimplexThreshold k lam y
    have he : e.symm (x₀, y) = (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) x₀ y := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have h0 : e.symm (x₀, y) 0 = x₀ := by
      rw [he, (0 : Fin (m + 1)).insertNth_apply_same]
    have hs : (fun j : Fin m ↦ e.symm (x₀, y) j.succ) = y := by
      funext j
      rw [he, show j.succ = (0 : Fin (m + 1)).succAbove j by simp,
        (0 : Fin (m + 1)).insertNth_apply_succAbove]
    rw [h0, hs]
  rw [hpre, Measure.prod_apply_symm hS_meas]
  have hslice : ∀ y : Fin m → ℝ,
      (volume : Measure ℝ) ((fun x₀ : ℝ ↦ (x₀, y)) ⁻¹' S) = 0 := fun y ↦ by
    change (volume : Measure ℝ) {tailSimplexThreshold k lam y} = 0
    exact measure_singleton _
  simp [hslice]

/-- Exact finite-sample CDF of $\Lambda_n(p)$ in the same-sign regime: when $p \in (0, 1)$,
$n p > 1$, and either ($\lambda > 0$ with $\sum_{i=1}^n X_i > 0$ a.s.) or
($\lambda < 0$ with $\sum_{i=1}^n X_i < 0$ a.s.),
$\mathbb{P}(\Lambda_n(p) \le \lambda) = 1 - \mathrm{exactQuantileContributionIntegral}(\mu, n, p,
\lambda)$. -/
theorem exactQuantileContribution_cdf_same_sign {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {p lam : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hnp : 1 < (n : ℝ) * p)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hsign : (0 < lam ∧ ∀ᵐ ω ∂P, 0 < ∑ i, X i ω) ∨
      (lam < 0 ∧ ∀ᵐ ω ∂P, ∑ i, X i ω < 0)) :
    P.real {ω | quantileContribution p (fun i ↦ X i ω) ≤ lam} =
      1 - exactQuantileContributionIntegral μ n p lam := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨hn2, hk2⟩ := two_le_n_and_ceil_of_one_lt_mul hp hnp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have hX_meas : ∀ i : Fin (m + 1), AEMeasurable (X i) P := fun i ↦ (hlaw i).aemeasurable
  let sorted : Ω → Fin (m + 1) → ℝ := fun ω i ↦ orderStatistic i (fun j ↦ X j ω)
  have hsorted_aemeas : AEMeasurable sorted P :=
    (by fun_prop : Measurable fun z : Fin (m + 1) → ℝ ↦
      fun i ↦ orderStatistic i z).comp_aemeasurable (aemeasurable_pi_iff.mpr hX_meas)
  let ν := (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)).withDensity
    (fun x ↦ ENNReal.ofReal (fullOrderStatisticPDF (m + 1) f x))
  have hmap : P.map sorted = ν :=
    map_orderStatistics_iid_eq_withDensity hf_meas hf_nn hμ hindep hlaw
  let A : Set (Fin (m + 1) → ℝ) := {x | quantileContribution p x ≤ lam}
  have hA_meas : MeasurableSet A := measurable_quantileContribution p measurableSet_Iic
  let D : Set (Fin (m + 1) → ℝ) :=
    {x | tailSimplexThreshold ⌈((m + 1 : ℕ) : ℝ) * p⌉₊ lam (fun j ↦ x j.succ) ≤ x 0}
  have hpre : {ω | quantileContribution p (fun i ↦ X i ω) ≤ lam} = sorted ⁻¹' A := by
    ext ω
    exact (iff_of_eq (congrArg (· ≤ lam)
      (quantileContribution_comp_orderStatistic p (fun i ↦ X i ω)))).symm
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hsorted_aemeas hA_meas, hmap]
  have hae_mono : ∀ᵐ x ∂ν, StrictMono x :=
    ae_strictMono_withDensity_fullOrderStatisticPDF (m + 1) f
  have hae_sign : ∀ᵐ x ∂ν, (0 < lam ∧ 0 < ∑ i, x i) ∨ (lam < 0 ∧ ∑ i, x i < 0) := by
    rw [← hmap]
    rcases hsign with ⟨hpos, haeP⟩ | ⟨hneg, haeP⟩
    · have hmeas_pos : MeasurableSet {x : Fin (m + 1) → ℝ | 0 < ∑ i, x i} :=
        measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
      have hae_map : ∀ᵐ x ∂P.map sorted, 0 < ∑ i, x i :=
        (ae_map_iff hsorted_aemeas hmeas_pos).mpr
          (haeP.mono fun ω hω ↦ by simpa [sorted, sum_orderStatistic] using hω)
      exact hae_map.mono fun x hx ↦ Or.inl ⟨hpos, hx⟩
    · have hmeas_neg : MeasurableSet {x : Fin (m + 1) → ℝ | ∑ i, x i < 0} :=
        measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
      have hae_map : ∀ᵐ x ∂P.map sorted, ∑ i, x i < 0 :=
        (ae_map_iff hsorted_aemeas hmeas_neg).mpr
          (haeP.mono fun ω hω ↦ by simpa [sorted, sum_orderStatistic] using hω)
      exact hae_map.mono fun x hx ↦ Or.inr ⟨hneg, hx⟩
  have hAD : A =ᵐ[ν] D := by
    filter_upwards [hae_mono, hae_sign] with x hx_mono hx_sign
    exact quantileContribution_le_iff_same_sign hk2 hx_mono hx_sign
  rw [measureReal_congr hAD]
  exact withDensity_fullOrderStatisticPDF_threshold_ge hm hf_meas hf_nn hμ p lam

/-- Exact finite-sample CDF of $\Lambda_n(p)$ in the opposite-sign regime: when $p \in (0, 1)$,
$n p > 1$, and either ($\lambda > 0$ with $\sum_{i=1}^n X_i < 0$ a.s.) or
($\lambda < 0$ with $\sum_{i=1}^n X_i > 0$ a.s.),
$\mathbb{P}(\Lambda_n(p) \le \lambda) = \mathrm{exactQuantileContributionIntegral}(\mu, n, p,
\lambda)$. -/
theorem exactQuantileContribution_cdf_opp_sign {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {p lam : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hnp : 1 < (n : ℝ) * p)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hsign : (0 < lam ∧ ∀ᵐ ω ∂P, ∑ i, X i ω < 0) ∨
      (lam < 0 ∧ ∀ᵐ ω ∂P, 0 < ∑ i, X i ω)) :
    P.real {ω | quantileContribution p (fun i ↦ X i ω) ≤ lam} =
      exactQuantileContributionIntegral μ n p lam := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨hn2, hk2⟩ := two_le_n_and_ceil_of_one_lt_mul hp hnp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have hX_meas : ∀ i : Fin (m + 1), AEMeasurable (X i) P := fun i ↦ (hlaw i).aemeasurable
  let sorted : Ω → Fin (m + 1) → ℝ := fun ω i ↦ orderStatistic i (fun j ↦ X j ω)
  have hsorted_aemeas : AEMeasurable sorted P :=
    (by fun_prop : Measurable fun z : Fin (m + 1) → ℝ ↦
      fun i ↦ orderStatistic i z).comp_aemeasurable (aemeasurable_pi_iff.mpr hX_meas)
  let ν := (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)).withDensity
    (fun x ↦ ENNReal.ofReal (fullOrderStatisticPDF (m + 1) f x))
  have hmap : P.map sorted = ν :=
    map_orderStatistics_iid_eq_withDensity hf_meas hf_nn hμ hindep hlaw
  have _ : IsProbabilityMeasure ν := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff hsorted_aemeas).mpr inferInstance
  let k := ⌈((m + 1 : ℕ) : ℝ) * p⌉₊
  let A : Set (Fin (m + 1) → ℝ) := {x | quantileContribution p x ≤ lam}
  have hA_meas : MeasurableSet A := measurable_quantileContribution p measurableSet_Iic
  let D : Set (Fin (m + 1) → ℝ) :=
    {x | tailSimplexThreshold k lam (fun j ↦ x j.succ) ≤ x 0}
  have hD_meas : MeasurableSet D :=
    measurableSet_le ((measurable_tailSimplexThreshold k lam).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ)) (measurable_pi_apply 0)
  let D' : Set (Fin (m + 1) → ℝ) :=
    {x | x 0 ≤ tailSimplexThreshold k lam (fun j ↦ x j.succ)}
  have hpre : {ω | quantileContribution p (fun i ↦ X i ω) ≤ lam} = sorted ⁻¹' A := by
    ext ω
    exact (iff_of_eq (congrArg (· ≤ lam)
      (quantileContribution_comp_orderStatistic p (fun i ↦ X i ω)))).symm
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hsorted_aemeas hA_meas, hmap]
  have hae_mono : ∀ᵐ x ∂ν, StrictMono x :=
    ae_strictMono_withDensity_fullOrderStatisticPDF (m + 1) f
  have hae_sign : ∀ᵐ x ∂ν, (0 < lam ∧ ∑ i, x i < 0) ∨ (lam < 0 ∧ 0 < ∑ i, x i) := by
    rw [← hmap]
    rcases hsign with ⟨hpos, haeP⟩ | ⟨hneg, haeP⟩
    · have hmeas_neg : MeasurableSet {x : Fin (m + 1) → ℝ | ∑ i, x i < 0} :=
        measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
      have hae_map : ∀ᵐ x ∂P.map sorted, ∑ i, x i < 0 :=
        (ae_map_iff hsorted_aemeas hmeas_neg).mpr
          (haeP.mono fun ω hω ↦ by simpa [sorted, sum_orderStatistic] using hω)
      exact hae_map.mono fun x hx ↦ Or.inl ⟨hpos, hx⟩
    · have hmeas_pos : MeasurableSet {x : Fin (m + 1) → ℝ | 0 < ∑ i, x i} :=
        measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
      have hae_map : ∀ᵐ x ∂P.map sorted, 0 < ∑ i, x i :=
        (ae_map_iff hsorted_aemeas hmeas_pos).mpr
          (haeP.mono fun ω hω ↦ by simpa [sorted, sum_orderStatistic] using hω)
      exact hae_map.mono fun x hx ↦ Or.inr ⟨hneg, hx⟩
  have hAD' : A =ᵐ[ν] D' := by
    filter_upwards [hae_mono, hae_sign] with x hx_mono hx_sign
    exact quantileContribution_le_iff_opp_sign hk2 hx_mono hx_sign
  have hnull : ν {x : Fin (m + 1) → ℝ |
      x 0 = tailSimplexThreshold k lam (fun j ↦ x j.succ)} = 0 :=
    measure_threshold_eq_zero f k lam
  have hae_ne : ∀ᵐ x ∂ν, x 0 ≠ tailSimplexThreshold k lam (fun j ↦ x j.succ) := by
    rw [ae_iff]; simpa only [Classical.not_not] using hnull
  have hD'_compl : D' =ᵐ[ν] Dᶜ := by
    filter_upwards [hae_ne] with x hx_ne
    change (x 0 ≤ tailSimplexThreshold k lam (fun j ↦ x j.succ)) ↔
      ¬ (tailSimplexThreshold k lam (fun j ↦ x j.succ) ≤ x 0)
    exact ⟨fun hle hge ↦ hx_ne (le_antisymm hle hge), fun hnot ↦ (not_le.mp hnot).le⟩
  rw [measureReal_congr (hAD'.trans hD'_compl), probReal_compl_eq_one_sub hD_meas,
    withDensity_fullOrderStatisticPDF_threshold_ge hm hf_meas hf_nn hμ p lam]
  ring

/-- Unified signed-sum exact CDF of $\Lambda_n(p)$: whenever $\lambda \sum_{i=1}^n X_i$ has almost
surely constant strict sign, $\mathbb{P}(\Lambda_n(p) \le \lambda)$ equals
$1 - \mathrm{exactQuantileContributionIntegral}(\mu, n, p, \lambda)$ in the positive-product regime
and $\mathrm{exactQuantileContributionIntegral}(\mu, n, p, \lambda)$ in the negative-product regime.
-/
theorem exactQuantileContribution_cdf_signed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {p lam : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hnp : 1 < (n : ℝ) * p)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hsign : (∀ᵐ ω ∂P, 0 < lam * ∑ i, X i ω) ∨ (∀ᵐ ω ∂P, lam * ∑ i, X i ω < 0)) :
    P.real {ω | quantileContribution p (fun i ↦ X i ω) ≤ lam} =
      @ite ℝ (∀ᵐ ω ∂P, 0 < lam * ∑ i, X i ω) (Classical.propDecidable _)
        (1 - exactQuantileContributionIntegral μ n p lam)
        (exactQuantileContributionIntegral μ n p lam) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases hsign with hpos_prod | hneg_prod
  · have hlam : lam ≠ 0 := by
      obtain ⟨ω, hω⟩ := hpos_prod.exists
      intro h0; simp [h0] at hω
    rw [ite_eq_left hpos_prod]
    refine exactQuantileContribution_cdf_same_sign hp hnp hf_meas hf_nn hμ hindep hlaw ?_
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · exact Or.inr ⟨hneg, hpos_prod.mono fun ω hω ↦ by by_contra hge; nlinarith⟩
    · exact Or.inl ⟨hpos, hpos_prod.mono fun ω hω ↦ by by_contra hle; nlinarith⟩
  · have hlam : lam ≠ 0 := by
      obtain ⟨ω, hω⟩ := hneg_prod.exists
      intro h0; simp [h0] at hω
    have hnot_pos : ¬ (∀ᵐ ω ∂P, 0 < lam * ∑ i, X i ω) := fun hpos_prod ↦ by
      obtain ⟨ω, h1, h2⟩ := (hpos_prod.and hneg_prod).exists
      exact lt_asymm h1 h2
    rw [ite_eq_right hnot_pos]
    refine exactQuantileContribution_cdf_opp_sign hp hnp hf_meas hf_nn hμ hindep hlaw ?_
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · exact Or.inr ⟨hneg, hneg_prod.mono fun ω hω ↦ by by_contra hle; nlinarith⟩
    · exact Or.inl ⟨hpos, hneg_prod.mono fun ω hω ↦ by by_contra hge; nlinarith⟩

/-- Unconditional exact finite-sample CDF of $\Lambda_n(p)$ for nonnegative absolutely continuous
laws ($\mu$-almost surely $x \ge 0$, such as Pareto, exponential, gamma, or log-normal models): the
sample sum is automatically strictly positive almost surely. -/
theorem exactQuantileContribution_cdf_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {p lam : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hnp : 1 < (n : ℝ) * p) (hlam : lam ≠ 0)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hsupp : ∀ᵐ x ∂μ, 0 ≤ x)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    P.real {ω | quantileContribution p (fun i ↦ X i ω) ≤ lam} =
      if 0 < lam then 1 - exactQuantileContributionIntegral μ n p lam
      else exactQuantileContributionIntegral μ n p lam := by
  have hnoAtoms : NullSingletonClass μ := by rw [hμ]; infer_instance
  obtain ⟨hn2, _⟩ := two_le_n_and_ceil_of_one_lt_mul hp hnp
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hae_ne0 : ∀ᵐ x ∂μ, x ≠ 0 := ae_iff.mpr (by simp)
  have hae_pos_μ : ∀ᵐ x ∂μ, 0 < x :=
    (hsupp.and hae_ne0).mono fun x ⟨hx0, hxne⟩ ↦ lt_of_le_of_ne hx0 hxne.symm
  have hae_all_pos : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 < X i ω :=
    Filter.eventually_all.mpr fun i ↦
      (ae_map_iff (hlaw i).aemeasurable measurableSet_Ioi).mp ((hlaw i).map_eq ▸ hae_pos_μ)
  have hae_sum_pos : ∀ᵐ ω ∂P, 0 < ∑ i : Fin n, X i ω :=
    hae_all_pos.mono fun ω hω ↦ Finset.sum_pos (fun i _ ↦ hω i) Finset.univ_nonempty
  by_cases hpos : 0 < lam
  · rw [ite_eq_left hpos]
    exact exactQuantileContribution_cdf_same_sign hp hnp hf_meas hf_nn hμ hindep hlaw
      (Or.inl ⟨hpos, hae_sum_pos⟩)
  · rw [ite_eq_right hpos]
    have hneg : lam < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlam
    exact exactQuantileContribution_cdf_opp_sign hp hnp hf_meas hf_nn hμ hindep hlaw
      (Or.inr ⟨hneg, hae_sum_pos⟩)

/-- Unconditional exact finite-sample CDF of $\Lambda_n(p)$ for nonpositive absolutely continuous
laws ($\mu$-almost surely $x \le 0$): the sample sum is automatically strictly negative almost
surely. -/
theorem exactQuantileContribution_cdf_of_ae_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {p lam : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hnp : 1 < (n : ℝ) * p) (hlam : lam ≠ 0)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hsupp : ∀ᵐ x ∂μ, x ≤ 0)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    P.real {ω | quantileContribution p (fun i ↦ X i ω) ≤ lam} =
      if lam < 0 then 1 - exactQuantileContributionIntegral μ n p lam
      else exactQuantileContributionIntegral μ n p lam := by
  have hnoAtoms : NullSingletonClass μ := by rw [hμ]; infer_instance
  obtain ⟨hn2, _⟩ := two_le_n_and_ceil_of_one_lt_mul hp hnp
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hae_ne0 : ∀ᵐ x ∂μ, x ≠ 0 := ae_iff.mpr (by simp)
  have hae_neg_μ : ∀ᵐ x ∂μ, x < 0 :=
    (hsupp.and hae_ne0).mono fun x ⟨hx0, hxne⟩ ↦ lt_of_le_of_ne hx0 hxne
  have hae_all_neg : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω < 0 :=
    Filter.eventually_all.mpr fun i ↦
      (ae_map_iff (hlaw i).aemeasurable measurableSet_Iio).mp ((hlaw i).map_eq ▸ hae_neg_μ)
  have hae_sum_neg : ∀ᵐ ω ∂P, (∑ i : Fin n, X i ω) < 0 :=
    hae_all_neg.mono fun ω hω ↦ Finset.sum_neg (fun i _ ↦ hω i) Finset.univ_nonempty
  by_cases hneg : lam < 0
  · rw [ite_eq_left hneg]
    exact exactQuantileContribution_cdf_same_sign hp hnp hf_meas hf_nn hμ hindep hlaw
      (Or.inr ⟨hneg, hae_sum_neg⟩)
  · rw [ite_eq_right hneg]
    have hpos : 0 < lam := lt_of_le_of_ne (not_lt.mp hneg) hlam.symm
    exact exactQuantileContribution_cdf_opp_sign hp hnp hf_meas hf_nn hμ hindep hlaw
      (Or.inl ⟨hpos, hae_sum_neg⟩)

/-! ### Section 3.5: Counterexamples to the Unclamped and Unconditional Statements -/

private lemma map_sum_pi_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal m v).map (fun x : Fin n → ℝ ↦ ∑ i, x i) =
      gaussianReal ((n : ℝ) * m) ((n : ℝ≥0) * v) := by
  induction n with
  | zero =>
    simp [gaussianReal_zero_var]
  | succ n ih =>
    let μ := gaussianReal m v
    let ν_n := Measure.pi fun _ : Fin n ↦ μ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ μ) (μ.prod ν_n) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    let ψ_sum : ℝ × (Fin n → ℝ) → ℝ :=
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map id (fun y : Fin n → ℝ ↦ ∑ j, y j)
    have hm_add : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_fst.add measurable_snd
    have hm_prod : Measurable (Prod.map (id : ℝ → ℝ) (fun y : Fin n → ℝ ↦ ∑ j, y j)) :=
      measurable_id.prodMap (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    have hsum_comp : (fun x : Fin (n + 1) → ℝ ↦ ∑ i, x i) = ψ_sum ∘ e := by
      funext x
      rw [Fin.sum_univ_succAbove _ 0]
      rfl
    rw [hsum_comp, ← Measure.map_map (hm_add.comp hm_prod) e.measurable, hmp.map_eq,
      ← Measure.map_map hm_add hm_prod, ← Measure.map_prod_map _ _ measurable_id
        (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j), Measure.map_id, ih]
    change μ ∗ gaussianReal ((n : ℝ) * m) ((n : ℝ≥0) * v) = _
    rw [gaussianReal_conv_gaussianReal]
    congr 1 <;> push_cast <;> ring

/-- For every sample size $n \ge 1$, the sum of $n$ independent $\mathcal{N}(2, 1)$ random variables
is strictly negative with strictly positive probability. -/
theorem prob_sum_lt_zero_pos_gaussianReal {n : ℕ} (hn : 1 ≤ n) :
    0 < (Measure.pi fun _ : Fin n ↦ gaussianReal 2 1).real {x : Fin n → ℝ | ∑ i, x i < 0} := by
  have hmeas_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hpre : {x : Fin n → ℝ | ∑ i, x i < 0} = (fun x : Fin n → ℝ ↦ ∑ i, x i) ⁻¹' Iio 0 := rfl
  have hv : ((n : ℝ≥0) * 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
  have _ : NullSingletonClass (gaussianReal ((n : ℝ) * 2) ((n : ℝ≥0) * 1)) :=
    nullSingletonClass_gaussianReal hv
  rw [hpre, ← map_measureReal_apply hmeas_sum measurableSet_Iio,
    map_sum_pi_gaussianReal 2 1 n, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
  exact cdf_gaussianReal_pos ((n : ℝ) * 2) hv 0

/-- Even though $\mathcal{N}(2, 1)$ has positive expectation $2 > 0$ and an everywhere positive
Lebesgue density, there is no deterministic sample size $N_0$ above which $\sum_{i=1}^n X_i > 0$
holds almost surely: for every $N_0 \in \mathbb{N}$, there exists $n \ge \max(N_0, 1)$ with
$\mathbb{P}(\sum_{i=1}^n X_i < 0) > 0$. -/
theorem exists_prob_sum_lt_zero_gaussianReal :
    ∫ x, x ∂gaussianReal 2 1 = 2 ∧
      (∀ x, 0 < gaussianPDFReal 2 1 x) ∧
      gaussianReal 2 1 = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 2 1 x)) ∧
      ∀ N₀ : ℕ, ∃ n ≥ max N₀ 1,
        0 < (Measure.pi fun _ : Fin n ↦ gaussianReal 2 1).real
          {x : Fin n → ℝ | ∑ i, x i < 0} := by
  refine ⟨integral_id_gaussianReal, fun x ↦ gaussianPDFReal_pos 2 1 x one_ne_zero, ?_, fun N₀ ↦ ?_⟩
  · rw [gaussianReal_of_var_ne_zero 2 one_ne_zero, gaussianPDF_def]
  · refine ⟨max N₀ 1, le_rfl, prob_sum_lt_zero_pos_gaussianReal (le_max_right N₀ 1)⟩

private lemma tailSimplexThreshold_nonneg_of_sum_nonneg {r : ℕ} (hr : 1 ≤ r)
    {y : Fin (2 * r) → ℝ} (hy : Monotone y) (hsum : 0 ≤ ∑ j : Fin (2 * r), y j) :
    0 ≤ tailSimplexThreshold (r + 1) (1 / 4) y := by
  let U_idx := Finset.univ.filter (fun j : Fin (2 * r) ↦ r + 1 ≤ (j : ℕ) + 2)
  let L_idx := Finset.univ.filter (fun j : Fin (2 * r) ↦ (j : ℕ) + 2 < r + 1)
  let B := ∑ j ∈ U_idx, y j
  let A := ∑ j ∈ L_idx, y j
  have hAB : A + B = ∑ j : Fin (2 * r), y j := by
    dsimp [A, B, L_idx, U_idx]
    have hnot : Finset.univ.filter (fun j : Fin (2 * r) ↦ (j : ℕ) + 2 < r + 1) =
        Finset.univ.filter (fun j : Fin (2 * r) ↦ ¬ (r + 1 ≤ (j : ℕ) + 2)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [add_comm, hnot, Finset.sum_filter_add_sum_filter_not]
  let c := y ⟨r - 1, by omega⟩
  have hA_le : A ≤ (L_idx.card : ℝ) * c := by
    calc A = ∑ j ∈ L_idx, y j := rfl
      _ ≤ ∑ _ ∈ L_idx, c := Finset.sum_le_sum fun j hj ↦ by
          have hj_lt : (j : ℕ) + 2 < r + 1 := (Finset.mem_filter.mp hj).2
          exact hy (Fin.le_def.mpr (by dsimp; omega))
      _ = (L_idx.card : ℝ) * c := by simp
  have hB_ge : (U_idx.card : ℝ) * c ≤ B := by
    calc (U_idx.card : ℝ) * c = ∑ _ ∈ U_idx, c := by simp
      _ ≤ ∑ j ∈ U_idx, y j := Finset.sum_le_sum fun j hj ↦ by
          have hj_ge : r + 1 ≤ (j : ℕ) + 2 := (Finset.mem_filter.mp hj).2
          exact hy (Fin.le_def.mpr (by dsimp; omega))
      _ = B := rfl
  have hcard_le : L_idx.card ≤ U_idx.card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin (2 * r) ↦
      ⟨min ((j : ℕ) + r) (2 * r - 1), by omega⟩) ?_ ?_
    · intro j hj
      have hj_lt : (j : ℕ) + 2 < r + 1 := (Finset.mem_filter.mp hj).2
      have hmin : min ((j : ℕ) + r) (2 * r - 1) = (j : ℕ) + r := min_eq_left (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp; rw [hmin]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : (j₁ : ℕ) + 2 < r + 1 := (Finset.mem_filter.mp hj₁).2
      have h2 : (j₂ : ℕ) + 2 < r + 1 := (Finset.mem_filter.mp hj₂).2
      have hv := congrArg Fin.val heq
      simp only [min_eq_left (by omega : (j₁ : ℕ) + r ≤ 2 * r - 1),
        min_eq_left (by omega : (j₂ : ℕ) + r ≤ 2 * r - 1)] at hv
      exact Fin.ext (by omega)
  have hU_pos : 0 < (U_idx.card : ℝ) := by
    have hmem : (⟨r - 1, by omega⟩ : Fin (2 * r)) ∈ U_idx := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp; omega
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  let s : ℝ := L_idx.card
  let t : ℝ := U_idx.card
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hst : s ≤ t := by dsimp [s, t]; exact_mod_cast hcard_le
  have htAsB : t * A ≤ s * B :=
    calc t * A ≤ t * (s * c) := mul_le_mul_of_nonneg_left hA_le hU_pos.le
      _ = s * (t * c) := by ring
      _ ≤ s * B := mul_le_mul_of_nonneg_left hB_ge hs0
  have hB0 : 0 ≤ B := by
    by_contra hB_neg
    have h1 : (s + t) * B < 0 := mul_neg_of_pos_of_neg (by linarith) (lt_of_not_ge hB_neg)
    have h2 : 0 ≤ t * (A + B) := mul_nonneg hU_pos.le (hAB ▸ hsum)
    linarith
  have h3BA : 0 ≤ 3 * B - A := by
    by_contra hneg
    nlinarith
  rw [tailSimplexThreshold_apply]
  have hcoef : (1 - (1 / 4 : ℝ)) / (1 / 4) = 3 := by norm_num
  rw [hcoef]
  exact h3BA

/-- On $\mu = \mathcal{N}(2, 1)$ with $p = 1/2$ and $\lambda = 1/4$ (where $\lambda \mathbb{E}[X] =
1/2 > 0$ and $\mu$ has an everywhere positive Lebesgue density), the unclamped right-hand side
$1 - \mathrm{unclampedProp31Integral}(\mu, n, 1/2, 1/4)$ is strictly negative for arbitrarily large
$n$, violating the cumulative-probability lower bound $0 \le \mathbb{P}(\Lambda_n(p) \le \lambda)$.
-/
theorem exists_unclamped_prop31_lt_zero_gaussianReal :
    let μ := gaussianReal 2 1
    (1 / 4 : ℝ) * (∫ x, x ∂μ) > 0 ∧
      ∀ N₀ : ℕ, ∃ n ≥ N₀,
        1 - unclampedProp31Integral μ n (1 / 2) (1 / 4) < 0 := by
  let μ := gaussianReal 2 1
  refine ⟨by simp [integral_id_gaussianReal], fun N₀ ↦ ?_⟩
  let c₀ : ℝ := (1 / 2) * cdf μ 0
  have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) (cdf_gaussianReal_pos 2 one_ne_zero 0)
  let r : ℕ := max N₀ (⌊1 / c₀⌋₊ + 1) + 1
  have hr1 : 1 ≤ r := by omega
  let n : ℕ := 2 * r + 1
  refine ⟨n, by omega, ?_⟩
  have hceil : ⌈(n : ℝ) * (1 / 2)⌉₊ = r + 1 := by
    apply le_antisymm
    · refine Nat.ceil_le.mpr ?_
      dsimp [n]; push_cast; linarith
    · refine Nat.lt_ceil.mpr ?_
      dsimp [n]; push_cast; linarith
  have hn_sub : n - 1 = 2 * r := by omega
  let g : (Fin (2 * r) → ℝ) → ℝ := fun y ↦ cdf μ (tailSimplexThreshold (r + 1) (1 / 4) y)
  have hg_meas : Measurable g :=
    (cdf μ).mono.measurable.comp (measurable_tailSimplexThreshold (r + 1) (1 / 4))
  have hbridge : unclampedProp31Integral μ n (1 / 2) (1 / 4) =
      (n : ℝ) * ∫ z, g (fun j ↦ orderStatistic j z) ∂Measure.pi (fun _ : Fin (2 * r) ↦ μ) := by
    rw [unclampedProp31Integral_apply, hceil, hn_sub,
      show n.factorial = n * (2 * r).factorial from Nat.factorial_succ (2 * r),
      Nat.cast_mul, mul_assoc, factorial_mul_setIntegral_orderSimplex_quantile hg_meas]
  let π_μ := Measure.pi fun _ : Fin (2 * r) ↦ μ
  let E_pos : Set (Fin (2 * r) → ℝ) := {z | 0 ≤ ∑ j, z j}
  have hE_meas : MeasurableSet E_pos :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  have hg_int : Integrable (fun z : Fin (2 * r) → ℝ ↦ g (fun j ↦ orderStatistic j z)) π_μ := by
    have hS_meas : Measurable (fun z : Fin (2 * r) → ℝ ↦ fun j ↦ orderStatistic j z) := by
      fun_prop
    exact Integrable.of_bound (hg_meas.comp hS_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg μ _)]
        exact cdf_le_one μ _)
  have hint_ge : c₀ ≤ ∫ z, g (fun j ↦ orderStatistic j z) ∂π_μ := by
    have h1 : ∫ z in E_pos, cdf μ 0 ∂π_μ ≤
        ∫ z in E_pos, g (fun j ↦ orderStatistic j z) ∂π_μ := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top π_μ E_pos))
        hg_int.integrableOn hE_meas fun z hz ↦ ?_
      have hmono_y : Monotone (fun j ↦ orderStatistic j z) := by
        simp_rw [orderStatistic_def]
        exact Tuple.monotone_sort z
      have hsum_y : 0 ≤ ∑ j : Fin (2 * r), orderStatistic j z := by
        rwa [sum_orderStatistic]
      exact monotone_cdf μ (tailSimplexThreshold_nonneg_of_sum_nonneg hr1 hmono_y hsum_y)
    have h2 : ∫ z in E_pos, g (fun j ↦ orderStatistic j z) ∂π_μ ≤
        ∫ z, g (fun j ↦ orderStatistic j z) ∂π_μ :=
      setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun _ ↦ cdf_nonneg μ _)
    rw [setIntegral_const, smul_eq_mul] at h1
    have hprob_ge : (1 / 2 : ℝ) ≤ π_μ.real E_pos := by
      have hsum_meas : Measurable (fun z : Fin (2 * r) → ℝ ↦ ∑ j, z j) :=
        Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      have hpre : E_pos = (fun z : Fin (2 * r) → ℝ ↦ ∑ j, z j) ⁻¹' Ici 0 := rfl
      rw [hpre, ← map_measureReal_apply hsum_meas measurableSet_Ici]
      dsimp [π_μ, μ]
      rw [map_sum_pi_gaussianReal 2 1 (2 * r)]
      let M : ℝ := ((2 * r : ℕ) : ℝ) * 2
      let V : ℝ≥0 := ((2 * r : ℕ) : ℝ≥0) * 1
      have hV : V ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
      have hsub : Ioi M ⊆ Ici (0 : ℝ) := fun t ht ↦ le_of_lt (lt_of_le_of_lt (by positivity) ht)
      calc (1 / 2 : ℝ) = 1 - cdf (gaussianReal M V) M := by
            rw [cdf_gaussianReal_self M hV]; norm_num
        _ = (gaussianReal M V).real (Ioi M) := (Measure.measureReal_Ioi_eq_one_sub_cdf _ M).symm
        _ ≤ (gaussianReal M V).real (Ici 0) := measureReal_mono hsub
    have hc_nn : 0 ≤ cdf μ 0 := cdf_nonneg μ 0
    calc c₀ = (1 / 2) * cdf μ 0 := rfl
      _ ≤ π_μ.real E_pos * cdf μ 0 := mul_le_mul_of_nonneg_right hprob_ge hc_nn
      _ ≤ ∫ z, g (fun j ↦ orderStatistic j z) ∂π_μ := h1.trans h2
  have hn_gt : 1 / c₀ < (n : ℝ) := by
    have hfl : 1 / c₀ < ((⌊1 / c₀⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (1 / c₀)
    have hr_ge : ⌊1 / c₀⌋₊ + 1 ≤ r := le_trans (le_max_right _ _) (Nat.le_add_right _ 1)
    have hn_ge : (⌊1 / c₀⌋₊ + 1 : ℕ) ≤ n := by omega
    exact hfl.trans_le (by exact_mod_cast hn_ge)
  have hprod_gt : 1 < unclampedProp31Integral μ n (1 / 2) (1 / 4) := by
    rw [hbridge]
    calc (1 : ℝ) = (1 / c₀) * c₀ := by field_simp [hc₀_pos.ne']
      _ < (n : ℝ) * c₀ := mul_lt_mul_of_pos_right hn_gt hc₀_pos
      _ ≤ (n : ℝ) * ∫ z, g (fun j ↦ orderStatistic j z) ∂π_μ :=
          mul_le_mul_of_nonneg_left hint_ge (Nat.cast_nonneg n)
  linarith

private lemma tailSimplexThreshold_nonneg_of_sum_nonpos {r : ℕ} (hr : 2 ≤ r)
    {y : Fin (4 * r) → ℝ} (hy : Monotone y) (hsum : ∑ j : Fin (4 * r), y j ≤ 0) :
    0 ≤ tailSimplexThreshold (3 * r + 1) (1 / 2) y := by
  let U_idx := Finset.univ.filter (fun j : Fin (4 * r) ↦ 3 * r + 1 ≤ (j : ℕ) + 2)
  let L_idx := Finset.univ.filter (fun j : Fin (4 * r) ↦ (j : ℕ) + 2 < 3 * r + 1)
  let B := ∑ j ∈ U_idx, y j
  let A := ∑ j ∈ L_idx, y j
  have hAB : A + B = ∑ j : Fin (4 * r), y j := by
    dsimp [A, B, L_idx, U_idx]
    have hnot : Finset.univ.filter (fun j : Fin (4 * r) ↦ (j : ℕ) + 2 < 3 * r + 1) =
        Finset.univ.filter (fun j : Fin (4 * r) ↦ ¬ (3 * r + 1 ≤ (j : ℕ) + 2)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [add_comm, hnot, Finset.sum_filter_add_sum_filter_not]
  let c := y ⟨3 * r - 1, by omega⟩
  have hA_le : A ≤ (L_idx.card : ℝ) * c := by
    calc A = ∑ j ∈ L_idx, y j := rfl
      _ ≤ ∑ _ ∈ L_idx, c := Finset.sum_le_sum fun j hj ↦ by
          have hj_lt : (j : ℕ) + 2 < 3 * r + 1 := (Finset.mem_filter.mp hj).2
          exact hy (Fin.le_def.mpr (by dsimp; omega))
      _ = (L_idx.card : ℝ) * c := by simp
  have hB_ge : (U_idx.card : ℝ) * c ≤ B := by
    calc (U_idx.card : ℝ) * c = ∑ _ ∈ U_idx, c := by simp
      _ ≤ ∑ j ∈ U_idx, y j := Finset.sum_le_sum fun j hj ↦ by
          have hj_ge : 3 * r + 1 ≤ (j : ℕ) + 2 := (Finset.mem_filter.mp hj).2
          exact hy (Fin.le_def.mpr (by dsimp; omega))
      _ = B := rfl
  have hcard_le : U_idx.card ≤ L_idx.card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin (4 * r) ↦
      ⟨(j : ℕ) - (3 * r - 1), by omega⟩) ?_ ?_
    · intro j hj
      have hj_ge : 3 * r + 1 ≤ (j : ℕ) + 2 := (Finset.mem_filter.mp hj).2
      have hj_lt : (j : ℕ) < 4 * r := j.isLt
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : 3 * r + 1 ≤ (j₁ : ℕ) + 2 := (Finset.mem_filter.mp hj₁).2
      have h2 : 3 * r + 1 ≤ (j₂ : ℕ) + 2 := (Finset.mem_filter.mp hj₂).2
      have hv : (j₁ : ℕ) - (3 * r - 1) = (j₂ : ℕ) - (3 * r - 1) := congrArg Fin.val heq
      exact Fin.ext (by omega)
  have hU_pos : 0 < (U_idx.card : ℝ) := by
    have hmem : (⟨3 * r - 1, by omega⟩ : Fin (4 * r)) ∈ U_idx := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp; omega
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  let s : ℝ := L_idx.card
  let t : ℝ := U_idx.card
  have hts : t ≤ s := by dsimp [s, t]; exact_mod_cast hcard_le
  have hs0 : 0 ≤ s := hU_pos.le.trans hts
  have htAsB : t * A ≤ s * B :=
    calc t * A ≤ t * (s * c) := mul_le_mul_of_nonneg_left hA_le hU_pos.le
      _ = s * (t * c) := by ring
      _ ≤ s * B := mul_le_mul_of_nonneg_left hB_ge hs0
  have hst_pos : 0 < s + t := by linarith
  have hprod_nn : 0 ≤ (s + t) * (B - A) := by
    have hid : (s + t) * (B - A) = (s - t) * (-(A + B)) + 2 * (s * B - t * A) := by ring
    rw [hid]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hts) (neg_nonneg.mpr (hAB ▸ hsum)))
      (mul_nonneg zero_le_two (sub_nonneg.mpr htAsB))
  have hBA : 0 ≤ B - A := by
    by_contra hlt
    have hneg : (s + t) * (B - A) < 0 := mul_neg_of_pos_of_neg hst_pos (lt_of_not_ge hlt)
    linarith
  rw [tailSimplexThreshold_apply]
  have hcoef : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
  rw [hcoef, one_mul]
  exact hBA

/-- On $\mu = \mathcal{N}(-2, 1)$ with $p = 3/4$ and $\lambda = 1/2$ (where $\lambda \mathbb{E}[X] =
-1 < 0$ and $\mu$ has an everywhere positive Lebesgue density), the unclamped right-hand side
$\mathrm{unclampedProp31Integral}(\mu, n, 3/4, 1/2)$ strictly exceeds $1$ for arbitrarily large $n$,
violating the cumulative-probability upper bound $\mathbb{P}(\Lambda_n(p) \le \lambda) \le 1$. -/
theorem exists_unclamped_prop31_gt_one_gaussianReal :
    let μ := gaussianReal (-2) 1
    (1 / 2 : ℝ) * (∫ x, x ∂μ) < 0 ∧
      ∀ N₀ : ℕ, ∃ n ≥ N₀,
        1 < unclampedProp31Integral μ n (3 / 4) (1 / 2) := by
  let μ := gaussianReal (-2) 1
  refine ⟨by simp [integral_id_gaussianReal], fun N₀ ↦ ?_⟩
  let c₁ : ℝ := (1 / 2) * cdf μ 0
  have hc₁_pos : 0 < c₁ := mul_pos (by norm_num) (cdf_gaussianReal_pos (-2) one_ne_zero 0)
  let r : ℕ := max N₀ (⌊1 / c₁⌋₊ + 1) + 2
  have hr2 : 2 ≤ r := by omega
  let n : ℕ := 4 * r + 1
  refine ⟨n, by omega, ?_⟩
  have hceil : ⌈(n : ℝ) * (3 / 4)⌉₊ = 3 * r + 1 := by
    apply le_antisymm
    · refine Nat.ceil_le.mpr ?_
      dsimp [n]; push_cast; linarith
    · refine Nat.lt_ceil.mpr ?_
      dsimp [n]; push_cast; linarith
  have hn_sub : n - 1 = 4 * r := by omega
  let g : (Fin (4 * r) → ℝ) → ℝ := fun y ↦ cdf μ (tailSimplexThreshold (3 * r + 1) (1 / 2) y)
  have hg_meas : Measurable g :=
    (cdf μ).mono.measurable.comp (measurable_tailSimplexThreshold (3 * r + 1) (1 / 2))
  have hbridge : unclampedProp31Integral μ n (3 / 4) (1 / 2) =
      (n : ℝ) * ∫ z, g (fun j ↦ orderStatistic j z) ∂Measure.pi (fun _ : Fin (4 * r) ↦ μ) := by
    rw [unclampedProp31Integral_apply, hceil, hn_sub,
      show n.factorial = n * (4 * r).factorial from Nat.factorial_succ (4 * r),
      Nat.cast_mul, mul_assoc, factorial_mul_setIntegral_orderSimplex_quantile hg_meas]
  let π_μ := Measure.pi fun _ : Fin (4 * r) ↦ μ
  let E_neg : Set (Fin (4 * r) → ℝ) := {z | ∑ j, z j ≤ 0}
  have hE_meas : MeasurableSet E_neg :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) measurable_const
  have hg_int : Integrable (fun z : Fin (4 * r) → ℝ ↦ g (fun j ↦ orderStatistic j z)) π_μ := by
    have hS_meas : Measurable (fun z : Fin (4 * r) → ℝ ↦ fun j ↦ orderStatistic j z) := by
      fun_prop
    exact Integrable.of_bound (hg_meas.comp hS_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg μ _)]
        exact cdf_le_one μ _)
  have hint_ge : c₁ ≤ ∫ z, g (fun j ↦ orderStatistic j z) ∂π_μ := by
    have h1 : ∫ z in E_neg, cdf μ 0 ∂π_μ ≤
        ∫ z in E_neg, g (fun j ↦ orderStatistic j z) ∂π_μ := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top π_μ E_neg))
        hg_int.integrableOn hE_meas fun z hz ↦ ?_
      have hmono_y : Monotone (fun j ↦ orderStatistic j z) := by
        simp_rw [orderStatistic_def]
        exact Tuple.monotone_sort z
      have hsum_y : ∑ j : Fin (4 * r), orderStatistic j z ≤ 0 := by
        rwa [sum_orderStatistic]
      exact monotone_cdf μ (tailSimplexThreshold_nonneg_of_sum_nonpos hr2 hmono_y hsum_y)
    have h2 : ∫ z in E_neg, g (fun j ↦ orderStatistic j z) ∂π_μ ≤
        ∫ z, g (fun j ↦ orderStatistic j z) ∂π_μ :=
      setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun _ ↦ cdf_nonneg μ _)
    rw [setIntegral_const, smul_eq_mul] at h1
    have hprob_ge : (1 / 2 : ℝ) ≤ π_μ.real E_neg := by
      have hsum_meas : Measurable (fun z : Fin (4 * r) → ℝ ↦ ∑ j, z j) :=
        Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
      have hpre : E_neg = (fun z : Fin (4 * r) → ℝ ↦ ∑ j, z j) ⁻¹' Iic 0 := rfl
      rw [hpre, ← map_measureReal_apply hsum_meas measurableSet_Iic]
      dsimp [π_μ, μ]
      rw [map_sum_pi_gaussianReal (-2) 1 (4 * r)]
      let M : ℝ := ((4 * r : ℕ) : ℝ) * (-2)
      let V : ℝ≥0 := ((4 * r : ℕ) : ℝ≥0) * 1
      have hV : V ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
      have hM_le : M ≤ 0 := by dsimp [M]; nlinarith
      have hsub : Iic M ⊆ Iic (0 : ℝ) := Iic_subset_Iic.mpr hM_le
      calc (1 / 2 : ℝ) = cdf (gaussianReal M V) M := (cdf_gaussianReal_self M hV).symm
        _ = (gaussianReal M V).real (Iic M) := cdf_eq_real _ _
        _ ≤ (gaussianReal M V).real (Iic 0) := measureReal_mono hsub
    have hc_nn : 0 ≤ cdf μ 0 := cdf_nonneg μ 0
    calc c₁ = (1 / 2) * cdf μ 0 := rfl
      _ ≤ π_μ.real E_neg * cdf μ 0 := mul_le_mul_of_nonneg_right hprob_ge hc_nn
      _ ≤ ∫ z, g (fun j ↦ orderStatistic j z) ∂π_μ := h1.trans h2
  have hn_gt : 1 / c₁ < (n : ℝ) := by
    have hfl : 1 / c₁ < ((⌊1 / c₁⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (1 / c₁)
    have hr_ge : ⌊1 / c₁⌋₊ + 1 ≤ r := le_trans (le_max_right _ _) (Nat.le_add_right _ 2)
    have hn_ge : (⌊1 / c₁⌋₊ + 1 : ℕ) ≤ n := by omega
    exact hfl.trans_le (by exact_mod_cast hn_ge)
  rw [hbridge]
  calc (1 : ℝ) = (1 / c₁) * c₁ := by field_simp [hc₁_pos.ne']
    _ < (n : ℝ) * c₁ := mul_lt_mul_of_pos_right hn_gt hc₁_pos
    _ ≤ (n : ℝ) * ∫ z, g (fun j ↦ orderStatistic j z) ∂π_μ :=
        mul_le_mul_of_nonneg_left hint_ge (Nat.cast_nonneg n)

/-- When $\lceil n p \rceil = 1$ ($n = 2$, $p = 1/3$, $\lambda = 3/4$), the strictly increasing
positive-sum sample $x = (1, 2)$ satisfies $\Lambda_2(1/3) = 1 > 3/4$, yet
$x_0 = 1 \ge \mathrm{tailSimplexThreshold}(1, 3/4, (x_1)) = 2/3$ (and also
$x_0 \ge \frac{1-\lambda}{\lambda}(x_0 + x_1) = 1$), demonstrating that the condition $n p > 1$ is
necessary to isolate $X_{(1)}^n$ in the sublevel equivalence. -/
theorem exists_ceil_one_breaks_eq_3_3 :
    ⌈(2 : ℝ) * (1 / 3)⌉₊ = 1 ∧
      ∃ x : Fin 2 → ℝ,
        StrictMono x ∧
        0 < ∑ i, x i ∧
        quantileContribution (1 / 3) x = 1 ∧
        ¬ quantileContribution (1 / 3) x ≤ 3 / 4 ∧
        tailSimplexThreshold 1 (3 / 4) ![x 1] ≤ x 0 ∧
        ((1 - (3 / 4 : ℝ)) / (3 / 4)) * (∑ i, x i) ≤ x 0 := by
  have hceil : ⌈(2 : ℝ) * (1 / 3)⌉₊ = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.lt_ceil.mpr (by norm_num))
  have hqc : quantileContribution (1 / 3) ![(1 : ℝ), 2] = 1 := by
    have hceil' : ⌈((2 : ℕ) : ℝ) * (1 / 3)⌉₊ = 1 := by simpa using hceil
    have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ 1 ≤ (k : ℕ) + 1) = Finset.univ := by
      ext k; simp
    have hsum : (∑ i : Fin 2, (![(1 : ℝ), 2] : Fin 2 → ℝ) i) = 3 := by
      rw [Fin.sum_univ_two]; norm_num
    rw [quantileContribution_apply, orderStatTailSum_apply, hceil', hfilt, sum_orderStatistic,
      hsum]
    norm_num
  refine ⟨hceil, ![(1 : ℝ), 2], ?_, ?_, hqc, by rw [hqc]; norm_num, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rw [Fin.sum_univ_two]; norm_num
  · rw [tailSimplexThreshold_apply]
    have hf1 : (Finset.univ.filter fun j : Fin 1 ↦ 1 ≤ (j : ℕ) + 2) = Finset.univ := by
      ext j; simp
    have hf2 : (Finset.univ.filter fun j : Fin 1 ↦ (j : ℕ) + 2 < 1) = ∅ := by
      ext j; simp
    rw [hf1, hf2, Fin.sum_univ_one, Finset.sum_empty]
    norm_num
  · rw [Fin.sum_univ_two]; norm_num

end Papers.arxiv_2511_04784
