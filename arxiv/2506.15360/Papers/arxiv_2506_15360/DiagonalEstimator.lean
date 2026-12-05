module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, "Stochastic
   Diagonal Estimation Based on Matrix Quadratic Form Oracles", arXiv:2506.15360,
   https://arxiv.org/abs/2506.15360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15360.QuadraticVariance
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Diagonal Estimators and Sample Complexity Bounds

Formalization of Section 2 and Section 3.2 of Ye and Chang (`arXiv:2506.15360`):
- **Algorithm 1 (`\label{alg:SA}`, Eq. `\eqref{eq:g}`)**: `algSAEstimator`, the $N$-sample
  quadratic-form-oracle estimator
  $$g_p = \frac{1}{2N} \sum_{j=1}^N (u^{(j)})^\top A u^{(j)} \cdot \big((u^{(j)}_p)^2 - 1\big),$$
  together with unbiasedness (`integral_algSAEstimator`) and exact second moment of the centered
  error (`integral_algSAEstimator_sub_sq`).
- **Theorem `\label{thm:main}` (`thm_main_elementwise_sample_complexity`)**: Element-wise sample
  complexity $N \ge V / (4\delta\varepsilon^2)$ via Chebyshev's inequality.
- **Theorem `\label{thm:main1}` (`thm_main1_normwise_sample_complexity_sharp` and
  `thm_main1_normwise_sample_complexity`)**: Norm-wise sample complexity via Markov's inequality,
  both with the sharpened `(2d + 16)` trace coefficient from repaired `\label{eq:main1}` and with
  the paper's `(4d + 16)` numerator in Eq. `\eqref{eq:N1}`.
- **Algorithm 2 & Theorem `\label{thm:main2}`
  (`thm_main2_high_prob_sample_complexity`)**: Coordinatewise median-of-means estimator
  `algSA1Estimator` achieving high-probability element-wise accuracy $1 - \delta$ with
  $N' \ge V / \varepsilon^2$ and $T \ge 8 \log(1/\delta)$ via Hoeffding's inequality.

## Main declarations
- `Papers.arxiv_2506_15360.algSAEstimator`
- `Papers.arxiv_2506_15360.medianReal`
- `Papers.arxiv_2506_15360.algSA1Estimator`
- `Papers.arxiv_2506_15360.integral_algSAEstimator`
- `Papers.arxiv_2506_15360.integral_algSAEstimator_sub_sq`
- `Papers.arxiv_2506_15360.thm_main_elementwise_sample_complexity`
- `Papers.arxiv_2506_15360.thm_main1_normwise_sample_complexity_sharp`
- `Papers.arxiv_2506_15360.thm_main1_normwise_sample_complexity`
- `Papers.arxiv_2506_15360.thm_main2_high_prob_sample_complexity`
-/

public section

namespace Papers.arxiv_2506_15360

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix

/-! ### 1. Algorithm 1 and Algorithm 2 -/

/-- The $p$-th coordinate of the stochastic diagonal estimator in Algorithm 1 (`\label{alg:SA}`,
Eq. `\eqref{eq:g}`):
$$g_p = \frac{1}{2N} \sum_{j=1}^N (u^{(j)})^\top A u^{(j)} \cdot \big((u^{(j)}_p)^2 - 1\big).$$ -/
noncomputable def algSAEstimator {N d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin N → Fin d → ℝ) (p : Fin d) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ j : Fin N, quadForm A (u j) * (u j p ^ 2 - 1)

theorem algSAEstimator_def {N d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin N → Fin d → ℝ) (p : Fin d) :
    algSAEstimator A u p =
      (1 / (2 * (N : ℝ))) * ∑ j : Fin N, quadForm A (u j) * (u j p ^ 2 - 1) := by
  rw [algSAEstimator]

/-- Real-valued median of a finite tuple `x : Fin T → ℝ`, defined as the average of the two
middle order statistics at indices `(T - 1) / 2` and `T / 2` (which coincide when `T` is odd). -/
noncomputable def medianReal {T : ℕ} (x : Fin T → ℝ) : ℝ :=
  if hT : 0 < T then
    (x (Tuple.sort x
        ⟨(T - 1) / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hT Nat.zero_lt_one)⟩) +
      x (Tuple.sort x ⟨T / 2, Nat.div_lt_self hT (by decide)⟩)) / 2
  else 0

theorem medianReal_def {T : ℕ} (x : Fin T → ℝ) :
    medianReal x =
      if hT : 0 < T then
        (x (Tuple.sort x ⟨(T - 1) / 2,
            Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hT Nat.zero_lt_one)⟩) +
          x (Tuple.sort x ⟨T / 2, Nat.div_lt_self hT (by decide)⟩)) / 2
      else 0 := by
  rw [medianReal]

/-- The $p$-th coordinate of the high-probability median-of-means estimator in Algorithm 2,
taking the coordinatewise median across $T$ independent runs of Algorithm 1
each using $N'$ quadratic-form samples. -/
noncomputable def algSA1Estimator {T N' d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin T → Fin N' → Fin d → ℝ) (p : Fin d) : ℝ :=
  medianReal (fun t : Fin T ↦ algSAEstimator A (u t) p)

theorem algSA1Estimator_def {T N' d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin T → Fin N' → Fin d → ℝ) (p : Fin d) :
    algSA1Estimator A u p = medianReal (fun t : Fin T ↦ algSAEstimator A (u t) p) := by
  rw [algSA1Estimator]

/-! ### 2. Private Helpers for Measurability, Markov, and Median Order Statistics -/

private theorem measurable_quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (quadForm A) := by
  have heq : quadForm A = fun v : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, A i j * v i * v j := by
    ext v; rw [quadForm_def]
  rw [heq]
  fun_prop

private theorem measurable_algSAEstimator {N d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d) :
    Measurable (fun u : Fin N → Fin d → ℝ ↦ algSAEstimator A u p) := by
  have heq : (fun u : Fin N → Fin d → ℝ ↦ algSAEstimator A u p) =
      fun u ↦ (1 / (2 * (N : ℝ))) * ∑ j : Fin N, quadForm A (u j) * (u j p ^ 2 - 1) := by
    ext u; rw [algSAEstimator_def]
  rw [heq]
  have hq : ∀ j : Fin N, Measurable (fun u : Fin N → Fin d → ℝ ↦ quadForm A (u j)) :=
    fun j ↦ (measurable_quadForm A).comp (measurable_pi_apply j)
  fun_prop

private theorem aemeasurable_algSAEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {u : Fin N → Ω → Fin d → ℝ} (hu : ∀ j, IsStdGaussianVec (u j) P) (p : Fin d) :
    AEMeasurable (fun ω ↦ algSAEstimator A (fun j ↦ u j ω) p) P := by
  have heq : (fun ω ↦ algSAEstimator A (fun j ↦ u j ω) p) =
      fun ω ↦ (1 / (2 * (N : ℝ))) *
        ∑ j : Fin N, (∑ i : Fin d, ∑ k : Fin d, A i k * u j ω i * u j ω k) * (u j ω p ^ 2 - 1) := by
    ext ω; simp [algSAEstimator_def]
  rw [heq]
  have hc : ∀ (j : Fin N) (i : Fin d), AEMeasurable (fun ω ↦ u j ω i) P :=
    fun j i ↦ (hu j).aemeasurable_coord i
  fun_prop

private theorem one_sub_le_probReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω}
    (hs : NullMeasurableSet s P) {δ : ℝ} (hcompl : P.real sᶜ ≤ δ) :
    1 - δ ≤ P.real s := by
  have h1 : P s + P sᶜ = 1 := by
    simpa using measure_add_measure_compl₀ hs
  have h2 : (P s + P sᶜ).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (measure_ne_top P s) (measure_ne_top P sᶜ), ENNReal.toReal_one] at h2
  change P.real s + P.real sᶜ = 1 at h2
  linarith

private theorem markov_real_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_int : Integrable f P)
    (hf_nn : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < f ω} ≤ (∫ ω, f ω ∂P) / t := by
  have hsub : {ω | t < f ω} ⊆ {ω | t ≤ f ω} := by
    intro ω hω
    change t < f ω at hω
    change t ≤ f ω
    exact le_of_lt hω
  have hmono : P.real {ω | t < f ω} ≤ P.real {ω | t ≤ f ω} := measureReal_mono hsub
  have hmul : t * P.real {ω | t ≤ f ω} ≤ ∫ ω, f ω ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all P hf_nn) hf_int t
  have hdiv : P.real {ω | t ≤ f ω} ≤ (∫ ω, f ω ∂P) / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact hmul
  exact hmono.trans hdiv

private theorem integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- If strictly more than `T / 2` entries of `x : Fin T → ℝ` lie in `[a, b]`, then `medianReal x`
also lies in `[a, b]`. -/
private theorem medianReal_mem_Icc_of_two_mul_card_gt {T : ℕ} (hT : 0 < T)
    (x : Fin T → ℝ) {a b : ℝ}
    (hcard : T < 2 * (Finset.univ.filter (fun t : Fin T ↦ a ≤ x t ∧ x t ≤ b)).card) :
    a ≤ medianReal x ∧ medianReal x ≤ b := by
  rw [medianReal_def]
  simp only [hT, ↓reduceDIte]
  set σ := Tuple.sort x
  have hmono : Monotone (x ∘ σ) := Tuple.monotone_sort x
  set k₁ : Fin T :=
    ⟨(T - 1) / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hT Nat.zero_lt_one)⟩
  set k₂ : Fin T := ⟨T / 2, Nat.div_lt_self hT (by decide)⟩
  set G := Finset.univ.filter (fun t : Fin T ↦ a ≤ x t ∧ x t ≤ b)
  set G' := Finset.univ.filter (fun k : Fin T ↦ a ≤ x (σ k) ∧ x (σ k) ≤ b)
  have hcard_eq : G'.card = G.card := by
    refine Finset.card_bij (fun k _ ↦ σ k) ?_ ?_ ?_
    · intro k hk
      simp only [G', Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
    · intro i _ j _ hij
      exact σ.injective hij
    · intro t ht
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨σ.symm t, ?_, σ.apply_symm_apply t⟩
      simp only [G', Finset.mem_filter, Finset.mem_univ, true_and, σ.apply_symm_apply]
      exact ht
  have hk2_lt : (k₂ : ℕ) < G'.card := by
    change T / 2 < G'.card
    rw [hcard_eq]
    omega
  have hk1_lt : T - 1 - (k₁ : ℕ) < G'.card := by
    change T - 1 - (T - 1) / 2 < G'.card
    rw [hcard_eq]
    omega
  have hle_b : x (σ k₂) ≤ b := by
    by_contra hnb
    push Not at hnb
    have hsub : G' ⊆ Finset.univ.filter (fun k : Fin T ↦ (k : ℕ) < (k₂ : ℕ)) := by
      intro k hk
      simp only [G', Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      push Not at hge
      have hle : x (σ k₂) ≤ x (σ k) := hmono hge
      linarith [hk.2]
    have hle_card : G'.card ≤ (k₂ : ℕ) := by
      calc G'.card ≤ (Finset.univ.filter (fun k : Fin T ↦ (k : ℕ) < (k₂ : ℕ))).card :=
            Finset.card_le_card hsub
        _ = (k₂ : ℕ) := by
            have hbi : (Finset.univ.filter (fun k : Fin T ↦ (k : ℕ) < (k₂ : ℕ))).card =
                (Finset.range (k₂ : ℕ)).card := by
              refine Finset.card_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                exact Finset.mem_range.mpr hk
              · intro i _ j _ hij
                exact Fin.ext hij
              · intro n hn
                rw [Finset.mem_range] at hn
                refine ⟨⟨n, lt_trans hn k₂.isLt⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hn
            rw [hbi, Finset.card_range]
    omega
  have ha_le : a ≤ x (σ k₁) := by
    by_contra hna
    push Not at hna
    have hsub : G' ⊆ Finset.univ.filter (fun k : Fin T ↦ (k₁ : ℕ) < (k : ℕ)) := by
      intro k hk
      simp only [G', Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hle
      push Not at hle
      have hle' : x (σ k) ≤ x (σ k₁) := hmono hle
      linarith [hk.1]
    have hle_card : G'.card ≤ T - 1 - (k₁ : ℕ) := by
      calc G'.card ≤ (Finset.univ.filter (fun k : Fin T ↦ (k₁ : ℕ) < (k : ℕ))).card :=
            Finset.card_le_card hsub
        _ = T - 1 - (k₁ : ℕ) := by
            have hbi : (Finset.univ.filter (fun k : Fin T ↦ (k₁ : ℕ) < (k : ℕ))).card =
                (Finset.range (T - 1 - (k₁ : ℕ))).card := by
              refine Finset.card_bij (fun k _ ↦ (k : ℕ) - ((k₁ : ℕ) + 1)) ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                rw [Finset.mem_range]
                have hklt := k.isLt
                omega
              · intro i hi j hj hij
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
                ext
                omega
              · intro n hn
                rw [Finset.mem_range] at hn
                refine ⟨⟨n + ((k₁ : ℕ) + 1), by omega⟩, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega
            rw [hbi, Finset.card_range]
    omega
  have hk1_le_k2 : k₁ ≤ k₂ := by
    change (T - 1) / 2 ≤ T / 2
    exact Nat.div_le_div_right (Nat.sub_le T 1)
  have hmid : x (σ k₁) ≤ x (σ k₂) := hmono hk1_le_k2
  constructor <;> linarith

/-! ### 3. Unbiasedness and Variance of Algorithm 1 -/

/-- Unbiasedness of Algorithm 1: for $N \ge 1$ standard Gaussian samples,
$\mathbb{E}[g_p] = A_{p,p}$. -/
theorem integral_algSAEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N d : ℕ} (hN : 0 < N)
    (A : Matrix (Fin d) (Fin d) ℝ) {u : Fin N → Ω → Fin d → ℝ}
    (hu : ∀ j, IsStdGaussianVec (u j) P) (p : Fin d) :
    (∫ ω, algSAEstimator A (fun j ↦ u j ω) p ∂P) = A p p := by
  have heq : (fun ω ↦ algSAEstimator A (fun j ↦ u j ω) p) =
      fun ω ↦ (1 / (2 * (N : ℝ))) *
        ∑ j : Fin N, (quadForm A (u j ω) * u j ω p ^ 2 - quadForm A (u j ω)) := by
    ext ω; rw [algSAEstimator_def]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint : ∀ j : Fin N,
      Integrable (fun ω ↦ quadForm A (u j ω) * u j ω p ^ 2 - quadForm A (u j ω)) P :=
    fun j ↦ (integrable_quadForm_mul_coord_sq (hu j) A p).sub (integrable_quadForm (hu j) A)
  rw [heq, integral_const_mul, integral_finset_sum' _ fun j _ ↦ hint j]
  simp_rw [integral_quadForm_mul_coord_sq_sub (hu _) A p]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hN0]

/-- Exact mean-squared error of Algorithm 1: for $N \ge 1$ independent standard
Gaussian samples,
$\mathbb{E}[(g_p - A_{p,p})^2] = \frac{\mathrm{singleCoordVar}(A, p)}{4N}$. -/
theorem integral_algSAEstimator_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N d : ℕ} (hN : 0 < N)
    (A : Matrix (Fin d) (Fin d) ℝ) {u : Fin N → Ω → Fin d → ℝ}
    (hind : ProbabilityTheory.iIndepFun u P)
    (hu : ∀ j, IsStdGaussianVec (u j) P) (p : Fin d) :
    (∫ ω, (algSAEstimator A (fun j ↦ u j ω) p - A p p) ^ 2 ∂P) =
      singleCoordVar A p / (4 * (N : ℝ)) := by
  set Z : Fin N → Ω → ℝ :=
    fun j ω ↦ quadForm A (u j ω) * u j ω p ^ 2 - quadForm A (u j ω) - 2 * A p p
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hdiff : (fun ω ↦ (algSAEstimator A (fun j ↦ u j ω) p - A p p) ^ 2) =
      fun ω ↦ (1 / (4 * (N : ℝ) ^ 2)) * (∑ j : Fin N, Z j ω) ^ 2 := by
    ext ω
    rw [algSAEstimator_def]
    have hsum : (∑ j : Fin N, quadForm A (u j ω) * (u j ω p ^ 2 - 1)) - 2 * (N : ℝ) * A p p =
        ∑ j : Fin N, Z j ω := by
      have hconst : 2 * (N : ℝ) * A p p = ∑ _j : Fin N, 2 * A p p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Z]
      ring
    have hlin : (1 / (2 * (N : ℝ))) *
          (∑ j : Fin N, quadForm A (u j ω) * (u j ω p ^ 2 - 1)) - A p p =
        (1 / (2 * (N : ℝ))) * (∑ j : Fin N, Z j ω) := by
      rw [← hsum]
      field_simp [hN0]
    rw [hlin]
    ring
  have hZ_int : ∀ j : Fin N, Integrable (Z j) P := fun j ↦
    ((integrable_quadForm_mul_coord_sq (hu j) A p).sub (integrable_quadForm (hu j) A)).sub
      (integrable_const (2 * A p p))
  have hZ_sq_int : ∀ j : Fin N, Integrable (fun ω ↦ Z j ω ^ 2) P := by
    intro j
    have heq : (fun ω ↦ Z j ω ^ 2) = fun ω ↦
        (quadForm A (u j ω) * u j ω p ^ 2) ^ 2 + (quadForm A (u j ω)) ^ 2 -
          2 * (quadForm A (u j ω) * u j ω p) ^ 2 -
          4 * A p p * (quadForm A (u j ω) * u j ω p ^ 2 - quadForm A (u j ω)) +
          4 * A p p ^ 2 := by
      ext ω; simp only [Z]; ring
    rw [heq]
    have h2 : Integrable (fun ω ↦ (quadForm A (u j ω) * u j ω p ^ 2) ^ 2) P :=
      integrable_quadForm_mul_coord_pow_sq (hu j) A p 2
    have h0 : Integrable (fun ω ↦ (quadForm A (u j ω)) ^ 2) P := by
      simpa using integrable_quadForm_mul_coord_pow_sq (hu j) A p 0
    have h1 : Integrable (fun ω ↦ (quadForm A (u j ω) * u j ω p) ^ 2) P := by
      simpa using integrable_quadForm_mul_coord_pow_sq (hu j) A p 1
    have hsub : Integrable (fun ω ↦ quadForm A (u j ω) * u j ω p ^ 2 - quadForm A (u j ω)) P :=
      (integrable_quadForm_mul_coord_sq (hu j) A p).sub (integrable_quadForm (hu j) A)
    exact (((h2.add h0).sub (h1.const_mul 2)).sub (hsub.const_mul (4 * A p p))).add
      (integrable_const _)
  have hZ_mean : ∀ j : Fin N, ∫ ω, Z j ω ∂P = 0 := by
    intro j
    have hsub : Integrable (fun ω ↦ quadForm A (u j ω) * u j ω p ^ 2 - quadForm A (u j ω)) P :=
      (integrable_quadForm_mul_coord_sq (hu j) A p).sub (integrable_quadForm (hu j) A)
    simp only [Z]
    rw [integral_sub hsub (integrable_const _), integral_quadForm_mul_coord_sq_sub (hu j) A p,
      integral_const, probReal_univ, one_smul, sub_self]
  let φ : (Fin d → ℝ) → ℝ := fun v ↦ quadForm A v * v p ^ 2 - quadForm A v - 2 * A p p
  have hφ : Measurable φ := by
    have hq := measurable_quadForm A
    have hp : Measurable (fun v : Fin d → ℝ ↦ v p) := measurable_pi_apply p
    fun_prop
  have hZ_indep : ∀ {j k : Fin N}, j ≠ k → IndepFun (Z j) (Z k) P := by
    intro j k hjk
    exact (hind.indepFun hjk).comp hφ hφ
  have hZ_cross_int : ∀ {j k : Fin N}, j ≠ k → Integrable (fun ω ↦ Z j ω * Z k ω) P := by
    intro j k hjk
    exact (hZ_indep hjk).integrable_mul (hZ_int j) (hZ_int k)
  have hZ_cross : ∀ {j k : Fin N}, j ≠ k → (∫ ω, Z j ω * Z k ω ∂P) = 0 := by
    intro j k hjk
    rw [(hZ_indep hjk).integral_fun_mul_eq_mul_integral (hZ_int j).aestronglyMeasurable
      (hZ_int k).aestronglyMeasurable, hZ_mean j, zero_mul]
  have hsum_sq : (∫ ω, (∑ j : Fin N, Z j ω) ^ 2 ∂P) =
      ∑ j : Fin N, ∫ ω, Z j ω ^ 2 ∂P := by
    have hexp : (fun ω ↦ (∑ j : Fin N, Z j ω) ^ 2) =
        fun ω ↦ ∑ j : Fin N, ∑ k : Fin N, Z j ω * Z k ω := by
      ext ω; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    have hint_jk : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun ω ↦ ∑ k : Fin N, Z j ω * Z k ω) P := by
      intro j _
      refine integrable_finset_sum' _ fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simpa [sq] using hZ_sq_int j
      · exact hZ_cross_int hjk
    rw [hexp, integral_finset_sum' _ hint_jk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun ω ↦ Z j ω * Z k ω) P := by
      intro k _
      by_cases hjk : j = k
      · subst hjk; simpa [sq] using hZ_sq_int j
      · exact hZ_cross_int hjk
    rw [integral_finset_sum' _ hint_k, Finset.sum_eq_single j]
    · simp [sq]
    · intro k _ hkj; exact hZ_cross (Ne.symm hkj)
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hdiff, integral_const_mul, hsum_sq]
  simp_rw [Z, integral_estimator_centered_sq (hu _) A p]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]

/-! ### 4. Element-Wise and Norm-Wise Sample Complexity Theorems -/

private theorem integrable_algSAEstimator_coord_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N d : ℕ} (hN : 0 < N)
    (A : Matrix (Fin d) (Fin d) ℝ) {u : Fin N → Ω → Fin d → ℝ}
    (hind : ProbabilityTheory.iIndepFun u P)
    (hu : ∀ j, IsStdGaussianVec (u j) P) (p : Fin d) :
    Integrable (fun ω ↦ (algSAEstimator A (fun j ↦ u j ω) p - A p p) ^ 2) P := by
  set Z : Fin N → Ω → ℝ :=
    fun j ω ↦ quadForm A (u j ω) * u j ω p ^ 2 - quadForm A (u j ω) - 2 * A p p
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hdiff2 : (fun ω ↦ (algSAEstimator A (fun j ↦ u j ω) p - A p p) ^ 2) =
      fun ω ↦ (1 / (4 * (N : ℝ) ^ 2)) * ∑ j : Fin N, ∑ k : Fin N, Z j ω * Z k ω := by
    ext ω
    rw [algSAEstimator_def]
    have hsum : (∑ j : Fin N, quadForm A (u j ω) * (u j ω p ^ 2 - 1)) - 2 * (N : ℝ) * A p p =
        ∑ j : Fin N, Z j ω := by
      have hconst : 2 * (N : ℝ) * A p p = ∑ _j : Fin N, 2 * A p p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Z]; ring
    have hlin : (1 / (2 * (N : ℝ))) *
          (∑ j : Fin N, quadForm A (u j ω) * (u j ω p ^ 2 - 1)) - A p p =
        (1 / (2 * (N : ℝ))) * (∑ j : Fin N, Z j ω) := by
      rw [← hsum]; field_simp [hN0]
    rw [hlin]
    have hprod : (∑ j : Fin N, Z j ω) ^ 2 = ∑ j : Fin N, ∑ k : Fin N, Z j ω * Z k ω := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    calc ((1 / (2 * (N : ℝ))) * ∑ j : Fin N, Z j ω) ^ 2 =
          (1 / (4 * (N : ℝ) ^ 2)) * (∑ j : Fin N, Z j ω) ^ 2 := by ring
      _ = (1 / (4 * (N : ℝ) ^ 2)) * ∑ j : Fin N, ∑ k : Fin N, Z j ω * Z k ω := by rw [hprod]
  rw [hdiff2]
  refine Integrable.const_mul ?_ _
  refine integrable_finset_sum' _ fun j _ ↦ integrable_finset_sum' _ fun k _ ↦ ?_
  have hZ_int : ∀ i : Fin N, Integrable (Z i) P := fun i ↦
    ((integrable_quadForm_mul_coord_sq (hu i) A p).sub (integrable_quadForm (hu i) A)).sub
      (integrable_const (2 * A p p))
  by_cases hjk : j = k
  · subst hjk
    have heqZ : (fun ω ↦ Z j ω * Z j ω) = fun ω ↦
        (quadForm A (u j ω) * u j ω p ^ 2) ^ 2 + (quadForm A (u j ω)) ^ 2 -
          2 * (quadForm A (u j ω) * u j ω p) ^ 2 -
          4 * A p p * (quadForm A (u j ω) * u j ω p ^ 2 - quadForm A (u j ω)) +
          4 * A p p ^ 2 := by
      ext ω; simp only [Z]; ring
    rw [heqZ]
    have h2 := integrable_quadForm_mul_coord_pow_sq (hu j) A p 2
    have h0 : Integrable (fun ω ↦ (quadForm A (u j ω)) ^ 2) P := by
      simpa using integrable_quadForm_mul_coord_pow_sq (hu j) A p 0
    have h1 : Integrable (fun ω ↦ (quadForm A (u j ω) * u j ω p) ^ 2) P := by
      simpa using integrable_quadForm_mul_coord_pow_sq (hu j) A p 1
    have hsub := (integrable_quadForm_mul_coord_sq (hu j) A p).sub (integrable_quadForm (hu j) A)
    exact (((h2.add h0).sub (h1.const_mul 2)).sub (hsub.const_mul (4 * A p p))).add
      (integrable_const _)
  · let φ : (Fin d → ℝ) → ℝ := fun v ↦ quadForm A v * v p ^ 2 - quadForm A v - 2 * A p p
    have hφ : Measurable φ := by
      have hq := measurable_quadForm A
      have hp : Measurable (fun v : Fin d → ℝ ↦ v p) := measurable_pi_apply p
      fun_prop
    exact ((hind.indepFun hjk).comp hφ hφ).integrable_mul (hZ_int j) (hZ_int k)

/-- Element-wise sample complexity of Algorithm 1 (`\label{thm:main}`, Eq. `\eqref{eq:eps}` and
Eq. `\eqref{eq:N}`): for $0 < \delta < 1$, $0 < \varepsilon$, and
$N \ge \frac{\mathrm{singleCoordVar}(A, p)}{4\delta\varepsilon^2}$ ($N \ge 1$), the output $g_p$
satisfies $A_{p,p} - \varepsilon \le g_p \le A_{p,p} + \varepsilon$ with probability at least
$1 - \delta$. -/
theorem thm_main_elementwise_sample_complexity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N d : ℕ} (hN : 0 < N)
    (A : Matrix (Fin d) (Fin d) ℝ) {u : Fin N → Ω → Fin d → ℝ}
    (hind : ProbabilityTheory.iIndepFun u P)
    (hu : ∀ j, IsStdGaussianVec (u j) P) (p : Fin d)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε : 0 < ε)
    (hN_ge : singleCoordVar A p / (4 * δ * ε ^ 2) ≤ (N : ℝ)) :
    1 - δ ≤ P.real {ω | A p p - ε ≤ algSAEstimator A (fun j ↦ u j ω) p ∧
      algSAEstimator A (fun j ↦ u j ω) p ≤ A p p + ε} := by
  set g : Ω → ℝ := fun ω ↦ algSAEstimator A (fun j ↦ u j ω) p
  set E : Set Ω := {ω | A p p - ε ≤ g ω ∧ g ω ≤ A p p + ε}
  have hg_meas : AEMeasurable g P := aemeasurable_algSAEstimator A hu p
  have hE_null : NullMeasurableSet E P := by
    have hEq : E = g ⁻¹' Set.Icc (A p p - ε) (A p p + ε) := rfl
    rw [hEq]
    exact hg_meas.nullMeasurable measurableSet_Icc
  have hcompl_eq : Eᶜ = {ω | ε ^ 2 < (g ω - A p p) ^ 2} := by
    ext ω
    simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_and_or, not_le]
    constructor
    · rintro (hlt | hgt)
      · have h1 : ε < A p p - g ω := by linarith
        nlinarith [sq_nonneg (g ω - A p p + ε)]
      · have h1 : ε < g ω - A p p := by linarith
        nlinarith [sq_nonneg (g ω - A p p - ε)]
    · intro hsq
      by_contra hnot
      push Not at hnot
      have habs : |g ω - A p p| ≤ ε := abs_le.mpr ⟨by linarith [hnot.1], by linarith [hnot.2]⟩
      have hsq' : (g ω - A p p) ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
  have hdiff_int := integrable_algSAEstimator_coord_sub_sq hN A hind hu p
  have hmarkov := markov_real_gt_le hdiff_int (fun _ ↦ sq_nonneg _) (sq_pos_of_pos hε)
  rw [integral_algSAEstimator_sub_sq hN A hind hu p, ← hcompl_eq] at hmarkov
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbound : singleCoordVar A p / (4 * (N : ℝ)) / ε ^ 2 ≤ δ := by
    rw [div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hN_ge
    nlinarith [singleCoordVar_nonneg A p]
  exact one_sub_le_probReal_of_compl_le hE_null (hmarkov.trans hbound)

/-- Sharpened norm-wise sample complexity of Algorithm 1 (`\label{thm:main1}` with repaired
`(2d + 16)` coefficient from `\label{eq:main1}`): for $0 < \delta$, $0 < \varepsilon$,
$\sum_i A_{i,i}^2 > 0$, and
$N \ge \frac{1}{4\varepsilon\delta} \frac{(2d+16)(\mathrm{tr}(A))^2 + (d+8)\|A+A^\top\|_F^2 +
20\sum_i A_{i,i}^2}{\sum_i A_{i,i}^2}$, we have
$\sum_{p=1}^d (g_p - A_{p,p})^2 \le \varepsilon \sum_{i=1}^d A_{i,i}^2$ with probability at least
$1 - \delta$. -/
theorem thm_main1_normwise_sample_complexity_sharp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {u : Fin N → Ω → Fin d → ℝ}
    (hind : ProbabilityTheory.iIndepFun u P)
    (hu : ∀ j, IsStdGaussianVec (u j) P)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε : 0 < ε)
    (hdiag_pos : 0 < ∑ i : Fin d, A i i ^ 2)
    (hN_ge : (1 / (4 * ε * δ)) *
      (((2 * (d : ℝ) + 16) * (Matrix.trace A) ^ 2 +
        ((d : ℝ) + 8) * frobNormSq (A + Aᵀ) +
        20 * ∑ i : Fin d, A i i ^ 2) / ∑ i : Fin d, A i i ^ 2) ≤ (N : ℝ)) :
    1 - δ ≤ P.real {ω | ∑ p : Fin d, (algSAEstimator A (fun j ↦ u j ω) p - A p p) ^ 2 ≤
      ε * ∑ i : Fin d, A i i ^ 2} := by
  have hnum_pos : 0 < (2 * (d : ℝ) + 16) * (Matrix.trace A) ^ 2 +
      ((d : ℝ) + 8) * frobNormSq (A + Aᵀ) + 20 * ∑ i : Fin d, A i i ^ 2 := by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have htr : 0 ≤ (Matrix.trace A) ^ 2 := sq_nonneg _
    have hfrob : 0 ≤ frobNormSq (A + Aᵀ) := by
      rw [frobNormSq_def]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    nlinarith
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := by
    have hpos_rhs : 0 < (1 / (4 * ε * δ)) *
        (((2 * (d : ℝ) + 16) * (Matrix.trace A) ^ 2 +
          ((d : ℝ) + 8) * frobNormSq (A + Aᵀ) +
          20 * ∑ i : Fin d, A i i ^ 2) / ∑ i : Fin d, A i i ^ 2) := by positivity
    linarith
  have hN : 0 < N := Nat.cast_pos.mp hN_pos_real
  set f : Ω → ℝ := fun ω ↦ ∑ p : Fin d, (algSAEstimator A (fun j ↦ u j ω) p - A p p) ^ 2
  set E : Set Ω := {ω | f ω ≤ ε * ∑ i : Fin d, A i i ^ 2}
  have hf_meas : AEMeasurable f P := by
    have hm : ∀ p : Fin d,
        AEMeasurable (fun ω ↦ (algSAEstimator A (fun j ↦ u j ω) p - A p p) ^ 2) P :=
      fun p ↦ ((aemeasurable_algSAEstimator A hu p).sub aemeasurable_const).pow_const 2
    exact Finset.aemeasurable_fun_sum _ fun p _ ↦ hm p
  have hE_null : NullMeasurableSet E P := by
    have hEq : E = f ⁻¹' Set.Iic (ε * ∑ i : Fin d, A i i ^ 2) := rfl
    rw [hEq]
    exact hf_meas.nullMeasurable measurableSet_Iic
  have hcompl_eq : Eᶜ = {ω | ε * ∑ i : Fin d, A i i ^ 2 < f ω} := by
    ext ω; simp [E]
  have hcoord_int : ∀ p : Fin d,
      Integrable (fun ω ↦ (algSAEstimator A (fun j ↦ u j ω) p - A p p) ^ 2) P :=
    fun p ↦ integrable_algSAEstimator_coord_sub_sq hN A hind hu p
  have hf_int : Integrable f P := integrable_finset_sum' _ fun p _ ↦ hcoord_int p
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  have hmarkov := markov_real_gt_le hf_int hf_nn (mul_pos hε hdiag_pos)
  rw [← hcompl_eq] at hmarkov
  have hf_exp : (∫ ω, f ω ∂P) = (∑ p : Fin d, singleCoordVar A p) / (4 * (N : ℝ)) := by
    simp only [f]
    rw [integral_finset_sum' _ fun p _ ↦ hcoord_int p]
    simp_rw [integral_algSAEstimator_sub_sq hN A hind hu]
    rw [← Finset.sum_div]
  rw [hf_exp, sum_singleCoordVar A] at hmarkov
  have hbound :
      (((2 * (d : ℝ) + 16) * (Matrix.trace A) ^ 2 +
        ((d : ℝ) + 8) * frobNormSq (A + Aᵀ) +
        20 * ∑ i : Fin d, A i i ^ 2) / (4 * (N : ℝ))) / (ε * ∑ i : Fin d, A i i ^ 2) ≤ δ := by
    have hN_ge' : ((2 * (d : ℝ) + 16) * (Matrix.trace A) ^ 2 +
        ((d : ℝ) + 8) * frobNormSq (A + Aᵀ) +
        20 * ∑ i : Fin d, A i i ^ 2) ≤ (N : ℝ) * (4 * ε * δ * ∑ i : Fin d, A i i ^ 2) := by
      rw [one_div_mul_eq_div, div_div, div_le_iff₀ (by positivity)] at hN_ge
      nlinarith
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact one_sub_le_probReal_of_compl_le hE_null (hmarkov.trans hbound)

/-- Norm-wise sample complexity of Algorithm 1 (`\label{thm:main1}`, Eq. `\eqref{eq:eps3}` and
Eq. `\eqref{eq:N1}`): for $0 < \delta$, $0 < \varepsilon$, $\sum_i A_{i,i}^2 > 0$, and
$N \ge \frac{1}{4\varepsilon\delta} \frac{(4d+16)(\mathrm{tr}(A))^2 + (d+8)\|A+A^\top\|_F^2 +
20\sum_i A_{i,i}^2}{\sum_i A_{i,i}^2}$, we have
$\sum_{p=1}^d (g_p - A_{p,p})^2 \le \varepsilon \sum_{i=1}^d A_{i,i}^2$ with probability at least
$1 - \delta$. -/
theorem thm_main1_normwise_sample_complexity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {u : Fin N → Ω → Fin d → ℝ}
    (hind : ProbabilityTheory.iIndepFun u P)
    (hu : ∀ j, IsStdGaussianVec (u j) P)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε : 0 < ε)
    (hdiag_pos : 0 < ∑ i : Fin d, A i i ^ 2)
    (hN_ge : (1 / (4 * ε * δ)) *
      (((4 * (d : ℝ) + 16) * (Matrix.trace A) ^ 2 +
        ((d : ℝ) + 8) * frobNormSq (A + Aᵀ) +
        20 * ∑ i : Fin d, A i i ^ 2) / ∑ i : Fin d, A i i ^ 2) ≤ (N : ℝ)) :
    1 - δ ≤ P.real {ω | ∑ p : Fin d, (algSAEstimator A (fun j ↦ u j ω) p - A p p) ^ 2 ≤
      ε * ∑ i : Fin d, A i i ^ 2} := by
  refine thm_main1_normwise_sample_complexity_sharp A hind hu hδ0 hε hdiag_pos ?_
  have hle := sum_singleCoordVar_le A
  rw [sum_singleCoordVar A] at hle
  have hden : 0 < ∑ i : Fin d, A i i ^ 2 := hdiag_pos
  have hfac : 0 ≤ 1 / (4 * ε * δ) := by positivity
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hden.le) hfac) hN_ge

/-! ### 5. High-Probability Median-of-Means Sample Complexity -/

private theorem iIndepFun_block_of_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T N' d : ℕ} {u : Fin T → Fin N' → Ω → Fin d → ℝ}
    (hind : ProbabilityTheory.iIndepFun (fun idx : Fin T × Fin N' ↦ u idx.1 idx.2) P)
    (hmeas : ∀ t j, Measurable (u t j)) :
    ProbabilityTheory.iIndepFun (fun t ω (j : Fin N') ↦ u t j ω) P := by
  have hprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let piSys : Fin T → Set (Set Ω) := fun t ↦
    {S : Set Ω | ∃ C : Fin N' → Set (Fin d → ℝ),
      (∀ j, MeasurableSet (C j)) ∧ S = ⋂ j : Fin N', u t j ⁻¹' C j}
  have hpi : ∀ t : Fin T, IsPiSystem (piSys t) := by
    intro t _ ⟨C₁, hC₁, hC₁_eq⟩ _ ⟨C₂, hC₂, hC₂_eq⟩ _
    refine ⟨fun j ↦ C₁ j ∩ C₂ j, fun j ↦ (hC₁ j).inter (hC₂ j), ?_⟩
    rw [hC₁_eq, hC₂_eq]
    ext ω; simp [forall_and]
  have hgen : ∀ t : Fin T,
      MeasurableSpace.comap (fun ω (j : Fin N') ↦ u t j ω) inferInstance =
        MeasurableSpace.generateFrom (piSys t) := by
    intro t
    have hpi_gen : (inferInstance : MeasurableSpace (Fin N' → Fin d → ℝ)) =
        MeasurableSpace.generateFrom
          {B : Set (Fin N' → Fin d → ℝ) | ∃ C : Fin N' → Set (Fin d → ℝ),
            (∀ j, MeasurableSet (C j)) ∧ B = Set.univ.pi C} := by
      change MeasurableSpace.pi = _
      rw [← generateFrom_pi]
      congr 1
      ext B
      simp only [Set.mem_image, Set.mem_univ, Set.mem_pi, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨C, hC, rfl⟩
        exact ⟨C, fun j ↦ hC j trivial, rfl⟩
      · rintro ⟨C, hC, rfl⟩
        exact ⟨C, fun j _ ↦ hC j, rfl⟩
    rw [hpi_gen, MeasurableSpace.comap_generateFrom]
    congr 1
    ext S
    simp only [Set.mem_image, Set.mem_ofPred_eq, piSys]
    constructor
    · rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
      refine ⟨C, hC, ?_⟩
      ext ω; simp
    · rintro ⟨C, hC, rfl⟩
      refine ⟨Set.univ.pi C, ⟨C, hC, rfl⟩, ?_⟩
      ext ω; simp
  have hind_mul := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind
  have hind_sets : iIndepSets piSys P := by
    intro S E hE
    simp only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure]
    choose C hC_meas hC_eq using fun t (ht : t ∈ S) ↦ hE t ht
    classical
    let C' : Fin T × Fin N' → Set (Fin d → ℝ) := fun idx ↦
      if ht : idx.1 ∈ S then C idx.1 ht idx.2 else Set.univ
    have hC'_meas : ∀ idx ∈ S ×ˢ (Finset.univ : Finset (Fin N')), MeasurableSet (C' idx) := by
      intro idx hidx
      have ht : idx.1 ∈ S := (Finset.mem_product.mp hidx).1
      simp only [C', ht, ↓reduceDIte]
      exact hC_meas idx.1 ht idx.2
    have hprod_eq : (⋂ t ∈ S, E t) =
        ⋂ idx ∈ S ×ˢ (Finset.univ : Finset (Fin N')), u idx.1 idx.2 ⁻¹' C' idx := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · intro h idx hidx
        have h1 := h idx.1 hidx
        rw [hC_eq idx.1 hidx, Set.mem_iInter] at h1
        simpa [C', hidx] using h1 idx.2
      · intro h t ht
        rw [hC_eq t ht, Set.mem_iInter]
        intro j
        simpa [C', ht] using h (t, j) ht
    rw [hprod_eq, hind_mul (S ×ˢ Finset.univ) hC'_meas, Finset.prod_product]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have hsingle : E t = ⋂ idx ∈ ({t} : Finset (Fin T)) ×ˢ (Finset.univ : Finset (Fin N')),
        u idx.1 idx.2 ⁻¹' C' idx := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        and_true]
      rw [hC_eq t ht, Set.mem_iInter]
      constructor
      · intro h idx hidx; subst hidx; simpa [C', ht] using h idx.2
      · intro h j; simpa [C', ht] using h (t, j) rfl
    have hC'_single : ∀ idx ∈ ({t} : Finset (Fin T)) ×ˢ (Finset.univ : Finset (Fin N')),
        MeasurableSet (C' idx) := by
      intro idx hidx
      have ht' : idx.1 = t := Finset.mem_singleton.mp (Finset.mem_product.mp hidx).1
      have ht1 : idx.1 ∈ S := ht' ▸ ht
      simp only [C', ht1, ↓reduceDIte]
      exact hC_meas idx.1 ht1 idx.2
    rw [hsingle, hind_mul ({t} ×ˢ Finset.univ) hC'_single,
      Finset.prod_product, Finset.prod_singleton]
  exact iIndepSets.iIndep
    (m := fun t ↦ MeasurableSpace.comap (fun ω (j : Fin N') ↦ u t j ω) inferInstance)
    (fun t ↦ (Measurable.of_eval (hmeas t)).comap_le) piSys hpi hgen hind_sets

/-- High-probability element-wise sample complexity of Algorithm 2 (`\label{alg:SA1}`,
Theorem `\label{thm:main2}`, Eq. `\eqref{eq:eps2}`): for $0 < \delta < 1$, $0 < \varepsilon$,
block sample size $N' \ge \frac{\mathrm{singleCoordVar}(A, p)}{\varepsilon^2}$ ($N' \ge 1$), and
repetition count $T \ge 8 \log(1 / \delta)$, the coordinatewise median $g_p$ satisfies
$A_{p,p} - \varepsilon \le g_p \le A_{p,p} + \varepsilon$ with probability at least $1 - \delta$. -/
theorem thm_main2_high_prob_sample_complexity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T N' d : ℕ}
    (hN' : 0 < N')
    (A : Matrix (Fin d) (Fin d) ℝ) {u : Fin T → Fin N' → Ω → Fin d → ℝ}
    (hind : ProbabilityTheory.iIndepFun (fun idx : Fin T × Fin N' ↦ u idx.1 idx.2) P)
    (hmeas : ∀ t j, Measurable (u t j))
    (hu : ∀ t j, IsStdGaussianVec (u t j) P) (p : Fin d)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hN'_ge : singleCoordVar A p / ε ^ 2 ≤ (N' : ℝ))
    (hT_ge : 8 * Real.log (1 / δ) ≤ (T : ℝ)) :
    1 - δ ≤ P.real {ω | A p p - ε ≤ algSA1Estimator A (fun t j ↦ u t j ω) p ∧
      algSA1Estimator A (fun t j ↦ u t j ω) p ≤ A p p + ε} := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
    linarith
  have hT : 0 < T := Nat.cast_pos.mp hT_pos
  let I : Set ℝ := Set.Icc (A p p - ε) (A p p + ε)
  let φ : (Fin N' → Fin d → ℝ) → ℝ :=
    fun block ↦ I.indicator (fun _ ↦ (1 : ℝ)) (algSAEstimator A block p)
  have hφ_meas : Measurable φ :=
    (measurable_const.indicator measurableSet_Icc).comp (measurable_algSAEstimator A p)
  let Y : Fin T → Ω → ℝ := fun t ω ↦ φ (fun j ↦ u t j ω)
  have hind_block : ProbabilityTheory.iIndepFun (fun t ω (j : Fin N') ↦ u t j ω) P :=
    iIndepFun_block_of_prod hind hmeas
  have hind_Y : ProbabilityTheory.iIndepFun Y P :=
    hind_block.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hY_meas : ∀ t : Fin T, Measurable (Y t) :=
    fun t ↦ hφ_meas.comp (Measurable.of_eval fun j ↦ hmeas t j)
  have hY_Icc : ∀ t : Fin T, ∀ ω, Y t ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ω
    simp only [Y, φ, Set.indicator_apply, Set.mem_Icc]
    split_ifs <;> norm_num
  have hblock_prob : ∀ t : Fin T, (3 : ℝ) / 4 ≤ ∫ ω, Y t ω ∂P := by
    intro t
    have hind_t : ProbabilityTheory.iIndepFun (u t) P :=
      hind.precomp (g := fun j : Fin N' ↦ (t, j)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hN'_ge' : singleCoordVar A p / (4 * ((1 : ℝ) / 4) * ε ^ 2) ≤ (N' : ℝ) := by
      have : 4 * ((1 : ℝ) / 4) * ε ^ 2 = ε ^ 2 := by ring
      rw [this]; exact hN'_ge
    have hmain := thm_main_elementwise_sample_complexity hN' A hind_t (hu t) p
      (by norm_num : (0 : ℝ) < 1 / 4) hε hN'_ge'
    have hY_eq : Y t = ({ω | A p p - ε ≤ algSAEstimator A (fun j ↦ u t j ω) p ∧
        algSAEstimator A (fun j ↦ u t j ω) p ≤ A p p + ε}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Y, φ, I, Set.indicator_apply]
    have hE_meas : MeasurableSet {ω | A p p - ε ≤ algSAEstimator A (fun j ↦ u t j ω) p ∧
        algSAEstimator A (fun j ↦ u t j ω) p ≤ A p p + ε} := by
      have hsub : Measurable (fun ω ↦ algSAEstimator A (fun j ↦ u t j ω) p) :=
        (measurable_algSAEstimator A p).comp (Measurable.of_eval fun j ↦ hmeas t j)
      exact hsub measurableSet_Icc
    rw [hY_eq, integral_indicator_const 1 hE_meas, smul_eq_mul, mul_one]
    linarith
  have hmed_meas : Measurable (fun ω ↦ algSA1Estimator A (fun t j ↦ u t j ω) p) := by
    have heq : (fun ω ↦ algSA1Estimator A (fun t j ↦ u t j ω) p) =
        fun ω ↦ medianReal (fun t : Fin T ↦ algSAEstimator A (fun j ↦ u t j ω) p) := by
      ext ω; rw [algSA1Estimator_def]
    rw [heq]
    have hmed_fin : Measurable (medianReal : (Fin T → ℝ) → ℝ) := by
      have hdef : (medianReal : (Fin T → ℝ) → ℝ) = fun x ↦
          (x (Tuple.sort x ⟨(T - 1) / 2,
              Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hT Nat.zero_lt_one)⟩) +
            x (Tuple.sort x ⟨T / 2, Nat.div_lt_self hT (by decide)⟩)) / 2 := by
        ext x; rw [medianReal_def]; simp [hT]
      rw [hdef]
      have hord : ∀ k : Fin T, Measurable (fun x : Fin T → ℝ ↦ x (Tuple.sort x k)) := by
        intro k
        refine measurable_of_Iio fun c ↦ ?_
        have hiff : {x : Fin T → ℝ | x (Tuple.sort x k) < c} =
            {x : Fin T → ℝ | (k : ℕ) < (Finset.univ.filter (fun t : Fin T ↦ x t < c)).card} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          have hcard :=
            Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort x) (j := k) (a := c)
          have hbij : (Finset.univ.filter (fun t : Fin T ↦ x t < c)).card =
              (Finset.univ.filter (fun j : Fin T ↦ x (Tuple.sort x j) < c)).card := by
            refine Finset.card_bij (fun t _ ↦ (Tuple.sort x).symm t) ?_ ?_ ?_
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              simpa using ht
            · intro i _ j _ hij; exact (Tuple.sort x).symm.injective hij
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact ⟨Tuple.sort x j, hj, (Tuple.sort x).symm_apply_apply j⟩
          rw [hbij]
          exact hcard.symm
        change MeasurableSet {x : Fin T → ℝ | x (Tuple.sort x k) < c}
        rw [hiff]
        have hcard_meas : Measurable (fun x : Fin T → ℝ ↦
            (Finset.univ.filter (fun t : Fin T ↦ x t < c)).card) := by
          have hsum : (fun x : Fin T → ℝ ↦
              (Finset.univ.filter (fun t : Fin T ↦ x t < c)).card) =
              fun x ↦ ∑ t : Fin T, if x t < c then (1 : ℕ) else 0 := by
            ext x; rw [Finset.card_filter]
          rw [hsum]
          refine Finset.measurable_sum _ fun t _ ↦ ?_
          exact Measurable.ite (measurableSet_lt (measurable_pi_apply t) measurable_const)
            measurable_const measurable_const
        exact hcard_meas measurableSet_Ioi
      have h1 := hord ⟨(T - 1) / 2,
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt hT Nat.zero_lt_one)⟩
      have h2 := hord ⟨T / 2, Nat.div_lt_self hT (by decide)⟩
      exact (h1.add h2).div_const 2
    exact hmed_fin.comp (Measurable.of_eval fun t ↦
      (measurable_algSAEstimator A p).comp (Measurable.of_eval fun j ↦ hmeas t j))
  set E : Set Ω := {ω | A p p - ε ≤ algSA1Estimator A (fun t j ↦ u t j ω) p ∧
    algSA1Estimator A (fun t j ↦ u t j ω) p ≤ A p p + ε}
  have hE_meas : MeasurableSet E := hmed_meas measurableSet_Icc
  have hsub_tail :
      Eᶜ ⊆ {ω | ∑ t : Fin T, Y t ω - ∑ t : Fin T, ∫ ω', Y t ω' ∂P ≤ -((T : ℝ) / 4)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq] at hω
    rw [algSA1Estimator_def] at hω
    have hnot_gt : ¬ (T < 2 * (Finset.univ.filter (fun t : Fin T ↦
        A p p - ε ≤ algSAEstimator A (fun j ↦ u t j ω) p ∧
        algSAEstimator A (fun j ↦ u t j ω) p ≤ A p p + ε)).card) :=
      fun hgt ↦ hω (medianReal_mem_Icc_of_two_mul_card_gt hT _ hgt)
    have hcard_le : (Finset.univ.filter (fun t : Fin T ↦
        A p p - ε ≤ algSAEstimator A (fun j ↦ u t j ω) p ∧
        algSAEstimator A (fun j ↦ u t j ω) p ≤ A p p + ε)).card ≤ T / 2 := by
      omega
    have hsumY_eq : ∑ t : Fin T, Y t ω =
        ((Finset.univ.filter (fun t : Fin T ↦
          A p p - ε ≤ algSAEstimator A (fun j ↦ u t j ω) p ∧
          algSAEstimator A (fun j ↦ u t j ω) p ≤ A p p + ε)).card : ℝ) := by
      simp only [Y, φ, I, Set.indicator_apply, Set.mem_Icc, Finset.sum_boole]
    have hsumY_le : ∑ t : Fin T, Y t ω ≤ (T : ℝ) / 2 := by
      rw [hsumY_eq]
      have hcast : ((Finset.univ.filter (fun t : Fin T ↦
          A p p - ε ≤ algSAEstimator A (fun j ↦ u t j ω) p ∧
          algSAEstimator A (fun j ↦ u t j ω) p ≤ A p p + ε)).card : ℝ) ≤ ((T / 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard_le
      have hdiv : ((T / 2 : ℕ) : ℝ) ≤ (T : ℝ) / 2 := Nat.cast_div_le
      linarith
    have hexp_ge : (3 : ℝ) / 4 * (T : ℝ) ≤ ∑ t : Fin T, ∫ ω', Y t ω' ∂P := by
      calc (3 : ℝ) / 4 * (T : ℝ) = ∑ _t : Fin T, ((3 : ℝ) / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ t : Fin T, ∫ ω', Y t ω' ∂P := Finset.sum_le_sum fun t _ ↦ hblock_prob t
    simp only [Set.mem_ofPred_eq]
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hhoeff := hoeffding_sum_le hind_Y (a := fun _ ↦ (0 : ℝ)) (b := fun _ ↦ (1 : ℝ))
    Finset.univ (fun t _ ↦ (hY_meas t).aemeasurable)
    (fun t _ ↦ ae_of_all P (hY_Icc t)) (by positivity : (0 : ℝ) < (T : ℝ) / 4)
  have hsum_ba : ∑ _t : Fin T, ((1 : ℝ) - 0) ^ 2 = (T : ℝ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_ba] at hhoeff
  have hexp_le_δ : Real.exp (-2 * ((T : ℝ) / 4) ^ 2 / (T : ℝ)) ≤ δ := by
    have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
    have hsimp : -2 * ((T : ℝ) / 4) ^ 2 / (T : ℝ) = -((T : ℝ) / 8) := by
      field_simp [hT0]; ring
    rw [hsimp]
    have hlog : -((T : ℝ) / 8) ≤ Real.log δ := by
      have hlog1 : Real.log (1 / δ) = -Real.log δ := by simp
      rw [hlog1] at hT_ge
      linarith
    calc Real.exp (-((T : ℝ) / 8)) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hlog
      _ = δ := Real.exp_log hδ0
  have hcompl_le : P.real Eᶜ ≤ δ :=
    (measureReal_mono hsub_tail).trans (hhoeff.trans hexp_le_δ)
  exact one_sub_le_probReal_of_compl_le hE_meas.nullMeasurableSet hcompl_le

end Papers.arxiv_2506_15360

end
