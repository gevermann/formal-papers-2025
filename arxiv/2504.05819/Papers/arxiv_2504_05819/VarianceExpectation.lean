module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Papers.arxiv_2504_05819.ErrorDecomp
public import Papers.arxiv_2504_05819.SmallBallGramBound

/-!
# Expectation Bounds for Variance, Tikhonov Bias, and Projection Tails (Section 3)

This module proves the measurability and $L^2$ expectation estimates used in Theorem 3.1:
* `expected_varianceTerm_sq_le`: $\mathbb{E}[\mathcal{V}^2] \le \sigma^2
  \mathbb{E}[\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0]$ (eq. (3.3)).
* `expected_designInv_zero_le`: $\mathbb{E}[\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1}
  \mathbf{e}_0] \le \frac{2-\delta^2}{1-\delta^2} \frac{c_2}{n P[X_1 \in \mathcal{N}]}
  \exp(8 c_1 (K - 1)) J^{(8 c_1 + 2)(K - 1)}$ combining Lemmas 3.1 and 3.2.
* `expected_biasRegTerm_sq_le`: $\mathbb{E}[\mathcal{B}_1^2]$ upper bound (eq. (3.7)/(3.9)).
* `tail_sq_sum_integrable_and_integral`: expectation of the tail projection squared norms in
  terms of $\sum_{m=0}^\infty \langle \varphi_{J+m}, \Gamma_{\mathcal{N}} \varphi_{J+m} \rangle$.

## Source correspondence

* Section 3 (`main.tex`, lines 171–174, 246–251, 265–267): eq. (3.3) and eq. (3.7)/(3.9).
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset Matrix MatrixOrder

namespace Papers.arxiv_2504_05819

section VarianceExpectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem measurable_monomialVal_ve (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (k : Fin J → ℕ)
    [MeasurableSpace H] [OpensMeasurableSpace H] :
    Measurable (fun y : H ↦ monomialVal x φ J y k) := by
  simp_rw [monomialVal_def]
  refine Finset.measurable_prod _ fun l _ ↦ ?_
  have hcont : Continuous (fun y : H ↦ ⟪y - x, φ l.val⟫_ℝ ^ k l) :=
    ((continuous_id.sub continuous_const).inner continuous_const).pow (k l)
  exact hcont.measurable

private theorem measurable_designInv_weight [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} {m : MeasurableSpace Ω}
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ)
    (X : Fin n → Ω → H) (hX : ∀ i : Fin n, Measurable[m] (X i)) (j : Fin n) :
    Measurable[m] (fun ω ↦
      (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j ω) *
        dotProduct (zeroIndexVec J K hK)
          ((designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ *ᵥ
            fun k : multiIndexSet J K ↦ monomialVal x φ J (X j ω) k.1)) := by
  let _ : MeasurableSpace Ω := m
  refine ((measurable_const.indicator (measurableSet_localBall x δ)).comp (hX j)).mul ?_
  refine Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_
  refine Finset.measurable_sum _ fun k' _ ↦
    (measurable_designInv_entry x φ J K δ X hX k k').mul ?_
  exact (measurable_monomialVal_ve x φ J k'.1).comp (hX j)

private theorem abs_designInv_weight_le_one (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (j : Fin n) :
    |(localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) *
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
          fun k : multiIndexSet J K ↦ monomialVal x φ J (X j) k.1)| ≤ 1 := by
  set w : Fin n → ℝ := fun i ↦
    (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X i) *
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
          fun k : multiIndexSet J K ↦ monomialVal x φ J (X i) k.1)
  have hw_sq_le_sum : w j ^ 2 ≤ ∑ i : Fin n, w i ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ j)
  have hsum_eq : ∑ i : Fin n, w i ^ 2 =
      ∑ i : Fin n, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X i) *
        (dotProduct (zeroIndexVec J K hK)
          ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
            fun k : multiIndexSet J K ↦ monomialVal x φ J (X i) k.1)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : X i ∈ localBall x δ <;> simp [w, hi]
  have hq_le := quadForm_designMatrix_inv_le x φ J K hK δ X
  have hdot1 := dotProduct_zeroIndexVec_designInv_le_one x φ J K hK δ X
  have hw_sq1 : w j ^ 2 ≤ 1 := by linarith
  nlinarith [abs_nonneg (w j), sq_abs (w j)]

private theorem varianceTerm_eq_sum_weights (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) (ε : Fin n → ℝ) :
    varianceTerm x φ J K hK δ X ε =
      ∑ j : Fin n,
        ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j) *
          dotProduct (zeroIndexVec J K hK)
            ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ
              fun k : multiIndexSet J K ↦ monomialVal x φ J (X j) k.1)) * ε j := by
  rw [varianceTerm_def]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  conv_lhs => arg 2; ext k'; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : X j ∈ localBall x δ
  · simp only [hj, indicator_of_mem, one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
  · simp [hj]

/-- Integrability of the squared stochastic error term $\mathcal{V}^2$ when regression errors have
finite second moments. -/
theorem integrable_varianceTerm_sq [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ)
    (X : Fin n → Ω → H) (ε : Fin n → Ω → ℝ)
    (hX : ∀ j : Fin n, Measurable (X j))
    (hε_int : ∀ j j' : Fin n, Integrable (fun ω ↦ ε j ω * ε j' ω) P) :
    Integrable (fun ω ↦ (varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω)) ^ 2) P := by
  let w : Fin n → Ω → ℝ := fun j ω ↦
    (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j ω) *
      dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ *ᵥ
          fun k : multiIndexSet J K ↦ monomialVal x φ J (X j ω) k.1)
  have hw_meas : ∀ j : Fin n, Measurable (w j) := fun j ↦
    measurable_designInv_weight x φ J K hK δ X hX j
  have hV_rep : (fun ω ↦ (varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω)) ^ 2) =
      fun ω ↦ ∑ j : Fin n, ∑ j' : Fin n, (w j ω * w j' ω) * (ε j ω * ε j' ω) := by
    ext ω
    rw [varianceTerm_eq_sum_weights, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
  rw [hV_rep]
  refine MeasureTheory.integrable_finsetSum _ fun j _ ↦
    MeasureTheory.integrable_finsetSum _ fun j' _ ↦ ?_
  refine (hε_int j j').bdd_mul (c := 1) ((hw_meas j).mul (hw_meas j')).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_designInv_weight_le_one x φ J K hK δ (fun i ↦ X i ω) j
  have h2 := abs_designInv_weight_le_one x φ J K hK δ (fun i ↦ X i ω) j'
  calc
    |w j ω| * |w j' ω| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- Expected squared stochastic error bound
$\mathbb{E}[\mathcal{V}^2] \le \sigma^2 \mathbb{E}[\mathbf{e}_0^\dagger
(\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0]$ (Section 3, eq. (3.3)). -/
theorem expected_varianceTerm_sq_le [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ)
    (X : Fin n → Ω → H) (ε : Fin n → Ω → ℝ) (σ : ℝ)
    (hX : ∀ j : Fin n, Measurable (X j))
    (hε_int : ∀ j j' : Fin n, Integrable (fun ω ↦ ε j ω * ε j' ω) P)
    (hε_uncorr : ∀ j j' : Fin n, j ≠ j' →
      P[fun ω ↦ ε j ω * ε j' ω |
        ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] =ᵐ[P] 0)
    (hε_var : ∀ j : Fin n,
      P[fun ω ↦ (ε j ω) ^ 2 |
        ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    (∫ ω, (varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω)) ^ 2 ∂P) ≤
      σ ^ 2 * ∫ ω, dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ (fun j ↦ X j ω) + tikhonovMatrix J K)⁻¹ *ᵥ
          zeroIndexVec J K hK) ∂P := by
  have hint_res : Integrable (fun ω ↦ dotProduct (zeroIndexVec J K hK)
      ((designMatrix x φ J K δ (fun j ↦ X j ω) + tikhonovMatrix J K)⁻¹ *ᵥ
        zeroIndexVec J K hK)) P :=
    integrable_designInv_zero P x φ hK δ X hX
  let mX : MeasurableSpace Ω := ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›
  have hmX_le : mX ≤ mΩ := iSup_le fun i ↦ (hX i).comap_le
  have hX_mX : ∀ i : Fin n, Measurable[mX] (X i) := fun i ↦
    measurable_iff_comap_le.mpr (le_iSup (fun r ↦ MeasurableSpace.comap (X r) _) i)
  set e0 := zeroIndexVec J K hK
  let A : Ω → Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ :=
    fun ω ↦ (designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹
  let w : Fin n → Ω → ℝ := fun j ω ↦
    (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j ω) *
      dotProduct e0 (A ω *ᵥ fun k : multiIndexSet J K ↦ monomialVal x φ J (X j ω) k.1)
  have hw_mX : ∀ j : Fin n, Measurable[mX] (w j) := fun j ↦
    measurable_designInv_weight x φ J K hK δ X hX_mX j
  have hw_meas : ∀ j : Fin n, Measurable[mΩ] (w j) := fun j ↦ (hw_mX j).mono hmX_le le_rfl
  have hw_bdd : ∀ j : Fin n, ∀ ω, |w j ω| ≤ 1 := fun j ω ↦
    abs_designInv_weight_le_one x φ J K hK δ (fun i ↦ X i ω) j
  have hint_prod : ∀ j j' : Fin n,
      Integrable (fun ω ↦ (w j ω * w j' ω) * (ε j ω * ε j' ω)) P := by
    intro j j'
    refine (hε_int j j').bdd_mul (c := 1) ((hw_meas j).mul (hw_meas j')).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |w j ω| * |w j' ω| ≤ 1 * 1 := mul_le_mul (hw_bdd j ω) (hw_bdd j' ω) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hcross_zero : ∀ j j' : Fin n, j ≠ j' →
      (∫ ω, (w j ω * w j' ω) * (ε j ω * ε j' ω) ∂P) = 0 := by
    intro j j' hne
    rw [← MeasureTheory.integral_condExp hmX_le]
    have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left
      ((hw_mX j).mul (hw_mX j')).stronglyMeasurable (hint_prod j j') (hε_int j j')
    have hae : P[(fun ω ↦ (w j ω * w j' ω) * (ε j ω * ε j' ω)) | mX] =ᵐ[P] 0 := by
      filter_upwards [hpull, hε_uncorr j j' hne] with ω h1 h2
      have h1' : P[(fun ω ↦ (w j ω * w j' ω) * (ε j ω * ε j' ω)) | mX] ω =
          (w j ω * w j' ω) * P[(fun ω ↦ ε j ω * ε j' ω) | mX] ω := h1
      have h2' : P[(fun ω ↦ ε j ω * ε j' ω) | mX] ω = 0 := h2
      rw [h1', h2', mul_zero]
      rfl
    exact integral_eq_zero_of_ae hae
  have hw_sq_int : ∀ j : Fin n, Integrable (fun ω ↦ w j ω ^ 2) P := by
    intro j
    refine Integrable.of_bound ((hw_meas j).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    nlinarith [hw_bdd j ω, abs_nonneg (w j ω), sq_abs (w j ω)]
  have hdiag_le : ∀ j : Fin n,
      (∫ ω, (w j ω * w j ω) * (ε j ω * ε j ω) ∂P) ≤ σ ^ 2 * ∫ ω, w j ω ^ 2 ∂P := by
    intro j
    rw [← MeasureTheory.integral_condExp hmX_le]
    have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left
      ((hw_mX j).mul (hw_mX j)).stronglyMeasurable (hint_prod j j) (hε_int j j)
    have hce_mono :
        (∫ ω, P[(fun ω ↦ (w j ω * w j ω) * (ε j ω * ε j ω)) | mX] ω ∂P) ≤
        ∫ ω, (w j ω * w j ω) * σ ^ 2 ∂P := by
      refine integral_mono_ae integrable_condExp (((hw_sq_int j).mul_const (σ ^ 2)).congr
        (Filter.Eventually.of_forall fun ω ↦ by ring)) ?_
      filter_upwards [hpull, hε_var j] with ω h1 h2
      have h1' : P[(fun ω ↦ (w j ω * w j ω) * (ε j ω * ε j ω)) | mX] ω =
          (w j ω * w j ω) * P[(fun ω ↦ ε j ω * ε j ω) | mX] ω := h1
      have h2' : P[(fun ω ↦ ε j ω * ε j ω) | mX] ω ≤ σ ^ 2 := by
        simpa only [sq] using h2
      rw [h1']
      exact mul_le_mul_of_nonneg_left h2' (mul_self_nonneg _)
    calc
      (∫ ω, P[(fun ω ↦ (w j ω * w j ω) * (ε j ω * ε j ω)) | mX] ω ∂P)
        ≤ ∫ ω, (w j ω * w j ω) * σ ^ 2 ∂P := hce_mono
      _ = σ ^ 2 * ∫ ω, w j ω ^ 2 ∂P := by
          rw [integral_mul_const, mul_comm]
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
  have hV_sq_eq :
      (∫ ω, (varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω)) ^ 2 ∂P) =
      ∑ j : Fin n, ∫ ω, (w j ω * w j ω) * (ε j ω * ε j ω) ∂P := by
    have hexp : (fun ω ↦ (varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω)) ^ 2) =
        fun ω ↦ ∑ j : Fin n, ∑ j' : Fin n, (w j ω * w j' ω) * (ε j ω * ε j' ω) := by
      ext ω
      rw [varianceTerm_eq_sum_weights x φ J K hK δ, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
    rw [hexp, MeasureTheory.integral_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun j' _ ↦ hint_prod j j']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j' _ ↦ hint_prod j j',
      Finset.sum_eq_single j]
    · intro j' _ hjne
      exact hcross_zero j j' (Ne.symm hjne)
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  calc
    (∫ ω, (varianceTerm x φ J K hK δ (fun j ↦ X j ω) (fun j ↦ ε j ω)) ^ 2 ∂P)
      = ∑ j : Fin n, ∫ ω, (w j ω * w j ω) * (ε j ω * ε j ω) ∂P := hV_sq_eq
    _ ≤ ∑ j : Fin n, σ ^ 2 * ∫ ω, w j ω ^ 2 ∂P := Finset.sum_le_sum fun j _ ↦ hdiag_le j
    _ = σ ^ 2 * ∫ ω, ∑ j : Fin n, w j ω ^ 2 ∂P := by
        rw [← Finset.mul_sum, ← MeasureTheory.integral_finsetSum _ fun j _ ↦ hw_sq_int j]
    _ ≤ σ ^ 2 * ∫ ω, dotProduct e0 (A ω *ᵥ e0) ∂P := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono (MeasureTheory.integrable_finsetSum _ fun j _ ↦ hw_sq_int j)
            hint_res fun ω ↦ ?_) (sq_nonneg σ)
        have hsum_ind : ∑ j : Fin n, w j ω ^ 2 =
            ∑ j : Fin n, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X j ω) *
              (dotProduct e0
                (A ω *ᵥ fun k : multiIndexSet J K ↦ monomialVal x φ J (X j ω) k.1)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : X j ω ∈ localBall x δ <;> simp [w, hj]
        rw [hsum_ind]
        exact quadForm_designMatrix_inv_le x φ J K hK δ (fun i ↦ X i ω)

/-- Expectation bound on the $(0, 0)$ inverse regularized design entry combining Lemmas 3.1
and 3.2. -/
theorem expected_designInv_zero_le [MeasurableSpace H]
    [OpensMeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (x : H) (φ : HilbertBasis ℕ ℝ H) {J K n : ℕ}
    (hJ : 2 ≤ J) (hK : 1 ≤ K) (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ)
    (hnorm_meas : Measurable normLam)
    (hnorm_zero : ∀ v, normLam v = 0 → v = 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (X : Fin n → Ω → H) (X₁ : Ω → H)
    (hX : ∀ j : Fin n, Measurable (X j)) (hX₁ : Measurable X₁)
    (hident : ∀ j : Fin n, IdentDistrib (X j) X₁ P P)
    (hindep : Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P)
    (hcond : HasCondRadialDensityBound P normLam x φ δ X₁ c₁ c₂)
    (hM_pd : (popDesignMatrix P x φ J K δ X₁).PosDef)
    (hball : 0 < P.real (X₁ ⁻¹' localBall x δ)) :
    Integrable (fun ω ↦ dotProduct (zeroIndexVec J K hK)
      ((designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ *ᵥ
        zeroIndexVec J K hK)) P ∧
      (∫ ω, dotProduct (zeroIndexVec J K hK)
        ((designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ *ᵥ
          zeroIndexVec J K hK) ∂P) ≤
        ((2 - δ ^ 2) / (1 - δ ^ 2)) * c₂ *
          (Real.exp (8 * c₁ * ((K : ℝ) - 1)) *
            (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1))) /
          ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1δ_pos : 0 < 1 - δ ^ 2 := by nlinarith
  have h2δ_pos : 0 < 2 - δ ^ 2 := by nlinarith
  set κδ : ℝ := (2 - δ ^ 2) / (1 - δ ^ 2)
  set e0 := zeroIndexVec J K hK
  let q0 : Ω → ℝ := fun ω ↦ dotProduct e0
    ((designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ *ᵥ e0)
  have hq0_int : Integrable q0 P := integrable_designInv_zero P x φ hK δ X hX
  refine ⟨hq0_int, ?_⟩
  have hL32 := expected_inv_design_add_tikhonov_le P x φ J K hK hn hδ0 hδ1
    X X₁ hX hident hindep hM_pd
  have hL31 := invDesignZeroEntry_le P hJ hK normLam hnorm_meas hnorm_zero x φ δ X₁ hX₁
    hc₁ hc₂ hcond hM_pd hball
  calc
    (∫ ω, q0 ω ∂P) ≤ κδ * (n : ℝ)⁻¹ * invDesignZeroEntry P x φ J K hK δ X₁ := hL32
    _ ≤ κδ * (n : ℝ)⁻¹ *
          (c₂ * Real.exp (8 * c₁ * ((K : ℝ) - 1)) * (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1)) /
            P.real (X₁ ⁻¹' localBall x δ)) := by gcongr
    _ = κδ * c₂ *
          (Real.exp (8 * c₁ * ((K : ℝ) - 1)) * (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1))) /
          ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) := by ring

/-- Expected squared Tikhonov bias bound (Section 3, eq. (3.7)/(3.9)):
$\mathbb{E}[\mathcal{B}_1^2] \le \frac{2-\delta^2}{1-\delta^2} \frac{u_0}{n}
\sum_{d < \beta} \frac{J^d}{d!^2} \|g^{(d)}(x)\|^2$. -/
theorem expected_biasRegTerm_sq_le [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) {J K β n : ℕ}
    (hK : 1 ≤ K) (hβK : β ≤ K) (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (X : Fin n → Ω → H) (X₁ : Ω → H)
    (hX : ∀ j : Fin n, Measurable (X j))
    (hident : ∀ j : Fin n, IdentDistrib (X j) X₁ P P)
    (hindep : Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P)
    (hM_pd : (popDesignMatrix P x φ J K δ X₁).PosDef) :
    Integrable (fun ω ↦ (biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2) P ∧
      (∫ ω, (biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 ∂P) ≤
        ((2 - δ ^ 2) / (1 - δ ^ 2)) * (n : ℝ)⁻¹ *
          invDesignZeroEntry P x φ J K hK δ X₁ *
          (∑ d ∈ Finset.range β,
            (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) := by
  set S_bias : ℝ := ∑ d ∈ Finset.range β,
    (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2
  set e0 := zeroIndexVec J K hK
  let q0 : Ω → ℝ := fun ω ↦ dotProduct e0
    ((designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ *ᵥ e0)
  have hq0_int : Integrable q0 P := integrable_designInv_zero P x φ hK δ X hX
  have hB1_meas : Measurable (fun ω ↦ biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β) := by
    simp_rw [biasRegTerm_def]
    refine Measurable.neg (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun k' _ ↦
      (measurable_designInv_entry x φ J K δ X hX k k').mul measurable_const
  have hB1_pt : ∀ ω, (biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 ≤ q0 ω * S_bias :=
    fun ω ↦ biasRegTerm_sq_le g x φ J K hK δ (fun j ↦ X j ω) hβK
  have hB1_sq_int : Integrable (fun ω ↦ (biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2) P := by
    refine (hq0_int.mul_const S_bias).mono' (hB1_meas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hB1_pt ω
  refine ⟨hB1_sq_int, ?_⟩
  have hL32 := expected_inv_design_add_tikhonov_le P x φ J K hK hn hδ0 hδ1
    X X₁ hX hident hindep hM_pd
  have hS_bias_nonneg : 0 ≤ S_bias := Finset.sum_nonneg fun _ _ ↦ by positivity
  calc
    (∫ ω, (biasRegTerm g x φ J K hK δ (fun j ↦ X j ω) β) ^ 2 ∂P)
      ≤ ∫ ω, q0 ω * S_bias ∂P := integral_mono hB1_sq_int (hq0_int.mul_const S_bias) hB1_pt
    _ = (∫ ω, q0 ω ∂P) * S_bias := integral_mul_const S_bias q0
    _ ≤ (((2 - δ ^ 2) / (1 - δ ^ 2)) * (n : ℝ)⁻¹ * invDesignZeroEntry P x φ J K hK δ X₁) *
          S_bias := mul_le_mul_of_nonneg_right hL32 hS_bias_nonneg

/-- Measurability of the infinite squared-coordinate projection tail
$\sum_{m=0}^\infty \langle y - x, \varphi_{J+m} \rangle^2$ as a function of `y : H`. -/
theorem tail_sq_sum_measurable [MeasurableSpace H] [OpensMeasurableSpace H]
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) :
    Measurable (fun y : H ↦ ∑' m : ℕ, ⟪y - x, φ (J + m)⟫_ℝ ^ 2) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N : ℕ ↦ fun y : H ↦ ∑ m ∈ Finset.range N, ⟪y - x, φ (J + m)⟫_ℝ ^ 2)
    (fun N ↦ Finset.measurable_sum _ fun m _ ↦
      (((continuous_id.sub continuous_const).inner continuous_const).pow 2).measurable)
    (tendsto_pi_nhds.mpr fun y ↦ ?_)
  exact (summable_inner_basis_tail_sq φ J (y - x)).hasSum.tendsto_sum_nat

/-- Integrability and exact expectation of the localized squared-coordinate projection tail in
terms of the conditional covariance operator $\Gamma_{\mathcal{N}}$. -/
theorem tail_sq_sum_integrable_and_integral [CompleteSpace H] [MeasurableSpace H]
    [OpensMeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) {δ : ℝ} (X₁ : Ω → H)
    (hX₁ : Measurable X₁) :
    Integrable (fun ω ↦ (localBall x δ).indicator
      (fun _ ↦ ∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) (X₁ ω)) P ∧
      (∫ ω, (localBall x δ).indicator
        (fun _ ↦ ∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) (X₁ ω) ∂P) =
        P.real (X₁ ⁻¹' localBall x δ) *
          ∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ := by
  have hint_cov : IntegrableOn (fun ω ↦ outerProdOp (X₁ ω - x) (X₁ ω - x))
      (X₁ ⁻¹' localBall x δ) P :=
    integrableOn_outerProdOp_localBall P x δ hX₁ φ
  have hsumm_cov : Summable fun m : ℕ ↦ ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ :=
    summable_inner_condCovOp_basis_tail P x δ hX₁ φ J
  have hS_ball : MeasurableSet (X₁ ⁻¹' localBall x δ) := hX₁ (measurableSet_localBall x δ)
  set pBall : ℝ := P.real (X₁ ⁻¹' localBall x δ)
  let c_cov : ℕ → ℝ := fun m ↦ ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ
  have hterm_meas : ∀ m : ℕ, Measurable (fun ω ↦ ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) := fun m ↦
    (((continuous_id.sub continuous_const).inner continuous_const).pow 2).measurable.comp hX₁
  have hterm_int : ∀ m : ℕ, IntegrableOn (fun ω ↦ ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2)
      (X₁ ⁻¹' localBall x δ) P := by
    intro m
    have h1 : IntegrableOn (fun ω ↦ ⟪φ (J + m), outerProdOp (X₁ ω - x) (X₁ ω - x) (φ (J + m))⟫_ℝ)
        (X₁ ⁻¹' localBall x δ) P :=
      ContinuousLinearMap.integrable_comp (innerSL ℝ (φ (J + m)))
        (hint_cov.apply_continuousLinearMap (φ (J + m)))
    refine h1.congr_fun (fun ω _ ↦ ?_) hS_ball
    exact inner_outerProdOp_self (X₁ ω - x) (φ (J + m))
  have hterm_val : ∀ m : ℕ,
      (∫ ω in X₁ ⁻¹' localBall x δ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2 ∂P) = pBall * c_cov m := by
    intro m
    dsimp only [pBall, c_cov]
    rw [inner_condCovOp_basis P x δ hX₁ φ (J + m)]
    by_cases hp : P.real (X₁ ⁻¹' localBall x δ) = 0
    · have hnull : P (X₁ ⁻¹' localBall x δ) = 0 := by
        have hlt : P (X₁ ⁻¹' localBall x δ) < ⊤ := measure_lt_top P _
        simpa [Measure.real, ENNReal.toReal_eq_zero_iff, hlt.ne] using hp
      simp [hp, hnull]
    · field_simp [hp]
  have hcov_nonneg : ∀ m : ℕ, 0 ≤ c_cov m := by
    intro m
    dsimp only [c_cov]
    rw [inner_condCovOp_basis P x δ hX₁ φ (J + m)]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg hS_ball fun _ _ ↦ sq_nonneg _)
  have htsum_eq : ∀ ω,
      ENNReal.ofReal (∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) =
        ∑' m : ℕ, ENNReal.ofReal (⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) := fun ω ↦
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (summable_inner_basis_tail_sq φ J (X₁ ω - x))
  have hterm_lint : ∀ m : ℕ,
      (∫⁻ ω in X₁ ⁻¹' localBall x δ, ENNReal.ofReal (⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) ∂P) =
        ENNReal.ofReal (pBall * c_cov m) := by
    intro m
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hterm_int m)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hterm_val m]
  have hlint_eq :
      (∫⁻ ω in X₁ ⁻¹' localBall x δ, ENNReal.ofReal (∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) ∂P) =
        ENNReal.ofReal (pBall * ∑' m : ℕ, c_cov m) := by
    simp_rw [htsum_eq]
    rw [lintegral_tsum (fun m ↦ (hterm_meas m).ennreal_ofReal.aemeasurable)]
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg measureReal_nonneg (hcov_nonneg m)) (hsumm_cov.const_smul pBall),
      tsum_mul_left]
  have hind_eq :
      (fun ω ↦ (localBall x δ).indicator (fun _ ↦ ∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) (X₁ ω)) =
        (X₁ ⁻¹' localBall x δ).indicator (fun ω ↦ ∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) := by
    ext ω
    by_cases hω : X₁ ω ∈ localBall x δ <;> simp [hω]
  have hint_on : IntegrableOn (fun ω ↦ ∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2)
      (X₁ ⁻¹' localBall x δ) P := by
    refine ⟨((tail_sq_sum_measurable x φ J).comp hX₁).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hnn : (∫⁻ ω in X₁ ⁻¹' localBall x δ,
        ‖∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2‖ₑ ∂P) =
        ∫⁻ ω in X₁ ⁻¹' localBall x δ,
          ENNReal.ofReal (∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
    rw [hnn, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · rw [hind_eq]
    exact hint_on.integrable_indicator hS_ball
  · rw [hind_eq, MeasureTheory.integral_indicator hS_ball]
    have hRHS_nonneg : 0 ≤ pBall * ∑' m : ℕ, c_cov m :=
      mul_nonneg measureReal_nonneg (tsum_nonneg hcov_nonneg)
    have h1 := congr_arg ENNReal.toReal hlint_eq
    have h2 : (∫⁻ ω in X₁ ⁻¹' localBall x δ,
        ENNReal.ofReal (∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2) ∂P) =
        ENNReal.ofReal (∫ ω in X₁ ⁻¹' localBall x δ,
          ∑' m : ℕ, ⟪X₁ ω - x, φ (J + m)⟫_ℝ ^ 2 ∂P) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on
        (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)).symm
    rw [h2, ENNReal.toReal_ofReal (setIntegral_nonneg hS_ball fun _ _ ↦ tsum_nonneg fun _ ↦
      sq_nonneg _), ENNReal.toReal_ofReal hRHS_nonneg] at h1
    exact h1

end VarianceExpectation

end Papers.arxiv_2504_05819
