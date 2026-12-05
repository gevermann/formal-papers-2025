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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2504_05819.Estimator

/-!
# Population Design Matrix and Variational Characterization of $u_0$

This module defines the population design Gram matrix
$\mathcal{M}_n = \mathbb{E}[\mathbf{1}_{\mathcal{N}}(X_1)\xi_{1;\bullet}\xi_{1;\bullet}^\dagger]$
(eq. (3.3)) and establishes its symmetry, positive semidefiniteness, expectation identity
$\mathbb{E}[\mathcal{M}] = n \mathcal{M}_n$, and the variational realization of
$u_0 = \mathbf{e}_0^\dagger \mathcal{M}_n^{-1} \mathbf{e}_0$.

## Main declarations

* `Papers.arxiv_2504_05819.popDesignMatrix`: population design Gram matrix $\mathcal{M}_n$.
* `Papers.arxiv_2504_05819.popDesignMatrix_isSymm`: symmetry of $\mathcal{M}_n$.
* `Papers.arxiv_2504_05819.popDesignMatrix_posSemidef`: positive semidefiniteness of
  $\mathcal{M}_n$.
* `Papers.arxiv_2504_05819.integrable_localBall_monomialVal_mul`: integrability of local-ball
  monomial Gram products.
* `Papers.arxiv_2504_05819.expected_designMatrix_eq_nsmul`: $\mathbb{E}[\mathcal{M}_{k, k'}] =
  n (\mathcal{M}_n)_{k, k'}$ for identically distributed covariates.
* `Papers.arxiv_2504_05819.invDesignZeroEntry`: $u_0 = \mathbf{e}_0^\dagger \mathcal{M}_n^{-1}
  \mathbf{e}_0$.
* `Papers.arxiv_2504_05819.invDesignZeroEntry_pos`: positivity $0 < u_0$ when $\mathcal{M}_n$ is
  positive definite.
* `Papers.arxiv_2504_05819.exists_coeff_eq_inv_invDesignZeroEntry`: variational realization of
  $u_0^{-1} = \alpha^\dagger \mathcal{M}_n \alpha$ with $\alpha_0 = 1$.

## Source correspondence

* Section 3 (`main.tex`, lines 175–189) & Section 5 (`main.tex`, lines 367–374): all
  declarations in this module.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Matrix Finset

namespace Papers.arxiv_2504_05819

section PopDesignMatrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Population design Gram matrix
$(\mathcal{M}_n)_{k, k'} = \mathbb{E}[\mathbf{1}_{\mathcal{N}(x, \delta)}(X_1)
\xi_{1; k} \xi_{1; k'}]$ (eq. (3.3)). -/
def popDesignMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (δ : ℝ) (X₁ : Ω → H) :
    Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ :=
  fun k k' ↦
    ∫ ω, (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω) ∂P

/-- Definitional unfolding of `popDesignMatrix`. -/
theorem popDesignMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (δ : ℝ) (X₁ : Ω → H) :
    popDesignMatrix P x φ J K δ X₁ =
      fun k k' ↦
        ∫ ω, (localBall x δ).indicator
          (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω) ∂P := by
  rfl

/-- Entry evaluation of `popDesignMatrix`. -/
@[simp, grind =]
theorem popDesignMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (δ : ℝ) (X₁ : Ω → H)
    (k k' : multiIndexSet J K) :
    popDesignMatrix P x φ J K δ X₁ k k' =
      ∫ ω, (localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω) ∂P := by
  rfl

/-- Symmetry of the population design Gram matrix. -/
theorem popDesignMatrix_isSymm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (δ : ℝ) (X₁ : Ω → H) :
    (popDesignMatrix P x φ J K δ X₁).IsSymm := by
  ext k k'
  simp only [Matrix.transpose_apply, popDesignMatrix_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : X₁ ω ∈ localBall x δ
  · simp [hω, mul_comm]
  · simp [hω]

/-- Quadratic and bilinear form identity for `popDesignMatrix` in terms of `localPolyEval`. -/
theorem dotProduct_popDesignMatrix_mulVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (δ : ℝ) (X₁ : Ω → H)
    (hint : ∀ k k' : multiIndexSet J K,
      Integrable (fun ω ↦ (localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω)) P)
    (u v : multiIndexSet J K → ℝ) :
    dotProduct u (popDesignMatrix P x φ J K δ X₁ *ᵥ v) =
      ∫ ω, (localBall x δ).indicator
        (fun _ ↦ localPolyEval x φ J K u (X₁ ω) * localPolyEval x φ J K v (X₁ ω)) (X₁ ω) ∂P := by
  simp only [dotProduct, Matrix.mulVec, popDesignMatrix_apply, Finset.mul_sum]
  have hint_prod : ∀ k k' : multiIndexSet J K,
      Integrable (fun ω ↦ u k * ((localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1)
        (X₁ ω) * v k')) P := fun k k' ↦ by
    simpa [mul_assoc] using ((hint k k').mul_const (v k')).const_mul (u k)
  have hterm : ∀ k k' : multiIndexSet J K,
      u k * ((∫ ω, (localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω) ∂P) *
        v k') =
      ∫ ω, u k * ((localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1)
        (X₁ ω) * v k') ∂P := fun k k' ↦ by
    rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  simp_rw [hterm, ← MeasureTheory.integral_finsetSum _ fun k' _ ↦ hint_prod _ k']
  rw [← MeasureTheory.integral_finsetSum _ fun k _ ↦
    MeasureTheory.integrable_finsetSum _ fun k' _ ↦ hint_prod k k']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : X₁ ω ∈ localBall x δ
  · simp only [hω, indicator_of_mem, localPolyEval_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
  · simp [hω]

/-- Positive semidefiniteness of the population design Gram matrix. -/
theorem popDesignMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (δ : ℝ) (X₁ : Ω → H)
    (hint : ∀ k k' : multiIndexSet J K,
      Integrable (fun ω ↦ (localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω)) P) :
    (popDesignMatrix P x φ J K δ X₁).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext k k'
    simp only [Matrix.conjTranspose_apply, star_trivial, popDesignMatrix_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : X₁ ω ∈ localBall x δ
    · simp [hω, mul_comm]
    · simp [hω]
  · simp only [star_trivial]
    rw [dotProduct_popDesignMatrix_mulVec P x φ J K δ X₁ hint]
    refine integral_nonneg fun ω ↦ ?_
    by_cases hω : X₁ ω ∈ localBall x δ
    · simp [hω, mul_self_nonneg]
    · simp [hω]

private theorem measurable_monomialVal (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (k : Fin J → ℕ)
    [MeasurableSpace H] [OpensMeasurableSpace H] :
    Measurable (fun y : H ↦ monomialVal x φ J y k) := by
  simp_rw [monomialVal_def]
  refine Finset.measurable_prod _ fun l _ ↦ ?_
  have hcont : Continuous (fun y : H ↦ ⟪y - x, φ l.val⟫_ℝ ^ k l) :=
    ((continuous_id.sub continuous_const).inner continuous_const).pow (k l)
  exact hcont.measurable

/-- Integrability of local-ball Gram monomial products for any `AEMeasurable` covariate `X₁` under a
finite measure. -/
theorem integrable_localBall_monomialVal_mul_of_aemeasurable
    [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (δ : ℝ)
    {X₁ : Ω → H} (hX₁ : AEMeasurable X₁ P) (k k' : multiIndexSet J K) :
    Integrable (fun ω ↦ (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω)) P := by
  let f : H → ℝ := fun y ↦ (localBall x δ).indicator
    (fun _ ↦ monomialVal x φ J y k.1 * monomialVal x φ J y k'.1) y
  have hf_meas : Measurable f :=
    ((measurable_monomialVal x φ J k.1).mul (measurable_monomialVal x φ J k'.1)).indicator
      (measurableSet_localBall x δ)
  refine Integrable.of_bound (hf_meas.comp_aemeasurable hX₁).aestronglyMeasurable
    ((max 1 δ) ^ (2 * K)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : X₁ ω ∈ localBall x δ
  · simp only [hω, indicator_of_mem, Real.norm_eq_abs, abs_mul]
    have hm_le : ∀ m : multiIndexSet J K,
        |monomialVal x φ J (X₁ ω) m.1| ≤ (max 1 δ) ^ K := by
      intro m
      rw [monomialVal_def]
      simp_rw [Finset.abs_prod, abs_pow]
      have hcs : ∀ l : Fin J, |⟪X₁ ω - x, φ l.val⟫_ℝ| ≤ max 1 δ := fun l ↦ by
        calc
          |⟪X₁ ω - x, φ l.val⟫_ℝ|
            ≤ ‖X₁ ω - x‖ * ‖φ l.val‖ := abs_real_inner_le_norm _ _
          _ = ‖X₁ ω - x‖ := by rw [φ.orthonormal.1 l.val, mul_one]
          _ ≤ δ := mem_localBall_iff.mp hω
          _ ≤ max 1 δ := le_max_right 1 δ
      calc
        ∏ l : Fin J, |⟪X₁ ω - x, φ l.val⟫_ℝ| ^ (m.1 l)
          ≤ ∏ l : Fin J, (max 1 δ) ^ (m.1 l) := by
              gcongr with l _
              exact hcs l
        _ = (max 1 δ) ^ (multiIndexDeg m.1) := by
              rw [Finset.prod_pow_eq_pow_sum, multiIndexDeg_def]
        _ ≤ (max 1 δ) ^ K :=
            pow_le_pow_right₀ (le_max_left 1 δ) ((mem_multiIndexSet_iff.mp m.2).le)
    calc
      |monomialVal x φ J (X₁ ω) k.1| * |monomialVal x φ J (X₁ ω) k'.1|
        ≤ (max 1 δ) ^ K * (max 1 δ) ^ K :=
            mul_le_mul (hm_le k) (hm_le k') (abs_nonneg _) (by positivity)
      _ = (max 1 δ) ^ (2 * K) := by rw [← pow_add, two_mul]
  · simp only [hω, indicator_of_notMem, not_false_eq_true, norm_zero]
    positivity

/-- Integrability of local-ball Gram monomial products for any measurable covariate `X₁` under a
finite measure. -/
theorem integrable_localBall_monomialVal_mul
    [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (δ : ℝ)
    {X₁ : Ω → H} (hX₁ : Measurable X₁) (k k' : multiIndexSet J K) :
    Integrable (fun ω ↦ (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω)) P :=
  integrable_localBall_monomialVal_mul_of_aemeasurable P x φ J K δ hX₁.aemeasurable k k'

/-- Integrability of local-ball Gram monomial products for `X₁` deduced from `IdentDistrib` and
`1 ≤ n` under a finite measure. -/
theorem integrable_localBall_monomialVal_mul_of_identDistrib
    [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    {X : Fin n → Ω → H} {X₁ : Ω → H}
    (hident : ∀ j : Fin n, IdentDistrib (X j) X₁ P P) (k k' : multiIndexSet J K) :
    Integrable (fun ω ↦ (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω)) P :=
  integrable_localBall_monomialVal_mul_of_aemeasurable P x φ J K δ
    (hident ⟨0, hn⟩).aemeasurable_snd k k'

/-- Entrywise expectation of the empirical design matrix equals $n \mathcal{M}_n$ when
$X_0, \ldots, X_{n-1}$ are identically distributed with law `X₁`. -/
theorem expected_designMatrix_eq_nsmul [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (δ : ℝ)
    (X : Fin n → Ω → H) (X₁ : Ω → H)
    (hident : ∀ j : Fin n, IdentDistrib (X j) X₁ P P)
    (k k' : multiIndexSet J K) :
    (∫ ω, designMatrix x φ J K δ (fun j ↦ X j ω) k k' ∂P) =
      (n : ℝ) * popDesignMatrix P x φ J K δ X₁ k k' := by
  by_cases hn : n = 0
  · subst hn
    simp [designMatrix_def]
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hint := integrable_localBall_monomialVal_mul_of_identDistrib P x φ J K hn_pos δ hident
    let f : H → ℝ := fun y ↦ (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J y k.1 * monomialVal x φ J y k'.1) y
    have hf_meas : Measurable f :=
      ((measurable_monomialVal x φ J k.1).mul (measurable_monomialVal x φ J k'.1)).indicator
        (measurableSet_localBall x δ)
    have hcomp : ∀ j : Fin n, IdentDistrib (f ∘ X j) (f ∘ X₁) P P := fun j ↦
      (hident j).comp hf_meas
    have hint_j : ∀ j : Fin n, Integrable (fun ω ↦ f (X j ω)) P := fun j ↦
      (hcomp j).integrable_iff.mpr (hint k k')
    simp only [designMatrix_def, popDesignMatrix_apply]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_j j]
    change ∑ i, ∫ a, (f ∘ X i) a ∂P = _
    rw [Finset.sum_congr rfl fun j _ ↦ (hcomp j).integral_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

/-- Leading inverse diagonal entry $u_0 = \mathbf{e}_0^\dagger \mathcal{M}_n^{-1} \mathbf{e}_0$
(eq. (3.3)). -/
def invDesignZeroEntry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (X₁ : Ω → H) : ℝ :=
  dotProduct (zeroIndexVec J K hK)
    ((popDesignMatrix P x φ J K δ X₁)⁻¹ *ᵥ zeroIndexVec J K hK)

/-- Definitional unfolding of `invDesignZeroEntry`. -/
theorem invDesignZeroEntry_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (X₁ : Ω → H) :
    invDesignZeroEntry P x φ J K hK δ X₁ =
      dotProduct (zeroIndexVec J K hK)
        ((popDesignMatrix P x φ J K δ X₁)⁻¹ *ᵥ zeroIndexVec J K hK) := by
  rfl

/-- Positivity of $u_0 = \mathbf{e}_0^\dagger \mathcal{M}_n^{-1} \mathbf{e}_0$ when
$\mathcal{M}_n$ is positive definite. -/
theorem invDesignZeroEntry_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (X₁ : Ω → H)
    (hM : (popDesignMatrix P x φ J K δ X₁).PosDef) :
    0 < invDesignZeroEntry P x φ J K hK δ X₁ := by
  have he0 : zeroIndexVec J K hK ≠ 0 := by
    intro h0
    have := congr_fun h0 ⟨0, zero_mem_multiIndexSet hK⟩
    simp at this
  simpa [invDesignZeroEntry] using hM.inv.dotProduct_mulVec_pos he0

/-- Variational realization of $u_0^{-1} = \alpha^\dagger \mathcal{M}_n \alpha$ with
$\alpha_0 = 1$, achieved at $\alpha = u_0^{-1} \mathcal{M}_n^{-1} \mathbf{e}_0$. -/
theorem exists_coeff_eq_inv_invDesignZeroEntry {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (hK : 1 ≤ K) (δ : ℝ)
    (X₁ : Ω → H) (hM : (popDesignMatrix P x φ J K δ X₁).PosDef) :
    ∃ α : multiIndexSet J K → ℝ,
      α ⟨0, zero_mem_multiIndexSet hK⟩ = 1 ∧
      dotProduct α (popDesignMatrix P x φ J K δ X₁ *ᵥ α) =
        (invDesignZeroEntry P x φ J K hK δ X₁)⁻¹ := by
  set M := popDesignMatrix P x φ J K δ X₁
  set e0 := zeroIndexVec J K hK
  set u := M⁻¹ *ᵥ e0
  set u0 := invDesignZeroEntry P x φ J K hK δ X₁
  have hu0_pos : 0 < u0 := invDesignZeroEntry_pos P x φ J K hK δ X₁ hM
  have hu0_ne : u0 ≠ 0 := hu0_pos.ne'
  have hMu : M *ᵥ u = e0 := by
    simp only [u, Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
      Matrix.one_mulVec]
  have he0_u : dotProduct e0 u = u0 := rfl
  have hu_0 : u ⟨0, zero_mem_multiIndexSet hK⟩ = u0 := by
    have hdot : dotProduct e0 u = u ⟨0, zero_mem_multiIndexSet hK⟩ := by
      simp [e0, zeroIndexVec_def]
    exact hdot.symm.trans he0_u
  refine ⟨u0⁻¹ • u, ?_, ?_⟩
  · simp [hu_0, inv_mul_cancel₀ hu0_ne]
  · simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hMu]
    rw [dotProduct_comm, he0_u]
    field_simp [hu0_ne]

end PopDesignMatrix

end Papers.arxiv_2504_05819
