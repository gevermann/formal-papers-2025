module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24544.Concentration
public import Papers.arxiv_2509_24544.GradientFlow

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quenched Linearization Regime and Deterministic Trajectory Bounds

Formalizes the deterministic quenched lazy-training regime (Assumption 5, lines 1520–1527) and
non-asymptotic linearization bounds
(Theorem B.9, lines 1528–1546, Appendix E lines 2464–2614) of Mosig,
Agazzi, and Trevisan (`arXiv:2509.24544v1`) under standard Lean axioms:
`IsQuenchedLinearizationRegime`, `abs_shallowNet_sub_linearizedNet_le`,
`norm_shallowNetVec_sub_linearizedNetVec_le`, `quenched_norm_paramFlow_sub_init_le`,
`quenched_norm_shallowNetVec_sub_sq_le`, `quenched_symmLamMin_div_four_le`,
`quenched_frobenius_empiricalNTKMatrix_sub_le`, `quenched_norm_shallowNetVec_sub_linParamFlow_le`,
`quenched_norm_paramFlow_sub_linParamFlow_le`, `quenched_abs_shallowNet_sub_linearizedNet_le`, and
`quenched_linearization_bounds`.

Source discrepancy notes (`arXiv:2509.24544v1`): in lines 2482–2486, bounding Euclidean Jacobian
action
`‖J_t v‖ ≥ ‖J_0 v‖ - ‖J_t - J_0‖_F ‖v‖` directly avoids mixing `\sigma_{\min}` with `\lambda_{\min}`
and yields `\lambda_{\min}(k_t) ≥ \lambda_{\min}(k_0)/4`; in lines 2563–2567 and `(1541)`, `(1544)`,
using `\exp(-\lambda_{\min} t)` restores the omitted `1/\lambda_{\min}` factor in `r_t`, and
splitting `\theta_t - \overline{\theta}_t` in parameter space removes `\sigma_{\max}` completely,
giving `10 L(\mathcal{X}) / \sigma_{\min}^3 · ‖f_0 - y‖^2`.
-/

public section
open Filter MeasureTheory Matrix Set Topology WithLp
open scoped Matrix.Norms.Frobenius NNReal RealInnerProductSpace
namespace Papers.arxiv_2509_24544

/-! ### 1. Quenched Lazy-Training Regime -/
section Regime
variable {n₀ n₁ n : ℕ}
/-- Deterministic quenched lazy-training regime around `θ₀`: `1 ≤ n`, positive-definite initial
empirical NTK `k₀`, and `4 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖f₀ - y‖ < symmLamMin k₀`. -/
def IsQuenchedLinearizationRegime (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) : Prop :=
  1 ≤ n ∧ (empiricalNTKMatrix Φ Φ' 𝒳 θ₀).PosDef ∧
    4 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ <
      symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
theorem isQuenchedLinearizationRegime_def (Φ Φ' : ℝ → ℝ) (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (y : EuclideanSpace ℝ (Fin n)) (θ₀ : ParamSpace n₀ n₁) :
    IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀ = (1 ≤ n ∧ (empiricalNTKMatrix Φ Φ' 𝒳 θ₀).PosDef ∧
      4 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ <
        symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) := by rfl
@[simp] theorem isQuenchedLinearizationRegime_iff (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) :
    IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀ ↔ 1 ≤ n ∧ (empiricalNTKMatrix Φ Φ' 𝒳 θ₀).PosDef ∧
      4 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ <
        symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) := Iff.rfl
namespace IsQuenchedLinearizationRegime
variable {Φ Φ' : ℝ → ℝ} {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
  {y : EuclideanSpace ℝ (Fin n)} {θ₀ : ParamSpace n₀ n₁}
/-- Nonempty training-set size `1 ≤ n` in the quenched linearization regime. -/
theorem hn (h : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) : 1 ≤ n := h.1
/-- Positive definiteness of the initial empirical NTK matrix in the quenched regime. -/
theorem posDef (h : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) :
    (empiricalNTKMatrix Φ Φ' 𝒳 θ₀).PosDef := h.2.1
/-- Strict spectral dominance inequality in the quenched linearization regime. -/
theorem bound (h : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) :
    4 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ <
      symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) := h.2.2
/-- Strict positivity of the smallest initial empirical NTK eigenvalue in the quenched regime. -/
theorem symmLamMin_pos (h : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) :
    0 < symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) :=
  (posDef_iff_symmLamMin_pos (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) h.hn).mp h.posDef
/-- Strict positivity of the smallest initial Jacobian singular value in the quenched regime. -/
theorem sqrt_symmLamMin_pos (h : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) :
    0 < Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) := Real.sqrt_pos.mpr h.symmLamMin_pos
end IsQuenchedLinearizationRegime
end Regime

/-! ### 2. Second-Order Taylor Remainder and Jacobian Perturbation Bounds -/
section TaylorRemainder
variable {n₀ n₁ n : ℕ}
private lemma norm_le_half_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {C : ℝ} (hg0 : g 0 = 0) (hg : ∀ τ : ℝ, HasDerivAt g (g' τ) τ)
    (hbd : ∀ τ ∈ Ico (0 : ℝ) 1, ‖g' τ‖ ≤ C * τ) : ‖g 1‖ ≤ (1 / 2 : ℝ) * C := by
  have hB : ∀ τ : ℝ, HasDerivAt (fun u ↦ (1 / 2 : ℝ) * C * u ^ 2) (C * τ) τ := fun τ ↦
    ((hasDerivAt_pow 2 τ).const_mul ((1 / 2 : ℝ) * C)).congr_deriv (by ring)
  simpa [mul_one] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun τ _ ↦ (hg τ).continuousAt.continuousWithinAt) (fun τ _ ↦ (hg τ).hasDerivWithinAt)
    (by simp [hg0]) hB hbd (right_mem_Icc.mpr zero_le_one)
/-- Pointwise second-order Taylor remainder bound between `shallowNet Φ x θ` and
`linearizedNet Φ Φ' x θ₀ θ` around `θ₀`, with sharp factor `1 / 2`. -/
theorem abs_shallowNet_sub_linearizedNet_le {Φ Φ' : ℝ → ℝ} (hΦ : IsBoundedLipActivation Φ Φ')
    (x : EuclideanSpace ℝ (Fin n₀)) (θ₀ θ : ParamSpace n₀ n₁) :
    |shallowNet Φ x θ - linearizedNet Φ Φ' x θ₀ θ| ≤
      (1 / 2 : ℝ) * anchoredJacLip Φ Φ' x θ₀ * ‖θ - θ₀‖ ^ 2 := by
  let δ := θ - θ₀
  let g := fun τ : ℝ ↦
    shallowNet Φ x (θ₀ + τ • δ) - shallowNet Φ x θ₀ - τ * ⟪shallowNetGrad Φ Φ' x θ₀, δ⟫
  let g' := fun τ : ℝ ↦ ⟪shallowNetGrad Φ Φ' x (θ₀ + τ • δ) - shallowNetGrad Φ Φ' x θ₀, δ⟫
  have hg : ∀ τ : ℝ, HasDerivAt g (g' τ) τ := fun τ ↦ by
    have hseg : HasDerivAt (fun u : ℝ ↦ θ₀ + u • δ) δ τ := by
      simpa [one_smul] using ((hasDerivAt_id' τ).smul_const δ).const_add θ₀
    have hnet := (hasFDerivAt_shallowNet hΦ.hasDerivAt x (θ₀ + τ • δ)).comp_hasDerivAt τ hseg
    have hlin : HasDerivAt (fun u : ℝ ↦ u * ⟪shallowNetGrad Φ Φ' x θ₀, δ⟫)
        ⟪shallowNetGrad Φ Φ' x θ₀, δ⟫ τ := by
      simpa using (hasDerivAt_id' τ).mul_const ⟪shallowNetGrad Φ Φ' x θ₀, δ⟫
    exact ((hnet.sub_const (shallowNet Φ x θ₀)).fun_sub hlin).congr_deriv
      (by simp only [g', innerSL_apply_apply, inner_sub_left])
  have hle := norm_le_half_of_hasDerivAt (C := anchoredJacLip Φ Φ' x θ₀ * ‖δ‖ ^ 2)
    (by simp [g]) hg fun τ hτ ↦ by
      rw [Real.norm_eq_abs]
      have h1 := abs_real_inner_le_norm
        (shallowNetGrad Φ Φ' x (θ₀ + τ • δ) - shallowNetGrad Φ Φ' x θ₀) δ
      have h2 := norm_shallowNetGrad_sub_le_anchoredJacLip hΦ x (θ₀ + τ • δ) θ₀
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1] at h2
      exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg δ)).trans_eq (by ring))
  rw [show g 1 = shallowNet Φ x θ - linearizedNet Φ Φ' x θ₀ θ by
    simp only [g, δ, one_smul, one_mul, add_sub_cancel, linearizedNet_def]; ring,
    Real.norm_eq_abs] at hle; exact hle.trans_eq (by simp only [δ]; ring)
/-- Dataset-vector second-order Taylor remainder bound between `shallowNetVec Φ 𝒳 θ` and
`linearizedNetVec Φ Φ' 𝒳 θ₀ θ` around `θ₀`, with sharp factor `1 / 2`. -/
theorem norm_shallowNetVec_sub_linearizedNetVec_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ₀ θ : ParamSpace n₀ n₁) : ‖shallowNetVec Φ 𝒳 θ - linearizedNetVec Φ Φ' 𝒳 θ₀ θ‖ ≤
      (1 / 2 : ℝ) * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖θ - θ₀‖ ^ 2 := by
  let δ := θ - θ₀; let v₀ := Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)ᵀ δ
  let G := fun τ : ℝ ↦ shallowNetVec Φ 𝒳 (θ₀ + τ • δ) - shallowNetVec Φ 𝒳 θ₀ - τ • v₀
  let G' := fun τ : ℝ ↦ Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ₀ + τ • δ))ᵀ δ - v₀
  have hG : ∀ τ : ℝ, HasDerivAt G (G' τ) τ := fun τ ↦ by
    have hseg : HasDerivAt (fun u : ℝ ↦ θ₀ + u • δ) δ τ := by
      simpa [one_smul] using ((hasDerivAt_id' τ).smul_const δ).const_add θ₀
    have hvec := (hasFDerivAt_shallowNetVec hΦ.hasDerivAt 𝒳 (θ₀ + τ • δ)).comp_hasDerivAt τ hseg
    have hlin : HasDerivAt (fun u : ℝ ↦ u • v₀) v₀ τ := by
      simpa [one_smul] using (hasDerivAt_id' τ).smul_const v₀
    exact ((hvec.sub_const (shallowNetVec Φ 𝒳 θ₀)).fun_sub hlin).congr_deriv rfl
  have hle := norm_le_half_of_hasDerivAt (C := anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖δ‖ ^ 2)
    (by simp [G]) hG fun τ hτ ↦ by
      have hsq : ‖G' τ‖ ^ 2 ≤ (∑ i : Fin n,
          ‖shallowNetGrad Φ Φ' (𝒳 i) (θ₀ + τ • δ) - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ ^ 2) *
            ‖δ‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [show (G' τ).ofLp i =
            ⟪shallowNetGrad Φ Φ' (𝒳 i) (θ₀ + τ • δ) - shallowNetGrad Φ Φ' (𝒳 i) θ₀, δ⟫ by
          simp only [G', v₀, WithLp.ofLp_sub, Pi.sub_apply,
            toEuclideanLin_datasetJacobianMatrix_transpose, inner_sub_left], ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sqrt_sq (norm_nonneg δ)] at hsqrt
      have hjac := sqrt_sum_norm_shallowNetGrad_sub_sq_le_anchoredDatasetJacLip hΦ 𝒳 (θ₀ + τ • δ) θ₀
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1] at hjac
      exact hsqrt.trans ((mul_le_mul_of_nonneg_right hjac (norm_nonneg δ)).trans_eq (by ring))
  rw [show G 1 = shallowNetVec Φ 𝒳 θ - linearizedNetVec Φ Φ' 𝒳 θ₀ θ by
    simp only [G, v₀, δ, one_smul, add_sub_cancel, linearizedNetVec_eq_add_toEuclideanLin]; abel]
    at hle; exact hle.trans_eq (by simp only [δ]; ring)
private lemma norm_datasetJacobianMatrix_sub_mul_le {Φ Φ' : ℝ → ℝ}
    (hΦ : IsBoundedLipActivation Φ Φ') (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀))
    (θ θ₀ : ParamSpace n₀ n₁) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ) v -
        Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀) v‖ ≤
      anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖θ - θ₀‖ * ‖v‖ := by
  rw [show Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ) v -
      Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀) v =
      ∑ i : Fin n, v.ofLp i • (shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀) by
    rw [toEuclideanLin_datasetJacobianMatrix, toEuclideanLin_datasetJacobianMatrix,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm]
  have htri : ‖∑ i : Fin n,
      v.ofLp i • (shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀)‖ ≤
      ∑ i : Fin n, |v.ofLp i| * ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin n ↦ |v.ofLp i|)
    (fun i : Fin n ↦ ‖shallowNetGrad Φ Φ' (𝒳 i) θ - shallowNetGrad Φ Φ' (𝒳 i) θ₀‖)
  rw [show Real.sqrt (∑ i : Fin n, |v.ofLp i| ^ 2) = ‖v‖ by
    simp_rw [sq_abs, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg v)]] at hcs
  exact htri.trans (hcs.trans ((mul_le_mul_of_nonneg_left
    (sqrt_sum_norm_shallowNetGrad_sub_sq_le_anchoredDatasetJacLip hΦ 𝒳 θ θ₀)
    (norm_nonneg v)).trans_eq (by ring)))
private lemma inner_datasetJacobianMatrix_eq_transpose (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ η : ParamSpace n₀ n₁)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪η, Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ) v⟫ =
      ⟪Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ)ᵀ η, v⟫ := by
  rw [toEuclideanLin_datasetJacobianMatrix, inner_sum]
  simp only [inner_smul_right, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    toEuclideanLin_datasetJacobianMatrix_transpose]; exact Finset.sum_congr rfl fun i _ ↦
    congrArg (v.ofLp i * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
private lemma norm_datasetJacobianMatrix_mul_le_sqrt_symmLamMax (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ : ParamSpace n₀ n₁) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ) v‖ ≤
      Real.sqrt (symmLamMax (empiricalNTKMatrix Φ Φ' 𝒳 θ)) * ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim v 0]; simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hpsd : ((datasetJacobianMatrix Φ Φ' 𝒳 θ)ᵀ * datasetJacobianMatrix Φ Φ' 𝒳 θ).PosSemidef :=
      Matrix.posSemidef_transpose_mul_self _
    have hle := Matrix.norm_toEuclideanLin_le_sqrt_eigenvalues₀_zero_mul_norm hpsd v
    rw [show hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        symmLamMax (empiricalNTKMatrix Φ Φ' 𝒳 θ) by
      rw [symmLamMax_of_isSymm (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ) hn]
      congr 1; exact datasetJacobianMatrix_transpose_mul_self Φ Φ' 𝒳 θ] at hle
    exact hle
private lemma norm_datasetJacobianMatrix_transpose_mul_le_sqrt_symmLamMax (Φ Φ' : ℝ → ℝ)
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (θ η : ParamSpace n₀ n₁) :
    ‖Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ)ᵀ η‖ ≤
      Real.sqrt (symmLamMax (empiricalNTKMatrix Φ Φ' 𝒳 θ)) * ‖η‖ := by
  set w := Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ)ᵀ η
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))
    rw [← sq, ← real_inner_self_eq_norm_sq, ← inner_datasetJacobianMatrix_eq_transpose Φ Φ' 𝒳 θ η w]
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (norm_datasetJacobianMatrix_mul_le_sqrt_symmLamMax Φ Φ' 𝒳 θ w) (norm_nonneg η)).trans_eq
      (by ring))
end TaylorRemainder

/-! ### 3. Bootstrap, Exponential Residual Decay, and Parameter Excursion -/
section Bootstrap
variable {n₀ n₁ n : ℕ} {Φ Φ' : ℝ → ℝ} {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
  {y : EuclideanSpace ℝ (Fin n)} {θ₀ : ParamSpace n₀ n₁}
private lemma half_sqrt_symmLamMin_mul_le_norm_jacobian (hΦ : IsBoundedLipActivation Φ Φ')
    {θ : ParamSpace n₀ n₁} (hstep : anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖θ - θ₀‖ ≤
      Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) / 2) (v : EuclideanSpace ℝ (Fin n)) :
    (Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) / 2) * ‖v‖ ≤
      ‖Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ) v‖ := by
  set J₀ := datasetJacobianMatrix Φ Φ' 𝒳 θ₀; set J := datasetJacobianMatrix Φ Φ' 𝒳 θ
  have hlow : Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) * ‖v‖ ≤
      ‖Matrix.toEuclideanLin J₀ v‖ := by
    rw [← datasetJacobianMatrix_transpose_mul_self Φ Φ' 𝒳 θ₀]
    exact sqrt_symmLamMin_mul_norm_le J₀ v
  have hdiff := (norm_datasetJacobianMatrix_sub_mul_le hΦ 𝒳 θ θ₀ v).trans
    (mul_le_mul_of_nonneg_right hstep (norm_nonneg v))
  have htri := norm_le_norm_sub_add (Matrix.toEuclideanLin J₀ v) (Matrix.toEuclideanLin J v)
  rw [norm_sub_rev] at htri; linarith
private lemma hasDerivWithinAt_residual_sq (hΦ : IsBoundedLipActivation Φ Φ')
    (𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)) (y : EuclideanSpace ℝ (Fin n))
    (θ₀ : ParamSpace n₀ n₁) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u ↦ ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ u) - y‖ ^ 2)
      (-2 * ‖empiricalRiskGrad Φ Φ' 𝒳 y (paramFlow Φ Φ' 𝒳 y θ₀ s)‖ ^ 2) (Ici s) s := by
  rw [show (fun u ↦ ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ u) - y‖ ^ 2) =
      fun u ↦ 2 * empiricalRisk Φ 𝒳 y (paramFlow Φ Φ' 𝒳 y θ₀ u) by
    funext u; simp [empiricalRisk_def]]; exact (((hasFDerivAt_empiricalRisk hΦ.hasDerivAt 𝒳 y
    (paramFlow Φ Φ' 𝒳 y θ₀ s)).comp_hasDerivWithinAt s
      ((hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ hs).mono (Ici_subset_Ici.mpr hs))).const_mul
        2).congr_deriv (by simp [innerSL_apply_apply])
private lemma local_residual_sq_le_of_step (hΦ : IsBoundedLipActivation Φ Φ') {T : ℝ} (hT : 0 ≤ T)
    (hstep : ∀ s ∈ Ico 0 T, anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖paramFlow Φ Φ' 𝒳 y θ₀ s - θ₀‖ ≤
        Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) / 2) :
    ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ T) - y‖ ^ 2 ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 *
        Real.exp (-(symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) / 2) * T) := by
  set lam := symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
  have hlam0 : 0 ≤ lam := posSemidef_imp_symmLamMin_nonneg (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
  let θ := paramFlow Φ Φ' 𝒳 y θ₀; let E := fun s ↦ ‖shallowNetVec Φ 𝒳 (θ s) - y‖ ^ 2
  let F := fun s ↦ Real.exp ((lam / 2) * s) * E s
  let F' := fun s ↦ Real.exp ((lam / 2) * s) *
    ((lam / 2) * E s - 2 * ‖empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖ ^ 2)
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((((continuous_shallowNetVec hΦ.continuous 𝒳).sub
        continuous_const).norm.pow 2).comp_continuousOn
        ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self))
  have hF_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt F (F' s) (Ici s) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp ((lam / 2) * u))
        (Real.exp ((lam / 2) * s) * (lam / 2)) (Ici s) s :=
      (((hasDerivAt_id' s).const_mul (lam / 2)).exp.congr_deriv
        (by simp [mul_comm])).hasDerivWithinAt
    exact (hexp.mul (hasDerivWithinAt_residual_sq hΦ 𝒳 y θ₀ hs.1)).congr_deriv
      (by simp only [F', E, θ]; ring)
  have hle := image_le_of_deriv_right_le_deriv_boundary hF_cont hF_deriv
    (B := fun _ ↦ E 0) (B' := fun _ ↦ 0) (by simp [F]) continuousOn_const
    (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (E 0)) (fun s hs ↦ by
      have hcoerc := half_sqrt_symmLamMin_mul_le_norm_jacobian hΦ (hstep s hs)
        (shallowNetVec Φ 𝒳 (θ s) - y)
      rw [← empiricalRiskGrad_eq_toEuclideanLin] at hcoerc
      have hsq := pow_le_pow_left₀ (by positivity) hcoerc 2
      rw [mul_pow, div_pow, Real.sq_sqrt hlam0] at hsq
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by dsimp only [E]; linarith)) (right_mem_Icc.mpr hT)
  rw [show E 0 = ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 by simp [E, θ]] at hle
  calc E T = F T * Real.exp (-(lam / 2) * T) := by
        simp only [F]; rw [mul_comm (Real.exp _) (E T), mul_assoc, ← Real.exp_add]; simp
    _ ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * Real.exp (-(lam / 2) * T) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
private lemma local_paramFlow_sub_init_le_of_step (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {T : ℝ} (hT : 0 ≤ T)
    (hstep : ∀ s ∈ Ico 0 T, anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖paramFlow Φ Φ' 𝒳 y θ₀ s - θ₀‖ ≤
        Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) / 2) :
    ‖paramFlow Φ Φ' 𝒳 y θ₀ T - θ₀‖ ≤
      2 / Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set σMin := Real.sqrt (symmLamMin k₀)
  have hσ_pos : 0 < σMin := hreg.sqrt_symmLamMin_pos; set σMax := Real.sqrt (symmLamMax k₀)
  set M : ℝ := σMax + σMin / 2; have hM0 : 0 ≤ M := by positivity
  let θ := paramFlow Φ Φ' 𝒳 y θ₀; let r := fun s ↦ shallowNetVec Φ 𝒳 (θ s) - y
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let denom : ℝ := 2 / σMin + M * T + 1; have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ := δ / denom; have hε_pos : 0 < ε := div_pos hδ hdenom_pos
  let ψ := fun s ↦ Real.sqrt (‖r s‖ ^ 2 + ε ^ 2)
  let ψ' := fun s ↦ -‖empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖ ^ 2 / ψ s
  have hψ_pos : ∀ s : ℝ, 0 < ‖r s‖ ^ 2 + ε ^ 2 := fun s ↦ by positivity
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := Real.continuous_sqrt.comp_continuousOn
    (((((continuous_shallowNetVec hΦ.continuous 𝒳).sub continuous_const).norm.pow 2).add
      continuous_const).comp_continuousOn
      ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self))
  have hψ_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt ψ (ψ' s) (Ici s) s := fun s hs ↦
    (((hasDerivWithinAt_residual_sq hΦ 𝒳 y θ₀ hs.1).add_const (ε ^ 2)).sqrt
      (hψ_pos s).ne').congr_deriv (by simp only [ψ', ψ]; ring)
  let B := fun s ↦ (2 / σMin) * (ψ 0 - ψ s) + M * ε * s
  let B' := fun s ↦ (2 / σMin) * (‖empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖ ^ 2 / ψ s) + M * ε
  have hB_cont : ContinuousOn B (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_const.sub hψ_cont)).add
      (continuousOn_const.mul continuousOn_id)
  have hB_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt B (B' s) (Ici s) s := fun s hs ↦ by
    have h1 := ((hasDerivWithinAt_const s (Ici s) (ψ 0)).sub (hψ_deriv s hs)).const_mul (2 / σMin)
    have h2 : HasDerivWithinAt (fun u : ℝ ↦ M * ε * u) (M * ε) (Ici s) s := by
      simpa using ((hasDerivAt_id' s).const_mul (M * ε)).hasDerivWithinAt
    exact (h1.fun_add h2).congr_deriv (by simp only [B', ψ']; ring)
  have hθ_cont : ContinuousOn (fun s ↦ θ s - θ₀) (Icc 0 T) :=
    ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self).sub continuousOn_const
  have hθ_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ θ u - θ₀) (-empiricalRiskGrad Φ Φ' 𝒳 y (θ s)) (Ici s) s :=
    fun s hs ↦ ((hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ hs.1).mono
      (Ici_subset_Ici.mpr hs.1)).sub_const θ₀
  have hbd : ∀ s ∈ Ico 0 T, ‖-empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖ ≤ B' s := fun s hs ↦ by
    rw [norm_neg]; set a := ‖empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖; set b := ‖r s‖
    have hψs_pos : 0 < ψ s := Real.sqrt_pos.mpr (hψ_pos s)
    have hcoerc : (σMin / 2) * b ≤ a := by
      have hc := half_sqrt_symmLamMin_mul_le_norm_jacobian hΦ (hstep s hs) (r s)
      rwa [← empiricalRiskGrad_eq_toEuclideanLin] at hc
    have hup : a ≤ M * b := by
      have htri := norm_le_norm_sub_add
        (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ s)) (r s))
        (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀) (r s))
      have h0 := norm_datasetJacobianMatrix_mul_le_sqrt_symmLamMax Φ Φ' 𝒳 θ₀ (r s)
      have h1 := (norm_datasetJacobianMatrix_sub_mul_le hΦ 𝒳 (θ s) θ₀ (r s)).trans
        (mul_le_mul_of_nonneg_right (hstep s hs) (norm_nonneg (r s)))
      have ha_eq : a = ‖Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ s)) (r s)‖ := by
        simp only [a, r, empiricalRiskGrad_eq_toEuclideanLin]
      dsimp only [b, M, σMax, k₀] at h0 h1 ⊢; linarith
    have hb_le_ψ : b ≤ ψ s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
    have hψ_le : ψ s ≤ b + ε := Real.sqrt_le_iff.mpr
      ⟨by positivity [norm_nonneg (r s)], by nlinarith [norm_nonneg (r s), hε_pos.le]⟩
    have ha_mul_b : a * b ≤ (2 / σMin) * a ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (show (σMin / 2) * (a * b) ≤ a ^ 2 by
        nlinarith [norm_nonneg (empiricalRiskGrad Φ Φ' 𝒳 y (θ s))]) (by positivity : 0 ≤ 2 / σMin)
      rwa [show (2 / σMin) * ((σMin / 2) * (a * b)) = a * b by field_simp [hσ_pos.ne']] at h2
    have ha_div : a * ε ≤ M * ε * ψ s := by nlinarith [mul_le_mul_of_nonneg_left hb_le_ψ hM0]
    have hmul_ψ : a * ψ s ≤ (2 / σMin) * a ^ 2 + M * ε * ψ s := by
      nlinarith [mul_le_mul_of_nonneg_left hψ_le (norm_nonneg (empiricalRiskGrad Φ Φ' 𝒳 y (θ s)))]
    exact ((le_div_iff₀ hψs_pos).mpr hmul_ψ).trans_eq
      (by dsimp only [B', a]; field_simp [hψs_pos.ne'])
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hθ_cont hθ_deriv
    (by simp [θ, B]) hB_cont hB_deriv hbd (right_mem_Icc.mpr hT)
  have hψ0_le : ψ 0 ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [show r 0 = shallowNetVec Φ 𝒳 θ₀ - y by simp [r, θ]]
    nlinarith [norm_nonneg (shallowNetVec Φ 𝒳 θ₀ - y), hε_pos.le]
  have hBT_le : B T ≤ 2 / σMin * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ + (2 / σMin + M * T) * ε := by
    dsimp only [B]
    have := mul_le_mul_of_nonneg_left (show ψ 0 - ψ T ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ + ε by
      linarith [Real.sqrt_nonneg (‖r T‖ ^ 2 + ε ^ 2)]) (by positivity : (0 : ℝ) ≤ 2 / σMin)
    linarith
  have hε_lt : (2 / σMin + M * T) * ε ≤ δ := by
    dsimp only [ε, denom]; rw [← mul_div_assoc, div_le_iff₀ hdenom_pos]; nlinarith [hδ.le]
  linarith
private lemma global_step_bound (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {t : ℝ} (ht : 0 ≤ t) :
    anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀‖ ≤
      Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) / 2 := by
  set L_X := anchoredDatasetJacLip Φ Φ' 𝒳 θ₀; set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀
  set σMin := Real.sqrt (symmLamMin k₀); have hσ_pos : 0 < σMin := hreg.sqrt_symmLamMin_pos
  let g : ℝ → ℝ := fun s ↦ L_X * ‖paramFlow Φ Φ' 𝒳 y θ₀ s - θ₀‖
  by_contra hnot; push Not at hnot
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    continuousOn_const.mul (((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self).sub
      continuousOn_const).norm
  let S : Set ℝ := Icc 0 t ∩ g ⁻¹' Ici (σMin / 2)
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩; let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S :=
    (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht, le_rfl⟩, hnot.le⟩ hS_bdd
  have ht₁_ge : σMin / 2 ≤ g t₁ := ht₁_mem.2
  have hIco : ∀ s ∈ Ico 0 t₁, g s ≤ σMin / 2 := fun s hs ↦ by
    by_contra hgt; push Not at hgt
    exact hs.2.not_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hgt.le⟩)
  have hprod : g t₁ ≤ L_X * (2 / σMin * ‖shallowNetVec Φ 𝒳 θ₀ - y‖) :=
    mul_le_mul_of_nonneg_left (local_paramFlow_sub_init_le_of_step hΦ hreg ht₁_mem.1.1 hIco)
      (anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀)
  have hstrict : L_X * (2 / σMin * ‖shallowNetVec Φ 𝒳 θ₀ - y‖) < σMin / 2 := by
    have hb := hreg.bound; rw [← Real.sq_sqrt hreg.symmLamMin_pos.le] at hb
    rw [show L_X * (2 / σMin * ‖shallowNetVec Φ 𝒳 θ₀ - y‖) =
        (2 * L_X * ‖shallowNetVec Φ 𝒳 θ₀ - y‖) / σMin by ring, div_lt_div_iff₀ hσ_pos zero_lt_two]
    linarith
  linarith
/-- Uniform parameter excursion bound in the quenched lazy-training regime for all `t ≥ 0`. -/
theorem quenched_norm_paramFlow_sub_init_le (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀‖ ≤
      2 / Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ :=
  local_paramFlow_sub_init_le_of_step hΦ hreg ht fun _ hs ↦ global_step_bound hΦ hreg hs.1
/-- Exponential convergence of the squared training residual in the quenched regime (`t ≥ 0`). -/
theorem quenched_norm_shallowNetVec_sub_sq_le (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) - y‖ ^ 2 ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 *
      Real.exp (-(symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) / 2) * t) :=
  local_residual_sq_le_of_step hΦ ht fun _ hs ↦ global_step_bound hΦ hreg hs.1
private lemma quenched_norm_shallowNetVec_sub_le (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) - y‖ ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ *
      Real.exp (-(symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) / 4) * t) := by
  have hsq := quenched_norm_shallowNetVec_sub_sq_le hΦ hreg ht
  rw [show ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 *
      Real.exp (-(symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) / 2) * t) =
      (‖shallowNetVec Φ 𝒳 θ₀ - y‖ *
        Real.exp (-(symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) / 4) * t)) ^ 2 by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring] at hsq
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
/-- Uniform spectral coercivity `symmLamMin k₀ / 4 ≤ symmLamMin k_t` along the quenched flow. -/
theorem quenched_symmLamMin_div_four_le (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {t : ℝ} (ht : 0 ≤ t) :
    symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) / 4 ≤
      symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hreg.hn⟩⟩
  set θ_t := paramFlow Φ Φ' 𝒳 y θ₀ t; set k_t := empiricalNTKMatrix Φ Φ' 𝒳 θ_t
  have hsymm : k_t.IsSymm := isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ_t
  let hH := Matrix.isHermitian_iff_isSymm.mpr hsymm
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set v := b idx; have hv_norm : ‖v‖ = 1 := b.orthonormal.1 idx
  have hv_eig : Matrix.toEuclideanLin k_t v = hH.eigenvalues₀ idx • v := by
    simpa only [v, Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx
  have hJJ : Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ_t)ᵀ
      (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ_t) v) =
      Matrix.toEuclideanLin k_t v := by
    simp only [k_t, ← datasetJacobianMatrix_transpose_mul_self, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hJv : ‖Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ_t) v‖ ^ 2 =
      hH.eigenvalues₀ idx := by
    rw [← real_inner_self_eq_norm_sq, inner_datasetJacobianMatrix_eq_transpose, hJJ,
      real_inner_comm, hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]; ring
  have hcoerc := half_sqrt_symmLamMin_mul_le_norm_jacobian hΦ (global_step_bound hΦ hreg ht) v
  rw [hv_norm, mul_one] at hcoerc; have hsq := pow_le_pow_left₀ (by positivity) hcoerc 2
  rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt hreg.symmLamMin_pos.le, hJv] at hsq
  rw [symmLamMin_of_isSymm hsymm hreg.hn]; exact hsq.trans_eq (by congr 1)
end Bootstrap

/-! ### 4. Empirical NTK Drift, Parameter Linearization, and Test-Point Linearization -/
section LinearizationBounds
variable {n₀ n₁ n : ℕ} {Φ Φ' : ℝ → ℝ} {𝒳 : Fin n → EuclideanSpace ℝ (Fin n₀)}
  {y : EuclideanSpace ℝ (Fin n)} {θ₀ : ParamSpace n₀ n₁}
private lemma frobenius_norm_sq_fin {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2 := by
  have hnn : ‖A‖₊ ^ 2 = ∑ i : Fin m, ∑ j : Fin k, ‖A i j‖₊ ^ 2 := by
    rw [Matrix.frobenius_nnNorm_def, ← NNReal.sqrt_eq_rpow, NNReal.sq_sqrt]
    simp_rw [NNReal.rpow_two]
  simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_sum, Real.norm_eq_abs, sq_abs] using
    congrArg ((↑) : ℝ≥0 → ℝ) hnn
private lemma norm_toEuclideanLin_le_frobenius_fin (M : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin M w‖ ≤ ‖M‖ * ‖w‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg M) (norm_nonneg w)) ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, frobenius_norm_sq_fin, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show ((Matrix.toEuclideanLin M w).ofLp i) ^ 2 = (∑ j : Fin n, M i j * w.ofLp j) ^ 2 by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct],
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ w.ofLp j)
private lemma norm_le_of_inner_deriv_le_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f f' : ℝ → E} {α β C T : ℝ} (hα : 0 ≤ α) (hαβ : α < β)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (f' s) (Ici s) s)
    (hbd_in : ∀ s ∈ Ico 0 T, ⟪f s, f' s⟫ ≤ -α * ‖f s‖ ^ 2 + ‖f s‖ * (C * Real.exp (-β * s))) :
    ‖f T‖ ≤ (C / (β - α)) * Real.exp (-α * T) := by
  have hβα_pos : 0 < β - α := sub_pos.mpr hαβ; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ζ := fun s ↦ Real.sqrt (‖f s‖ ^ 2 + ε ^ 2); let Φ_f := fun s ↦ Real.exp (α * s) * ζ s
  let Φ_f' := fun s ↦ Real.exp (α * s) * (α * ζ s + ⟪f s, f' s⟫ / ζ s)
  have hζ_pos : ∀ s : ℝ, 0 < ‖f s‖ ^ 2 + ε ^ 2 := fun s ↦ by positivity
  have hΦ_cont : ContinuousOn Φ_f (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (Real.continuous_sqrt.comp_continuousOn ((hf_cont.norm.pow 2).add continuousOn_const))
  have hΦ_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt Φ_f (Φ_f' s) (Ici s) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp (α * u)) (Real.exp (α * s) * α) (Ici s) s :=
      (((hasDerivAt_id' s).const_mul α).exp.congr_deriv (by simp [mul_comm])).hasDerivWithinAt
    have hζ : HasDerivWithinAt ζ (⟪f s, f' s⟫ / ζ s) (Ici s) s :=
      (((hf_deriv s hs).norm_sq.add_const (ε ^ 2)).sqrt (hζ_pos s).ne').congr_deriv
        (by simp only [ζ]; ring)
    exact (hexp.mul hζ).congr_deriv (by simp only [Φ_f']; ring)
  let B := fun s ↦ ε * Real.exp (α * s) + (C / (β - α)) * (1 - Real.exp (-(β - α) * s))
  let B' := fun s ↦ α * ε * Real.exp (α * s) + C * Real.exp (-(β - α) * s)
  have hB : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ ε * Real.exp (α * u)) (α * ε * Real.exp (α * s)) s :=
      (((hasDerivAt_id' s).const_mul α).exp.const_mul ε).congr_deriv (by simp only [mul_one]; ring)
    have h2 : HasDerivAt (fun u ↦ (C / (β - α)) * (1 - Real.exp (-(β - α) * u)))
        (C * Real.exp (-(β - α) * s)) s :=
      (((hasDerivAt_const s (1 : ℝ)).fun_sub
        (((hasDerivAt_id' s).const_mul (-(β - α))).exp)).const_mul (C / (β - α))).congr_deriv
        (by simp only [mul_one, zero_sub, mul_neg, neg_neg]; field_simp [hβα_pos.ne'])
    exact h1.fun_add h2
  have hbd : ∀ s ∈ Ico 0 T, Φ_f' s ≤ B' s := fun s hs ↦ by
    have hζs_pos : 0 < ζ s := Real.sqrt_pos.mpr (hζ_pos s)
    have hε_le_ζ : ε ≤ ζ s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖f s‖])
    have hf_le_ζ : ‖f s‖ ≤ ζ s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
    have hζ_sq : ‖f s‖ ^ 2 = ζ s ^ 2 - ε ^ 2 := by
      dsimp only [ζ]; rw [Real.sq_sqrt (hζ_pos s).le]; ring
    have hin := hbd_in s hs
    have hnum : α * ζ s ^ 2 + ⟪f s, f' s⟫ ≤ (α * ε + C * Real.exp (-β * s)) * ζ s := by
      have h1 : α * ε ^ 2 ≤ α * ε * ζ s := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hε_le_ζ (mul_nonneg hα hε.le)
      have h2 := mul_le_mul_of_nonneg_right hf_le_ζ (show 0 ≤ C * Real.exp (-β * s) by positivity)
      nlinarith
    have hbr : α * ζ s + ⟪f s, f' s⟫ / ζ s ≤ α * ε + C * Real.exp (-β * s) := by
      rw [← le_sub_iff_add_le', div_le_iff₀ hζs_pos]; linarith
    refine (mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le).trans_eq ?_
    dsimp only [B']
    rw [mul_add, show Real.exp (α * s) * (C * Real.exp (-β * s)) =
      C * (Real.exp (α * s) * Real.exp (-β * s)) by ring, ← Real.exp_add]
    congr 1; · ring
    · congr 2; ring
  have hle := image_le_of_deriv_right_le_deriv_boundary hΦ_cont hΦ_deriv
    (by simp [Φ_f, ζ, hf0, Real.sqrt_sq hε.le, B])
    (fun s _ ↦ (hB s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hB s).hasDerivWithinAt) hbd (right_mem_Icc.mpr hT)
  have hfT_le_ζ : ‖f T‖ ≤ ζ T := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
  have hζT_le : ζ T ≤ B T * Real.exp (-α * T) := by
    rw [show ζ T = Φ_f T * Real.exp (-α * T) by
      dsimp only [Φ_f]; rw [mul_comm (Real.exp _) (ζ T), mul_assoc, ← Real.exp_add]; simp]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hBT_le : B T * Real.exp (-α * T) ≤ (C / (β - α)) * Real.exp (-α * T) + ε := by
    dsimp only [B]
    rw [add_mul, mul_assoc, ← Real.exp_add, show α * T + -α * T = 0 by ring, Real.exp_zero, mul_one]
    have h1 : 1 - Real.exp (-(β - α) * T) ≤ 1 := by linarith [Real.exp_pos (-(β - α) * T)]
    have h2 : (C / (β - α)) * (1 - Real.exp (-(β - α) * T)) * Real.exp (-α * T) ≤
        (C / (β - α)) * Real.exp (-α * T) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (div_nonneg hC hβα_pos.le))
        (Real.exp_pos _).le).trans_eq (by ring)
    linarith
  linarith
/-- Frobenius perturbation bound `‖k_t - k₀‖ ≤ (5 / 2) * √(symmLamMax k₀) * L_X * ‖θ_t - θ₀‖`. -/
theorem quenched_frobenius_empiricalNTKMatrix_sub_le (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖empiricalNTKMatrix Φ Φ' 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) - empiricalNTKMatrix Φ Φ' 𝒳 θ₀‖ ≤
      (5 / 2 : ℝ) * Real.sqrt (symmLamMax (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) *
        anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀‖ := by
  set θ_t := paramFlow Φ Φ' 𝒳 y θ₀ t; set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀
  set k_t := empiricalNTKMatrix Φ Φ' 𝒳 θ_t; set J₀ := datasetJacobianMatrix Φ Φ' 𝒳 θ₀
  set J_t := datasetJacobianMatrix Φ Φ' 𝒳 θ_t; set E := J_t - J₀
  set σMax := Real.sqrt (symmLamMax k₀); set L_X := anchoredDatasetJacLip Φ Φ' 𝒳 θ₀
  let dg := fun i : Fin n ↦ shallowNetGrad Φ Φ' (𝒳 i) θ_t - shallowNetGrad Φ Φ' (𝒳 i) θ₀
  have hdecomp : k_t - k₀ = (J₀ᵀ * E + Eᵀ * J₀) + Eᵀ * E := by
    dsimp only [k_t, k₀]; rw [← datasetJacobianMatrix_transpose_mul_self Φ Φ' 𝒳 θ_t,
      ← datasetJacobianMatrix_transpose_mul_self Φ Φ' 𝒳 θ₀,
      show datasetJacobianMatrix Φ Φ' 𝒳 θ_t = J₀ + E by simp [J_t, J₀, E],
      Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  have hd_sum := sqrt_sum_norm_shallowNetGrad_sub_sq_le_anchoredDatasetJacLip hΦ 𝒳 θ_t θ₀
  have hJ0tE : ‖J₀ᵀ * E‖ ≤ σMax * (L_X * ‖θ_t - θ₀‖) := by
    have hsq : ‖J₀ᵀ * E‖ ^ 2 ≤ σMax ^ 2 * ∑ j : Fin n, ‖dg j‖ ^ 2 := by
      rw [frobenius_norm_sq_fin, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show ∑ i : Fin n, ((J₀ᵀ * E) i j) ^ 2 = ‖Matrix.toEuclideanLin J₀ᵀ (dg j)‖ ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [toEuclideanLin_datasetJacobianMatrix_transpose]; congr 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, J₀, J_t, E, Matrix.sub_apply,
          datasetJacobianMatrix_apply, dg, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          WithLp.ofLp_sub, Pi.sub_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
      simpa only [σMax, k₀, mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (norm_datasetJacobianMatrix_transpose_mul_le_sqrt_symmLamMax Φ Φ' 𝒳 θ₀ (dg j)) 2
    have h1 := (Real.sqrt_le_sqrt hsq).trans_eq <| by
      rw [Real.sqrt_mul (sq_nonneg σMax), Real.sqrt_sq (Real.sqrt_nonneg _)]
    rw [Real.sqrt_sq (norm_nonneg _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hd_sum (Real.sqrt_nonneg _))
  have hEtJ0 : ‖Eᵀ * J₀‖ = ‖J₀ᵀ * E‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_fin, frobenius_norm_sq_fin, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← Matrix.transpose_apply (Eᵀ * J₀) i j, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hEtE : ‖Eᵀ * E‖ ≤ (L_X * ‖θ_t - θ₀‖) ^ 2 := by
    have hsq : ‖Eᵀ * E‖ ^ 2 ≤ (∑ i : Fin n, ‖dg i‖ ^ 2) ^ 2 := by
      rw [frobenius_norm_sq_fin, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (Finset.mul_sum _ _ _).symm
      rw [show (Eᵀ * E) i j = ⟪dg i, dg j⟫ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, E, J_t, J₀, Matrix.sub_apply,
          datasetJacobianMatrix_apply, dg, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          WithLp.ofLp_sub, Pi.sub_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, ← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have h1 := (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [Real.sqrt_sq (norm_nonneg _)] at h1
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd_sum 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hs; exact h1.trans hs
  have hσ_le := Real.sqrt_le_sqrt (symmLamMin_le_symmLamMax (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
  have hquad_le : (L_X * ‖θ_t - θ₀‖) ^ 2 ≤ (σMax / 2) * (L_X * ‖θ_t - θ₀‖) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right ((global_step_bound hΦ hreg ht).trans (by linarith))
      (mul_nonneg (anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀) (norm_nonneg _))
  have htri : ‖k_t - k₀‖ ≤ ‖J₀ᵀ * E‖ + ‖Eᵀ * J₀‖ + ‖Eᵀ * E‖ := by
    rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith
/-- Exponentially decaying training-output linearization bound in the quenched regime (`t ≥ 0`). -/
theorem quenched_norm_shallowNetVec_sub_linParamFlow_le (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNetVec Φ Φ' 𝒳 θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)‖ ≤
      (20 / 3 : ℝ) * Real.sqrt (symmLamMax (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) *
        anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ /
          (Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 3 *
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 *
        Real.exp (-(symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) / 4) * t) := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set lam := symmLamMin k₀
  set σMin := Real.sqrt lam; set σMax := Real.sqrt (symmLamMax k₀)
  set L_X := anchoredDatasetJacLip Φ Φ' 𝒳 θ₀; set r₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  have hlam_pos : 0 < lam := hreg.symmLamMin_pos; have hσ_pos : 0 < σMin := hreg.sqrt_symmLamMin_pos
  have hL0 : 0 ≤ L_X := anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀
  set M_k : ℝ := 5 * σMax / σMin * L_X * r₀ ^ 2
  let θ := paramFlow Φ Φ' 𝒳 y θ₀; let θbar := linParamFlow Φ Φ' 𝒳 y θ₀
  let ρ := fun s ↦ shallowNetVec Φ 𝒳 (θ s) - linearizedNetVec Φ Φ' 𝒳 θ₀ (θbar s)
  let ρ' := fun s ↦
    -Matrix.toEuclideanLin (empiricalNTKMatrix Φ Φ' 𝒳 (θ s)) (shallowNetVec Φ 𝒳 (θ s) - y) +
      Matrix.toEuclideanLin k₀ (linearizedNetVec Φ Φ' 𝒳 θ₀ (θbar s) - y)
  have hρ_cont : ContinuousOn ρ (Icc 0 t) :=
    ((continuous_shallowNetVec hΦ.continuous 𝒳).comp_continuousOn
      ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self)).sub
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_linearizedNetVec_linParamFlow Φ Φ' 𝒳 y θ₀ s).continuousAt).continuousOn
  have hρ_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt ρ (ρ' s) (Ici s) s := fun s hs ↦
    (((hasDerivWithinAt_shallowNetVec_paramFlow hΦ 𝒳 y θ₀ hs.1).mono
      (Ici_subset_Ici.mpr hs.1)).fun_sub
      ((hasDerivAt_linearizedNetVec_linParamFlow Φ Φ' 𝒳 y θ₀ s).hasDerivWithinAt
        (s := Ici s))).congr_deriv (by dsimp only [ρ', θ, θbar, k₀]; abel)
  have hle := norm_le_of_inner_deriv_le_exp (α := lam / 4) (β := lam) (C := M_k) (T := t)
    (by positivity) (by linarith) (by positivity) ht (by simp [ρ, θ, θbar]) hρ_cont hρ_deriv
    fun s hs ↦ by
      set k_s := empiricalNTKMatrix Φ Φ' 𝒳 (θ s)
      set flin_res := linearizedNetVec Φ Φ' 𝒳 θ₀ (θbar s) - y
      have hsplit : ρ' s = -Matrix.toEuclideanLin k_s (ρ s) -
          Matrix.toEuclideanLin (k_s - k₀) flin_res := by
        have hlin_sub : Matrix.toEuclideanLin (k_s - k₀) flin_res =
            Matrix.toEuclideanLin k_s flin_res - Matrix.toEuclideanLin k₀ flin_res := by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        have hres : shallowNetVec Φ 𝒳 (θ s) - y = ρ s + flin_res := by dsimp [ρ, flin_res]; abel
        dsimp only [ρ', k_s, flin_res]; rw [hres, map_add, hlin_sub]; abel
      have hray := (mul_le_mul_of_nonneg_right (quenched_symmLamMin_div_four_le hΦ hreg hs.1)
        (sq_nonneg _)).trans
        (symmLamMin_mul_norm_sq_le_inner (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 (θ s)) (ρ s))
      have hk_le : ‖k_s - k₀‖ ≤ 5 * σMax / σMin * L_X * r₀ :=
        (quenched_frobenius_empiricalNTKMatrix_sub_le hΦ hreg hs.1).trans
          ((mul_le_mul_of_nonneg_left (quenched_norm_paramFlow_sub_init_le hΦ hreg hs.1)
            (by positivity)).trans_eq (by ring))
      have hforcing : ‖Matrix.toEuclideanLin (k_s - k₀) flin_res‖ ≤ M_k * Real.exp (-lam * s) :=
        (norm_toEuclideanLin_le_frobenius_fin _ _).trans
          ((mul_le_mul hk_le (norm_linearizedNetVec_linParamFlow_sub_le Φ Φ' 𝒳 y θ₀ hs.1)
            (norm_nonneg _) (by positivity)).trans_eq (by simp only [M_k]; ring))
      rw [hsplit, inner_sub_right, inner_neg_right]
      have hcs := (neg_le_abs _).trans ((abs_real_inner_le_norm (ρ s)
        (Matrix.toEuclideanLin (k_s - k₀) flin_res)).trans
          (mul_le_mul_of_nonneg_left hforcing (norm_nonneg _)))
      linarith
  refine hle.trans_eq ?_; have hsq : lam = σMin ^ 2 := (Real.sq_sqrt hlam_pos.le).symm
  congr 1; simp only [M_k, hsq]; field_simp [hσ_pos.ne']; ring
private lemma lam_mul_norm_J0_sq_le (q : EuclideanSpace ℝ (Fin n)) :
    symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) *
        ‖Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀) q‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)ᵀ
        (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀) q)‖ ^ 2 := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set J₀ := datasetJacobianMatrix Φ Φ' 𝒳 θ₀
  set lam := symmLamMin k₀
  have hlam0 : 0 ≤ lam := posSemidef_imp_symmLamMin_nonneg (posSemidef_empiricalNTKMatrix Φ Φ' 𝒳 θ₀)
  have hJJ : Matrix.toEuclideanLin J₀ᵀ (Matrix.toEuclideanLin J₀ q) =
      Matrix.toEuclideanLin k₀ q := by
    simp only [k₀, J₀, ← datasetJacobianMatrix_transpose_mul_self, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hJJ, show ‖Matrix.toEuclideanLin J₀ q‖ ^ 2 = ⟪q, Matrix.toEuclideanLin k₀ q⟫ by
    rw [← real_inner_self_eq_norm_sq, inner_datasetJacobianMatrix_eq_transpose, hJJ,
      real_inner_comm]]
  have hray := symmLamMin_mul_norm_sq_le_inner (isSymm_empiricalNTKMatrix Φ Φ' 𝒳 θ₀) q
  have hcs := real_inner_le_norm q (Matrix.toEuclideanLin k₀ q)
  have hkq : lam * ‖q‖ ≤ ‖Matrix.toEuclideanLin k₀ q‖ := by
    by_cases hq : ‖q‖ = 0
    · rw [hq, mul_zero]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq))
  nlinarith [norm_nonneg (Matrix.toEuclideanLin k₀ q)]
/-- Uniform parameter linearization error bound in the quenched lazy-training regime (`t ≥ 0`). -/
theorem quenched_norm_paramFlow_sub_linParamFlow_le (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖paramFlow Φ Φ' 𝒳 y θ₀ t - linParamFlow Φ Φ' 𝒳 y θ₀ t‖ ≤ 10 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ /
        (Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 3 *
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set J₀ := datasetJacobianMatrix Φ Φ' 𝒳 θ₀
  set lam := symmLamMin k₀; set σMin := Real.sqrt lam
  set L_X := anchoredDatasetJacLip Φ Φ' 𝒳 θ₀; set r₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  have hlam_pos : 0 < lam := hreg.symmLamMin_pos; have hσ_pos : 0 < σMin := hreg.sqrt_symmLamMin_pos
  have hL0 : 0 ≤ L_X := anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀
  let θ := paramFlow Φ Φ' 𝒳 y θ₀; let θbar := linParamFlow Φ Φ' 𝒳 y θ₀
  let θ_ext := fun s : ℝ ↦ θ (max s 0)
  have hθ_ext_cont : Continuous θ_ext :=
    (continuousOn_paramFlow hΦ 𝒳 y θ₀).comp_continuous (continuous_id.max continuous_const)
      fun s ↦ le_max_right s 0
  let h_ext := fun s ↦ shallowNetVec Φ 𝒳 (θ_ext s) - linearizedNetVec Φ Φ' 𝒳 θ₀ (θ_ext s)
  have hh_ext_cont : Continuous h_ext := by
    have hlin_cont : Continuous (linearizedNetVec Φ Φ' 𝒳 θ₀) := by
      rw [funext (linearizedNetVec_eq_add_toEuclideanLin Φ Φ' 𝒳 θ₀)]
      exact continuous_const.add ((Matrix.toEuclideanLin J₀ᵀ).toContinuousLinearMap.continuous.comp
        (continuous_id.sub continuous_const))
    exact ((continuous_shallowNetVec hΦ.continuous 𝒳).comp hθ_ext_cont).sub
      (hlin_cont.comp hθ_ext_cont)
  let L₀ := (Matrix.toEuclideanLin k₀).toContinuousLinearMap
  let T_neg := fun s : ℝ ↦ NormedSpace.exp (s • (-L₀))
  let T_pos := fun s : ℝ ↦ NormedSpace.exp (s • L₀)
  have hTn : ∀ s : ℝ, HasDerivAt T_neg ((-L₀) * T_neg s) s :=
    fun s ↦ hasDerivAt_exp_smul_const' (-L₀) s
  have hT_pos_cont : Continuous T_pos :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const L₀ s).continuousAt
  let I_vec := fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, (T_pos τ) (h_ext τ)
  have hIv : ∀ s : ℝ, HasDerivAt I_vec ((T_pos s) (h_ext s)) s :=
    fun s ↦ ((hT_pos_cont.clm_apply hh_ext_cont).integral_hasStrictDerivAt 0 s).hasDerivAt
  let q := fun s : ℝ ↦ -((T_neg s) (I_vec s)); have hq0 : q 0 = 0 := by simp [q, I_vec]
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (-Matrix.toEuclideanLin k₀ (q s) - h_ext s) s := fun s ↦ by
    have hprod := (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).hasDerivAt_of_bilinear
        (fun _ ↦ hTn s) (fun _ ↦ hIv s)
    refine hprod.fun_neg.congr_deriv ?_
    have hinv : T_neg s * T_pos s = 1 := by
      let P := fun u : ℝ ↦ T_neg u * T_pos u
      have hP : ∀ u : ℝ, HasDerivAt P 0 u := fun u ↦
        ((ContinuousLinearMap.mul ℝ _).hasDerivAt_of_bilinear
          (fun _ ↦ hasDerivAt_exp_smul_const (-L₀) u)
          (fun _ ↦ hasDerivAt_exp_smul_const' L₀ u)).congr_deriv (by
            change NormedSpace.exp (u • -L₀) * (L₀ * NormedSpace.exp (u • L₀)) +
              (NormedSpace.exp (u • -L₀) * -L₀) * NormedSpace.exp (u • L₀) = 0
            rw [mul_neg, neg_mul, mul_assoc, add_neg_cancel])
      have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment (f := P) (f' := fun _ ↦ 0)
        (a := min s 0) (b := max s 0) (C := 0)
        (continuous_iff_continuousAt.mpr fun u ↦ (hP u).continuousAt).continuousOn
        (fun u _ ↦ (hP u).hasDerivWithinAt) (fun _ _ ↦ by simp)
      have ha0 : P 0 = P (min s 0) := sub_eq_zero.mp <| norm_le_zero_iff.mp <|
        (hmvt 0 ⟨min_le_right s 0, le_max_right s 0⟩).trans_eq (zero_mul _)
      have has : P s = P (min s 0) := sub_eq_zero.mp <| norm_le_zero_iff.mp <|
        (hmvt s ⟨min_le_left s 0, le_max_left s 0⟩).trans_eq (zero_mul _)
      change P s = 1; rw [has, ← ha0]; simp [P, T_neg, T_pos]
    have hcancel : (T_neg s) ((T_pos s) (h_ext s)) = h_ext s :=
      show (T_neg s * T_pos s) (h_ext s) = h_ext s by rw [hinv]; rfl
    have hmul_apply : (-L₀ * T_neg s) (I_vec s) =
        -Matrix.toEuclideanLin k₀ ((T_neg s) (I_vec s)) := rfl
    rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hcancel, hmul_apply]
    dsimp only [q]; rw [map_neg, neg_neg]; abel
  let w₁ := fun s : ℝ ↦ Matrix.toEuclideanLin J₀ (q s); have hw₁0 : w₁ 0 = 0 := by simp [w₁, hq0]
  have hw₁_deriv : ∀ s : ℝ, HasDerivAt w₁
      (-Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (w₁ s)) -
        Matrix.toEuclideanLin J₀ (h_ext s)) s := fun s ↦ by
    refine ((Matrix.toEuclideanLin J₀).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hq_deriv s)).congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', map_sub, map_neg, w₁]; congr 2
    simp only [k₀, J₀, ← datasetJacobianMatrix_transpose_mul_self, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  set M_h : ℝ := 2 * L_X / lam * r₀ ^ 2
  have hh_le : ∀ s : ℝ, 0 ≤ s → ‖h_ext s‖ ≤ M_h := fun s hs ↦ by
    have hrem := norm_shallowNetVec_sub_linearizedNetVec_le hΦ 𝒳 θ₀ (θ s)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (quenched_norm_paramFlow_sub_init_le hΦ hreg hs) 2
    rw [mul_pow, div_pow, Real.sq_sqrt hlam_pos.le] at hsq
    dsimp only [h_ext]; rw [show θ_ext s = θ s by simp [θ_ext, max_eq_left hs]]
    exact hrem.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
      (by simp only [M_h]; ring))
  have hw₁_le : ‖w₁ t‖ ≤ 2 * L_X / σMin ^ 3 * r₀ ^ 2 := by
    let W := fun s ↦ Real.exp (lam * s) * ‖w₁ s‖ ^ 2
    let W' := fun s ↦ Real.exp (lam * s) * (lam * ‖w₁ s‖ ^ 2 +
      2 * ⟪w₁ s, -Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (w₁ s)) -
        Matrix.toEuclideanLin J₀ (h_ext s)⟫)
    have hW_deriv : ∀ s : ℝ, HasDerivAt W (W' s) s := fun s ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul lam).exp
      exact (hexp.mul (hw₁_deriv s).norm_sq).congr_deriv (by simp only [W']; ring)
    let BW := fun s ↦ (M_h ^ 2 / lam) * (Real.exp (lam * s) - 1)
    let BW' := fun s ↦ M_h ^ 2 * Real.exp (lam * s)
    have hBW_deriv : ∀ s : ℝ, HasDerivAt BW (BW' s) s := fun s ↦
      ((((hasDerivAt_id' s).const_mul lam).exp.sub_const 1).const_mul
        (M_h ^ 2 / lam)).congr_deriv (by simp only [BW', mul_one]; field_simp [hlam_pos.ne'])
    have hle := image_le_of_deriv_right_le_deriv_boundary
      (fun s _ ↦ (hW_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hW_deriv s).hasDerivWithinAt) (by simp [W, BW, hw₁0])
      (fun s _ ↦ (hBW_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hBW_deriv s).hasDerivWithinAt) (fun s hs ↦ by
        set a := Matrix.toEuclideanLin J₀ᵀ (w₁ s)
        have hadj : 2 * ⟪w₁ s, -Matrix.toEuclideanLin J₀ a - Matrix.toEuclideanLin J₀ (h_ext s)⟫ =
            -2 * ‖a‖ ^ 2 - 2 * ⟪a, h_ext s⟫ := by
          rw [inner_sub_right, inner_neg_right,
            inner_datasetJacobianMatrix_eq_transpose Φ Φ' 𝒳 θ₀ (w₁ s) a,
            inner_datasetJacobianMatrix_eq_transpose Φ Φ' 𝒳 θ₀ (w₁ s) (h_ext s),
            real_inner_self_eq_norm_sq]; ring
        have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm a (h_ext s))
        have hsq_complete : -2 * ‖a‖ ^ 2 - 2 * ⟪a, h_ext s⟫ ≤ -‖a‖ ^ 2 + ‖h_ext s‖ ^ 2 := by
          nlinarith [sq_nonneg (‖a‖ - ‖h_ext s‖)]
        have hcoerc : lam * ‖w₁ s‖ ^ 2 ≤ ‖a‖ ^ 2 := lam_mul_norm_J0_sq_le (q s)
        have hh_sq := pow_le_pow_left₀ (norm_nonneg _) (hh_le s hs.1) 2
        exact (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans_eq (mul_comm _ _))
      (right_mem_Icc.mpr ht)
    have hBW_le : BW t ≤ Real.exp (lam * t) * (M_h ^ 2 / lam) :=
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (mul_comm _ _)
    have hw_sq : ‖w₁ t‖ ^ 2 ≤ (M_h / σMin) ^ 2 := by
      have h2 := le_of_mul_le_mul_left (hle.trans hBW_le) (Real.exp_pos (lam * t))
      rwa [div_pow, Real.sq_sqrt hlam_pos.le]
    refine (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hw_sq).trans_eq ?_
    have hlam_sq : lam = σMin ^ 2 := (Real.sq_sqrt hlam_pos.le).symm
    simp only [M_h, hlam_sq]; field_simp [hσ_pos.ne']
  let z := fun s : ℝ ↦ θ s - θbar s - w₁ s
  let Δ := fun s ↦
    Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ s)) (shallowNetVec Φ 𝒳 (θ s) - y) -
      Matrix.toEuclideanLin J₀ (shallowNetVec Φ 𝒳 (θ s) - y)
  let z' := fun s ↦ -Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (z s)) - Δ s
  have hz_cont : ContinuousOn z (Icc 0 t) :=
    (((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self).sub
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).continuousAt).continuousOn).sub
      (continuous_iff_continuousAt.mpr fun s ↦ (hw₁_deriv s).continuousAt).continuousOn
  have hz_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt z (z' s) (Ici s) s := fun s hs ↦ by
    refine ((((hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ hs.1).mono (Ici_subset_Ici.mpr hs.1)).fun_sub
      ((hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).hasDerivWithinAt (s := Ici s))).fun_sub
      ((hw₁_deriv s).hasDerivWithinAt (s := Ici s))).congr_deriv ?_
    set f_res := shallowNetVec Φ 𝒳 (θ s) - y
    set flin_res := linearizedNetVec Φ Φ' 𝒳 θ₀ (θbar s) - y
    have hf_diff : f_res - flin_res = h_ext s + Matrix.toEuclideanLin J₀ᵀ (θ s - θbar s) := by
      have hmax : h_ext s = shallowNetVec Φ 𝒳 (θ s) - linearizedNetVec Φ Φ' 𝒳 θ₀ (θ s) := by
        simp [h_ext, θ_ext, max_eq_left hs.1]
      have hlin : Matrix.toEuclideanLin J₀ᵀ (θ s - θbar s) =
          Matrix.toEuclideanLin J₀ᵀ (θ s - θ₀) - Matrix.toEuclideanLin J₀ᵀ (θbar s - θ₀) := by
        rw [← map_sub]; congr 1; abel
      dsimp only [f_res, flin_res]; rw [hmax, hlin,
        linearizedNetVec_eq_add_toEuclideanLin Φ Φ' 𝒳 θ₀ (θ s),
        linearizedNetVec_eq_add_toEuclideanLin Φ Φ' 𝒳 θ₀ (θbar s)]; abel
    have hJ0_flin : Matrix.toEuclideanLin J₀ flin_res = Matrix.toEuclideanLin J₀ f_res -
        (Matrix.toEuclideanLin J₀ (h_ext s) +
          Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (θ s - θbar s))) := by
      have hsub := congrArg (Matrix.toEuclideanLin J₀) hf_diff
      rw [map_sub, map_add] at hsub; exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hsub).symm
    have hz_lin : Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (z s)) =
        Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (θ s - θbar s)) -
          Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (w₁ s)) := by
      dsimp only [z]; rw [map_sub, map_sub]
    rw [empiricalRiskGrad_eq_toEuclideanLin]; dsimp only [z', Δ]
    change -Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ s)) f_res -
        -Matrix.toEuclideanLin J₀ flin_res -
        (-Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (w₁ s)) -
          Matrix.toEuclideanLin J₀ (h_ext s)) =
      -Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (z s)) -
        (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ s)) f_res -
          Matrix.toEuclideanLin J₀ f_res)
    rw [hJ0_flin, hz_lin]; abel
  have hz_le : ‖z t‖ ≤ 8 * L_X / σMin ^ 3 * r₀ ^ 2 := by
    have hle := norm_le_of_inner_deriv_le_exp (α := 0) (β := lam / 4)
      (C := 2 * L_X / σMin * r₀ ^ 2) (T := t) le_rfl (by positivity) (by positivity) ht
      (by simp [z, θ, θbar, hw₁0]) hz_cont hz_deriv fun s hs ↦ by
        have hdamping : ⟪z s, Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (z s))⟫ =
            ‖Matrix.toEuclideanLin J₀ᵀ (z s)‖ ^ 2 := by
          rw [inner_datasetJacobianMatrix_eq_transpose, real_inner_self_eq_norm_sq]
        have hΔ_le : ‖Δ s‖ ≤ (2 * L_X / σMin * r₀ ^ 2) * Real.exp (-(lam / 4) * s) :=
          (norm_datasetJacobianMatrix_sub_mul_le hΦ 𝒳 (θ s) θ₀ _).trans ((mul_le_mul
              (mul_le_mul_of_nonneg_left (quenched_norm_paramFlow_sub_init_le hΦ hreg hs.1) hL0)
              (quenched_norm_shallowNetVec_sub_le hΦ hreg hs.1)
              (norm_nonneg _) (by positivity)).trans_eq (by ring))
        dsimp only [z']
        rw [inner_sub_right, inner_neg_right, hdamping, neg_zero, zero_mul, zero_add]
        have hcs := (neg_le_abs _).trans ((abs_real_inner_le_norm (z s) (Δ s)).trans
          (mul_le_mul_of_nonneg_left hΔ_le (norm_nonneg _)))
        linarith [sq_nonneg ‖Matrix.toEuclideanLin J₀ᵀ (z s)‖]
    refine hle.trans_eq ?_; have hlam_sq : lam = σMin ^ 2 := (Real.sq_sqrt hlam_pos.le).symm
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_zero, hlam_sq]
    field_simp [hσ_pos.ne']; ring
  calc ‖θ t - θbar t‖ = ‖w₁ t + z t‖ := congrArg norm (by simp only [z]; abel)
    _ ≤ ‖w₁ t‖ + ‖z t‖ := norm_add_le _ _
    _ ≤ 2 * L_X / σMin ^ 3 * r₀ ^ 2 + 8 * L_X / σMin ^ 3 * r₀ ^ 2 := add_le_add hw₁_le hz_le
    _ = 10 * L_X / σMin ^ 3 * r₀ ^ 2 := by ring
/-- Pointwise test-output linearization error bound in the quenched regime (`t ≥ 0`). -/
theorem quenched_abs_shallowNet_sub_linearizedNet_le (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀)
    (x : EuclideanSpace ℝ (Fin n₀)) {t : ℝ} (ht : 0 ≤ t) :
    |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
        linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ≤
      2 * anchoredJacLip Φ Φ' x θ₀ / symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 + 10 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ /
          (Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 3 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * ‖shallowNetGrad Φ Φ' x θ₀‖ := by
  set θ_t := paramFlow Φ Φ' 𝒳 y θ₀ t; set θbar_t := linParamFlow Φ Φ' 𝒳 y θ₀ t
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set lam := symmLamMin k₀; set σMin := Real.sqrt lam
  have htri : |shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θbar_t| ≤
      |shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θ_t| +
        |linearizedNet Φ Φ' x θ₀ θ_t - linearizedNet Φ Φ' x θ₀ θbar_t| := by
    rw [show shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θbar_t =
        (shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θ_t) +
          (linearizedNet Φ Φ' x θ₀ θ_t - linearizedNet Φ Φ' x θ₀ θbar_t) by ring]
    exact abs_add_le _ _
  have h1 : |shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θ_t| ≤
      2 * anchoredJacLip Φ Φ' x θ₀ / lam * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (quenched_norm_paramFlow_sub_init_le hΦ hreg ht) 2
    rw [mul_pow, div_pow, Real.sq_sqrt hreg.symmLamMin_pos.le] at hsq
    exact (abs_shallowNet_sub_linearizedNet_le hΦ x θ₀ θ_t).trans ((mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (by positivity) (anchoredJacLip_nonneg Φ Φ' x θ₀))).trans_eq (by ring))
  have h2 : |linearizedNet Φ Φ' x θ₀ θ_t - linearizedNet Φ Φ' x θ₀ θbar_t| ≤
      10 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ / σMin ^ 3 *
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * ‖shallowNetGrad Φ Φ' x θ₀‖ := by
    rw [show linearizedNet Φ Φ' x θ₀ θ_t - linearizedNet Φ Φ' x θ₀ θbar_t =
        ⟪shallowNetGrad Φ Φ' x θ₀, θ_t - θbar_t⟫ by
      rw [linearizedNet_def, linearizedNet_def, add_sub_add_left_eq_sub, ← inner_sub_right]
      congr 1; abel]; exact (abs_real_inner_le_norm _ _).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right (quenched_norm_paramFlow_sub_linParamFlow_le hΦ hreg ht)
        (norm_nonneg _)))
  exact htri.trans (add_le_add h1 h2)
/-- Bundled deterministic quenched lazy-training bounds for all `t ≥ 0` and test inputs `x`. -/
theorem quenched_linearization_bounds (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀)
    (x : EuclideanSpace ℝ (Fin n₀)) {t : ℝ} (ht : 0 ≤ t) : ‖paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀‖ ≤
        2 / Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ∧ ‖paramFlow Φ Φ' 𝒳 y θ₀ t - linParamFlow Φ Φ' 𝒳 y θ₀ t‖ ≤
        10 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ /
          (Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 3 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 ∧
      ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) - y‖ ^ 2 ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 *
        Real.exp (-(symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) / 2) * t) ∧
      |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
          linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ≤
        2 * anchoredJacLip Φ Φ' x θ₀ / symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 + 10 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ /
            (Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 3 *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * ‖shallowNetGrad Φ Φ' x θ₀‖ :=
  ⟨quenched_norm_paramFlow_sub_init_le hΦ hreg ht,
    quenched_norm_paramFlow_sub_linParamFlow_le hΦ hreg ht,
    quenched_norm_shallowNetVec_sub_sq_le hΦ hreg ht,
    quenched_abs_shallowNet_sub_linearizedNet_le hΦ hreg x ht⟩

private lemma quenched_norm_paramFlow_sub_init_le_sub_residual (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {T : ℝ} (hT : 0 ≤ T) :
    ‖paramFlow Φ Φ' 𝒳 y θ₀ T - θ₀‖ ≤
      2 / Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀)) *
        (‖shallowNetVec Φ 𝒳 θ₀ - y‖ - ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ T) - y‖) := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set σMin := Real.sqrt (symmLamMin k₀)
  have hσ_pos : 0 < σMin := hreg.sqrt_symmLamMin_pos; set σMax := Real.sqrt (symmLamMax k₀)
  set M : ℝ := σMax + σMin / 2; have hM0 : 0 ≤ M := by positivity
  let θ := paramFlow Φ Φ' 𝒳 y θ₀; let r := fun s ↦ shallowNetVec Φ 𝒳 (θ s) - y
  have hstep : ∀ s ∈ Ico 0 T, anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ * ‖θ s - θ₀‖ ≤ σMin / 2 :=
    fun _ hs ↦ global_step_bound hΦ hreg hs.1
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let denom : ℝ := 2 / σMin + M * T + 1; have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ := δ / denom; have hε_pos : 0 < ε := div_pos hδ hdenom_pos
  let ψ := fun s ↦ Real.sqrt (‖r s‖ ^ 2 + ε ^ 2)
  let ψ' := fun s ↦ -‖empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖ ^ 2 / ψ s
  have hψ_pos : ∀ s : ℝ, 0 < ‖r s‖ ^ 2 + ε ^ 2 := fun s ↦ by positivity
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := Real.continuous_sqrt.comp_continuousOn
    (((((continuous_shallowNetVec hΦ.continuous 𝒳).sub continuous_const).norm.pow 2).add
      continuous_const).comp_continuousOn
      ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self))
  have hψ_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt ψ (ψ' s) (Ici s) s := fun s hs ↦
    (((hasDerivWithinAt_residual_sq hΦ 𝒳 y θ₀ hs.1).add_const (ε ^ 2)).sqrt
      (hψ_pos s).ne').congr_deriv (by simp only [ψ', ψ]; ring)
  let B := fun s ↦ (2 / σMin) * (ψ 0 - ψ s) + M * ε * s
  let B' := fun s ↦ (2 / σMin) * (‖empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖ ^ 2 / ψ s) + M * ε
  have hB_cont : ContinuousOn B (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_const.sub hψ_cont)).add
      (continuousOn_const.mul continuousOn_id)
  have hB_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt B (B' s) (Ici s) s := fun s hs ↦ by
    have h1 := ((hasDerivWithinAt_const s (Ici s) (ψ 0)).sub (hψ_deriv s hs)).const_mul (2 / σMin)
    have h2 : HasDerivWithinAt (fun u : ℝ ↦ M * ε * u) (M * ε) (Ici s) s := by
      simpa using ((hasDerivAt_id' s).const_mul (M * ε)).hasDerivWithinAt
    exact (h1.fun_add h2).congr_deriv (by simp only [B', ψ']; ring)
  have hθ_cont : ContinuousOn (fun s ↦ θ s - θ₀) (Icc 0 T) :=
    ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self).sub continuousOn_const
  have hθ_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ θ u - θ₀) (-empiricalRiskGrad Φ Φ' 𝒳 y (θ s)) (Ici s) s :=
    fun s hs ↦ ((hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ hs.1).mono
      (Ici_subset_Ici.mpr hs.1)).sub_const θ₀
  have hbd : ∀ s ∈ Ico 0 T, ‖-empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖ ≤ B' s := fun s hs ↦ by
    rw [norm_neg]; set a := ‖empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖; set b := ‖r s‖
    have hψs_pos : 0 < ψ s := Real.sqrt_pos.mpr (hψ_pos s)
    have hcoerc : (σMin / 2) * b ≤ a := by
      have hc := half_sqrt_symmLamMin_mul_le_norm_jacobian hΦ (hstep s hs) (r s)
      rwa [← empiricalRiskGrad_eq_toEuclideanLin] at hc
    have hup : a ≤ M * b := by
      have htri := norm_le_norm_sub_add
        (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ s)) (r s))
        (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀) (r s))
      have h0 := norm_datasetJacobianMatrix_mul_le_sqrt_symmLamMax Φ Φ' 𝒳 θ₀ (r s)
      have h1 := (norm_datasetJacobianMatrix_sub_mul_le hΦ 𝒳 (θ s) θ₀ (r s)).trans
        (mul_le_mul_of_nonneg_right (hstep s hs) (norm_nonneg (r s)))
      have ha_eq : a = ‖Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ s)) (r s)‖ := by
        simp only [a, r, empiricalRiskGrad_eq_toEuclideanLin]
      dsimp only [b, M, σMax, k₀] at h0 h1 ⊢; linarith
    have hb_le_ψ : b ≤ ψ s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
    have hψ_le : ψ s ≤ b + ε := Real.sqrt_le_iff.mpr
      ⟨by positivity [norm_nonneg (r s)], by nlinarith [norm_nonneg (r s), hε_pos.le]⟩
    have ha_mul_b : a * b ≤ (2 / σMin) * a ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (show (σMin / 2) * (a * b) ≤ a ^ 2 by
        nlinarith [norm_nonneg (empiricalRiskGrad Φ Φ' 𝒳 y (θ s))]) (by positivity : 0 ≤ 2 / σMin)
      rwa [show (2 / σMin) * ((σMin / 2) * (a * b)) = a * b by field_simp [hσ_pos.ne']] at h2
    have ha_div : a * ε ≤ M * ε * ψ s := by nlinarith [mul_le_mul_of_nonneg_left hb_le_ψ hM0]
    have hmul_ψ : a * ψ s ≤ (2 / σMin) * a ^ 2 + M * ε * ψ s := by
      nlinarith [mul_le_mul_of_nonneg_left hψ_le (norm_nonneg (empiricalRiskGrad Φ Φ' 𝒳 y (θ s)))]
    exact ((le_div_iff₀ hψs_pos).mpr hmul_ψ).trans_eq
      (by dsimp only [B', a]; field_simp [hψs_pos.ne'])
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hθ_cont hθ_deriv
    (by simp [θ, B]) hB_cont hB_deriv hbd (right_mem_Icc.mpr hT)
  have hψ0_le : ψ 0 ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [show r 0 = shallowNetVec Φ 𝒳 θ₀ - y by simp [r, θ]]
    nlinarith [norm_nonneg (shallowNetVec Φ 𝒳 θ₀ - y), hε_pos.le]
  have hψT_ge : ‖r T‖ ≤ ψ T := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
  have hBT_le : B T ≤ 2 / σMin * (‖shallowNetVec Φ 𝒳 θ₀ - y‖ - ‖r T‖) +
      (2 / σMin + M * T) * ε := by
    dsimp only [B]
    have := mul_le_mul_of_nonneg_left
      (show ψ 0 - ψ T ≤ ‖shallowNetVec Φ 𝒳 θ₀ - y‖ - ‖r T‖ + ε by linarith)
      (by positivity : (0 : ℝ) ≤ 2 / σMin)
    linarith
  have hε_lt : (2 / σMin + M * T) * ε ≤ δ := by
    dsimp only [ε, denom]; rw [← mul_div_assoc, div_le_iff₀ hdenom_pos]; nlinarith [hδ.le]
  linarith

private lemma exists_linearization_corr_flow (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ w₁ : ℝ → ParamSpace n₀ n₁, w₁ 0 = 0 ∧
      (∀ s : ℝ, HasDerivAt w₁
        (-Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)
            (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)ᵀ (w₁ s)) -
          Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 θ₀)
            (shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ (max s 0)) -
              linearizedNetVec Φ Φ' 𝒳 θ₀ (paramFlow Φ Φ' 𝒳 y θ₀ (max s 0)))) s) ∧
      ‖w₁ t‖ ≤ 2 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ /
        (Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 3 *
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 := by
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set J₀ := datasetJacobianMatrix Φ Φ' 𝒳 θ₀
  set lam := symmLamMin k₀; set σMin := Real.sqrt lam
  set L_X := anchoredDatasetJacLip Φ Φ' 𝒳 θ₀; set r₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  have hlam_pos : 0 < lam := hreg.symmLamMin_pos
  have hσ_pos : 0 < σMin := hreg.sqrt_symmLamMin_pos
  have hL0 : 0 ≤ L_X := anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀
  let θ := paramFlow Φ Φ' 𝒳 y θ₀
  let θ_ext := fun s : ℝ ↦ θ (max s 0)
  have hθ_ext_cont : Continuous θ_ext :=
    (continuousOn_paramFlow hΦ 𝒳 y θ₀).comp_continuous (continuous_id.max continuous_const)
      fun s ↦ le_max_right s 0
  let h_ext := fun s ↦ shallowNetVec Φ 𝒳 (θ_ext s) - linearizedNetVec Φ Φ' 𝒳 θ₀ (θ_ext s)
  have hh_ext_cont : Continuous h_ext := by
    have hlin_cont : Continuous (linearizedNetVec Φ Φ' 𝒳 θ₀) := by
      rw [funext (linearizedNetVec_eq_add_toEuclideanLin Φ Φ' 𝒳 θ₀)]
      exact continuous_const.add
        ((Matrix.toEuclideanLin J₀ᵀ).toContinuousLinearMap.continuous.comp
          (continuous_id.sub continuous_const))
    exact ((continuous_shallowNetVec hΦ.continuous 𝒳).comp hθ_ext_cont).sub
      (hlin_cont.comp hθ_ext_cont)
  let L₀ := (Matrix.toEuclideanLin k₀).toContinuousLinearMap
  let T_neg := fun s : ℝ ↦ NormedSpace.exp (s • (-L₀))
  let T_pos := fun s : ℝ ↦ NormedSpace.exp (s • L₀)
  have hTn : ∀ s : ℝ, HasDerivAt T_neg ((-L₀) * T_neg s) s :=
    fun s ↦ hasDerivAt_exp_smul_const' (-L₀) s
  have hT_pos_cont : Continuous T_pos :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const L₀ s).continuousAt
  let I_vec := fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, (T_pos τ) (h_ext τ)
  have hIv : ∀ s : ℝ, HasDerivAt I_vec ((T_pos s) (h_ext s)) s :=
    fun s ↦ ((hT_pos_cont.clm_apply hh_ext_cont).integral_hasStrictDerivAt 0 s).hasDerivAt
  let q := fun s : ℝ ↦ -((T_neg s) (I_vec s)); have hq0 : q 0 = 0 := by simp [q, I_vec]
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (-Matrix.toEuclideanLin k₀ (q s) - h_ext s) s := fun s ↦ by
    have hprod := (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).hasDerivAt_of_bilinear
        (fun _ ↦ hTn s) (fun _ ↦ hIv s)
    refine hprod.fun_neg.congr_deriv ?_
    have hinv : T_neg s * T_pos s = 1 := by
      let P := fun u : ℝ ↦ T_neg u * T_pos u
      have hP : ∀ u : ℝ, HasDerivAt P 0 u := fun u ↦
        ((ContinuousLinearMap.mul ℝ _).hasDerivAt_of_bilinear
          (fun _ ↦ hasDerivAt_exp_smul_const (-L₀) u)
          (fun _ ↦ hasDerivAt_exp_smul_const' L₀ u)).congr_deriv (by
            change NormedSpace.exp (u • -L₀) * (L₀ * NormedSpace.exp (u • L₀)) +
              (NormedSpace.exp (u • -L₀) * -L₀) * NormedSpace.exp (u • L₀) = 0
            rw [mul_neg, neg_mul, mul_assoc, add_neg_cancel])
      have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment (f := P) (f' := fun _ ↦ 0)
        (a := min s 0) (b := max s 0) (C := 0)
        (continuous_iff_continuousAt.mpr fun u ↦ (hP u).continuousAt).continuousOn
        (fun u _ ↦ (hP u).hasDerivWithinAt) (fun _ _ ↦ by simp)
      have ha0 : P 0 = P (min s 0) := sub_eq_zero.mp <| norm_le_zero_iff.mp <|
        (hmvt 0 ⟨min_le_right s 0, le_max_right s 0⟩).trans_eq (zero_mul _)
      have has : P s = P (min s 0) := sub_eq_zero.mp <| norm_le_zero_iff.mp <|
        (hmvt s ⟨min_le_left s 0, le_max_left s 0⟩).trans_eq (zero_mul _)
      change P s = 1; rw [has, ← ha0]; simp [P, T_neg, T_pos]
    have hcancel : (T_neg s) ((T_pos s) (h_ext s)) = h_ext s :=
      show (T_neg s * T_pos s) (h_ext s) = h_ext s by rw [hinv]; rfl
    have hmul_apply : (-L₀ * T_neg s) (I_vec s) =
        -Matrix.toEuclideanLin k₀ ((T_neg s) (I_vec s)) := rfl
    rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hcancel, hmul_apply]
    dsimp only [q]; rw [map_neg, neg_neg]; abel
  let w₁ := fun s : ℝ ↦ Matrix.toEuclideanLin J₀ (q s)
  have hw₁0 : w₁ 0 = 0 := by simp [w₁, hq0]
  have hw₁_deriv : ∀ s : ℝ, HasDerivAt w₁
      (-Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (w₁ s)) -
        Matrix.toEuclideanLin J₀ (h_ext s)) s := fun s ↦ by
    refine ((Matrix.toEuclideanLin J₀).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hq_deriv s)).congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', map_sub, map_neg, w₁]; congr 2
    simp only [k₀, J₀, ← datasetJacobianMatrix_transpose_mul_self, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  refine ⟨w₁, hw₁0, hw₁_deriv, ?_⟩
  set M_h : ℝ := 2 * L_X / lam * r₀ ^ 2
  have hh_le : ∀ s : ℝ, 0 ≤ s → ‖h_ext s‖ ≤ M_h := fun s hs ↦ by
    have hrem := norm_shallowNetVec_sub_linearizedNetVec_le hΦ 𝒳 θ₀ (θ s)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (quenched_norm_paramFlow_sub_init_le hΦ hreg hs) 2
    rw [mul_pow, div_pow, Real.sq_sqrt hlam_pos.le] at hsq
    dsimp only [h_ext]; rw [show θ_ext s = θ s by simp [θ_ext, max_eq_left hs]]
    exact hrem.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
      (by simp only [M_h]; ring))
  let W := fun s ↦ Real.exp (lam * s) * ‖w₁ s‖ ^ 2
  let W' := fun s ↦ Real.exp (lam * s) * (lam * ‖w₁ s‖ ^ 2 +
    2 * ⟪w₁ s, -Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (w₁ s)) -
      Matrix.toEuclideanLin J₀ (h_ext s)⟫)
  have hW_deriv : ∀ s : ℝ, HasDerivAt W (W' s) s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul lam).exp
    exact (hexp.mul (hw₁_deriv s).norm_sq).congr_deriv (by simp only [W']; ring)
  let BW := fun s ↦ (M_h ^ 2 / lam) * (Real.exp (lam * s) - 1)
  let BW' := fun s ↦ M_h ^ 2 * Real.exp (lam * s)
  have hBW_deriv : ∀ s : ℝ, HasDerivAt BW (BW' s) s := fun s ↦
    ((((hasDerivAt_id' s).const_mul lam).exp.sub_const 1).const_mul
      (M_h ^ 2 / lam)).congr_deriv (by simp only [BW', mul_one]; field_simp [hlam_pos.ne'])
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun s _ ↦ (hW_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hW_deriv s).hasDerivWithinAt) (by simp [W, BW, hw₁0])
    (fun s _ ↦ (hBW_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hBW_deriv s).hasDerivWithinAt) (fun s hs ↦ by
      set a := Matrix.toEuclideanLin J₀ᵀ (w₁ s)
      have hadj : 2 * ⟪w₁ s, -Matrix.toEuclideanLin J₀ a - Matrix.toEuclideanLin J₀ (h_ext s)⟫ =
          -2 * ‖a‖ ^ 2 - 2 * ⟪a, h_ext s⟫ := by
        rw [inner_sub_right, inner_neg_right,
          inner_datasetJacobianMatrix_eq_transpose Φ Φ' 𝒳 θ₀ (w₁ s) a,
          inner_datasetJacobianMatrix_eq_transpose Φ Φ' 𝒳 θ₀ (w₁ s) (h_ext s),
          real_inner_self_eq_norm_sq]; ring
      have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm a (h_ext s))
      have hsq_complete : -2 * ‖a‖ ^ 2 - 2 * ⟪a, h_ext s⟫ ≤ -‖a‖ ^ 2 + ‖h_ext s‖ ^ 2 := by
        nlinarith [sq_nonneg (‖a‖ - ‖h_ext s‖)]
      have hcoerc : lam * ‖w₁ s‖ ^ 2 ≤ ‖a‖ ^ 2 := lam_mul_norm_J0_sq_le (q s)
      have hh_sq := pow_le_pow_left₀ (norm_nonneg _) (hh_le s hs.1) 2
      exact (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)) (right_mem_Icc.mpr ht)
  have hBW_le : BW t ≤ Real.exp (lam * t) * (M_h ^ 2 / lam) :=
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (mul_comm _ _)
  have hw_sq : ‖w₁ t‖ ^ 2 ≤ (M_h / σMin) ^ 2 := by
    have h2 := le_of_mul_le_mul_left (hle.trans hBW_le) (Real.exp_pos (lam * t))
    rwa [div_pow, Real.sq_sqrt hlam_pos.le]
  refine (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hw_sq).trans_eq ?_
  have hlam_sq : lam = σMin ^ 2 := (Real.sq_sqrt hlam_pos.le).symm
  simp only [M_h, hlam_sq]; field_simp [hσ_pos.ne']

/-- Sharpened parameter-space linearization error bound with prefactor `6 ≤ 8 + 20 σ_max^2`. -/
theorem quenched_norm_paramFlow_sub_linParamFlow_le_six (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖paramFlow Φ Φ' 𝒳 y θ₀ t - linParamFlow Φ Φ' 𝒳 y θ₀ t‖ ≤
      6 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ /
        (Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))) ^ 3 *
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 := by
  rcases exists_linearization_corr_flow hΦ hreg ht with ⟨w₁, hw₁0, hw₁_deriv, hw₁_le⟩
  set k₀ := empiricalNTKMatrix Φ Φ' 𝒳 θ₀; set J₀ := datasetJacobianMatrix Φ Φ' 𝒳 θ₀
  set lam := symmLamMin k₀; set σMin := Real.sqrt lam
  set L_X := anchoredDatasetJacLip Φ Φ' 𝒳 θ₀; set r₀ := ‖shallowNetVec Φ 𝒳 θ₀ - y‖
  have hlam_pos : 0 < lam := hreg.symmLamMin_pos
  have hσ_pos : 0 < σMin := hreg.sqrt_symmLamMin_pos
  have hL0 : 0 ≤ L_X := anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀
  let θ := paramFlow Φ Φ' 𝒳 y θ₀; let θbar := linParamFlow Φ Φ' 𝒳 y θ₀
  let z := fun s : ℝ ↦ θ s - θbar s - w₁ s
  let Δ := fun s ↦
    Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ s)) (shallowNetVec Φ 𝒳 (θ s) - y) -
      Matrix.toEuclideanLin J₀ (shallowNetVec Φ 𝒳 (θ s) - y)
  let z' := fun s ↦ -Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (z s)) - Δ s
  have hz_cont : ContinuousOn z (Icc 0 t) :=
    (((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self).sub
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).continuousAt).continuousOn).sub
      (continuous_iff_continuousAt.mpr fun s ↦ (hw₁_deriv s).continuousAt).continuousOn
  have hz_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt z (z' s) (Ici s) s := fun s hs ↦ by
    refine ((((hasDerivWithinAt_paramFlow hΦ 𝒳 y θ₀ hs.1).mono (Ici_subset_Ici.mpr hs.1)).fun_sub
      ((hasDerivAt_linParamFlow Φ Φ' 𝒳 y θ₀ s).hasDerivWithinAt (s := Ici s))).fun_sub
      ((hw₁_deriv s).hasDerivWithinAt (s := Ici s))).congr_deriv ?_
    set f_res := shallowNetVec Φ 𝒳 (θ s) - y
    set flin_res := linearizedNetVec Φ Φ' 𝒳 θ₀ (θbar s) - y
    set h_s := shallowNetVec Φ 𝒳 (θ (max s 0)) - linearizedNetVec Φ Φ' 𝒳 θ₀ (θ (max s 0))
    have hf_diff : f_res - flin_res = h_s + Matrix.toEuclideanLin J₀ᵀ (θ s - θbar s) := by
      have hmax : h_s = shallowNetVec Φ 𝒳 (θ s) - linearizedNetVec Φ Φ' 𝒳 θ₀ (θ s) := by
        simp [h_s, max_eq_left hs.1]
      have hlin : Matrix.toEuclideanLin J₀ᵀ (θ s - θbar s) =
          Matrix.toEuclideanLin J₀ᵀ (θ s - θ₀) - Matrix.toEuclideanLin J₀ᵀ (θbar s - θ₀) := by
        rw [← map_sub]; congr 1; abel
      dsimp only [f_res, flin_res]; rw [hmax, hlin,
        linearizedNetVec_eq_add_toEuclideanLin Φ Φ' 𝒳 θ₀ (θ s),
        linearizedNetVec_eq_add_toEuclideanLin Φ Φ' 𝒳 θ₀ (θbar s)]; abel
    have hJ0_flin : Matrix.toEuclideanLin J₀ flin_res = Matrix.toEuclideanLin J₀ f_res -
        (Matrix.toEuclideanLin J₀ h_s +
          Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (θ s - θbar s))) := by
      have hsub := congrArg (Matrix.toEuclideanLin J₀) hf_diff
      rw [map_sub, map_add] at hsub; exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hsub).symm
    have hz_lin : Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (z s)) =
        Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (θ s - θbar s)) -
          Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (w₁ s)) := by
      dsimp only [z]; rw [map_sub, map_sub]
    rw [empiricalRiskGrad_eq_toEuclideanLin]; dsimp only [z', Δ]
    change -Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ s)) f_res -
        -Matrix.toEuclideanLin J₀ flin_res -
        (-Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (w₁ s)) -
          Matrix.toEuclideanLin J₀ h_s) =
      -Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (z s)) -
        (Matrix.toEuclideanLin (datasetJacobianMatrix Φ Φ' 𝒳 (θ s)) f_res -
          Matrix.toEuclideanLin J₀ f_res)
    rw [hJ0_flin, hz_lin]; abel
  have hz_le : ‖z t‖ ≤ 4 * L_X / σMin ^ 3 * r₀ ^ 2 := by
    let r_vec := fun s ↦ shallowNetVec Φ 𝒳 (θ s) - y
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let K_lin : ℝ := 1 + 4 * L_X / σMin ^ 3 * (4 * r₀ + 3) + 2 * L_X / σMin * (r₀ + 1) * t
    have hK_pos : 0 < K_lin := by positivity
    let ε : ℝ := min 1 (δ / K_lin)
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ hK_pos)
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    let ψ := fun s ↦ Real.sqrt (‖r_vec s‖ ^ 2 + ε ^ 2)
    let ψ' := fun s ↦ -‖empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖ ^ 2 / ψ s
    have hψ_pos : ∀ s : ℝ, 0 < ‖r_vec s‖ ^ 2 + ε ^ 2 := fun s ↦ by positivity
    have hψ_cont : ContinuousOn ψ (Icc 0 t) := Real.continuous_sqrt.comp_continuousOn
      (((((continuous_shallowNetVec hΦ.continuous 𝒳).sub continuous_const).norm.pow 2).add
        continuous_const).comp_continuousOn
        ((continuousOn_paramFlow hΦ 𝒳 y θ₀).mono Icc_subset_Ici_self))
    have hψ_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt ψ (ψ' s) (Ici s) s := fun s hs ↦
      (((hasDerivWithinAt_residual_sq hΦ 𝒳 y θ₀ hs.1).add_const (ε ^ 2)).sqrt
        (hψ_pos s).ne').congr_deriv (by simp only [ψ', ψ]; ring)
    let ζ := fun s ↦ Real.sqrt (‖z s‖ ^ 2 + ε ^ 2)
    let ζ' := fun s ↦ ⟪z s, z' s⟫ / ζ s
    have hζ_pos : ∀ s : ℝ, 0 < ‖z s‖ ^ 2 + ε ^ 2 := fun s ↦ by positivity
    have hζ_cont : ContinuousOn ζ (Icc 0 t) :=
      Real.continuous_sqrt.comp_continuousOn ((hz_cont.norm.pow 2).add continuousOn_const)
    have hζ_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt ζ (ζ' s) (Ici s) s := fun s hs ↦
      ((((hz_deriv s hs).norm_sq).add_const (ε ^ 2)).sqrt (hζ_pos s).ne').congr_deriv
        (by simp only [ζ', ζ]; ring)
    let C_rate : ℝ := 2 * L_X / σMin * (r₀ + ε) * ε
    let Bz := fun s ↦ ε + 4 * L_X / (σMin * lam) * (ψ 0 - ψ s) ^ 2 +
      8 * L_X / (σMin * lam) * ε * (ψ 0 - ψ s) + C_rate * s
    let Bz' := fun s ↦ 8 * L_X / (σMin * lam) * (ψ 0 - ψ s + ε) * (-ψ' s) + C_rate
    have hBz_cont : ContinuousOn Bz (Icc 0 t) :=
      ((continuousOn_const.add
        (continuousOn_const.mul ((continuousOn_const.sub hψ_cont).pow 2))).add
        (continuousOn_const.mul (continuousOn_const.sub hψ_cont))).add
        (continuousOn_const.mul continuousOn_id)
    have hBz_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Bz (Bz' s) (Ici s) s := fun s hs ↦ by
      have hd_diff : HasDerivWithinAt (fun u ↦ ψ 0 - ψ u) (-ψ' s) (Ici s) s :=
        ((hasDerivWithinAt_const s (Ici s) (ψ 0)).fun_sub (hψ_deriv s hs)).congr_deriv (zero_sub _)
      have h1 := (hd_diff.pow 2).const_mul (4 * L_X / (σMin * lam))
      have h2 := hd_diff.const_mul (8 * L_X / (σMin * lam) * ε)
      have h3 : HasDerivWithinAt (fun u : ℝ ↦ C_rate * u) C_rate (Ici s) s := by
        simpa using ((hasDerivAt_id' s).const_mul C_rate).hasDerivWithinAt
      exact (((hasDerivWithinAt_const s (Ici s) ε).add h1).add h2 |>.add h3).congr_deriv
        (by simp only [Bz']; ring)
    have hζ0 : ζ 0 ≤ Bz 0 := by
      have hz0 : z 0 = 0 := by simp [z, θ, θbar, hw₁0]
      simp [ζ, Bz, hz0, Real.sqrt_sq hε_pos.le]
    have hbd_z : ∀ s ∈ Ico 0 t, ζ' s ≤ Bz' s := fun s hs ↦ by
      have hζs_pos : 0 < ζ s := Real.sqrt_pos.mpr (hζ_pos s)
      have hz_le_ζs : ‖z s‖ ≤ ζ s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
      have hdamping : ⟪z s, Matrix.toEuclideanLin J₀ (Matrix.toEuclideanLin J₀ᵀ (z s))⟫ =
          ‖Matrix.toEuclideanLin J₀ᵀ (z s)‖ ^ 2 := by
        rw [inner_datasetJacobianMatrix_eq_transpose, real_inner_self_eq_norm_sq]
      have hinner_le : ⟪z s, z' s⟫ ≤ ‖z s‖ * ‖Δ s‖ := by
        dsimp only [z']
        rw [inner_sub_right, inner_neg_right, hdamping]
        have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (z s) (Δ s))
        linarith [sq_nonneg ‖Matrix.toEuclideanLin J₀ᵀ (z s)‖]
      have hζ'_le_Δ : ζ' s ≤ ‖Δ s‖ := by
        dsimp only [ζ']
        rw [div_le_iff₀ hζs_pos]
        exact hinner_le.trans ((mul_le_mul_of_nonneg_right hz_le_ζs (norm_nonneg _)).trans_eq
          (mul_comm _ _))
      set b := ‖r_vec s‖
      set a := ‖empiricalRiskGrad Φ Φ' 𝒳 y (θ s)‖
      have hψs_pos : 0 < ψ s := Real.sqrt_pos.mpr (hψ_pos s)
      have hΔ_prod : ‖Δ s‖ ≤ 2 * L_X / σMin * (r₀ - b) * b := by
        have h1 := norm_datasetJacobianMatrix_sub_mul_le hΦ 𝒳 (θ s) θ₀ (r_vec s)
        have h2 := quenched_norm_paramFlow_sub_init_le_sub_residual hΦ hreg hs.1
        refine h1.trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 hL0) (norm_nonneg _)).trans_eq ?_)
        dsimp only [L_X, σMin, k₀, r₀, b, r_vec, θ]; ring
      have hb_le_r₀ : b ≤ r₀ :=
        (quenched_norm_shallowNetVec_sub_le hΦ hreg hs.1).trans
          (mul_le_of_le_one_right (norm_nonneg _)
            (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs.1)))
      have hr0_le_ψ0 : r₀ ≤ ψ 0 := by
        rw [show r₀ = ‖r_vec 0‖ by simp [r_vec, r₀, θ]]
        exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
      have hψs_le : ψ s ≤ b + ε := Real.sqrt_le_iff.mpr
        ⟨by positivity [norm_nonneg (r_vec s)], by nlinarith [norm_nonneg (r_vec s), hε_pos.le]⟩
      have hdiff1 : r₀ - b ≤ ψ 0 - ψ s + ε := by linarith
      have hdiff_nn : 0 ≤ r₀ - b := sub_nonneg.mpr hb_le_r₀
      have hneg_ψ'_nn : 0 ≤ -ψ' s := by
        dsimp only [ψ']; rw [neg_div, neg_neg]; positivity
      have hb_le_deriv : b ≤ (4 / lam) * (-ψ' s) + ε := by
        rcases le_or_gt b ε with hbε | hbε
        · have : 0 ≤ (4 / lam) * (-ψ' s) := mul_nonneg (by positivity) hneg_ψ'_nn
          linarith
        · have hcoerc : (σMin / 2) * b ≤ a := by
            have hc := half_sqrt_symmLamMin_mul_le_norm_jacobian hΦ
              (global_step_bound hΦ hreg hs.1) (r_vec s)
            rwa [← empiricalRiskGrad_eq_toEuclideanLin] at hc
          have hsq : (lam / 4) * b ^ 2 ≤ a ^ 2 := by
            have h2 := pow_le_pow_left₀ (by positivity) hcoerc 2
            rw [mul_pow, div_pow, Real.sq_sqrt hlam_pos.le] at h2
            norm_num at h2; exact h2
          have hmul : (b - ε) * ψ s ≤ b ^ 2 := by
            have := mul_le_mul_of_nonneg_left hψs_le (sub_pos.mpr hbε).le
            nlinarith [sq_nonneg ε]
          have hdiv : b - ε ≤ (4 / lam) * (-ψ' s) := by
            dsimp only [ψ']
            rw [neg_div, neg_neg, mul_div_assoc', le_div_iff₀ hψs_pos]
            have h4 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 / lam)
            rw [show (4 / lam) * ((lam / 4) * b ^ 2) = b ^ 2 by field_simp [hlam_pos.ne']] at h4
            exact hmul.trans (h4.trans_eq (by ring))
          linarith
      have hprod_le : (r₀ - b) * b ≤
          (ψ 0 - ψ s + ε) * ((4 / lam) * (-ψ' s)) + (r₀ + ε) * ε := by
        have hp1 := mul_le_mul hdiff1 hb_le_deriv (norm_nonneg _) (hdiff_nn.trans hdiff1)
        have hp2 : ψ 0 - ψ s + ε ≤ r₀ + ε := by
          have hψ0_le : ψ 0 ≤ r₀ + ε := Real.sqrt_le_iff.mpr ⟨by positivity, by
            rw [show r_vec 0 = shallowNetVec Φ 𝒳 θ₀ - y by simp [r_vec, θ]]
            exact sub_nonneg.mp ((by ring : (r₀ + ε) ^ 2 - (r₀ ^ 2 + ε ^ 2) = 2 * r₀ * ε) ▸
              by positivity)⟩
          have hε_le_ψs : ε ≤ ψ s := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
          exact add_le_add ((sub_le_sub hψ0_le hε_le_ψs).trans_eq (add_sub_cancel_right r₀ ε))
            le_rfl
        have h1 : (ψ 0 - ψ s + ε) * ((4 / lam) * (-ψ' s) + ε) =
            (ψ 0 - ψ s + ε) * ((4 / lam) * (-ψ' s)) + (ψ 0 - ψ s + ε) * ε := mul_add _ _ _
        have h2 := mul_le_mul_of_nonneg_right hp2 hε_pos.le
        exact hp1.trans (h1.trans_le (add_le_add le_rfl h2))
      have hmul := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ 2 * L_X / σMin)
      exact hζ'_le_Δ.trans (((hΔ_prod.trans_eq (mul_assoc _ _ _)).trans hmul).trans_eq
        (by dsimp only [Bz', C_rate]; ring))
    have hle := image_le_of_deriv_right_le_deriv_boundary hζ_cont hζ_deriv hζ0 hBz_cont hBz_deriv
      hbd_z (right_mem_Icc.mpr ht)
    have hz_le_ζ : ‖z t‖ ≤ ζ t := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
    have hψ0_le : ψ 0 ≤ r₀ + ε := Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [show r_vec 0 = shallowNetVec Φ 𝒳 θ₀ - y by simp [r_vec, θ]]
      exact sub_nonneg.mp ((by ring : (r₀ + ε) ^ 2 - (r₀ ^ 2 + ε ^ 2) = 2 * r₀ * ε) ▸
        by positivity)⟩
    have hdiff_le : ψ 0 - ψ t ≤ r₀ + ε := (sub_le_self (ψ 0) (Real.sqrt_nonneg _)).trans hψ0_le
    have hdiff_nn : 0 ≤ ψ 0 - ψ t := by
      have hr_le : ‖r_vec t‖ ≤ r₀ :=
        (quenched_norm_shallowNetVec_sub_le hΦ hreg ht).trans
          (mul_le_of_le_one_right (norm_nonneg _)
            (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht)))
      exact sub_nonneg.mpr <| Real.sqrt_le_sqrt <| by
        rw [show r_vec 0 = shallowNetVec Φ 𝒳 θ₀ - y by simp [r_vec, θ]]
        exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hr_le 2) le_rfl
    have hlam_sq : lam = σMin ^ 2 := (Real.sq_sqrt hlam_pos.le).symm
    have hcoeff : 4 * L_X / (σMin * lam) = 4 * L_X / σMin ^ 3 := by rw [hlam_sq]; ring
    have hcoeff8 : 8 * L_X / (σMin * lam) = 8 * L_X / σMin ^ 3 := by rw [hlam_sq]; ring
    have hsq_expand : (ψ 0 - ψ t) ^ 2 ≤ r₀ ^ 2 + (2 * r₀ + 1) * ε :=
      (pow_le_pow_left₀ hdiff_nn hdiff_le 2).trans <|
        (by ring : (r₀ + ε) ^ 2 = r₀ ^ 2 + 2 * r₀ * ε + ε * ε).trans_le <|
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hε_le_one hε_pos.le)).trans_eq (by ring)
    have hBz_bound : Bz t ≤ 4 * L_X / σMin ^ 3 * r₀ ^ 2 + K_lin * ε := by
      dsimp only [Bz, C_rate, K_lin]
      rw [hcoeff, hcoeff8]
      have h1 : 4 * L_X / σMin ^ 3 * (ψ 0 - ψ t) ^ 2 ≤
          4 * L_X / σMin ^ 3 * r₀ ^ 2 + 4 * L_X / σMin ^ 3 * (2 * r₀ + 1) * ε :=
        (mul_le_mul_of_nonneg_left hsq_expand (by positivity)).trans_eq (by ring)
      have h2 : 8 * L_X / σMin ^ 3 * ε * (ψ 0 - ψ t) ≤
          4 * L_X / σMin ^ 3 * (2 * r₀ + 2) * ε :=
        (mul_le_mul_of_nonneg_left (hdiff_le.trans (add_le_add le_rfl hε_le_one))
          (by positivity)).trans_eq (by ring)
      have h3 : 2 * L_X / σMin * (r₀ + ε) * ε * t ≤
          2 * L_X / σMin * (r₀ + 1) * t * ε :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε_le_one) (by positivity))
            hε_pos.le) ht).trans_eq (by ring)
      exact (add_le_add (add_le_add (add_le_add le_rfl h1) h2) h3).trans_eq (by ring)
    have hKε_le : K_lin * ε ≤ δ := by
      have : ε ≤ δ / K_lin := min_le_right _ _
      exact (mul_le_mul_of_nonneg_left this hK_pos.le).trans_eq (mul_div_cancel₀ δ hK_pos.ne')
    exact hz_le_ζ.trans (hle.trans (hBz_bound.trans (add_le_add le_rfl hKε_le)))
  calc ‖θ t - θbar t‖ = ‖w₁ t + z t‖ := congrArg norm (by simp only [z]; abel)
    _ ≤ ‖w₁ t‖ + ‖z t‖ := norm_add_le _ _
    _ ≤ 2 * L_X / σMin ^ 3 * r₀ ^ 2 + 4 * L_X / σMin ^ 3 * r₀ ^ 2 := add_le_add hw₁_le hz_le
    _ = 6 * L_X / σMin ^ 3 * r₀ ^ 2 := by ring

/-- Verbatim quenched display constants: since `6 ≤ 8 + 20 σ_max^2` and `2 ≤ 4`, the sharpened
constant-free bounds imply all four polynomial/exponential display estimates for every `σMax : ℝ`
(including `symmLamMax k₀` or `√(symmLamMax k₀)`). -/
theorem quenched_montanari_display_bounds (hΦ : IsBoundedLipActivation Φ Φ')
    (hreg : IsQuenchedLinearizationRegime Φ Φ' 𝒳 y θ₀)
    (x : EuclideanSpace ℝ (Fin n₀)) (σMax : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let σMin := Real.sqrt (symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀))
    ‖paramFlow Φ Φ' 𝒳 y θ₀ t - θ₀‖ ≤
        2 / σMin * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ∧
      ‖paramFlow Φ Φ' 𝒳 y θ₀ t - linParamFlow Φ Φ' 𝒳 y θ₀ t‖ ≤
        (8 + 20 * σMax ^ 2) * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ / σMin ^ 3 *
          ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 ∧
      ‖shallowNetVec Φ 𝒳 (paramFlow Φ Φ' 𝒳 y θ₀ t) - y‖ ^ 2 ≤
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 *
          Real.exp (-(symmLamMin (empiricalNTKMatrix Φ Φ' 𝒳 θ₀) / 2) * t) ∧
      |shallowNet Φ x (paramFlow Φ Φ' 𝒳 y θ₀ t) -
          linearizedNet Φ Φ' x θ₀ (linParamFlow Φ Φ' 𝒳 y θ₀ t)| ≤
        4 * anchoredJacLip Φ Φ' x θ₀ / σMin ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 +
          (8 + 20 * σMax ^ 2) * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ / σMin ^ 3 *
            ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * ‖shallowNetGrad Φ Φ' x θ₀‖ := by
  intro σMin
  have hσ_pos : 0 < σMin := hreg.sqrt_symmLamMin_pos
  have hL_X : 0 ≤ anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ := anchoredDatasetJacLip_nonneg Φ Φ' 𝒳 θ₀
  have hL_x : 0 ≤ anchoredJacLip Φ Φ' x θ₀ := anchoredJacLip_nonneg Φ Φ' x θ₀
  have h6 : 6 ≤ 8 + 20 * σMax ^ 2 := by nlinarith [sq_nonneg σMax]
  have hp6 := quenched_norm_paramFlow_sub_linParamFlow_le_six hΦ hreg ht
  have hp_disp : ‖paramFlow Φ Φ' 𝒳 y θ₀ t - linParamFlow Φ Φ' 𝒳 y θ₀ t‖ ≤
      (8 + 20 * σMax ^ 2) * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ / σMin ^ 3 *
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 := by
    refine hp6.trans ?_
    change 6 * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ / σMin ^ 3 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 ≤ _
    gcongr
  refine ⟨quenched_norm_paramFlow_sub_init_le hΦ hreg ht, hp_disp,
    quenched_norm_shallowNetVec_sub_sq_le hΦ hreg ht, ?_⟩
  set θ_t := paramFlow Φ Φ' 𝒳 y θ₀ t; set θbar_t := linParamFlow Φ Φ' 𝒳 y θ₀ t
  have htri : |shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θbar_t| ≤
      |shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θ_t| +
        |linearizedNet Φ Φ' x θ₀ θ_t - linearizedNet Φ Φ' x θ₀ θbar_t| := by
    rw [show shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θbar_t =
        (shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θ_t) +
          (linearizedNet Φ Φ' x θ₀ θ_t - linearizedNet Φ Φ' x θ₀ θbar_t) by ring]
    exact abs_add_le _ _
  have h1 : |shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θ_t| ≤
      4 * anchoredJacLip Φ Φ' x θ₀ / σMin ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (quenched_norm_paramFlow_sub_init_le hΦ hreg ht) 2
    have h2 : |shallowNet Φ x θ_t - linearizedNet Φ Φ' x θ₀ θ_t| ≤
        2 * anchoredJacLip Φ Φ' x θ₀ / σMin ^ 2 * ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 :=
      (abs_shallowNet_sub_linearizedNet_le hΦ x θ₀ θ_t).trans
        ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
          (by dsimp only [σMin]; ring))
    refine h2.trans ?_; gcongr; norm_num
  have h2 : |linearizedNet Φ Φ' x θ₀ θ_t - linearizedNet Φ Φ' x θ₀ θbar_t| ≤
      (8 + 20 * σMax ^ 2) * anchoredDatasetJacLip Φ Φ' 𝒳 θ₀ / σMin ^ 3 *
        ‖shallowNetVec Φ 𝒳 θ₀ - y‖ ^ 2 * ‖shallowNetGrad Φ Φ' x θ₀‖ := by
    rw [show linearizedNet Φ Φ' x θ₀ θ_t - linearizedNet Φ Φ' x θ₀ θbar_t =
        ⟪shallowNetGrad Φ Φ' x θ₀, θ_t - θbar_t⟫ by
      rw [linearizedNet_def, linearizedNet_def, add_sub_add_left_eq_sub, ← inner_sub_right]
      congr 1; abel]
    exact (abs_real_inner_le_norm _ _).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right hp_disp (norm_nonneg _)))
  exact htri.trans (add_le_add h1 h2)

end LinearizationBounds
end Papers.arxiv_2509_24544
