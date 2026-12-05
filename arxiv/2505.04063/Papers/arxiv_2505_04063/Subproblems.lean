module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiwen Zheng, Yifei Lou, Guoliang Tian,
   Chao Wang, "Tensor robust principal component analysis via the tensor nuclear over Frobenius
   norm", arXiv:2505.04063 (v1), https://arxiv.org/abs/2505.04063, DOI:
   https://doi.org/10.1007/s10915-025-02944-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04063/README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2505_04063.TSVD

/-!
# Closed-Form ADMM Subproblems for TNF and TNF+ (`arXiv:2505.04063v1`)

This module formalizes the exact closed-form proximal solutions, strong-convexity gaps, and
first-order optimality (Fermat) conditions for the `L`, `H`, `E`, and `D` subproblems of the
TNF-ADMM (Section 3.1, eqs. (12)–(16)) and TNF+-ADMM (Section 4.1, eqs. (24)–(26)) algorithms:

* `tSVT`, `tSVT_eq_of_isOrderedFullTSVD`, `tSVT_dual_witness`, `tSVT_proximal_gap`,
  `tSVT_proximal_le_forall_iff`: tensor singular value thresholding (t-SVT), independence of the
  ordered full t-SVD choice for `0 < τ`, nuclear dual subgradient witness, quadratic gap, and
  specialization to `tnfLagrangian_L_subproblem_eq_tSVT` and
  `tnfPlusLagrangian_L_subproblem_eq_tSVT`.
* `tensorShrink`, `tensorShrink_proximal_gap`, `tensorShrink_proximal_le_forall_iff`,
  `abs_sub_tensorShrink_le`, `tFrobNormSq_sub_tensorShrink_le`,
  `frechetGrad_tensorL1Norm_of_tensorShrink`, `exists_frechetGrad_tensorL1Norm_bound`: elementwise
  soft thresholding via `EuclideanSpace.softThreshold`, proximal optimality, `ℓ₁` subgradient
  bounds, and specialization to `tnfLagrangian_E_subproblem_eq_tensorShrink` and
  `tnfPlusLagrangian_E_subproblem_eq_tensorShrink`.
* `cardanoScale`, `cardanoScale_eq_radicals`, `one_le_cardanoScale`, `cardanoScale_cubed_sub_sq`,
  `inv_norm_proximal_le_forall`, `inv_norm_proximal_zero_le_forall`, `inv_norm_proximal_fermat`:
  Cardano cubic scale factor for the norm-ratio proximal subproblem `ρ / ‖H‖ + (μ / 2) * ‖H - K‖²`,
  global minimization over `H ≠ 0` (both `K ≠ 0` and `K = 0`), Fermat stationarity, and
  specializations to `tnfLagrangian_H_*`, `tnfPlusLagrangian_H_fermat`, and
  `tnfPlusLagrangian_D_*` (using `μ₃` and `E + U / μ₃` consistent with eq. (24)).
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix
open Matrix

private lemma quad_add_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} (hμ : μ ≠ 0) (x y u : E) :
    (μ / 2) * ‖x - y‖ ^ 2 + ⟪u, x - y⟫_ℝ =
      (μ / 2) * ‖x - (y - μ⁻¹ • u)‖ ^ 2 - (μ / 2) * ‖μ⁻¹ • u‖ ^ 2 := by
  have hrw : x - (y - μ⁻¹ • u) = (x - y) + μ⁻¹ • u := by abel
  rw [hrw, norm_add_sq_real, inner_smul_right]
  have hcomm : ⟪x - y, u⟫_ℝ = ⟪u, x - y⟫_ℝ := real_inner_comm _ _
  have hm : μ / 2 * (2 * (μ⁻¹ * ⟪u, x - y⟫_ℝ)) = ⟪u, x - y⟫_ℝ := by field_simp [hμ]
  rw [hcomm]; linarith [hm]

private lemma two_quad_add_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ₁ μ₂ : ℝ} (hμ : μ₁ + μ₂ ≠ 0) (x y₁ y₂ u₁ u₂ : E) :
    let a : E := (μ₁ + μ₂)⁻¹ • (μ₁ • y₁ + μ₂ • y₂ - u₁ - u₂)
    (μ₁ / 2) * ‖x - y₁‖ ^ 2 + ⟪u₁, x - y₁⟫_ℝ + ((μ₂ / 2) * ‖x - y₂‖ ^ 2 + ⟪u₂, x - y₂⟫_ℝ) =
      ((μ₁ + μ₂) / 2) * ‖x - a‖ ^ 2 +
        ((μ₁ / 2) * ‖y₁‖ ^ 2 - ⟪u₁, y₁⟫_ℝ + (μ₂ / 2) * ‖y₂‖ ^ 2 - ⟪u₂, y₂⟫_ℝ -
          ((μ₁ + μ₂) / 2) * ‖a‖ ^ 2) := by
  intro a
  have ha : (μ₁ + μ₂) • a = μ₁ • y₁ + μ₂ • y₂ - u₁ - u₂ := by
    dsimp [a]; rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
  have hlin : (μ₁ + μ₂) * ⟪x, a⟫_ℝ =
      μ₁ * ⟪x, y₁⟫_ℝ + μ₂ * ⟪x, y₂⟫_ℝ - ⟪u₁, x⟫_ℝ - ⟪u₂, x⟫_ℝ := by
    rw [← inner_smul_right, ha, inner_sub_right, inner_sub_right, inner_add_right,
      inner_smul_right, inner_smul_right, real_inner_comm x u₁, real_inner_comm x u₂]
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, inner_sub_right, inner_sub_right]
  linarith [hlin]

private lemma eq_of_quad_gap {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {c : ℝ} (hc : 0 < c) {xStar x : E}
    (hgap : ∀ y : E, f xStar + c * ‖y - xStar‖ ^ 2 ≤ f y) :
    (∀ y : E, f x ≤ f y) ↔ x = xStar := by
  refine ⟨fun hmin ↦ ?_, fun h y ↦ ?_⟩
  · have hsq0 : c * ‖x - xStar‖ ^ 2 ≤ 0 := by linarith [hmin xStar, hgap x]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hsq0 hc) (sq_nonneg _))))
  · rw [h]; linarith [hgap y, mul_nonneg hc.le (sq_nonneg ‖y - xStar‖)]

private lemma eq_of_tFrob_quad_gap {n₁ n₂ n₃ : ℕ} {f : Tensor3 n₁ n₂ n₃ → ℝ}
    {c : ℝ} (hc : 0 < c) {XStar X : Tensor3 n₁ n₂ n₃}
    (hgap : ∀ Y, f XStar + c * tFrobNormSq (Y - XStar) ≤ f Y) :
    (∀ Y, f X ≤ f Y) ↔ X = XStar := by
  have hiff := eq_of_quad_gap (f := fun v ↦ f (ofVec v)) hc (xStar := toVec XStar) (x := toVec X)
    fun y ↦ by
      have h := hgap (ofVec y)
      rw [← norm_toVec_sq, toVec_sub, toVec_ofVec] at h
      simpa [ofVec_toVec] using h
  exact ⟨fun h ↦ toVec.injective (hiff.mp fun y ↦ by simpa [ofVec_toVec] using h (ofVec y)),
    by rintro rfl Y; simpa [ofVec_toVec] using hiff.mpr rfl (toVec Y)⟩

/-! ### Tensor Singular Value Thresholding (`tSVT`, Section 3.1 eqs. (12)–(13)) -/

section TSVT

open scoped Matrix.Norms.L2Operator

/-- Tensor singular value thresholding operator `D_τ(A) = U * S_τ * Vᵀ` (eqs. (12)–(13)),
shrinking each real Fourier singular value `σ` to `max (σ - τ) 0`. -/
noncomputable def tSVT {n₁ n₂ n₃ : ℕ} [NeZero n₃] (τ : ℝ)
    (A : Tensor3 n₁ n₂ n₃) : Tensor3 n₁ n₂ n₃ :=
  let h := exists_orderedFullTSVD A
  let U := Classical.choose h
  let S := Classical.choose (Classical.choose_spec h)
  let V := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let Sτ : Tensor3 n₁ n₂ n₃ := tIfftReal fun ξ ↦ Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
    if (i : ℕ) = (j : ℕ) then ((max ((tFftReal S ξ i j).re - τ) 0 : ℝ) : ℂ) else 0
  tMul (tMul U Sτ) (tTranspose V)

lemma tSVT_def {n₁ n₂ n₃ : ℕ} [NeZero n₃] (τ : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    tSVT τ A =
      let h := exists_orderedFullTSVD A
      let U := Classical.choose h
      let S := Classical.choose (Classical.choose_spec h)
      let V := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let Sτ : Tensor3 n₁ n₂ n₃ := tIfftReal fun ξ ↦ Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
        if (i : ℕ) = (j : ℕ) then ((max ((tFftReal S ξ i j).re - τ) 0 : ℝ) : ℂ) else 0
      tMul (tMul U Sτ) (tTranspose V) := by rfl

private lemma isConjSymmFreq_tSVT_diag {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (τ : ℝ) (S : Tensor3 n₁ n₂ n₃) :
    IsConjSymmFreq (fun ξ ↦ Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
      if (i : ℕ) = (j : ℕ) then ((max ((tFftReal S ξ i j).re - τ) 0 : ℝ) : ℂ) else 0) := by
  intro ξ; ext i j
  have hS := congrFun (congrFun (isConjSymmFreq_tFftReal S ξ) i) j
  have hre : (tFftReal S (-ξ) i j).re = (tFftReal S ξ i j).re := by
    simpa using congrArg Complex.re hS
  simp only [Matrix.map_apply, Matrix.of_apply, hre]
  split_ifs <;> simp

private lemma isOrderedFullTSVD_tSVT_factors {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (τ : ℝ) {A : Tensor3 n₁ n₂ n₃}
    {U : Tensor3 n₁ n₁ n₃} {S : Tensor3 n₁ n₂ n₃} {V : Tensor3 n₂ n₂ n₃}
    (hSVD : IsOrderedFullTSVD A U S V) :
    let Sτ : Tensor3 n₁ n₂ n₃ := tIfftReal fun ξ ↦ Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
      if (i : ℕ) = (j : ℕ) then ((max ((tFftReal S ξ i j).re - τ) 0 : ℝ) : ℂ) else 0
    IsOrderedFullTSVD (tMul (tMul U Sτ) (tTranspose V)) U Sτ V := by
  intro Sτ
  have hSτ_fft : tFftReal Sτ = fun ξ ↦ Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
      if (i : ℕ) = (j : ℕ) then ((max ((tFftReal S ξ i j).re - τ) 0 : ℝ) : ℂ) else 0 :=
    tFftReal_tIfftReal_of_isConjSymmFreq (isConjSymmFreq_tSVT_diag τ S)
  rw [isOrderedFullTSVD_def, isFullTSVD_iff]
  refine ⟨⟨hSVD.1.1, ?_, hSVD.1.2.2.1, rfl⟩, ?_, ?_⟩
  · rw [isFDiagonal_iff_tFftReal, hSτ_fft]
    intro ξ i j hij
    simp [hij]
  · intro ξ j
    rw [hSτ_fft]
    simp
  · intro ξ a b hab
    rw [hSτ_fft]
    simp only [Matrix.of_apply, Fin.val_castLE, ↓reduceIte, Complex.ofReal_re]
    exact max_le_max_right 0 (sub_le_sub_right (hSVD.2.2 ξ hab) τ)

private lemma l2_opNorm_diag_le_one {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℂ)
    (hdiag : ∀ (i : Fin n₁) (j : Fin n₂), (i : ℕ) ≠ (j : ℕ) → M i j = 0)
    (hbound : ∀ k : Fin (min n₁ n₂),
      ‖M (Fin.castLE (Nat.min_le_left n₁ n₂) k)
        (Fin.castLE (Nat.min_le_right n₁ n₂) k)‖ ≤ 1) :
    ‖M‖ ≤ 1 := by
  let iL := Fin.castLE (Nat.min_le_left n₁ n₂)
  let iR := Fin.castLE (Nat.min_le_right n₁ n₂)
  refine l2_opNorm_le_of_bound M zero_le_one fun x ↦ ?_
  rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Real.sqrt_le_sqrt ?_
  have hcast : ∑ i : Fin n₁, ‖M.toEuclideanLin x i‖ ^ 2 =
      ∑ k : Fin (min n₁ n₂), ‖M.toEuclideanLin x (iL k)‖ ^ 2 := by
    refine sum_fin_castLE (Nat.min_le_left n₁ n₂)
      (fun i : Fin n₁ ↦ ‖M.toEuclideanLin x i‖ ^ 2) fun i hi ↦ ?_
    have hzero : M.toEuclideanLin x i = 0 := by
      change ∑ j : Fin n₂, M i j * x j = 0
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hdiag i j (by omega), zero_mul]
    simp [hzero]
  rw [hcast]
  calc ∑ k : Fin (min n₁ n₂), ‖M.toEuclideanLin x (iL k)‖ ^ 2
      ≤ ∑ k : Fin (min n₁ n₂), ‖x (iR k)‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hrow : M.toEuclideanLin x (iL k) = M (iL k) (iR k) * x (iR k) := by
          change ∑ j : Fin n₂, M (iL k) j * x j = _
          rw [Finset.sum_eq_single (iR k)]
          · intro j _ hj
            have hne : (iL k : ℕ) ≠ (j : ℕ) :=
              fun h ↦ hj (Fin.ext (by simpa [iL, iR] using h.symm))
            rw [hdiag (iL k) j hne, zero_mul]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        calc ‖M.toEuclideanLin x (iL k)‖ ^ 2
            = (‖M (iL k) (iR k)‖ * ‖x (iR k)‖) ^ 2 := by rw [hrow, norm_mul]
          _ ≤ (1 * ‖x (iR k)‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg _)) 2
          _ = ‖x (iR k)‖ ^ 2 := by ring
    _ = ∑ j ∈ Finset.univ.image iR, ‖x j‖ ^ 2 := by
        rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective (Nat.min_le_right n₁ n₂) hab]
    _ ≤ ∑ j : Fin n₂, ‖x j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private lemma dual_witness_of_orderedFullTSVD_tSVT {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {τ : ℝ} (hτ : 0 < τ) {A : Tensor3 n₁ n₂ n₃}
    {U : Tensor3 n₁ n₁ n₃} {S : Tensor3 n₁ n₂ n₃} {V : Tensor3 n₂ n₂ n₃}
    (hSVD : IsOrderedFullTSVD A U S V) :
    let Sτ : Tensor3 n₁ n₂ n₃ := tIfftReal fun ξ ↦ Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
      if (i : ℕ) = (j : ℕ) then ((max ((tFftReal S ξ i j).re - τ) 0 : ℝ) : ℂ) else 0
    let L : Tensor3 n₁ n₂ n₃ := tMul (tMul U Sτ) (tTranspose V)
    let Q : Tensor3 n₁ n₂ n₃ := τ⁻¹ • (A - L)
    tensorSpectralNorm Q ≤ 1 ∧
      tFrobInner Q L = tensorNuclearNorm L ∧
      toVec Q ∈ VariationalAnalysis.frechetGrad
        (fun x : Tensor3Vec n₁ n₂ n₃ ↦ tensorNuclearNorm (ofVec x)) (toVec L) := by
  intro Sτ L Q
  have hSτ_fft : tFftReal Sτ = fun ξ ↦ Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
      if (i : ℕ) = (j : ℕ) then ((max ((tFftReal S ξ i j).re - τ) 0 : ℝ) : ℂ) else 0 :=
    tFftReal_tIfftReal_of_isConjSymmFreq (isConjSymmFreq_tSVT_diag τ S)
  have hL_SVD : IsOrderedFullTSVD L U Sτ V := isOrderedFullTSVD_tSVT_factors τ hSVD
  let iL := Fin.castLE (Nat.min_le_left n₁ n₂)
  let iR := Fin.castLE (Nat.min_le_right n₁ n₂)
  have hD_diag : ∀ (ξ : Fin n₃) (i : Fin n₁) (j : Fin n₂), (i : ℕ) ≠ (j : ℕ) →
      ((τ⁻¹ : ℂ) • (tFftReal S ξ - tFftReal Sτ ξ)) i j = 0 := by
    intro ξ i j hij
    simp [isFDiagonal_iff_tFftReal.mp hSVD.1.2.1 ξ i j hij,
      isFDiagonal_iff_tFftReal.mp hL_SVD.1.2.1 ξ i j hij]
  have hQ_fft : ∀ ξ : Fin n₃, tFftReal Q ξ =
      tFftReal U ξ * ((τ⁻¹ : ℂ) • (tFftReal S ξ - tFftReal Sτ ξ)) * (tFftReal V ξ)ᴴ := by
    intro ξ
    have hAξ : tFftReal A ξ = tFftReal U ξ * tFftReal S ξ * (tFftReal V ξ)ᴴ := by
      conv_lhs => rw [hSVD.1.2.2.2]
      rw [tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
    have hLξ : tFftReal L ξ = tFftReal U ξ * tFftReal Sτ ξ * (tFftReal V ξ)ᴴ := by
      rw [tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
    rw [tFftReal_smul, Pi.smul_apply, tFftReal_sub, Pi.sub_apply, hAξ, hLξ,
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
      Complex.ofReal_inv]
  have hQ_spec : tensorSpectralNorm Q ≤ 1 := by
    rw [tensorSpectralNorm_le_iff]
    intro ξ
    rw [hQ_fft ξ]
    have hU_mem := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.1 ξ
    have hV_mem := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.2.2.1 ξ
    have hUn : ‖tFftReal U ξ‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self
      (by simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU_mem)
    have hVn : ‖(tFftReal V ξ)ᴴ‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self
      (by simpa [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV_mem)
    have hDn : ‖(τ⁻¹ : ℂ) • (tFftReal S ξ - tFftReal Sτ ξ)‖ ≤ 1 := by
      refine l2_opNorm_diag_le_one _ (hD_diag ξ) fun k ↦ ?_
      change ‖((τ⁻¹ : ℂ) • (tFftReal S ξ - tFftReal Sτ ξ)) (iL k) (iR k)‖ ≤ 1
      have hS_eq : tFftReal S ξ (iL k) (iR k) = ((tFftReal S ξ (iL k) (iR k)).re : ℂ) :=
        Complex.ext rfl (hSVD.2.1 ξ k).2
      have hSτ_eq : tFftReal Sτ ξ (iL k) (iR k) =
          ((max ((tFftReal S ξ (iL k) (iR k)).re - τ) 0 : ℝ) : ℂ) := by
        rw [hSτ_fft]; simp [iL, iR]
      rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hS_eq, hSτ_eq,
        ← Complex.ofReal_inv, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hτ]
      set σ := (tFftReal S ξ (iL k) (iR k)).re
      have hre_nn : 0 ≤ σ := (hSVD.2.1 ξ k).1
      have hdiff_nn : 0 ≤ σ - max (σ - τ) 0 := sub_nonneg.mpr (max_le (by linarith) hre_nn)
      have hdiff_le : σ - max (σ - τ) 0 ≤ τ := by linarith [le_max_left (σ - τ) 0]
      rw [abs_of_nonneg hdiff_nn, inv_mul_le_one₀ hτ]
      exact hdiff_le
    calc ‖tFftReal U ξ * ((τ⁻¹ : ℂ) • (tFftReal S ξ - tFftReal Sτ ξ)) * (tFftReal V ξ)ᴴ‖
        ≤ ‖tFftReal U ξ * ((τ⁻¹ : ℂ) • (tFftReal S ξ - tFftReal Sτ ξ))‖ *
            ‖(tFftReal V ξ)ᴴ‖ := l2_opNorm_mul_le _ _
      _ ≤ (‖tFftReal U ξ‖ * ‖(τ⁻¹ : ℂ) • (tFftReal S ξ - tFftReal Sτ ξ)‖) *
            ‖(tFftReal V ξ)ᴴ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul (mul_le_mul hUn hDn (norm_nonneg _) zero_le_one) hVn (norm_nonneg _)
            (by norm_num)
      _ = 1 := by ring
  have hQ_inn : tFrobInner Q L = tensorNuclearNorm L := by
    rw [tFrobInner_eq_tFftReal, tensorNuclearNorm_eq_sum_orderedFullTSVD hL_SVD]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    let Uξ := tFftReal U ξ
    let Vξ := tFftReal V ξ
    let Dξ := (τ⁻¹ : ℂ) • (tFftReal S ξ - tFftReal Sτ ξ)
    let Sτξ := tFftReal Sτ ξ
    have hU_mem := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.1 ξ
    have hV_mem := Iff.mp Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup hSVD.1.2.2.1 ξ
    have hU_l : Uξᴴ * Uξ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Uξ] using mem_unitaryGroup_iff'.mp hU_mem
    have hV_l : Vξᴴ * Vξ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Vξ] using mem_unitaryGroup_iff'.mp hV_mem
    have hLξ : tFftReal L ξ = Uξ * Sτξ * Vξᴴ := by
      rw [tFftReal_tMul, tFftReal_tMul, tFftReal_tTranspose]
    have htr : ((tFftReal Q ξ)ᴴ * tFftReal L ξ).trace = (Dξᴴ * Sτξ).trace := by
      rw [hQ_fft ξ, hLξ]
      have hprod : (Uξ * Dξ * Vξᴴ)ᴴ * (Uξ * Sτξ * Vξᴴ) = Vξ * (Dξᴴ * Sτξ) * Vξᴴ := by
        calc (Uξ * Dξ * Vξᴴ)ᴴ * (Uξ * Sτξ * Vξᴴ)
            = Vξ * (Dξᴴ * ((Uξᴴ * Uξ) * Sτξ)) * Vξᴴ := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Vξ * (Dξᴴ * Sτξ) * Vξᴴ := by rw [hU_l, Matrix.one_mul]
      rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_l, Matrix.one_mul]
    rw [htr, RCLike.re_to_complex]
    have hdiag : (Dξᴴ * Sτξ).trace =
        ∑ j : Fin (min n₁ n₂), Dξᴴ (iR j) (iL j) * Sτξ (iL j) (iR j) := by
      change ∑ i : Fin n₂, ∑ k : Fin n₁, Dξᴴ i k * Sτξ k i = _
      rw [sum_fin_castLE (Nat.min_le_right n₁ n₂)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single (iL j)]
        · intro k _ hk
          have hne : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hk (Fin.ext (by simpa [iL] using h))
          dsimp only [Sτξ]
          rw [isFDiagonal_iff_tFftReal.mp hL_SVD.1.2.1 ξ k (iR j) hne, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro i hi
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp only [Sτξ]
        rw [isFDiagonal_iff_tFftReal.mp hL_SVD.1.2.1 ξ k i (by omega), mul_zero]
    rw [hdiag, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hS_eq : tFftReal S ξ (iL j) (iR j) = ((tFftReal S ξ (iL j) (iR j)).re : ℂ) :=
      Complex.ext rfl (hSVD.2.1 ξ j).2
    have hSτ_eq : tFftReal Sτ ξ (iL j) (iR j) =
        ((max ((tFftReal S ξ (iL j) (iR j)).re - τ) 0 : ℝ) : ℂ) := by
      rw [hSτ_fft]; simp [iL, iR]
    rw [Matrix.conjTranspose_apply]
    change (star (Dξ (iL j) (iR j)) * Sτξ (iL j) (iR j)).re = (Sτξ (iL j) (iR j)).re
    dsimp only [Dξ, Sτξ]
    rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hS_eq, hSτ_eq,
      ← Complex.ofReal_inv, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
    set σ := (tFftReal S ξ (iL j) (iR j)).re
    by_cases hσ : τ < σ
    · rw [max_eq_left (sub_nonneg.mpr hσ.le)]
      have hid : τ⁻¹ * (σ - (σ - τ)) = 1 := by field_simp [hτ.ne']; ring
      rw [hid, one_mul]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hσ)), mul_zero]
  exact ⟨hQ_spec, hQ_inn, mem_frechetGrad_tensorNuclearNorm_of_dual hQ_spec hQ_inn⟩

private lemma proximal_gap_of_dual_witness {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {τ : ℝ} (hτ : 0 < τ) (A L L' : Tensor3 n₁ n₂ n₃)
    (hQ_spec : tensorSpectralNorm (τ⁻¹ • (A - L)) ≤ 1)
    (hQ_inn : tFrobInner (τ⁻¹ • (A - L)) L = tensorNuclearNorm L) :
    τ * tensorNuclearNorm L + (1 / 2) * tFrobNormSq (L - A) + (1 / 2) * tFrobNormSq (L' - L) ≤
      τ * tensorNuclearNorm L' + (1 / 2) * tFrobNormSq (L' - A) := by
  have hdual := tensorNuclearNorm_ge_of_dual hQ_spec hQ_inn L'
  have hmul : τ * tensorNuclearNorm L + τ * tFrobInner (τ⁻¹ • (A - L)) (L' - L) ≤
      τ * tensorNuclearNorm L' := by linarith [mul_le_mul_of_nonneg_left hdual hτ.le]
  have hlin : τ * tFrobInner (τ⁻¹ • (A - L)) (L' - L) = tFrobInner (A - L) (L' - L) := by
    rw [← inner_toVec, toVec_smul, inner_smul_left, inner_toVec, starRingEnd_apply, star_trivial]
    field_simp [hτ.ne']
  have hquad : (1 / 2) * tFrobNormSq (L' - A) - (1 / 2) * tFrobNormSq (L - A) -
      (1 / 2) * tFrobNormSq (L' - L) = -tFrobInner (A - L) (L' - L) := by
    rw [← norm_toVec_sq, ← norm_toVec_sq, ← norm_toVec_sq, ← inner_toVec,
      toVec_sub, toVec_sub, toVec_sub, toVec_sub]
    have hLA : toVec L' - toVec A = (toVec L - toVec A) + (toVec L' - toVec L) := by abel
    have hAL : toVec A - toVec L = -(toVec L - toVec A) := by abel
    rw [hLA, hAL, norm_add_sq_real, inner_neg_left]
    ring
  linarith

/-- Any ordered full t-SVD of `A` yields the exact same tensor singular value thresholding
`tSVT τ A` whenever `0 < τ`. -/
theorem tSVT_eq_of_isOrderedFullTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {τ : ℝ} (hτ : 0 < τ) {A : Tensor3 n₁ n₂ n₃}
    {U : Tensor3 n₁ n₁ n₃} {S : Tensor3 n₁ n₂ n₃} {V : Tensor3 n₂ n₂ n₃}
    (hSVD : IsOrderedFullTSVD A U S V) :
    tSVT τ A =
      tMul (tMul U (tIfftReal fun ξ ↦ Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
        if (i : ℕ) = (j : ℕ) then ((max ((tFftReal S ξ i j).re - τ) 0 : ℝ) : ℂ) else 0))
        (tTranspose V) := by
  let h := exists_orderedFullTSVD A
  let U₀ := Classical.choose h
  let S₀ := Classical.choose (Classical.choose_spec h)
  let V₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  have hSVD₀ : IsOrderedFullTSVD A U₀ S₀ V₀ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  let L₀ := tSVT τ A
  let Sτ := tIfftReal fun ξ ↦ Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
    if (i : ℕ) = (j : ℕ) then ((max ((tFftReal S ξ i j).re - τ) 0 : ℝ) : ℂ) else 0
  let L := tMul (tMul U Sτ) (tTranspose V)
  have hw₀ := dual_witness_of_orderedFullTSVD_tSVT hτ hSVD₀
  have hw := dual_witness_of_orderedFullTSVD_tSVT hτ hSVD
  have hL₀_def : L₀ = tMul (tMul U₀ (tIfftReal fun ξ ↦ Matrix.of fun (i : Fin n₁) (j : Fin n₂) ↦
      if (i : ℕ) = (j : ℕ) then ((max ((tFftReal S₀ ξ i j).re - τ) 0 : ℝ) : ℂ) else 0))
      (tTranspose V₀) := tSVT_def τ A
  have hgap₁ := proximal_gap_of_dual_witness hτ A L₀ L (hL₀_def ▸ hw₀.1) (hL₀_def ▸ hw₀.2.1)
  have hgap₂ := proximal_gap_of_dual_witness hτ A L L₀ hw.1 hw.2.1
  have hsym : tFrobNormSq (L₀ - L) = tFrobNormSq (L - L₀) := by
    rw [← norm_toVec_sq, ← norm_toVec_sq, toVec_sub, toVec_sub, norm_sub_rev]
  rw [hsym] at hgap₂
  have hsq : tFrobNormSq (L - L₀) = 0 := le_antisymm (by linarith) (tFrobNormSq_nonneg _)
  rw [← norm_toVec_sq, sq_eq_zero_iff, norm_eq_zero, toVec_sub, sub_eq_zero] at hsq
  exact (toVec.injective hsq).symm

/-- Dual certificate and Fréchet subgradient witness for `tSVT τ A` (`0 < τ`):
`Q := τ⁻¹ • (A - tSVT τ A)` satisfies `‖Q‖ ≤ 1`, `⟨Q, tSVT τ A⟩ = ‖tSVT τ A‖_*`, and
`toVec Q ∈ frechetGrad (tensorNuclearNorm ∘ ofVec) (toVec (tSVT τ A))`. -/
theorem tSVT_dual_witness {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {τ : ℝ} (hτ : 0 < τ) (A : Tensor3 n₁ n₂ n₃) :
    tensorSpectralNorm (τ⁻¹ • (A - tSVT τ A)) ≤ 1 ∧
      tFrobInner (τ⁻¹ • (A - tSVT τ A)) (tSVT τ A) = tensorNuclearNorm (tSVT τ A) ∧
      toVec (τ⁻¹ • (A - tSVT τ A)) ∈ VariationalAnalysis.frechetGrad
        (fun x : Tensor3Vec n₁ n₂ n₃ ↦ tensorNuclearNorm (ofVec x)) (toVec (tSVT τ A)) := by
  let h := exists_orderedFullTSVD A
  have hSVD := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  simpa only [← tSVT_def τ A] using dual_witness_of_orderedFullTSVD_tSVT hτ hSVD

/-- Quadratic strong-convexity gap for `tSVT τ A` (`0 < τ`): for every `L`,
`τ * ‖tSVT τ A‖_* + (1 / 2) * ‖tSVT τ A - A‖_F² + (1 / 2) * ‖L - tSVT τ A‖_F² ≤
τ * ‖L‖_* + (1 / 2) * ‖L - A‖_F²`. -/
theorem tSVT_proximal_gap {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {τ : ℝ} (hτ : 0 < τ) (A L : Tensor3 n₁ n₂ n₃) :
    τ * tensorNuclearNorm (tSVT τ A) + (1 / 2) * tFrobNormSq (tSVT τ A - A) +
        (1 / 2) * tFrobNormSq (L - tSVT τ A) ≤
      τ * tensorNuclearNorm L + (1 / 2) * tFrobNormSq (L - A) := by
  have hw := tSVT_dual_witness hτ A
  exact proximal_gap_of_dual_witness hτ A (tSVT τ A) L hw.1 hw.2.1

/-- Unique global optimality of `tSVT τ A` (`0 < τ`) for the nuclear-norm proximal problem. -/
theorem tSVT_proximal_le_forall_iff {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {τ : ℝ} (hτ : 0 < τ) (A L : Tensor3 n₁ n₂ n₃) :
    (∀ L' : Tensor3 n₁ n₂ n₃,
      τ * tensorNuclearNorm L + (1 / 2) * tFrobNormSq (L - A) ≤
        τ * tensorNuclearNorm L' + (1 / 2) * tFrobNormSq (L' - A)) ↔
      L = tSVT τ A :=
  eq_of_tFrob_quad_gap (f := fun L' ↦ τ * tensorNuclearNorm L' + (1 / 2) * tFrobNormSq (L' - A))
    (c := 1 / 2) (by norm_num) (tSVT_proximal_gap hτ A)

private lemma tnfLagrangian_L_eq_const_add {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {h : Tensor3Vec n₁ n₂ n₃} (hh : h ≠ 0) (e y z L' : Tensor3Vec n₁ n₂ n₃) :
    let A_L : Tensor3 n₁ n₂ n₃ :=
      (μ₁ + μ₂)⁻¹ • (μ₁ • ofVec h + μ₂ • (X - ofVec e) - ofVec y - ofVec z)
    tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec L' h e y z) =
      (lam * tensorL1Norm (ofVec e) + (μ₁ / 2) * ‖h‖ ^ 2 - ⟪y, h⟫_ℝ +
          (μ₂ / 2) * ‖toVec X - e‖ ^ 2 - ⟪z, toVec X - e⟫_ℝ -
          ((μ₁ + μ₂) / 2) * tFrobNormSq A_L) +
        (μ₁ + μ₂) * (((μ₁ + μ₂)⁻¹ * ‖h‖⁻¹) * tensorNuclearNorm (ofVec L') +
          (1 / 2) * tFrobNormSq (ofVec L' - A_L)) := by
  intro A_L
  have hμ12 : μ₁ + μ₂ ≠ 0 := (add_pos hμ₁ hμ₂).ne'
  have haL : toVec A_L = (μ₁ + μ₂)⁻¹ • (μ₁ • h + μ₂ • (toVec X - e) - y - z) := by
    simp [A_L, toVec_add, toVec_sub, toVec_ofVec]
  have h2q := two_quad_add_inner_eq hμ12 L' h (toVec X - e) y z
  have hnuc : tensorNuclearNorm (ofVec L') / ‖h‖ =
      (μ₁ + μ₂) * (((μ₁ + μ₂)⁻¹ * ‖h‖⁻¹) * tensorNuclearNorm (ofVec L')) := by
    field_simp [hμ12, norm_ne_zero_iff.mpr hh]
  rw [tnfLagrangian_def]
  simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3, mkTNFStateVec_4]
  rw [show L' + e - toVec X = L' - (toVec X - e) by abel,
    show tFrobNormSq (ofVec L' - A_L) = ‖L' - toVec A_L‖ ^ 2 by
      rw [← norm_toVec_sq, toVec_sub, toVec_ofVec],
    show tFrobNormSq A_L = ‖toVec A_L‖ ^ 2 from (norm_toVec_sq A_L).symm, haL, hnuc]
  linarith [h2q]

/-- Strong-convexity `(μ₁ + μ₂) / 2` gap for the TNF-ADMM `L`-subproblem (eqs. (12)–(13)). -/
theorem tnfLagrangian_L_gap {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {h : Tensor3Vec n₁ n₂ n₃} (hh : h ≠ 0) (e y z L' : Tensor3Vec n₁ n₂ n₃) :
    let A_L : Tensor3 n₁ n₂ n₃ :=
      (μ₁ + μ₂)⁻¹ • (μ₁ • ofVec h + μ₂ • (X - ofVec e) - ofVec y - ofVec z)
    let L_star : Tensor3Vec n₁ n₂ n₃ := toVec (tSVT ((μ₁ + μ₂)⁻¹ * ‖h‖⁻¹) A_L)
    tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec L_star h e y z) +
        ((μ₁ + μ₂) / 2) * ‖L' - L_star‖ ^ 2 ≤
      tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec L' h e y z) := by
  intro A_L L_star
  have hτ : 0 < (μ₁ + μ₂)⁻¹ * ‖h‖⁻¹ := by
    have := norm_pos_iff.mpr hh; positivity
  have hgap := tSVT_proximal_gap hτ A_L (ofVec L')
  have h1 := tnfLagrangian_L_eq_const_add X lam μ₁ μ₂ hμ₁ hμ₂ hh e y z L_star
  have h2 := tnfLagrangian_L_eq_const_add X lam μ₁ μ₂ hμ₁ hμ₂ hh e y z L'
  rw [show ofVec L_star = tSVT ((μ₁ + μ₂)⁻¹ * ‖h‖⁻¹) A_L from ofVec_toVec _] at h1
  rw [show tFrobNormSq (ofVec L' - tSVT ((μ₁ + μ₂)⁻¹ * ‖h‖⁻¹) A_L) = ‖L' - L_star‖ ^ 2 by
    rw [← norm_toVec_sq, toVec_sub, toVec_ofVec]] at hgap
  linarith [h1, h2, mul_le_mul_of_nonneg_left hgap (add_pos hμ₁ hμ₂).le]

/-- Closed-form t-SVT characterization of the TNF-ADMM `L`-subproblem (eqs. (12)–(13)). -/
theorem tnfLagrangian_L_subproblem_eq_tSVT {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {h : Tensor3Vec n₁ n₂ n₃} (hh : h ≠ 0) (e y z L : Tensor3Vec n₁ n₂ n₃) :
    (∀ L' : Tensor3Vec n₁ n₂ n₃,
      tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec L h e y z) ≤
        tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec L' h e y z)) ↔
      L = toVec (tSVT ((μ₁ + μ₂)⁻¹ * ‖h‖⁻¹)
        ((μ₁ + μ₂)⁻¹ • (μ₁ • ofVec h + μ₂ • (X - ofVec e) - ofVec y - ofVec z))) :=
  eq_of_quad_gap (f := fun v ↦ tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec v h e y z))
    (half_pos (add_pos hμ₁ hμ₂))
    (fun L' ↦ tnfLagrangian_L_gap X lam μ₁ μ₂ hμ₁ hμ₂ hh e y z L')

private lemma tnfPlusLagrangian_eq_tnfLagrangian_add {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (l h e d y z u : Tensor3Vec n₁ n₂ n₃) :
    tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e d y z u) =
      tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l h e y z) +
        (lam * (tensorL1Norm (ofVec e) / ‖d‖) - lam * tensorL1Norm (ofVec e) +
          (μ₃ / 2) * ‖e - d‖ ^ 2 + ⟪u, e - d⟫_ℝ) := by
  rw [tnfPlusLagrangian_def, tnfLagrangian_def]
  simp only [mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2, mkTNFPlusStateVec_3,
    mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6,
    mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3, mkTNFStateVec_4]
  ring

/-- Strong-convexity `(μ₁ + μ₂) / 2` gap for the TNF+-ADMM `L`-subproblem. -/
theorem tnfPlusLagrangian_L_gap {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {h : Tensor3Vec n₁ n₂ n₃} (hh : h ≠ 0) (e d y z u L' : Tensor3Vec n₁ n₂ n₃) :
    let A_L : Tensor3 n₁ n₂ n₃ :=
      (μ₁ + μ₂)⁻¹ • (μ₁ • ofVec h + μ₂ • (X - ofVec e) - ofVec y - ofVec z)
    let L_star : Tensor3Vec n₁ n₂ n₃ := toVec (tSVT ((μ₁ + μ₂)⁻¹ * ‖h‖⁻¹) A_L)
    tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec L_star h e d y z u) +
        ((μ₁ + μ₂) / 2) * ‖L' - L_star‖ ^ 2 ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec L' h e d y z u) := by
  intro A_L L_star
  rw [tnfPlusLagrangian_eq_tnfLagrangian_add, tnfPlusLagrangian_eq_tnfLagrangian_add]
  linarith [tnfLagrangian_L_gap X lam μ₁ μ₂ hμ₁ hμ₂ hh e y z L']

/-- Closed-form t-SVT characterization of the TNF+-ADMM `L`-subproblem. -/
theorem tnfPlusLagrangian_L_subproblem_eq_tSVT {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {h : Tensor3Vec n₁ n₂ n₃} (hh : h ≠ 0) (e d y z u L : Tensor3Vec n₁ n₂ n₃) :
    (∀ L' : Tensor3Vec n₁ n₂ n₃,
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec L h e d y z u) ≤
        tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec L' h e d y z u)) ↔
      L = toVec (tSVT ((μ₁ + μ₂)⁻¹ * ‖h‖⁻¹)
        ((μ₁ + μ₂)⁻¹ • (μ₁ • ofVec h + μ₂ • (X - ofVec e) - ofVec y - ofVec z))) :=
  eq_of_quad_gap (f := fun v ↦ tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec v h e d y z u))
    (half_pos (add_pos hμ₁ hμ₂))
    (fun L' ↦ tnfPlusLagrangian_L_gap X lam μ₁ μ₂ μ₃ hμ₁ hμ₂ hh e d y z u L')

end TSVT

/-! ### Elementwise Soft Thresholding (`tensorShrink`, eqs. (16) & (24)) -/

section Shrink

/-- Elementwise soft-thresholding operator `shrink(A, ρ)` on `Tensor3` (eqs. (16), (24)). -/
noncomputable def tensorShrink {n₁ n₂ n₃ : ℕ} (rho : ℝ)
    (A : Tensor3 n₁ n₂ n₃) : Tensor3 n₁ n₂ n₃ :=
  ofVec (EuclideanSpace.softThreshold rho (toVec A))

lemma tensorShrink_def {n₁ n₂ n₃ : ℕ} (rho : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    tensorShrink rho A = ofVec (EuclideanSpace.softThreshold rho (toVec A)) := by rfl

@[simp]
lemma tensorShrink_apply {n₁ n₂ n₃ : ℕ} (rho : ℝ) (A : Tensor3 n₁ n₂ n₃)
    (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    tensorShrink rho A k i j = Real.softThreshold rho (A k i j) := by
  rw [tensorShrink_def, ofVec_apply, EuclideanSpace.softThreshold_apply, toVec_apply]

/-- Quadratic strong-convexity gap for `tensorShrink rho A` (`0 ≤ rho`). -/
theorem tensorShrink_proximal_gap {n₁ n₂ n₃ : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (A E : Tensor3 n₁ n₂ n₃) :
    rho * tensorL1Norm (tensorShrink rho A) + (1 / 2) * tFrobNormSq (tensorShrink rho A - A) +
        (1 / 2) * tFrobNormSq (E - tensorShrink rho A) ≤
      rho * tensorL1Norm E + (1 / 2) * tFrobNormSq (E - A) := by
  have hgap := EuclideanSpace.proximal_gap_softThreshold hrho (toVec A) (toVec E)
  have hs : ∑ p : Fin n₃ × Fin n₁ × Fin n₂, |(EuclideanSpace.softThreshold rho (toVec A)) p| =
      tensorL1Norm (tensorShrink rho A) := by
    rw [tensorShrink_def, tensorL1Norm_eq_sum_abs_toVec, toVec_ofVec]
  have h1 : ‖toVec A - EuclideanSpace.softThreshold rho (toVec A)‖ ^ 2 =
      tFrobNormSq (tensorShrink rho A - A) := by
    rw [norm_sub_rev, ← toVec_ofVec (EuclideanSpace.softThreshold rho (toVec A)),
      ← tensorShrink_def, ← toVec_sub, norm_toVec_sq]
  have h2 : ‖toVec E - EuclideanSpace.softThreshold rho (toVec A)‖ ^ 2 =
      tFrobNormSq (E - tensorShrink rho A) := by
    rw [← toVec_ofVec (EuclideanSpace.softThreshold rho (toVec A)), ← tensorShrink_def,
      ← toVec_sub, norm_toVec_sq]
  have h3 : ‖toVec A - toVec E‖ ^ 2 = tFrobNormSq (E - A) := by
    rw [norm_sub_rev, ← toVec_sub, norm_toVec_sq]
  rw [hs, ← tensorL1Norm_eq_sum_abs_toVec E, h1, h2, h3] at hgap
  linarith

/-- Unique global optimality of `tensorShrink rho A` (`0 ≤ rho`) for the `ℓ₁` proximal objective. -/
theorem tensorShrink_proximal_le_forall_iff {n₁ n₂ n₃ : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (A E : Tensor3 n₁ n₂ n₃) :
    (∀ E' : Tensor3 n₁ n₂ n₃,
      rho * tensorL1Norm E + (1 / 2) * tFrobNormSq (E - A) ≤
        rho * tensorL1Norm E' + (1 / 2) * tFrobNormSq (E' - A)) ↔
      E = tensorShrink rho A :=
  eq_of_tFrob_quad_gap (f := fun E' ↦ rho * tensorL1Norm E' + (1 / 2) * tFrobNormSq (E' - A))
    (c := 1 / 2) (by norm_num) (tensorShrink_proximal_gap hrho A)

/-- Every coordinate difference `|A k i j - tensorShrink rho A k i j|` is at most `rho`
when `0 ≤ rho`. -/
lemma abs_sub_tensorShrink_le {n₁ n₂ n₃ : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (A : Tensor3 n₁ n₂ n₃) (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    |A k i j - tensorShrink rho A k i j| ≤ rho := by
  rw [tensorShrink_apply, abs_sub_comm]
  exact Real.abs_softThreshold_sub_self_le hrho (A k i j)

private lemma tFrobNormSq_le_of_abs_le {n₁ n₂ n₃ : ℕ} {W : Tensor3 n₁ n₂ n₃} {c : ℝ}
    (hW : ∀ k i j, |W k i j| ≤ c) :
    tFrobNormSq W ≤ (n₁ * n₂ * n₃ : ℝ) * c ^ 2 := by
  rw [tFrobNormSq_def, tFrobInner_def]
  calc ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, W k i j * W k i j
      ≤ ∑ _k : Fin n₃, ∑ _i : Fin n₁, ∑ _j : Fin n₂, c ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hW k i j) 2
    _ = (n₁ * n₂ * n₃ : ℝ) * c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Frobenius-squared residual bound `‖A - tensorShrink rho A‖_F² ≤ n₁ * n₂ * n₃ * rho²`
for `0 ≤ rho`. -/
lemma tFrobNormSq_sub_tensorShrink_le {n₁ n₂ n₃ : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (A : Tensor3 n₁ n₂ n₃) :
    tFrobNormSq (A - tensorShrink rho A) ≤ (n₁ * n₂ * n₃ : ℝ) * rho ^ 2 :=
  tFrobNormSq_le_of_abs_le fun k i j ↦ abs_sub_tensorShrink_le hrho A k i j

private lemma tFrobNorm_le_sqrt_of_tInfNorm_le_one {n₁ n₂ n₃ : ℕ}
    {W : Tensor3 n₁ n₂ n₃} (hW : tInfNorm W ≤ 1) :
    tFrobNorm W ≤ Real.sqrt (n₁ * n₂ * n₃ : ℝ) := by
  rw [tFrobNorm_def]
  refine Real.sqrt_le_sqrt ?_
  simpa using tFrobNormSq_le_of_abs_le (W := W) (c := 1) fun k i j ↦ by
    simpa [Real.norm_eq_abs] using (norm_entry_le_tInfNorm W k i j).trans hW

private lemma mem_frechetGrad_tensorL1Norm_of_dual {n₁ n₂ n₃ : ℕ}
    {W E : Tensor3 n₁ n₂ n₃} (hW : tInfNorm W ≤ 1)
    (hWE : tFrobInner W E = tensorL1Norm E) :
    toVec W ∈ VariationalAnalysis.frechetGrad
      (fun x : Tensor3Vec n₁ n₂ n₃ ↦ tensorL1Norm (ofVec x)) (toVec E) := by
  rw [VariationalAnalysis.mem_frechetGrad_iff_eventually]
  refine fun ε hε ↦ Filter.Eventually.of_forall fun y ↦ ?_
  have hinner : ⟪toVec W, y - toVec E⟫_ℝ = tFrobInner W (ofVec y - E) := by
    conv_lhs => rw [← toVec_ofVec y]
    rw [← toVec_sub, inner_toVec]
  have hbound : tensorL1Norm E + tFrobInner W (ofVec y - E) ≤ tensorL1Norm (ofVec y) :=
    calc tensorL1Norm E + tFrobInner W (ofVec y - E)
        = tFrobInner W (ofVec y) := by rw [← hWE, tFrobInner_sub_right]; ring
      _ ≤ |tFrobInner W (ofVec y)| := le_abs_self _
      _ ≤ tInfNorm W * tensorL1Norm (ofVec y) :=
          abs_tFrobInner_le_tInfNorm_mul_tensorL1Norm W (ofVec y)
      _ ≤ 1 * tensorL1Norm (ofVec y) :=
          mul_le_mul_of_nonneg_right hW (tensorL1Norm_nonneg _)
      _ = tensorL1Norm (ofVec y) := one_mul _
  rw [ofVec_toVec, hinner]; linarith [mul_nonneg hε.le (norm_nonneg (y - toVec E))]

/-- For `0 < c`, `0 < μ`, and `E* = tensorShrink (c / μ) B`, the scaled residual
`W := (c⁻¹ * μ) • (B - E*)` satisfies `tInfNorm W ≤ 1`, `tFrobNorm W ≤ √(n₁ * n₂ * n₃)`, and
`toVec W ∈ frechetGrad (tensorL1Norm ∘ ofVec) (toVec E*)`. -/
theorem frechetGrad_tensorL1Norm_of_tensorShrink {n₁ n₂ n₃ : ℕ}
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) (B : Tensor3 n₁ n₂ n₃) :
    let EStar := tensorShrink (c / μ) B
    let W := (c⁻¹ * μ) • (B - EStar)
    tInfNorm W ≤ 1 ∧ tFrobNorm W ≤ Real.sqrt (n₁ * n₂ * n₃ : ℝ) ∧
      toVec W ∈ VariationalAnalysis.frechetGrad
        (fun x : Tensor3Vec n₁ n₂ n₃ ↦ tensorL1Norm (ofVec x)) (toVec EStar) := by
  intro EStar W
  have hrho : 0 ≤ c / μ := (div_pos hc hμ).le
  have hW_inf : tInfNorm W ≤ 1 := by
    refine (tInfNorm_le_iff zero_le_one).mpr fun k i j ↦ ?_
    rw [Real.norm_eq_abs]
    simp only [W, Pi.smul_apply, Matrix.smul_apply, Pi.sub_apply, Matrix.sub_apply, smul_eq_mul,
      abs_mul, abs_of_pos (inv_pos.mpr hc), abs_of_pos hμ]
    calc c⁻¹ * μ * |B k i j - EStar k i j|
        ≤ c⁻¹ * μ * (c / μ) :=
          mul_le_mul_of_nonneg_left (abs_sub_tensorShrink_le hrho B k i j) (by positivity)
      _ = 1 := by field_simp [hc.ne', hμ.ne']
  have hWE : tFrobInner W EStar = tensorL1Norm EStar := by
    rw [tFrobInner_def, tensorL1Norm_def]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [W, EStar, Pi.smul_apply, Matrix.smul_apply, Pi.sub_apply, Matrix.sub_apply,
      smul_eq_mul, tensorShrink_apply]
    set b := B k i j; set rho := c / μ
    rcases lt_trichotomy b rho with hlt | heq | hgt
    · rcases le_or_gt (-rho) b with hge | hlt2
      · rw [Real.softThreshold_of_abs_le (abs_le.mpr ⟨hge, hlt.le⟩)]; simp
      · rw [Real.softThreshold_of_le_neg hrho hlt2.le, abs_of_neg (by linarith),
          show c⁻¹ * μ * (b - (b + rho)) = -1 by dsimp [rho]; field_simp [hc.ne', hμ.ne']; ring]
        ring
    · rw [heq, Real.softThreshold_of_abs_le (by simp [abs_of_nonneg hrho])]; simp
    · rw [Real.softThreshold_of_ge hrho hgt.le, abs_of_nonneg (sub_nonneg.mpr hgt.le),
        show c⁻¹ * μ * (b - (b - rho)) = 1 by dsimp [rho]; field_simp [hc.ne', hμ.ne']; ring]
      ring
  exact ⟨hW_inf, tFrobNorm_le_sqrt_of_tInfNorm_le_one hW_inf,
    mem_frechetGrad_tensorL1Norm_of_dual hW_inf hWE⟩

/-- Every tensor `E` admits an `ℓ₁` Fréchet subgradient `W` (`tensorSign E`) with `tInfNorm W ≤ 1`
and `tFrobNorm W ≤ √(n₁ * n₂ * n₃)`. -/
theorem exists_frechetGrad_tensorL1Norm_bound {n₁ n₂ n₃ : ℕ} (E : Tensor3 n₁ n₂ n₃) :
    ∃ W : Tensor3 n₁ n₂ n₃,
      toVec W ∈ VariationalAnalysis.frechetGrad
        (fun x : Tensor3Vec n₁ n₂ n₃ ↦ tensorL1Norm (ofVec x)) (toVec E) ∧
      tInfNorm W ≤ 1 ∧ tFrobNorm W ≤ Real.sqrt (n₁ * n₂ * n₃ : ℝ) := by
  have hinf : tInfNorm (tensorSign E) ≤ 1 := (tInfNorm_le_iff zero_le_one).mpr fun k i j ↦ by
    rw [Real.norm_eq_abs, tensorSign_apply]; split_ifs <;> norm_num
  have hinn : tFrobInner (tensorSign E) E = tensorL1Norm E := by
    rw [tFrobInner_def, tensorL1Norm_def]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tensorSign_apply]
    split_ifs with h1 h2
    · rw [abs_of_pos h1, one_mul]
    · rw [abs_of_neg h2]; ring
    · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]
  exact ⟨tensorSign E, mem_frechetGrad_tensorL1Norm_of_dual hinf hinn, hinf,
    tFrobNorm_le_sqrt_of_tInfNorm_le_one hinf⟩

/-- Subgradient existence for `E* = tensorShrink (c / μ) B` with `0 ≤ c` and `0 < μ`:
provides `W` satisfying `tInfNorm W ≤ 1`, `tFrobNorm W ≤ √(n₁ * n₂ * n₃)`,
`toVec W ∈ frechetGrad (tensorL1Norm ∘ ofVec) (toVec E*)`, and `c • W = μ • (B - E*)`. -/
theorem exists_frechetGrad_tensorL1Norm_of_min {n₁ n₂ n₃ : ℕ}
    {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) (B : Tensor3 n₁ n₂ n₃) :
    let EStar := tensorShrink (c / μ) B
    ∃ W : Tensor3 n₁ n₂ n₃,
      tInfNorm W ≤ 1 ∧ tFrobNorm W ≤ Real.sqrt (n₁ * n₂ * n₃ : ℝ) ∧
      toVec W ∈ VariationalAnalysis.frechetGrad
        (fun x : Tensor3Vec n₁ n₂ n₃ ↦ tensorL1Norm (ofVec x)) (toVec EStar) ∧
      c • W = μ • (B - EStar) := by
  intro EStar
  rcases hc.eq_or_lt with rfl | hcpos
  · obtain ⟨W, hWgrad, hWinf, hWfrob⟩ := exists_frechetGrad_tensorL1Norm_bound EStar
    refine ⟨W, hWinf, hWfrob, hWgrad, ?_⟩
    rw [show EStar = B by ext k i j; simp [EStar, tensorShrink_apply,
      Real.softThreshold_zero_left], sub_self, smul_zero, zero_smul]
  · obtain ⟨hWinf, hWfrob, hWgrad⟩ := frechetGrad_tensorL1Norm_of_tensorShrink hcpos hμ B
    refine ⟨(c⁻¹ * μ) • (B - EStar), hWinf, hWfrob, hWgrad, ?_⟩
    rw [smul_smul]; congr 1; field_simp [hcpos.ne']

private lemma tnfLagrangian_E_eq_const_add {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) (hμ₂ : 0 < μ₂)
    (l h y z E' : Tensor3Vec n₁ n₂ n₃) :
    let B_E : Tensor3 n₁ n₂ n₃ := X - ofVec l - μ₂⁻¹ • ofVec z
    tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l h E' y z) =
      (tensorNuclearNorm (ofVec l) / ‖h‖ + (μ₁ / 2) * ‖l - h‖ ^ 2 + ⟪y, l - h⟫_ℝ -
          (μ₂ / 2) * ‖μ₂⁻¹ • z‖ ^ 2) +
        μ₂ * ((lam / μ₂) * tensorL1Norm (ofVec E') + (1 / 2) * tFrobNormSq (ofVec E' - B_E)) := by
  intro B_E
  have hquad := quad_add_inner_eq hμ₂.ne' E' (toVec X - l) z
  have hlam : lam * tensorL1Norm (ofVec E') = μ₂ * ((lam / μ₂) * tensorL1Norm (ofVec E')) := by
    field_simp [hμ₂.ne']
  rw [tnfLagrangian_def]
  simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3, mkTNFStateVec_4]
  rw [show l + E' - toVec X = E' - (toVec X - l) by abel,
    show tFrobNormSq (ofVec E' - B_E) = ‖E' - (toVec X - l - μ₂⁻¹ • z)‖ ^ 2 by
      rw [← norm_toVec_sq, toVec_sub, toVec_ofVec]; simp only [B_E, toVec_sub, toVec_smul,
        toVec_ofVec], hlam]
  linarith [hquad]

/-- Strong-convexity `μ₂ / 2` gap for the TNF-ADMM `E`-subproblem (eq. (16)). -/
theorem tnfLagrangian_E_gap {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) {lam μ₂ : ℝ} (hlam : 0 ≤ lam) (μ₁ : ℝ) (hμ₂ : 0 < μ₂)
    (l h y z E' : Tensor3Vec n₁ n₂ n₃) :
    let B_E : Tensor3 n₁ n₂ n₃ := X - ofVec l - μ₂⁻¹ • ofVec z
    let E_star : Tensor3Vec n₁ n₂ n₃ := toVec (tensorShrink (lam / μ₂) B_E)
    tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l h E_star y z) +
        (μ₂ / 2) * ‖E' - E_star‖ ^ 2 ≤
      tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l h E' y z) := by
  intro B_E E_star
  have hgap := tensorShrink_proximal_gap (div_nonneg hlam hμ₂.le) B_E (ofVec E')
  have h1 := tnfLagrangian_E_eq_const_add X lam μ₁ μ₂ hμ₂ l h y z E_star
  have h2 := tnfLagrangian_E_eq_const_add X lam μ₁ μ₂ hμ₂ l h y z E'
  rw [show ofVec E_star = tensorShrink (lam / μ₂) B_E from ofVec_toVec _] at h1
  rw [show tFrobNormSq (ofVec E' - tensorShrink (lam / μ₂) B_E) = ‖E' - E_star‖ ^ 2 by
    rw [← norm_toVec_sq, toVec_sub, toVec_ofVec]] at hgap
  linarith [h1, h2, mul_le_mul_of_nonneg_left hgap hμ₂.le]

/-- Closed-form soft-thresholding characterization of the TNF-ADMM `E`-subproblem (eq. (16)). -/
theorem tnfLagrangian_E_subproblem_eq_tensorShrink {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) {lam μ₂ : ℝ} (hlam : 0 ≤ lam) (μ₁ : ℝ) (hμ₂ : 0 < μ₂)
    (l h y z E : Tensor3Vec n₁ n₂ n₃) :
    (∀ E' : Tensor3Vec n₁ n₂ n₃,
      tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l h E y z) ≤
        tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l h E' y z)) ↔
      E = toVec (tensorShrink (lam / μ₂) (X - ofVec l - μ₂⁻¹ • ofVec z)) :=
  eq_of_quad_gap (f := fun v ↦ tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l h v y z))
    (half_pos hμ₂) (fun E' ↦ tnfLagrangian_E_gap X hlam μ₁ hμ₂ l h y z E')

private lemma tnfPlusLagrangian_E_eq_const_add {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (l h d y z u E' : Tensor3Vec n₁ n₂ n₃) :
    let B_E : Tensor3 n₁ n₂ n₃ :=
      (μ₂ + μ₃)⁻¹ • (μ₂ • (X - ofVec l) + μ₃ • ofVec d - ofVec z - ofVec u)
    tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h E' d y z u) =
      (tensorNuclearNorm (ofVec l) / ‖h‖ + (μ₁ / 2) * ‖l - h‖ ^ 2 + ⟪y, l - h⟫_ℝ +
          (μ₂ / 2) * ‖toVec X - l‖ ^ 2 - ⟪z, toVec X - l⟫_ℝ +
          (μ₃ / 2) * ‖d‖ ^ 2 - ⟪u, d⟫_ℝ - ((μ₂ + μ₃) / 2) * tFrobNormSq B_E) +
        (μ₂ + μ₃) * ((lam / ((μ₂ + μ₃) * ‖d‖)) * tensorL1Norm (ofVec E') +
          (1 / 2) * tFrobNormSq (ofVec E' - B_E)) := by
  intro B_E
  have hμ23 : μ₂ + μ₃ ≠ 0 := (add_pos hμ₂ hμ₃).ne'
  have hB : toVec B_E = (μ₂ + μ₃)⁻¹ • (μ₂ • (toVec X - l) + μ₃ • d - z - u) := by
    simp [B_E, toVec_add, toVec_sub, toVec_ofVec]
  have h2q := two_quad_add_inner_eq hμ23 E' (toVec X - l) d z u
  have hlam : lam * (tensorL1Norm (ofVec E') / ‖d‖) =
      (μ₂ + μ₃) * ((lam / ((μ₂ + μ₃) * ‖d‖)) * tensorL1Norm (ofVec E')) := by
    by_cases hd : ‖d‖ = 0
    · simp [hd]
    · field_simp [hμ23, hd]
  rw [tnfPlusLagrangian_def]
  simp only [mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2, mkTNFPlusStateVec_3,
    mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6]
  rw [show l + E' - toVec X = E' - (toVec X - l) by abel,
    show tFrobNormSq (ofVec E' - B_E) = ‖E' - toVec B_E‖ ^ 2 by
      rw [← norm_toVec_sq, toVec_sub, toVec_ofVec],
    show tFrobNormSq B_E = ‖toVec B_E‖ ^ 2 from (norm_toVec_sq B_E).symm, hB, hlam]
  linarith [h2q]

/-- Strong-convexity `(μ₂ + μ₃) / 2` gap for the TNF+-ADMM `E`-subproblem (eq. (24)). -/
theorem tnfPlusLagrangian_E_gap {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) {lam μ₂ μ₃ : ℝ} (hlam : 0 ≤ lam) (μ₁ : ℝ) (hμ₂ : 0 < μ₂)
    (hμ₃ : 0 < μ₃) (l h d y z u E' : Tensor3Vec n₁ n₂ n₃) :
    let B_E : Tensor3 n₁ n₂ n₃ :=
      (μ₂ + μ₃)⁻¹ • (μ₂ • (X - ofVec l) + μ₃ • ofVec d - ofVec z - ofVec u)
    let E_star : Tensor3Vec n₁ n₂ n₃ := toVec (tensorShrink (lam / ((μ₂ + μ₃) * ‖d‖)) B_E)
    tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h E_star d y z u) +
        ((μ₂ + μ₃) / 2) * ‖E' - E_star‖ ^ 2 ≤
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h E' d y z u) := by
  intro B_E E_star
  have hrho : 0 ≤ lam / ((μ₂ + μ₃) * ‖d‖) :=
    div_nonneg hlam (mul_nonneg (add_pos hμ₂ hμ₃).le (norm_nonneg _))
  have hgap := tensorShrink_proximal_gap hrho B_E (ofVec E')
  have h1 := tnfPlusLagrangian_E_eq_const_add X lam μ₁ μ₂ μ₃ hμ₂ hμ₃ l h d y z u E_star
  have h2 := tnfPlusLagrangian_E_eq_const_add X lam μ₁ μ₂ μ₃ hμ₂ hμ₃ l h d y z u E'
  rw [show ofVec E_star = tensorShrink (lam / ((μ₂ + μ₃) * ‖d‖)) B_E from ofVec_toVec _] at h1
  rw [show tFrobNormSq (ofVec E' - tensorShrink (lam / ((μ₂ + μ₃) * ‖d‖)) B_E) =
      ‖E' - E_star‖ ^ 2 by rw [← norm_toVec_sq, toVec_sub, toVec_ofVec]] at hgap
  linarith [h1, h2, mul_le_mul_of_nonneg_left hgap (add_pos hμ₂ hμ₃).le]

/-- Closed-form soft-thresholding characterization of the TNF+-ADMM `E`-subproblem (eq. (24)). -/
theorem tnfPlusLagrangian_E_subproblem_eq_tensorShrink {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) {lam μ₂ μ₃ : ℝ} (hlam : 0 ≤ lam) (μ₁ : ℝ) (hμ₂ : 0 < μ₂)
    (hμ₃ : 0 < μ₃) (l h d y z u E : Tensor3Vec n₁ n₂ n₃) :
    (∀ E' : Tensor3Vec n₁ n₂ n₃,
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h E d y z u) ≤
        tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h E' d y z u)) ↔
      E = toVec (tensorShrink (lam / ((μ₂ + μ₃) * ‖d‖))
        ((μ₂ + μ₃)⁻¹ • (μ₂ • (X - ofVec l) + μ₃ • ofVec d - ofVec z - ofVec u))) :=
  eq_of_quad_gap (f := fun v ↦ tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h v d y z u))
    (half_pos (add_pos hμ₂ hμ₃))
    (fun E' ↦ tnfPlusLagrangian_E_gap X hlam μ₁ hμ₂ hμ₃ l h d y z u E')

end Shrink

/-! ### Norm-Ratio Cubic Subproblems (`H` eqs. (14)–(15) & `D` eqs. (25)–(26)) -/

section NormRatioCubic

/-- Cardano scale factor `ι(E) = 1 / 3 + Real.cardanoRoot (-1 / 3) (-(E + 2 / 27))`,
the unique real root `≥ 1` of `ι^3 - ι^2 = E` for `0 ≤ E` (eq. (15)). -/
noncomputable def cardanoScale (E : ℝ) : ℝ :=
  1 / 3 + Real.cardanoRoot (-1 / 3) (-(E + 2 / 27))

lemma cardanoScale_def (E : ℝ) :
    cardanoScale E = 1 / 3 + Real.cardanoRoot (-1 / 3) (-(E + 2 / 27)) := by rfl

/-- Radical closed form `ι = 1 / 3 + (C + 1 / C) / 3` of `cardanoScale E` for `0 ≤ E` (eq. (15)),
with `C = ((27 * E + 2 + √((27 * E + 2) ^ 2 - 4)) / 2) ^ (1 / 3)`. -/
theorem cardanoScale_eq_radicals {E : ℝ} (hE : 0 ≤ E) :
    let C : ℝ := ((27 * E + 2 + √((27 * E + 2) ^ 2 - 4)) / 2) ^ ((1 : ℝ) / 3)
    cardanoScale E = 1 / 3 + (C + 1 / C) / 3 := by
  intro C
  set D : ℝ := (27 * E + 2) ^ 2 - 4
  have hD : 0 ≤ D := by dsimp [D]; nlinarith [hE]
  have hC_base : 1 ≤ (27 * E + 2 + √D) / 2 := by linarith [Real.sqrt_nonneg D]
  have hC_pos : 0 < C := by dsimp only [C]; exact Real.rpow_pos_of_pos (by linarith) _
  have hC3 : C ^ 3 = (27 * E + 2 + √D) / 2 := by
    dsimp only [C, D]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hR : Real.depressedCubicRadicand (-1 / 3) (-(E + 2 / 27)) = D / 2916 := by
    rw [Real.depressedCubicRadicand_def]; dsimp [D]; ring
  have hsqrtR : √(Real.depressedCubicRadicand (-1 / 3) (-(E + 2 / 27))) = √D / 54 := by
    rw [hR, show (2916 : ℝ) = 54 ^ 2 by norm_num, Real.sqrt_div hD,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 54)]
  have hplus : -(-(E + 2 / 27)) / 2 +
      √(Real.depressedCubicRadicand (-1 / 3) (-(E + 2 / 27))) = (C / 3) ^ 3 := by
    rw [hsqrtR, div_pow, hC3]; ring
  have hprod : ((27 * E + 2 + √D) / 2) * ((27 * E + 2 - √D) / 2) = 1 := by
    calc ((27 * E + 2 + √D) / 2) * ((27 * E + 2 - √D) / 2)
        = ((27 * E + 2) ^ 2 - √D ^ 2) / 4 := by ring
      _ = 1 := by rw [Real.sq_sqrt hD]; dsimp [D]; ring
  have hminus : -(-(E + 2 / 27)) / 2 -
      √(Real.depressedCubicRadicand (-1 / 3) (-(E + 2 / 27))) = (1 / (3 * C)) ^ 3 := by
    rw [hsqrtR, show -(-(E + 2 / 27)) / 2 - √D / 54 =
      ((27 * E + 2 - √D) / 2) / 27 by ring]
    have hinv : (27 * E + 2 - √D) / 2 = C⁻¹ ^ 3 := by
      rw [inv_pow, ← inv_eq_of_mul_eq_one_right hprod, ← hC3]
    rw [hinv]; ring
  rw [cardanoScale_def, Real.cardanoRoot_def, hplus, hminus, Real.signedCbrt_cube,
    Real.signedCbrt_cube]
  field_simp [hC_pos.ne']

/-- For `0 ≤ E`, `1 ≤ cardanoScale E`. -/
theorem one_le_cardanoScale {E : ℝ} (hE : 0 ≤ E) : 1 ≤ cardanoScale E := by
  rw [cardanoScale_eq_radicals hE]
  set C : ℝ := ((27 * E + 2 + √((27 * E + 2) ^ 2 - 4)) / 2) ^ ((1 : ℝ) / 3)
  have hD : 0 ≤ (27 * E + 2) ^ 2 - 4 := by nlinarith [hE]
  have hC_pos : 0 < C := by
    have hsq := Real.sqrt_nonneg ((27 * E + 2) ^ 2 - 4)
    exact Real.rpow_pos_of_pos (by linarith) _
  have hsq : 0 ≤ (C - 1) ^ 2 / C := div_nonneg (sq_nonneg _) hC_pos.le
  have hid : C + 1 / C - 2 = (C - 1) ^ 2 / C := by field_simp [hC_pos.ne']; ring
  linarith

/-- Cubic identity `cardanoScale E ^ 3 - cardanoScale E ^ 2 = E` for `0 ≤ E`. -/
theorem cardanoScale_cubed_sub_sq {E : ℝ} (hE : 0 ≤ E) :
    cardanoScale E ^ 3 - cardanoScale E ^ 2 = E := by
  have hΔ : Real.depressedCubicDiscriminant (-1 / 3) (-(E + 2 / 27)) ≤ 0 := by
    rw [Real.depressedCubicDiscriminant_def]; nlinarith [sq_nonneg E, hE]
  have hroot := Real.depressedCubic_cardanoRoot hΔ
  rw [Real.depressedCubic_def] at hroot
  rw [cardanoScale_def]
  linear_combination hroot

private lemma inv_norm_proximal_descent_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ μ : ℝ} (hρ : 0 ≤ ρ) (hμ : 0 < μ) {K H' : E}
    (hK : K ≠ 0) (hH' : H' ≠ 0) :
    let sStar : ℝ := cardanoScale (ρ / (μ * ‖K‖ ^ 3))
    let s : ℝ := ‖H'‖ / ‖K‖
    let HStar : E := sStar • K
    (ρ / ‖H'‖ + (μ / 2) * ‖H' - K‖ ^ 2) - (ρ / ‖HStar‖ + (μ / 2) * ‖HStar - K‖ ^ 2) =
      μ * ‖K‖ ^ 2 * ((s - sStar) ^ 2 * (s + 2 * sStar - 2) / (2 * s)) +
        (μ / 2) * (s⁻¹ * ‖s • K - H'‖ ^ 2) := by
  intro sStar s HStar
  have hk_pos : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have hr_pos : 0 < ‖H'‖ := norm_pos_iff.mpr hH'
  have hs_pos : 0 < s := div_pos hr_pos hk_pos
  have hE_nn : 0 ≤ ρ / (μ * ‖K‖ ^ 3) := div_nonneg hρ (mul_pos hμ (pow_pos hk_pos 3)).le
  have hsStar : 1 ≤ sStar := one_le_cardanoScale hE_nn
  have hsStar_pos : 0 < sStar := lt_of_lt_of_le zero_lt_one hsStar
  have hcubic : sStar ^ 3 - sStar ^ 2 = ρ / (μ * ‖K‖ ^ 3) := cardanoScale_cubed_sub_sq hE_nn
  have hu_norm : ‖s • K‖ = ‖H'‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]; exact div_mul_cancel₀ _ hk_pos.ne'
  have hradial : ‖H' - K‖ ^ 2 = (s - 1) ^ 2 * ‖K‖ ^ 2 + s⁻¹ * ‖s • K - H'‖ ^ 2 := by
    have hu_sub : ‖s • K - K‖ ^ 2 = (s - 1) ^ 2 * ‖K‖ ^ 2 := by
      have hfac : s • K - K = (s - 1) • K := by rw [sub_smul, one_smul]
      rw [hfac, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hsub1 : ‖H' - K‖ ^ 2 - ‖s • K - K‖ ^ 2 = 2 * ⟪s • K - H', K⟫_ℝ := by
      rw [norm_sub_sq_real H' K, norm_sub_sq_real (s • K) K, hu_norm, inner_sub_left,
        real_inner_comm K H', real_inner_comm K (s • K)]
      ring
    have hsub2 : ‖s • K - H'‖ ^ 2 = 2 * ⟪s • K - H', s • K⟫_ℝ := by
      rw [norm_sub_sq_real (s • K) H', hu_norm, inner_sub_left, real_inner_self_eq_norm_sq,
        hu_norm, real_inner_comm (s • K) H']
      ring
    have hid : 2 * ⟪s • K - H', K⟫_ℝ = s⁻¹ * (2 * ⟪s • K - H', s • K⟫_ℝ) := by
      rw [inner_smul_right]; field_simp [hs_pos.ne']
    rw [← hsub2] at hid
    linarith [hu_sub, hsub1, hid]
  have hnorm_HStar : ‖HStar‖ = sStar * ‖K‖ := by
    dsimp only [HStar]; rw [norm_smul, Real.norm_of_nonneg hsStar_pos.le]
  have hdiff_HStar : ‖HStar - K‖ ^ 2 = (sStar - 1) ^ 2 * ‖K‖ ^ 2 := by
    have hfac : HStar - K = (sStar - 1) • K := by dsimp [HStar]; rw [sub_smul, one_smul]
    rw [hfac, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hH'_norm : ‖H'‖ = s * ‖K‖ := (div_mul_cancel₀ _ hk_pos.ne').symm
  have hρ_eq : ρ = μ * ‖K‖ ^ 3 * (sStar ^ 3 - sStar ^ 2) := by
    rw [hcubic]; field_simp [hμ.ne', hk_pos.ne']
  rw [hH'_norm, hradial, hnorm_HStar, hdiff_HStar, hρ_eq]
  field_simp [hs_pos.ne', hsStar_pos.ne', hk_pos.ne']
  ring

/-- Closed-form global minimizer `H* = cardanoScale (ρ / (μ * ‖K‖^3)) • K ≠ 0` of
`H' ↦ ρ / ‖H'‖ + (μ / 2) * ‖H' - K‖^2` over `H' ≠ 0` when `0 ≤ ρ`, `0 < μ`, and `K ≠ 0`. -/
theorem inv_norm_proximal_le_forall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ μ : ℝ} (hρ : 0 ≤ ρ) (hμ : 0 < μ) {K : E} (hK : K ≠ 0) :
    let HStar : E := cardanoScale (ρ / (μ * ‖K‖ ^ 3)) • K
    HStar ≠ 0 ∧ ∀ H' : E, H' ≠ 0 →
      ρ / ‖HStar‖ + (μ / 2) * ‖HStar - K‖ ^ 2 ≤ ρ / ‖H'‖ + (μ / 2) * ‖H' - K‖ ^ 2 := by
  intro HStar
  have hk_pos : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have hsStar : 1 ≤ cardanoScale (ρ / (μ * ‖K‖ ^ 3)) :=
    one_le_cardanoScale (div_nonneg hρ (mul_pos hμ (pow_pos hk_pos 3)).le)
  refine ⟨smul_ne_zero (by linarith) hK, fun H' hH' ↦ ?_⟩
  have hdiff := inv_norm_proximal_descent_eq hρ hμ hK hH'
  have hs_pos : 0 < ‖H'‖ / ‖K‖ := div_pos (norm_pos_iff.mpr hH') hk_pos
  have hlin : 0 < ‖H'‖ / ‖K‖ + 2 * cardanoScale (ρ / (μ * ‖K‖ ^ 3)) - 2 := by linarith
  have h1d : 0 ≤ μ * ‖K‖ ^ 2 * ((‖H'‖ / ‖K‖ - cardanoScale (ρ / (μ * ‖K‖ ^ 3))) ^ 2 *
      (‖H'‖ / ‖K‖ + 2 * cardanoScale (ρ / (μ * ‖K‖ ^ 3)) - 2) / (2 * (‖H'‖ / ‖K‖))) := by
    positivity
  have hrad : 0 ≤ (μ / 2) * ((‖H'‖ / ‖K‖)⁻¹ * ‖(‖H'‖ / ‖K‖) • K - H'‖ ^ 2) := by positivity
  linarith [hdiff, h1d, hrad]

/-- Uniqueness of the closed-form minimizer of `H' ↦ ρ / ‖H'‖ + (μ / 2) * ‖H' - K‖^2`
over `H' ≠ 0` when `0 ≤ ρ`, `0 < μ`, and `K ≠ 0`. -/
theorem inv_norm_proximal_le_forall_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ μ : ℝ} (hρ : 0 ≤ ρ) (hμ : 0 < μ) {K H : E} (hK : K ≠ 0) (hH : H ≠ 0) :
    (∀ H' : E, H' ≠ 0 →
      ρ / ‖H‖ + (μ / 2) * ‖H - K‖ ^ 2 ≤ ρ / ‖H'‖ + (μ / 2) * ‖H' - K‖ ^ 2) ↔
      H = cardanoScale (ρ / (μ * ‖K‖ ^ 3)) • K := by
  have hopt := inv_norm_proximal_le_forall hρ hμ hK
  constructor
  · intro hmin
    have hk_pos : 0 < ‖K‖ := norm_pos_iff.mpr hK
    set sStar := cardanoScale (ρ / (μ * ‖K‖ ^ 3))
    set s := ‖H‖ / ‖K‖
    have hs_pos : 0 < s := div_pos (norm_pos_iff.mpr hH) hk_pos
    have hsStar : 1 ≤ sStar :=
      one_le_cardanoScale (div_nonneg hρ (mul_pos hμ (pow_pos hk_pos 3)).le)
    have hdiff := inv_norm_proximal_descent_eq hρ hμ hK hH
    have hle := hmin (sStar • K) hopt.1
    have hlin : 0 < s + 2 * sStar - 2 := by linarith
    have h1d_nn : 0 ≤ μ * ‖K‖ ^ 2 * ((s - sStar) ^ 2 * (s + 2 * sStar - 2) / (2 * s)) := by
      positivity
    have hrad_nn : 0 ≤ (μ / 2) * (s⁻¹ * ‖s • K - H‖ ^ 2) := by positivity
    have h1d_0 : μ * ‖K‖ ^ 2 * ((s - sStar) ^ 2 * (s + 2 * sStar - 2) / (2 * s)) = 0 := by linarith
    have hrad_0 : (μ / 2) * (s⁻¹ * ‖s • K - H‖ ^ 2) = 0 := by linarith
    have hs_eq : s = sStar := by
      rcases mul_eq_zero.mp h1d_0 with h0 | h0
      · exfalso; have : 0 < μ * ‖K‖ ^ 2 := by positivity
        linarith
      · rcases div_eq_zero_iff.mp h0 with h0 | h0
        · rcases mul_eq_zero.mp h0 with hsq | hpos
          · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
          · linarith
        · linarith
    have hvec_0 : ‖s • K - H‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hrad_0 with h0 | h0
      · linarith [half_pos hμ]
      · rcases mul_eq_zero.mp h0 with h0' | h0'
        · exfalso; have : 0 < s⁻¹ := inv_pos.mpr hs_pos; linarith
        · exact h0'
    have hvec : s • K = H := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hvec_0))
    rw [← hvec, hs_eq]
  · intro hEq; rw [hEq]; exact hopt.2

/-- When `K = 0` and `0 < ρ`, `0 < μ`, any tensor `G` with `‖G‖ = (ρ / μ) ^ (1 / 3)` minimizes
`H' ↦ ρ / ‖H'‖ + (μ / 2) * ‖H'‖^2` over `H' ≠ 0`. -/
theorem inv_norm_proximal_zero_le_forall {E : Type*} [NormedAddCommGroup E]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) {G : E}
    (hG : ‖G‖ = (ρ / μ) ^ ((1 : ℝ) / 3)) :
    G ≠ 0 ∧ ∀ H' : E, H' ≠ 0 →
      ρ / ‖G‖ + (μ / 2) * ‖G‖ ^ 2 ≤ ρ / ‖H'‖ + (μ / 2) * ‖H'‖ ^ 2 := by
  set rStar : ℝ := ‖G‖
  have hrStar_pos : 0 < rStar := by
    rw [show rStar = (ρ / μ) ^ ((1 : ℝ) / 3) from hG]
    exact Real.rpow_pos_of_pos (div_pos hρ hμ) _
  have hrStar3 : rStar ^ 3 = ρ / μ := by
    rw [show rStar = (ρ / μ) ^ ((1 : ℝ) / 3) from hG, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_pos hρ hμ).le]
    norm_num
  refine ⟨norm_ne_zero_iff.mp hrStar_pos.ne', fun H' hH' ↦ ?_⟩
  have hr_pos : 0 < ‖H'‖ := norm_pos_iff.mpr hH'
  have hid : ρ / ‖H'‖ + (μ / 2) * ‖H'‖ ^ 2 - (ρ / rStar + (μ / 2) * rStar ^ 2) =
      (μ / (2 * ‖H'‖)) * ((‖H'‖ - rStar) ^ 2 * (‖H'‖ + 2 * rStar)) := by
    have hρ_eq : ρ = μ * rStar ^ 3 := by rw [hrStar3]; field_simp [hμ.ne']
    rw [hρ_eq]; field_simp [hr_pos.ne', hrStar_pos.ne']; ring
  have hnn : 0 ≤ (μ / (2 * ‖H'‖)) * ((‖H'‖ - rStar) ^ 2 * (‖H'‖ + 2 * rStar)) := by
    have : 0 < ‖H'‖ + 2 * rStar := by positivity
    positivity
  linarith [hid, hnn]

private lemma inv_norm_quad_lin_fermat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ρ μ : ℝ) {l y HStar : E} (hH : HStar ≠ 0)
    (hmin : ∀ H' : E, H' ≠ 0 →
      ρ / ‖HStar‖ + (μ / 2) * ‖l - HStar‖ ^ 2 + ⟪y, l - HStar⟫_ℝ ≤
        ρ / ‖H'‖ + (μ / 2) * ‖l - H'‖ ^ 2 + ⟪y, l - H'⟫_ℝ) :
    -(ρ * ‖HStar‖⁻¹ ^ 3) • HStar + μ • (HStar - l) - y = 0 := by
  let f : E → ℝ := fun H' ↦ ρ / ‖H'‖ + (μ / 2) * ‖l - H'‖ ^ 2 + ⟪y, l - H'⟫_ℝ
  have hloc : IsLocalMin f HStar :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hH) fun H' hH' ↦ hmin H' hH'
  have hf1 : HasFDerivAt (fun H' : E ↦ ρ / ‖H'‖)
      (InnerProductSpace.toDual ℝ E (-(ρ * ‖HStar‖⁻¹ ^ 3) • HStar)) HStar := by
    convert (hasFDerivAt_inv_norm hH).const_mul ρ using 1
    · ext H'; ring
    · ext v; simp [smul_smul]
  have hf2 : HasFDerivAt (fun H' : E ↦ (μ / 2) * ‖l - H'‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (μ • (HStar - l))) HStar := by
    convert (VariationalAnalysis.hasFDerivAt_half_norm_sub_sq l HStar).const_mul μ using 1
    · ext H'; rw [norm_sub_rev]; ring
    · ext v; simp
  have hf3 : HasFDerivAt (fun H' : E ↦ ⟪y, l - H'⟫_ℝ)
      (InnerProductSpace.toDual ℝ E (-y)) HStar := by
    have hconst : HasFDerivAt (fun _ : E ↦ ⟪y, l⟫_ℝ) (0 : E →L[ℝ] ℝ) HStar :=
      hasFDerivAt_const _ _
    have hlin : HasFDerivAt (fun H' : E ↦ ⟪y, H'⟫_ℝ) (InnerProductSpace.toDual ℝ E y) HStar :=
      (InnerProductSpace.toDual ℝ E y).hasFDerivAt
    convert hconst.sub hlin using 1
    · ext H'; simp [inner_sub_right]
    · ext v; simp
  have hf : HasFDerivAt f
      (InnerProductSpace.toDual ℝ E (-(ρ * ‖HStar‖⁻¹ ^ 3) • HStar + μ • (HStar - l) - y))
      HStar := by
    convert (hf1.add hf2).add hf3 using 1
    ext v; simp; abel
  exact (InnerProductSpace.toDual ℝ E).injective (by simpa using hloc.hasFDerivAt_eq_zero hf)

/-- First-order Fermat optimality condition for any minimizer `H* ≠ 0` of
`H' ↦ ρ / ‖H'‖ + (μ / 2) * ‖H' - K‖^2` on `{H' | H' ≠ 0}`. -/
theorem inv_norm_proximal_fermat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ρ μ : ℝ) {K HStar : E} (hH : HStar ≠ 0)
    (hmin : ∀ H' : E, H' ≠ 0 →
      ρ / ‖HStar‖ + (μ / 2) * ‖HStar - K‖ ^ 2 ≤ ρ / ‖H'‖ + (μ / 2) * ‖H' - K‖ ^ 2) :
    -(ρ * ‖HStar‖⁻¹ ^ 3) • HStar + μ • (HStar - K) = 0 := by
  have hmin' : ∀ H' : E, H' ≠ 0 →
      ρ / ‖HStar‖ + (μ / 2) * ‖K - HStar‖ ^ 2 + ⟪(0 : E), K - HStar⟫_ℝ ≤
        ρ / ‖H'‖ + (μ / 2) * ‖K - H'‖ ^ 2 + ⟪(0 : E), K - H'⟫_ℝ := fun H' hH' ↦ by
    simpa [norm_sub_rev] using hmin H' hH'
  simpa using inv_norm_quad_lin_fermat ρ μ hH hmin'

private lemma tnfLagrangian_H_eq_const_add {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) (hμ₁ : 0 < μ₁)
    (l e y z H' : Tensor3Vec n₁ n₂ n₃) :
    let K : Tensor3Vec n₁ n₂ n₃ := l + μ₁⁻¹ • y
    tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l H' e y z) =
      (lam * tensorL1Norm (ofVec e) + (μ₂ / 2) * ‖l + e - toVec X‖ ^ 2 +
          ⟪z, l + e - toVec X⟫_ℝ - (μ₁ / 2) * ‖μ₁⁻¹ • y‖ ^ 2) +
        (tensorNuclearNorm (ofVec l) / ‖H'‖ + (μ₁ / 2) * ‖H' - K‖ ^ 2) := by
  intro K
  have hq := quad_add_inner_eq hμ₁.ne' H' l (-y)
  have hsub : H' - (l - μ₁⁻¹ • (-y)) = H' - K := by dsimp [K]; simp [sub_neg_eq_add]
  have hnorm_smul : ‖μ₁⁻¹ • (-y)‖ = ‖μ₁⁻¹ • y‖ := by rw [smul_neg, norm_neg]
  have hneg : ⟪-y, H' - l⟫_ℝ = ⟪y, l - H'⟫_ℝ := by
    rw [inner_neg_left, ← inner_neg_right, neg_sub]
  rw [hsub, hnorm_smul, norm_sub_rev H' l, hneg] at hq
  rw [tnfLagrangian_def]
  simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3, mkTNFStateVec_4]
  linarith [hq]

/-- Closed-form Cardano cubic solution to the TNF-ADMM `H`-subproblem (eqs. (14)–(15))
when `K := l + μ₁⁻¹ • y ≠ 0`. -/
theorem tnfLagrangian_H_subproblem_opt {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam : ℝ) {μ₁ : ℝ} (hμ₁ : 0 < μ₁) (μ₂ : ℝ)
    (l e y z : Tensor3Vec n₁ n₂ n₃) (hK : l + μ₁⁻¹ • y ≠ 0) :
    let K : Tensor3Vec n₁ n₂ n₃ := l + μ₁⁻¹ • y
    let HStar : Tensor3Vec n₁ n₂ n₃ :=
      cardanoScale (tensorNuclearNorm (ofVec l) / (μ₁ * ‖K‖ ^ 3)) • K
    HStar ≠ 0 ∧ ∀ H' : Tensor3Vec n₁ n₂ n₃, H' ≠ 0 →
      tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l HStar e y z) ≤
        tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l H' e y z) := by
  intro K HStar
  have hopt := inv_norm_proximal_le_forall (tensorNuclearNorm_nonneg (ofVec l)) hμ₁ hK
  refine ⟨hopt.1, fun H' hH' ↦ ?_⟩
  rw [tnfLagrangian_H_eq_const_add X lam μ₁ μ₂ hμ₁ l e y z HStar,
    tnfLagrangian_H_eq_const_add X lam μ₁ μ₂ hμ₁ l e y z H']
  linarith [hopt.2 H' hH']

/-- First-order Fermat optimality for the TNF-ADMM `H`-subproblem:
`-(‖ofVec l‖_* * ‖H*‖⁻¹^3) • H* + μ₁ • (H* - l) - y = 0`. -/
theorem tnfLagrangian_H_fermat {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ : ℝ) (l HStar e y z : Tensor3Vec n₁ n₂ n₃)
    (hH : HStar ≠ 0)
    (hmin : ∀ H' : Tensor3Vec n₁ n₂ n₃, H' ≠ 0 →
      tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l HStar e y z) ≤
        tnfLagrangian X lam μ₁ μ₂ (mkTNFStateVec l H' e y z)) :
    -(tensorNuclearNorm (ofVec l) * ‖HStar‖⁻¹ ^ 3) • HStar + μ₁ • (HStar - l) - y = 0 := by
  refine inv_norm_quad_lin_fermat (tensorNuclearNorm (ofVec l)) μ₁ hH fun H' hH' ↦ ?_
  have h := hmin H' hH'
  rw [tnfLagrangian_def, tnfLagrangian_def] at h
  simp only [mkTNFStateVec_0, mkTNFStateVec_1, mkTNFStateVec_2, mkTNFStateVec_3,
    mkTNFStateVec_4] at h
  linarith

/-- First-order Fermat optimality for the TNF+-ADMM `H`-subproblem:
`-(‖ofVec l‖_* * ‖H*‖⁻¹^3) • H* + μ₁ • (H* - l) - y = 0`. -/
theorem tnfPlusLagrangian_H_fermat {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (l HStar e d y z u : Tensor3Vec n₁ n₂ n₃)
    (hH : HStar ≠ 0)
    (hmin : ∀ H' : Tensor3Vec n₁ n₂ n₃, H' ≠ 0 →
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l HStar e d y z u) ≤
        tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l H' e d y z u)) :
    -(tensorNuclearNorm (ofVec l) * ‖HStar‖⁻¹ ^ 3) • HStar + μ₁ • (HStar - l) - y = 0 := by
  refine tnfLagrangian_H_fermat X lam μ₁ μ₂ l HStar e y z hH fun H' hH' ↦ ?_
  have h := hmin H' hH'
  rw [tnfPlusLagrangian_eq_tnfLagrangian_add, tnfPlusLagrangian_eq_tnfLagrangian_add] at h
  linarith

private lemma tnfPlusLagrangian_D_eq_const_add {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (hμ₃ : 0 < μ₃)
    (l h e y z u D' : Tensor3Vec n₁ n₂ n₃) :
    let K : Tensor3Vec n₁ n₂ n₃ := e + μ₃⁻¹ • u
    tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e D' y z u) =
      (tensorNuclearNorm (ofVec l) / ‖h‖ + (μ₁ / 2) * ‖l - h‖ ^ 2 + ⟪y, l - h⟫_ℝ +
          (μ₂ / 2) * ‖l + e - toVec X‖ ^ 2 + ⟪z, l + e - toVec X⟫_ℝ -
          (μ₃ / 2) * ‖μ₃⁻¹ • u‖ ^ 2) +
        (lam * tensorL1Norm (ofVec e) / ‖D'‖ + (μ₃ / 2) * ‖D' - K‖ ^ 2) := by
  intro K
  have hq := quad_add_inner_eq hμ₃.ne' D' e (-u)
  have hsub : D' - (e - μ₃⁻¹ • (-u)) = D' - K := by dsimp [K]; simp [sub_neg_eq_add]
  have hnorm_smul : ‖μ₃⁻¹ • (-u)‖ = ‖μ₃⁻¹ • u‖ := by rw [smul_neg, norm_neg]
  have hneg : ⟪-u, D' - e⟫_ℝ = ⟪u, e - D'⟫_ℝ := by
    rw [inner_neg_left, ← inner_neg_right, neg_sub]
  rw [hsub, hnorm_smul, norm_sub_rev D' e, hneg] at hq
  rw [tnfPlusLagrangian_def]
  simp only [mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2, mkTNFPlusStateVec_3,
    mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6]
  have hmul : lam * (tensorL1Norm (ofVec e) / ‖D'‖) = lam * tensorL1Norm (ofVec e) / ‖D'‖ := by
    ring
  linarith [hq, hmul]

/-- Closed-form Cardano cubic solution to the TNF+-ADMM `D`-subproblem (eqs. (25)–(26))
when `K := e + μ₃⁻¹ • u ≠ 0` and `0 ≤ lam`. -/
theorem tnfPlusLagrangian_D_subproblem_opt {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) {lam : ℝ} (hlam : 0 ≤ lam) (μ₁ μ₂ : ℝ) {μ₃ : ℝ} (hμ₃ : 0 < μ₃)
    (l h e y z u : Tensor3Vec n₁ n₂ n₃) (hK : e + μ₃⁻¹ • u ≠ 0) :
    let K : Tensor3Vec n₁ n₂ n₃ := e + μ₃⁻¹ • u
    let DStar : Tensor3Vec n₁ n₂ n₃ :=
      cardanoScale (lam * tensorL1Norm (ofVec e) / (μ₃ * ‖K‖ ^ 3)) • K
    DStar ≠ 0 ∧ ∀ D' : Tensor3Vec n₁ n₂ n₃, D' ≠ 0 →
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e DStar y z u) ≤
        tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e D' y z u) := by
  intro K DStar
  have hρ : 0 ≤ lam * tensorL1Norm (ofVec e) := mul_nonneg hlam (tensorL1Norm_nonneg _)
  have hopt := inv_norm_proximal_le_forall hρ hμ₃ hK
  refine ⟨hopt.1, fun D' hD' ↦ ?_⟩
  rw [tnfPlusLagrangian_D_eq_const_add X lam μ₁ μ₂ μ₃ hμ₃ l h e y z u DStar,
    tnfPlusLagrangian_D_eq_const_add X lam μ₁ μ₂ μ₃ hμ₃ l h e y z u D']
  linarith [hopt.2 D' hD']

/-- First-order Fermat optimality for the TNF+-ADMM `D`-subproblem:
`-(lam * ‖ofVec e‖₁ * ‖D*‖⁻¹^3) • D* + μ₃ • (D* - e) - u = 0`. -/
theorem tnfPlusLagrangian_D_fermat {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Tensor3 n₁ n₂ n₃) (lam μ₁ μ₂ μ₃ : ℝ) (l h e DStar y z u : Tensor3Vec n₁ n₂ n₃)
    (hD : DStar ≠ 0)
    (hmin : ∀ D' : Tensor3Vec n₁ n₂ n₃, D' ≠ 0 →
      tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e DStar y z u) ≤
        tnfPlusLagrangian X lam μ₁ μ₂ μ₃ (mkTNFPlusStateVec l h e D' y z u)) :
    -(lam * tensorL1Norm (ofVec e) * ‖DStar‖⁻¹ ^ 3) • DStar + μ₃ • (DStar - e) - u = 0 := by
  refine inv_norm_quad_lin_fermat (lam * tensorL1Norm (ofVec e)) μ₃ hD fun D' hD' ↦ ?_
  have h := hmin D' hD'
  rw [tnfPlusLagrangian_def, tnfPlusLagrangian_def] at h
  simp only [mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2, mkTNFPlusStateVec_3,
    mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6] at h
  have hmul₁ : lam * (tensorL1Norm (ofVec e) / ‖DStar‖) =
      lam * tensorL1Norm (ofVec e) / ‖DStar‖ := by ring
  have hmul₂ : lam * (tensorL1Norm (ofVec e) / ‖D'‖) =
      lam * tensorL1Norm (ofVec e) / ‖D'‖ := by ring
  linarith

end NormRatioCubic

end Papers.arxiv_2505_04063
