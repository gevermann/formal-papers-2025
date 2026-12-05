module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07267.ComparisonBase

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Variance Comparison and Main Spectral Gap Comparison Theorems

This module proves the variance comparison theorems (`thm:comparison of variances` and
`lem:alternative comparison of variances`) and the main subspace and full spectral gap comparison
theorems (`thm:compare spectral gap V omega and V 0` and
`thm:general comparison theorem dependent only on length of arithmetic sequence`) for
`arXiv:2510.07267v1` inside `namespace Papers.arxiv_2510_07267`.

## Main declarations

- `Papers.arxiv_2510_07267.mul_sub_mul_eq_smul_of_mem_subspaceV`:
  $[H, f] = \omega f$ for $f \in V_\omega$.
- `Papers.arxiv_2510_07267.lem_alternative_comparison_of_variances`:
  $(1 - e^{-|\beta\omega|})\mathrm{Var}_\rho(f) \le \mathrm{Var}_\rho(g) + \mathrm{Var}_\rho(h)$.
- `Papers.arxiv_2510_07267.thm_comparison_of_variances`:
  $\mathrm{Var}_\rho(f) \le D(\mathrm{Var}_\rho(g) + \mathrm{Var}_\rho(h))$ when $\omega \neq 0$
  and $\mathrm{spec}(H)$ avoids $(D+1)$-APs with step $\omega$.
- `Papers.arxiv_2510_07267.thm_compare_spectral_gap_Vomega_and_V0`:
  $\frac{1}{2}\max(D^{-1}, 1 - e^{-|\beta\omega|})\,\lambda_{\mathcal{L},0} \le
  \lambda_{\mathcal{L},\omega}$.
- `Papers.arxiv_2510_07267.thm_general_comparison_theorem`,
  `Papers.arxiv_2510_07267.thm_general_comparison_theorem_multiset`:
  $\frac{1}{2D}\lambda_{\mathcal{L},0} \le \lambda_{\mathcal{L}} \le \lambda_{\mathcal{L},0}$
  under proper-AP or multiset-AP absence in $\mathrm{spec}(H)$.

## Source correspondence

Corresponds to `general_comparison_theorem.tex` lines 155--361
(`thm:comparison of variances`, `lem:alternative comparison of variances`, proofs of
`thm:compare spectral gap V omega and V 0` and
`thm:general comparison theorem dependent only on length of arithmetic sequence`) and
`intro.tex` lines 163--176.

## Formalization Notes

None for the variance and spectral-gap comparison theorems.
-/

public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_07267

section VarianceComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Commutation relation $H f - f H = \omega f$ for observables $f \in V_\omega$. -/
theorem mul_sub_mul_eq_smul_of_mem_subspaceV {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ω : ℝ} {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    H * f - f * H = (ω : ℂ) • f := by
  rw [← bohrProj_subspaceV hf, bohrProj_def, Matrix.mul_sum, Matrix.sum_mul,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
  by_cases h12 : e₁ - e₂ = ω
  · simp only [h12, ite_true]
    have hL : H * (eigenspaceProj H e₁ * f * eigenspaceProj H e₂) =
        (e₁ : ℂ) • (eigenspaceProj H e₁ * f * eigenspaceProj H e₂) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eigenspaceProj hH e₁, Matrix.smul_mul,
        Matrix.smul_mul]
    have hR : (eigenspaceProj H e₁ * f * eigenspaceProj H e₂) * H =
        (e₂ : ℂ) • (eigenspaceProj H e₁ * f * eigenspaceProj H e₂) := by
      rw [Matrix.mul_assoc (eigenspaceProj H e₁ * f), eigenspaceProj_mul hH e₂, Matrix.mul_smul]
    rw [hL, hR, ← sub_smul, ← Complex.ofReal_sub, h12]
  · simp [h12]

private lemma hermitianizationG_conjTranspose_neg (β ω : ℝ) (f : Matrix ι ι ℂ) :
    hermitianizationG β (-ω) fᴴ = hermitianizationH β ω f := by
  rw [hermitianizationG_def, hermitianizationH_def, Matrix.conjTranspose_conjTranspose]
  congr 2; ring

private lemma hermitianizationH_conjTranspose_neg (β ω : ℝ) (f : Matrix ι ι ℂ) :
    hermitianizationH β (-ω) fᴴ = hermitianizationG β ω f := by
  rw [hermitianizationH_def, hermitianizationG_def, Matrix.conjTranspose_conjTranspose]
  congr 2; ring

private lemma eq_conj_diagonal_of_isEigenbasisOf {H : Matrix ι ι ℂ}
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hUE : IsEigenbasisOf H U E) :
    H = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (E i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  calc H = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * H *
          ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by
        rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * H * (U : Matrix ι ι ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [(isEigenbasisOf_iff H U E).mp hUE]

private lemma toEuclideanLin_conj_diagonal (U : Matrix.unitaryGroup ι ℂ) (d : ι → ℝ)
    (A : Matrix ι ι ℂ)
    (hA : A = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ)
    (j : ι) :
    Matrix.toEuclideanLin A
        (((EuclideanSpace.basisFun ι ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U)) j) =
      (d j : ℂ) •
        ((EuclideanSpace.basisFun ι ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U)) j := by
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
  have hAU : A * (U : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    rw [hA]; simp only [Matrix.mul_assoc, hUhU, Matrix.mul_one]
  have hb : ((EuclideanSpace.basisFun ι ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U)) j =
      WithLp.toLp 2 ((U : Matrix ι ι ℂ).col j) := by
    change Matrix.UnitaryGroup.toLinearIsometryEquiv U (EuclideanSpace.basisFun ι ℂ j) = _
    rw [EuclideanSpace.basisFun_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_single]
  rw [hb]
  ext a
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
  have hrow := congrFun (congrFun hAU a) j
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hrow
  simpa [Matrix.col_apply, mul_comm] using hrow

private lemma trace_eq_sum_inner_onb (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (X : Matrix ι ι ℂ) :
    X.trace = ∑ i : ι, ⟪b i, Matrix.toEuclideanLin X (b i)⟫_ℂ := by
  let e := EuclideanSpace.basisFun ι ℂ
  have he : X.trace = ∑ k : ι, ⟪e k, Matrix.toEuclideanLin X (e k)⟫_ℂ := by
    change ∑ k : ι, X k k = _
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PiLp.inner_apply]
    have h1 : ∀ a : ι,
        ⟪e k a, (Matrix.toEuclideanLin X (e k)) a⟫_ℂ = if a = k then X k k else 0 := fun a ↦ by
      by_cases hak : a = k
      · subst hak
        simp [e, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
      · simp [e, EuclideanSpace.basisFun_apply, hak]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hadj : ∀ x y, ⟪x, Matrix.toEuclideanLin X y⟫_ℂ = ⟪Matrix.toEuclideanLin Xᴴ x, y⟫_ℂ :=
    fun x y ↦ by
      rw [← Matrix.toEuclideanCLM_apply X, ← Matrix.toEuclideanCLM_apply Xᴴ,
        ← Matrix.adjoint_toEuclideanCLM X, ContinuousLinearMap.adjoint_inner_left]
  calc X.trace
      = ∑ k : ι, ⟪Matrix.toEuclideanLin Xᴴ (e k), e k⟫_ℂ := by
        rw [he]; refine Finset.sum_congr rfl fun k _ ↦ hadj (e k) (e k)
    _ = ∑ k : ι, ∑ i : ι, ⟪Matrix.toEuclideanLin Xᴴ (e k), b i⟫_ℂ * ⟪b i, e k⟫_ℂ := by
        refine Finset.sum_congr rfl fun k _ ↦ (b.sum_inner_mul_inner _ _).symm
    _ = ∑ i : ι, ∑ k : ι, ⟪b i, e k⟫_ℂ * ⟪e k, Matrix.toEuclideanLin X (b i)⟫_ℂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hadj (e k) (b i), mul_comm]
    _ = ∑ i : ι, ⟪b i, Matrix.toEuclideanLin X (b i)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ e.sum_inner_mul_inner _ _

private lemma toEuclideanLin_gibbsPow_of_eigenvector {H : Matrix ι ι ℂ}
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hUE : IsEigenbasisOf H U E)
    (hH : H.IsHermitian) {μ : ℝ} {x : EuclideanSpace ℂ ι}
    (hx : Matrix.toEuclideanLin H x = (μ : ℂ) • x) (β m : ℝ) :
    Matrix.toEuclideanLin (gibbsPow H β m) x =
      ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * μ) : ℝ) : ℂ) • x := by
  let bU : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
    (EuclideanSpace.basisFun ι ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
  have hH_eq := eq_conj_diagonal_of_isEigenbasisOf hUE
  have hHbU : ∀ j, Matrix.toEuclideanLin H (bU j) = (E j : ℂ) • bU j :=
    toEuclideanLin_conj_diagonal U E H hH_eq
  have hPbU : ∀ j, Matrix.toEuclideanLin (gibbsPow H β m) (bU j) =
      ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * E j) : ℝ) : ℂ) • bU j :=
    toEuclideanLin_conj_diagonal U _ (gibbsPow H β m) (gibbsPow_eq_eigenbasis hUE β m)
  have hsupp : ∀ j, ⟪bU j, x⟫_ℂ ≠ 0 → E j = μ := fun j hnz ↦ by
    have h1 : ⟪bU j, Matrix.toEuclideanLin H x⟫_ℂ = (μ : ℂ) * ⟪bU j, x⟫_ℂ := by
      rw [hx, inner_smul_right]
    have h2 : ⟪bU j, Matrix.toEuclideanLin H x⟫_ℂ = (E j : ℂ) * ⟪bU j, x⟫_ℂ := by
      rw [← Matrix.toEuclideanCLM_apply H, ← ContinuousLinearMap.adjoint_inner_left,
        Matrix.adjoint_toEuclideanCLM, hH.eq, Matrix.toEuclideanCLM_apply, hHbU j,
        inner_smul_left, Complex.conj_ofReal]
    have heq : (E j : ℂ) * ⟪bU j, x⟫_ℂ = (μ : ℂ) * ⟪bU j, x⟫_ℂ := h2.symm.trans h1
    have hdiff : ((E j - μ : ℝ) : ℂ) * ⟪bU j, x⟫_ℂ = 0 := by
      push_cast; rw [sub_mul, heq, sub_self]
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hnz))
  conv_lhs => rw [← bU.sum_repr' x]
  rw [map_sum]
  have hcongr : ∑ j : ι, Matrix.toEuclideanLin (gibbsPow H β m) (⟪bU j, x⟫_ℂ • bU j) =
      ∑ j : ι, ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * μ) : ℝ) : ℂ) •
        (⟪bU j, x⟫_ℂ • bU j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hPbU j]
    by_cases hc : ⟪bU j, x⟫_ℂ = 0
    · simp [hc]
    · rw [hsupp j hc, smul_comm]
  rw [hcongr, ← Finset.smul_sum, bU.sum_repr' x]

private lemma spectral_variance_setup [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β ω : ℝ) (hω : ω ≠ 0) {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    ∃ (U : Matrix.unitaryGroup ι ℂ) (E σ : ι → ℝ),
      IsEigenbasisOf H U E ∧
      (∀ i, 0 ≤ σ i) ∧
      (let I_pos := Finset.univ.filter fun i : ι ↦ 0 < σ i
       let ρ_eig : ℝ → ℝ := fun μ ↦ (gibbsPartition H β)⁻¹ * Real.exp (-β * μ)
       let bU : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
         (EuclideanSpace.basisFun ι ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
       let v : ι → EuclideanSpace ℂ ι := fun i ↦ ((σ i : ℂ)⁻¹) • Matrix.toEuclideanLin fᴴ (bU i)
       (∀ i ∈ I_pos, ∀ j ∈ I_pos, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0) ∧
       (∀ i ∈ I_pos, Matrix.toEuclideanLin H (v i) = ((E i - ω : ℝ) : ℂ) • v i) ∧
       (∑ i : ι, ρ_eig (E i) = 1) ∧
       (∑ i ∈ I_pos, ρ_eig (E i - ω) ≤ 1) ∧
       ((1 - ∑ i ∈ I_pos, ρ_eig (E i)) * qVar H β f ≤
         qVar H β (hermitianizationG β ω f))) := by
  let S_g := CFC.sqrt (f * fᴴ)
  have hffH_psd : (f * fᴴ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self fᴴ
  have hSg_psd : S_g.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (f * fᴴ))
  have hSg_herm : S_g.IsHermitian := hSg_psd.isHermitian
  have hffH0 : f * fᴴ ∈ subspaceV H 0 := by
    simpa [add_neg_cancel] using mem_subspaceV_mul hf (conjTranspose_mem_subspaceV hf)
  have hcomm_ffH : (f * fᴴ) * H = H * (f * fᴴ) :=
    ((mem_subspaceV_zero_iff_commute hH _).mp hffH0).eq
  have hcomm_Sg : Commute S_g H := by
    have hcfc : cfc Real.sqrt (f * fᴴ) * H = H * cfc Real.sqrt (f * fᴴ) :=
      hffH_psd.isHermitian.cfc_mul_eq_mul_cfc hffH_psd.isHermitian hcomm_ffH Real.sqrt
    have heq : S_g = cfc Real.sqrt (f * fᴴ) := by
      have h0 : (0 : Matrix ι ι ℂ) ≤ f * fᴴ := Matrix.nonneg_iff_posSemidef.mpr hffH_psd
      have hsq : cfc Real.sqrt (f * fᴴ) * cfc Real.sqrt (f * fᴴ) = f * fᴴ := by
        rw [← cfc_mul Real.sqrt Real.sqrt (f * fᴴ) Real.continuous_sqrt.continuousOn
          Real.continuous_sqrt.continuousOn]
        rw [cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h0 hx),
          show (fun x : ℝ ↦ x) = id from rfl, cfc_id ℝ (f * fᴴ) hffH_psd.isHermitian.isSelfAdjoint]
      exact CFC.sqrt_unique hsq (cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x)
    rw [Commute, SemiconjBy, heq]; exact hcfc
  obtain ⟨U, E, σ, hUE, hSg_eq⟩ :=
    exists_isEigenbasisOf_diagonal_of_isHermitian_commute hH hSg_herm hcomm_Sg
  let bU : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
    (EuclideanSpace.basisFun ι ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
  let I_pos := Finset.univ.filter fun i : ι ↦ 0 < σ i
  let ρ_eig : ℝ → ℝ := fun μ ↦ (gibbsPartition H β)⁻¹ * Real.exp (-β * μ)
  let v : ι → EuclideanSpace ℂ ι := fun i ↦ ((σ i : ℂ)⁻¹) • Matrix.toEuclideanLin fᴴ (bU i)
  have hH_eq := eq_conj_diagonal_of_isEigenbasisOf hUE
  have hHbU : ∀ j, Matrix.toEuclideanLin H (bU j) = (E j : ℂ) • bU j :=
    toEuclideanLin_conj_diagonal U E H hH_eq
  have hSgbU : ∀ j, Matrix.toEuclideanLin S_g (bU j) = (σ j : ℂ) • bU j :=
    toEuclideanLin_conj_diagonal U σ S_g hSg_eq
  have hbU_inner : ∀ i, ⟪bU i, bU i⟫_ℂ = 1 := fun i ↦ by
    rw [orthonormal_iff_ite.mp bU.orthonormal i i]; simp
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ by
    have h1 : 0 ≤ (⟪bU i, Matrix.toEuclideanLin S_g (bU i)⟫_ℂ).re := by
      have hpsd := hSg_psd.re_dotProduct_nonneg (bU i).ofLp
      have heq : RCLike.re (star (bU i).ofLp ⬝ᵥ (S_g *ᵥ (bU i).ofLp)) =
          (⟪bU i, Matrix.toEuclideanLin S_g (bU i)⟫_ℂ).re := by
        simp only [PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, RCLike.inner_apply,
          RCLike.re_to_complex]
        congr 1; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rwa [← heq]
    rw [hSgbU i, inner_smul_right, hbU_inner i, mul_one, Complex.ofReal_re] at h1
    exact h1
  have hffH_bU : ∀ i, Matrix.toEuclideanLin (f * fᴴ) (bU i) = ((σ i ^ 2 : ℝ) : ℂ) • bU i :=
    fun i ↦ by
      have hsq : S_g * S_g = f * fᴴ :=
        CFC.sqrt_mul_sqrt_self (f * fᴴ) (Matrix.nonneg_iff_posSemidef.mpr hffH_psd)
      change Matrix.toEuclideanLin (f * fᴴ) (bU i) = _
      rw [← hsq]
      have hmul : Matrix.toEuclideanLin (S_g * S_g) (bU i) =
          Matrix.toEuclideanLin S_g (Matrix.toEuclideanLin S_g (bU i)) := by simp
      rw [hmul, hSgbU i, map_smul, hSgbU i, smul_smul]
      push_cast; rw [← sq]
  have hfH_inner : ∀ i j, ⟪Matrix.toEuclideanLin fᴴ (bU i), Matrix.toEuclideanLin fᴴ (bU j)⟫_ℂ =
      ((σ i ^ 2 : ℝ) : ℂ) * ⟪bU i, bU j⟫_ℂ := fun i j ↦ by
    have hadj : ⟪Matrix.toEuclideanLin fᴴ (bU i), Matrix.toEuclideanLin fᴴ (bU j)⟫_ℂ =
        ⟪bU i, Matrix.toEuclideanLin (f * fᴴ) (bU j)⟫_ℂ := by
      rw [← Matrix.toEuclideanCLM_apply fᴴ, ← ContinuousLinearMap.adjoint_inner_right,
        Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_conjTranspose,
        Matrix.toEuclideanCLM_apply]
      have hmul : Matrix.toEuclideanLin (f * fᴴ) (bU j) =
          Matrix.toEuclideanLin f (Matrix.toEuclideanLin fᴴ (bU j)) := by simp
      rw [hmul]
    rw [hadj, hffH_bU j, inner_smul_right]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [orthonormal_iff_ite.mp bU.orthonormal i j]
      simp [hij]
  have hv_inner : ∀ i ∈ I_pos, ∀ j ∈ I_pos, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0 := by
    intro i hi j hj
    have hsi : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hi).2.ne'
    simp only [v, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      hfH_inner i j, orthonormal_iff_ite.mp bU.orthonormal i j]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, mul_one]; push_cast; field_simp [hsi]
    · simp [hij]
  have hv_eig : ∀ i ∈ I_pos, Matrix.toEuclideanLin H (v i) = ((E i - ω : ℝ) : ℂ) • v i := by
    intro i hi
    have hcom : H * f - f * H = (ω : ℂ) • f := mul_sub_mul_eq_smul_of_mem_subspaceV hH hf
    have hcomH : H * fᴴ = fᴴ * H - (ω : ℂ) • fᴴ := by
      have h1 := congrArg Matrix.conjTranspose hcom
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        hH.eq, Complex.star_def, Complex.conj_ofReal] at h1
      calc H * fᴴ = fᴴ * H - (fᴴ * H - H * fᴴ) := by abel
        _ = fᴴ * H - (ω : ℂ) • fᴴ := by rw [h1]
    have hfHbU : Matrix.toEuclideanLin H (Matrix.toEuclideanLin fᴴ (bU i)) =
        ((E i - ω : ℝ) : ℂ) • Matrix.toEuclideanLin fᴴ (bU i) := by
      have h1 : Matrix.toEuclideanLin (H * fᴴ) (bU i) =
          Matrix.toEuclideanLin H (Matrix.toEuclideanLin fᴴ (bU i)) := by simp
      have hmul2 : Matrix.toEuclideanLin (fᴴ * H) (bU i) =
          Matrix.toEuclideanLin fᴴ (Matrix.toEuclideanLin H (bU i)) := by simp
      have h2 : Matrix.toEuclideanLin (fᴴ * H - (ω : ℂ) • fᴴ) (bU i) =
          Matrix.toEuclideanLin fᴴ (Matrix.toEuclideanLin H (bU i)) -
            (ω : ℂ) • Matrix.toEuclideanLin fᴴ (bU i) := by
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hmul2]
      rw [← h1, hcomH, h2, hHbU i, map_smul, ← sub_smul, ← Complex.ofReal_sub]
    calc Matrix.toEuclideanLin H (v i)
        = ((σ i : ℂ)⁻¹) • Matrix.toEuclideanLin H (Matrix.toEuclideanLin fᴴ (bU i)) := by
          simp [v, map_smul]
      _ = ((σ i : ℂ)⁻¹) • (((E i - ω : ℝ) : ℂ) • Matrix.toEuclideanLin fᴴ (bU i)) := by
          rw [hfHbU]
      _ = ((E i - ω : ℝ) : ℂ) • v i := by rw [smul_comm]
  have hρ_eig_pos : ∀ μ, 0 < ρ_eig μ := fun μ ↦
    mul_pos (inv_pos.mpr (gibbsPartition_pos hH β)) (Real.exp_pos _)
  have hgibbs_bU : ∀ i, Matrix.toEuclideanLin (gibbsMat H β) (bU i) = (ρ_eig (E i) : ℂ) • bU i :=
    fun i ↦ by
      have h1 := toEuclideanLin_gibbsPow_of_eigenvector hUE hH (hHbU i) β 1
      rw [gibbsPow_one, Real.rpow_neg_one, mul_one] at h1
      exact h1
  have hgibbs_v : ∀ i ∈ I_pos,
      Matrix.toEuclideanLin (gibbsMat H β) (v i) = (ρ_eig (E i - ω) : ℂ) • v i :=
    fun i hi ↦ by
      have h1 := toEuclideanLin_gibbsPow_of_eigenvector hUE hH (hv_eig i hi) β 1
      rw [gibbsPow_one, Real.rpow_neg_one, mul_one] at h1
      exact h1
  have hsum_ρu : ∑ i : ι, ρ_eig (E i) = 1 := by
    have htr := congrArg Complex.re (trace_eq_sum_inner_onb bU (gibbsMat H β))
    rw [trace_gibbsMat_eq_one hH β, Complex.one_re, Complex.re_sum] at htr
    have hterm : ∀ i : ι, (⟪bU i, Matrix.toEuclideanLin (gibbsMat H β) (bU i)⟫_ℂ).re =
        ρ_eig (E i) := fun i ↦ by
      rw [hgibbs_bU i, inner_smul_right, hbU_inner i, mul_one, Complex.ofReal_re]
    simp_rw [hterm] at htr; exact htr.symm
  have hsum_ρv_le : ∑ i ∈ I_pos, ρ_eig (E i - ω) ≤ 1 := by
    let S := gibbsPow H β (1 / 2)
    have hSH : Sᴴ = S := (gibbsPow_isHermitian hH β (1 / 2)).eq
    have hSS : S * S = gibbsMat H β := gibbsPow_half_sq hH β
    let e := EuclideanSpace.basisFun ι ℂ
    have hv_orth : Orthonormal ℂ (fun p : {i : ι // i ∈ I_pos} ↦ v p.1) := by
      rw [orthonormal_iff_ite]
      intro ⟨i, hi⟩ ⟨j, hj⟩
      rw [hv_inner i hi j hj]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i, hi⟩ : {i : ι // i ∈ I_pos}) ≠ ⟨j, hj⟩ :=
          fun h ↦ hij (congrArg Subtype.val h)
        simp [hij, hne]
    have hterm_v : ∀ i ∈ I_pos, ρ_eig (E i - ω) = ‖Matrix.toEuclideanLin S (v i)‖ ^ 2 := by
      intro i hi
      have h1 : (ρ_eig (E i - ω) : ℂ) = ⟪v i, Matrix.toEuclideanLin (gibbsMat H β) (v i)⟫_ℂ := by
        rw [hgibbs_v i hi, inner_smul_right, hv_inner i hi i hi]
        simp
      have h2 : ⟪v i, Matrix.toEuclideanLin (gibbsMat H β) (v i)⟫_ℂ =
          ⟪Matrix.toEuclideanLin S (v i), Matrix.toEuclideanLin S (v i)⟫_ℂ := by
        rw [← hSS]
        have hmul : Matrix.toEuclideanLin (S * S) (v i) =
            Matrix.toEuclideanLin S (Matrix.toEuclideanLin S (v i)) := by simp
        rw [hmul, ← Matrix.toEuclideanCLM_apply S, ← ContinuousLinearMap.adjoint_inner_left,
          Matrix.adjoint_toEuclideanCLM, hSH, Matrix.toEuclideanCLM_apply]
      have h12 : ((ρ_eig (E i - ω) : ℝ) : ℂ) =
          ⟪Matrix.toEuclideanLin S (v i), Matrix.toEuclideanLin S (v i)⟫_ℂ := h1.trans h2
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h12
      have hre := congrArg (RCLike.re (K := ℂ)) h12
      rw [RCLike.ofReal_re, RCLike.re_to_complex, Complex.ofReal_re] at hre
      exact hre
    have hterm_bessel : ∀ i ∈ I_pos, ‖Matrix.toEuclideanLin S (v i)‖ ^ 2 =
        ∑ k : ι, ‖⟪v i, Matrix.toEuclideanLin S (e k)⟫_ℂ‖ ^ 2 := by
      intro i _
      have hsq := congrArg (RCLike.re (K := ℂ))
        (e.sum_inner_mul_inner (Matrix.toEuclideanLin S (v i))
          (Matrix.toEuclideanLin S (v i))).symm
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.re_to_complex,
        Complex.re_sum] at hsq
      rw [hsq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hadj : ⟪e k, Matrix.toEuclideanLin S (v i)⟫_ℂ =
          ⟪Matrix.toEuclideanLin S (e k), v i⟫_ℂ := by
        rw [← Matrix.toEuclideanCLM_apply S, ← ContinuousLinearMap.adjoint_inner_left,
          Matrix.adjoint_toEuclideanCLM, hSH, Matrix.toEuclideanCLM_apply]
      have h1 : ⟪Matrix.toEuclideanLin S (v i), e k⟫_ℂ * ⟪e k, Matrix.toEuclideanLin S (v i)⟫_ℂ =
          ((‖⟪e k, Matrix.toEuclideanLin S (v i)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm (e k), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_conj]
      rw [h1, Complex.ofReal_re, hadj, ← inner_conj_symm (v i), Complex.norm_conj]
    have hsum_k : (∑ i ∈ I_pos, ρ_eig (E i - ω)) =
        ∑ k : ι, ∑ p : {i : ι // i ∈ I_pos}, ‖⟪v p.1, Matrix.toEuclideanLin S (e k)⟫_ℂ‖ ^ 2 := by
      calc ∑ i ∈ I_pos, ρ_eig (E i - ω)
          = ∑ i ∈ I_pos, ∑ k : ι, ‖⟪v i, Matrix.toEuclideanLin S (e k)⟫_ℂ‖ ^ 2 :=
            Finset.sum_congr rfl hterm_v |>.trans (Finset.sum_congr rfl hterm_bessel)
        _ = ∑ k : ι, ∑ i ∈ I_pos, ‖⟪v i, Matrix.toEuclideanLin S (e k)⟫_ℂ‖ ^ 2 :=
            Finset.sum_comm
        _ = ∑ k : ι, ∑ p : {i : ι // i ∈ I_pos},
              ‖⟪v p.1, Matrix.toEuclideanLin S (e k)⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact (Finset.sum_coe_sort I_pos fun i ↦
              ‖⟪v i, Matrix.toEuclideanLin S (e k)⟫_ℂ‖ ^ 2).symm
    have hle_sum : (∑ i ∈ I_pos, ρ_eig (E i - ω)) ≤
        ∑ k : ι, ‖Matrix.toEuclideanLin S (e k)‖ ^ 2 := by
      rw [hsum_k]
      exact Finset.sum_le_sum fun k _ ↦ hv_orth.sum_inner_products_le _
    have htr_eq : ∑ k : ι, ‖Matrix.toEuclideanLin S (e k)‖ ^ 2 = 1 := by
      have htr := congrArg Complex.re (trace_eq_sum_inner_onb e (gibbsMat H β))
      rw [trace_gibbsMat_eq_one hH β, Complex.one_re, Complex.re_sum] at htr
      rw [htr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hSS]
      have hmul : Matrix.toEuclideanLin (S * S) (e k) =
          Matrix.toEuclideanLin S (Matrix.toEuclideanLin S (e k)) := by simp
      rw [hmul, ← Matrix.toEuclideanCLM_apply S (Matrix.toEuclideanLin S (e k)),
        ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM, hSH,
        Matrix.toEuclideanCLM_apply, inner_self_eq_norm_sq_to_K, ← RCLike.re_to_complex,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact hle_sum.trans_eq htr_eq
  have hvar_f : qVar H β f = Real.exp (β * ω / 2) * ∑ i ∈ I_pos, ρ_eig (E i) * σ i ^ 2 := by
    have hgf : gibbsMat H β * f ∈ subspaceV H ω := by
      simpa [zero_add] using
        mem_subspaceV_mul ((mem_subspaceV_zero_iff_commute hH _).mpr (commute_gibbsMat_H H β)) hf
    have htr0 : (gibbsMat H β * f).trace = 0 := trace_eq_zero_of_mem_subspaceV hω hgf
    have hρ2_f : f * gibbsPow H β (1 / 2) =
        (Real.exp (β * ω / 2) : ℂ) • (gibbsPow H β (1 / 2) * f) := by
      rw [gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) ω hf, smul_smul,
        ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : β * ω / 2 + -β * (1 / 2) * ω = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul]
    have hkms : kmsInner H β f f =
        (Real.exp (β * ω / 2) : ℂ) * (gibbsMat H β * (f * fᴴ)).trace := by
      rw [kmsInner_def, Matrix.mul_assoc (gibbsPow H β (1 / 2)) f, hρ2_f, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
        gibbsPow_half_sq hH β, Matrix.mul_assoc]
    have htr_ffH : (gibbsMat H β * (f * fᴴ)).trace =
        ∑ i ∈ I_pos, ((ρ_eig (E i) * σ i ^ 2 : ℝ) : ℂ) := by
      rw [trace_eq_sum_inner_onb bU]
      have hterm : ∀ i : ι, ⟪bU i, Matrix.toEuclideanLin (gibbsMat H β * (f * fᴴ)) (bU i)⟫_ℂ =
          ((ρ_eig (E i) * σ i ^ 2 : ℝ) : ℂ) := fun i ↦ by
        have hmul : Matrix.toEuclideanLin (gibbsMat H β * (f * fᴴ)) (bU i) =
            Matrix.toEuclideanLin (gibbsMat H β) (Matrix.toEuclideanLin (f * fᴴ) (bU i)) := by
          simp
        rw [hmul, hffH_bU i, map_smul, hgibbs_bU i, smul_smul, inner_smul_right,
          hbU_inner i, mul_one]
        push_cast; ring
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ I_pos)]
      intro i _ hi
      have h0 : σ i = 0 := le_antisymm (not_lt.mp (by simpa [I_pos] using hi)) (hσ_nonneg i)
      simp [h0]
    rw [qVar_def, htr0, zero_mul, sub_zero, hkms, htr_ffH, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hvar_g : qVar H β (hermitianizationG β ω f) = Real.exp (β * ω / 2) *
      ((∑ i ∈ I_pos, ρ_eig (E i) * σ i ^ 2) - (∑ i ∈ I_pos, ρ_eig (E i) * σ i) ^ 2) := by
    let g := hermitianizationG β ω f
    have hg0 : g ∈ subspaceV H 0 := hermitianizationG_mem_subspaceV_zero hH β ω hf
    have hgH : gᴴ = g := (hermitianizationG_isHermitian β ω f).eq
    have hρ2_g : gibbsPow H β (1 / 2) * g = g * gibbsPow H β (1 / 2) := by
      simpa using gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) 0 hg0
    have hg_sq : g * g = (Real.exp (β * ω / 2) : ℂ) • (f * fᴴ) := by
      dsimp only [g]
      rw [hermitianizationG_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        CFC.sqrt_mul_sqrt_self (f * fᴴ) (Matrix.nonneg_iff_posSemidef.mpr hffH_psd),
        ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    have hkms : kmsInner H β g g =
        (Real.exp (β * ω / 2) : ℂ) * (gibbsMat H β * (f * fᴴ)).trace := by
      rw [kmsInner_def, hgH, Matrix.mul_assoc (gibbsPow H β (1 / 2)) g, ← hρ2_g,
        ← Matrix.mul_assoc (gibbsPow H β (1 / 2)), gibbsPow_half_sq hH β,
        Matrix.mul_assoc (gibbsMat H β) g g, hg_sq, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]
    have htr_ffH : ((gibbsMat H β * (f * fᴴ)).trace).re =
        ∑ i ∈ I_pos, ρ_eig (E i) * σ i ^ 2 := by
      rw [trace_eq_sum_inner_onb bU, Complex.re_sum]
      have hterm : ∀ i : ι,
          (⟪bU i, Matrix.toEuclideanLin (gibbsMat H β * (f * fᴴ)) (bU i)⟫_ℂ).re =
            ρ_eig (E i) * σ i ^ 2 := fun i ↦ by
        have hmul : Matrix.toEuclideanLin (gibbsMat H β * (f * fᴴ)) (bU i) =
            Matrix.toEuclideanLin (gibbsMat H β) (Matrix.toEuclideanLin (f * fᴴ) (bU i)) := by
          simp
        rw [hmul, hffH_bU i, map_smul, hgibbs_bU i, smul_smul, inner_smul_right,
          hbU_inner i, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ I_pos)]
      intro i _ hi
      have h0 : σ i = 0 := le_antisymm (not_lt.mp (by simpa [I_pos] using hi)) (hσ_nonneg i)
      simp [h0]
    have htr_g : (gibbsMat H β * g).trace =
        ((Real.exp (β * ω / 4) * ∑ i ∈ I_pos, ρ_eig (E i) * σ i : ℝ) : ℂ) := by
      dsimp only [g]
      rw [hermitianizationG_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_eq_sum_inner_onb bU]
      have hterm : ∀ i : ι, ⟪bU i, Matrix.toEuclideanLin (gibbsMat H β * S_g) (bU i)⟫_ℂ =
          ((ρ_eig (E i) * σ i : ℝ) : ℂ) := fun i ↦ by
        have hmul : Matrix.toEuclideanLin (gibbsMat H β * S_g) (bU i) =
            Matrix.toEuclideanLin (gibbsMat H β) (Matrix.toEuclideanLin S_g (bU i)) := by
          simp
        rw [hmul, hSgbU i, map_smul, hgibbs_bU i, smul_smul, inner_smul_right,
          hbU_inner i, mul_one]
        push_cast; ring
      have hSg_def : CFC.sqrt (f * fᴴ) = S_g := rfl
      rw [hSg_def]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ I_pos)]
      · push_cast; rfl
      · intro i _ hi
        have h0 : σ i = 0 := le_antisymm (not_lt.mp (by simpa [I_pos] using hi)) (hσ_nonneg i)
        simp [h0]
    rw [qVar_def, hgH, Complex.sub_re, hkms, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, htr_ffH, htr_g, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    have hexp : Real.exp (β * ω / 4) * Real.exp (β * ω / 4) = Real.exp (β * ω / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (β * ω / 2) * ∑ i ∈ I_pos, ρ_eig (E i) * σ i ^ 2 -
          (Real.exp (β * ω / 4) * ∑ i ∈ I_pos, ρ_eig (E i) * σ i) *
            (Real.exp (β * ω / 4) * ∑ i ∈ I_pos, ρ_eig (E i) * σ i)
        = Real.exp (β * ω / 2) * ∑ i ∈ I_pos, ρ_eig (E i) * σ i ^ 2 -
            (Real.exp (β * ω / 4) * Real.exp (β * ω / 4)) *
              (∑ i ∈ I_pos, ρ_eig (E i) * σ i) ^ 2 := by ring
      _ = _ := by rw [hexp]; ring
  have hholder : (1 - ∑ i ∈ I_pos, ρ_eig (E i)) * qVar H β f ≤
      qVar H β (hermitianizationG β ω f) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_pos (fun i ↦ Real.sqrt (ρ_eig (E i)))
      (fun i ↦ Real.sqrt (ρ_eig (E i)) * σ i)
    have h1 : (∑ i ∈ I_pos, Real.sqrt (ρ_eig (E i)) * (Real.sqrt (ρ_eig (E i)) * σ i)) =
        ∑ i ∈ I_pos, ρ_eig (E i) * σ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hρ_eig_pos (E i)).le]
    have h2 : (∑ i ∈ I_pos, Real.sqrt (ρ_eig (E i)) ^ 2) = ∑ i ∈ I_pos, ρ_eig (E i) := by
      refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hρ_eig_pos (E i)).le
    have h3 : (∑ i ∈ I_pos, (Real.sqrt (ρ_eig (E i)) * σ i) ^ 2) =
        ∑ i ∈ I_pos, ρ_eig (E i) * σ i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hρ_eig_pos (E i)).le]
    rw [h1, h2, h3] at hcs
    rw [hvar_f, hvar_g]
    have hexp_nn : 0 ≤ Real.exp (β * ω / 2) := (Real.exp_pos _).le
    calc (1 - ∑ i ∈ I_pos, ρ_eig (E i)) *
          (Real.exp (β * ω / 2) * ∑ i ∈ I_pos, ρ_eig (E i) * σ i ^ 2)
        = Real.exp (β * ω / 2) *
            ((∑ i ∈ I_pos, ρ_eig (E i) * σ i ^ 2) -
              (∑ i ∈ I_pos, ρ_eig (E i)) * ∑ i ∈ I_pos, ρ_eig (E i) * σ i ^ 2) := by ring
      _ ≤ Real.exp (β * ω / 2) *
            ((∑ i ∈ I_pos, ρ_eig (E i) * σ i ^ 2) - (∑ i ∈ I_pos, ρ_eig (E i) * σ i) ^ 2) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hcs _) hexp_nn
  exact ⟨U, E, σ, hUE, hσ_nonneg, hv_inner, hv_eig, hsum_ρu, hsum_ρv_le, hholder⟩

private lemma alternative_comparison_of_variances_nonneg {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {β ω : ℝ} (hπω : 0 ≤ β * ω) {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    (1 - Real.exp (-|β * ω|)) * qVar H β f ≤
      qVar H β (hermitianizationG β ω f) + qVar H β (hermitianizationH β ω f) := by
  by_cases hω : ω = 0
  · subst hω
    simp only [mul_zero, abs_zero, neg_zero, Real.exp_zero, sub_self, zero_mul]
    exact add_nonneg (qVar_nonneg hH β _) (qVar_nonneg hH β _)
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [qVar_def, kmsInner_def]
  obtain ⟨_, E, σ, _, _, _, _, _, hsum_ρv_le, hholder⟩ :=
    spectral_variance_setup hH β ω hω hf
  let I_pos := Finset.univ.filter fun i : ι ↦ 0 < σ i
  let ρ_eig : ℝ → ℝ := fun μ ↦ (gibbsPartition H β)⁻¹ * Real.exp (-β * μ)
  have hshift : ∀ i, ρ_eig (E i - ω) = Real.exp (β * ω) * ρ_eig (E i) := fun i ↦ by
    simp only [ρ_eig]
    have hexp : Real.exp (-β * (E i - ω)) = Real.exp (β * ω) * Real.exp (-β * E i) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hsum_u_le : ∑ i ∈ I_pos, ρ_eig (E i) ≤ Real.exp (-|β * ω|) := by
    have h1 : Real.exp (β * ω) * ∑ i ∈ I_pos, ρ_eig (E i) ≤ 1 := by
      rw [Finset.mul_sum]
      simpa only [← hshift] using hsum_ρv_le
    have h2 : ∑ i ∈ I_pos, ρ_eig (E i) ≤ Real.exp (-(β * ω)) := by
      rw [Real.exp_neg]
      simpa only [mul_one] using (le_inv_mul_iff₀ (Real.exp_pos (β * ω))).mpr h1
    rwa [abs_of_nonneg hπω]
  have h1 : (1 - Real.exp (-|β * ω|)) * qVar H β f ≤
      (1 - ∑ i ∈ I_pos, ρ_eig (E i)) * qVar H β f :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hsum_u_le 1) (qVar_nonneg hH β f)
  linarith [h1, hholder, qVar_nonneg hH β (hermitianizationH β ω f)]

/-- Alternative comparison of variances (`lem:alternative comparison of variances`,
`general_comparison_theorem.tex:323-338`):
$(1 - e^{-|\beta\omega|}) \mathrm{Var}_\rho(f) \le \mathrm{Var}_\rho(g) + \mathrm{Var}_\rho(h)$
for every $f \in V_\omega$. -/
theorem lem_alternative_comparison_of_variances {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β ω : ℝ) {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    (1 - Real.exp (-|β * ω|)) * qVar H β f ≤
      qVar H β (hermitianizationG β ω f) + qVar H β (hermitianizationH β ω f) := by
  by_cases hπω : 0 ≤ β * ω
  · exact alternative_comparison_of_variances_nonneg hH hπω hf
  · have hneg : 0 ≤ β * (-ω) := by linarith
    have h := alternative_comparison_of_variances_nonneg hH hneg (conjTranspose_mem_subspaceV hf)
    rw [qVar_conjTranspose hH β f, hermitianizationG_conjTranspose_neg,
      hermitianizationH_conjTranspose_neg, add_comm] at h
    simpa [mul_neg, abs_neg] using h

private lemma hasAPWithStep_neg {S : Set ℝ} {n : ℕ} {ω : ℝ} (h : HasAPWithStep S n ω) :
    HasAPWithStep S n (-ω) := by
  rw [hasAPWithStep_iff] at h ⊢
  rcases n with _ | m
  · exact ⟨0, fun k ↦ Fin.elim0 k⟩
  · obtain ⟨a, ha⟩ := h
    refine ⟨a + (m : ℝ) * ω, fun k ↦ ?_⟩
    have hk : ((k.rev : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
      rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub (Nat.le_of_lt_succ k.2)]
    have heq : a + (m : ℝ) * ω + (k : ℝ) * (-ω) = a + (k.rev : ℝ) * ω := by
      rw [hk]; ring
    rw [heq]
    exact ha k.rev

private lemma hasAPWithStep_neg_iff (S : Set ℝ) (n : ℕ) (ω : ℝ) :
    HasAPWithStep S n (-ω) ↔ HasAPWithStep S n ω :=
  ⟨fun h ↦ by simpa using hasAPWithStep_neg h, hasAPWithStep_neg⟩

private lemma comparison_of_variances_nonneg [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {β ω : ℝ} (hπω : 0 ≤ β * ω) (hω : ω ≠ 0) {D : ℕ}
    (hAP : ¬ HasAPWithStep (specFinset H : Set ℝ) (D + 1) ω)
    {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    qVar H β f ≤ (D : ℝ) * (qVar H β (hermitianizationG β ω f) +
      qVar H β (hermitianizationH β ω f)) := by
  obtain ⟨U, E, σ, hUE, _, hv_inner, hv_eig, hsum_ρu, _, hholder⟩ :=
    spectral_variance_setup hH β ω hω hf
  let bU : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) :=
    (EuclideanSpace.basisFun ι ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
  let I_pos := Finset.univ.filter fun i : ι ↦ 0 < σ i
  let ρ_eig : ℝ → ℝ := fun μ ↦ (gibbsPartition H β)⁻¹ * Real.exp (-β * μ)
  let v : ι → EuclideanSpace ℂ ι := fun i ↦ ((σ i : ℂ)⁻¹) • Matrix.toEuclideanLin fᴴ (bU i)
  have hD_pos : 1 ≤ D := by
    by_contra hD0
    have hD_eq : D = 0 := by omega
    subst hD_eq
    apply hAP
    rw [hasAPWithStep_iff]
    refine ⟨hH.eigenvalues (Classical.arbitrary ι), fun k ↦ ?_⟩
    simpa [Fin.eq_zero k] using (mem_specFinset_iff hH _).mpr ⟨_, rfl⟩
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_ge_one : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
  have hH_eq := eq_conj_diagonal_of_isEigenbasisOf hUE
  have hHbU := toEuclideanLin_conj_diagonal U E H hH_eq
  have hE_spec : ∀ i : ι, E i ∈ specFinset H := fun i ↦ by
    by_contra hnot
    have hp := eigenspaceProj_eq_zero_of_notMem hnot
    rw [eigenspaceProj_eq_eigenbasis hUE (E i)] at hp
    have htr : (eigenspaceProj H (E i)).trace = 0 := by
      rw [eigenspaceProj_eq_eigenbasis hUE (E i), hp, Matrix.trace_zero]
    have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp U.2
    rw [eigenspaceProj_eq_eigenbasis hUE (E i), Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hUhU, Matrix.one_mul, Matrix.trace_diagonal] at htr
    have hre := congrArg Complex.re htr
    rw [Complex.re_sum, Complex.zero_re] at hre
    have hge : 1 ≤ ∑ j : ι, (if E j = E i then (1 : ℂ) else 0).re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, Complex.one_re]
      have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, (if E j = E i then (1 : ℂ) else 0).re :=
        Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
      linarith
    linarith
  let m : ℝ → ℕ := fun α ↦ (Finset.univ.filter fun i : ι ↦ E i = α).card
  let r : ℝ → ℕ := fun α ↦ (I_pos.filter fun i : ι ↦ E i = α).card
  have hr_le_m : ∀ α, r α ≤ m α := fun α ↦
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I_pos))
  have hr_le_m_shift : ∀ α, r α ≤ m (α - ω) := fun α ↦ by
    let Sα := I_pos.filter fun i : ι ↦ E i = α
    let Tα := Finset.univ.filter fun j : ι ↦ E j = α - ω
    let L : EuclideanSpace ℂ ι →ₗ[ℂ] (Tα → ℂ) :=
      { toFun := fun x j ↦ ⟪bU j.1, x⟫_ℂ
        map_add' := fun x y ↦ by ext j; simp [inner_add_right]
        map_smul' := fun c x ↦ by ext j; simp [inner_smul_right] }
    have hli : LinearIndependent ℂ (fun i : Sα ↦ L (v i.1)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i₀
      let x : EuclideanSpace ℂ ι := ∑ i : Sα, c i • v i.1
      have hLx : L x = 0 := by
        simpa [x, map_sum, map_smul] using hc
      have hx_eig : Matrix.toEuclideanLin H x = ((α - ω : ℝ) : ℂ) • x := by
        simp only [x, map_sum, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_mem := (Finset.mem_filter.mp i.2).1
        have hi_eq := (Finset.mem_filter.mp i.2).2
        rw [hv_eig i.1 hi_mem, hi_eq, smul_comm]
      have hinner0 : ∀ j : ι, ⟪bU j, x⟫_ℂ = 0 := fun j ↦ by
        by_cases hj : E j = α - ω
        · exact congrFun hLx ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        · have h1 : ⟪bU j, Matrix.toEuclideanLin H x⟫_ℂ = ((α - ω : ℝ) : ℂ) * ⟪bU j, x⟫_ℂ := by
            rw [hx_eig, inner_smul_right]
          have h2 : ⟪bU j, Matrix.toEuclideanLin H x⟫_ℂ = (E j : ℂ) * ⟪bU j, x⟫_ℂ := by
            rw [← Matrix.toEuclideanCLM_apply H, ← ContinuousLinearMap.adjoint_inner_left,
              Matrix.adjoint_toEuclideanCLM, hH.eq, Matrix.toEuclideanCLM_apply, hHbU j,
              inner_smul_left, Complex.conj_ofReal]
          have heq : (E j : ℂ) * ⟪bU j, x⟫_ℂ = ((α - ω : ℝ) : ℂ) * ⟪bU j, x⟫_ℂ := h2.symm.trans h1
          have hdiff : ((E j - (α - ω) : ℝ) : ℂ) * ⟪bU j, x⟫_ℂ = 0 := by
            push_cast at heq ⊢; rw [sub_mul, heq, sub_self]
          exact (mul_eq_zero.mp hdiff).resolve_left
            (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hj))
      have hx0 : x = 0 := by
        rw [← bU.sum_repr' x]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hinner0 j, zero_smul]
      have hi₀_mem := (Finset.mem_filter.mp i₀.2).1
      have hdot := congrArg (fun y ↦ ⟪v i₀.1, y⟫_ℂ) hx0
      rw [inner_zero_right] at hdot
      have hsum_c : (∑ i : Sα, ⟪v i₀.1, c i • v i.1⟫_ℂ) = c i₀ := by
        rw [Finset.sum_eq_single i₀]
        · rw [inner_smul_right, hv_inner i₀.1 hi₀_mem i₀.1 hi₀_mem]
          simp
        · intro i _ hne
          have hne' : i₀.1 ≠ i.1 := fun h ↦ hne.symm (Subtype.ext h)
          rw [inner_smul_right, hv_inner i₀.1 hi₀_mem i.1 (Finset.mem_filter.mp i.2).1]
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
      dsimp only [x] at hdot
      rw [inner_sum, hsum_c] at hdot
      exact hdot
    have hcard := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at hcard
    exact hcard
  let Q : Finset ℝ := I_pos.image E
  let Starts : Finset ℝ := Q.filter fun s ↦ s + ω ∉ Q
  have hQ_sub : Q ⊆ specFinset H := fun α hα ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα
    exact hE_spec i
  have hshift_spec : ∀ α ∈ Q, α - ω ∈ specFinset H := fun α hα ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hα
    have hr1 : 1 ≤ r (E i) := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    have hm1 : 1 ≤ m (E i - ω) := hr1.trans (hr_le_m_shift (E i))
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hm1
    rw [← (Finset.mem_filter.mp hj).2]
    exact hE_spec j
  have hstep_inj : ∀ s : ℝ, Function.Injective (fun k : ℕ ↦ s - (k : ℝ) * ω) := fun s k₁ k₂ h ↦ by
    have h1 : ((k₁ : ℝ) - (k₂ : ℝ)) * ω = 0 := by linarith
    exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hω))
  have hexit_ne : ∀ s : ℝ,
      ((Finset.range (Q.card + 2)).filter
        fun k : ℕ ↦ 1 ≤ k ∧ s - (k : ℝ) * ω ∉ Q).Nonempty := by
    intro s
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    have hsub : (Finset.Icc 1 (Q.card + 1)).image (fun k : ℕ ↦ s - (k : ℝ) * ω) ⊆ Q := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_Icc] at hk
      by_contra hnot
      have hmem : k ∈ (Finset.range (Q.card + 2)).filter
          (fun k : ℕ ↦ 1 ≤ k ∧ s - (k : ℝ) * ω ∉ Q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk.1, hnot⟩
      rw [hnone] at hmem; simp at hmem
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (hstep_inj s), Nat.card_Icc] at hcard
    omega
  let d : ℝ → ℕ := fun s ↦
    ((Finset.range (Q.card + 2)).filter
      fun k : ℕ ↦ 1 ≤ k ∧ s - (k : ℝ) * ω ∉ Q).min' (hexit_ne s)
  have hd_mem : ∀ s, d s ∈ (Finset.range (Q.card + 2)).filter
      (fun k : ℕ ↦ 1 ≤ k ∧ s - (k : ℝ) * ω ∉ Q) := fun s ↦ Finset.min'_mem _ (hexit_ne s)
  have hd_pos : ∀ s, 1 ≤ d s := fun s ↦ (Finset.mem_filter.mp (hd_mem s)).2.1
  have hd_exit : ∀ s, s - (d s : ℝ) * ω ∉ Q := fun s ↦ (Finset.mem_filter.mp (hd_mem s)).2.2
  have hd_lt_mem : ∀ {s : ℝ}, s ∈ Q → ∀ {k : ℕ}, k < d s → s - (k : ℝ) * ω ∈ Q := by
    intro s hs k hk
    rcases k with _ | k'
    · simpa using hs
    · by_contra hnot
      have hlt_range : k' + 1 < Q.card + 2 :=
        hk.trans (Finset.mem_range.mp (Finset.mem_filter.mp (hd_mem s)).1)
      let D_set := (Finset.range (Q.card + 2)).filter
        fun k : ℕ ↦ 1 ≤ k ∧ s - (k : ℝ) * ω ∉ Q
      have hle := D_set.min'_le (k' + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt_range, Nat.succ_pos _, hnot⟩)
      change d s ≤ k' + 1 at hle
      omega
  have hd_exit_spec : ∀ {s : ℝ}, s ∈ Q → s - (d s : ℝ) * ω ∈ specFinset H := fun {s} hs ↦ by
    have h1 := hd_pos s
    have hprev : s - ((d s - 1 : ℕ) : ℝ) * ω ∈ Q := hd_lt_mem hs (by omega)
    have hshift_eq : (s - ((d s - 1 : ℕ) : ℝ) * ω) - ω = s - (d s : ℝ) * ω := by
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [← hshift_eq]
    exact hshift_spec _ hprev
  have hd_le_D : ∀ {s : ℝ}, s ∈ Q → d s + 1 ≤ D := fun {s} hs ↦ by
    by_contra hgt
    have hle : D + 1 ≤ d s + 1 := by omega
    apply hAP
    rw [hasAPWithStep_iff]
    refine ⟨s - (d s : ℝ) * ω, fun k ↦ ?_⟩
    have hk_le : k.1 ≤ d s := by omega
    have heq : s - (d s : ℝ) * ω + (k : ℝ) * ω = s - ((d s - k.1 : ℕ) : ℝ) * ω := by
      rw [Nat.cast_sub hk_le]; ring
    rw [heq]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, Nat.sub_zero]; exact hd_exit_spec hs
    · exact hQ_sub (hd_lt_mem hs (by omega))
  let chain : ℝ → Finset ℝ :=
    fun s ↦ (Finset.range (d s)).image fun k : ℕ ↦ s - (k : ℝ) * ω
  let extChain : ℝ → Finset ℝ :=
    fun s ↦ (Finset.range (d s + 1)).image fun k : ℕ ↦ s - (k : ℝ) * ω
  have hQ_cov : Q = Starts.biUnion chain := by
    apply Finset.Subset.antisymm
    · intro x hx
      have hup_ne : ((Finset.range (Q.card + 1)).filter
          fun k : ℕ ↦ x + ((k + 1 : ℕ) : ℝ) * ω ∉ Q).Nonempty := by
        by_contra hnone
        rw [Finset.not_nonempty_iff_eq_empty] at hnone
        have hinj : Function.Injective (fun k : ℕ ↦ x + ((k + 1 : ℕ) : ℝ) * ω) :=
          fun k₁ k₂ h ↦ by
            simp only [Nat.cast_add, Nat.cast_one] at h
            have h1 : (((k₁ : ℝ) + 1) - ((k₂ : ℝ) + 1)) * ω = 0 := by linarith
            have h2 : (k₁ : ℝ) = (k₂ : ℝ) := by linarith [(mul_eq_zero.mp h1).resolve_right hω]
            exact Nat.cast_injective h2
        have hsub : (Finset.range (Q.card + 1)).image
            (fun k : ℕ ↦ x + ((k + 1 : ℕ) : ℝ) * ω) ⊆ Q := by
          intro y hy
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
          by_contra hnot
          have hmem : k ∈ (Finset.range (Q.card + 1)).filter
              (fun k : ℕ ↦ x + ((k + 1 : ℕ) : ℝ) * ω ∉ Q) :=
            Finset.mem_filter.mpr ⟨hk, hnot⟩
          rw [hnone] at hmem; simp at hmem
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
        omega
      let T_up := (Finset.range (Q.card + 1)).filter
        fun k : ℕ ↦ x + ((k + 1 : ℕ) : ℝ) * ω ∉ Q
      let k₀ := T_up.min' hup_ne
      have hk₀_mem := Finset.min'_mem _ hup_ne
      have hk₀_le : ∀ j ≤ k₀, x + (j : ℝ) * ω ∈ Q := fun j hj ↦ by
        rcases j with _ | j'
        · simpa using hx
        · by_contra hnot
          have hlt_range : j' < Q.card + 1 :=
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self j') hj).trans
              (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1)
          have hle := T_up.min'_le j' (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hlt_range, hnot⟩)
          omega
      let s := x + (k₀ : ℝ) * ω
      have hsQ : s ∈ Q := hk₀_le k₀ le_rfl
      have hs_start : s ∈ Starts := by
        refine Finset.mem_filter.mpr ⟨hsQ, ?_⟩
        have hnot := (Finset.mem_filter.mp hk₀_mem).2
        have heq : s + ω = x + ((k₀ + 1 : ℕ) : ℝ) * ω := by
          simp only [s, Nat.cast_add, Nat.cast_one]; ring
        rwa [heq]
      have hk₀_lt : k₀ < d s := by
        by_contra hge
        have hds_le : d s ≤ k₀ := by omega
        have hmem := hk₀_le (k₀ - d s) (Nat.sub_le k₀ (d s))
        have heq : x + ((k₀ - d s : ℕ) : ℝ) * ω = s - (d s : ℝ) * ω := by
          rw [Nat.cast_sub hds_le]; simp only [s]; ring
        rw [heq] at hmem
        exact hd_exit s hmem
      refine Finset.mem_biUnion.mpr ⟨s, hs_start,
        Finset.mem_image.mpr ⟨k₀, Finset.mem_range.mpr hk₀_lt, ?_⟩⟩
      simp only [s]; ring
    · intro y hy
      obtain ⟨s, hs, hy_chain⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy_chain
      exact hd_lt_mem (Finset.mem_filter.mp hs).1 (Finset.mem_range.mp hk)
  have hext_disj : (Starts : Set ℝ).PairwiseDisjoint extChain := by
    intro s₁ hs₁ s₂ hs₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hy₂
    rw [Finset.mem_range] at hk₁ hk₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hs₁_mem := hd_lt_mem (Finset.mem_filter.mp hs₂).1 (k := k₂ - k₁ - 1) (by omega)
      have heq' : s₂ - ((k₂ - k₁ - 1 : ℕ) : ℝ) * ω = s₁ + ω := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; linarith
      rw [heq'] at hs₁_mem
      exact (Finset.mem_filter.mp hs₁).2 hs₁_mem
    · exact hne (by linarith)
    · have hs₂_mem := hd_lt_mem (Finset.mem_filter.mp hs₁).1 (k := k₁ - k₂ - 1) (by omega)
      have heq' : s₁ - ((k₁ - k₂ - 1 : ℕ) : ℝ) * ω = s₂ + ω := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; linarith
      rw [heq'] at hs₂_mem
      exact (Finset.mem_filter.mp hs₂).2 hs₂_mem
  have hchain_disj : (Starts : Set ℝ).PairwiseDisjoint chain := fun s₁ hs₁ s₂ hs₂ hne ↦
    (hext_disj hs₁ hs₂ hne).mono
      (Finset.image_subset_image (Finset.range_mono (Nat.le_succ _)))
      (Finset.image_subset_image (Finset.range_mono (Nat.le_succ _)))
  have hext_sub : Starts.biUnion extChain ⊆ specFinset H := by
    intro y hy
    obtain ⟨s, hs, hy_ext⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy_ext
    rw [Finset.mem_range] at hk
    by_cases hkd : k = d s
    · subst hkd; exact hd_exit_spec (Finset.mem_filter.mp hs).1
    · exact hQ_sub (hd_lt_mem (Finset.mem_filter.mp hs).1 (by omega))
  have hρ_eig_pos : ∀ μ, 0 < ρ_eig μ := fun μ ↦
    mul_pos (inv_pos.mpr (gibbsPartition_pos hH β)) (Real.exp_pos _)
  have hchain_bound : ∀ s ∈ Starts,
      (1 / (D : ℝ)) * ∑ α ∈ extChain s, (m α : ℝ) * ρ_eig α ≤
        (∑ α ∈ extChain s, (m α : ℝ) * ρ_eig α) - ∑ α ∈ chain s, (r α : ℝ) * ρ_eig α := by
    intro s hs
    have hsQ : s ∈ Q := (Finset.mem_filter.mp hs).1
    let α_s : ℕ → ℝ := fun j ↦ s - (j : ℝ) * ω
    let w : ℕ → ℝ := fun j ↦ (m (α_s j) : ℝ) * ρ_eig (α_s j)
    have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ mul_nonneg (Nat.cast_nonneg _) (hρ_eig_pos _).le
    have hsum_ext : ∑ α ∈ extChain s, (m α : ℝ) * ρ_eig α = ∑ j ∈ Finset.range (d s + 1), w j :=
      Finset.sum_image (fun j₁ _ j₂ _ h ↦ hstep_inj s h)
    have hsum_ch : ∑ α ∈ chain s, (r α : ℝ) * ρ_eig α =
        ∑ j ∈ Finset.range (d s), (r (α_s j) : ℝ) * ρ_eig (α_s j) :=
      Finset.sum_image (fun j₁ _ j₂ _ h ↦ hstep_inj s h)
    rw [hsum_ext, hsum_ch]
    obtain ⟨jStar, hjStar_mem, hjStar_max⟩ :=
      Finset.exists_max_image (Finset.range (d s + 1)) w ⟨0, by simp⟩
    let φ : ℕ → ℕ := fun j ↦ if j < jStar then j else j + 1
    have hφ_inj : Set.InjOn φ (Finset.range (d s)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only [φ] at heq
      split_ifs at heq with h1 h2 h2 <;> omega
    have hφ_maps : ∀ j ∈ Finset.range (d s), φ j ∈ (Finset.range (d s + 1)).erase jStar := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_erase, Finset.mem_range]
      dsimp only [φ]
      split_ifs with h1 <;> omega
    have hterm_le : ∀ j ∈ Finset.range (d s), (r (α_s j) : ℝ) * ρ_eig (α_s j) ≤ w (φ j) := by
      intro j hj
      dsimp only [φ]
      split_ifs with h1
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr_le_m (α_s j))) (hρ_eig_pos _).le
      · have hrm : (r (α_s j) : ℝ) ≤ (m (α_s (j + 1)) : ℝ) := by
          have heq : α_s (j + 1) = α_s j - ω := by
            simp only [α_s, Nat.cast_add, Nat.cast_one]; ring
          rw [heq]; exact Nat.cast_le.mpr (hr_le_m_shift (α_s j))
        have hρ_le : ρ_eig (α_s j) ≤ ρ_eig (α_s (j + 1)) := by
          simp only [ρ_eig, α_s, Nat.cast_add, Nat.cast_one]
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (gibbsPartition_pos hH β)).le
          exact Real.exp_le_exp.mpr (by linarith)
        exact mul_le_mul hrm hρ_le (hρ_eig_pos _).le (Nat.cast_nonneg _)
    have hsum_r_le : (∑ j ∈ Finset.range (d s), (r (α_s j) : ℝ) * ρ_eig (α_s j)) ≤
        (∑ j ∈ Finset.range (d s + 1), w j) - w jStar := by
      calc ∑ j ∈ Finset.range (d s), (r (α_s j) : ℝ) * ρ_eig (α_s j)
          ≤ ∑ j ∈ Finset.range (d s), w (φ j) := Finset.sum_le_sum hterm_le
        _ = ∑ k ∈ (Finset.range (d s)).image φ, w k :=
          (Finset.sum_image (fun x hx y hy h ↦ hφ_inj hx hy h)).symm
        _ ≤ ∑ k ∈ (Finset.range (d s + 1)).erase jStar, w k :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk; exact hφ_maps j hj)
            (fun k _ _ ↦ hw_nn k)
        _ = (∑ k ∈ Finset.range (d s + 1), w k) - w jStar :=
          eq_sub_of_add_eq (Finset.sum_erase_add (Finset.range (d s + 1)) w hjStar_mem)
    have hmax_le : (1 / (D : ℝ)) * ∑ k ∈ Finset.range (d s + 1), w k ≤ w jStar := by
      have h1 : ∑ k ∈ Finset.range (d s + 1), w k ≤ (d s + 1 : ℝ) * w jStar := by
        calc ∑ k ∈ Finset.range (d s + 1), w k
            ≤ ∑ _k ∈ Finset.range (d s + 1), w jStar :=
              Finset.sum_le_sum fun k hk ↦ hjStar_max k hk
          _ = (d s + 1 : ℝ) * w jStar := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      have h2 : (d s + 1 : ℝ) * w jStar ≤ (D : ℝ) * w jStar :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le_D hsQ) (hw_nn jStar)
      rw [one_div, inv_mul_le_iff₀ hD_pos_r]
      exact h1.trans h2
    linarith
  have hfib_spec : ∑ α ∈ specFinset H, (m α : ℝ) * ρ_eig α = 1 := by
    have h1 : ∑ i : ι, ρ_eig (E i) =
        ∑ α ∈ specFinset H, ∑ _i ∈ Finset.univ.filter (fun i ↦ E i = α), ρ_eig α := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hE_spec i) (fun i ↦ ρ_eig (E i))]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    simp_rw [Finset.sum_const, nsmul_eq_mul] at h1
    rw [← h1, hsum_ρu]
  have hfib_Q : ∑ α ∈ Q, (r α : ℝ) * ρ_eig α = ∑ i ∈ I_pos, ρ_eig (E i) := by
    have h1 : ∑ i ∈ I_pos, ρ_eig (E i) =
        ∑ α ∈ Q, ∑ _i ∈ I_pos.filter (fun i ↦ E i = α), ρ_eig α := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem E hi)
        (fun i ↦ ρ_eig (E i))]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    simp_rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.symm
  have hrem_ge : (1 / (D : ℝ)) * ∑ α ∈ specFinset H \ Starts.biUnion extChain,
      (m α : ℝ) * ρ_eig α ≤
      ∑ α ∈ specFinset H \ Starts.biUnion extChain, (m α : ℝ) * ρ_eig α := by
    refine mul_le_of_le_one_left
      (Finset.sum_nonneg fun α _ ↦ mul_nonneg (Nat.cast_nonneg _) (hρ_eig_pos _).le) ?_
    rw [one_div]
    exact inv_le_one_of_one_le₀ hD_ge_one
  have hcomb : (1 / (D : ℝ)) ≤ 1 - ∑ i ∈ I_pos, ρ_eig (E i) := by
    have hsum_s : (1 / (D : ℝ)) * ∑ s ∈ Starts, ∑ α ∈ extChain s, (m α : ℝ) * ρ_eig α ≤
        (∑ s ∈ Starts, ∑ α ∈ extChain s, (m α : ℝ) * ρ_eig α) -
          ∑ s ∈ Starts, ∑ α ∈ chain s, (r α : ℝ) * ρ_eig α := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum hchain_bound
    have htot := add_le_add hrem_ge hsum_s
    have hLHS :
        (1 / (D : ℝ)) * ∑ α ∈ specFinset H \ Starts.biUnion extChain, (m α : ℝ) * ρ_eig α +
          (1 / (D : ℝ)) * ∑ s ∈ Starts, ∑ α ∈ extChain s, (m α : ℝ) * ρ_eig α =
        1 / (D : ℝ) := by
      rw [← mul_add, ← Finset.sum_biUnion hext_disj, Finset.sum_sdiff hext_sub, hfib_spec,
        mul_one]
    have hRHS :
        (∑ α ∈ specFinset H \ Starts.biUnion extChain, (m α : ℝ) * ρ_eig α) +
          ((∑ s ∈ Starts, ∑ α ∈ extChain s, (m α : ℝ) * ρ_eig α) -
            ∑ s ∈ Starts, ∑ α ∈ chain s, (r α : ℝ) * ρ_eig α) =
        1 - ∑ i ∈ I_pos, ρ_eig (E i) := by
      rw [← Finset.sum_biUnion hext_disj, ← Finset.sum_biUnion hchain_disj, ← hQ_cov, hfib_Q]
      have h1 : (∑ α ∈ specFinset H \ Starts.biUnion extChain, (m α : ℝ) * ρ_eig α) +
          ∑ α ∈ Starts.biUnion extChain, (m α : ℝ) * ρ_eig α = 1 := by
        rw [Finset.sum_sdiff hext_sub, hfib_spec]
      linarith
    linarith
  have hle_D : (1 / (D : ℝ)) * qVar H β f ≤ qVar H β (hermitianizationG β ω f) :=
    (mul_le_mul_of_nonneg_right hcomb (qVar_nonneg hH β f)).trans hholder
  have hfinal : qVar H β f ≤ (D : ℝ) * qVar H β (hermitianizationG β ω f) := by
    rw [one_div, inv_mul_le_iff₀ hD_pos_r] at hle_D
    exact hle_D
  exact hfinal.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (qVar_nonneg hH β _)) hD_pos_r.le)

/-- Comparison of variances (`thm:comparison of variances`,
`general_comparison_theorem.tex:155-242`): if $\omega \neq 0$ and $\mathrm{spec}(H)$ contains no
$(D+1)$-term arithmetic progression with step $\omega$, then
$\mathrm{Var}_\rho(f) \le D(\mathrm{Var}_\rho(g) + \mathrm{Var}_\rho(h))$ for every
$f \in V_\omega$. -/
theorem thm_comparison_of_variances {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β ω : ℝ) (hω : ω ≠ 0) {D : ℕ}
    (hAP : ¬ HasAPWithStep (specFinset H : Set ℝ) (D + 1) ω)
    {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    qVar H β f ≤ (D : ℝ) * (qVar H β (hermitianizationG β ω f) +
      qVar H β (hermitianizationH β ω f)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [qVar_def, kmsInner_def]
  by_cases hπω : 0 ≤ β * ω
  · exact comparison_of_variances_nonneg hH hπω hω hAP hf
  · have hneg : 0 ≤ β * (-ω) := by linarith
    have hAP_neg : ¬ HasAPWithStep (specFinset H : Set ℝ) (D + 1) (-ω) :=
      fun h ↦ hAP ((hasAPWithStep_neg_iff _ _ _).mp h)
    have h := comparison_of_variances_nonneg hH hneg (neg_ne_zero.mpr hω) hAP_neg
      (conjTranspose_mem_subspaceV hf)
    rw [qVar_conjTranspose hH β f, hermitianizationG_conjTranspose_neg,
      hermitianizationH_conjTranspose_neg, add_comm] at h
    exact h

end VarianceComparison

section SpectralGapComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Subspace spectral-gap comparison (`thm:compare spectral gap V omega and V 0`,
`intro.tex:170-176`, `general_comparison_theorem.tex:339-345`):
for $\omega \neq 0$, if $\mathrm{spec}(H)$ contains no $(D+1)$-term arithmetic progression with
step $\omega$, then
$\frac{1}{2} \max(D^{-1}, 1 - e^{-|\beta\omega|})\, \lambda_{\mathcal{L},0} \le
\lambda_{\mathcal{L},\omega}$. -/
theorem thm_compare_spectral_gap_Vomega_and_V0 {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) {ω : ℝ}
    (hω : ω ≠ 0) {D : ℕ}
    (hAP : ¬ HasAPWithStep (specFinset H : Set ℝ) (D + 1) ω) :
    ENNReal.ofReal ((1 / 2 : ℝ) * max ((D : ℝ)⁻¹) (1 - Real.exp (-|β * ω|))) *
        subspaceSpectralGap H β G S_set 0 ≤
      subspaceSpectralGap H β G S_set ω := by
  let c : ℝ := (1 / 2 : ℝ) * max ((D : ℝ)⁻¹) (1 - Real.exp (-|β * ω|))
  have hc_nn : 0 ≤ c :=
    mul_nonneg (by positivity) (le_max_of_le_left (inv_nonneg.mpr (Nat.cast_nonneg D)))
  conv_rhs => rw [subspaceSpectralGap_def]
  refine le_iInf fun f_sub ↦ ?_
  rcases f_sub with ⟨f, hf⟩
  by_cases hf_pos : 0 < qVar H β f
  · have hD_pos : 0 < D := by
      rcases isEmpty_or_nonempty ι with _ | _
      · have h0 : qVar H β f = 0 := by simp [qVar_def, kmsInner_def]
        linarith
      · by_contra hD0
        have hD_eq : D = 0 := by omega
        subst hD_eq
        apply hAP
        rw [hasAPWithStep_iff]
        refine ⟨hSetup.isHermitian.eigenvalues (Classical.arbitrary ι), fun k ↦ ?_⟩
        simpa [Fin.eq_zero k] using (mem_specFinset_iff hSetup.isHermitian _).mpr ⟨_, rfl⟩
    have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    let g := hermitianizationG β ω f
    let h := hermitianizationH β ω f
    have hg0 : g ∈ subspaceV H 0 := hermitianizationG_mem_subspaceV_zero hSetup.isHermitian β ω hf
    have hh0 : h ∈ subspaceV H 0 := hermitianizationH_mem_subspaceV_zero hSetup.isHermitian β ω hf
    have hvar_D : (D : ℝ)⁻¹ * qVar H β f ≤ qVar H β g + qVar H β h := by
      have h1 := thm_comparison_of_variances hSetup.isHermitian β ω hω hAP hf
      rwa [← inv_mul_le_iff₀ hD_pos_r] at h1
    have hvar_alt : (1 - Real.exp (-|β * ω|)) * qVar H β f ≤ qVar H β g + qVar H β h :=
      lem_alternative_comparison_of_variances hSetup.isHermitian β ω hf
    have hvar_max : (2 * c) * qVar H β f ≤ qVar H β g + qVar H β h := by
      have heq : 2 * c = max ((D : ℝ)⁻¹) (1 - Real.exp (-|β * ω|)) := by simp only [c]; ring
      rw [heq, max_mul_of_nonneg _ _ hf_pos.le]
      exact max_le hvar_D hvar_alt
    have hc_pos : 0 < 2 * c :=
      lt_of_lt_of_le (inv_pos.mpr hD_pos_r) (by simp only [c]; ring_nf; exact le_max_left _ _)
    have hgh_pos : 0 < qVar H β g + qVar H β h := lt_of_lt_of_le (mul_pos hc_pos hf_pos) hvar_max
    let gap0 := subspaceSpectralGap H β G S_set 0
    have hgap0_ne_top : gap0 ≠ ⊤ := by
      have hdisj : 0 < qVar H β g ∨ 0 < qVar H β h := by
        rcases lt_or_ge 0 (qVar H β g) with hg_pos | hg_le
        · exact Or.inl hg_pos
        · exact Or.inr (by linarith)
      rcases hdisj with hg_pos | hh_pos
      · have hlt : rayleighQuotient H β G S_set g < ⊤ := by
          simp only [rayleighQuotient_def, hg_pos, ↓reduceIte]; exact ENNReal.ofReal_lt_top
        exact ne_top_of_le_ne_top hlt.ne (by
          dsimp only [gap0]; rw [subspaceSpectralGap_def]
          exact iInf_le (fun ψ : subspaceV H 0 ↦ rayleighQuotient H β G S_set ψ.1) ⟨g, hg0⟩)
      · have hlt : rayleighQuotient H β G S_set h < ⊤ := by
          simp only [rayleighQuotient_def, hh_pos, ↓reduceIte]; exact ENNReal.ofReal_lt_top
        exact ne_top_of_le_ne_top hlt.ne (by
          dsimp only [gap0]; rw [subspaceSpectralGap_def]
          exact iInf_le (fun ψ : subspaceV H 0 ↦ rayleighQuotient H β G S_set ψ.1) ⟨h, hh0⟩)
    have hbound : ∀ {φ : Matrix ι ι ℂ}, φ ∈ subspaceV H 0 →
        gap0.toReal * qVar H β φ ≤ dirichletForm H β G S_set φ := fun {φ} hφ ↦ by
      by_cases hφ_pos : 0 < qVar H β φ
      · have hle : gap0 ≤ rayleighQuotient H β G S_set φ := by
          dsimp only [gap0]; rw [subspaceSpectralGap_def]
          exact iInf_le (fun ψ : subspaceV H 0 ↦ rayleighQuotient H β G S_set ψ.1) ⟨φ, hφ⟩
        simp only [rayleighQuotient_def, hφ_pos, ↓reduceIte] at hle
        rw [← ENNReal.ofReal_toReal hgap0_ne_top,
          ENNReal.ofReal_le_ofReal_iff (div_nonneg (dirichletForm_nonneg hSetup φ) hφ_pos.le)]
          at hle
        exact (le_div_iff₀ hφ_pos).mp hle
      · have hφ0 : qVar H β φ = 0 :=
          le_antisymm (not_lt.mp hφ_pos) (qVar_nonneg hSetup.isHermitian β φ)
        rw [hφ0, mul_zero]; exact dirichletForm_nonneg hSetup φ
    have hE_sum : gap0.toReal * (qVar H β g + qVar H β h) ≤
        dirichletForm H β G S_set g + dirichletForm H β G S_set h := by
      rw [mul_add]; exact add_le_add (hbound hg0) (hbound hh0)
    have hE_f : dirichletForm H β G S_set g + dirichletForm H β G S_set h ≤
        2 * dirichletForm H β G S_set f :=
      thm_comparison_of_dirichlet_forms hSetup hf
    have hmain : (c * gap0.toReal) * qVar H β f ≤ dirichletForm H β G S_set f := by
      have h1 : gap0.toReal * (2 * c * qVar H β f) ≤ gap0.toReal * (qVar H β g + qVar H β h) :=
        mul_le_mul_of_nonneg_left hvar_max ENNReal.toReal_nonneg
      linarith [h1, hE_sum, hE_f]
    have hdiv : c * gap0.toReal ≤ dirichletForm H β G S_set f / qVar H β f :=
      (le_div_iff₀ hf_pos).mpr hmain
    simp only [rayleighQuotient_def, hf_pos, ↓reduceIte]
    calc ENNReal.ofReal c * gap0
        = ENNReal.ofReal c * ENNReal.ofReal gap0.toReal := by
          rw [ENNReal.ofReal_toReal hgap0_ne_top]
      _ = ENNReal.ofReal (c * gap0.toReal) := (ENNReal.ofReal_mul hc_nn).symm
      _ ≤ ENNReal.ofReal (dirichletForm H β G S_set f / qVar H β f) := ENNReal.ofReal_le_ofReal hdiv
  · simp only [rayleighQuotient_def, hf_pos, ↓reduceIte]; exact le_top

/-- General spectral gap comparison theorem
(`thm:general comparison theorem dependent only on length of arithmetic sequence`,
`intro.tex:163-168`, `general_comparison_theorem.tex:346-350`):
if $\mathrm{spec}(H)$ contains no proper $(D+1)$-term arithmetic progression, then for every Davies
generator $\mathcal{L}$ associated with $H$,
$\frac{1}{2D}\lambda_{\mathcal{L},0} \le \lambda_{\mathcal{L}} \le \lambda_{\mathcal{L},0}$. -/
theorem thm_general_comparison_theorem {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) {D : ℕ}
    (hAP : ¬ HasProperAP (specFinset H : Set ℝ) (D + 1)) :
    ENNReal.ofReal ((2 * (D : ℝ))⁻¹) * subspaceSpectralGap H β G S_set 0 ≤
        spectralGap H β G S_set ∧
      spectralGap H β G S_set ≤ subspaceSpectralGap H β G S_set 0 := by
  rw [spectralGap_eq_iInf_subspaceSpectralGap hSetup]
  refine ⟨le_iInf fun ω ↦ ?_, iInf_le _ 0⟩
  by_cases hω : ω = 0
  · subst hω
    have hle1 : ENNReal.ofReal ((2 * (D : ℝ))⁻¹) ≤ 1 := by
      rw [ENNReal.ofReal_le_one]
      rcases eq_or_ne D 0 with rfl | hD
      · norm_num
      · have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
        exact inv_le_one_of_one_le₀ (by linarith)
    simpa using mul_le_mul_of_nonneg_right hle1 zero_le
  · have hAPω : ¬ HasAPWithStep (specFinset H : Set ℝ) (D + 1) ω := fun h ↦ by
      rw [hasAPWithStep_iff] at h
      obtain ⟨a, ha⟩ := h
      exact hAP ((hasProperAP_iff _ _).mpr ⟨a, ω, hω, ha⟩)
    have hcmp := thm_compare_spectral_gap_Vomega_and_V0 hSetup hω hAPω
    have hle : (2 * (D : ℝ))⁻¹ ≤ (1 / 2 : ℝ) * max ((D : ℝ)⁻¹) (1 - Real.exp (-|β * ω|)) := by
      rw [mul_inv, one_div]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le).trans hcmp

private lemma not_hasProperAP_of_not_hasMultisetAP (H : Matrix ι ι ℂ) (D : ℕ)
    (hAP : ¬ HasMultisetAP (specMultiset H) D) :
    ¬ HasProperAP (specFinset H : Set ℝ) D := by
  intro h
  rw [hasProperAP_iff] at h
  obtain ⟨a, b, hb, ha⟩ := h
  rcases eq_or_ne D 0 with rfl | hD
  · exact hAP ((hasMultisetAP_iff _ _).mpr ⟨0, 0, by simp⟩)
  have hH : H.IsHermitian := by
    by_contra hnot
    have hmem := ha ⟨0, Nat.pos_of_ne_zero hD⟩
    simp [specFinset_def, hnot] at hmem
  let f : Fin D → ℝ := fun k ↦ a + (k : ℝ) * b
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have h1 : ((k₁ : ℝ) - (k₂ : ℝ)) * b = 0 := by linarith
    have h2 : (k₁ : ℝ) = (k₂ : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hb)
    exact Fin.ext (Nat.cast_injective h2)
  let l : List ℝ := List.ofFn f
  have hnodup : l.Nodup := List.nodup_ofFn.mpr hf_inj
  have hmem_M : ∀ x ∈ l, x ∈ specMultiset H := fun x hx ↦ by
    rw [List.mem_ofFn] at hx
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨i, hi⟩ := (mem_specFinset_iff hH _).mp (ha k)
    rw [specMultiset_eq_map hH, Multiset.mem_map]
    exact ⟨i, Finset.mem_univ i, hi⟩
  have hle : Multiset.ofList l ≤ specMultiset H := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ l
    · have h1 : (Multiset.ofList l).count x = 1 := by
        rw [Multiset.coe_count, List.count_eq_one_of_mem hnodup hx]
      rw [h1]
      exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (hmem_M x hx))
    · have h0 : (Multiset.ofList l).count x = 0 := by
        rw [Multiset.coe_count, List.count_eq_zero.mpr hx]
      rw [h0]
      exact Nat.zero_le _
  exact hAP ((hasMultisetAP_iff _ _).mpr ⟨a, b, hle⟩)

/-- General spectral gap comparison theorem stated with the multiset arithmetic-progression
hypothesis (`HasMultisetAP (specMultiset H) (D + 1)`). -/
theorem thm_general_comparison_theorem_multiset {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) {D : ℕ}
    (hAP : ¬ HasMultisetAP (specMultiset H) (D + 1)) :
    ENNReal.ofReal ((2 * (D : ℝ))⁻¹) * subspaceSpectralGap H β G S_set 0 ≤
        spectralGap H β G S_set ∧
      spectralGap H β G S_set ≤ subspaceSpectralGap H β G S_set 0 :=
  thm_general_comparison_theorem hSetup (not_hasProperAP_of_not_hasMultisetAP H (D + 1) hAP)

end SpectralGapComparison

end Papers.arxiv_2510_07267
