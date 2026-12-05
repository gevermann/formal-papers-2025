module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Bhartendu Kumar, Chirayu D.
   Athalye, Kunal N. Chaudhury, "Linear Convergence of Plug-and-Play Algorithms with Kernel
   Denoisers", arXiv:2505.15318 (v1), https://arxiv.org/abs/2505.15318v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15318.KernelDenoiser
public import Papers.arxiv_2505_15318.ForwardOperators
public import Papers.arxiv_2505_15318.SelfAdjointContraction

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Quantitative Contraction-Factor Bounds for PnP-ADMM and Sc-PnP-ADMM

Contraction bounds for **PnP-ADMM** and **Sc-PnP-ADMM** (`arXiv:2505.15318v1`, Sec. V-B &
App. C), with Theorem 7 sharp repairs and a `Fin 6` genuine-carrier counterexample
(`README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2505_15318.norm_admmCompOp_sq_le_of_blur`, `norm_admmCompOp_sq_le_of_inpainting`
* `Papers.arxiv_2505_15318.inpaintingAdmmTheta`, `inpaintingAdmmThetaAbs`,
  `dOpNorm_scAdmmCompOp_sq_le_of_inpainting_abs`,
  `dOpNorm_scAdmmCompOp_sq_le_of_inpainting_of_le_degreeVec`
* `Papers.arxiv_2505_15318.counterexampleKernel6`, `counterexampleInpainting6`,
  `errata_counterexample_thm_inp_bound_Js`
* `Papers.arxiv_2505_15318.dOpNorm_scAdmmCompOp_sq_le_of_blur`,
  `dOpNorm_scAdmmCompOp_sq_le_of_superresolution`
* `Papers.arxiv_2505_15318.intendedDomain_scAdmm_contraction_witness`

## Source correspondence

* `manuscript.tex` Sec. V-B (`eq:Fe`, `def:zeta`, `thm:inp-deblur-sym`, `thm:inp-bound-Js`,
  `prop:normHx`, `thm:inp-sr-Js`, L714–901) and App. C (`pf:inp-bound-Js`, L1043–1067).

## Formalization Notes

See `README.md#formalization-notes` for Theorem 7 (`thm:inp-bound-Js`, L812–814, L1056–1059).
-/

public section

namespace Papers.arxiv_2505_15318

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Dimension-Uniform Spectral Factor Bounds and Forward Reflection Operators -/

section AdmmPreliminaries

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

private theorem zeta_props_of {W : Matrix ι ι ℝ} (hW1 : W *ᵥ 1 = 1)
    (h : [Nontrivial ι] → (0 ≤ admmSpectralFactor W ∧ admmSpectralFactor W ≤ 1) ∧
      (∀ ξ ∈ spectrum ℝ (reflectionDenoiser W), ξ ≠ 1 → |ξ| ≤ admmSpectralFactor W) ∧
      (IsUnit W.det → admmSpectralFactor W < 1)) :
    (0 ≤ admmSpectralFactor W ∧ admmSpectralFactor W ≤ 1) ∧
      (∀ ξ ∈ spectrum ℝ (reflectionDenoiser W), ξ ≠ 1 → |ξ| ≤ admmSpectralFactor W) ∧
      (IsUnit W.det → admmSpectralFactor W < 1) := by
  rcases subsingleton_or_nontrivial ι with _ | _
  · have hW : W = 1 := by
      ext i j; rcases Subsingleton.elim i j with rfl; let _ : Unique ι := uniqueOfSubsingleton i
      simpa [mulVec, dotProduct, Subsingleton.elim default i] using congr_fun hW1 i
    have hsp (μ : ℝ) (hμ : μ ∈ spectrum ℝ W) : μ = 1 := by
      rw [hW, ← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      linarith [(smul_eq_zero.mp (by
        rw [sub_smul, one_smul, ← (by simpa using hv.apply_eq_smul : v = μ • v), sub_self] :
        (1 - μ) • v = 0)).resolve_right hv.2]
    have hz : admmSpectralFactor W = 0 := by
      rw [admmSpectralFactor_def, Set.sdiff_eq_empty.mpr fun μ hμ ↦ hsp μ hμ, Set.image_empty,
        Real.sSup_empty]
    refine ⟨⟨hz.ge, by linarith⟩, fun ξ hξ hne ↦ False.elim (hne ?_), fun _ ↦ by linarith⟩
    rw [spectrum_reflectionDenoiser] at hξ; obtain ⟨μ, hμ, rfl⟩ := hξ; linarith [hsp μ hμ]
  · exact h

private theorem kernel_zeta_props {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K) :
    (0 ≤ admmSpectralFactor (kernelDenoiser K) ∧ admmSpectralFactor (kernelDenoiser K) ≤ 1) ∧
      (∀ ξ ∈ spectrum ℝ (reflectionDenoiser (kernelDenoiser K)), ξ ≠ 1 →
        |ξ| ≤ admmSpectralFactor (kernelDenoiser K)) ∧
      (IsUnit (kernelDenoiser K).det → admmSpectralFactor (kernelDenoiser K) < 1) :=
  zeta_props_of (kernelDenoiser_mulVec_one hK) fun {_} ↦
    ⟨⟨admmSpectralFactor_kernelDenoiser_nonneg hK, admmSpectralFactor_kernelDenoiser_le_one hK⟩,
      fun _ ↦ abs_le_admmSpectralFactor_kernelDenoiser hK,
      admmSpectralFactor_kernelDenoiser_lt_one hK⟩

private theorem symm_zeta_props {W : Matrix ι ι ℝ} (hW : IsSymmetricDenoiser W) :
    (0 ≤ admmSpectralFactor W ∧ admmSpectralFactor W ≤ 1) ∧
      (∀ ξ ∈ spectrum ℝ (reflectionDenoiser W), ξ ≠ 1 → |ξ| ≤ admmSpectralFactor W) ∧
      (IsUnit W.det → admmSpectralFactor W < 1) :=
  zeta_props_of hW.mulVec_one fun {_} ↦
    ⟨⟨admmSpectralFactor_symmetricDenoiser_nonneg hW,
        admmSpectralFactor_symmetricDenoiser_le_one hW⟩,
      fun _ ↦ abs_le_admmSpectralFactor_symmetricDenoiser hW,
      admmSpectralFactor_symmetricDenoiser_lt_one hW⟩

/-- Nonnegativity $0 \le \zeta_* \le 1$, non-unit eigenvalue bound, and $\zeta_* < 1$ when
$\det W \neq 0$ for kernel and symmetric denoisers uniformly over any finite domain (`def:zeta`). -/
theorem admmSpectralFactor_kernelDenoiser_nonneg_uniform {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) : 0 ≤ admmSpectralFactor (kernelDenoiser K) :=
  (kernel_zeta_props hK).1.1
theorem admmSpectralFactor_kernelDenoiser_le_one_uniform {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) : admmSpectralFactor (kernelDenoiser K) ≤ 1 :=
  (kernel_zeta_props hK).1.2
theorem abs_le_admmSpectralFactor_kernelDenoiser_uniform {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) {ξ : ℝ}
    (hξ : ξ ∈ spectrum ℝ (reflectionDenoiser (kernelDenoiser K))) (hne : ξ ≠ 1) :
    |ξ| ≤ admmSpectralFactor (kernelDenoiser K) := (kernel_zeta_props hK).2.1 ξ hξ hne
theorem admmSpectralFactor_kernelDenoiser_lt_one_uniform {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hdet : IsUnit (kernelDenoiser K).det) :
    admmSpectralFactor (kernelDenoiser K) < 1 := (kernel_zeta_props hK).2.2 hdet

theorem admmSpectralFactor_symmetricDenoiser_nonneg_uniform {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) : 0 ≤ admmSpectralFactor W := (symm_zeta_props hW).1.1
theorem admmSpectralFactor_symmetricDenoiser_le_one_uniform {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) : admmSpectralFactor W ≤ 1 := (symm_zeta_props hW).1.2
theorem abs_le_admmSpectralFactor_symmetricDenoiser_uniform {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) {ξ : ℝ} (hξ : ξ ∈ spectrum ℝ (reflectionDenoiser W))
    (hne : ξ ≠ 1) : |ξ| ≤ admmSpectralFactor W := (symm_zeta_props hW).2.1 ξ hξ hne
theorem admmSpectralFactor_symmetricDenoiser_lt_one_uniform {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (hdet : IsUnit W.det) : admmSpectralFactor W < 1 :=
  (symm_zeta_props hW).2.2 hdet

private theorem posDef_forwardRefl_props {D : Matrix ι ι ℝ} (hD : D.PosDef) (A : Matrix m ι ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ μ ∈ spectrum ℝ (D⁻¹ * (Aᵀ * A)), 0 ≤ μ) ∧
      IsUnit ((1 : Matrix ι ι ℝ) + ρ • (D⁻¹ * (Aᵀ * A))).det ∧
      (D * ((2 : ℝ) • ((1 : Matrix ι ι ℝ) + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ - 1)).IsSymm ∧
      spectrum ℝ ((2 : ℝ) • ((1 : Matrix ι ι ℝ) + ρ • (D⁻¹ * (Aᵀ * A)))⁻¹ - 1) ⊆
        Set.Ioc (-1) 1 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let E := D⁻¹ * (Aᵀ * A); let M := (1 : Matrix ι ι ℝ) + ρ • E; let Q := D + ρ • (Aᵀ * A)
  have hDu := (isUnit_iff_isUnit_det D).mp hD.isUnit
  have hDs : Dᵀ = D := hD.isHermitian
  have hAA : (Aᵀ * A).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hQp := hD.add_posSemidef (hAA.smul hρ)
  have hQu := (isUnit_iff_isUnit_det Q).mp hQp.isUnit
  have hQs : Qᵀ = Q := hQp.isHermitian
  have hDM : D * M = Q := by
    dsimp only [M, Q, E]
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, mul_nonsing_inv D hDu, one_mul]
  have hMu : IsUnit M.det := isUnit_of_mul_isUnit_right (by rw [← det_mul, hDM]; exact hQu)
  have hMi : M⁻¹ = Q⁻¹ * D := inv_eq_right_inv <| by
    have hDQ : M = D⁻¹ * Q := by rw [← hDM, ← mul_assoc, nonsing_inv_mul D hDu, one_mul]
    rw [← mul_assoc M Q⁻¹ D, hDQ, mul_assoc D⁻¹ Q Q⁻¹, mul_nonsing_inv Q hQu, mul_one,
      nonsing_inv_mul D hDu]
  refine ⟨fun μ hμ ↦ ?_, hMu, ?_, fun ξ hξ ↦ ?_⟩
  · rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hDeq : (Aᵀ * A) *ᵥ v = μ • (D *ᵥ v) := by
      have h := congr_arg (D *ᵥ ·) (by simpa using hv.apply_eq_smul : E *ᵥ v = μ • v)
      rwa [mulVec_mulVec, ← mul_assoc, mul_nonsing_inv D hDu, one_mul, mulVec_smul] at h
    have hnn : 0 ≤ v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by simpa using hAA.re_dotProduct_nonneg v
    rw [hDeq, dotProduct_smul, smul_eq_mul] at hnn
    exact nonneg_of_mul_nonneg_left hnn (by rw [← dInner_def]; exact dInner_self_pos hD hv.2)
  · have hDMi : (D * M⁻¹).IsSymm := by
      rw [hMi, ← mul_assoc, IsSymm, transpose_mul, transpose_mul, transpose_nonsing_inv, hQs, hDs,
        mul_assoc]
    rw [mul_sub, mul_smul_comm, mul_one, IsSymm, transpose_sub, transpose_smul, hDMi.eq, hDs]
  · rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hξ
    obtain ⟨v, hv⟩ := hξ.exists_hasEigenvector
    have hMv : (2 : ℝ) • v = (ξ + 1) • (M *ᵥ v) := by
      have h1 : (2 : ℝ) • (M⁻¹ *ᵥ v) = (ξ + 1) • v :=
        (sub_eq_iff_eq_add.mp (by simpa using hv.apply_eq_smul)).trans (by rw [add_smul, one_smul])
      have h := congr_arg (M *ᵥ ·) h1
      rwa [mulVec_smul, mulVec_mulVec, mul_nonsing_inv M hMu, one_mulVec, mulVec_smul] at h
    have h2 : 2 * dInner D v v = (ξ + 1) * (dInner D v v + ρ * (v ⬝ᵥ ((Aᵀ * A) *ᵥ v))) := by
      have hDMv : dInner D v (M *ᵥ v) = dInner D v v + ρ * (v ⬝ᵥ ((Aᵀ * A) *ᵥ v)) := by
        rw [dInner_def, mulVec_mulVec, hDM]; dsimp only [Q]
        simp [dInner_def, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
      simpa [dInner_smul_right, hDMv] using congr_arg (dInner D v) hMv
    have ha := dInner_self_pos hD hv.2
    have hb : 0 ≤ ρ * (v ⬝ᵥ ((Aᵀ * A) *ᵥ v)) :=
      mul_nonneg hρ (by simpa using hAA.re_dotProduct_nonneg v)
    have hξ1 : 0 < ξ + 1 := by by_contra hle; nlinarith
    exact ⟨by linarith, by nlinarith [mul_nonneg hξ1.le hb]⟩

/-- Symmetry and spectral bounds for $F$, $E = D^{-1}A^\top A$, and $F_s$ when $\rho \ge 0$. -/
theorem isSymm_admmForwardRefl (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (admmForwardRefl A ρ).IsSymm := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  simpa [admmForwardRefl_def] using (posDef_forwardRefl_props PosDef.one A hρ).2.2.1
theorem spectrum_admmForwardRefl_subset_Ioc (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    spectrum ℝ (admmForwardRefl A ρ) ⊆ Set.Ioc (-1) 1 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  simpa [admmForwardRefl_def] using (posDef_forwardRefl_props PosDef.one A hρ).2.2.2
theorem spectrum_admmForwardRefl_subset_Icc (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    spectrum ℝ (admmForwardRefl A ρ) ⊆ Set.Icc (-1) 1 :=
  (spectrum_admmForwardRefl_subset_Ioc A hρ).trans Set.Ioc_subset_Icc_self
theorem isSymm_degreeMatrix_mul_inv_gram {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) : (degreeMatrix K * ((degreeMatrix K)⁻¹ * (Aᵀ * A))).IsSymm := by
  rw [← mul_assoc, mul_nonsing_inv _ (isUnit_degreeMatrix_det hK), one_mul, IsSymm,
    transpose_mul, transpose_transpose]
theorem nonneg_of_mem_spectrum_degreeMatrix_inv_gram {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) {μ : ℝ} (hμ : μ ∈ spectrum ℝ ((degreeMatrix K)⁻¹ * (Aᵀ * A))) : 0 ≤ μ :=
  (posDef_forwardRefl_props (degreeMatrix_posDef hK) A le_rfl).1 μ hμ
theorem isUnit_one_add_smul_degreeMatrix_inv_gram_det {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsUnit ((1 : Matrix ι ι ℝ) + ρ • ((degreeMatrix K)⁻¹ * (Aᵀ * A))).det :=
  (posDef_forwardRefl_props (degreeMatrix_posDef hK) A hρ).2.1
theorem isSymm_degreeMatrix_mul_scAdmmForwardRefl {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (degreeMatrix K * scAdmmForwardRefl K A ρ).IsSymm :=
  scAdmmForwardRefl_def K A ρ ▸ (posDef_forwardRefl_props (degreeMatrix_posDef hK) A hρ).2.2.1
theorem spectrum_scAdmmForwardRefl_subset_Ioc {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    spectrum ℝ (scAdmmForwardRefl K A ρ) ⊆ Set.Ioc (-1) 1 :=
  scAdmmForwardRefl_def K A ρ ▸ (posDef_forwardRefl_props (degreeMatrix_posDef hK) A hρ).2.2.2
theorem spectrum_scAdmmForwardRefl_subset_Icc {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    spectrum ℝ (scAdmmForwardRefl K A ρ) ⊆ Set.Icc (-1) 1 :=
  (spectrum_scAdmmForwardRefl_subset_Ioc hK A hρ).trans Set.Ioc_subset_Icc_self

private theorem dOpNorm_comp_sq_le_of_fix_one [Nonempty ι] {D V F : Matrix ι ι ℝ}
    (hD : D.PosDef) (hDV : (D * V).IsSymm) (hDF : (D * F).IsSymm)
    (hF_spec : spectrum ℝ F ⊆ Set.Icc (-1) 1) (hV1 : V *ᵥ 1 = 1)
    (hfix : ∀ v : ι → ℝ, V *ᵥ v = v → ∃ c : ℝ, v = c • 1) {ζ : ℝ} (hζ₀ : 0 ≤ ζ)
    (hζ₁ : ζ ≤ 1) (hV_spec : ∀ ξ ∈ spectrum ℝ V, ξ ≠ 1 → |ξ| ≤ ζ) :
    dOpNorm D (F * V) ^ 2 ≤ ζ ^ 2 + (1 - ζ ^ 2) * (dNorm D (F *ᵥ 1) ^ 2 / dNorm D 1 ^ 2) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have he : 0 < dNorm D 1 := dNorm_pos_of_ne_zero hD fun h ↦ one_ne_zero (congr_fun h i₀)
  have hbd := dOpNorm_mul_sq_le_of_simple_eigenvalue_right hD hDV hDF hF_spec
    (q₁ := (dNorm D 1)⁻¹ • (1 : ι → ℝ))
    (by rw [dNorm_smul, abs_of_pos (inv_pos.mpr he), inv_mul_cancel₀ he.ne'])
    (by rw [one_smul, mulVec_smul, hV1])
    (fun v hv ↦ let ⟨c, hc⟩ := hfix v (by simpa using hv)
      ⟨c * dNorm D 1, by rw [hc, smul_smul, mul_assoc, mul_inv_cancel₀ he.ne', mul_one]⟩)
    hζ₀ (by simpa using hζ₁) hV_spec
  rw [mulVec_smul, dNorm_smul, mul_pow, sq_abs, inv_pow, inv_mul_eq_div] at hbd; linarith

private theorem lt_one_of_sq_le_convex {x ζ u : ℝ} (hx : 0 ≤ x) (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ < 1)
    (hu : u < 1) (hle : x ^ 2 ≤ ζ ^ 2 + (1 - ζ ^ 2) * u) : x < 1 := by
  have : (1 - ζ ^ 2) * u < 1 - ζ ^ 2 := (mul_lt_iff_lt_one_right (by nlinarith)).mpr hu; nlinarith

/-- Master Lemma 2 specialization to $J = F V$ for a symmetric denoiser (`L787–791`). -/
theorem norm_admmCompOp_sq_le_of_isSymmetricDenoiser [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖admmCompOp W A ρ‖ ^ 2 ≤ admmSpectralFactor W ^ 2 +
      (1 - admmSpectralFactor W ^ 2) *
        (‖WithLp.toLp 2 (admmForwardRefl A ρ *ᵥ 1)‖ ^ 2 / (Fintype.card ι : ℝ)) := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hbd := dOpNorm_comp_sq_le_of_fix_one PosDef.one
    (by rw [one_mul, reflectionDenoiser_def, IsSymm, transpose_sub, transpose_smul, hW.isSymm.eq,
      transpose_one])
    (by rw [one_mul]; exact isSymm_admmForwardRefl A hρ) (spectrum_admmForwardRefl_subset_Icc A hρ)
    ((reflectionDenoiser_mulVec_eq_self_iff W 1).mpr hW.mulVec_one)
    (fun v hv ↦ (symmetricDenoiser_mulVec_eq_self_iff hW v).mp
      ((reflectionDenoiser_mulVec_eq_self_iff W v).mp hv))
    (admmSpectralFactor_symmetricDenoiser_nonneg_uniform hW)
    (admmSpectralFactor_symmetricDenoiser_le_one_uniform hW)
    (fun _ hξ hne ↦ abs_le_admmSpectralFactor_symmetricDenoiser_uniform hW hξ hne)
  have he : dNorm (1 : Matrix ι ι ℝ) 1 ^ 2 = (Fintype.card ι : ℝ) := by
    rw [dNorm_one_matrix, EuclideanSpace.norm_sq_eq]; simp
  rwa [dOpNorm_one_matrix, ← admmCompOp_def, he, dNorm_one_matrix] at hbd

/-- Master Lemma 2 specialization to $J_s = F_s V$ for a kernel denoiser (`L1046–1048`). -/
theorem dOpNorm_scAdmmCompOp_sq_le_of_isKernelMatrix [Nonempty ι] {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (A : Matrix m ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ) ^ 2 ≤
      admmSpectralFactor (kernelDenoiser K) ^ 2 +
        (1 - admmSpectralFactor (kernelDenoiser K) ^ 2) *
          (dNorm (degreeMatrix K) (scAdmmForwardRefl K A ρ *ᵥ 1) ^ 2 /
            dNorm (degreeMatrix K) 1 ^ 2) := by
  have _ : Fact (degreeMatrix K).PosDef := ⟨degreeMatrix_posDef hK⟩
  simpa [← scAdmmCompOp_def] using dOpNorm_comp_sq_le_of_fix_one (degreeMatrix_posDef hK)
    ((isSelfAdjoint_toQuadraticCLM_iff _ _).mp (isSelfAdjoint_reflectionDenoiser_kernelDenoiser hK))
    (isSymm_degreeMatrix_mul_scAdmmForwardRefl hK A hρ)
    (spectrum_scAdmmForwardRefl_subset_Icc hK A hρ)
    ((reflectionDenoiser_mulVec_eq_self_iff _ 1).mpr (kernelDenoiser_mulVec_one hK))
    (fun v hv ↦ (kernelDenoiser_mulVec_eq_self_iff hK v).mp
      ((reflectionDenoiser_mulVec_eq_self_iff _ v).mp hv))
    (admmSpectralFactor_kernelDenoiser_nonneg_uniform hK)
    (admmSpectralFactor_kernelDenoiser_le_one_uniform hK)
    (fun _ hξ hne ↦ abs_le_admmSpectralFactor_kernelDenoiser_uniform hK hξ hne)

end AdmmPreliminaries

/-! ### 2. Theorem 6 (`thm:inp-deblur-sym`): PnP-ADMM Bounds for Symmetric Denoisers -/

section Theorem6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 6 (Deblurring, `thm:inp-deblur-sym`, `eq:deblur-bound-J`, L776)**:
$\|J\|_2^2 \le \zeta_*^2 + (1 - \zeta_*^2)\left(\frac{1 - \rho}{1 + \rho}\right)^2$. -/
theorem norm_admmCompOp_sq_le_of_blur [Nonempty ι] {W B : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (hB : IsBlurMatrix B) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖admmCompOp W B ρ‖ ^ 2 ≤
      admmSpectralFactor W ^ 2 + (1 - admmSpectralFactor W ^ 2) * ((1 - ρ) / (1 + ρ)) ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (norm_admmCompOp_sq_le_of_isSymmetricDenoiser hW B hρ.le).trans_eq (by
    rw [admmForwardRefl_mulVec_one_of_blur hB hρ.le, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, EuclideanSpace.norm_sq_eq]; simp [mul_div_cancel_right₀ _ hcard])

/-- Strict contraction $\|J\|_2 < 1$ in Theorem 6 (deblurring) when $W$ is invertible (`L905`). -/
theorem norm_admmCompOp_lt_one_of_blur [Nonempty ι] {W B : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (hdet : IsUnit W.det) (hB : IsBlurMatrix B) {ρ : ℝ}
    (hρ : 0 < ρ) : ‖admmCompOp W B ρ‖ < 1 :=
  lt_one_of_sq_le_convex (norm_nonneg _)
    (admmSpectralFactor_symmetricDenoiser_nonneg_uniform hW)
    (admmSpectralFactor_symmetricDenoiser_lt_one_uniform hW hdet)
    (by rw [div_pow, div_lt_one (by positivity)]; nlinarith)
    (norm_admmCompOp_sq_le_of_blur hW hB hρ)

/-- **Theorem 6 (Inpainting, `thm:inp-deblur-sym`, `eq:inp-bound-J`, L781)**:
$\|J\|_2^2 \le \zeta_*^2 + (1 - \zeta_*^2)\left(1 - \frac{4\mu\rho}{(1 + \rho)^2}\right)$. -/
theorem norm_admmCompOp_sq_le_of_inpainting {W A : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (hA : IsInpaintingMatrix A) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖admmCompOp W A ρ‖ ^ 2 ≤ admmSpectralFactor W ^ 2 +
      (1 - admmSpectralFactor W ^ 2) * (1 - 4 * inpaintingRate A * ρ / (1 + ρ) ^ 2) := by
  have : Nonempty ι := hA.nonempty; have hρ1 : 1 + ρ ≠ 0 := by linarith
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hFe : ‖WithLp.toLp 2 (admmForwardRefl A ρ *ᵥ 1)‖ ^ 2 / (Fintype.card ι : ℝ) =
      1 - 4 * inpaintingRate A * ρ / (1 + ρ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : ι, ‖(WithLp.toLp 2 (admmForwardRefl A ρ *ᵥ 1)) i‖ ^ 2) =
        ∑ i : ι, (1 - (4 * ρ / (1 + ρ) ^ 2) * if i ∈ observedPixels A then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by
        change ‖(admmForwardRefl A ρ *ᵥ 1) i‖ ^ 2 = _
        rw [admmForwardRefl_mulVec_one_of_inpainting hA hρ1, Real.norm_eq_abs, sq_abs]
        simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, diag_apply, smul_eq_mul]
        by_cases hm : i ∈ observedPixels A
        · simp only [hm, ↓reduceIte, (mem_observedPixels_iff A i).mp hm]; field_simp [hρ1]; ring
        · rcases hA.diag_zero_or_one i with h0 | h1
          · simp [hm, h0]
          · exact False.elim (hm ((mem_observedPixels_iff A i).mpr h1))
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      inpaintingRate_def]
    field_simp [hcard, hρ1]
  exact (norm_admmCompOp_sq_le_of_isSymmetricDenoiser hW A hρ.le).trans_eq (by rw [hFe])

/-- Strict contraction $\|J\|_2 < 1$ in Theorem 6 (inpainting) when $W$ is invertible (`L905`). -/
theorem norm_admmCompOp_lt_one_of_inpainting {W A : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (hdet : IsUnit W.det) (hA : IsInpaintingMatrix A) {ρ : ℝ}
    (hρ : 0 < ρ) : ‖admmCompOp W A ρ‖ < 1 := by
  have : Nonempty ι := hA.nonempty; have hμ := inpaintingRate_pos hA
  exact lt_one_of_sq_le_convex (norm_nonneg _)
    (admmSpectralFactor_symmetricDenoiser_nonneg_uniform hW)
    (admmSpectralFactor_symmetricDenoiser_lt_one_uniform hW hdet)
    (sub_lt_self _ (by positivity)) (norm_admmCompOp_sq_le_of_inpainting hW hA hρ)

end Theorem6

/-! ### 3. Theorem 7 (`thm:inp-bound-Js`): Sharp Repairs & `Fin 6` Counterexample -/

section Theorem7

variable {ι : Type*} [Fintype ι]

/-- Literal threshold $\theta = \max_i (1 - \rho D_{ii}^{-1}) / (1 + \rho D_{ii}^{-1})$
from `thm:inp-bound-Js` (`L814`, `L1056`). -/
noncomputable def inpaintingAdmmTheta [Nonempty ι] (K : Matrix ι ι ℝ) (ρ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    (1 - ρ * (degreeVec K i)⁻¹) / (1 + ρ * (degreeVec K i)⁻¹)
theorem inpaintingAdmmTheta_def [Nonempty ι] (K : Matrix ι ι ℝ) (ρ : ℝ) :
    inpaintingAdmmTheta K ρ = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      (1 - ρ * (degreeVec K i)⁻¹) / (1 + ρ * (degreeVec K i)⁻¹) := by rfl

/-- Repaired modulus threshold
$\theta_{\mathrm{abs}} = \max_i |(1 - \rho D_{ii}^{-1}) / (1 + \rho D_{ii}^{-1})|$. -/
noncomputable def inpaintingAdmmThetaAbs [Nonempty ι] (K : Matrix ι ι ℝ) (ρ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    |(1 - ρ * (degreeVec K i)⁻¹) / (1 + ρ * (degreeVec K i)⁻¹)|
theorem inpaintingAdmmThetaAbs_def [Nonempty ι] (K : Matrix ι ι ℝ) (ρ : ℝ) :
    inpaintingAdmmThetaAbs K ρ = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      |(1 - ρ * (degreeVec K i)⁻¹) / (1 + ρ * (degreeVec K i)⁻¹)| := by rfl

theorem inpaintingAdmmTheta_lt_one [Nonempty ι] {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {ρ : ℝ} (hρ : 0 < ρ) : inpaintingAdmmTheta K ρ < 1 := by
  rw [inpaintingAdmmTheta_def, Finset.sup'_lt_iff]; intro i _
  have := mul_pos hρ (inv_pos.mpr (degreeVec_pos hK i)); rw [div_lt_one (by linarith)]; linarith

theorem inpaintingAdmmThetaAbs_nonneg [Nonempty ι] (K : Matrix ι ι ℝ) (ρ : ℝ) :
    0 ≤ inpaintingAdmmThetaAbs K ρ :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  (abs_nonneg _).trans ((Finset.le_sup' (s := (Finset.univ : Finset ι))
    (f := fun j ↦ |(1 - ρ * (degreeVec K j)⁻¹) / (1 + ρ * (degreeVec K j)⁻¹)|)
    (Finset.mem_univ i₀)).trans_eq (inpaintingAdmmThetaAbs_def K ρ).symm)

theorem inpaintingAdmmThetaAbs_lt_one [Nonempty ι] {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    {ρ : ℝ} (hρ : 0 < ρ) : inpaintingAdmmThetaAbs K ρ < 1 := by
  rw [inpaintingAdmmThetaAbs_def, Finset.sup'_lt_iff]; intro i _
  have := mul_pos hρ (inv_pos.mpr (degreeVec_pos hK i))
  rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]; constructor <;> linarith

theorem inpaintingAdmmThetaAbs_eq_of_le_degreeVec [Nonempty ι] {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ∀ i, ρ ≤ degreeVec K i) :
    inpaintingAdmmThetaAbs K ρ = inpaintingAdmmTheta K ρ := by
  rw [inpaintingAdmmThetaAbs_def, inpaintingAdmmTheta_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ abs_of_nonneg (div_nonneg
    (sub_nonneg.mpr (by rw [← div_eq_mul_inv, div_le_one (degreeVec_pos hK i)]; exact hρ i))
    (add_nonneg zero_le_one (mul_nonneg hρ₀ (inv_nonneg.mpr (degreeVec_pos hK i).le))))

/-- Closed-form diagonal action $(F_s \mathbf{e})_i$ for inpainting (`L1050–1054`). -/
theorem scAdmmForwardRefl_mulVec_one_of_inpainting [DecidableEq ι] {K A : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A) {ρ : ℝ} (hρ : 0 < ρ) (i : ι) :
    (scAdmmForwardRefl K A ρ *ᵥ 1) i =
      if i ∈ observedPixels A then
        (1 - ρ * (degreeVec K i)⁻¹) / (1 + ρ * (degreeVec K i)⁻¹)
      else 1 := by
  have hdiag : (1 : Matrix ι ι ℝ) + ρ • ((degreeMatrix K)⁻¹ * (Aᵀ * A)) =
      diagonal fun j ↦ 1 + ρ * ((degreeVec K j)⁻¹ * A j j) := by
    rw [hA.transpose_mul_self, degreeMatrix_inv hK, hA.eq_diagonal_diag, diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply_ne]
  have hinv : ((1 : Matrix ι ι ℝ) + ρ • ((degreeMatrix K)⁻¹ * (Aᵀ * A)))⁻¹ =
      diagonal fun j ↦ (1 + ρ * ((degreeVec K j)⁻¹ * A j j))⁻¹ := by
    rw [hdiag]; refine inv_eq_right_inv ?_; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext j; have := inv_pos.mpr (degreeVec_pos hK j); have := hA.nonneg j j
    exact mul_inv_cancel₀ (by positivity)
  rw [scAdmmForwardRefl_def, sub_mulVec, smul_mulVec, one_mulVec, hinv]
  change 2 * (diagonal (fun j ↦ (1 + ρ * ((degreeVec K j)⁻¹ * A j j))⁻¹) *ᵥ 1) i - 1 = _
  rw [mulVec_diagonal]; simp only [Pi.one_apply, mul_one]
  by_cases hm : i ∈ observedPixels A
  · simp only [hm, ↓reduceIte, (mem_observedPixels_iff A i).mp hm, mul_one]
    have hden : 1 + ρ * (degreeVec K i)⁻¹ ≠ 0 := by
      have := inv_pos.mpr (degreeVec_pos hK i); positivity
    rw [eq_div_iff hden, sub_mul, mul_assoc, inv_mul_cancel₀ hden]; ring
  · rcases hA.diag_zero_or_one i with h0 | h1
    · simp [hm, h0]; norm_num
    · exact False.elim (hm ((mem_observedPixels_iff A i).mpr h1))

/-- **Theorem 7 (Sharp Repair 1, all $\rho > 0$)**:
$\|J_s\|_D^2 \le \zeta_*^2 + (1 - \zeta_*^2)\left(1 - (1 - \theta_{\mathrm{abs}}^2)
\frac{\mu}{\|D\|_2}\right)$. -/
theorem dOpNorm_scAdmmCompOp_sq_le_of_inpainting_abs [DecidableEq ι] [Nonempty ι]
    {K A : Matrix ι ι ℝ} (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A) {ρ : ℝ}
    (hρ : 0 < ρ) :
    dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ) ^ 2 ≤
      admmSpectralFactor (kernelDenoiser K) ^ 2 +
        (1 - admmSpectralFactor (kernelDenoiser K) ^ 2) *
          (1 - (1 - inpaintingAdmmThetaAbs K ρ ^ 2) *
            (inpaintingRate A / ‖degreeMatrix K‖)) := by
  let D := degreeMatrix K
  have hθ₀ := inpaintingAdmmThetaAbs_nonneg K ρ
  have hDn : 0 < ‖D‖ := lt_of_lt_of_le one_pos (one_le_norm_degreeMatrix hK)
  have hDp : 0 < dNorm D 1 ^ 2 := sq_pos_of_pos (dNorm_degreeMatrix_one_pos hK)
  have hcp : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hg : 0 ≤ 1 - inpaintingAdmmThetaAbs K ρ ^ 2 := by
    have := inpaintingAdmmThetaAbs_lt_one hK hρ; nlinarith
  have hFs : dNorm D (scAdmmForwardRefl K A ρ *ᵥ 1) ^ 2 ≤
      dNorm D 1 ^ 2 - (1 - inpaintingAdmmThetaAbs K ρ ^ 2) *
        ∑ i ∈ observedPixels A, degreeVec K i := by
    rw [show D = diagonal (degreeVec K) from degreeMatrix_def K,
      dNorm_diagonal_sq (fun i ↦ (degreeVec_pos hK i).le),
      dNorm_diagonal_sq (fun i ↦ (degreeVec_pos hK i).le)]
    have hs : (∑ i : ι, if i ∈ observedPixels A then
          (1 - inpaintingAdmmThetaAbs K ρ ^ 2) * degreeVec K i else 0) ≤
        ∑ i : ι, (degreeVec K i * (1 : ι → ℝ) i ^ 2 -
          degreeVec K i * (scAdmmForwardRefl K A ρ *ᵥ 1) i ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [scAdmmForwardRefl_mulVec_one_of_inpainting hK hA hρ i]; split_ifs with hm
        · have hbd : ((1 - ρ * (degreeVec K i)⁻¹) / (1 + ρ * (degreeVec K i)⁻¹)) ^ 2 ≤
              inpaintingAdmmThetaAbs K ρ ^ 2 := by
            rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hθ₀).mpr (Finset.le_sup'
              (fun j ↦ |(1 - ρ * (degreeVec K j)⁻¹) / (1 + ρ * (degreeVec K j)⁻¹)|)
              (Finset.mem_univ i))
          simp only [Pi.one_apply, one_pow, mul_one]; nlinarith [(degreeVec_pos hK i).le]
        · simp
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum] at hs; linarith
  have hrt : inpaintingRate A / ‖D‖ * dNorm D 1 ^ 2 ≤
      ∑ i ∈ observedPixels A, degreeVec K i := by
    rw [← le_div_iff₀ hDp, inpaintingRate_def, div_div, div_le_div_iff₀ (mul_pos hcp hDn) hDp]
    have hobs : ((observedPixels A).card : ℝ) ≤ ∑ i ∈ observedPixels A, degreeVec K i := by
      simpa using Finset.sum_le_sum fun i _ ↦ one_le_degreeVec hK i
    linarith [mul_le_mul hobs (dNorm_degreeMatrix_one_sq_le hK) hDp.le
      (Finset.sum_nonneg fun i _ ↦ (degreeVec_pos hK i).le)]
  have hFn : dNorm D (scAdmmForwardRefl K A ρ *ᵥ 1) ^ 2 / dNorm D 1 ^ 2 ≤
      1 - (1 - inpaintingAdmmThetaAbs K ρ ^ 2) * (inpaintingRate A / ‖D‖) := by
    rw [div_le_iff₀ hDp, sub_mul, one_mul]; nlinarith [mul_le_mul_of_nonneg_left hrt hg]
  have hζ₀ := admmSpectralFactor_kernelDenoiser_nonneg_uniform hK
  have hζ₁ := admmSpectralFactor_kernelDenoiser_le_one_uniform hK
  exact (dOpNorm_scAdmmCompOp_sq_le_of_isKernelMatrix hK A hρ.le).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hFn (by nlinarith)) _)

/-- Strict contraction $\|J_s\|_D < 1$ in Theorem 7 (Repair 1) when $\det W \neq 0$. -/
theorem dOpNorm_scAdmmCompOp_lt_one_of_inpainting [DecidableEq ι] {K A : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hdet : IsUnit (kernelDenoiser K).det) (hA : IsInpaintingMatrix A)
    {ρ : ℝ} (hρ : 0 < ρ) : dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ) < 1 := by
  have : Nonempty ι := hA.nonempty
  have hθ₀ := inpaintingAdmmThetaAbs_nonneg K ρ; have hθ₁ := inpaintingAdmmThetaAbs_lt_one hK hρ
  have hμ := inpaintingRate_pos hA; have hD := lt_of_lt_of_le one_pos (one_le_norm_degreeMatrix hK)
  have hgap : 0 < 1 - inpaintingAdmmThetaAbs K ρ ^ 2 := by nlinarith
  exact lt_one_of_sq_le_convex (dOpNorm_nonneg _ _)
    (admmSpectralFactor_kernelDenoiser_nonneg_uniform hK)
    (admmSpectralFactor_kernelDenoiser_lt_one_uniform hK hdet)
    (sub_lt_self _ (by positivity)) (dOpNorm_scAdmmCompOp_sq_le_of_inpainting_abs hK hA hρ)

/-- **Theorem 7 (Sharp Repair 2, literal $\theta$ for $0 < \rho \le \min_i D_{ii}$)**. -/
theorem dOpNorm_scAdmmCompOp_sq_le_of_inpainting_of_le_degreeVec [DecidableEq ι] [Nonempty ι]
    {K A : Matrix ι ι ℝ} (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ_le : ∀ i, ρ ≤ degreeVec K i) :
    dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ) ^ 2 ≤
      admmSpectralFactor (kernelDenoiser K) ^ 2 +
        (1 - admmSpectralFactor (kernelDenoiser K) ^ 2) *
          (1 - (1 - inpaintingAdmmTheta K ρ ^ 2) * (inpaintingRate A / ‖degreeMatrix K‖)) := by
  rw [← inpaintingAdmmThetaAbs_eq_of_le_degreeVec hK hρ.le hρ_le]
  exact dOpNorm_scAdmmCompOp_sq_le_of_inpainting_abs hK hA hρ

/-- **Theorem 7 (Corollary for $0 < \rho \le 1$)**: since $D_{ii} \ge 1$, literal
`inpaintingAdmmTheta` holds unconditionally for all $0 < \rho \le 1$. -/
theorem dOpNorm_scAdmmCompOp_sq_le_of_inpainting_of_le_one [DecidableEq ι] [Nonempty ι]
    {K A : Matrix ι ι ℝ} (hK : IsKernelMatrix K) (hA : IsInpaintingMatrix A) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ) ^ 2 ≤
      admmSpectralFactor (kernelDenoiser K) ^ 2 +
        (1 - admmSpectralFactor (kernelDenoiser K) ^ 2) *
          (1 - (1 - inpaintingAdmmTheta K ρ ^ 2) * (inpaintingRate A / ‖degreeMatrix K‖)) :=
  dOpNorm_scAdmmCompOp_sq_le_of_inpainting_of_le_degreeVec hK hA hρ fun i ↦
    hρ1.trans (one_le_degreeVec hK i)

/-- Explicit `Fin 6` kernel matrix counterexample for Theorem 7
(`README.md#formalization-notes`). -/
noncomputable def counterexampleKernel6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.val < 5 ∧ j.val < 5 then 1 / 2 else 1 / 25

/-- Explicit `Fin 6` inpainting matrix with observed pixel `{5}` for Theorem 7
(`README.md#formalization-notes`). -/
noncomputable def counterexampleInpainting6 : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal fun i ↦ if i = 5 then 1 else 0

theorem counterexampleKernel6_posDef : counterexampleKernel6.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [counterexampleKernel6]
  · have hsum : star x ⬝ᵥ (counterexampleKernel6 *ᵥ x) =
        (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2) +
          (1 / 2 : ℝ) * (x 0 + x 1 + x 2 + x 3 + x 4 + (2 / 25 : ℝ) * x 5) ^ 2 +
          (623 / 625 : ℝ) * x 5 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_six, star_trivial, counterexampleKernel6,
        of_apply]; norm_num; ring
    rw [hsum]; by_contra! hle
    have hsq (j : Fin 6) : 0 ≤ x j ^ 2 := sq_nonneg (x j)
    exact hx (funext fun i ↦ sq_eq_zero_iff.mp (by
      fin_cases i <;> dsimp <;> nlinarith
        [sq_nonneg (x 0 + x 1 + x 2 + x 3 + x 4 + (2 / 25 : ℝ) * x 5),
          hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, hsq 5]))

theorem counterexampleKernel6_isKernelMatrix : IsKernelMatrix counterexampleKernel6 := by
  have hp : ∀ i j : Fin 6, 0 < counterexampleKernel6 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [counterexampleKernel6]
  rw [isKernelMatrix_iff]
  refine ⟨counterexampleKernel6_posDef.posSemidef, ⟨fun i j ↦ (hp i j).le, fun i j ↦ ?_⟩, ?_⟩
  · refine ⟨@Quiver.Hom.toPath (Fin 6) counterexampleKernel6.toQuiver i j ⟨hp i j⟩, ?_⟩
    simp [@Quiver.Path.length_toPath (Fin 6) counterexampleKernel6.toQuiver i j]
  · intro i; fin_cases i <;> norm_num [counterexampleKernel6]

theorem isUnit_kernelDenoiser_counterexampleKernel6_det :
    IsUnit (kernelDenoiser counterexampleKernel6).det := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact (isUnit_kernelDenoiser_det_iff counterexampleKernel6_isKernelMatrix).mpr
    counterexampleKernel6_posDef.det_pos.ne'.isUnit

theorem not_isSymm_kernelDenoiser_counterexampleKernel6 :
    ¬ (kernelDenoiser counterexampleKernel6).IsSymm := by
  intro h; have heq := congr_fun (congr_fun h.eq 0) 5
  simp only [transpose_apply, kernelDenoiser_apply counterexampleKernel6_isKernelMatrix,
    degreeVec_apply, Fin.sum_univ_six] at heq; norm_num [counterexampleKernel6] at heq

theorem counterexampleInpainting6_isInpaintingMatrix :
    IsInpaintingMatrix counterexampleInpainting6 :=
  isInpaintingMatrix_iff.mpr ⟨⟨fun i ↦ if i = 5 then 1 else 0, rfl,
    fun i ↦ by fin_cases i <;> norm_num⟩, ⟨5, by simp [counterexampleInpainting6]⟩⟩

private theorem degreeVec_counterexampleKernel6 (i : Fin 6) :
    degreeVec counterexampleKernel6 i = if i.val < 5 then 76 / 25 else 6 / 5 := by
  fin_cases i <;> simp [degreeVec_apply, Fin.sum_univ_six, counterexampleKernel6] <;> norm_num

private theorem admmSpectralFactor_counterexampleKernel6_le :
    admmSpectralFactor (kernelDenoiser counterexampleKernel6) ≤ 51 / 76 := by
  let K := counterexampleKernel6; let hK := counterexampleKernel6_isKernelMatrix
  rw [admmSpectralFactor_def]
  refine csSup_le ((spectrum_kernelDenoiser_diff_one_nonempty hK).image _ |>
    fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ⟩) ?_
  rintro _ ⟨lam, ⟨hlam, hne⟩, rfl⟩
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hlam
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have he (i : Fin 6) : ∑ j : Fin 6, kernelDenoiser K i j * v j = lam * v i :=
    congr_fun (by simpa using hv.apply_eq_smul : kernelDenoiser K *ᵥ v = lam • v) i
  simp only [K, kernelDenoiser_apply hK, Fin.sum_univ_six, degreeVec_counterexampleKernel6] at he
  have he0 := he 0; have he1 := he 1; have he2 := he 2
  have he3 := he 3; have he4 := he 4; have he5 := he 5
  norm_num [counterexampleKernel6] at he0 he1 he2 he3 he4 he5
  by_cases h2 : lam = 25 / 152
  · rw [h2]; norm_num
  · have hs {a b : ℝ} (h : (lam - 25 / 152) * (a - b) = 0) : a = b :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h2))
    have hv1 : v 1 = v 0 := hs (by rw [sub_mul, mul_sub, mul_sub]; linarith)
    have hv2 : v 2 = v 0 := hs (by rw [sub_mul, mul_sub, mul_sub]; linarith)
    have hv3 : v 3 = v 0 := hs (by rw [sub_mul, mul_sub, mul_sub]; linarith)
    have hv4 : v 4 = v 0 := hs (by rw [sub_mul, mul_sub, mul_sub]; linarith)
    rw [hv1, hv2, hv3, hv4] at he0 he5
    have hv5 : v 5 = 76 * (lam * v 0) - 75 * v 0 := by linarith
    rw [hv5] at he5
    have hpoly : (lam - 1) * (228 * lam - 187) * v 0 = 0 := by ring_nf at he5 ⊢; linarith
    rcases mul_eq_zero.mp hpoly with hfac | hv0
    · rw [show lam = 187 / 228 by
        linarith [(mul_eq_zero.mp hfac).resolve_left
          (sub_ne_zero.mpr (Set.mem_singleton_iff.not.mp hne))]]; norm_num
    · have hv50 : v 5 = 0 := by rw [hv5, hv0]; norm_num
      rw [hv0] at hv1 hv2 hv3 hv4
      exact False.elim (hv.2 (funext fun i ↦ by fin_cases i <;> assumption))

/-- **Genuine-carrier counterexample refuting the literal Theorem 7 bound**
(`README.md#formalization-notes`):
at $\rho = 100$ on `Fin 6`, `counterexampleKernel6` and `counterexampleInpainting6` satisfy all
assumptions of Theorem 7, yet $\|J_s\|_D^2 > \zeta_*^2 + (1 - \zeta_*^2)(1 - (1 - \theta^2)
\mu / \|D\|_2)$. -/
theorem errata_counterexample_thm_inp_bound_Js :
    IsKernelMatrix counterexampleKernel6 ∧
      IsUnit (kernelDenoiser counterexampleKernel6).det ∧
      IsInpaintingMatrix counterexampleInpainting6 ∧
      admmSpectralFactor (kernelDenoiser counterexampleKernel6) ^ 2 +
          (1 - admmSpectralFactor (kernelDenoiser counterexampleKernel6) ^ 2) *
            (1 - (1 - inpaintingAdmmTheta counterexampleKernel6 100 ^ 2) *
              (inpaintingRate counterexampleInpainting6 / ‖degreeMatrix counterexampleKernel6‖)) <
        dOpNorm (degreeMatrix counterexampleKernel6)
          (scAdmmCompOp counterexampleKernel6 counterexampleInpainting6 100) ^ 2 := by
  let K := counterexampleKernel6; let A := counterexampleInpainting6
  let hK := counterexampleKernel6_isKernelMatrix
  let hA := counterexampleInpainting6_isInpaintingMatrix; let D := degreeMatrix K
  refine ⟨hK, isUnit_kernelDenoiser_counterexampleKernel6_det, hA, ?_⟩
  have hD_norm : ‖D‖ = 76 / 25 := by
    change ‖degreeMatrix K‖ = 76 / 25; rw [norm_degreeMatrix_eq_ciSup hK]
    exact le_antisymm
      (ciSup_le fun i ↦ by rw [degreeVec_counterexampleKernel6]; split_ifs <;> norm_num)
      ((by rw [degreeVec_counterexampleKernel6]; norm_num : (76 / 25 : ℝ) ≤ degreeVec K 0).trans
        (le_ciSup (Set.finite_range (degreeVec K)).bddAbove (0 : Fin 6)))
  have hmem (i : Fin 6) : i ∈ observedPixels A ↔ i = 5 := by
    rw [mem_observedPixels_iff]; fin_cases i <;> simp [A, counterexampleInpainting6]
  have hμ : inpaintingRate A = 1 / 6 := by
    rw [inpaintingRate_def, show observedPixels A = {5} by ext i; simp [hmem]]; norm_num
  have hθ : inpaintingAdmmTheta K 100 = -(303 / 322 : ℝ) := by
    rw [inpaintingAdmmTheta_def]
    exact le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> rw [degreeVec_counterexampleKernel6] <;> norm_num)
      (le_trans (by rw [degreeVec_counterexampleKernel6]; norm_num) (Finset.le_sup' (fun i : Fin 6 ↦
        (1 - 100 * (degreeVec K i)⁻¹) / (1 + 100 * (degreeVec K i)⁻¹))
        (Finset.mem_univ (0 : Fin 6))))
  have hζ₀ := admmSpectralFactor_kernelDenoiser_nonneg_uniform hK
  have hζ_le := admmSpectralFactor_counterexampleKernel6_le
  have hrhs_le : admmSpectralFactor (kernelDenoiser K) ^ 2 +
      (1 - admmSpectralFactor (kernelDenoiser K) ^ 2) *
        (1 - (1 - inpaintingAdmmTheta K 100 ^ 2) * (inpaintingRate A / ‖D‖)) ≤
      (51 / 76 : ℝ) ^ 2 + (1 - (51 / 76 : ℝ) ^ 2) *
        (1 - (1 - (-(303 / 322 : ℝ)) ^ 2) * ((1 / 6 : ℝ) / (76 / 25 : ℝ))) := by
    have : admmSpectralFactor (kernelDenoiser K) ^ 2 ≤ (51 / 76 : ℝ) ^ 2 := by nlinarith
    rw [hθ, hμ, hD_norm]; nlinarith
  have hJ1 : scAdmmCompOp K A 100 *ᵥ 1 = fun i : Fin 6 ↦ if i.val < 5 then 1 else -(247 / 253) := by
    rw [scAdmmCompOp_def, ← mulVec_mulVec,
      (reflectionDenoiser_mulVec_eq_self_iff _ 1).mpr (kernelDenoiser_mulVec_one hK)]
    ext i; rw [scAdmmForwardRefl_mulVec_one_of_inpainting hK hA (by norm_num) i]
    change (if i ∈ observedPixels A then _ else _) = _
    rw [degreeVec_counterexampleKernel6]; fin_cases i <;> simp [hmem]; norm_num
  have hd (x : Fin 6 → ℝ) : dNorm D x ^ 2 = ∑ i : Fin 6, degreeVec K i * x i ^ 2 := by
    rw [show D = diagonal (degreeVec K) from degreeMatrix_def K,
      dNorm_diagonal_sq (fun i ↦ (degreeVec_pos hK i).le)]
  have h1_sq : dNorm D (1 : Fin 6 → ℝ) ^ 2 = 82 / 5 := by
    rw [hd, Fin.sum_univ_six]; simp only [Pi.one_apply, one_pow, mul_one, K,
      degreeVec_counterexampleKernel6]; norm_num
  have hJ1_sq : dNorm D (scAdmmCompOp K A 100 *ᵥ 1) ^ 2 = 76 / 5 + (6 / 5) * (247 / 253) ^ 2 := by
    rw [hd, hJ1, Fin.sum_univ_six]; simp only [K, degreeVec_counterexampleKernel6]; norm_num
  have hlb_sq : dNorm D (scAdmmCompOp K A 100 *ᵥ 1) ^ 2 ≤
      dOpNorm D (scAdmmCompOp K A 100) ^ 2 * dNorm D 1 ^ 2 := by
    simpa [mul_pow] using (sq_le_sq₀ (dNorm_nonneg _ _)
      (mul_nonneg (dOpNorm_nonneg _ _) (dNorm_nonneg _ _))).mpr
        (dNorm_mulVec_le (degreeMatrix_posDef hK) (scAdmmCompOp K A 100) 1)
  rw [h1_sq, hJ1_sq] at hlb_sq; nlinarith

end Theorem7

/-! ### 4. Theorem 8 (`thm:inp-sr-Js`): Sc-PnP-ADMM Deblurring & Superresolution -/

section Theorem8

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

private theorem dOpNorm_degreeMatrix_inv_gram_le_one {K : Matrix ι ι ℝ} (hK : IsKernelMatrix K)
    (A : Matrix m ι ℝ) (hA_norm : ‖A‖ ≤ 1) :
    dOpNorm (degreeMatrix K) ((degreeMatrix K)⁻¹ * (Aᵀ * A)) ≤ 1 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let Sinv : Matrix ι ι ℝ := diagonal fun i ↦ (Real.sqrt (degreeVec K i))⁻¹
  have hdiag : diagonal (fun i ↦ Real.sqrt (degreeVec K i)) * (diagonal (degreeVec K))⁻¹ =
      Sinv := by
    rw [← degreeMatrix_def K, degreeMatrix_inv hK, diagonal_mul_diagonal]; congr 1; ext i
    have hp := Real.sqrt_pos.mpr (degreeVec_pos hK i)
    calc Real.sqrt (degreeVec K i) * (degreeVec K i)⁻¹
        = Real.sqrt (degreeVec K i) *
            (Real.sqrt (degreeVec K i) * Real.sqrt (degreeVec K i))⁻¹ := by
          rw [Real.mul_self_sqrt (degreeVec_pos hK i).le]
      _ = (Real.sqrt (degreeVec K i))⁻¹ := by field_simp [hp.ne']
  rw [show dOpNorm (degreeMatrix K) ((degreeMatrix K)⁻¹ * (Aᵀ * A)) = ‖Sinv * (Aᵀ * A) * Sinv‖ by
    rw [degreeMatrix_def, dOpNorm_diagonal_eq_l2_opNorm (degreeVec_pos hK), ← mul_assoc, hdiag]]
  have hS := norm_inv_sqrt_degreeMatrix_le_one hK
  have hAA : ‖Aᵀ * A‖ ≤ 1 := by
    have h1 := (l2_opNorm_conjTranspose_mul_self A).le
    rw [conjTranspose_eq_transpose_of_trivial] at h1
    exact h1.trans ((mul_le_mul hA_norm hA_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  exact ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
    (norm_nonneg _))).trans
    ((mul_le_mul ((mul_le_mul hS hAA (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      hS (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

private theorem exists_eigenvector_dOpNorm [Nonempty ι] {D E : Matrix ι ι ℝ} (hD : D.PosDef)
    (hDE : (D * E).IsSymm) (hspec : ∀ μ ∈ spectrum ℝ E, 0 ≤ μ) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ E *ᵥ u = dOpNorm D E • u := by
  have _ : Fact D.PosDef := ⟨hD⟩
  have _ : Nontrivial (QuadraticSpace D) := let ⟨i₀⟩ := ‹Nonempty ι›
    ⟨⟨0, toQuadratic D 1, fun h ↦ one_ne_zero
      (congr_fun (congr_arg QuadraticSpace.ofQuadratic h) i₀).symm⟩⟩
  have hEsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    ((isSelfAdjoint_toQuadraticCLM_iff D E).mpr hDE)
  set n := Module.finrank ℝ (QuadraticSpace D)
  have hn : Module.finrank ℝ (QuadraticSpace D) = n := rfl
  let b := hEsym.eigenvectorBasis hn
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i ↦ |hEsym.eigenvalues hn i|) ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
  have hnorm_eq : ‖toQuadraticCLM D E‖ = |hEsym.eigenvalues hn i₀| := by
    refine le_antisymm ((toQuadraticCLM D E).opNorm_le_bound (abs_nonneg _) fun x ↦ ?_) ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp ?_
      rw [mul_pow, show toQuadraticCLM D E x = (toQuadraticCLM D E : _ →ₗ[ℝ] _) x from rfl,
        LinearMap.sq_norm_apply_eq_sum_of_eigenbasis _ b (hEsym.apply_eigenvectorBasis hn) x,
        ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hi₀ i (Finset.mem_univ i))
    · have hle := (toQuadraticCLM D E).le_opNorm (b i₀)
      rw [show toQuadraticCLM D E (b i₀) = hEsym.eigenvalues hn i₀ • b i₀ from
        hEsym.apply_eigenvectorBasis hn i₀, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i₀,
        mul_one] at hle; simpa using hle
  have hμ_nn : 0 ≤ hEsym.eigenvalues hn i₀ := hspec _ <| by
    rw [← spectrum_toQuadraticCLM D E]; exact isSymmetric_eigenvalues_mem_spectrum hEsym hn i₀
  have hα : hEsym.eigenvalues hn i₀ = dOpNorm D E := by
    rw [← abs_of_nonneg hμ_nn, ← hnorm_eq, dOpNorm_eq_norm_toQuadraticCLM D E]
  refine ⟨(b i₀).ofQuadratic, fun h0 ↦ ?_, ?_⟩
  · have h1 := b.orthonormal.1 i₀; simp [QuadraticSpace.ext h0] at h1
  · simpa using congr_arg QuadraticSpace.ofQuadratic
      (hα ▸ hEsym.apply_eigenvectorBasis hn i₀ : toQuadraticCLM D E (b i₀) = dOpNorm D E • b i₀)

private theorem dOpNorm_scAdmmCompOp_sq_le_of_nonneg_gram [Nonempty ι] {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (A : Matrix m ι ℝ) (hA_norm : ‖A‖ ≤ 1)
    (hAA_nn : ∀ i j : ι, 0 ≤ (Aᵀ * A) i j) {ρ : ℝ} (hρ : 0 < ρ) :
    dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ) ^ 2 ≤
      admmSpectralFactor (kernelDenoiser K) ^ 2 +
        (1 - admmSpectralFactor (kernelDenoiser K) ^ 2) *
          (1 - (‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 /
              ((Fintype.card ι : ℝ) ^ 2 * ‖degreeMatrix K‖ ^ 2)) *
            (4 * ρ / (1 + ρ) ^ 2)) := by
  let D := degreeMatrix K; let E := D⁻¹ * (Aᵀ * A)
  have hD_pd : D.PosDef := degreeMatrix_posDef hK
  have hE_nn (i j : ι) : 0 ≤ E i j := by
    dsimp only [E, D]; rw [degreeMatrix_inv hK, diagonal_mul]
    exact mul_nonneg (inv_nonneg.mpr (degreeVec_pos hK i).le) (hAA_nn i j)
  let α := dOpNorm D E; have hα₀ : 0 ≤ α := dOpNorm_nonneg D E
  have hα₁ : α ≤ 1 := dOpNorm_degreeMatrix_inv_gram_le_one hK A hA_norm
  obtain ⟨r, hr₀, hr_rad, v, hv_nn, hv_ne, hEv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hE_nn
  have hr_eq : r = α := le_antisymm
    (le_of_mul_le_mul_right (by
      have hnorm := dNorm_mulVec_le hD_pd E v
      rwa [hEv, dNorm_smul, abs_of_nonneg hr₀] at hnorm) (dNorm_pos_of_ne_zero hD_pd hv_ne))
    (by
      obtain ⟨u, hu_ne, hEu⟩ := exists_eigenvector_dOpNorm hD_pd
        (isSymm_degreeMatrix_mul_inv_gram hK A)
        (fun _ hμ ↦ nonneg_of_mem_spectrum_degreeMatrix_inv_gram hK A hμ)
      have hrad := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hE_nn
        (fun i ↦ abs_nonneg (u i)) (fun hy0 ↦ hu_ne (funext fun i ↦
          abs_eq_zero.mp (congr_fun hy0 i))) fun i ↦ by
        have hEu_i : (E *ᵥ u) i = α * u i := congr_fun hEu i
        calc (α • fun j ↦ |u j|) i = |α| * |u i| := by simp [abs_of_nonneg hα₀]
          _ = |α * u i| := (abs_mul α (u i)).symm
          _ = |∑ j, E i j * u j| := by rw [← hEu_i, mulVec, dotProduct]
          _ ≤ ∑ j, |E i j * u j| := Finset.abs_sum_le_sum_abs _ _
          _ = (E *ᵥ fun j ↦ |u j|) i := by
            simp only [mulVec, dotProduct, abs_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (hE_nn i j)]
      rw [hr_rad] at hrad; exact (ENNReal.ofReal_le_ofReal_iff hr₀).mp hrad)
  have hv_pos : 0 < dNorm D v := dNorm_pos_of_ne_zero hD_pd hv_ne
  let w : ι → ℝ := (dNorm D v)⁻¹ • v
  have hw_norm : dNorm D w = 1 := by
    rw [dNorm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hEw : E *ᵥ w = α • w := by rw [mulVec_smul, hEv, hr_eq, smul_smul, smul_smul, mul_comm]
  have hw_inner : 1 ≤ dInner D w 1 := by
    have hw_nn (i : ι) : 0 ≤ w i := mul_nonneg (inv_nonneg.mpr hv_pos.le) (hv_nn i)
    have hsq_eq : (1 : ℝ) = ∑ i, degreeVec K i * w i ^ 2 := by
      rw [← one_pow 2, ← hw_norm, show D = diagonal (degreeVec K) from degreeMatrix_def K,
        dNorm_diagonal_sq (fun j ↦ (degreeVec_pos hK j).le)]
    have hw_le_one (i : ι) : w i ≤ 1 := by
      have hsq : w i ^ 2 ≤ 1 := (le_mul_of_one_le_left (sq_nonneg _) (one_le_degreeVec hK i)).trans
        (hsq_eq ▸ Finset.single_le_sum (fun j _ ↦ mul_nonneg (degreeVec_pos hK j).le
          (sq_nonneg _)) (Finset.mem_univ i))
      nlinarith [hw_nn i]
    calc (1 : ℝ) = ∑ i, degreeVec K i * w i ^ 2 := hsq_eq
      _ ≤ ∑ i, degreeVec K i * w i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by nlinarith [hw_nn i, hw_le_one i]) (degreeVec_pos hK i).le
      _ = dInner D w 1 := by
          rw [show D = diagonal (degreeVec K) from degreeMatrix_def K, dInner_diagonal]; simp
  let ξ := (1 - ρ * α) / (1 + ρ * α)
  have hFsw : scAdmmForwardRefl K A ρ *ᵥ w = ξ • w := by
    have h1_pos : 0 < 1 + ρ * α := by positivity
    have hMw : ((1 : Matrix ι ι ℝ) + ρ • E) *ᵥ w = (1 + ρ * α) • w := by
      rw [add_mulVec, one_mulVec, smul_mulVec, hEw, smul_smul, add_smul, one_smul]
    have hMinvw : ((1 : Matrix ι ι ℝ) + ρ • E)⁻¹ *ᵥ w = (1 + ρ * α)⁻¹ • w := by
      have h := congr_arg (((1 : Matrix ι ι ℝ) + ρ • E)⁻¹ *ᵥ ·) hMw
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_one_add_smul_degreeMatrix_inv_gram_det hK A
        hρ.le), one_mulVec, mulVec_smul] at h
      calc ((1 : Matrix ι ι ℝ) + ρ • E)⁻¹ *ᵥ w
          = (1 + ρ * α)⁻¹ • ((1 + ρ * α) • (((1 : Matrix ι ι ℝ) + ρ • E)⁻¹ *ᵥ w)) := by
            rw [smul_smul, inv_mul_cancel₀ h1_pos.ne', one_smul]
        _ = (1 + ρ * α)⁻¹ • w := by rw [← h]
    rw [scAdmmForwardRefl_def, sub_mulVec, smul_mulVec, one_mulVec]
    change (2 : ℝ) • (((1 : Matrix ι ι ℝ) + ρ • E)⁻¹ *ᵥ w) - w = ξ • w
    rw [hMinvw, smul_smul]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ξ]
    field_simp [h1_pos.ne']; ring
  have htemp1 := dNorm_mulVec_sq_le_sub_dInner_sq hD_pd
    (isSymm_degreeMatrix_mul_scAdmmForwardRefl hK A hρ.le)
    (spectrum_scAdmmForwardRefl_subset_Icc hK A hρ.le) hw_norm hFsw 1
  have h1_pos : 0 < dNorm D 1 ^ 2 := sq_pos_of_pos (dNorm_degreeMatrix_one_pos hK)
  have hα_rayleigh : ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 / dNorm D 1 ^ 2 ≤ α := by
    have hDE1 : dInner D 1 (E *ᵥ 1) = ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 := by
      dsimp only [E, D]
      rw [dInner_def, mulVec_mulVec, ← mul_assoc, mul_nonsing_inv _ (isUnit_degreeMatrix_det hK),
        one_mul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    have hcs : dInner D 1 (E *ᵥ 1) ≤ dNorm D 1 * (α * dNorm D 1) := by
      have _ : Fact D.PosDef := ⟨hD_pd⟩
      calc dInner D 1 (E *ᵥ 1) = ⟪toQuadratic D 1, toQuadratic D (E *ᵥ 1)⟫ := rfl
        _ ≤ ‖toQuadratic D 1‖ * ‖toQuadratic D (E *ᵥ 1)‖ := real_inner_le_norm _ _
        _ = dNorm D 1 * dNorm D (E *ᵥ 1) := by simp
        _ ≤ dNorm D 1 * (α * dNorm D 1) :=
          mul_le_mul_of_nonneg_left (dNorm_mulVec_le hD_pd E 1) (dNorm_nonneg _ _)
    rw [div_le_iff₀ h1_pos]; nlinarith [dNorm_nonneg D 1]
  have hD_norm_pos : 0 < ‖D‖ := lt_of_lt_of_le one_pos (one_le_norm_degreeMatrix hK)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h1_le : dNorm D 1 ^ 2 ≤ (Fintype.card ι : ℝ) * ‖D‖ := dNorm_degreeMatrix_one_sq_le hK
  have hprod_le : (‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 / ((Fintype.card ι : ℝ) ^ 2 * ‖D‖ ^ 2)) *
      (4 * ρ / (1 + ρ) ^ 2) * dNorm D 1 ^ 2 ≤ (1 - ξ ^ 2) * dInner D w 1 ^ 2 := by
    have hξ_id : 1 - ξ ^ 2 = 4 * ρ * α / (1 + ρ * α) ^ 2 := by
      have hden : (0 : ℝ) < 1 + ρ * α := by positivity
      dsimp only [ξ]; field_simp [hden.ne']; ring
    have hstep1 : 4 * ρ * α / (1 + ρ) ^ 2 ≤ (1 - ξ ^ 2) * dInner D w 1 ^ 2 := by
      have hden_le : (1 + ρ * α) ^ 2 ≤ (1 + ρ) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr (by nlinarith)
      rw [hξ_id]; exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans
        (le_mul_of_one_le_right (by positivity) (by nlinarith))
    have hα_mul : ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 / ((Fintype.card ι : ℝ) * ‖D‖) ≤ α :=
      (div_le_div_of_nonneg_left (sq_nonneg _) h1_pos h1_le).trans hα_rayleigh
    have hsq_div : ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 / ((Fintype.card ι : ℝ) ^ 2 * ‖D‖ ^ 2) *
        dNorm D 1 ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 / ((Fintype.card ι : ℝ) * ‖D‖) :=
      (mul_le_mul_of_nonneg_left h1_le (by positivity)).trans_eq
        (by field_simp [hcard_pos.ne', hD_norm_pos.ne'])
    calc (‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 / ((Fintype.card ι : ℝ) ^ 2 * ‖D‖ ^ 2)) *
          (4 * ρ / (1 + ρ) ^ 2) * dNorm D 1 ^ 2
        = (‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 / ((Fintype.card ι : ℝ) ^ 2 * ‖D‖ ^ 2) *
            dNorm D 1 ^ 2) * (4 * ρ / (1 + ρ) ^ 2) := by ring
      _ ≤ (‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 / ((Fintype.card ι : ℝ) * ‖D‖)) *
            (4 * ρ / (1 + ρ) ^ 2) := mul_le_mul_of_nonneg_right hsq_div (by positivity)
      _ ≤ α * (4 * ρ / (1 + ρ) ^ 2) := mul_le_mul_of_nonneg_right hα_mul (by positivity)
      _ = 4 * ρ * α / (1 + ρ) ^ 2 := by ring
      _ ≤ (1 - ξ ^ 2) * dInner D w 1 ^ 2 := hstep1
  have hF_norm : dNorm D (scAdmmForwardRefl K A ρ *ᵥ 1) ^ 2 / dNorm D 1 ^ 2 ≤
      1 - (‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 / ((Fintype.card ι : ℝ) ^ 2 * ‖D‖ ^ 2)) *
        (4 * ρ / (1 + ρ) ^ 2) := by
    rw [div_le_iff₀ h1_pos, sub_mul, one_mul]; linarith
  have hζ₀ := admmSpectralFactor_kernelDenoiser_nonneg_uniform hK
  have hζ₁ := admmSpectralFactor_kernelDenoiser_le_one_uniform hK
  exact (dOpNorm_scAdmmCompOp_sq_le_of_isKernelMatrix hK A hρ.le).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hF_norm (by nlinarith)) _)

/-- **Theorem 8 (Deblurring, `thm:inp-sr-Js`, L848)**: for any kernel matrix $K$, blur
operator $B$, and $\rho > 0$,
$\|J_s\|_D^2 \le \zeta_*^2 + (1 - \zeta_*^2)\left(1 - \frac{1}{n\|D\|_2^2}
\frac{4\rho}{(1 + \rho)^2}\right)$. -/
theorem dOpNorm_scAdmmCompOp_sq_le_of_blur [Nonempty ι] {K B : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hB : IsBlurMatrix B) {ρ : ℝ} (hρ : 0 < ρ) :
    dOpNorm (degreeMatrix K) (scAdmmCompOp K B ρ) ^ 2 ≤
      admmSpectralFactor (kernelDenoiser K) ^ 2 +
        (1 - admmSpectralFactor (kernelDenoiser K) ^ 2) *
          (1 - (1 / ((Fintype.card ι : ℝ) * ‖degreeMatrix K‖ ^ 2)) *
            (4 * ρ / (1 + ρ) ^ 2)) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbound := dOpNorm_scAdmmCompOp_sq_le_of_nonneg_gram hK B (norm_blur_le_one hB)
    hB.transpose_mul_self_nonneg hρ
  rw [norm_mulVec_one_sq_of_blur hB] at hbound
  rwa [show (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) ^ 2 * ‖degreeMatrix K‖ ^ 2) =
    1 / ((Fintype.card ι : ℝ) * ‖degreeMatrix K‖ ^ 2) by field_simp [hcard]] at hbound

/-- Strict contraction $\|J_s\|_D < 1$ in Theorem 8 (deblurring) when $\det W \neq 0$ (`L905`). -/
theorem dOpNorm_scAdmmCompOp_lt_one_of_blur [Nonempty ι] {K B : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hdet : IsUnit (kernelDenoiser K).det) (hB : IsBlurMatrix B)
    {ρ : ℝ} (hρ : 0 < ρ) : dOpNorm (degreeMatrix K) (scAdmmCompOp K B ρ) < 1 := by
  have hD := lt_of_lt_of_le one_pos (one_le_norm_degreeMatrix hK)
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  exact lt_one_of_sq_le_convex (dOpNorm_nonneg _ _)
    (admmSpectralFactor_kernelDenoiser_nonneg_uniform hK)
    (admmSpectralFactor_kernelDenoiser_lt_one_uniform hK hdet)
    (sub_lt_self _ (by positivity)) (dOpNorm_scAdmmCompOp_sq_le_of_blur hK hB hρ)

/-- **Theorem 8 (Superresolution, `thm:inp-sr-Js`, L852)**: for any kernel matrix $K$,
superresolution operator $A \in \mathbb{R}^{m \times n}$ with subsampling rate $\mu = m / n$,
and $\rho > 0$,
$\|J_s\|_D^2 \le \zeta_*^2 + (1 - \zeta_*^2)\left(1 - \frac{\mu}{n\|D\|_2^2}
\frac{4\rho}{(1 + \rho)^2}\right)$. -/
theorem dOpNorm_scAdmmCompOp_sq_le_of_superresolution {K : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (hK : IsKernelMatrix K) (hA : IsSuperresolutionMatrix A) {ρ : ℝ} (hρ : 0 < ρ) :
    dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ) ^ 2 ≤
      admmSpectralFactor (kernelDenoiser K) ^ 2 +
        (1 - admmSpectralFactor (kernelDenoiser K) ^ 2) *
          (1 - (subsamplingRate m ι / ((Fintype.card ι : ℝ) * ‖degreeMatrix K‖ ^ 2)) *
            (4 * ρ / (1 + ρ) ^ 2)) := by
  have : Nonempty ι := hA.nonempty_right
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbound := dOpNorm_scAdmmCompOp_sq_le_of_nonneg_gram hK A (norm_superresolution_le_one hA)
    hA.transpose_mul_self_nonneg hρ
  rw [norm_mulVec_one_sq_of_superresolution hA] at hbound
  rwa [show subsamplingRate m ι * (Fintype.card ι : ℝ) /
      ((Fintype.card ι : ℝ) ^ 2 * ‖degreeMatrix K‖ ^ 2) =
    subsamplingRate m ι / ((Fintype.card ι : ℝ) * ‖degreeMatrix K‖ ^ 2) by field_simp [hcard]] at
    hbound

/-- Strict contraction $\|J_s\|_D < 1$ in Theorem 8 (superresolution) when $\det W \neq 0$
(`L905`). -/
theorem dOpNorm_scAdmmCompOp_lt_one_of_superresolution {K : Matrix ι ι ℝ} {A : Matrix m ι ℝ}
    (hK : IsKernelMatrix K) (hdet : IsUnit (kernelDenoiser K).det)
    (hA : IsSuperresolutionMatrix A) {ρ : ℝ} (hρ : 0 < ρ) :
    dOpNorm (degreeMatrix K) (scAdmmCompOp K A ρ) < 1 := by
  have : Nonempty ι := hA.nonempty_right
  have hD := lt_of_lt_of_le one_pos (one_le_norm_degreeMatrix hK)
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hμ := subsamplingRate_pos_of_superresolution hA
  exact lt_one_of_sq_le_convex (dOpNorm_nonneg _ _)
    (admmSpectralFactor_kernelDenoiser_nonneg_uniform hK)
    (admmSpectralFactor_kernelDenoiser_lt_one_uniform hK hdet)
    (sub_lt_self _ (by positivity)) (dOpNorm_scAdmmCompOp_sq_le_of_superresolution hK hA hρ)

end Theorem8

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness -/

section JointNonVacuity

/-- **Intended-domain joint non-vacuity witness**: the concrete `Fin 3` nonsymmetric invertible
kernel matrix `exampleKernelMatrix` simultaneously satisfies the hypotheses and strict `< 1`
contraction bounds of Theorem 7 (repaired) for inpainting and Theorem 8 for both deblurring and
`Fin 2 → Fin 3` superresolution, while `(1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • uniformBlurMatrix (Fin 3)`
jointly exercises Theorem 6 (`norm_admmCompOp_lt_one_of_{inpainting,blur}`) for an invertible
symmetric denoiser. -/
theorem intendedDomain_scAdmm_contraction_witness :
    let K := exampleKernelMatrix
    let B : Matrix (Fin 3) (Fin 3) ℝ := uniformBlurMatrix (Fin 3)
    let W_sym : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • B
    let A_inp : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun i ↦ if i = 0 then 1 else 0
    let S : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun r j ↦ if j = ⟨r.val, by omega⟩ then 1 else 0
    let A_sr : Matrix (Fin 2) (Fin 3) ℝ := S * B
    IsKernelMatrix K ∧ IsUnit (kernelDenoiser K).det ∧ ¬ (kernelDenoiser K).IsSymm ∧
      IsSymmetricDenoiser W_sym ∧ IsUnit W_sym.det ∧
      IsInpaintingMatrix A_inp ∧ IsBlurMatrix B ∧ IsSuperresolutionMatrix A_sr ∧
      dOpNorm (degreeMatrix K) (scAdmmCompOp K A_inp 1) < 1 ∧
      dOpNorm (degreeMatrix K) (scAdmmCompOp K B 1) < 1 ∧
      dOpNorm (degreeMatrix K) (scAdmmCompOp K A_sr 1) < 1 ∧
      ‖admmCompOp W_sym A_inp 1‖ < 1 ∧ ‖admmCompOp W_sym B 1‖ < 1 := by
  let K := exampleKernelMatrix
  let B : Matrix (Fin 3) (Fin 3) ℝ := uniformBlurMatrix (Fin 3)
  let W_sym : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • B
  let A_inp : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun i ↦ if i = 0 then 1 else 0
  let S : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun r j ↦ if j = ⟨r.val, by omega⟩ then 1 else 0
  let A_sr : Matrix (Fin 2) (Fin 3) ℝ := S * B
  have hK := exampleKernelMatrix_isKernelMatrix
  have hdet := isUnit_kernelDenoiser_exampleKernelMatrix_det
  have hA_inp : IsInpaintingMatrix A_inp := isInpaintingMatrix_iff.mpr
    ⟨⟨fun i ↦ if i = 0 then 1 else 0, rfl, fun i ↦ by fin_cases i <;> norm_num⟩,
      ⟨0, by simp [A_inp]⟩⟩
  have hB := isBlurMatrix_uniformBlurMatrix (Fin 3)
  have hS : IsSubsamplingMatrix S := isSubsamplingMatrix_iff.mpr
    ⟨inferInstance, ⟨⟨fun r ↦ ⟨r.val, by omega⟩, fun _ _ h ↦ by ext; exact Fin.mk.inj h⟩,
      fun _ _ ↦ rfl⟩⟩
  have hA_sr : IsSuperresolutionMatrix A_sr := isSuperresolutionMatrix_iff.mpr ⟨S, B, hS, hB, rfl⟩
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hW_pd : W_sym.PosDef := posDef_iff_dotProduct_mulVec.mpr ⟨by
    change W_symᵀ = W_sym; dsimp only [W_sym]
    rw [transpose_add, transpose_smul, transpose_smul, transpose_one,
      uniformBlurMatrix_transpose], fun x hx ↦ by
    have hq : star x ⬝ᵥ (W_sym *ᵥ x) =
        (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (1 / 6 : ℝ) * (x 0 + x 1 + x 2) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, star_trivial, W_sym, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, B, uniformBlurMatrix_apply,
        Fintype.card_fin]
      norm_num; ring
    have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra hle; apply hx; ext i
      have hi : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
      have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
      have h1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)])
      have h2 : x 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      fin_cases i <;> simp [h0, h1, h2]
    rw [hq]; nlinarith [sq_nonneg (x 0 + x 1 + x 2)]⟩
  have hW_det : IsUnit W_sym.det := (isUnit_iff_isUnit_det _).mp hW_pd.isUnit
  have hW_irr : W_sym.IsIrreducible := by
    have hp : ∀ i j : Fin 3, 0 < W_sym i j := fun i j ↦ by
      dsimp only [W_sym, B]
      fin_cases i <;> fin_cases j <;> simp [uniformBlurMatrix_apply] <;> norm_num
    exact ⟨fun i j ↦ (hp i j).le, fun i j ↦
      ⟨@Quiver.Hom.toPath _ W_sym.toQuiver i j ⟨hp i j⟩,
        by simp [@Quiver.Path.length_toPath _ W_sym.toQuiver i j]⟩⟩
  have hW_one : W_sym *ᵥ 1 = 1 := by
    rw [show W_sym = (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • B from rfl, add_mulVec, smul_mulVec,
      smul_mulVec, one_mulVec, hB.mulVec_one, ← add_smul]
    norm_num
  have hW_sym : IsSymmetricDenoiser W_sym :=
    isSymmetricDenoiser_iff.mpr ⟨hW_pd.posSemidef, hW_irr, hW_one⟩
  exact ⟨hK, hdet, not_isSymm_kernelDenoiser_exampleKernelMatrix, hW_sym, hW_det, hA_inp, hB,
    hA_sr, dOpNorm_scAdmmCompOp_lt_one_of_inpainting hK hdet hA_inp one_pos,
    dOpNorm_scAdmmCompOp_lt_one_of_blur hK hdet hB one_pos,
    dOpNorm_scAdmmCompOp_lt_one_of_superresolution hK hdet hA_sr one_pos,
    norm_admmCompOp_lt_one_of_inpainting hW_sym hW_det hA_inp one_pos,
    norm_admmCompOp_lt_one_of_blur hW_sym hW_det hB one_pos⟩

end JointNonVacuity

end Papers.arxiv_2505_15318
