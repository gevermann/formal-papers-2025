module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.CauchyPressure
public import Papers.arxiv_2504_09600.IsotropicConvexity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Compressible Neo-Hookean Stored Energy and Hydrostatic Pressure Comparison

This module formalizes Section 6.3 (`\label{62}`) of Rosakis, *Uniqueness for Some Mixed Problems of
Nonlinear Elastostatics*:

1. **2D compressible Neo-Hookean stored energy**: for
   $W_{\mathrm{NH}}(F) = \frac{1}{2}|F|^2 + \gamma^{-1}(\det F)^{-\gamma}$ ($\gamma \ge 1$),
   every $F_0 \in \mathrm{Lin}_2^+$ with $\det F_0 > 1$ (including states of uniaxial tension) is a
   point of strict convexity of $W_{\mathrm{NH}}$, whereas every $F_0 \in \mathrm{Lin}_2^+$ with
   $\det F_0 < 1$ (including states of uniaxial compression) violates the pairwise nondecreasing
   stress inequality and fails to be a point of convexity of $W_{\mathrm{NH}}$.
2. **Hydrostatic pressure comparison**: in dimension $N \ge 2$, whenever a dilatation $J_0 > 0$
   has negative hydrostatic pressure $\varphi'(J_0) < 0$, the homogeneous dilatation
   $F_0 = J_0^{1/N} I$ is not a point of convexity of $W$, even when $J_0$ is a point of convexity
   of $\varphi$ so uniqueness still holds for Problem B.

## Main declarations

- `Papers.«arxiv-2504.09600».neoHookeanEnergy2D`,
  `Papers.«arxiv-2504.09600».neoHookeanStretch2D`,
  `Papers.«arxiv-2504.09600».isStoredEnergy_neoHookeanEnergy2D`,
  `Papers.«arxiv-2504.09600».isIsotropicEnergy_neoHookeanEnergy2D`,
  `Papers.«arxiv-2504.09600».isStrictRankOneConvexEnergy_neoHookeanEnergy2D`,
  `Papers.«arxiv-2504.09600».isStrictConvexAt_neoHookeanEnergy2D_of_one_lt_det`,
  `Papers.«arxiv-2504.09600».not_isConvexAt_neoHookeanEnergy2D_of_det_lt_one`: 2D compressible
  Neo-Hookean stored energy and convexity classification across $\det F_0 > 1$ vs. $\det F_0 < 1$.
- `Papers.«arxiv-2504.09600».not_isConvexAt_dilatation_of_deriv_neg`: failure of matrix convexity at
  $F_0 = J_0^{1/N} I$ under hydrostatic pressure $\varphi'(J_0) < 0$.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 6.3 (`\label{62}`): `Papers.«arxiv-2504.09600».neoHookeanEnergy2D`,
  `Papers.«arxiv-2504.09600».neoHookeanStretch2D`,
  `Papers.«arxiv-2504.09600».isStrictConvexAt_neoHookeanEnergy2D_of_one_lt_det`,
  `Papers.«arxiv-2504.09600».not_isConvexAt_neoHookeanEnergy2D_of_det_lt_one`,
  `Papers.«arxiv-2504.09600».not_isConvexAt_dilatation_of_deriv_neg`.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

/-! ### Shared 2D Matrix Norm, Determinant, and Rank-One Calculus Helpers -/

lemma norm_sq_finTwo (F : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖F‖ ^ 2 = F 0 0 ^ 2 + F 0 1 ^ 2 + F 1 0 ^ 2 + F 1 1 ^ 2 := by
  rw [← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_eq_sum]
  simp [Fin.sum_univ_two]
  ring

private noncomputable def matEntryCLM {N : ℕ} (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F ↦ F i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

lemma contDiff_norm_sq_matrix {N : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun F : Matrix (Fin N) (Fin N) ℝ ↦ ‖F‖ ^ 2) := by
  have heq : (fun F : Matrix (Fin N) (Fin N) ℝ ↦ ‖F‖ ^ 2) =
      fun F ↦ ∑ i : Fin N, ∑ j : Fin N, (matEntryCLM i j F) ^ 2 := by
    ext F
    rw [← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [matEntryCLM, sq]; rfl
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (matEntryCLM i j).contDiff.pow 2

lemma contDiff_det_finTwo :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun F : Matrix (Fin 2) (Fin 2) ℝ ↦ F.det) := by
  have heq : (fun F : Matrix (Fin 2) (Fin 2) ℝ ↦ F.det) =
      fun F ↦ matEntryCLM (0 : Fin 2) 0 F * matEntryCLM 1 1 F -
        matEntryCLM 0 1 F * matEntryCLM 1 0 F := by
    ext F; exact Matrix.det_fin_two F
  rw [heq]
  exact ((matEntryCLM (0 : Fin 2) 0).contDiff.mul (matEntryCLM 1 1).contDiff).sub
    ((matEntryCLM (0 : Fin 2) 1).contDiff.mul (matEntryCLM 1 0).contDiff)

lemma norm_mul_orthPos {N : ℕ} {F Q R : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ orthPos N) (hR : R ∈ orthPos N) :
    ‖Q * F * R‖ = ‖F‖ := by
  have hsq : ‖Q * F * R‖ ^ 2 = ‖F‖ ^ 2 := by
    rw [← Matrix.frobInner_self_eq_norm_sq, ← Matrix.frobInner_self_eq_norm_sq,
      Matrix.frobInner_def, Matrix.frobInner_def]
    have hQtQ : Qᵀ * Q = 1 := (mem_orthPos_iff.mp hQ).1
    have hRRt : R * Rᵀ = 1 := mul_transpose_of_mem_orthPos hR
    calc ((Q * F * R) * (Q * F * R)ᵀ).trace
        = (Q * F * (R * Rᵀ) * Fᵀ * Qᵀ).trace := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((F * Fᵀ) * (Qᵀ * Q)).trace := by
            rw [hRRt, Matrix.mul_one]
            calc (Q * F * Fᵀ * Qᵀ).trace
                = (Q * (F * Fᵀ * Qᵀ)).trace := by simp only [Matrix.mul_assoc]
              _ = ((F * Fᵀ * Qᵀ) * Q).trace := Matrix.trace_mul_comm _ _
              _ = ((F * Fᵀ) * (Qᵀ * Q)).trace := by simp only [Matrix.mul_assoc]
      _ = (F * Fᵀ).trace := by rw [hQtQ, Matrix.mul_one]
  nlinarith [norm_nonneg (Q * F * R), norm_nonneg F]

lemma det_add_vecMulVec_finTwo (F : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) :
    (F + Matrix.vecMulVec a b).det =
      F.det + Matrix.frobInner (cofactorMatrix F) (Matrix.vecMulVec a b) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.frobInner_eq_sum]
  simp [Fin.sum_univ_two, Matrix.vecMulVec_apply, cofactorMatrix_apply,
    Matrix.adjugate_fin_two]
  ring

/-! ### Section 6.3 (`\label{62}`): 2D Compressible Neo-Hookean Stored Energy -/

/-- The two-dimensional compressible Neo-Hookean stored-energy function
$W_{\mathrm{NH}}(F) = \frac{1}{2}|F|^2 + \gamma^{-1}(\det F)^{-\gamma}$. -/
noncomputable def neoHookeanEnergy2D (γ : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2) * ‖F‖ ^ 2 + (F.det) ^ (-γ) / γ

theorem neoHookeanEnergy2D_def (γ : ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    neoHookeanEnergy2D γ F = (1 / 2) * ‖F‖ ^ 2 + (F.det) ^ (-γ) / γ := by rfl

/-- Symmetric principal-stretch representation
$\Phi_{\mathrm{NH}}(\mu_0, \mu_1) = \frac{1}{2}(\mu_0^2 + \mu_1^2) +
\gamma^{-1}(\mu_0 \mu_1)^{-\gamma}$ of the 2D compressible Neo-Hookean energy. -/
noncomputable def neoHookeanStretch2D (γ : ℝ) (μ : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * (μ 0 ^ 2 + μ 1 ^ 2) + (μ 0 * μ 1) ^ (-γ) / γ

theorem neoHookeanStretch2D_def (γ : ℝ) (μ : Fin 2 → ℝ) :
    neoHookeanStretch2D γ μ = (1 / 2) * (μ 0 ^ 2 + μ 1 ^ 2) + (μ 0 * μ 1) ^ (-γ) / γ := by rfl

/-- `neoHookeanEnergy2D γ` is a $C^2$ stored-energy function on $\mathrm{Lin}_2^+$. -/
theorem isStoredEnergy_neoHookeanEnergy2D (γ : ℝ) :
    IsStoredEnergy (neoHookeanEnergy2D γ) := by
  rw [isStoredEnergy_iff]
  have h1 : ContDiffOn ℝ 2 (fun F : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2) * ‖F‖ ^ 2) (linPos 2) :=
    contDiffOn_const.mul ((contDiff_norm_sq_matrix.of_le le_top).contDiffOn)
  have hdet : ContDiffOn ℝ 2 (fun F : Matrix (Fin 2) (Fin 2) ℝ ↦ F.det) (linPos 2) :=
    (contDiff_det_finTwo.of_le le_top).contDiffOn
  have hdet_ne : ∀ F ∈ linPos 2, F.det ≠ 0 := fun F hF ↦ (mem_linPos_iff.mp hF).ne'
  have h2 : ContDiffOn ℝ 2 (fun F : Matrix (Fin 2) (Fin 2) ℝ ↦ (F.det) ^ (-γ) / γ) (linPos 2) :=
    (hdet.rpow_const_of_ne hdet_ne).div_const γ
  exact h1.add h2

/-- `neoHookeanEnergy2D γ` is isotropic on $\mathrm{Lin}_2^+$. -/
theorem isIsotropicEnergy_neoHookeanEnergy2D (γ : ℝ) :
    IsIsotropicEnergy (neoHookeanEnergy2D γ) := by
  rw [isIsotropicEnergy_iff]
  intro F _ Q hQ R hR
  simp only [neoHookeanEnergy2D_def, norm_mul_orthPos hQ hR, Matrix.det_mul,
    (mem_orthPos_iff.mp hQ).2, (mem_orthPos_iff.mp hR).2, one_mul, mul_one]

/-- On $\mathbb{R}_+^2$, `stretchRep (neoHookeanEnergy2D γ)` agrees with `neoHookeanStretch2D γ`. -/
theorem stretchRep_neoHookeanEnergy2D_eqOn (γ : ℝ) :
    EqOn (stretchRep (neoHookeanEnergy2D γ)) (neoHookeanStretch2D γ) (posOrthant 2) := by
  intro μ _
  rw [stretchRep_apply, neoHookeanEnergy2D_def, neoHookeanStretch2D_def, norm_sq_finTwo,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp

private lemma rpow_neg_div_convex_ineq {γ d₀ d₁ : ℝ} (hγ : 1 ≤ γ) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    d₁ ^ (-γ) / γ - d₀ ^ (-γ) / γ ≥ -(d₀ ^ (-γ - 1)) * (d₁ - d₀) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (-γ) / γ
  let g' : ℝ → ℝ := fun t ↦ -(t ^ (-γ - 1))
  have hγ_pos : 0 < γ := by linarith
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hd := (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl ht_ne)).div_const γ
    refine hd.congr_deriv ?_
    dsimp only [g']
    field_simp [hγ_pos.ne']
  rcases lt_trichotomy d₁ d₀ with hlt | rfl | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun t ht ↦ (hderiv t (lt_of_lt_of_le hd₁ ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (lt_trans hd₁ ht.1))
    have hc_pos : 0 < c := lt_trans hd₁ hc_mem.1
    have hslope : g d₀ - g d₁ = g' c * (d₀ - d₁) :=
      (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hc_eq.symm
    have hmon : d₀ ^ (-γ - 1) ≤ c ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
    dsimp only [g, g'] at hslope
    nlinarith [sub_pos.mpr hlt]
  · simp
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun t ht ↦ (hderiv t (lt_of_lt_of_le hd₀ ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (lt_trans hd₀ ht.1))
    have hc_pos : 0 < c := lt_trans hd₀ hc_mem.1
    have hslope : g d₁ - g d₀ = g' c * (d₁ - d₀) :=
      (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hc_eq.symm
    have hmon : c ^ (-γ - 1) ≤ d₀ ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hd₀ hc_mem.1.le (by linarith)
    dsimp only [g, g'] at hslope
    nlinarith [sub_pos.mpr hgt]

/-- For $\gamma \ge 1$, the 2D compressible Neo-Hookean energy is strictly rank-one convex on
$\mathrm{Lin}_2^+$. -/
theorem isStrictRankOneConvexEnergy_neoHookeanEnergy2D {γ : ℝ} (hγ : 1 ≤ γ) :
    IsStrictRankOneConvexEnergy (neoHookeanEnergy2D γ) := by
  rw [isStrictRankOneConvexEnergy_iff]
  intro A hA F hF hne ⟨a, b, hab⟩
  have hγ_pos : 0 < γ := by linarith
  let H : Matrix (Fin 2) (Fin 2) ℝ := A - F
  have hA_eq : A = F + H := (add_sub_cancel F A).symm
  have hH_ne : H ≠ 0 := sub_ne_zero.mpr hne
  have hH_norm_pos : 0 < ‖H‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH_ne)
  have hnorm_id : ‖A‖ ^ 2 - ‖F‖ ^ 2 = 2 * Matrix.frobInner F H + ‖H‖ ^ 2 := by
    rw [hA_eq, ← Matrix.frobInner_self_eq_norm_sq, ← Matrix.frobInner_self_eq_norm_sq,
      ← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_add_left,
      Matrix.frobInner_add_right, Matrix.frobInner_add_right, Matrix.frobInner_comm H F]
    ring
  have hdet_id : A.det - F.det = Matrix.frobInner (cofactorMatrix F) H := by
    rw [hA_eq, show H = Matrix.vecMulVec a b from hab, det_add_vecMulVec_finTwo]
    ring
  have hfun_eq : neoHookeanEnergy2D γ =
      (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2) * ‖M‖ ^ 2) +
        (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M.det) ^ (-γ) / γ) := by
    ext M; rfl
  have hdiff1 : DifferentiableAt ℝ (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2) * ‖M‖ ^ 2) F :=
    (contDiff_norm_sq_matrix.differentiable (by decide) F).const_mul (1 / 2 : ℝ)
  have hd : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det)
      (fderiv ℝ Matrix.det F) F :=
    (contDiff_det_finTwo.differentiable (by decide) F).hasFDerivAt
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-γ) / γ) (-(F.det ^ (-γ - 1))) F.det := by
    refine ((Real.hasDerivAt_rpow_const (p := -γ)
      (Or.inl (mem_linPos_iff.mp hF).ne')).div_const γ).congr_deriv ?_
    field_simp [hγ_pos.ne']
  have hdet_fd : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (M.det) ^ (-γ) / γ)
      ((-(F.det ^ (-γ - 1))) • (fderiv ℝ Matrix.det F)) F :=
    hrpow.comp_hasFDerivAt F hd
  have hnorm_H :
      (fderiv ℝ (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2) * ‖M‖ ^ 2) F) H =
        Matrix.frobInner F H := by
    have hline_fd : HasFDerivAt (fun t : ℝ ↦ F + t • H)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight H) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const H).const_add F
    have h0_eq : F + (0 : ℝ) • H = F := by simp
    have hcd0 : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2) * ‖M‖ ^ 2)
        (fderiv ℝ (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2) * ‖M‖ ^ 2) F)
        (F + (0 : ℝ) • H) := by
      rw [h0_eq]; exact hdiff1.hasFDerivAt
    have hfc := (hcd0.comp (0 : ℝ) hline_fd).hasDerivAt
    have hline_eq :
        ((fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2) * ‖M‖ ^ 2) ∘ fun t : ℝ ↦ F + t • H) =
          fun t : ℝ ↦ (1 / 2) * ‖F‖ ^ 2 + t * Matrix.frobInner F H +
            t ^ 2 * ((1 / 2) * ‖H‖ ^ 2) := by
      ext t
      simp only [Function.comp_apply]
      rw [← Matrix.frobInner_self_eq_norm_sq, ← Matrix.frobInner_self_eq_norm_sq,
        ← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_add_left,
        Matrix.frobInner_add_right, Matrix.frobInner_add_right, Matrix.frobInner_smul_left,
        Matrix.frobInner_smul_right, Matrix.frobInner_smul_left, Matrix.frobInner_smul_right,
        Matrix.frobInner_comm H F]
      ring
    have hd_line : HasDerivAt
        (fun t : ℝ ↦ (1 / 2) * ‖F‖ ^ 2 + t * Matrix.frobInner F H +
          t ^ 2 * ((1 / 2) * ‖H‖ ^ 2))
        (Matrix.frobInner F H) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).mul_const (Matrix.frobInner F H)).const_add
        ((1 / 2) * ‖F‖ ^ 2)).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const ((1 / 2) * ‖H‖ ^ 2))
      refine h.congr_deriv ?_
      simp
    rw [hline_eq] at hfc
    have huniq := hfc.unique hd_line
    change (fderiv ℝ (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2) * ‖M‖ ^ 2) F) ((1 : ℝ) • H) =
      Matrix.frobInner F H at huniq
    rwa [one_smul] at huniq
  have hsum_fd : HasFDerivAt (neoHookeanEnergy2D γ)
      (fderiv ℝ (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ (1 / 2) * ‖M‖ ^ 2) F +
        (-(F.det ^ (-γ - 1))) • (fderiv ℝ Matrix.det F)) F :=
    hdiff1.hasFDerivAt.add hdet_fd
  have hfrob_S : Matrix.frobInner (piolaStress (neoHookeanEnergy2D γ) F) H =
      Matrix.frobInner F H - F.det ^ (-γ - 1) * Matrix.frobInner (cofactorMatrix F) H := by
    rw [frobInner_piolaStress_eq_fderiv, hsum_fd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hdet_H : fderiv ℝ Matrix.det F H = Matrix.frobInner (cofactorMatrix F) H := by
      have hline_fd : HasFDerivAt (fun t : ℝ ↦ F + t • H)
          ((ContinuousLinearMap.id ℝ ℝ).smulRight H) 0 :=
        ((hasFDerivAt_id (0 : ℝ)).smul_const H).const_add F
      have h0_eq : F + (0 : ℝ) • H = F := by simp
      have hcd0 : HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det)
          (fderiv ℝ Matrix.det F) (F + (0 : ℝ) • H) := by
        rw [h0_eq]; exact hd
      have hfc := (hcd0.comp (0 : ℝ) hline_fd).hasDerivAt
      have hline_eq : ((fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det) ∘ fun t : ℝ ↦ F + t • H) =
          fun t : ℝ ↦ F.det + t * Matrix.frobInner (cofactorMatrix F) H + t ^ 2 * H.det := by
        ext t
        simp only [Function.comp_apply, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.frobInner_eq_sum, Fin.sum_univ_two, cofactorMatrix_apply,
          Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hd_line : HasDerivAt
          (fun t : ℝ ↦ F.det + t * Matrix.frobInner (cofactorMatrix F) H + t ^ 2 * H.det)
          (Matrix.frobInner (cofactorMatrix F) H) 0 := by
        have h := (((hasDerivAt_id (0 : ℝ)).mul_const
          (Matrix.frobInner (cofactorMatrix F) H)).const_add F.det).add
          (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const H.det)
        refine h.congr_deriv ?_
        simp
      rw [hline_eq] at hfc
      have huniq := hfc.unique hd_line
      change fderiv ℝ Matrix.det F ((1 : ℝ) • H) = Matrix.frobInner (cofactorMatrix F) H at huniq
      rwa [one_smul] at huniq
    rw [hnorm_H, hdet_H]
    ring
  have hrpow_ineq := rpow_neg_div_convex_ineq hγ (mem_linPos_iff.mp hF) (mem_linPos_iff.mp hA)
  rw [hdet_id] at hrpow_ineq
  change (1 / 2) * ‖A‖ ^ 2 + A.det ^ (-γ) / γ - ((1 / 2) * ‖F‖ ^ 2 + F.det ^ (-γ) / γ) >
    Matrix.frobInner (piolaStress (neoHookeanEnergy2D γ) F) H
  rw [hfrob_S]
  linarith

/-- Coordinate partial derivatives of `neoHookeanStretch2D γ` on $\mathbb{R}_+^2$:
$\partial_0 \Phi_{\mathrm{NH}}(\mu) = \mu_0 - \mu_0^{-\gamma - 1} \mu_1^{-\gamma}$ and
$\partial_1 \Phi_{\mathrm{NH}}(\mu) = \mu_1 - \mu_0^{-\gamma} \mu_1^{-\gamma - 1}$. -/
theorem stretchPartial_neoHookeanStretch2D {γ : ℝ} (hγ : 0 < γ) {μ : Fin 2 → ℝ}
    (hμ : μ ∈ posOrthant 2) :
    stretchPartial (neoHookeanStretch2D γ) μ 0 = μ 0 - μ 0 ^ (-γ - 1) * μ 1 ^ (-γ) ∧
    stretchPartial (neoHookeanStretch2D γ) μ 1 = μ 1 - μ 0 ^ (-γ) * μ 1 ^ (-γ - 1) := by
  have hμ₀ : 0 < μ 0 := mem_posOrthant_iff.mp hμ 0
  have hμ₁ : 0 < μ 1 := mem_posOrthant_iff.mp hμ 1
  have hprod_ne : μ 0 * μ 1 ≠ 0 := (mul_pos hμ₀ hμ₁).ne'
  have hcd : DifferentiableAt ℝ (neoHookeanStretch2D γ) μ := by
    have heq : EqOn (neoHookeanStretch2D γ) (stretchRep (neoHookeanEnergy2D γ))
        (posOrthant 2) := (stretchRep_neoHookeanEnergy2D_eqOn γ).symm
    exact (((contDiffOn_stretchRep (isStoredEnergy_neoHookeanEnergy2D γ)).contDiffAt
      ((isOpen_posOrthant 2).mem_nhds hμ)).differentiableAt two_ne_zero).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((isOpen_posOrthant 2).mem_nhds hμ) heq)
  constructor
  · rw [stretchPartial_apply]
    have hline : (fun t : ℝ ↦ neoHookeanStretch2D γ (μ + t • Pi.single 0 1)) =
        fun t : ℝ ↦ (1 / 2) * ((μ 0 + t) ^ 2 + μ 1 ^ 2) +
          ((μ 0 + t) * μ 1) ^ (-γ) / γ := by
      ext t; simp [neoHookeanStretch2D_def]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2) * ((μ 0 + t) ^ 2 + μ 1 ^ 2)) (μ 0) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_add (μ 0)).pow 2).add_const (μ 1 ^ 2)
      refine (h.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      simp
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((μ 0 + t) * μ 1) ^ (-γ) / γ)
        (-(μ 0 ^ (-γ - 1) * μ 1 ^ (-γ))) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (μ 0 + t) * μ 1) (1 * μ 1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (μ 0)).mul_const (μ 1)
      have hrp := ((Real.hasDerivAt_rpow_const (p := -γ)
        (Or.inl (by simpa using hprod_ne))).comp (0 : ℝ) hlin).div_const γ
      refine hrp.congr_deriv ?_
      simp only [one_mul, add_zero]
      have hsplit : (μ 0 * μ 1) ^ (-γ - 1) = μ 0 ^ (-γ - 1) * μ 1 ^ (-γ - 1) :=
        Real.mul_rpow hμ₀.le hμ₁.le
      have hμ₁_pow : μ 1 ^ (-γ - 1) * μ 1 = μ 1 ^ (-γ) := by
        rw [← Real.rpow_add_one hμ₁.ne', sub_add_cancel]
      rw [hsplit]
      field_simp [hγ.ne']
      linarith [show μ 0 ^ (-γ - 1) * μ 1 ^ (-γ - 1) * μ 1 =
        μ 0 ^ (-γ - 1) * (μ 1 ^ (-γ - 1) * μ 1) by ring, hμ₁_pow]
    have hline_fd : HasFDerivAt (fun t : ℝ ↦ μ + t • Pi.single (0 : Fin 2) (1 : ℝ))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1)) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1)).const_add μ
    have h0_eq : μ + (0 : ℝ) • Pi.single (0 : Fin 2) (1 : ℝ) = μ := by simp
    have hcd0 : HasFDerivAt (neoHookeanStretch2D γ)
        (fderiv ℝ (neoHookeanStretch2D γ) μ) (μ + (0 : ℝ) • Pi.single (0 : Fin 2) (1 : ℝ)) := by
      rw [h0_eq]; exact hcd.hasFDerivAt
    have hfc := (hcd0.comp (0 : ℝ) hline_fd).hasDerivAt
    change HasDerivAt (fun t : ℝ ↦ neoHookeanStretch2D γ (μ + t • Pi.single 0 1)) _ 0 at hfc
    rw [hline] at hfc
    have htot := hfc.unique (hd1.add hd2)
    simpa [sub_eq_add_neg] using htot
  · rw [stretchPartial_apply]
    have hline : (fun t : ℝ ↦ neoHookeanStretch2D γ (μ + t • Pi.single 1 1)) =
        fun t : ℝ ↦ (1 / 2) * (μ 0 ^ 2 + (μ 1 + t) ^ 2) +
          (μ 0 * (μ 1 + t)) ^ (-γ) / γ := by
      ext t; simp [neoHookeanStretch2D_def]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (μ 0 ^ 2 + (μ 1 + t) ^ 2)) (μ 1) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_add (μ 1)).pow 2).const_add (μ 0 ^ 2)
      refine (h.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      simp
    have hd2 : HasDerivAt (fun t : ℝ ↦ (μ 0 * (μ 1 + t)) ^ (-γ) / γ)
        (-(μ 0 ^ (-γ) * μ 1 ^ (-γ - 1))) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ μ 0 * (μ 1 + t)) (μ 0 * 1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (μ 1)).const_mul (μ 0)
      have hrp := ((Real.hasDerivAt_rpow_const (p := -γ)
        (Or.inl (by simpa using hprod_ne))).comp (0 : ℝ) hlin).div_const γ
      refine hrp.congr_deriv ?_
      simp only [add_zero, mul_one]
      have hsplit : (μ 0 * μ 1) ^ (-γ - 1) = μ 0 ^ (-γ - 1) * μ 1 ^ (-γ - 1) :=
        Real.mul_rpow hμ₀.le hμ₁.le
      have hμ₀_pow : μ 0 ^ (-γ - 1) * μ 0 = μ 0 ^ (-γ) := by
        rw [← Real.rpow_add_one hμ₀.ne', sub_add_cancel]
      rw [hsplit]
      field_simp [hγ.ne']
      linarith [show μ 0 ^ (-γ - 1) * μ 1 ^ (-γ - 1) * μ 0 =
        (μ 0 ^ (-γ - 1) * μ 0) * μ 1 ^ (-γ - 1) by ring, hμ₀_pow]
    have hline_fd : HasFDerivAt (fun t : ℝ ↦ μ + t • Pi.single (1 : Fin 2) (1 : ℝ))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 1 1)) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const (Pi.single 1 1)).const_add μ
    have h0_eq : μ + (0 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ) = μ := by simp
    have hcd0 : HasFDerivAt (neoHookeanStretch2D γ)
        (fderiv ℝ (neoHookeanStretch2D γ) μ) (μ + (0 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ)) := by
      rw [h0_eq]; exact hcd.hasFDerivAt
    have hfc := (hcd0.comp (0 : ℝ) hline_fd).hasDerivAt
    change HasDerivAt (fun t : ℝ ↦ neoHookeanStretch2D γ (μ + t • Pi.single 1 1)) _ 0 at hfc
    rw [hline] at hfc
    have htot := hfc.unique (hd1.add hd2)
    simpa [sub_eq_add_neg] using htot

/-- Sum of principal stresses for the 2D Neo-Hookean energy:
$\partial_0 \Phi_{\mathrm{NH}}(\mu) + \partial_1 \Phi_{\mathrm{NH}}(\mu) =
(\mu_0 + \mu_1)(1 - (\mu_0 \mu_1)^{-\gamma - 1})$. -/
theorem stretchPartial_sum_neoHookeanStretch2D {γ : ℝ} (hγ : 0 < γ) {μ : Fin 2 → ℝ}
    (hμ : μ ∈ posOrthant 2) :
    stretchPartial (neoHookeanStretch2D γ) μ 0 + stretchPartial (neoHookeanStretch2D γ) μ 1 =
      (μ 0 + μ 1) * (1 - (μ 0 * μ 1) ^ (-γ - 1)) := by
  have hμ₀ : 0 < μ 0 := mem_posOrthant_iff.mp hμ 0
  have hμ₁ : 0 < μ 1 := mem_posOrthant_iff.mp hμ 1
  obtain ⟨h0, h1⟩ := stretchPartial_neoHookeanStretch2D hγ hμ
  rw [h0, h1]
  have hsplit : (μ 0 * μ 1) ^ (-γ - 1) = μ 0 ^ (-γ - 1) * μ 1 ^ (-γ - 1) :=
    Real.mul_rpow hμ₀.le hμ₁.le
  have hp0 : μ 0 ^ (-γ - 1) * μ 0 = μ 0 ^ (-γ) := by
    rw [← Real.rpow_add_one hμ₀.ne', sub_add_cancel]
  have hp1 : μ 1 ^ (-γ - 1) * μ 1 = μ 1 ^ (-γ) := by
    rw [← Real.rpow_add_one hμ₁.ne', sub_add_cancel]
  rw [hsplit]
  calc (μ 0 - μ 0 ^ (-γ - 1) * μ 1 ^ (-γ)) + (μ 1 - μ 0 ^ (-γ) * μ 1 ^ (-γ - 1))
      = μ 0 + μ 1 - (μ 0 ^ (-γ - 1) * (μ 1 ^ (-γ - 1) * μ 1) +
          (μ 0 ^ (-γ - 1) * μ 0) * μ 1 ^ (-γ - 1)) := by rw [hp0, hp1]; ring
    _ = (μ 0 + μ 1) * (1 - μ 0 ^ (-γ - 1) * μ 1 ^ (-γ - 1)) := by ring

/-- In 2D compressible Neo-Hookean elasticity ($\gamma > 0$), any state $F_0 \in \mathrm{Lin}_2^+$
with $\det F_0 < 1$ (such as uniaxial compression) violates the pairwise nondecreasing stress
inequality and is therefore not a point of convexity of $W_{\mathrm{NH}}$. -/
theorem not_isConvexAt_neoHookeanEnergy2D_of_det_lt_one {γ : ℝ} (hγ : 0 < γ)
    {F₀ : Matrix (Fin 2) (Fin 2) ℝ} (hF₀ : F₀ ∈ linPos 2) (hdet : F₀.det < 1) :
    ¬ IsConvexAt (neoHookeanEnergy2D γ) F₀ := by
  intro hconv
  have hpair :=
    ((isConvexAt_iff_stretchConvexAt_and_pairwiseNondecreasingAt
      (isStoredEnergy_neoHookeanEnergy2D γ) (isIsotropicEnergy_neoHookeanEnergy2D γ) hF₀).mp
      hconv).2
  let μ₀ := principalStretches F₀
  have hμ₀ : μ₀ ∈ posOrthant 2 := principalStretches_mem_posOrthant hF₀
  have heq_fderiv : fderiv ℝ (stretchRep (neoHookeanEnergy2D γ)) μ₀ =
      fderiv ℝ (neoHookeanStretch2D γ) μ₀ :=
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_of_mem ((isOpen_posOrthant 2).mem_nhds hμ₀)
        (stretchRep_neoHookeanEnergy2D_eqOn γ))
  have hp0 : stretchPartial (stretchRep (neoHookeanEnergy2D γ)) μ₀ 0 =
      stretchPartial (neoHookeanStretch2D γ) μ₀ 0 := by
    simp [stretchPartial_apply, heq_fderiv]
  have hp1 : stretchPartial (stretchRep (neoHookeanEnergy2D γ)) μ₀ 1 =
      stretchPartial (neoHookeanStretch2D γ) μ₀ 1 := by
    simp [stretchPartial_apply, heq_fderiv]
  have hsum_nonneg := isPairwiseNondecreasingAt_iff.mp hpair 0 1 (by decide)
  rw [hp0, hp1, stretchPartial_sum_neoHookeanStretch2D hγ hμ₀] at hsum_nonneg
  have hprod_lt : μ₀ 0 * μ₀ 1 < 1 := by
    have hp := prod_principalStretches_eq_det hF₀
    rw [Fin.prod_univ_two] at hp
    linarith
  have hprod_pos : 0 < μ₀ 0 * μ₀ 1 :=
    mul_pos (mem_posOrthant_iff.mp hμ₀ 0) (mem_posOrthant_iff.mp hμ₀ 1)
  have hrpow_gt : 1 < (μ₀ 0 * μ₀ 1) ^ (-γ - 1) := by
    have hneg : -γ - 1 < 0 := by linarith
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow_of_neg hprod_pos hprod_lt hneg
  have hpos_sum : 0 < μ₀ 0 + μ₀ 1 :=
    add_pos (mem_posOrthant_iff.mp hμ₀ 0) (mem_posOrthant_iff.mp hμ₀ 1)
  nlinarith [mul_neg_of_pos_of_neg hpos_sum (sub_neg.mpr hrpow_gt)]

/-- Strict convexity of `neoHookeanStretch2D γ` ($\gamma > 0$) on $\mathbb{R}_+^2$:
$\Phi_{\mathrm{NH}}(\nu) - \Phi_{\mathrm{NH}}(\mu) \ge D\Phi_{\mathrm{NH}}(\mu)[\nu - \mu] +
\frac{1}{2}((\nu_0 - \mu_0)^2 + (\nu_1 - \mu_1)^2)$. -/
theorem neoHookeanStretch2D_strictConvex_quad {γ : ℝ} (hγ : 0 < γ) {μ ν : Fin 2 → ℝ}
    (hμ : μ ∈ posOrthant 2) (hν : ν ∈ posOrthant 2) :
    neoHookeanStretch2D γ ν - neoHookeanStretch2D γ μ ≥
      fderiv ℝ (neoHookeanStretch2D γ) μ (ν - μ) +
        (1 / 2) * ((ν 0 - μ 0) ^ 2 + (ν 1 - μ 1) ^ 2) := by
  let h : Fin 2 → ℝ := ν - μ
  let seg : ℝ → Fin 2 → ℝ := fun t ↦ μ + t • h
  have hseg_pos : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ posOrthant 2 := by
    intro t ht
    rw [mem_posOrthant_iff]
    intro i
    have h1 : seg t i = (1 - t) * μ i + t * ν i := by simp [seg, h]; ring
    rw [h1]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [mem_posOrthant_iff.mp hμ i]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (mem_posOrthant_iff.mp hμ i).le)
        (mul_pos ht0 (mem_posOrthant_iff.mp hν i))
  let ψ : ℝ → ℝ := fun t ↦ ((seg t 0 * seg t 1) ^ (-γ)) / γ
  let ψ' : ℝ → ℝ := fun t ↦
    -((seg t 0 * seg t 1) ^ (-γ - 1)) * (h 0 * seg t 1 + seg t 0 * h 1)
  let ψ'' : ℝ → ℝ := fun t ↦
    (seg t 0 * seg t 1) ^ (-γ) *
      (γ * (h 0 / seg t 0 + h 1 / seg t 1) ^ 2 + (h 0 / seg t 0) ^ 2 + (h 1 / seg t 1) ^ 2)
  have hψ1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hs0 : 0 < seg t 0 := mem_posOrthant_iff.mp (hseg_pos t ht) 0
    have hs1 : 0 < seg t 1 := mem_posOrthant_iff.mp (hseg_pos t ht) 1
    have hprod_ne : seg t 0 * seg t 1 ≠ 0 := (mul_pos hs0 hs1).ne'
    have h0d : HasDerivAt (fun s : ℝ ↦ seg s 0) (h 0) t := by
      simpa [seg] using ((hasDerivAt_id t).mul_const (h 0)).const_add (μ 0)
    have h1d : HasDerivAt (fun s : ℝ ↦ seg s 1) (h 1) t := by
      simpa [seg] using ((hasDerivAt_id t).mul_const (h 1)).const_add (μ 1)
    have hpd : HasDerivAt (fun s : ℝ ↦ seg s 0 * seg s 1) (h 0 * seg t 1 + seg t 0 * h 1) t :=
      (h0d.mul h1d).congr_deriv (by ring)
    have hrp := ((Real.hasDerivAt_rpow_const (p := -γ)
      (Or.inl hprod_ne)).comp t hpd).div_const γ
    refine hrp.congr_deriv ?_
    dsimp only [ψ']
    field_simp [hγ.ne']
  have hψ2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := by
    intro t ht
    have hs0 : 0 < seg t 0 := mem_posOrthant_iff.mp (hseg_pos t ht) 0
    have hs1 : 0 < seg t 1 := mem_posOrthant_iff.mp (hseg_pos t ht) 1
    have hprod_pos : 0 < seg t 0 * seg t 1 := mul_pos hs0 hs1
    have h0d : HasDerivAt (fun s : ℝ ↦ seg s 0) (h 0) t := by
      simpa [seg] using ((hasDerivAt_id t).mul_const (h 0)).const_add (μ 0)
    have h1d : HasDerivAt (fun s : ℝ ↦ seg s 1) (h 1) t := by
      simpa [seg] using ((hasDerivAt_id t).mul_const (h 1)).const_add (μ 1)
    have hpd : HasDerivAt (fun s : ℝ ↦ seg s 0 * seg s 1) (h 0 * seg t 1 + seg t 0 * h 1) t :=
      (h0d.mul h1d).congr_deriv (by ring)
    have hlin_d : HasDerivAt (fun s : ℝ ↦ h 0 * seg s 1 + seg s 0 * h 1) (2 * h 0 * h 1) t := by
      refine ((h1d.const_mul (h 0)).add (h0d.mul_const (h 1))).congr_deriv ?_
      ring
    have hrp : HasDerivAt (fun s : ℝ ↦ (seg s 0 * seg s 1) ^ (-γ - 1))
        ((-γ - 1) * (seg t 0 * seg t 1) ^ (-γ - 2) * (h 0 * seg t 1 + seg t 0 * h 1)) t := by
      refine ((Real.hasDerivAt_rpow_const (p := -γ - 1)
        (Or.inl hprod_pos.ne')).comp t hpd).congr_deriv ?_
      ring
    refine (hrp.neg.mul hlin_d).congr_deriv ?_
    dsimp only [ψ'']
    have hpow2 : (seg t 0 * seg t 1) ^ (-γ - 2) * (seg t 0 * seg t 1) ^ 2 =
        (seg t 0 * seg t 1) ^ (-γ) := by
      rw [← Real.rpow_natCast (seg t 0 * seg t 1) 2, ← Real.rpow_add hprod_pos]
      ring_nf
    have hpow1 : (seg t 0 * seg t 1) ^ (-γ - 1) * (seg t 0 * seg t 1) =
        (seg t 0 * seg t 1) ^ (-γ) := by
      rw [← Real.rpow_add_one hprod_pos.ne', sub_add_cancel]
    calc -((-γ - 1) * (seg t 0 * seg t 1) ^ (-γ - 2) * (h 0 * seg t 1 + seg t 0 * h 1)) *
          (h 0 * seg t 1 + seg t 0 * h 1) +
        -((seg t 0 * seg t 1) ^ (-γ - 1)) * (2 * h 0 * h 1)
        = (γ + 1) * (seg t 0 * seg t 1) ^ (-γ - 2) * (h 0 * seg t 1 + seg t 0 * h 1) ^ 2 -
            (seg t 0 * seg t 1) ^ (-γ - 1) * (2 * h 0 * h 1) := by ring
      _ = ((seg t 0 * seg t 1) ^ (-γ - 2) * (seg t 0 * seg t 1) ^ 2) *
            ((γ + 1) * ((h 0 * seg t 1 + seg t 0 * h 1) / (seg t 0 * seg t 1)) ^ 2) -
          ((seg t 0 * seg t 1) ^ (-γ - 1) * (seg t 0 * seg t 1)) *
            ((2 * h 0 * h 1) / (seg t 0 * seg t 1)) := by
            field_simp [hprod_pos.ne']
      _ = (seg t 0 * seg t 1) ^ (-γ) *
            (γ * (h 0 / seg t 0 + h 1 / seg t 1) ^ 2 +
              (h 0 / seg t 0) ^ 2 + (h 1 / seg t 1) ^ 2) := by
            rw [hpow2, hpow1]
            field_simp [hs0.ne', hs1.ne']
            ring
  have hψ''_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ'' t := fun t ht ↦ by
    dsimp only [ψ'']
    have hprod_pos : 0 < seg t 0 * seg t 1 :=
      mul_pos (mem_posOrthant_iff.mp (hseg_pos t ht) 0) (mem_posOrthant_iff.mp (hseg_pos t ht) 1)
    positivity
  have hψ'_mono : MonotoneOn ψ' (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hψ2 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hψ2 t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hψ2 t (Ioo_subset_Icc_self ht)).deriv]
        exact hψ''_nonneg t (Ioo_subset_Icc_self ht))
  have hψ_ineq : ψ 1 - ψ 0 ≥ ψ' 0 := by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
      (fun t ht ↦ (hψ1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hψ1 t (Ioo_subset_Icc_self ht))
    rw [sub_zero, div_one] at hc_eq
    have hle : ψ' 0 ≤ ψ' c :=
      hψ'_mono ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hc_mem) hc_mem.1.le
    linarith
  have hseg1 : seg 1 = ν := by ext i; simp [seg, h]
  have hseg0 : seg 0 = μ := by ext i; simp [seg]
  have hfd_sum : fderiv ℝ (neoHookeanStretch2D γ) μ (ν - μ) =
      stretchPartial (neoHookeanStretch2D γ) μ 0 * h 0 +
        stretchPartial (neoHookeanStretch2D γ) μ 1 * h 1 := by
    rw [fderiv_eq_sum_stretchPartial, Fin.sum_univ_two]
  rw [hfd_sum, (stretchPartial_neoHookeanStretch2D hγ hμ).1,
    (stretchPartial_neoHookeanStretch2D hγ hμ).2]
  have hψ1_val : ψ 1 = (ν 0 * ν 1) ^ (-γ) / γ := by simp [ψ, hseg1]
  have hψ0_val : ψ 0 = (μ 0 * μ 1) ^ (-γ) / γ := by simp [ψ, hseg0]
  have hψ'0_val : ψ' 0 = -((μ 0 * μ 1) ^ (-γ - 1)) * (h 0 * μ 1 + μ 0 * h 1) := by
    simp [ψ', hseg0]
  rw [hψ1_val, hψ0_val, hψ'0_val] at hψ_ineq
  have hsplit : (μ 0 * μ 1) ^ (-γ - 1) = μ 0 ^ (-γ - 1) * μ 1 ^ (-γ - 1) :=
    Real.mul_rpow (mem_posOrthant_iff.mp hμ 0).le (mem_posOrthant_iff.mp hμ 1).le
  have hp0 : μ 0 ^ (-γ - 1) * μ 0 = μ 0 ^ (-γ) := by
    rw [← Real.rpow_add_one (mem_posOrthant_iff.mp hμ 0).ne', sub_add_cancel]
  have hp1 : μ 1 ^ (-γ - 1) * μ 1 = μ 1 ^ (-γ) := by
    rw [← Real.rpow_add_one (mem_posOrthant_iff.mp hμ 1).ne', sub_add_cancel]
  rw [hsplit] at hψ_ineq
  have hlin_id : -(μ 0 ^ (-γ - 1) * μ 1 ^ (-γ - 1)) * (h 0 * μ 1 + μ 0 * h 1) =
      -(μ 0 ^ (-γ - 1) * μ 1 ^ (-γ)) * h 0 - (μ 0 ^ (-γ) * μ 1 ^ (-γ - 1)) * h 1 := by
    calc -(μ 0 ^ (-γ - 1) * μ 1 ^ (-γ - 1)) * (h 0 * μ 1 + μ 0 * h 1)
        = -(μ 0 ^ (-γ - 1) * (μ 1 ^ (-γ - 1) * μ 1)) * h 0 -
            ((μ 0 ^ (-γ - 1) * μ 0) * μ 1 ^ (-γ - 1)) * h 1 := by ring
      _ = -(μ 0 ^ (-γ - 1) * μ 1 ^ (-γ)) * h 0 - (μ 0 ^ (-γ) * μ 1 ^ (-γ - 1)) * h 1 := by
            rw [hp0, hp1]
  rw [hlin_id] at hψ_ineq
  change (1 / 2) * (ν 0 ^ 2 + ν 1 ^ 2) + (ν 0 * ν 1) ^ (-γ) / γ -
      ((1 / 2) * (μ 0 ^ 2 + μ 1 ^ 2) + (μ 0 * μ 1) ^ (-γ) / γ) ≥
    (μ 0 - μ 0 ^ (-γ - 1) * μ 1 ^ (-γ)) * h 0 +
      (μ 1 - μ 0 ^ (-γ) * μ 1 ^ (-γ - 1)) * h 1 +
      (1 / 2) * ((ν 0 - μ 0) ^ 2 + (ν 1 - μ 1) ^ 2)
  dsimp only [h] at hψ_ineq ⊢
  simp only [Pi.sub_apply] at hψ_ineq ⊢
  linarith [show (1 / 2) * (ν 0 ^ 2 + ν 1 ^ 2) - (1 / 2) * (μ 0 ^ 2 + μ 1 ^ 2) =
    μ 0 * (ν 0 - μ 0) + μ 1 * (ν 1 - μ 1) +
      (1 / 2) * ((ν 0 - μ 0) ^ 2 + (ν 1 - μ 1) ^ 2) by ring]

/-- In 2D compressible Neo-Hookean elasticity ($\gamma > 0$), every deformation gradient
$F_0 \in \mathrm{Lin}_2^+$ with $\det F_0 > 1$ (including all states of uniaxial tension) is a
point of strict convexity of $W_{\mathrm{NH}}$. -/
theorem isStrictConvexAt_neoHookeanEnergy2D_of_one_lt_det {γ : ℝ} (hγ : 0 < γ)
    {F₀ : Matrix (Fin 2) (Fin 2) ℝ} (hF₀ : F₀ ∈ linPos 2) (hdet : 1 < F₀.det) :
    IsStrictConvexAt (neoHookeanEnergy2D γ) F₀ := by
  let W := neoHookeanEnergy2D γ
  have hW : IsStoredEnergy W := isStoredEnergy_neoHookeanEnergy2D γ
  have hiso : IsIsotropicEnergy W := isIsotropicEnergy_neoHookeanEnergy2D γ
  let μ₀ := principalStretches F₀
  have hμ₀ : μ₀ ∈ posOrthant 2 := principalStretches_mem_posOrthant hF₀
  have heq_fderiv : fderiv ℝ (stretchRep W) μ₀ = fderiv ℝ (neoHookeanStretch2D γ) μ₀ :=
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventuallyEq_of_mem ((isOpen_posOrthant 2).mem_nhds hμ₀)
        (stretchRep_neoHookeanEnergy2D_eqOn γ))
  have hp0 : stretchPartial (stretchRep W) μ₀ 0 = stretchPartial (neoHookeanStretch2D γ) μ₀ 0 := by
    simp [stretchPartial_apply, heq_fderiv]
  have hp1 : stretchPartial (stretchRep W) μ₀ 1 = stretchPartial (neoHookeanStretch2D γ) μ₀ 1 := by
    simp [stretchPartial_apply, heq_fderiv]
  have hprod_gt : 1 < μ₀ 0 * μ₀ 1 := by
    have hp := prod_principalStretches_eq_det hF₀
    rw [Fin.prod_univ_two] at hp
    linarith
  have hrpow_lt : (μ₀ 0 * μ₀ 1) ^ (-γ - 1) < 1 := by
    have hneg : -γ - 1 < 0 := by linarith
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow_of_neg zero_lt_one hprod_gt hneg
  have hpos_sum : 0 < μ₀ 0 + μ₀ 1 :=
    add_pos (mem_posOrthant_iff.mp hμ₀ 0) (mem_posOrthant_iff.mp hμ₀ 1)
  have hsum_pos : 0 < stretchPartial (stretchRep W) μ₀ 0 + stretchPartial (stretchRep W) μ₀ 1 := by
    rw [hp0, hp1, stretchPartial_sum_neoHookeanStretch2D hγ hμ₀]
    exact mul_pos hpos_sum (sub_pos.mpr hrpow_lt)
  have hpair : IsPairwiseNondecreasingAt (stretchRep W) μ₀ := by
    rw [isPairwiseNondecreasingAt_iff]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsum_pos.le
    · rw [add_comm]; exact hsum_pos.le
    · exact absurd rfl hij
  have hstretch : IsStretchConvexAt (stretchRep W) μ₀ := by
    rw [isStretchConvexAt_iff]
    refine ⟨hμ₀, fun ν hν ↦ ?_⟩
    rw [stretchRep_neoHookeanEnergy2D_eqOn γ hν, stretchRep_neoHookeanEnergy2D_eqOn γ hμ₀,
      heq_fderiv]
    have hq := neoHookeanStretch2D_strictConvex_quad hγ hμ₀ hν
    have hsq : 0 ≤ (1 / 2) * ((ν 0 - μ₀ 0) ^ 2 + (ν 1 - μ₀ 1) ^ 2) := by positivity
    linarith
  have hord : ∀ i j : Fin 2, μ₀ i ≥ μ₀ j →
      stretchPartial (stretchRep W) μ₀ i ≥ stretchPartial (stretchRep W) μ₀ j :=
    fun _ _ hge ↦ stretchPartial_ge_of_isStretchConvexAt hW hiso hstretch hge
  refine isStrictConvexAt_iff.mpr ⟨hF₀, fun A hA hne ↦ ?_⟩
  let ν := principalStretches A
  have hν : ν ∈ posOrthant 2 := principalStretches_mem_posOrthant hA
  have hvN := frobInner_piolaStress_le_sum_mul_principalStretches hW hiso hF₀ hord hpair hA
  have hq := neoHookeanStretch2D_strictConvex_quad hγ hμ₀ hν
  rw [← stretchRep_neoHookeanEnergy2D_eqOn γ hν, ← stretchRep_neoHookeanEnergy2D_eqOn γ hμ₀,
    ← heq_fderiv] at hq
  change W A > W F₀ + Matrix.frobInner (piolaStress W F₀) (A - F₀)
  rw [eq_stretchRep_principalStretches hiso hA, eq_stretchRep_principalStretches hiso hF₀,
    Matrix.frobInner_sub_right]
  have hself : Matrix.frobInner (piolaStress W F₀) F₀ =
      ∑ k : Fin 2, stretchPartial (stretchRep W) μ₀ k * μ₀ k := by
    obtain ⟨Q₀, hQ₀, R₀, hR₀, hF₀_svd, hS₀_svd⟩ := exists_orthPos_svd_and_piolaStress hW hiso hF₀
    have hF₀_svd' : F₀ = Q₀ * Matrix.diagonal μ₀ * R₀ := hF₀_svd
    have hS₀_svd' :
        piolaStress W F₀ = Q₀ * Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * R₀ :=
      hS₀_svd
    rw [Matrix.frobInner_def, hS₀_svd', hF₀_svd']
    calc ((Q₀ * Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * R₀) *
          (Q₀ * Matrix.diagonal μ₀ * R₀)ᵀ).trace
        = (Q₀ * Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * (R₀ * R₀ᵀ) *
            Matrix.diagonal μ₀ * Q₀ᵀ).trace := by
            simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = ((Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * Matrix.diagonal μ₀) *
            (Q₀ᵀ * Q₀)).trace := by
            rw [mul_transpose_of_mem_orthPos hR₀, Matrix.mul_one]
            calc (Q₀ * Matrix.diagonal (stretchPartial (stretchRep W) μ₀) *
                  Matrix.diagonal μ₀ * Q₀ᵀ).trace
                = (Q₀ * (Matrix.diagonal (stretchPartial (stretchRep W) μ₀) *
                    Matrix.diagonal μ₀ * Q₀ᵀ)).trace := by simp only [Matrix.mul_assoc]
              _ = ((Matrix.diagonal (stretchPartial (stretchRep W) μ₀) *
                    Matrix.diagonal μ₀ * Q₀ᵀ) * Q₀).trace := Matrix.trace_mul_comm _ _
              _ = ((Matrix.diagonal (stretchPartial (stretchRep W) μ₀) *
                    Matrix.diagonal μ₀) * (Q₀ᵀ * Q₀)).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ k : Fin 2, stretchPartial (stretchRep W) μ₀ k * μ₀ k := by
            rw [(mem_orthPos_iff.mp hQ₀).1, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              Matrix.trace_diagonal]
  rw [fderiv_eq_sum_stretchPartial, Fin.sum_univ_two] at hq
  rw [Fin.sum_univ_two] at hvN hself
  have hstrict_pos : 0 < (1 / 2) * ((ν 0 - μ₀ 0) ^ 2 + (ν 1 - μ₀ 1) ^ 2) +
      ((stretchPartial (stretchRep W) μ₀ 0 * ν 0 + stretchPartial (stretchRep W) μ₀ 1 * ν 1) -
        Matrix.frobInner (piolaStress W F₀) A) := by
    by_cases hν_eq : ν = μ₀
    · have hne_inner : Matrix.frobInner (piolaStress W F₀) A ≠
          Matrix.frobInner (piolaStress W F₀) F₀ := by
        intro heq_in
        have hF_norm : ‖A‖ ^ 2 = ‖F₀‖ ^ 2 := by
          rw [← sum_sq_principalStretches_eq_norm_sq, ← sum_sq_principalStretches_eq_norm_sq]
          change ∑ k : Fin 2, ν k ^ 2 = ∑ k : Fin 2, μ₀ k ^ 2
          rw [hν_eq]
        have hnorm_diff : ‖A - F₀‖ ^ 2 = 2 * (‖F₀‖ ^ 2 - Matrix.frobInner F₀ A) := by
          rw [← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_sub_left,
            Matrix.frobInner_sub_right, Matrix.frobInner_sub_right, Matrix.frobInner_comm F₀ A,
            Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_self_eq_norm_sq, hF_norm]
          ring
        have hA_ne_F₀ : 0 < ‖A - F₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
        have h_strict_cs : Matrix.frobInner F₀ A < ‖F₀‖ ^ 2 := by linarith
        obtain ⟨Q₀, hQ₀, R₀, hR₀, hF₀_svd, hS₀_svd⟩ :=
          exists_orthPos_svd_and_piolaStress hW hiso hF₀
        let B : Matrix (Fin 2) (Fin 2) ℝ := Q₀ᵀ * A * R₀ᵀ
        have hB_norm : ‖B‖ ^ 2 = ‖F₀‖ ^ 2 := by
          rw [norm_mul_orthPos (transpose_mem_orthPos hQ₀) (transpose_mem_orthPos hR₀), hF_norm]
        have hB_diag_in : Matrix.frobInner (Matrix.diagonal μ₀) B = Matrix.frobInner F₀ A := by
          rw [hF₀_svd, Matrix.frobInner_def, Matrix.frobInner_def]
          calc (Matrix.diagonal μ₀ * (Q₀ᵀ * A * R₀ᵀ)ᵀ).trace
              = (Matrix.diagonal μ₀ * (R₀ * Aᵀ * Q₀)).trace := by
                  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
            _ = ((Q₀ * Matrix.diagonal μ₀ * R₀) * Aᵀ).trace := by
                  calc (Matrix.diagonal μ₀ * (R₀ * Aᵀ * Q₀)).trace
                      = ((Matrix.diagonal μ₀ * R₀ * Aᵀ) * Q₀).trace := by
                          simp only [Matrix.mul_assoc]
                    _ = (Q₀ * (Matrix.diagonal μ₀ * R₀ * Aᵀ)).trace :=
                          Matrix.trace_mul_comm _ _
                    _ = ((Q₀ * Matrix.diagonal μ₀ * R₀) * Aᵀ).trace := by
                          simp only [Matrix.mul_assoc]
        have hSB_diag_in :
            Matrix.frobInner (Matrix.diagonal (stretchPartial (stretchRep W) μ₀)) B =
              Matrix.frobInner (piolaStress W F₀) A := by
          rw [hS₀_svd, Matrix.frobInner_def, Matrix.frobInner_def]
          calc (Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * (Q₀ᵀ * A * R₀ᵀ)ᵀ).trace
              = (Matrix.diagonal (stretchPartial (stretchRep W) μ₀) *
                  (R₀ * Aᵀ * Q₀)).trace := by
                  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
            _ = ((Q₀ * Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * R₀) * Aᵀ).trace := by
                  calc (Matrix.diagonal (stretchPartial (stretchRep W) μ₀) *
                        (R₀ * Aᵀ * Q₀)).trace
                      = ((Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * R₀ * Aᵀ) *
                          Q₀).trace := by simp only [Matrix.mul_assoc]
                    _ = (Q₀ * (Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * R₀ *
                          Aᵀ)).trace := Matrix.trace_mul_comm _ _
                    _ = ((Q₀ * Matrix.diagonal (stretchPartial (stretchRep W) μ₀) * R₀) *
                          Aᵀ).trace := by simp only [Matrix.mul_assoc]
        have hB_diag_lt : B 0 0 < μ₀ 0 ∨ B 1 1 < μ₀ 1 := by
          by_contra! hge
          have hsum_ge : μ₀ 0 * μ₀ 0 + μ₀ 1 * μ₀ 1 ≤ μ₀ 0 * B 0 0 + μ₀ 1 * B 1 1 := by
            nlinarith [mem_posOrthant_iff.mp hμ₀ 0, mem_posOrthant_iff.mp hμ₀ 1]
          have hF_sq : ‖F₀‖ ^ 2 = μ₀ 0 * μ₀ 0 + μ₀ 1 * μ₀ 1 := by
            rw [← sum_sq_principalStretches_eq_norm_sq]
            change ∑ k : Fin 2, μ₀ k ^ 2 = _
            rw [Fin.sum_univ_two]; ring
          have hB_in : Matrix.frobInner (Matrix.diagonal μ₀) B = μ₀ 0 * B 0 0 + μ₀ 1 * B 1 1 := by
            rw [Matrix.frobInner_eq_sum, Fin.sum_univ_two]; simp [Matrix.diagonal_apply]
          linarith [hB_diag_in]
        have hB_le : B 0 0 + B 1 1 ≤ μ₀ 0 + μ₀ 1 ∧
            |B 0 0 - B 1 1| ≤ μ₀ 0 - μ₀ 1 ∧ B 0 0 < μ₀ 0 := by
          have hB_det : B.det = μ₀ 0 * μ₀ 1 := by
            have hd : B.det = A.det := by
              simp only [B, Matrix.det_mul, (mem_orthPos_iff.mp (transpose_mem_orthPos hQ₀)).2,
                (mem_orthPos_iff.mp (transpose_mem_orthPos hR₀)).2, one_mul, mul_one]
            rw [hd, ← prod_principalStretches_eq_det hA]
            change ∏ k : Fin 2, ν k = μ₀ 0 * μ₀ 1
            rw [hν_eq, Fin.prod_univ_two]
          have hB_sq : B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2 = μ₀ 0 ^ 2 + μ₀ 1 ^ 2 := by
            rw [← norm_sq_finTwo, hB_norm, ← sum_sq_principalStretches_eq_norm_sq]
            change ∑ k : Fin 2, μ₀ k ^ 2 = _
            rw [Fin.sum_univ_two]
          have hB_det2 : B 0 0 * B 1 1 - B 0 1 * B 1 0 = μ₀ 0 * μ₀ 1 := by
            rw [← Matrix.det_fin_two, hB_det]
          have hμ₀_ord : μ₀ 1 ≤ μ₀ 0 := antitone_principalStretches F₀ (by decide)
          have hplus_sq : (B 0 0 + B 1 1) ^ 2 ≤ (μ₀ 0 + μ₀ 1) ^ 2 := by
            have hid : (B 0 0 + B 1 1) ^ 2 + (B 0 1 - B 1 0) ^ 2 = (μ₀ 0 + μ₀ 1) ^ 2 := by
              calc (B 0 0 + B 1 1) ^ 2 + (B 0 1 - B 1 0) ^ 2
                  = (B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2) +
                      2 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by ring
                _ = (μ₀ 0 ^ 2 + μ₀ 1 ^ 2) + 2 * (μ₀ 0 * μ₀ 1) := by rw [hB_sq, hB_det2]
                _ = (μ₀ 0 + μ₀ 1) ^ 2 := by ring
            linarith [sq_nonneg (B 0 1 - B 1 0)]
          have hminus_sq : (B 0 0 - B 1 1) ^ 2 ≤ (μ₀ 0 - μ₀ 1) ^ 2 := by
            have hid : (B 0 0 - B 1 1) ^ 2 + (B 0 1 + B 1 0) ^ 2 = (μ₀ 0 - μ₀ 1) ^ 2 := by
              calc (B 0 0 - B 1 1) ^ 2 + (B 0 1 + B 1 0) ^ 2
                  = (B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2) -
                      2 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by ring
                _ = (μ₀ 0 ^ 2 + μ₀ 1 ^ 2) - 2 * (μ₀ 0 * μ₀ 1) := by rw [hB_sq, hB_det2]
                _ = (μ₀ 0 - μ₀ 1) ^ 2 := by ring
            linarith [sq_nonneg (B 0 1 + B 1 0)]
          have hplus_le : B 0 0 + B 1 1 ≤ μ₀ 0 + μ₀ 1 :=
            (abs_le.mp ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
              (by simpa [sq_abs] using hplus_sq))).2
          have hminus_abs_le : |B 0 0 - B 1 1| ≤ μ₀ 0 - μ₀ 1 :=
            (sq_le_sq₀ (abs_nonneg _) (sub_nonneg.mpr hμ₀_ord)).mp
              (by simpa [sq_abs] using hminus_sq)
          have hminus_abs := abs_le.mp hminus_abs_le
          have hb0_lt : B 0 0 < μ₀ 0 := by
            by_contra! hb0_ge
            have hb0_eq : B 0 0 = μ₀ 0 := by linarith [hminus_abs.2]
            have hb1_lt : B 1 1 < μ₀ 1 := hB_diag_lt.resolve_left (not_lt.mpr hb0_ge)
            linarith [hminus_abs.1]
          exact ⟨hplus_le, hminus_abs_le, hb0_lt⟩
        obtain ⟨hplus_le, hminus_abs_le, hb0_lt⟩ := hB_le
        have hminus_le : B 0 0 - B 1 1 ≤ μ₀ 0 - μ₀ 1 := (abs_le.mp hminus_abs_le).2
        have hs_diff_nn : 0 ≤ stretchPartial (stretchRep W) μ₀ 0 -
            stretchPartial (stretchRep W) μ₀ 1 := by
          have hge := stretchPartial_ge_of_isStretchConvexAt hW hiso hstretch
            (antitone_principalStretches F₀ (by decide : (0 : Fin 2) ≤ 1))
          linarith
        have hSB_in : Matrix.frobInner (Matrix.diagonal (stretchPartial (stretchRep W) μ₀)) B =
            stretchPartial (stretchRep W) μ₀ 0 * B 0 0 +
              stretchPartial (stretchRep W) μ₀ 1 * B 1 1 := by
          rw [Matrix.frobInner_eq_sum, Fin.sum_univ_two]; simp [Matrix.diagonal_apply]
        have h_strict_sb :
            stretchPartial (stretchRep W) μ₀ 0 * B 0 0 +
              stretchPartial (stretchRep W) μ₀ 1 * B 1 1 <
            stretchPartial (stretchRep W) μ₀ 0 * μ₀ 0 +
              stretchPartial (stretchRep W) μ₀ 1 * μ₀ 1 := by
          have h_decomp_B :
              stretchPartial (stretchRep W) μ₀ 0 * B 0 0 +
                stretchPartial (stretchRep W) μ₀ 1 * B 1 1 =
              ((stretchPartial (stretchRep W) μ₀ 0 + stretchPartial (stretchRep W) μ₀ 1) / 2) *
                  (B 0 0 + B 1 1) +
                ((stretchPartial (stretchRep W) μ₀ 0 - stretchPartial (stretchRep W) μ₀ 1) / 2) *
                  (B 0 0 - B 1 1) := by ring
          have h_decomp_μ :
              stretchPartial (stretchRep W) μ₀ 0 * μ₀ 0 +
                stretchPartial (stretchRep W) μ₀ 1 * μ₀ 1 =
              ((stretchPartial (stretchRep W) μ₀ 0 + stretchPartial (stretchRep W) μ₀ 1) / 2) *
                  (μ₀ 0 + μ₀ 1) +
                ((stretchPartial (stretchRep W) μ₀ 0 - stretchPartial (stretchRep W) μ₀ 1) / 2) *
                  (μ₀ 0 - μ₀ 1) := by ring
          rw [h_decomp_B, h_decomp_μ]
          by_cases hplus_strict : B 0 0 + B 1 1 < μ₀ 0 + μ₀ 1
          · have h1 := mul_lt_mul_of_pos_left hplus_strict (half_pos hsum_pos)
            have h2 := mul_le_mul_of_nonneg_left hminus_le (div_nonneg hs_diff_nn zero_le_two)
            linarith
          · have hminus_strict : B 0 0 - B 1 1 < μ₀ 0 - μ₀ 1 := by
              rcases lt_or_eq_of_le hminus_le with hlt | heq
              · exact hlt
              · exfalso; linarith
            have hμ_lt : μ₀ 1 < μ₀ 0 := by
              rcases eq_or_lt_of_le (antitone_principalStretches F₀ (by decide : (0 : Fin 2) ≤ 1))
                with hμ_eq | hμ_lt
              · exfalso
                have hμ_eq' : μ₀ 1 = μ₀ 0 := hμ_eq
                rw [hμ_eq', sub_self] at hminus_abs_le
                have h0' : B 0 0 - B 1 1 = 0 := abs_nonpos_iff.mp hminus_abs_le
                linarith
              · exact hμ_lt
            have hs_diff_pos : 0 < stretchPartial (stretchRep W) μ₀ 0 -
                stretchPartial (stretchRep W) μ₀ 1 := by
              rw [hp0, hp1, (stretchPartial_neoHookeanStretch2D hγ hμ₀).1,
                (stretchPartial_neoHookeanStretch2D hγ hμ₀).2]
              have hsplit : (μ₀ 0 * μ₀ 1) ^ (-γ - 1) = μ₀ 0 ^ (-γ - 1) * μ₀ 1 ^ (-γ - 1) :=
                Real.mul_rpow (mem_posOrthant_iff.mp hμ₀ 0).le (mem_posOrthant_iff.mp hμ₀ 1).le
              have hp0' : μ₀ 0 ^ (-γ - 1) * μ₀ 0 = μ₀ 0 ^ (-γ) := by
                rw [← Real.rpow_add_one (mem_posOrthant_iff.mp hμ₀ 0).ne', sub_add_cancel]
              have hp1' : μ₀ 1 ^ (-γ - 1) * μ₀ 1 = μ₀ 1 ^ (-γ) := by
                rw [← Real.rpow_add_one (mem_posOrthant_iff.mp hμ₀ 1).ne', sub_add_cancel]
              have hid : (μ₀ 0 - μ₀ 0 ^ (-γ - 1) * μ₀ 1 ^ (-γ)) -
                  (μ₀ 1 - μ₀ 0 ^ (-γ) * μ₀ 1 ^ (-γ - 1)) =
                  (μ₀ 0 - μ₀ 1) * (1 + (μ₀ 0 * μ₀ 1) ^ (-γ - 1)) := by
                rw [hsplit]
                calc (μ₀ 0 - μ₀ 0 ^ (-γ - 1) * μ₀ 1 ^ (-γ)) -
                      (μ₀ 1 - μ₀ 0 ^ (-γ) * μ₀ 1 ^ (-γ - 1))
                    = μ₀ 0 - μ₀ 1 + ((μ₀ 0 ^ (-γ - 1) * μ₀ 0) * μ₀ 1 ^ (-γ - 1) -
                        μ₀ 0 ^ (-γ - 1) * (μ₀ 1 ^ (-γ - 1) * μ₀ 1)) := by rw [hp0', hp1']; ring
                  _ = (μ₀ 0 - μ₀ 1) * (1 + μ₀ 0 ^ (-γ - 1) * μ₀ 1 ^ (-γ - 1)) := by ring
              rw [hid]
              exact mul_pos (sub_pos.mpr hμ_lt) (by positivity)
            have h1 := mul_le_mul_of_nonneg_left hplus_le (half_pos hsum_pos).le
            have h2 := mul_lt_mul_of_pos_left hminus_strict (half_pos hs_diff_pos)
            linarith
        rw [← hSB_in, hSB_diag_in, ← hself] at h_strict_sb
        exact ne_of_lt h_strict_sb heq_in
      have hvN' : Matrix.frobInner (piolaStress W F₀) A ≤
          Matrix.frobInner (piolaStress W F₀) F₀ := by
        rw [hself]
        have hvN0 : Matrix.frobInner (piolaStress W F₀) A ≤
            stretchPartial (stretchRep W) μ₀ 0 * ν 0 +
              stretchPartial (stretchRep W) μ₀ 1 * ν 1 := hvN
        rw [hν_eq] at hvN0
        exact hvN0
      have h_strict_in : Matrix.frobInner (piolaStress W F₀) A <
          Matrix.frobInner (piolaStress W F₀) F₀ := lt_of_le_of_ne hvN' hne_inner
      rw [hν_eq]
      linarith
    · have h_quad_pos : 0 < (1 / 2) * ((ν 0 - μ₀ 0) ^ 2 + (ν 1 - μ₀ 1) ^ 2) := by
        have hcomp : ν 0 ≠ μ₀ 0 ∨ ν 1 ≠ μ₀ 1 := by
          by_contra! hall
          apply hν_eq; ext i; fin_cases i <;> simp [hall.1, hall.2]
        rcases hcomp with h0 | h1
        · have : 0 < (ν 0 - μ₀ 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h0)
          linarith [sq_nonneg (ν 1 - μ₀ 1)]
        · have : 0 < (ν 1 - μ₀ 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
          linarith [sq_nonneg (ν 0 - μ₀ 0)]
      linarith
  simp only [Pi.sub_apply] at hq
  have hq' : stretchRep W ν - stretchRep W μ₀ ≥
      stretchPartial (stretchRep W) μ₀ 0 * (ν 0 - μ₀ 0) +
        stretchPartial (stretchRep W) μ₀ 1 * (ν 1 - μ₀ 1) +
        (1 / 2) * ((ν 0 - μ₀ 0) ^ 2 + (ν 1 - μ₀ 1) ^ 2) := hq
  have hvN' : Matrix.frobInner (piolaStress W F₀) A ≤
      stretchPartial (stretchRep W) μ₀ 0 * ν 0 +
        stretchPartial (stretchRep W) μ₀ 1 * ν 1 := hvN
  linarith

/-! ### Section 6.3 (`\label{62}`): Hydrostatic Pressure Comparison -/

/-- In dimension $N \ge 2$, if $J_0 > 0$ has negative hydrostatic pressure $\varphi'(J_0) < 0$ for
a $C^2$ isotropic stored energy $W$, then $F_0 = J_0^{1/N} I$ violates the pairwise nondecreasing
stress inequality and is not a point of convexity of $W$ (even when $J_0$ is a point of convexity
of $\varphi$, where Problem B still has a unique solution). -/
theorem not_isConvexAt_dilatation_of_deriv_neg {N : ℕ} (hN : 2 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) (hpress : deriv (dilatationEnergy W) J₀ < 0) :
    ¬ IsConvexAt W ((J₀ ^ (1 / (N : ℝ))) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  intro hconv
  let c : ℝ := J₀ ^ (1 / (N : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hJ₀ _
  let F₀ : Matrix (Fin N) (Fin N) ℝ := c • 1
  have hF₀ : F₀ ∈ linPos N := by
    rw [mem_linPos_iff, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact pow_pos hc N
  have hpair :=
    ((isConvexAt_iff_stretchConvexAt_and_pairwiseNondecreasingAt hW hiso hF₀).mp hconv).2
  have hS_dil := piolaStress_dilatation (by omega : 1 ≤ N) hW hiso hJ₀
  have hμ₀ : principalStretches F₀ = fun _ ↦ c := by
    obtain ⟨Q, hQ, R, hR, hSVD⟩ := exists_orthPos_svd hF₀
    have horth : F₀ᵀ * F₀ = (c ^ 2) • 1 := by
      simp [F₀, sq, smul_smul]
    have hdiag_sq : Matrix.diagonal (fun i ↦ principalStretches F₀ i ^ 2) = (c ^ 2) • 1 := by
      have h1 : F₀ᵀ * F₀ =
          Rᵀ * (Matrix.diagonal (principalStretches F₀) * Matrix.diagonal (principalStretches F₀)) *
            R := by
        calc F₀ᵀ * F₀ = (Rᵀ * Matrix.diagonal (principalStretches F₀) * Qᵀ) *
              (Q * Matrix.diagonal (principalStretches F₀) * R) := by
                conv_lhs => rw [hSVD]
                simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
          _ = Rᵀ * Matrix.diagonal (principalStretches F₀) * (Qᵀ * Q) *
                Matrix.diagonal (principalStretches F₀) * R := by
                simp only [Matrix.mul_assoc]
          _ = Rᵀ * (Matrix.diagonal (principalStretches F₀) *
                Matrix.diagonal (principalStretches F₀)) * R := by
                rw [(mem_orthPos_iff.mp hQ).1, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
      rw [horth, Matrix.diagonal_mul_diagonal] at h1
      have hsq_fn : (fun i : Fin N ↦ principalStretches F₀ i * principalStretches F₀ i) =
          fun i ↦ principalStretches F₀ i ^ 2 := by ext i; ring
      rw [hsq_fn] at h1
      calc Matrix.diagonal (fun i ↦ principalStretches F₀ i ^ 2)
          = (R * Rᵀ) * Matrix.diagonal (fun i ↦ principalStretches F₀ i ^ 2) * (R * Rᵀ) := by
              rw [mul_transpose_of_mem_orthPos hR, Matrix.one_mul, Matrix.mul_one]
        _ = R * (Rᵀ * Matrix.diagonal (fun i ↦ principalStretches F₀ i ^ 2) * R) * Rᵀ := by
              simp only [Matrix.mul_assoc]
        _ = R * ((c ^ 2) • 1) * Rᵀ := by rw [← h1]
        _ = (c ^ 2) • (R * Rᵀ) := by simp
        _ = (c ^ 2) • 1 := by rw [mul_transpose_of_mem_orthPos hR]
    ext i
    have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i i) hdiag_sq
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h0
    have hi_pos : 0 < principalStretches F₀ i :=
      mem_posOrthant_iff.mp (principalStretches_mem_posOrthant hF₀) i
    nlinarith
  have hc_orth : (fun _ : Fin N ↦ c) ∈ posOrthant N := mem_posOrthant_iff.mpr fun _ ↦ hc
  have hS_diag :
      piolaStress W F₀ = Matrix.diagonal (stretchPartial (stretchRep W) (fun _ ↦ c)) := by
    have hdiag : F₀ = Matrix.diagonal (fun _ : Fin N ↦ c) := by
      ext i j; by_cases hij : i = j <;> simp [F₀, hij]
    rw [hdiag]
    exact piolaStress_diagonal_of_isIsotropicEnergy hW hiso hc_orth
  have hpart_val : ∀ i : Fin N,
      stretchPartial (stretchRep W) (principalStretches F₀) i =
        deriv (dilatationEnergy W) J₀ * (J₀ ^ (((N : ℝ) - 1) / (N : ℝ))) := by
    intro i
    rw [hμ₀]
    have h0 := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i i) (hS_diag.symm.trans hS_dil)
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, cofactorMatrix_def,
      Matrix.adjugate_smul, Matrix.adjugate_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Fintype.card_fin] at h0
    have hpow : (J₀ ^ (1 / (N : ℝ))) ^ (N - 1) = J₀ ^ (((N : ℝ) - 1) / (N : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ₀.le, Nat.cast_sub (by omega), Nat.cast_one]
      ring_nf
    rw [h0, hpow]
  have hne01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h01 := isPairwiseNondecreasingAt_iff.mp hpair ⟨0, by omega⟩ ⟨1, by omega⟩ hne01
  rw [hpart_val, hpart_val] at h01
  have hrpow_pos : 0 < J₀ ^ (((N : ℝ) - 1) / (N : ℝ)) := Real.rpow_pos_of_pos hJ₀ _
  nlinarith [mul_neg_of_neg_of_pos hpress hrpow_pos]

end Papers.arxiv_2504_09600
