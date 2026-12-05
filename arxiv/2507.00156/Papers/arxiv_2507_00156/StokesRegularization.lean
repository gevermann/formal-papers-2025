module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Siebor and Svetlana Tlupova,
   "Localized evaluation and fast summation in the extrapolated regularization method for
   integrals in Stokes flow", arXiv:2507.00156 (v1), https://arxiv.org/abs/2507.00156v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Fundamental
public import PaperLib.Analysis.StokesOseenExterior.TranslatingSphere.DragLaw
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.StokesOseenExterior.TranslatingSphere.Uniqueness
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Singular Stokes Layer Kernels, Stresslet Splitting, and Classical PDE Bridges

This module formalizes the three-dimensional singular Stokeslet and stresslet kernels, their
exact PDE bridges to `TauCeti.PDE.stokesletVel` and `TauCeti.PDE.cauchyStress`, source-variable
divergence-free identities, the local stresslet decomposition $T_{ijk} = T_{ijk}^{(1)} +
T_{ijk}^{(2)}$, and the layer potential operators $u$, $v$, and $\chi_\Omega$ in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2507_00156.stokesletKernel`,
  `Papers.arxiv_2507_00156.stressletKernel`: three-dimensional Stokeslet $S_{ij}(y, x)$ and
  stresslet $T_{ijk}(y, x)$ kernels, symmetry/trace/decay bounds, PDE bridges to
  `TauCeti.PDE.stokesletVel` and `TauCeti.PDE.cauchyStress`, and source-variable divergence laws.
* `Papers.arxiv_2507_00156.stressletAux1`, `Papers.arxiv_2507_00156.stressletAux2`,
  `Papers.arxiv_2507_00156.stressletSplit1`, `Papers.arxiv_2507_00156.stressletSplit2`,
  `Papers.arxiv_2507_00156.stressletKernel_eq_add_split`: local decomposition
  $T_{ijk} = T_{ijk}^{(1)} + T_{ijk}^{(2)}$ along $y = x_0 + b n_0$.
* `Papers.arxiv_2507_00156.stokesSingleLayer`, `Papers.arxiv_2507_00156.stokesDoubleLayer`,
  `Papers.arxiv_2507_00156.domainJumpChi`,
  `Papers.arxiv_2507_00156.stokesSingleLayerSubtracted`,
  `Papers.arxiv_2507_00156.stokesDoubleLayerSubtracted`: singular and singularity-subtracted
  Stokes single- and double-layer surface integrals and domain jump indicator $\chi_\Omega$.

## Source correspondence

* `\label{Stokes_SL}`, `\label{Stokes_DL}` — `stokesSingleLayer`, `stokesDoubleLayer`.
* `\label{Stokeslet}`, `\label{Stresslet}` — `stokesletKernel`, `stressletKernel`, PDE bridges.
* `\label{Stokes_SL1}`, `\label{Stokes_DL1}` — `domainJumpChi`, `stokesSingleLayerSubtracted`,
  `stokesDoubleLayerSubtracted`.
* `\label{Tsplit}` — `stressletAux1`, `stressletAux2`, `stressletSplit1`, `stressletSplit2`,
  `stressletKernel_eq_add_split`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00156

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

private abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Stokeslet and stresslet kernels and classical Stokes PDE bridges -/

/-- Three-dimensional Stokeslet velocity kernel
$S_{ij}(y, x) = \frac{\delta_{ij}}{\|y - x\|} + \frac{(y_i - x_i)(y_j - x_j)}{\|y - x\|^3}$. -/
def stokesletKernel (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (if i = j then (1 : ℝ) else 0) / ‖y - x‖ + (y i - x i) * (y j - x j) / ‖y - x‖ ^ 3

theorem stokesletKernel_def (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletKernel y x i j =
      (if i = j then (1 : ℝ) else 0) / ‖y - x‖ + (y i - x i) * (y j - x j) / ‖y - x‖ ^ 3 := by
  rw [stokesletKernel]

/-- Three-dimensional stresslet traction kernel
$T_{ijk}(y, x) = -\frac{6 (y_i - x_i)(y_j - x_j)(y_k - x_k)}{\|y - x\|^5}$. -/
def stressletKernel (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) : ℝ :=
  -6 * (y i - x i) * (y j - x j) * (y k - x k) / ‖y - x‖ ^ 5

theorem stressletKernel_def (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletKernel y x i j k =
      -6 * (y i - x i) * (y j - x j) * (y k - x k) / ‖y - x‖ ^ 5 := by
  rw [stressletKernel]

@[simp, grind =]
theorem stokesletKernel_self (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletKernel y y i j = 0 := by simp [stokesletKernel_def]

@[simp, grind =]
theorem stressletKernel_self (y : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletKernel y y i j k = 0 := by simp [stressletKernel_def]

theorem stokesletKernel_symm (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletKernel y x j i = stokesletKernel y x i j := by
  simp only [stokesletKernel_def, eq_comm (a := j) (b := i)]; ring

theorem stokesletKernel_comm (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletKernel x y i j = stokesletKernel y x i j := by
  simp only [stokesletKernel_def, norm_sub_rev x y]; ring

@[simp]
theorem stokesletKernel_add_right (y x v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stokesletKernel (y + v) (x + v) i j = stokesletKernel y x i j := by
  simp [stokesletKernel_def, add_sub_add_right_eq_sub]

theorem stressletKernel_symm_ij (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletKernel y x j i k = stressletKernel y x i j k := by
  simp only [stressletKernel_def]; ring

theorem stressletKernel_symm_jk (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletKernel y x i k j = stressletKernel y x i j k := by
  simp only [stressletKernel_def]; ring

theorem stressletKernel_comm_neg (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletKernel x y i j k = -stressletKernel y x i j k := by
  simp only [stressletKernel_def, norm_sub_rev x y]; ring

@[simp]
theorem stressletKernel_add_right (y x v : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletKernel (y + v) (x + v) i j k = stressletKernel y x i j k := by
  simp [stressletKernel_def, add_sub_add_right_eq_sub]

/-- Off-diagonal trace identity $\sum_{i = 1}^3 S_{ii}(y, x) = 4 / \|y - x\|$ for $y \ne x$. -/
theorem sum_stokesletKernel_diag {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) :
    ∑ i : Fin 3, stokesletKernel y x i i = 4 / ‖y - x‖ := by
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  have hsq : ∑ i : Fin 3, (y i - x i) * (y i - x i) = ‖y - x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [PiLp.sub_apply, sq]
  simp only [stokesletKernel_def, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div, hsq]
  field_simp; ring

private lemma abs_coord_sub_le_norm (y x : Vec3) (i : Fin 3) : |y i - x i| ≤ ‖y - x‖ := by
  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x) i

/-- Entrywise bound $|S_{ij}(y, x)| \le 2 / \|y - x\|$. -/
theorem abs_stokesletKernel_le (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    |stokesletKernel y x i j| ≤ 2 / ‖y - x‖ := by
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hr : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    rw [stokesletKernel_def]
    have h1 : |(if i = j then (1 : ℝ) else 0) / ‖y - x‖| ≤ 1 / ‖y - x‖ := by
      rw [abs_div, abs_of_pos hr]; split_ifs <;> simp [hr.le]
    have h2 : |(y i - x i) * (y j - x j) / ‖y - x‖ ^ 3| ≤ 1 / ‖y - x‖ := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos hr 3)]
      have hmul : |y i - x i| * |y j - x j| ≤ ‖y - x‖ * ‖y - x‖ :=
        mul_le_mul (abs_coord_sub_le_norm y x i) (abs_coord_sub_le_norm y x j)
          (abs_nonneg _) hr.le
      exact (div_le_div_of_nonneg_right hmul (pow_nonneg hr.le 3)).trans_eq (by field_simp)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Entrywise bound $|T_{ijk}(y, x)| \le 6 / \|y - x\|^2$. -/
theorem abs_stressletKernel_le (y x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    |stressletKernel y x i j k| ≤ 6 / ‖y - x‖ ^ 2 := by
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hr : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    rw [stressletKernel_def, abs_div, abs_mul, abs_mul, abs_mul,
      show |(-6 : ℝ)| = 6 by norm_num, abs_of_pos (pow_pos hr 5)]
    have hij : |y i - x i| * |y j - x j| ≤ ‖y - x‖ * ‖y - x‖ :=
      mul_le_mul (abs_coord_sub_le_norm y x i) (abs_coord_sub_le_norm y x j)
        (abs_nonneg _) hr.le
    have hijk : 6 * |y i - x i| * |y j - x j| * |y k - x k| ≤
        6 * ‖y - x‖ * ‖y - x‖ * ‖y - x‖ := by
      have hk := abs_coord_sub_le_norm y x k
      nlinarith [abs_nonneg (y i - x i), abs_nonneg (y j - x j), abs_nonneg (y k - x k), hr]
    exact (div_le_div_of_nonneg_right hijk (pow_nonneg hr.le 5)).trans_eq (by field_simp)

/-- Exact identification of $(8\pi)^{-1} \sum_j S_{ij}(y, x) F_j$ with
`TauCeti.PDE.stokesletVel 3 1 F (y - x) i`. -/
theorem stokesletKernel_sum_eq_stokesletVel (y x F : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (1 / (8 * Real.pi)) * (∑ j : Fin 3, stokesletKernel y x i j * F j) =
      TauCeti.PDE.stokesletVel 3 1 F (y - x) i := by
  rw [TauCeti.PDE.stokesletVel_three, mul_one, Real.rpow_neg (norm_nonneg (y - x)),
    Real.rpow_ofNat, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [stokesletKernel_def, add_mul, Finset.sum_add_distrib, PiLp.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, star_trivial, dotProduct]
  have h1 : ∑ j : Fin 3, (if i = j then (1 : ℝ) else 0) / ‖y - x‖ * F j = F i / ‖y - x‖ := by
    rw [Finset.sum_eq_single i]
    · simp [div_eq_mul_inv, mul_comm]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h2 : ∑ j : Fin 3, (y i - x i) * (y j - x j) / ‖y - x‖ ^ 3 * F j =
      (‖y - x‖ ^ 3)⁻¹ * (∑ j : Fin 3, F j * (y j - x j)) * (y i - x i) := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]; ring

/-- Homogeneous classical Stokes PDE satisfaction by `stokesletKernel` on $\mathbb{R}^3 \setminus
\{x\}$. -/
theorem isHomogeneousStokesOn_stokesletKernel (x F : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.IsHomogeneousStokesOn ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 1
      (fun y ↦ WithLp.toLp 2 fun i ↦
        (1 / (8 * Real.pi)) * ∑ j : Fin 3, stokesletKernel y x i j * F j)
      (fun y ↦ TauCeti.PDE.stokesletPress 3 F (y - x)) := by
  let u₀ := TauCeti.PDE.stokesletVel 3 1 F
  let p₀ := TauCeti.PDE.stokesletPress 3 F
  have hfun : (fun y : Vec3 ↦ WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) * ∑ j : Fin 3, stokesletKernel y x i j * F j) = fun y ↦ u₀ (y + -x) := by
    ext y i
    simpa [u₀, sub_eq_add_neg, one_div, mul_inv_rev] using
      stokesletKernel_sum_eq_stokesletVel y x F i
  have hp_fun : (fun y : Vec3 ↦ p₀ (y - x)) = fun y ↦ p₀ (y + -x) :=
    funext fun y ↦ by simp [sub_eq_add_neg]
  rw [hfun, hp_fun, TauCeti.PDE.isHomogeneousStokesOn_iff,
    TauCeti.PDE.isClassicalStokesSolutionOn_iff]
  have hbase := TauCeti.PDE.isHomogeneousStokesOn_iff.mp
    (TauCeti.PDE.isHomogeneousStokesOn_stokeslet (by decide : 3 ≤ 3) one_pos F)
  have hmaps : MapsTo (fun y : Vec3 ↦ y + -x) ({x}ᶜ) ({0}ᶜ) := fun y hy ↦ by
    intro h0
    apply hy
    rw [mem_singleton_iff]
    rw [mem_singleton_iff] at h0
    exact add_neg_eq_zero.mp h0
  have hτ : ContDiff ℝ 2 (fun y : Vec3 ↦ y + -x) := contDiff_id.add contDiff_const
  refine ⟨hbase.contDiffOn_vel.comp hτ.contDiffOn hmaps,
    hbase.differentiableOn_press.comp (hτ.differentiable (by decide)).differentiableOn hmaps,
    fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_comp_add_right, ← TauCeti.PDE.pointwiseDiv_apply]
    exact hbase.pointwiseDiv_eq_zero (hmaps hy)
  · have hgrad : ∇ (fun z : Vec3 ↦ p₀ (z + -x)) y = ∇ p₀ (y + -x) := by
      simp [gradient, fderiv_comp_add_right]
    rw [TauCeti.PDE.stokesResidual_def, TauCeti.laplacian_comp_add_right, hgrad,
      ← TauCeti.PDE.stokesResidual_def]
    exact hbase.stokesResidual_eq (hmaps hy)

/-- Newtonian Cauchy stress traction of `stokesletVel` equals the stresslet contraction
$(8\pi)^{-1} \sum_{j,k} T_{ijk} F_j n_k$ for $y \ne x$. -/
theorem cauchyStress_stokesletVel_eq_stressletKernel {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (F n : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    TauCeti.PDE.cauchyStress 1 (TauCeti.PDE.stokesletVel 3 1 F)
        (TauCeti.PDE.stokesletPress 3 F) (y - x) n i =
      (1 / (8 * Real.pi)) *
        ∑ j : Fin 3, ∑ k : Fin 3, stressletKernel y x i j k * F j * n k := by
  set z : Vec3 := y - x
  have hz : z ≠ 0 := sub_ne_zero.mpr hyx
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hu_eq : TauCeti.PDE.stokesletVel 3 1 F =
      fun w : Vec3 ↦ (8 * Real.pi)⁻¹ • (‖w‖ ^ (-1 : ℝ) • F + (‖w‖ ^ (-3 : ℝ) * ⟪w, F⟫_ℝ) • w) := by
    funext w; rw [TauCeti.PDE.stokesletVel_three, mul_one, Real.rpow_neg_one]
  have hd1 : HasFDerivAt (fun w : Vec3 ↦ ‖w‖ ^ (-1 : ℝ) • F)
      ((((-1 : ℝ) * ‖z‖ ^ (-3 : ℝ)) • innerSL ℝ z).smulRight F) z := by
    refine ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hz).smul_const F).congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      PiLp.smul_apply, show (-1 : ℝ) - 2 = -3 by norm_num]
  have hd2 : HasFDerivAt (fun w : Vec3 ↦ (‖w‖ ^ (-3 : ℝ) * ⟪w, F⟫_ℝ) • w)
      ((‖z‖ ^ (-3 : ℝ) * ⟪z, F⟫_ℝ) • ContinuousLinearMap.id ℝ Vec3 +
        (((-3 : ℝ) * ‖z‖ ^ (-5 : ℝ) * ⟪z, F⟫_ℝ) • innerSL ℝ z +
          ‖z‖ ^ (-3 : ℝ) • innerSL ℝ F).smulRight z) z := by
    refine ((TauCeti.PDE.hasFDerivAt_dipole (-3 : ℝ) F hz).smul (hasFDerivAt_id z)).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, smul_eq_mul, PiLp.add_apply,
      PiLp.smul_apply, show (-3 : ℝ) - 2 = -5 by norm_num]
  have hfd : fderiv ℝ (TauCeti.PDE.stokesletVel 3 1 F) z =
      (8 * Real.pi)⁻¹ • ((((-1 : ℝ) * ‖z‖ ^ (-3 : ℝ)) • innerSL ℝ z).smulRight F +
        ((‖z‖ ^ (-3 : ℝ) * ⟪z, F⟫_ℝ) • ContinuousLinearMap.id ℝ Vec3 +
          (((-3 : ℝ) * ‖z‖ ^ (-5 : ℝ) * ⟪z, F⟫_ℝ) • innerSL ℝ z +
            ‖z‖ ^ (-3 : ℝ) • innerSL ℝ F).smulRight z)) := by
    rw [hu_eq]; exact ((hd1.add hd2).const_smul (8 * Real.pi)⁻¹).fderiv
  suffices hvec : TauCeti.PDE.cauchyStress 1 (TauCeti.PDE.stokesletVel 3 1 F)
        (TauCeti.PDE.stokesletPress 3 F) z n =
      (-(6 / (8 * Real.pi)) * ‖z‖ ^ (-5 : ℝ) * ⟪z, F⟫_ℝ * ⟪z, n⟫_ℝ) • z by
    have hrhs : (1 / (8 * Real.pi)) *
        (∑ j : Fin 3, ∑ k : Fin 3, stressletKernel y x i j k * F j * n k) =
        (-(6 / (8 * Real.pi)) * ‖z‖ ^ (-5 : ℝ) * ⟪z, F⟫_ℝ * ⟪z, n⟫_ℝ) * z i := by
      rw [Real.rpow_neg (norm_nonneg z), Real.rpow_ofNat,
        EuclideanSpace.inner_eq_star_dotProduct z F, EuclideanSpace.inner_eq_star_dotProduct z n]
      simp only [stressletKernel_def, star_trivial, dotProduct]
      have hsum : (∑ j : Fin 3, ∑ k : Fin 3,
          -6 * (y i - x i) * (y j - x j) * (y k - x k) / ‖z‖ ^ 5 * F j * n k) =
          (-6 * z i * (‖z‖ ^ 5)⁻¹ * ∑ j : Fin 3, F j * z j) * ∑ k : Fin 3, n k * z k := by
        simp only [z, PiLp.sub_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum]; ring
    rw [hvec, hrhs, PiLp.smul_apply, smul_eq_mul]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [TauCeti.PDE.cauchyStress_apply, one_smul, TauCeti.PDE.stokesletPress_three,
    inner_add_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left, hfd]
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_neg_left, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, smul_eq_mul]
  have hnf : ⟪n, F⟫_ℝ = ⟪F, n⟫_ℝ := real_inner_comm F n
  have hnz : ⟪n, z⟫_ℝ = ⟪z, n⟫_ℝ := real_inner_comm z n
  have hnv : ⟪n, v⟫_ℝ = ⟪v, n⟫_ℝ := real_inner_comm v n
  have hzv : ⟪z, v⟫_ℝ = ⟪v, z⟫_ℝ := real_inner_comm v z
  have hfv : ⟪F, v⟫_ℝ = ⟪v, F⟫_ℝ := real_inner_comm v F
  have hr3 : ‖z‖ ^ (-3 : ℝ) = ‖z‖ ^ 2 * ‖z‖ ^ (-5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hz)]; norm_num
  rw [hnf, hnz, hnv, hzv, hfv, hr3]
  field_simp; ring

private lemma stokesletKernel_source_vec_eq (y : Vec3) (i : Fin 3) :
    (fun z : Vec3 ↦ WithLp.toLp 2 fun j ↦ stokesletKernel y z i j) =
      fun z ↦ TauCeti.PDE.stokesletVel 3 1 (EuclideanSpace.single i (8 * Real.pi)) (z - y) := by
  ext z j
  rw [← stokesletKernel_sum_eq_stokesletVel z y (EuclideanSpace.single i (8 * Real.pi)) j,
    Finset.sum_eq_single i]
  · simp [stokesletKernel_comm y z i j, stokesletKernel_symm z y i j]
    field_simp [Real.pi_ne_zero]
  · intro k _ hki; simp [hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Smoothness ($C^\infty$) of the source-variable Stokeslet vector field on
$\mathbb{R}^3 \setminus \{y\}$. -/
theorem contDiffOn_stokesletKernel_source (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 fun j ↦ stokesletKernel y z i j) ({y}ᶜ) := by
  rw [stokesletKernel_source_vec_eq y i]
  exact (TauCeti.PDE.contDiffOn_stokesletVel 3 1 _).comp
    (contDiff_id.sub contDiff_const).contDiffOn
    fun z hz ↦ mem_compl_singleton_iff.mpr (sub_ne_zero.mpr hz)

/-- Source-variable divergence-free law $\mathrm{div}_x (z \mapsto S_{i\cdot}(y, z))(x) = 0$. -/
theorem pointwiseDiv_stokesletKernel_source {y x : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y)
    (i : Fin 3) :
    TauCeti.PDE.pointwiseDiv
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 fun j ↦ stokesletKernel y z i j) x = 0 := by
  have hfun : (fun z : Vec3 ↦ WithLp.toLp 2 fun j ↦ stokesletKernel y z i j) =
      fun z ↦ TauCeti.PDE.stokesletVel 3 1 (EuclideanSpace.single i (8 * Real.pi)) (z + -y) := by
    rw [stokesletKernel_source_vec_eq y i]; funext z; simp [sub_eq_add_neg]
  rw [hfun, TauCeti.PDE.pointwiseDiv_apply, fderiv_comp_add_right,
    ← TauCeti.PDE.pointwiseDiv_apply, ← sub_eq_add_neg]
  exact TauCeti.PDE.pointwiseDiv_stokesletVel 3 1 _ (sub_ne_zero.mpr hxy)

private lemma stressletKernel_source_vec_eq (y : Vec3) (i j : Fin 3) :
    (fun z : Vec3 ↦ WithLp.toLp 2 fun k ↦ stressletKernel y z i j k) =
      fun z ↦ (6 * (z - y) i * (z - y) j * ‖z - y‖ ^ (-5 : ℝ)) • (z - y) := by
  ext z k
  rw [Real.rpow_neg (norm_nonneg (z - y)), Real.rpow_ofNat, norm_sub_rev z y]
  simp only [stressletKernel_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

/-- Smoothness ($C^\infty$) of the source-variable stresslet vector field on
$\mathbb{R}^3 \setminus \{y\}$. -/
theorem contDiffOn_stressletKernel_source (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 fun k ↦ stressletKernel y z i j k) ({y}ᶜ) := by
  rw [stressletKernel_source_vec_eq y i j]
  intro z hz
  have hzy : z - y ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz)
  have hsub : ContDiffAt ℝ ∞ (fun w : Vec3 ↦ w - y) z := contDiffAt_id.sub contDiffAt_const
  have hproj (m : Fin 3) : ContDiffAt ℝ ∞ (fun w : Vec3 ↦ (w - y) m) z := by
    let pr : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) m
    exact (pr.contDiff.contDiffAt.comp z hsub).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [pr])
  have hrpow : ContDiffAt ℝ ∞ (fun w : Vec3 ↦ ‖w - y‖ ^ (-5 : ℝ)) z :=
    ((contDiffAt_norm ℝ hzy).comp z hsub).rpow_const_of_ne (norm_ne_zero_iff.mpr hzy)
  exact (((((contDiffAt_const (c := (6 : ℝ))).mul (hproj i)).mul (hproj j)).mul
    hrpow).smul hsub).contDiffWithinAt

/-- Source-variable divergence-free law $\mathrm{div}_x (z \mapsto T_{ij\cdot}(y, z))(x) = 0$. -/
theorem pointwiseDiv_stressletKernel_source {y x : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y)
    (i j : Fin 3) :
    TauCeti.PDE.pointwiseDiv
      (fun z : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 fun k ↦ stressletKernel y z i j k) x = 0 := by
  let w : Vec3 := x - y
  have hw : w ≠ 0 := sub_ne_zero.mpr hxy
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let φ : Vec3 → ℝ := fun u ↦ 6 * u i * u j * ‖u‖ ^ (-5 : ℝ)
  let G : Vec3 → Vec3 := fun u ↦ φ u • u
  have hfun : (fun z : Vec3 ↦ WithLp.toLp 2 fun k ↦ stressletKernel y z i j k) =
      fun z ↦ G (z + -y) := by
    rw [stressletKernel_source_vec_eq y i j]; funext z; simp [G, φ, sub_eq_add_neg]
  have hfd_shift : fderiv ℝ (fun z : Vec3 ↦ G (z + -y)) x = fderiv ℝ G (x + -y) := by
    simpa using (fderiv_comp_add_right (f := G) (x := x) (-y) : _)
  rw [hfun, TauCeti.PDE.pointwiseDiv_apply, hfd_shift,
    ← TauCeti.PDE.pointwiseDiv_apply, show x + -y = w by simp [w, sub_eq_add_neg]]
  have hpi : HasFDerivAt (fun u : Vec3 ↦ u i) (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i) w :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
  have hpj : HasFDerivAt (fun u : Vec3 ↦ u j) (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j) w :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
  have hrp : HasFDerivAt (fun u : Vec3 ↦ ‖u‖ ^ (-5 : ℝ))
      (((-5 : ℝ) * ‖w‖ ^ (-5 - 2 : ℝ)) • innerSL ℝ w) w :=
    TauCeti.hasFDerivAt_norm_rpow_of_ne (-5 : ℝ) hw
  have hdφ : HasFDerivAt φ
      ((6 * w i * w j) • ((-5 : ℝ) * ‖w‖ ^ (-5 - 2 : ℝ)) • innerSL ℝ w +
        ‖w‖ ^ (-5 : ℝ) • ((6 * w i) • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j +
          w j • (6 : ℝ) • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i)) w :=
    ((hpi.const_mul 6).fun_mul hpj).fun_mul hrp
  have hfderiv_φ : fderiv ℝ φ w w = -3 * φ w := by
    rw [hdφ.fderiv]
    simp only [add_apply, smul_apply, PiLp.proj_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul, φ]
    have hexp : ‖w‖ ^ (-5 - 2 : ℝ) * ‖w‖ ^ 2 = ‖w‖ ^ (-5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hwn]; ring_nf
    calc (6 * w i * w j) * ((-5 : ℝ) * ‖w‖ ^ (-5 - 2 : ℝ) * ‖w‖ ^ 2) +
          ‖w‖ ^ (-5 : ℝ) * (6 * w i * w j + w j * (6 * w i))
        = (6 * w i * w j) * ((-5 : ℝ) * (‖w‖ ^ (-5 - 2 : ℝ) * ‖w‖ ^ 2)) +
          12 * w i * w j * ‖w‖ ^ (-5 : ℝ) := by ring
      _ = -3 * (6 * w i * w j * ‖w‖ ^ (-5 : ℝ)) := by rw [hexp]; ring
  have hdiv_id : TauCeti.PDE.pointwiseDiv (fun u : Vec3 ↦ u) w = 3 := by
    rw [TauCeti.PDE.pointwiseDiv_apply, fderiv_fun_id]
    change LinearMap.trace ℝ Vec3 LinearMap.id = 3
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]; norm_num
  change TauCeti.PDE.pointwiseDiv (fun u : Vec3 ↦ φ u • id u) w = 0
  rw [TauCeti.PDE.pointwiseDiv_smul hdφ.differentiableAt differentiableAt_id,
    inner_gradient_left, show (id : Vec3 → Vec3) = fun u ↦ u from rfl,
    hfderiv_φ, hdiv_id]
  ring

/-! ### Section 2: Local stresslet kernel decomposition -/

/-- First numerator tensor $t_{ijk}^{(1)}$ of the local stresslet kernel decomposition. -/
def stressletAux1 (n₀ xHat : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) : ℝ :=
  b * n₀ i * n₀ j * n₀ k -
    (xHat i * n₀ j * n₀ k + n₀ i * xHat j * n₀ k + n₀ i * n₀ j * xHat k)

theorem stressletAux1_def (n₀ xHat : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    stressletAux1 n₀ xHat b i j k =
      b * n₀ i * n₀ j * n₀ k -
        (xHat i * n₀ j * n₀ k + n₀ i * xHat j * n₀ k + n₀ i * n₀ j * xHat k) := by
  rw [stressletAux1]

/-- Second numerator tensor $t_{ijk}^{(2)}$ of the local stresslet kernel decomposition. -/
def stressletAux2 (n₀ xHat : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) : ℝ :=
  b * (xHat i * xHat j * n₀ k + xHat i * n₀ j * xHat k + n₀ i * xHat j * xHat k) -
    xHat i * xHat j * xHat k

theorem stressletAux2_def (n₀ xHat : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    stressletAux2 n₀ xHat b i j k =
      b * (xHat i * xHat j * n₀ k + xHat i * n₀ j * xHat k + n₀ i * xHat j * xHat k) -
        xHat i * xHat j * xHat k := by
  rw [stressletAux2]

/-- First $r^{-3}$ component $T_{ijk}^{(1)}$ of the split stresslet kernel. -/
def stressletSplit1 (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) : ℝ :=
  -6 * (stressletAux1 n₀ (x - x₀) b i j k / ‖y - x‖ ^ 3)

theorem stressletSplit1_def (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    stressletSplit1 y x n₀ x₀ b i j k =
      -6 * (stressletAux1 n₀ (x - x₀) b i j k / ‖y - x‖ ^ 3) := by
  rw [stressletSplit1]

/-- Second $r^{-5}$ component $T_{ijk}^{(2)}$ of the split stresslet kernel. -/
def stressletSplit2 (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) : ℝ :=
  -6 * ((stressletAux2 n₀ (x - x₀) b i j k -
    (‖y - x‖ ^ 2 - b ^ 2) * stressletAux1 n₀ (x - x₀) b i j k) / ‖y - x‖ ^ 5)

theorem stressletSplit2_def (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    stressletSplit2 y x n₀ x₀ b i j k =
      -6 * ((stressletAux2 n₀ (x - x₀) b i j k -
        (‖y - x‖ ^ 2 - b ^ 2) * stressletAux1 n₀ (x - x₀) b i j k) / ‖y - x‖ ^ 5) := by
  rw [stressletSplit2]

@[simp, grind =]
theorem stressletSplit1_self (y n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    stressletSplit1 y y n₀ x₀ b i j k = 0 := by simp [stressletSplit1_def]

@[simp, grind =]
theorem stressletSplit2_self (y n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    stressletSplit2 y y n₀ x₀ b i j k = 0 := by simp [stressletSplit2_def]

/-- **Exact stresslet decomposition theorem.** Along $y = x_0 + b n_0$,
$T_{ijk}(y, x) = T_{ijk}^{(1)} + T_{ijk}^{(2)}$. -/
theorem stressletKernel_eq_add_split {y x₀ n₀ : EuclideanSpace ℝ (Fin 3)} {b : ℝ}
    (hy : y = x₀ + b • n₀) (x : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    stressletKernel y x i j k =
      stressletSplit1 y x n₀ x₀ b i j k + stressletSplit2 y x n₀ x₀ b i j k := by
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
    rw [stressletKernel_def, stressletSplit1_def, stressletSplit2_def,
      stressletAux1_def, stressletAux2_def]
    have hcoord (m : Fin 3) : y m - x m = b * n₀ m - (x - x₀) m := by
      rw [hy]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hcoord i, hcoord j, hcoord k]; field_simp; ring

/-! ### Section 3: Single- and double-layer integrals and singularity subtraction -/

/-- Three-dimensional Stokes single-layer velocity integral. -/
def stokesSingleLayer (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) * ∫ x, (∑ j : Fin 3, stokesletKernel y x i j * f x j) ∂σ

theorem stokesSingleLayer_def (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesSingleLayer σ f y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) * ∫ x, (∑ j : Fin 3, stokesletKernel y x i j * f x j) ∂σ := by
  rw [stokesSingleLayer]

@[simp, grind =]
theorem stokesSingleLayer_apply (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    stokesSingleLayer σ f y i =
      (1 / (8 * Real.pi)) * ∫ x, (∑ j : Fin 3, stokesletKernel y x i j * f x j) ∂σ := by
  rw [stokesSingleLayer_def]

/-- Three-dimensional Stokes double-layer velocity integral. -/
def stokesDoubleLayer (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      ∫ x, (∑ j : Fin 3, ∑ k : Fin 3, stressletKernel y x i j k * q x j * n x k) ∂σ

theorem stokesDoubleLayer_def (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    stokesDoubleLayer σ n q y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        ∫ x, (∑ j : Fin 3, ∑ k : Fin 3, stressletKernel y x i j k * q x j * n x k) ∂σ := by
  rw [stokesDoubleLayer]

@[simp, grind =]
theorem stokesDoubleLayer_apply (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    stokesDoubleLayer σ n q y i =
      (1 / (8 * Real.pi)) *
        ∫ x, (∑ j : Fin 3, ∑ k : Fin 3, stressletKernel y x i j k * q x j * n x k) ∂σ := by
  rw [stokesDoubleLayer_def]

/-- Domain jump indicator $\chi_\Omega(y)$ ($1$ in $\mathrm{int}\,\Omega$, $1/2$ on
$\partial\Omega$, $0$ outside $\overline{\Omega}$). -/
def domainJumpChi (Ω : Set (EuclideanSpace ℝ (Fin 3))) (y : EuclideanSpace ℝ (Fin 3)) : ℝ := by
  classical
  exact if y ∈ interior Ω then 1 else if y ∈ frontier Ω then (1 / 2 : ℝ) else 0

theorem domainJumpChi_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (y : EuclideanSpace ℝ (Fin 3)) :
    domainJumpChi Ω y = by
      classical
      exact if y ∈ interior Ω then 1 else if y ∈ frontier Ω then (1 / 2 : ℝ) else 0 := by
  rw [domainJumpChi]

@[simp, grind =]
theorem domainJumpChi_of_mem_interior {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior Ω) : domainJumpChi Ω y = 1 := by
  rw [domainJumpChi_def]; simp [hy]

@[simp, grind =]
theorem domainJumpChi_of_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ frontier Ω) : domainJumpChi Ω y = 1 / 2 := by
  have hni : y ∉ interior Ω := Set.disjoint_right.mp disjoint_interior_frontier hy
  rw [domainJumpChi_def]; simp [hy, hni]

@[simp, grind =]
theorem domainJumpChi_of_notMem_closure {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∉ closure Ω) : domainJumpChi Ω y = 0 := by
  rw [closure_eq_interior_union_frontier, mem_union, not_or] at hy
  rw [domainJumpChi_def]; simp [hy.1, hy.2]

/-- On `Metric.ball x_c a`, `domainJumpChi` evaluates to `1` whenever `‖y - x_c‖ < a`. -/
theorem domainJumpChi_ball_of_lt {x_c y : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (hy : ‖y - x_c‖ < a) : domainJumpChi (Metric.ball x_c a) y = 1 := by
  apply domainJumpChi_of_mem_interior; rwa [isOpen_ball.interior_eq, mem_ball, dist_eq_norm]

/-- On `Metric.sphere x_c a` (`a > 0`), `domainJumpChi` evaluates to `1 / 2`. -/
theorem domainJumpChi_ball_of_eq {x_c y : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (ha : 0 < a) (hy : ‖y - x_c‖ = a) : domainJumpChi (Metric.ball x_c a) y = 1 / 2 := by
  apply domainJumpChi_of_mem_frontier; rwa [frontier_ball x_c ha.ne', mem_sphere, dist_eq_norm]

/-- Strictly outside `Metric.closedBall x_c a` (`a > 0`), `domainJumpChi` evaluates to `0`. -/
theorem domainJumpChi_ball_of_gt {x_c y : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (ha : 0 < a) (hy : a < ‖y - x_c‖) : domainJumpChi (Metric.ball x_c a) y = 0 := by
  apply domainJumpChi_of_notMem_closure
  rw [closure_ball x_c ha.ne', mem_closedBall, dist_eq_norm, not_le]; exact hy

/-- Singularity-subtracted Stokes single-layer surface integral. -/
def stokesSingleLayerSubtracted (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) * ∫ x,
      (∑ j : Fin 3, stokesletKernel y x i j * (f x j - ⟪f x₀, n x₀⟫_ℝ * n x j)) ∂σ

theorem stokesSingleLayerSubtracted_def (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    stokesSingleLayerSubtracted σ n f x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) * ∫ x,
        (∑ j : Fin 3, stokesletKernel y x i j * (f x j - ⟪f x₀, n x₀⟫_ℝ * n x j)) ∂σ := by
  rw [stokesSingleLayerSubtracted]

@[simp, grind =]
theorem stokesSingleLayerSubtracted_apply (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    stokesSingleLayerSubtracted σ n f x₀ y i =
      (1 / (8 * Real.pi)) * ∫ x,
        (∑ j : Fin 3, stokesletKernel y x i j * (f x j - ⟪f x₀, n x₀⟫_ℝ * n x j)) ∂σ := by
  rw [stokesSingleLayerSubtracted_def]

/-- Singularity-subtracted Stokes double-layer surface integral. -/
def stokesDoubleLayerSubtracted (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      (∫ x, (∑ j : Fin 3, ∑ k : Fin 3,
        stressletKernel y x i j k * (q x j - q x₀ j) * n x k) ∂σ) +
      domainJumpChi Ω y * q x₀ i

theorem stokesDoubleLayerSubtracted_def (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    stokesDoubleLayerSubtracted σ Ω n q x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        (∫ x, (∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y x i j k * (q x j - q x₀ j) * n x k) ∂σ) +
        domainJumpChi Ω y * q x₀ i := by
  rw [stokesDoubleLayerSubtracted]

@[simp, grind =]
theorem stokesDoubleLayerSubtracted_apply (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    stokesDoubleLayerSubtracted σ Ω n q x₀ y i =
      (1 / (8 * Real.pi)) *
        (∫ x, (∑ j : Fin 3, ∑ k : Fin 3,
          stressletKernel y x i j k * (q x j - q x₀ j) * n x k) ∂σ) +
        domainJumpChi Ω y * q x₀ i := by
  rw [stokesDoubleLayerSubtracted_def]

end Papers.arxiv_2507_00156

end
