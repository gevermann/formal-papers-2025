module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Ramón, Juan Ruiz-Álvarez, and
Dionisio F. Yáñez, "Non-linear Partition of Unity method", arXiv:2501.09381 (v1),
https://arxiv.org/abs/2501.09381. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_09381.KernelFamiliesAndErrata

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Global $C^2$ / $C^4$ Regularity and Proposition 2.2 ($k = 2, 4$) for Matérn Kernels

This module proves global $C^2$ and $C^4$ Fréchet differentiability and $\mathcal{C}^{2k, 1}$
Hölder membership (`MemHolderC2k 1 1` and `MemHolderC2k 2 1`) for the radial Matérn functions
$\Phi_{M_2}$ and $\Phi_{M_4}$, completing Cases $k = 2$ and $k = 4$ of Proposition 2.2
(`\label{propmatern}`, Section 2, lines 234–240) of José M. Ramón, Juan Ruiz-Álvarez, and
Dionisio F. Yáñez, "Non-linear Partition of Unity method" (`arXiv:2501.09381v1`).

## Main declarations

* `Papers.«arxiv-2501.09381».contDiff_maternM2`, `memHolderC2k_maternM2`: global $C^2$ regularity
  and $\mathcal{C}^{2, 1}$ Hölder membership of $\Phi_{M_2}$.
* `Papers.«arxiv-2501.09381».contDiff_maternM4`, `memHolderC2k_maternM4`: global $C^4$ regularity
  and $\mathcal{C}^{4, 1}$ Hölder membership of $\Phi_{M_4}$.
* `Papers.«arxiv-2501.09381».exists_maternC2_sobolev_interp_error`,
  `exists_maternC4_sobolev_interp_error`: Proposition 2.2 (`\label{propmatern}`) for $k = 2$ and
  $k = 4$ on `RealFracSobolev`.

## Source correspondence

* `yanezetal.tex` (`arXiv:2501.09381v1`), Section 2
  (`\label{rbfinterpolation}`), lines 197–204 and lines 234–240 (`\label{propmatern}`).
-/

@[expose] public section

open Set Function Filter
open scoped InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2501_09381

/-! ### 1. Global $C^2$ Regularity of $\Phi_{M_2}$ -/

/-- Global $C^2$ regularity of `maternM2` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_maternM2 {n : ℕ} : ContDiff ℝ 2 (maternM2 (n := n)) := by
  have heq : (maternM2 (n := n)) = fun z ↦ RadialBasis.maternC2Kernel 1 z 0 := by
    ext z; simp [maternM2_def, RadialBasis.maternC2Kernel_def, RadialBasis.maternC2Profile_def]
  rw [heq]
  exact (RadialBasis.contDiff_maternC2Kernel (V := EuclideanSpace ℝ (Fin n)) (1 : ℝ)).comp
    (contDiff_id.prodMk contDiff_const)

private lemma one_sub_rexp_neg_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ 1 - Real.exp (-r) ∧ 1 - Real.exp (-r) ≤ r :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
    by linarith [Real.add_one_le_exp (-r)]⟩

private lemma one_sub_maternM2Profile_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ 1 - (1 + r) * Real.exp (-r) ∧ 1 - (1 + r) * Real.exp (-r) ≤ r ^ 2 := by
  have h1 : (1 + r) * Real.exp (-r) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp r) (Real.exp_pos (-r)).le
    rw [add_comm r 1, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    exact h
  have h2 : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  refine ⟨sub_nonneg.mpr h1, ?_⟩
  nlinarith [one_sub_rexp_neg_bounds hr]

private lemma hasFDerivAt_maternM0_of_ne {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    HasFDerivAt (maternM0 (n := n)) ((-maternM0 z * ‖z‖⁻¹) • innerSL ℝ z) z := by
  have hnorm := TauCeti.hasFDerivAt_norm_of_ne hz
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-‖z‖)) ‖z‖ :=
    ((Real.hasDerivAt_exp (-‖z‖)).comp ‖z‖ (hasDerivAt_neg ‖z‖)).congr_deriv (by ring)
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖w‖))
      ((-Real.exp (-‖z‖)) • (‖z‖⁻¹ • innerSL ℝ z)) z :=
    hexp.comp_hasFDerivAt z hnorm
  have hfn : (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖w‖)) = maternM0 (n := n) :=
    funext fun w ↦ (maternM0_def w).symm
  have hcoeff : (-Real.exp (-‖z‖)) • (‖z‖⁻¹ • innerSL ℝ z) =
      (-maternM0 z * ‖z‖⁻¹) • innerSL ℝ z := by
    rw [smul_smul, maternM0_def]
  rw [hfn, hcoeff] at hcomp
  exact hcomp

private noncomputable def maternM2FDeriv1 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (-maternM0 z) • innerSL ℝ z

private lemma hasFDerivAt_maternM2 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (maternM2 (n := n)) (maternM2FDeriv1 z) z := by
  by_cases hz : z = 0
  · subst hz
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 : maternM2FDeriv1 (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [maternM2FDeriv1]
    rw [h0]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hc] with w hw
    rw [mem_ball_zero_iff] at hw
    have hb := one_sub_maternM2Profile_bounds (norm_nonneg w)
    have hval : maternM2 (0 + w) - maternM2 (0 : EuclideanSpace ℝ (Fin n)) -
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) w = -((1 : ℝ) - (1 + ‖w‖) * Real.exp (-‖w‖)) := by
      simp only [zero_add, maternM2_def, norm_zero, add_zero, neg_zero, Real.exp_zero, mul_one,
        zero_apply, sub_zero]
      ring
    rw [hval, Real.norm_eq_abs, abs_neg, abs_of_nonneg hb.1]
    calc 1 - (1 + ‖w‖) * Real.exp (-‖w‖)
        ≤ ‖w‖ ^ 2 := hb.2
      _ = ‖w‖ * ‖w‖ := sq ‖w‖
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hw.le (norm_nonneg w)
  · have hnorm := TauCeti.hasFDerivAt_norm_of_ne hz
    have hprof : HasDerivAt (fun r : ℝ ↦ (1 + r) * Real.exp (-r)) (-‖z‖ * Real.exp (-‖z‖)) ‖z‖ := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 ‖z‖ := (hasDerivAt_id ‖z‖).const_add 1
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-‖z‖)) ‖z‖ :=
        ((Real.hasDerivAt_exp (-‖z‖)).comp ‖z‖ (hasDerivAt_neg ‖z‖)).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖w‖) * Real.exp (-‖w‖))
        ((-‖z‖ * Real.exp (-‖z‖)) • (‖z‖⁻¹ • innerSL ℝ z)) z :=
      hprof.comp_hasFDerivAt z hnorm
    have hfn : (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖w‖) * Real.exp (-‖w‖)) =
        maternM2 (n := n) := funext fun w ↦ (maternM2_def w).symm
    have hcoeff : (-‖z‖ * Real.exp (-‖z‖)) • (‖z‖⁻¹ • innerSL ℝ z) = maternM2FDeriv1 z := by
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [smul_smul, maternM2FDeriv1, maternM0_def]
      congr 1; field_simp [hnz]
    rw [hfn, hcoeff] at hcomp
    exact hcomp

private noncomputable def maternM2FDeriv2 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := by
  classical
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  exact if z = 0 then -ι
  else (-maternM0 z) • ι + ((maternM0 z * ‖z‖⁻¹) • ι z).smulRight (ι z)

private lemma hasFDerivAt_maternM2FDeriv1 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (maternM2FDeriv1 (n := n)) (maternM2FDeriv2 z) z := by
  classical
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  by_cases hz : z = 0
  · subst hz
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hc] with w hw
    rw [mem_ball_zero_iff] at hw
    have h0 : maternM2FDeriv1 (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [maternM2FDeriv1]
    have hd0 : maternM2FDeriv2 (0 : EuclideanSpace ℝ (Fin n)) = -ι := by simp [maternM2FDeriv2, ι]
    rw [h0, hd0, zero_add, sub_zero, neg_apply, sub_neg_eq_add]
    have hdiff : maternM2FDeriv1 w + ι w = (1 - Real.exp (-‖w‖)) • ι w := by
      ext u
      simp only [maternM2FDeriv1, maternM0_def, ι, add_apply, smul_apply, smul_eq_mul]
      ring
    have hb := one_sub_rexp_neg_bounds (norm_nonneg w)
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1, innerSL_apply_norm]
    calc (1 - Real.exp (-‖w‖)) * ‖w‖
        ≤ ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_right hb.2 (norm_nonneg w)
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hw.le (norm_nonneg w)
  · have hneg := (hasFDerivAt_maternM0_of_ne hz).neg
    have hlin := ι.hasFDerivAt (x := z)
    refine (hneg.smul hlin).congr_fderiv ?_
    ext u v
    simp only [maternM2FDeriv2, hz, ↓reduceIte, ι, add_apply, smul_apply, Pi.neg_apply,
      neg_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring

private lemma norm_maternM2FDeriv2_sub_zero_le {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖maternM2FDeriv2 z - maternM2FDeriv2 0‖ ≤ 2 * ‖z‖ := by
  classical
  by_cases hz : z = 0
  · simp [hz]
  · rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro u
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro v
    let d2 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      maternM2FDeriv2 z - maternM2FDeriv2 0
    have heval : d2 u v =
        maternM0 z * ‖z‖⁻¹ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ + (1 - maternM0 z) * ⟪u, v⟫_ℝ := by
      simp only [d2, maternM2FDeriv2, hz, ↓reduceIte, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, neg_apply, innerSL_apply_apply ℝ, smul_eq_mul]
      ring
    rw [heval]
    have hm0_nn : 0 ≤ maternM0 z := by rw [maternM0_def]; exact (Real.exp_pos _).le
    have hm0_le1 : maternM0 z ≤ 1 := by
      rw [maternM0_def]; exact Real.exp_le_one_iff.mpr (by linarith [norm_nonneg z])
    have hb := one_sub_rexp_neg_bounds (norm_nonneg z)
    have ht1 : |maternM0 z * ‖z‖⁻¹ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ| ≤ ‖z‖ * ‖u‖ * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm0_nn,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
      have hiu : |⟪z, u⟫_ℝ| ≤ ‖z‖ * ‖u‖ := abs_real_inner_le_norm z u
      have hiv : |⟪z, v⟫_ℝ| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
      calc maternM0 z * ‖z‖⁻¹ * |⟪z, u⟫_ℝ| * |⟪z, v⟫_ℝ|
          ≤ 1 * ‖z‖⁻¹ * (‖z‖ * ‖u‖) * (‖z‖ * ‖v‖) := by gcongr
        _ = (‖z‖⁻¹ * ‖z‖) * (‖z‖ * ‖u‖ * ‖v‖) := by ring
        _ = ‖z‖ * ‖u‖ * ‖v‖ := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]
    have ht2 : |(1 - maternM0 z) * ⟪u, v⟫_ℝ| ≤ ‖z‖ * ‖u‖ * ‖v‖ := by
      rw [abs_mul, maternM0_def, abs_of_nonneg hb.1]
      calc (1 - Real.exp (-‖z‖)) * |⟪u, v⟫_ℝ|
          ≤ ‖z‖ * (‖u‖ * ‖v‖) :=
            mul_le_mul hb.2 (abs_real_inner_le_norm u v) (abs_nonneg _) (norm_nonneg z)
        _ = ‖z‖ * ‖u‖ * ‖v‖ := by ring
    calc |maternM0 z * ‖z‖⁻¹ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ + (1 - maternM0 z) * ⟪u, v⟫_ℝ|
        ≤ |maternM0 z * ‖z‖⁻¹ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ| + |(1 - maternM0 z) * ⟪u, v⟫_ℝ| :=
          abs_add_le _ _
      _ ≤ ‖z‖ * ‖u‖ * ‖v‖ + ‖z‖ * ‖u‖ * ‖v‖ := add_le_add ht1 ht2
      _ = 2 * ‖z‖ * ‖u‖ * ‖v‖ := by ring

/-- `maternM2` belongs to the $C^{2,1}$ Hölder class `MemHolderC2k 1 1` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem memHolderC2k_maternM2 {n : ℕ} : MemHolderC2k 1 1 (maternM2 (n := n)) := by
  have hf1 : fderiv ℝ (maternM2 (n := n)) = maternM2FDeriv1 :=
    funext fun z ↦ (hasFDerivAt_maternM2 z).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (maternM2 (n := n))) = maternM2FDeriv2 := by
    rw [hf1]; exact funext fun z ↦ (hasFDerivAt_maternM2FDeriv1 z).fderiv
  refine ⟨2, 1, zero_le_one, by norm_num, zero_lt_one, ?_, fun z _ ↦ ?_⟩
  · simpa using (contDiff_maternM2 (n := n))
  · simp only [Real.rpow_one]
    rw [ContinuousMultilinearMap.opNorm_le_iff (by positivity)]
    intro m
    have heval : ∀ w : EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ 2 (maternM2 (n := n)) w m = maternM2FDeriv2 w (m 0) (m 1) := fun w ↦ by
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply, hf2]
      rfl
    rw [sub_apply, heval z, heval 0]
    let d2 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      maternM2FDeriv2 z - maternM2FDeriv2 0
    change ‖d2 (m 0) (m 1)‖ ≤ _
    calc ‖d2 (m 0) (m 1)‖
        ≤ ‖d2 (m 0)‖ * ‖m 1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖d2‖ * ‖m 0‖ * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (2 * ‖z‖) * ‖m 0‖ * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_maternM2FDeriv2_sub_zero_le z) (norm_nonneg _))
            (norm_nonneg _)
      _ = 2 * ‖z‖ * (‖m 0‖ * ‖m 1‖) := by ring
      _ = 2 * ‖z‖ * ∏ i : Fin 2, ‖m i‖ := by rw [Fin.prod_univ_two]

/-! ### 2. Global $C^4$ Regularity of $\Phi_{M_4}$ -/

private lemma rexp_neg_poly_bounds {r : ℝ} (hr : 0 ≤ r) :
    1 - r + r ^ 2 / 2 - r ^ 3 / 6 ≤ Real.exp (-r) ∧
      Real.exp (-r) ≤ 1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := fun t _ ↦ by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := fun t ht ↦ by
    have hm : MonotoneOn (fun s : ℝ ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun s _ ↦ by
          have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s :=
            (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
              (((hasDerivAt_id s).pow 2).div_const (2 : ℝ))).congr_deriv
              (by simp only [id_eq]; ring)
          have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
            ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
          exact (hd1.sub hd2).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s :=
            (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
              (((hasDerivAt_id s).pow 2).div_const (2 : ℝ))).congr_deriv
              (by simp only [id_eq]; ring)
          have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
            ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
          have hderiv : deriv (fun x : ℝ ↦ (1 - x + x ^ 2 / 2) - Real.exp (-x)) s =
              (-1 + s) - (-Real.exp (-s)) := (hd1.sub hd2).deriv
          rw [hderiv]
          linarith [h1 s (interior_subset hs)])
    have h0 := hm (by simp : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, neg_zero, Real.exp_zero, sub_self] at h0
    linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := fun t ht ↦ by
    have hm : MonotoneOn
        (fun s : ℝ ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun s _ ↦ by
          have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
            ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
          have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
              (-1 + s - s ^ 2 / 2) s := by
            have ha : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s :=
              (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
                (((hasDerivAt_id s).pow 2).div_const (2 : ℝ))).congr_deriv
                (by simp only [id_eq]; ring)
            exact (ha.sub (((hasDerivAt_id s).pow 3).div_const (6 : ℝ))).congr_deriv
              (by simp only [id_eq]; ring)
          exact (hd1.sub hd2).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
            ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
          have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
              (-1 + s - s ^ 2 / 2) s := by
            have ha : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s :=
              (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
                (((hasDerivAt_id s).pow 2).div_const (2 : ℝ))).congr_deriv
                (by simp only [id_eq]; ring)
            exact (ha.sub (((hasDerivAt_id s).pow 3).div_const (6 : ℝ))).congr_deriv
              (by simp only [id_eq]; ring)
          have hderiv : deriv (fun x : ℝ ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) s =
              (-Real.exp (-s)) - (-1 + s - s ^ 2 / 2) := (hd1.sub hd2).deriv
          rw [hderiv]
          linarith [h2 s (interior_subset hs)])
    have h0 := hm (by simp : (0 : ℝ) ∈ Ici 0) ht ht
    simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero, sub_self] at h0
    linarith
  have h4 : Real.exp (-r) ≤ 1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 := by
    have hm : MonotoneOn
        (fun s : ℝ ↦ (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) - Real.exp (-s)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun s _ ↦ by
          have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
              (-1 + s - s ^ 2 / 2 + s ^ 3 / 6) s := by
            have hb : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s :=
              (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
                (((hasDerivAt_id s).pow 2).div_const (2 : ℝ))).congr_deriv
                (by simp only [id_eq]; ring)
            have ha : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
                (-1 + s - s ^ 2 / 2) s :=
              (hb.sub (((hasDerivAt_id s).pow 3).div_const (6 : ℝ))).congr_deriv
                (by simp only [id_eq]; ring)
            exact (ha.add (((hasDerivAt_id s).pow 4).div_const (24 : ℝ))).congr_deriv
              (by simp only [id_eq]; ring)
          have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
            ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
          exact (hd1.sub hd2).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
              (-1 + s - s ^ 2 / 2 + s ^ 3 / 6) s := by
            have hb : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s :=
              (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
                (((hasDerivAt_id s).pow 2).div_const (2 : ℝ))).congr_deriv
                (by simp only [id_eq]; ring)
            have ha : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
                (-1 + s - s ^ 2 / 2) s :=
              (hb.sub (((hasDerivAt_id s).pow 3).div_const (6 : ℝ))).congr_deriv
                (by simp only [id_eq]; ring)
            exact (ha.add (((hasDerivAt_id s).pow 4).div_const (24 : ℝ))).congr_deriv
              (by simp only [id_eq]; ring)
          have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s :=
            ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
          have hderiv : deriv (fun x : ℝ ↦
              1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - Real.exp (-x)) s =
              (-1 + s - s ^ 2 / 2 + s ^ 3 / 6) - (-Real.exp (-s)) := (hd1.sub hd2).deriv
          rw [hderiv]
          linarith [h3 s (interior_subset hs)])
    have h0 := hm (by simp : (0 : ℝ) ∈ Ici 0) hr hr
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, neg_zero, Real.exp_zero, sub_self] at h0
    linarith
  exact ⟨h3 r hr, h4⟩

private lemma maternM4Profile_quad_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |(3 + 3 * r + r ^ 2) * Real.exp (-r) - (3 - r ^ 2 / 2)| ≤ r ^ 3 := by
  obtain ⟨hlow_exp, hup_exp⟩ := rexp_neg_poly_bounds hr0
  have h3 : 0 ≤ 3 + 3 * r + r ^ 2 := by positivity
  have hr3_nn : 0 ≤ r ^ 3 := by positivity
  have hr4_nn : 0 ≤ r ^ 4 := by positivity
  have hr5_nn : 0 ≤ r ^ 5 := by positivity
  have hupper : (3 + 3 * r + r ^ 2) * Real.exp (-r) - (3 - r ^ 2 / 2) ≤ r ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hup_exp h3
    have hexp : (3 + 3 * r + r ^ 2) * (1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24) =
        3 - r ^ 2 / 2 + r ^ 4 / 8 - r ^ 5 / 24 + r ^ 6 / 24 := by ring
    have hr4_le : r ^ 4 ≤ r ^ 3 := by nlinarith
    have hr6_le : r ^ 6 ≤ r ^ 3 := by nlinarith
    linarith
  have hlower : -r ^ 3 ≤ (3 + 3 * r + r ^ 2) * Real.exp (-r) - (3 - r ^ 2 / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlow_exp h3
    have hexp : (3 + 3 * r + r ^ 2) * (1 - r + r ^ 2 / 2 - r ^ 3 / 6) =
        3 - r ^ 2 / 2 - r ^ 5 / 6 := by ring
    have hr5_le : r ^ 5 ≤ r ^ 3 := by nlinarith
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private noncomputable def maternM4FDeriv1 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (-maternM2 z) • innerSL ℝ z

private lemma hasFDerivAt_maternM4 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (maternM4 (n := n)) (maternM4FDeriv1 z) z := by
  by_cases hz : z = 0
  · subst hz
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 : maternM4FDeriv1 (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [maternM4FDeriv1]
    rw [h0]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n))
      (lt_min (half_pos hc) zero_lt_one)] with w hw
    rw [mem_ball_zero_iff, lt_min_iff] at hw
    have hb := maternM4Profile_quad_bounds (norm_nonneg w) hw.2.le
    have hval : maternM4 (0 + w) - maternM4 (0 : EuclideanSpace ℝ (Fin n)) -
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) w =
        ((3 + 3 * ‖w‖ + ‖w‖ ^ 2) * Real.exp (-‖w‖) - (3 - ‖w‖ ^ 2 / 2)) - ‖w‖ ^ 2 / 2 := by
      simp only [zero_add, maternM4_def, norm_zero, mul_zero, add_zero, neg_zero, Real.exp_zero,
        mul_one, zero_apply, sub_zero]
      ring
    rw [hval, Real.norm_eq_abs]
    have hq_abs : |‖w‖ ^ 2 / 2| = ‖w‖ ^ 2 / 2 := abs_of_nonneg (by positivity)
    calc |((3 + 3 * ‖w‖ + ‖w‖ ^ 2) * Real.exp (-‖w‖) - (3 - ‖w‖ ^ 2 / 2)) - ‖w‖ ^ 2 / 2|
        ≤ |(3 + 3 * ‖w‖ + ‖w‖ ^ 2) * Real.exp (-‖w‖) - (3 - ‖w‖ ^ 2 / 2)| + |‖w‖ ^ 2 / 2| :=
          abs_sub _ _
      _ ≤ ‖w‖ ^ 3 + ‖w‖ ^ 2 / 2 := by linarith
      _ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 / 2 := by nlinarith [sq_nonneg ‖w‖, hw.2]
      _ ≤ (2 * ‖w‖) * ‖w‖ := by nlinarith [sq_nonneg ‖w‖]
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith [hw.1]) (norm_nonneg w)
  · have hnorm := TauCeti.hasFDerivAt_norm_of_ne hz
    have hprof : HasDerivAt (fun r : ℝ ↦ (3 + 3 * r + r ^ 2) * Real.exp (-r))
        (-‖z‖ * (1 + ‖z‖) * Real.exp (-‖z‖)) ‖z‖ := by
      have ha : HasDerivAt (fun r : ℝ ↦ 3 + 3 * r) 3 ‖z‖ := by
        simpa using ((hasDerivAt_id ‖z‖).const_mul (3 : ℝ)).const_add 3
      have h1 : HasDerivAt (fun r : ℝ ↦ 3 + 3 * r + r ^ 2) (3 + 2 * ‖z‖) ‖z‖ :=
        (ha.add ((hasDerivAt_id ‖z‖).pow 2)).congr_deriv (by simp only [id_eq]; ring)
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-‖z‖)) ‖z‖ :=
        ((Real.hasDerivAt_exp (-‖z‖)).comp ‖z‖ (hasDerivAt_neg ‖z‖)).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hcomp : HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin n) ↦ (3 + 3 * ‖w‖ + ‖w‖ ^ 2) * Real.exp (-‖w‖))
        ((-‖z‖ * (1 + ‖z‖) * Real.exp (-‖z‖)) • (‖z‖⁻¹ • innerSL ℝ z)) z :=
      hprof.comp_hasFDerivAt z hnorm
    have hfn :
        (fun w : EuclideanSpace ℝ (Fin n) ↦ (3 + 3 * ‖w‖ + ‖w‖ ^ 2) * Real.exp (-‖w‖)) =
          maternM4 (n := n) := funext fun w ↦ (maternM4_def w).symm
    have hcoeff : (-‖z‖ * (1 + ‖z‖) * Real.exp (-‖z‖)) • (‖z‖⁻¹ • innerSL ℝ z) =
        maternM4FDeriv1 z := by
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [smul_smul, maternM4FDeriv1, maternM2_def]
      congr 1; field_simp [hnz]
    rw [hfn, hcoeff] at hcomp
    exact hcomp

private noncomputable def maternM4TermA {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (-maternM2 z) • innerSL ℝ

private noncomputable def maternM4TermB {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (-maternM2FDeriv1 z).smulRight (innerSL ℝ z)

private noncomputable def maternM4FDeriv2 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  maternM4TermA z + maternM4TermB z

private lemma hasFDerivAt_maternM4FDeriv1 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (maternM4FDeriv1 (n := n)) (maternM4FDeriv2 z) z := by
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  have hneg := (hasFDerivAt_maternM2 z).neg
  have hlin := ι.hasFDerivAt (x := z)
  refine (hneg.smul hlin).congr_fderiv ?_
  ext u v
  simp only [maternM4FDeriv2, maternM4TermA, maternM4TermB, ι, add_apply,
    smul_apply, Pi.neg_apply, neg_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

private noncomputable def maternM2FDeriv3 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := by
  classical
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let smL := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  exact if z = 0 then 0
  else
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ maternM0 w * ‖w‖⁻¹
    let g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3) • ι z
    ((maternM0 z * ‖z‖⁻¹) • ι z).smulRight ι +
      ((smL (g z • ι z)).comp ι + (smL.comp (g'.smulRight (ι z) + g z • ι)).flip (ι z))

@[simp]
private lemma smulRightL_eval {n : ℕ}
    (c f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) c f u v = c u * f v := rfl

@[simp]
private lemma smulRightL_eval2 {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (p u v : EuclideanSpace ℝ (Fin n)) :
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) c f p u v =
      c p * f u v := rfl

private lemma hasFDerivAt_maternM2FDeriv2_of_ne {n : ℕ}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    HasFDerivAt (maternM2FDeriv2 (n := n)) (maternM2FDeriv3 z) z := by
  classical
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let smL := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ maternM0 w * ‖w‖⁻¹
  let g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3) • ι z
  have hg : HasFDerivAt g g' z := by
    have hnorm := TauCeti.hasFDerivAt_norm_of_ne hz
    have hinv : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-(‖z‖ ^ 2)⁻¹) ‖z‖ :=
      hasDerivAt_inv (norm_ne_zero_iff.mpr hz)
    have hinv_f : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖⁻¹)
        ((-(‖z‖ ^ 2)⁻¹) • (‖z‖⁻¹ • ι z)) z :=
      hinv.comp_hasFDerivAt z hnorm
    refine ((hasFDerivAt_maternM0_of_ne hz).mul hinv_f).congr_fderiv ?_
    ext v
    simp only [g', add_apply, smul_apply, smul_eq_mul]
    ring
  have h1 : HasFDerivAt (fun w ↦ (-maternM0 w) • ι)
      (((maternM0 z * ‖z‖⁻¹) • ι z).smulRight ι) z := by
    simpa [neg_smul] using (hasFDerivAt_maternM0_of_ne hz).neg.smul_const ι
  have h2 : HasFDerivAt (fun w ↦ smL (g w • ι w) (ι w))
      ((smL (g z • ι z)).comp ι + (smL.comp (g'.smulRight (ι z) + g z • ι)).flip (ι z)) z := by
    refine ((smL.hasFDerivAt.comp z (hg.smul (ι.hasFDerivAt (x := z)))).clm_apply
      (ι.hasFDerivAt (x := z))).congr_fderiv ?_
    ext p u v
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, smulRightL_eval, smL]
    change (g z * (ι z) u) * (ι p) v + (g z * (ι p) u + g' p * (ι z) u) * (ι z) v = _
    ring
  have hsum : HasFDerivAt (fun w ↦ (-maternM0 w) • ι + smL (g w • ι w) (ι w))
      (maternM2FDeriv3 z) z := by
    refine (h1.add h2).congr_fderiv ?_
    ext p u v
    simp only [maternM2FDeriv3, hz, ↓reduceIte, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, smulRightL_eval, g, g', ι, smL]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  ext u v
  simp only [maternM2FDeriv2, hw, ↓reduceIte, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smulRightL_eval, g, ι, smL, smul_eq_mul]

private lemma norm_maternM2FDeriv3_mul_norm_le {n : ℕ}
    {z : EuclideanSpace ℝ (Fin n)} (hz1 : ‖z‖ ≤ 1) :
    ‖maternM2FDeriv3 z‖ * ‖z‖ ≤ 9 * ‖z‖ := by
  classical
  by_cases hz : z = 0
  · simp [maternM2FDeriv3, hz]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hm0_nn : 0 ≤ maternM0 z := by rw [maternM0_def]; exact (Real.exp_pos _).le
    have hm0_le1 : maternM0 z ≤ 1 := by
      rw [maternM0_def]; exact Real.exp_le_one_iff.mpr (by linarith [norm_nonneg z])
    have hnorm3 : ‖maternM2FDeriv3 z‖ ≤ 9 := by
      rw [ContinuousLinearMap.opNorm_le_iff (by norm_num)]
      intro p
      rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
      intro u
      rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
      intro v
      have h_in : ∀ a b : EuclideanSpace ℝ (Fin n), ((innerSL ℝ) a) b = ⟪a, b⟫_ℝ :=
        fun a b ↦ innerSL_apply_apply ℝ a b
      have heval3 : maternM2FDeriv3 z p u v =
          maternM0 z * ‖z‖⁻¹ * ⟪z, p⟫_ℝ * ⟪u, v⟫_ℝ +
            (maternM0 z * ‖z‖⁻¹ * ⟪z, u⟫_ℝ * ⟪p, v⟫_ℝ +
              ((-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3) *
                ⟪z, p⟫_ℝ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ +
                maternM0 z * ‖z‖⁻¹ * ⟪z, v⟫_ℝ * ⟪p, u⟫_ℝ)) := by
        simp only [maternM2FDeriv3, hz, ↓reduceIte, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          smulRightL_eval, h_in, smul_eq_mul]
        ring
      rw [heval3]
      have hip : |⟪z, p⟫_ℝ| ≤ ‖z‖ * ‖p‖ := abs_real_inner_le_norm z p
      have hiu : |⟪z, u⟫_ℝ| ≤ ‖z‖ * ‖u‖ := abs_real_inner_le_norm z u
      have hiv : |⟪z, v⟫_ℝ| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
      have hpuv : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      have hppv : |⟪p, v⟫_ℝ| ≤ ‖p‖ * ‖v‖ := abs_real_inner_le_norm p v
      have hppu : |⟪p, u⟫_ℝ| ≤ ‖p‖ * ‖u‖ := abs_real_inner_le_norm p u
      have hb1 : |maternM0 z * ‖z‖⁻¹ * ⟪z, p⟫_ℝ * ⟪u, v⟫_ℝ| ≤ ‖p‖ * ‖u‖ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm0_nn, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
        calc maternM0 z * ‖z‖⁻¹ * |⟪z, p⟫_ℝ| * |⟪u, v⟫_ℝ|
            ≤ 1 * ‖z‖⁻¹ * (‖z‖ * ‖p‖) * (‖u‖ * ‖v‖) := by gcongr
          _ = (‖z‖⁻¹ * ‖z‖) * (‖p‖ * ‖u‖ * ‖v‖) := by ring
          _ = ‖p‖ * ‖u‖ * ‖v‖ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
      have hb2 : |maternM0 z * ‖z‖⁻¹ * ⟪z, u⟫_ℝ * ⟪p, v⟫_ℝ| ≤ ‖p‖ * ‖u‖ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm0_nn, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
        calc maternM0 z * ‖z‖⁻¹ * |⟪z, u⟫_ℝ| * |⟪p, v⟫_ℝ|
            ≤ 1 * ‖z‖⁻¹ * (‖z‖ * ‖u‖) * (‖p‖ * ‖v‖) := by gcongr
          _ = (‖z‖⁻¹ * ‖z‖) * (‖p‖ * ‖u‖ * ‖v‖) := by ring
          _ = ‖p‖ * ‖u‖ * ‖v‖ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
      have hb3 : |maternM0 z * ‖z‖⁻¹ * ⟪z, v⟫_ℝ * ⟪p, u⟫_ℝ| ≤ ‖p‖ * ‖u‖ * ‖v‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm0_nn, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
        calc maternM0 z * ‖z‖⁻¹ * |⟪z, v⟫_ℝ| * |⟪p, u⟫_ℝ|
            ≤ 1 * ‖z‖⁻¹ * (‖z‖ * ‖v‖) * (‖p‖ * ‖u‖) := by gcongr
          _ = (‖z‖⁻¹ * ‖z‖) * (‖p‖ * ‖u‖ * ‖v‖) := by ring
          _ = ‖p‖ * ‖u‖ * ‖v‖ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
      have hb4 : |(-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3) *
          ⟪z, p⟫_ℝ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ| ≤ 2 * ‖p‖ * ‖u‖ * ‖v‖ := by
        have hcoef : |-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3| ≤
            ‖z‖⁻¹ ^ 2 + ‖z‖⁻¹ ^ 3 := by
          calc |-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3|
              ≤ |-maternM0 z * ‖z‖⁻¹ ^ 2| + |maternM0 z * ‖z‖⁻¹ ^ 3| := abs_sub _ _
            _ = maternM0 z * ‖z‖⁻¹ ^ 2 + maternM0 z * ‖z‖⁻¹ ^ 3 := by
                rw [abs_mul, abs_neg, abs_of_nonneg hm0_nn, abs_of_nonneg (by positivity),
                  abs_mul, abs_of_nonneg hm0_nn, abs_of_nonneg (by positivity)]
            _ ≤ 1 * ‖z‖⁻¹ ^ 2 + 1 * ‖z‖⁻¹ ^ 3 := by gcongr
            _ = ‖z‖⁻¹ ^ 2 + ‖z‖⁻¹ ^ 3 := by ring
        rw [abs_mul, abs_mul, abs_mul]
        calc |-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3| *
              |⟪z, p⟫_ℝ| * |⟪z, u⟫_ℝ| * |⟪z, v⟫_ℝ|
            ≤ (‖z‖⁻¹ ^ 2 + ‖z‖⁻¹ ^ 3) * (‖z‖ * ‖p‖) * (‖z‖ * ‖u‖) * (‖z‖ * ‖v‖) := by gcongr
          _ = ((‖z‖⁻¹ * ‖z‖) ^ 2 * ‖z‖ + (‖z‖⁻¹ * ‖z‖) ^ 3) * (‖p‖ * ‖u‖ * ‖v‖) := by ring
          _ = (‖z‖ + 1) * (‖p‖ * ‖u‖ * ‖v‖) := by rw [inv_mul_cancel₀ hpos.ne']; ring
          _ ≤ 2 * (‖p‖ * ‖u‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * ‖p‖ * ‖u‖ * ‖v‖ := by ring
      have hpuv_nn : 0 ≤ ‖p‖ * ‖u‖ * ‖v‖ := by positivity
      calc |maternM0 z * ‖z‖⁻¹ * ⟪z, p⟫_ℝ * ⟪u, v⟫_ℝ +
              (maternM0 z * ‖z‖⁻¹ * ⟪z, u⟫_ℝ * ⟪p, v⟫_ℝ +
                ((-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3) *
                  ⟪z, p⟫_ℝ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ +
                  maternM0 z * ‖z‖⁻¹ * ⟪z, v⟫_ℝ * ⟪p, u⟫_ℝ))|
          ≤ |maternM0 z * ‖z‖⁻¹ * ⟪z, p⟫_ℝ * ⟪u, v⟫_ℝ| +
              (|maternM0 z * ‖z‖⁻¹ * ⟪z, u⟫_ℝ * ⟪p, v⟫_ℝ| +
                (|(-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3) *
                    ⟪z, p⟫_ℝ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ| +
                  |maternM0 z * ‖z‖⁻¹ * ⟪z, v⟫_ℝ * ⟪p, u⟫_ℝ|)) := by
            linarith [abs_add_le (maternM0 z * ‖z‖⁻¹ * ⟪z, p⟫_ℝ * ⟪u, v⟫_ℝ)
              (maternM0 z * ‖z‖⁻¹ * ⟪z, u⟫_ℝ * ⟪p, v⟫_ℝ +
                ((-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3) *
                  ⟪z, p⟫_ℝ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ +
                  maternM0 z * ‖z‖⁻¹ * ⟪z, v⟫_ℝ * ⟪p, u⟫_ℝ)),
              abs_add_le (maternM0 z * ‖z‖⁻¹ * ⟪z, u⟫_ℝ * ⟪p, v⟫_ℝ)
                ((-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3) *
                  ⟪z, p⟫_ℝ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ +
                  maternM0 z * ‖z‖⁻¹ * ⟪z, v⟫_ℝ * ⟪p, u⟫_ℝ),
              abs_add_le
                ((-maternM0 z * ‖z‖⁻¹ ^ 2 - maternM0 z * ‖z‖⁻¹ ^ 3) *
                  ⟪z, p⟫_ℝ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ)
                (maternM0 z * ‖z‖⁻¹ * ⟪z, v⟫_ℝ * ⟪p, u⟫_ℝ)]
        _ ≤ 9 * ‖p‖ * ‖u‖ * ‖v‖ := by linarith
    exact mul_le_mul_of_nonneg_right hnorm3 (norm_nonneg z)

private noncomputable def evalFlip2 (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.flip u
      map_add' := fun A₁ A₂ ↦ by ext p; simp
      map_smul' := fun r A ↦ by ext p; simp }
    ‖u‖
    (fun A ↦ by
      rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
      intro p
      change ‖A p u‖ ≤ ‖u‖ * ‖A‖ * ‖p‖
      calc ‖A p u‖
          ≤ ‖A p‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖A‖ * ‖p‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖u‖ * ‖A‖ * ‖p‖ := by ring)

@[simp]
private lemma evalFlip2_apply (n : ℕ) (u : EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    evalFlip2 n u A = A.flip u := rfl

private noncomputable def maternM4TermBScalar {n : ℕ}
    (u v z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (-maternM2FDeriv1 z u) * ⟪z, v⟫_ℝ

private noncomputable def maternM4TermBScalarDeriv1 {n : ℕ}
    (u v z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ⟪z, v⟫_ℝ • (evalFlip2 n u (-maternM2FDeriv2 z)) + (-maternM2FDeriv1 z u) • innerSL ℝ v

private noncomputable def maternM4TermBScalarDeriv2 {n : ℕ}
    (u v z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  let smL := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  ⟪z, v⟫_ℝ • ((evalFlip2 n u).comp (-maternM2FDeriv3 z)) +
    (smL (innerSL ℝ v) (evalFlip2 n u (-maternM2FDeriv2 z)) +
      smL (evalFlip2 n u (-maternM2FDeriv2 z)) (innerSL ℝ v))

private lemma hasFDerivAt_maternM4TermBScalar {n : ℕ}
    (u v z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (maternM4TermBScalar u v) (maternM4TermBScalarDeriv1 u v z) z := by
  have hf : HasFDerivAt (fun w ↦ -maternM2FDeriv1 w u)
      (evalFlip2 n u (-maternM2FDeriv2 z)) z := by
    refine ((hasFDerivAt_maternM2FDeriv1 z).neg.clm_apply (hasFDerivAt_const u z)).congr_fderiv ?_
    ext p
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
      map_zero, zero_add, evalFlip2_apply]
  have hg : HasFDerivAt (fun w ↦ ⟪w, v⟫_ℝ) (innerSL ℝ v) z := by
    have hfn : (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, v⟫_ℝ) = innerSL ℝ v :=
      funext fun w ↦ (real_inner_comm w v).symm
    rw [hfn]
    exact (innerSL ℝ v).hasFDerivAt (x := z)
  refine (hf.mul hg).congr_fderiv ?_
  ext p
  simp only [maternM4TermBScalarDeriv1, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_maternM4TermBScalarDeriv1 {n : ℕ}
    (u v z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (maternM4TermBScalarDeriv1 u v) (maternM4TermBScalarDeriv2 u v z) z := by
  let smL := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hg : HasFDerivAt (fun w ↦ ⟪w, v⟫_ℝ) (innerSL ℝ v) z := by
    have hfn : (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, v⟫_ℝ) = innerSL ℝ v :=
      funext fun w ↦ (real_inner_comm w v).symm
    rw [hfn]
    exact (innerSL ℝ v).hasFDerivAt (x := z)
  have hf1 : HasFDerivAt (fun w ↦ -maternM2FDeriv1 w u)
      (evalFlip2 n u (-maternM2FDeriv2 z)) z := by
    refine ((hasFDerivAt_maternM2FDeriv1 z).neg.clm_apply (hasFDerivAt_const u z)).congr_fderiv ?_
    ext p
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
      map_zero, zero_add, evalFlip2_apply]
  by_cases hz : z = 0
  · subst hz
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    let δ1 := c / (2 * (2 * ‖u‖ * ‖v‖ + 1))
    have hδ1 : 0 < δ1 := by positivity
    obtain ⟨δ2, hδ2, hball2⟩ := Metric.mem_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp
        (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_maternM2FDeriv1 0).neg)
        (show 0 < c / (2 * (‖u‖ + 1) * (‖v‖ + 1)) by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (lt_min hδ1 hδ2)]
      with w hw
    rw [mem_ball_zero_iff, lt_min_iff] at hw
    have hw2 : dist w 0 < δ2 := by rw [dist_zero_right]; exact hw.2
    have h_m1 := hball2 hw2
    simp only [zero_add] at h_m1
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
    intro p
    have h_in : ∀ a b : EuclideanSpace ℝ (Fin n), ((innerSL ℝ) a) b = ⟪a, b⟫_ℝ :=
      fun a b ↦ innerSL_apply_apply ℝ a b
    let rem1 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      -maternM2FDeriv1 (n := n) w - -maternM2FDeriv1 0 - -maternM2FDeriv2 0 w
    have heval : (maternM4TermBScalarDeriv1 u v (0 + w) - maternM4TermBScalarDeriv1 u v 0 -
        maternM4TermBScalarDeriv2 u v 0 w) p =
        ⟪w, v⟫_ℝ * (((maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 w) p) u) +
          (rem1 u) * ⟪v, p⟫_ℝ := by
      simp only [rem1, zero_add, maternM4TermBScalarDeriv1, maternM4TermBScalarDeriv2,
        evalFlip2_apply, inner_zero_left, zero_smul, zero_add, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.flip_apply, neg_apply, smulRightL_eval, h_in,
        smul_eq_mul]
      rw [real_inner_comm v w]
      ring
    rw [heval, Real.norm_eq_abs]
    have hlip : ‖maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 w‖ ≤ 2 * ‖w‖ := by
      rw [norm_sub_rev]; exact norm_maternM2FDeriv2_sub_zero_le w
    have h2p : |((maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 w) p) u| ≤
        2 * ‖w‖ * ‖p‖ * ‖u‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖((maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 w) p) u‖
          ≤ ‖(maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 w) p‖ * ‖u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 w‖ * ‖p‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (2 * ‖w‖) * ‖p‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlip (norm_nonneg _)) (norm_nonneg _)
    have ht1 : |⟪w, v⟫_ℝ * (((maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 w) p) u)| ≤
        (c / 2) * ‖w‖ * ‖p‖ := by
      rw [abs_mul]
      calc |⟪w, v⟫_ℝ| * |((maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 w) p) u|
          ≤ (‖w‖ * ‖v‖) * (2 * ‖w‖ * ‖p‖ * ‖u‖) :=
            mul_le_mul (abs_real_inner_le_norm w v) h2p (abs_nonneg _) (by positivity)
        _ = (2 * ‖u‖ * ‖v‖ * ‖w‖) * ‖w‖ * ‖p‖ := by ring
        _ ≤ (2 * ‖u‖ * ‖v‖ * δ1) * ‖w‖ * ‖p‖ := by
            have h1w : ‖w‖ ≤ δ1 := hw.1.le
            gcongr
        _ ≤ (c / 2) * ‖w‖ * ‖p‖ := by
            have h1c : 2 * ‖u‖ * ‖v‖ * δ1 ≤ c / 2 := by
              dsimp only [δ1]
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [norm_nonneg u, norm_nonneg v]
            gcongr
    have ht2 : |(rem1 u) * ⟪v, p⟫_ℝ| ≤ (c / 2) * ‖w‖ * ‖p‖ := by
      rw [abs_mul]
      have hdiff_u : |rem1 u| ≤ c / (2 * (‖u‖ + 1) * (‖v‖ + 1)) * ‖w‖ * ‖u‖ := by
        rw [← Real.norm_eq_abs]
        calc ‖rem1 u‖
            ≤ ‖rem1‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (c / (2 * (‖u‖ + 1) * (‖v‖ + 1)) * ‖w‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right h_m1 (norm_nonneg u)
      calc |rem1 u| * |⟪v, p⟫_ℝ|
          ≤ (c / (2 * (‖u‖ + 1) * (‖v‖ + 1)) * ‖w‖ * ‖u‖) * (‖v‖ * ‖p‖) :=
            mul_le_mul hdiff_u (abs_real_inner_le_norm v p) (abs_nonneg _) (by positivity)
        _ = (c / (2 * (‖u‖ + 1) * (‖v‖ + 1)) * (‖u‖ * ‖v‖)) * ‖w‖ * ‖p‖ := by ring
        _ ≤ (c / 2) * ‖w‖ * ‖p‖ := by
            have h2c : c / (2 * (‖u‖ + 1) * (‖v‖ + 1)) * (‖u‖ * ‖v‖) ≤ c / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [norm_nonneg u, norm_nonneg v]
            gcongr
    calc |⟪w, v⟫_ℝ * (((maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 w) p) u) +
            (rem1 u) * ⟪v, p⟫_ℝ|
        ≤ |⟪w, v⟫_ℝ * (((maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 w) p) u)| +
            |(rem1 u) * ⟪v, p⟫_ℝ| := abs_add_le _ _
      _ ≤ (c / 2) * ‖w‖ * ‖p‖ + (c / 2) * ‖w‖ * ‖p‖ := add_le_add ht1 ht2
      _ = c * ‖w‖ * ‖p‖ := by ring
  · have hf2 : HasFDerivAt (fun w ↦ evalFlip2 n u (-maternM2FDeriv2 w))
        ((evalFlip2 n u).comp (-maternM2FDeriv3 z)) z :=
      (evalFlip2 n u).hasFDerivAt.comp z (hasFDerivAt_maternM2FDeriv2_of_ne hz).neg
    refine ((hg.smul hf2).add (hf1.smul_const (innerSL ℝ v))).congr_fderiv ?_
    ext q p
    simp only [maternM4TermBScalarDeriv2, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply, evalFlip2_apply, smulRightL_eval, smul_eq_mul]
    ring

private lemma norm_maternM4TermBScalarDeriv2_sub_zero_le {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)} (hz1 : ‖z‖ ≤ 1) :
    ‖maternM4TermBScalarDeriv2 u v z - maternM4TermBScalarDeriv2 u v 0‖ ≤
      13 * ‖u‖ * ‖v‖ * ‖z‖ := by
  let d2 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 z
  have hlip2 : ‖d2‖ ≤ 2 * ‖z‖ := by
    simp only [d2]; rw [norm_sub_rev]; exact norm_maternM2FDeriv2_sub_zero_le z
  have h3_le : ‖maternM2FDeriv3 z‖ * ‖z‖ ≤ 9 * ‖z‖ := norm_maternM2FDeriv3_mul_norm_le hz1
  rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
  intro q
  rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
  intro p
  have h_in : ∀ a b : EuclideanSpace ℝ (Fin n), ((innerSL ℝ) a) b = ⟪a, b⟫_ℝ :=
    fun a b ↦ innerSL_apply_apply ℝ a b
  have heval : (maternM4TermBScalarDeriv2 u v z - maternM4TermBScalarDeriv2 u v 0) q p =
      (d2 q u) * ⟪v, p⟫_ℝ + ((d2 p u) * ⟪v, q⟫_ℝ - (maternM2FDeriv3 z q p u) * ⟪z, v⟫_ℝ) := by
    simp only [d2, maternM4TermBScalarDeriv2, ContinuousLinearMap.comp_apply,
      evalFlip2_apply, inner_zero_left, zero_smul, zero_add, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.flip_apply, neg_apply, smulRightL_eval, h_in,
      smul_eq_mul]
    ring
  rw [heval, Real.norm_eq_abs]
  have hdiff2 : ∀ a : EuclideanSpace ℝ (Fin n), |d2 a u| ≤ 2 * ‖z‖ * ‖a‖ * ‖u‖ := fun a ↦ by
    rw [← Real.norm_eq_abs]
    calc ‖d2 a u‖
        ≤ ‖d2 a‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖d2‖ * ‖a‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (2 * ‖z‖) * ‖a‖ * ‖u‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlip2 (norm_nonneg _)) (norm_nonneg _)
  have ht1 : |(d2 q u) * ⟪v, p⟫_ℝ| ≤ 2 * ‖u‖ * ‖v‖ * ‖z‖ * ‖q‖ * ‖p‖ := by
    rw [abs_mul]
    calc |d2 q u| * |⟪v, p⟫_ℝ|
        ≤ (2 * ‖z‖ * ‖q‖ * ‖u‖) * (‖v‖ * ‖p‖) :=
          mul_le_mul (hdiff2 q) (abs_real_inner_le_norm v p) (abs_nonneg _) (by positivity)
      _ = 2 * ‖u‖ * ‖v‖ * ‖z‖ * ‖q‖ * ‖p‖ := by ring
  have ht2 : |(d2 p u) * ⟪v, q⟫_ℝ| ≤ 2 * ‖u‖ * ‖v‖ * ‖z‖ * ‖q‖ * ‖p‖ := by
    rw [abs_mul]
    calc |d2 p u| * |⟪v, q⟫_ℝ|
        ≤ (2 * ‖z‖ * ‖p‖ * ‖u‖) * (‖v‖ * ‖q‖) :=
          mul_le_mul (hdiff2 p) (abs_real_inner_le_norm v q) (abs_nonneg _) (by positivity)
      _ = 2 * ‖u‖ * ‖v‖ * ‖z‖ * ‖q‖ * ‖p‖ := by ring
  have ht3 : |(maternM2FDeriv3 z q p u) * ⟪z, v⟫_ℝ| ≤ 9 * ‖u‖ * ‖v‖ * ‖z‖ * ‖q‖ * ‖p‖ := by
    rw [abs_mul]
    have h3qpu : |maternM2FDeriv3 z q p u| ≤ ‖maternM2FDeriv3 z‖ * ‖q‖ * ‖p‖ * ‖u‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖maternM2FDeriv3 z q p u‖
          ≤ ‖maternM2FDeriv3 z q p‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖maternM2FDeriv3 z q‖ * ‖p‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖maternM2FDeriv3 z‖ * ‖q‖ * ‖p‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
              (norm_nonneg _)
    calc |maternM2FDeriv3 z q p u| * |⟪z, v⟫_ℝ|
        ≤ (‖maternM2FDeriv3 z‖ * ‖q‖ * ‖p‖ * ‖u‖) * (‖z‖ * ‖v‖) :=
          mul_le_mul h3qpu (abs_real_inner_le_norm z v) (abs_nonneg _) (by positivity)
      _ = (‖maternM2FDeriv3 z‖ * ‖z‖) * (‖u‖ * ‖v‖ * ‖q‖ * ‖p‖) := by ring
      _ ≤ (9 * ‖z‖) * (‖u‖ * ‖v‖ * ‖q‖ * ‖p‖) :=
          mul_le_mul_of_nonneg_right h3_le (by positivity)
      _ = 9 * ‖u‖ * ‖v‖ * ‖z‖ * ‖q‖ * ‖p‖ := by ring
  calc |(d2 q u) * ⟪v, p⟫_ℝ + ((d2 p u) * ⟪v, q⟫_ℝ - (maternM2FDeriv3 z q p u) * ⟪z, v⟫_ℝ)|
      ≤ |(d2 q u) * ⟪v, p⟫_ℝ| +
          |(d2 p u) * ⟪v, q⟫_ℝ - (maternM2FDeriv3 z q p u) * ⟪z, v⟫_ℝ| := abs_add_le _ _
    _ ≤ |(d2 q u) * ⟪v, p⟫_ℝ| +
          (|(d2 p u) * ⟪v, q⟫_ℝ| + |(maternM2FDeriv3 z q p u) * ⟪z, v⟫_ℝ|) := by
          linarith [abs_sub ((d2 p u) * ⟪v, q⟫_ℝ) ((maternM2FDeriv3 z q p u) * ⟪z, v⟫_ℝ)]
    _ ≤ 2 * ‖u‖ * ‖v‖ * ‖z‖ * ‖q‖ * ‖p‖ +
          (2 * ‖u‖ * ‖v‖ * ‖z‖ * ‖q‖ * ‖p‖ + 9 * ‖u‖ * ‖v‖ * ‖z‖ * ‖q‖ * ‖p‖) := by linarith
    _ = 13 * ‖u‖ * ‖v‖ * ‖z‖ * ‖q‖ * ‖p‖ := by ring

private lemma continuousAt_maternM2FDeriv3_of_ne {n : ℕ}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ContinuousAt (maternM2FDeriv3 (n := n)) z := by
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let smL := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  let smL2 := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    ).toContinuousLinearEquiv.toContinuousLinearMap
  let compL_sm := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    ((EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) smL
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ maternM0 w * ‖w‖⁻¹
  let g' : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun w ↦
    (-maternM0 w * ‖w‖⁻¹ ^ 2 - maternM0 w * ‖w‖⁻¹ ^ 3) • ι w
  have hopen : {w : EuclideanSpace ℝ (Fin n) | w ≠ 0} ∈ 𝓝 z := isOpen_ne.mem_nhds hz
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hm0_cont : Continuous (maternM0 (n := n)) := by
    rw [show (maternM0 (n := n)) = fun w ↦ Real.exp (-‖w‖) from funext maternM0_def]
    fun_prop
  have hg_cont : ContinuousAt g z :=
    hm0_cont.continuousAt.mul (continuous_norm.continuousAt.inv₀ hnorm_ne)
  have hg'_cont : ContinuousAt g' z := by
    have hc1 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) ↦
        -maternM0 w * ‖w‖⁻¹ ^ 2 - maternM0 w * ‖w‖⁻¹ ^ 3) z :=
      ((hm0_cont.continuousAt.neg.mul
        ((continuous_norm.continuousAt.inv₀ hnorm_ne).pow 2)).sub
        (hm0_cont.continuousAt.mul
          ((continuous_norm.continuousAt.inv₀ hnorm_ne).pow 3)))
    exact hc1.smul ι.continuous.continuousAt
  have ht1 : ContinuousAt (fun w ↦ smL2 (g w • ι w) ι) z :=
    (smL2.continuous.continuousAt.comp (hg_cont.smul ι.continuous.continuousAt)).clm_apply
      continuousAt_const
  have ht2 : ContinuousAt (fun w ↦ (smL (g w • ι w)).comp ι) z :=
    (smL.continuous.continuousAt.comp (hg_cont.smul ι.continuous.continuousAt)).clm_comp
      continuousAt_const
  have ht3a : ContinuousAt (fun w ↦ smL (g' w) (ι w) + g w • ι) z :=
    ((smL.continuous.continuousAt.comp hg'_cont).clm_apply ι.continuous.continuousAt).add
      (hg_cont.smul continuousAt_const)
  have ht3 : ContinuousAt (fun w ↦ (flipL (compL_sm (smL (g' w) (ι w) + g w • ι))) (ι w)) z :=
    (flipL.continuous.continuousAt.comp
      (compL_sm.continuous.continuousAt.comp ht3a)).clm_apply
      ι.continuous.continuousAt
  have heq : maternM2FDeriv3 (n := n) =ᶠ[𝓝 z] fun w ↦
      smL2 (g w • ι w) ι + ((smL (g w • ι w)).comp ι +
        (flipL (compL_sm (smL (g' w) (ι w) + g w • ι))) (ι w)) := by
    have hflip_apply : ∀ A y p, flipL A y p = A p y := fun _ _ _ ↦ rfl
    filter_upwards [hopen] with w hw
    ext p u v
    simp only [maternM2FDeriv3, hw, ↓reduceIte, add_apply, smul_apply, smul_eq_mul,
      hflip_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.compL_apply,
      smulRightL_eval, smulRightL_eval2, g, g', ι, smL, smL2, compL_sm]
  exact (ht1.add (ht2.add ht3)).congr heq.symm

private lemma contDiff_maternM4TermBScalar {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (maternM4TermBScalar u v) := by
  have hf1 : fderiv ℝ (maternM4TermBScalar u v) = maternM4TermBScalarDeriv1 u v :=
    funext fun z ↦ (hasFDerivAt_maternM4TermBScalar u v z).fderiv
  have hf2 : fderiv ℝ (maternM4TermBScalarDeriv1 u v) = maternM4TermBScalarDeriv2 u v :=
    funext fun z ↦ (hasFDerivAt_maternM4TermBScalarDeriv1 u v z).fderiv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_maternM4TermBScalar u v z).differentiableAt, by simp, ?_⟩
  rw [hf1]
  refine contDiff_one_iff_fderiv.mpr
    ⟨fun z ↦ (hasFDerivAt_maternM4TermBScalarDeriv1 u v z).differentiableAt, ?_⟩
  rw [hf2, continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M := 13 * ‖u‖ * ‖v‖ + 1
    have hM : 0 < M := by positivity
    refine ⟨min 1 (ε / M), lt_min zero_lt_one (by positivity), fun {w} hw ↦ ?_⟩
    rw [dist_zero_right] at hw
    rw [dist_eq_norm]
    have hw1 : ‖w‖ ≤ 1 := (lt_of_lt_of_le hw (min_le_left _ _)).le
    have hwe : ‖w‖ < ε / M := lt_of_lt_of_le hw (min_le_right _ _)
    calc ‖maternM4TermBScalarDeriv2 u v w - maternM4TermBScalarDeriv2 u v 0‖
        ≤ 13 * ‖u‖ * ‖v‖ * ‖w‖ := norm_maternM4TermBScalarDeriv2_sub_zero_le u v hw1
      _ ≤ M * ‖w‖ := by
          have h13 : 13 * ‖u‖ * ‖v‖ ≤ M := by dsimp only [M]; linarith
          gcongr
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hwe hM
      _ = ε := mul_div_cancel₀ ε hM.ne'
  · let smL := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    have hcont_m2f2 : ContinuousAt (maternM2FDeriv2 (n := n)) z :=
      (hasFDerivAt_maternM2FDeriv2_of_ne hz).continuousAt
    have hcont_m2f3 : ContinuousAt (maternM2FDeriv3 (n := n)) z :=
      continuousAt_maternM2FDeriv3_of_ne hz
    have hinner : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, v⟫_ℝ) z := by
      have hfn : (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w, v⟫_ℝ) = innerSL ℝ v :=
        funext fun w ↦ (real_inner_comm w v).symm
      rw [hfn]
      exact (innerSL ℝ v).continuous.continuousAt
    have hflip_m2 : ContinuousAt (fun w ↦ evalFlip2 n u (-maternM2FDeriv2 (n := n) w)) z :=
      (evalFlip2 n u).continuous.continuousAt.comp hcont_m2f2.neg
    have hflip_m3 : ContinuousAt (fun w ↦ (evalFlip2 n u).comp (-maternM2FDeriv3 (n := n) w)) z :=
      continuousAt_const.clm_comp hcont_m2f3.neg
    have hs1 : ContinuousAt
        (fun w ↦ ⟪w, v⟫_ℝ • ((evalFlip2 n u).comp (-maternM2FDeriv3 (n := n) w))) z :=
      hinner.smul hflip_m3
    have hs2 : ContinuousAt (fun w ↦ smL (innerSL ℝ v) (evalFlip2 n u (-maternM2FDeriv2 w))) z :=
      (smL (innerSL ℝ v)).continuous.continuousAt.comp hflip_m2
    have hs3 : ContinuousAt (fun w ↦ smL (evalFlip2 n u (-maternM2FDeriv2 w)) (innerSL ℝ v)) z :=
      (smL.continuous.continuousAt.comp hflip_m2).clm_apply continuousAt_const
    exact hs1.add (hs2.add hs3)

private lemma contDiff_maternM4TermB {n : ℕ} :
    ContDiff ℝ 2 (maternM4TermB (n := n)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hbasis : (maternM4TermB (n := n)) = fun w ↦
      ∑ i : Fin n, ∑ j : Fin n,
        maternM4TermBScalar (b i) (b j) w •
          ((innerSL ℝ (b i)).smulRight (innerSL ℝ (b j))) := by
    ext w u v
    have hu : ∑ i : Fin n, ⟪b i, u⟫_ℝ • b i = u := b.sum_repr' u
    have hv : ∑ j : Fin n, ⟪b j, v⟫_ℝ • b j = v := b.sum_repr' v
    have h1 : (-maternM2FDeriv1 w) u = ∑ i : Fin n, ⟪b i, u⟫_ℝ * (-maternM2FDeriv1 w (b i)) := by
      conv_lhs => rw [← hu]
      rw [map_sum]
      simp only [map_smul, neg_apply, smul_eq_mul]
    have h2 : ⟪w, v⟫_ℝ = ∑ j : Fin n, ⟪b j, v⟫_ℝ * ⟪w, b j⟫_ℝ := by
      conv_lhs => rw [← hv]
      rw [inner_sum]
      simp only [inner_smul_right]
    simp only [maternM4TermB, maternM4TermBScalar, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply ℝ, smul_eq_mul, h1, h2]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hbasis]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (contDiff_maternM4TermBScalar (b i) (b j)).smul_const _

/-- Global $C^4$ regularity of `maternM4` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_maternM4 {n : ℕ} : ContDiff ℝ 4 (maternM4 (n := n)) := by
  have hf1 : fderiv ℝ (maternM4 (n := n)) = maternM4FDeriv1 :=
    funext fun z ↦ (hasFDerivAt_maternM4 z).fderiv
  have hf2 : fderiv ℝ (maternM4FDeriv1 (n := n)) = maternM4FDeriv2 :=
    funext fun z ↦ (hasFDerivAt_maternM4FDeriv1 z).fderiv
  have hcdA : ContDiff ℝ 2 (maternM4TermA (n := n)) :=
    (contDiff_maternM2 (n := n)).neg.smul contDiff_const
  have hcd2 : ContDiff ℝ 2 (maternM4FDeriv2 (n := n)) := hcdA.add contDiff_maternM4TermB
  rw [show (4 : WithTop ℕ∞) = 3 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_maternM4 z).differentiableAt, by simp, ?_⟩
  rw [hf1, show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_maternM4FDeriv1 z).differentiableAt, by simp, ?_⟩
  rwa [hf2]

/-- `maternM4` belongs to the $C^{4,1}$ Hölder class `MemHolderC2k 2 1` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem memHolderC2k_maternM4 {n : ℕ} : MemHolderC2k 2 1 (maternM4 (n := n)) := by
  have hf1 : fderiv ℝ (maternM4 (n := n)) = maternM4FDeriv1 :=
    funext fun z ↦ (hasFDerivAt_maternM4 z).fderiv
  have hf2 : fderiv ℝ (maternM4FDeriv1 (n := n)) = maternM4FDeriv2 :=
    funext fun z ↦ (hasFDerivAt_maternM4FDeriv1 z).fderiv
  have hcdA : ContDiff ℝ 2 (maternM4TermA (n := n)) :=
    (contDiff_maternM2 (n := n)).neg.smul contDiff_const
  have hcdB : ContDiff ℝ 2 (maternM4TermB (n := n)) := contDiff_maternM4TermB
  have hcd2 : ContDiff ℝ 2 (maternM4FDeriv2 (n := n)) := hcdA.add hcdB
  refine ⟨15, 1, zero_le_one, by norm_num, zero_lt_one, ?_, fun z hz1 ↦ ?_⟩
  · simpa using (contDiff_maternM4 (n := n))
  · simp only [Nat.reduceMul, Real.rpow_one]
    rw [ContinuousMultilinearMap.opNorm_le_iff (by positivity)]
    intro m
    have heval : ∀ w : EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ 4 (maternM4 (n := n)) w m =
          (-maternM2FDeriv2 w (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ +
            maternM4TermBScalarDeriv2 (m 2) (m 3) w (m 0) (m 1) := fun w ↦ by
      have h4 : iteratedFDeriv ℝ 4 (maternM4 (n := n)) w m =
          (iteratedFDeriv ℝ 2 (maternM4FDeriv2 (n := n)) w (Fin.init (Fin.init m)))
            (m 2) (m 3) := by
        rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, hf1, hf2]
        rfl
      have hclm1 : (iteratedFDeriv ℝ 2 (maternM4FDeriv2 (n := n)) w (Fin.init (Fin.init m))) (m 2) =
          iteratedFDeriv ℝ 2 (fun y ↦ maternM4FDeriv2 y (m 2)) w (Fin.init (Fin.init m)) :=
        (iteratedFDeriv_clm_apply_const_apply hcd2 le_rfl).symm
      have hcd2_u : ContDiff ℝ 2 (fun y ↦ maternM4FDeriv2 (n := n) y (m 2)) :=
        hcd2.clm_apply contDiff_const
      have hclm2 : (iteratedFDeriv ℝ 2 (fun y ↦ maternM4FDeriv2 y (m 2)) w (Fin.init (Fin.init m)))
          (m 3) =
          iteratedFDeriv ℝ 2 (fun y ↦ maternM4FDeriv2 y (m 2) (m 3)) w (Fin.init (Fin.init m)) :=
        (iteratedFDeriv_clm_apply_const_apply hcd2_u le_rfl).symm
      have hsplit_fn : (fun y ↦ maternM4FDeriv2 (n := n) y (m 2) (m 3)) =
          (fun y ↦ (-maternM2 y) * ⟪m 2, m 3⟫_ℝ) + maternM4TermBScalar (m 2) (m 3) := by
        ext y
        simp only [maternM4FDeriv2, maternM4TermA, maternM4TermB, maternM4TermBScalar,
          Pi.add_apply, add_apply, smul_apply, neg_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply ℝ, smul_eq_mul]
      have hcdA_uv : ContDiff ℝ 2 (fun y ↦ (-maternM2 (n := n) y) * ⟪m 2, m 3⟫_ℝ) :=
        (contDiff_maternM2 (n := n)).neg.mul contDiff_const
      have hcdB_uv : ContDiff ℝ 2 (maternM4TermBScalar (m 2) (m 3)) :=
        contDiff_maternM4TermBScalar (m 2) (m 3)
      have hsum : iteratedFDeriv ℝ 2 (fun y ↦ maternM4FDeriv2 (n := n) y (m 2) (m 3)) =
          iteratedFDeriv ℝ 2 (fun y ↦ (-maternM2 y) * ⟪m 2, m 3⟫_ℝ) +
            iteratedFDeriv ℝ 2 (maternM4TermBScalar (m 2) (m 3)) := by
        rw [hsplit_fn]
        exact iteratedFDeriv_add (hcdA_uv.of_le le_rfl) (hcdB_uv.of_le le_rfl)
      have hA : iteratedFDeriv ℝ 2 (fun y ↦ (-maternM2 (n := n) y) * ⟪m 2, m 3⟫_ℝ) w
          (Fin.init (Fin.init m)) = (-maternM2FDeriv2 w (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ := by
        have hfA1 : fderiv ℝ (fun y ↦ (-maternM2 (n := n) y) * ⟪m 2, m 3⟫_ℝ) =
            fun y ↦ ⟪m 2, m 3⟫_ℝ • (-maternM2FDeriv1 y) :=
          funext fun y ↦ ((hasFDerivAt_maternM2 y).neg.mul_const ⟪m 2, m 3⟫_ℝ).fderiv
        have hfA2 : fderiv ℝ (fderiv ℝ (fun y ↦ (-maternM2 (n := n) y) * ⟪m 2, m 3⟫_ℝ)) =
            fun y ↦ ⟪m 2, m 3⟫_ℝ • (-maternM2FDeriv2 y) := by
          rw [hfA1]
          exact funext fun y ↦ ((hasFDerivAt_maternM2FDeriv1 y).neg.const_smul ⟪m 2, m 3⟫_ℝ).fderiv
        rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply, hfA2]
        simp only [smul_apply, neg_apply, smul_eq_mul]
        change ⟪m 2, m 3⟫_ℝ * -((maternM2FDeriv2 w) (m 0)) (m 1) = _
        ring
      have hB : iteratedFDeriv ℝ 2 (maternM4TermBScalar (m 2) (m 3)) w (Fin.init (Fin.init m)) =
          maternM4TermBScalarDeriv2 (m 2) (m 3) w (m 0) (m 1) := by
        have hfB1 : fderiv ℝ (maternM4TermBScalar (m 2) (m 3)) =
            maternM4TermBScalarDeriv1 (m 2) (m 3) :=
          funext fun y ↦ (hasFDerivAt_maternM4TermBScalar (m 2) (m 3) y).fderiv
        have hfB2 : fderiv ℝ (maternM4TermBScalarDeriv1 (m 2) (m 3)) =
            maternM4TermBScalarDeriv2 (m 2) (m 3) :=
          funext fun y ↦ (hasFDerivAt_maternM4TermBScalarDeriv1 (m 2) (m 3) y).fderiv
        rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply, hfB1, hfB2]
        rfl
      simp only [h4, hclm1, hclm2, hsum, Pi.add_apply, add_apply, hA, hB]
    rw [sub_apply, heval z, heval 0]
    let d2 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      maternM2FDeriv2 (n := n) 0 - maternM2FDeriv2 z
    have htA : |((-maternM2FDeriv2 z (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ) -
        ((-maternM2FDeriv2 0 (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ)| ≤
        2 * ‖z‖ * ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * ‖m 3‖ := by
      have hrew : ((-maternM2FDeriv2 z (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ) -
          ((-maternM2FDeriv2 0 (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ) =
          (d2 (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ := by
        simp only [d2, sub_apply]; ring
      rw [hrew, abs_mul]
      have hrev : ‖d2‖ ≤ 2 * ‖z‖ := by
        simp only [d2]; rw [norm_sub_rev]; exact norm_maternM2FDeriv2_sub_zero_le z
      have h2_le : |d2 (m 0) (m 1)| ≤ 2 * ‖z‖ * ‖m 0‖ * ‖m 1‖ := by
        rw [← Real.norm_eq_abs]
        calc ‖d2 (m 0) (m 1)‖
            ≤ ‖d2 (m 0)‖ * ‖m 1‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖d2‖ * ‖m 0‖ * ‖m 1‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (2 * ‖z‖) * ‖m 0‖ * ‖m 1‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hrev (norm_nonneg _)) (norm_nonneg _)
      calc |d2 (m 0) (m 1)| * |⟪m 2, m 3⟫_ℝ|
          ≤ (2 * ‖z‖ * ‖m 0‖ * ‖m 1‖) * (‖m 2‖ * ‖m 3‖) :=
            mul_le_mul h2_le (abs_real_inner_le_norm (m 2) (m 3)) (abs_nonneg _) (by positivity)
        _ = 2 * ‖z‖ * ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * ‖m 3‖ := by ring
    have htB : |maternM4TermBScalarDeriv2 (m 2) (m 3) z (m 0) (m 1) -
        maternM4TermBScalarDeriv2 (m 2) (m 3) 0 (m 0) (m 1)| ≤
        13 * ‖z‖ * ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * ‖m 3‖ := by
      have hrew : maternM4TermBScalarDeriv2 (m 2) (m 3) z (m 0) (m 1) -
          maternM4TermBScalarDeriv2 (m 2) (m 3) 0 (m 0) (m 1) =
          ((maternM4TermBScalarDeriv2 (m 2) (m 3) z -
            maternM4TermBScalarDeriv2 (m 2) (m 3) 0) (m 0)) (m 1) := by
        simp only [sub_apply]
      rw [hrew, ← Real.norm_eq_abs]
      calc ‖((maternM4TermBScalarDeriv2 (m 2) (m 3) z -
              maternM4TermBScalarDeriv2 (m 2) (m 3) 0) (m 0)) (m 1)‖
          ≤ ‖(maternM4TermBScalarDeriv2 (m 2) (m 3) z -
              maternM4TermBScalarDeriv2 (m 2) (m 3) 0) (m 0)‖ * ‖m 1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖maternM4TermBScalarDeriv2 (m 2) (m 3) z -
              maternM4TermBScalarDeriv2 (m 2) (m 3) 0‖ * ‖m 0‖ * ‖m 1‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (13 * ‖m 2‖ * ‖m 3‖ * ‖z‖) * ‖m 0‖ * ‖m 1‖ := by
            have hb := norm_maternM4TermBScalarDeriv2_sub_zero_le (m 2) (m 3) hz1
            gcongr
        _ = 13 * ‖z‖ * ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * ‖m 3‖ := by ring
    have hsplit : ((-maternM2FDeriv2 z (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ +
          maternM4TermBScalarDeriv2 (m 2) (m 3) z (m 0) (m 1)) -
        ((-maternM2FDeriv2 0 (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ +
          maternM4TermBScalarDeriv2 (m 2) (m 3) 0 (m 0) (m 1)) =
        ((-maternM2FDeriv2 z (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ -
          (-maternM2FDeriv2 0 (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ) +
        (maternM4TermBScalarDeriv2 (m 2) (m 3) z (m 0) (m 1) -
          maternM4TermBScalarDeriv2 (m 2) (m 3) 0 (m 0) (m 1)) := by ring
    rw [hsplit]
    calc |((-maternM2FDeriv2 z (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ -
            (-maternM2FDeriv2 0 (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ) +
          (maternM4TermBScalarDeriv2 (m 2) (m 3) z (m 0) (m 1) -
            maternM4TermBScalarDeriv2 (m 2) (m 3) 0 (m 0) (m 1))|
        ≤ |(-maternM2FDeriv2 z (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ -
            (-maternM2FDeriv2 0 (m 0) (m 1)) * ⟪m 2, m 3⟫_ℝ| +
          |maternM4TermBScalarDeriv2 (m 2) (m 3) z (m 0) (m 1) -
            maternM4TermBScalarDeriv2 (m 2) (m 3) 0 (m 0) (m 1)| := abs_add_le _ _
      _ ≤ 2 * ‖z‖ * ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * ‖m 3‖ +
            13 * ‖z‖ * ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * ‖m 3‖ := add_le_add htA htB
      _ = 15 * ‖z‖ * (‖m 0‖ * (‖m 1‖ * (‖m 2‖ * ‖m 3‖))) := by ring
      _ = 15 * ‖z‖ * ∏ i : Fin 4, ‖m i‖ := by rw [Fin.prod_univ_four]; ring

/-! ### 3. Proposition 2.2 ($k = 2$ and $k = 4$) -/

/-- **Proposition 2.2 (Case $k = 2$)**: on any bounded domain
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) satisfying `Metric.HasInteriorConeCondition R θ Ω`,
for every `f : RealFracSobolev (EuclideanSpace ℝ (Fin n)) (3 / 2 + n / 2)`,
its Matérn-$C^2$ ($\phi_{M_2}$) native-space interpolant satisfies
$|f_{\text{rep}}(\mathbf{x}) - \mathcal{I}_{M_2}(f_{\text{rep}})(\mathbf{x})| \le C h^{3/2} \|f\|$
for all $\mathbf{x} \in \Omega$ and sufficiently small fill distance $h \le h_0$. -/
theorem exists_maternC2_sobolev_interp_error {n : ℕ} [NeZero n] {R θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Metric.HasInteriorConeCondition R θ Ω)
    (hbdd : Bornology.IsBounded Ω) :
    let hν : (0 : ℝ) < 3 / 2 := by norm_num
    let ha : (0 : ℝ) < 1 := zero_lt_one
    let H := Real.MaternRKHS (EuclideanSpace ℝ (Fin n)) hν ha
    let _ : RKHS ℝ H (EuclideanSpace ℝ (Fin n)) ℝ := Real.MaternRKHS.instRKHS
    ∃ h₀ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
        Function.Injective x →
        Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ →
        ∀ f (y : Ω),
          let u : H := (Real.maternRKHSToSobolevCLE hν ha).symm f
          |u y.1 - RKHS.kernelInterpolant H (fun j ↦ (x j).1) (fun j ↦ u (x j).1) y.1| ≤
            C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((3 : ℝ) / 2) *
              ‖f‖ := by
  intro hν ha H _
  have hrate : ((1 : ℕ) : ℝ) + 1 / 2 = (3 : ℝ) / 2 := by norm_num
  simpa only [hrate] using
    exists_matern_sobolev_interp_error_of_eq_mul_maternKernel (k := 1) hν zero_lt_one hΩ hbdd
      isStrictlyPosDefKernel_maternM2
      (fun u v ↦ by rw [maternM2_sub_eq_maternKernel, one_mul])
      memHolderC2k_maternM2

/-- **Proposition 2.2 (Case $k = 4$)**: on any bounded domain
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) satisfying `Metric.HasInteriorConeCondition R θ Ω`,
for every `f : RealFracSobolev (EuclideanSpace ℝ (Fin n)) (5 / 2 + n / 2)`,
its Matérn-$C^4$ ($\phi_{M_4}$) native-space interpolant satisfies
$|f_{\text{rep}}(\mathbf{x}) - \mathcal{I}_{M_4}(f_{\text{rep}})(\mathbf{x})| \le C h^{5/2} \|f\|$
for all $\mathbf{x} \in \Omega$ and sufficiently small fill distance $h \le h_0$. -/
theorem exists_maternC4_sobolev_interp_error {n : ℕ} [NeZero n] {R θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Metric.HasInteriorConeCondition R θ Ω)
    (hbdd : Bornology.IsBounded Ω) :
    let hν : (0 : ℝ) < 5 / 2 := by norm_num
    let ha : (0 : ℝ) < 1 := zero_lt_one
    let H := Real.MaternRKHS (EuclideanSpace ℝ (Fin n)) hν ha
    let _ : RKHS ℝ H (EuclideanSpace ℝ (Fin n)) ℝ := Real.MaternRKHS.instRKHS
    ∃ h₀ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
        Function.Injective x →
        Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ →
        ∀ f (y : Ω),
          let u : H := (Real.maternRKHSToSobolevCLE hν ha).symm f
          |u y.1 - RKHS.kernelInterpolant H (fun j ↦ (x j).1) (fun j ↦ u (x j).1) y.1| ≤
            C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((5 : ℝ) / 2) *
              ‖f‖ := by
  intro hν ha H _
  have hrate : ((2 : ℕ) : ℝ) + 1 / 2 = (5 : ℝ) / 2 := by norm_num
  simpa only [hrate] using
    exists_matern_sobolev_interp_error_of_eq_mul_maternKernel (k := 2) hν
      (by norm_num : (0 : ℝ) < 3) hΩ hbdd isStrictlyPosDefKernel_maternM4
      maternM4_sub_eq_three_mul_maternKernel
      memHolderC2k_maternM4

end Papers.arxiv_2501_09381
