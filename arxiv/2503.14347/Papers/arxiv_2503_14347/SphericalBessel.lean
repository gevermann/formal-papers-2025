module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Sam Power, Yongxin Chen, "A New
   Proof of Sub-Gaussian Norm Concentration Inequality", arXiv:2503.14347,
   https://arxiv.org/abs/2503.14347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14347.SphericalEnergy
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spherical Moments and Modified Bessel Representation of $\phi_n(z)$

This module computes the odd and even coordinate moments on the Euclidean unit sphere
$\mathcal{S}^{n-1}$ by comparing Cartesian and polar Gaussian integrals, and deduces the closed-form
modified Bessel representation
$\phi_n(z) = \Gamma(n/2)(2/z)^{(n-2)/2} I_{(n-2)/2}(z)$ for $n \ge 2$ and $z > 0$.

## Main declarations

- `Papers.arxiv_2503_14347.integral_sphere_coord_pow_odd`: vanishing of odd spherical moments.
- `Papers.arxiv_2503_14347.integral_sphere_coord_pow_even`: closed-form even spherical moments
  $\mathbb{E}_{\ell \sim \mathcal{S}^{n-1}}[\ell_0^{2k}] =
  \frac{(2k)!}{4^k k!} \frac{\Gamma(n/2)}{\Gamma(n/2 + k)}$.
- `Papers.arxiv_2503_14347.sphericalEnergyRadial_eq_besselI`: modified Bessel formula
  $\phi_n(z) = \Gamma(n/2)(2/z)^{(n-2)/2} I_{(n-2)/2}(z)$ for $n \ge 2$ and $z > 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.14347`, Section 2):
- `\label{eq: def phi}`: `sphericalEnergyRadial_eq_besselI`.

## Formalization Notes

None.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2503_14347

public section

/-! ### 1. Odd and Even Spherical Coordinate Moments -/

section SphericalMoments

/-- Odd moments of a coordinate function on the unit sphere vanish by antipodal symmetry. -/
theorem integral_sphere_coord_pow_odd (n : ℕ) [NeZero n] (k : ℕ) :
    ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k + 1) ∂sphereUniformMeasure n = 0 := by
  have h1 : ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (((sphereIsometryEquiv (LinearIsometryEquiv.neg ℝ) ℓ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k + 1) ∂sphereUniformMeasure n =
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k + 1) ∂sphereUniformMeasure n :=
    integral_sphereIsometryEquiv n (LinearIsometryEquiv.neg ℝ)
      (fun ℓ ↦ ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k + 1))
  have h2 : ∀ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (((sphereIsometryEquiv (LinearIsometryEquiv.neg ℝ) ℓ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k + 1) =
      -(((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k + 1)) := fun ℓ ↦ by
    simp [sphereIsometryEquiv_apply_coe, Odd.neg_pow (⟨k, rfl⟩ : Odd (2 * k + 1))]
  simp_rw [h2, integral_neg] at h1
  linarith

private lemma integrable_pow_mul_exp_neg_half_sq (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-x ^ 2 / 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    (s := (m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.rpow_natCast]
  congr 1
  ring

private lemma integrableOn_Ioi_pow_mul_exp_neg_half_sq (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ m * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) :=
  (integrable_pow_mul_exp_neg_half_sq m).integrableOn

private lemma gauss_even_moment (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) * Real.exp (-x ^ 2 / 2) =
      ((2 * k).factorial : ℝ) / (2 ^ k * (k.factorial : ℝ)) * √(2 * Real.pi) := by
  induction k with
  | zero =>
    have hg : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = √(Real.pi / (1 / 2 : ℝ)) :=
      integral_gaussian (1 / 2 : ℝ)
    have h1 : (fun x : ℝ ↦ x ^ (2 * 0) * Real.exp (-x ^ 2 / 2)) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; simp [div_eq_inv_mul]
    rw [h1, hg]
    norm_num [div_eq_mul_inv, mul_comm]
  | succ k ih =>
    let f : ℝ → ℝ := fun x ↦ -x ^ (2 * k + 1) * Real.exp (-x ^ 2 / 2)
    let f' : ℝ → ℝ := fun x ↦
      x ^ (2 * (k + 1)) * Real.exp (-x ^ 2 / 2) -
        ((2 * k + 1 : ℕ) : ℝ) * (x ^ (2 * k) * Real.exp (-x ^ 2 / 2))
    have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -t ^ (2 * k + 1))
          (-(((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k))) x :=
        (hasDerivAt_pow (2 * k + 1) x).fun_neg
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
          (Real.exp (-x ^ 2 / 2) * (-x)) x := by
        have harg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
          convert (((hasDerivAt_pow 2 x).fun_neg).div_const 2) using 1
          ring
        exact harg.exp
      convert hd1.mul hd2 using 1
      dsimp only [f']
      have hpow : x ^ (2 * (k + 1)) = x ^ (2 * k + 1) * x := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      rw [hpow]
      push_cast
      ring
    have hf_int : Integrable f :=
      (integrable_pow_mul_exp_neg_half_sq (2 * k + 1)).fun_neg.congr
        (ae_of_all _ fun x ↦ by dsimp [f]; ring)
    have hf'_int : Integrable f' :=
      (integrable_pow_mul_exp_neg_half_sq (2 * (k + 1))).sub
        ((integrable_pow_mul_exp_neg_half_sq (2 * k)).const_mul _)
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'_int hf_int
    rw [integral_sub (integrable_pow_mul_exp_neg_half_sq (2 * (k + 1)))
      ((integrable_pow_mul_exp_neg_half_sq (2 * k)).const_mul _),
      integral_const_mul] at h0
    have hstep : ∫ x : ℝ, x ^ (2 * (k + 1)) * Real.exp (-x ^ 2 / 2) =
        ((2 * k + 1 : ℕ) : ℝ) * ∫ x : ℝ, x ^ (2 * k) * Real.exp (-x ^ 2 / 2) := by linarith
    rw [hstep, ih]
    have hfac1 : ((2 * (k + 1)).factorial : ℝ) =
        ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      have hnat : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      exact_mod_cast hnat
    have hfac2 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    rw [hfac1, hfac2, pow_succ]
    push_cast
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk_ne, hk1_ne]

private lemma radial_gauss_moment (n k : ℕ) [NeZero n] :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1 + 2 * k) * Real.exp (-r ^ 2 / 2) =
      2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / 2) := by
  have hn_pos_nat : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hGamma_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  induction k with
  | zero => simp [div_self hGamma_ne]
  | succ k ih =>
    let m : ℕ := n - 1 + 2 * k
    let f : ℝ → ℝ := fun r ↦ -r ^ (m + 1) * Real.exp (-r ^ 2 / 2)
    let f' : ℝ → ℝ := fun r ↦
      r ^ (m + 2) * Real.exp (-r ^ 2 / 2) -
        ((m + 1 : ℕ) : ℝ) * (r ^ m * Real.exp (-r ^ 2 / 2))
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' r) r := fun r _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -t ^ (m + 1))
          (-(((m + 1 : ℕ) : ℝ) * r ^ m)) r :=
        (hasDerivAt_pow (m + 1) r).fun_neg
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
          (Real.exp (-r ^ 2 / 2) * (-r)) r := by
        have harg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-r) r := by
          convert (((hasDerivAt_pow 2 r).fun_neg).div_const 2) using 1
          ring
        exact harg.exp
      convert hd1.mul hd2 using 1
      dsimp only [f']
      have hpow : r ^ (m + 2) = r ^ (m + 1) * r := by rw [pow_succ]
      rw [hpow]
      push_cast
      ring
    have hf'_int : IntegrableOn f' (Set.Ioi 0) :=
      (integrableOn_Ioi_pow_mul_exp_neg_half_sq (m + 2)).sub
        ((integrableOn_Ioi_pow_mul_exp_neg_half_sq m).const_mul _)
    have hlim : Tendsto f atTop (𝓝 0) := by
      have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp
        (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
      have hupper : Tendsto (fun r : ℝ ↦ (2 : ℝ) ^ (m + 1) *
          ((r * (1 / 2)) ^ (m + 1) * Real.exp (-(r * (1 / 2))))) atTop (𝓝 0) := by
        simpa using ht.const_mul ((2 : ℝ) ^ (m + 1))
      have hlower : Tendsto (fun r : ℝ ↦ -((2 : ℝ) ^ (m + 1) *
          ((r * (1 / 2)) ^ (m + 1) * Real.exp (-(r * (1 / 2)))))) atTop (𝓝 0) := by
        simpa using hupper.neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        dsimp only [f]
        have hr_pow : (2 : ℝ) ^ (m + 1) * (r * (1 / 2)) ^ (m + 1) = r ^ (m + 1) := by
          rw [← mul_pow]; ring
        have hexp_le : Real.exp (-r ^ 2 / 2) ≤ Real.exp (-(r * (1 / 2))) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hexp_le
          (pow_nonneg (zero_le_one.trans hr) (m + 1))
        calc -((2 : ℝ) ^ (m + 1) * ((r * (1 / 2)) ^ (m + 1) * Real.exp (-(r * (1 / 2)))))
          _ = -(r ^ (m + 1) * Real.exp (-(r * (1 / 2)))) := by rw [← mul_assoc, hr_pow]
          _ ≤ -(r ^ (m + 1) * Real.exp (-r ^ 2 / 2)) := neg_le_neg hmul
          _ = -r ^ (m + 1) * Real.exp (-r ^ 2 / 2) := by ring
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
        dsimp only [f]
        have hle0 : -r ^ (m + 1) * Real.exp (-r ^ 2 / 2) ≤ 0 := by
          have : 0 ≤ r ^ (m + 1) * Real.exp (-r ^ 2 / 2) :=
            mul_nonneg (pow_nonneg hr (m + 1)) (Real.exp_pos _).le
          linarith
        have hge0 : 0 ≤ (2 : ℝ) ^ (m + 1) *
            ((r * (1 / 2)) ^ (m + 1) * Real.exp (-(r * (1 / 2)))) := by positivity
        linarith
    have hf0 : f 0 = 0 := by
      dsimp only [f]
      rw [zero_pow (by omega : m + 1 ≠ 0)]
      simp
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int hlim
    rw [hf0, sub_zero] at hftc
    rw [integral_sub (integrableOn_Ioi_pow_mul_exp_neg_half_sq (m + 2))
      ((integrableOn_Ioi_pow_mul_exp_neg_half_sq m).const_mul _),
      integral_const_mul] at hftc
    have hstep : ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1 + 2 * (k + 1)) * Real.exp (-r ^ 2 / 2) =
        ((m + 1 : ℕ) : ℝ) * ∫ r in Set.Ioi (0 : ℝ), r ^ m * Real.exp (-r ^ 2 / 2) := by
      have hm2 : n - 1 + 2 * (k + 1) = m + 2 := by dsimp [m]; omega
      rw [hm2]
      linarith
    rw [hstep]
    dsimp only [m]
    rw [ih]
    have hGamma_step : Real.Gamma ((n : ℝ) / 2 + (k + 1 : ℕ)) =
        ((n : ℝ) / 2 + k) * Real.Gamma ((n : ℝ) / 2 + k) := by
      have heq : (n : ℝ) / 2 + (k + 1 : ℕ) = ((n : ℝ) / 2 + k) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one (by positivity)]
    have hm1_cast : ((n - 1 + 2 * k + 1 : ℕ) : ℝ) = 2 * ((n : ℝ) / 2 + k) := by
      have hnat : n - 1 + 2 * k + 1 = n + 2 * k := by omega
      rw [hnat]
      push_cast
      ring
    rw [hm1_cast, hGamma_step, pow_succ]
    ring

private lemma radial_gauss_moment_zero_pos (n : ℕ) :
    0 < ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / 2) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦
      mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le)
    (integrableOn_Ioi_pow_mul_exp_neg_half_sq (n - 1))]
  have hsub : Set.Ioi (0 : ℝ) ⊆
      Function.support (fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-r ^ 2 / 2)) ∩ Set.Ioi 0 := by
    intro r (hr : 0 < r)
    refine ⟨?_, hr⟩
    rw [Function.mem_support]
    positivity
  have hmeas : volume (Set.Ioi (0 : ℝ)) = ⊤ := Real.volume_Ioi
  exact lt_of_lt_of_le (by simp) (hmeas ▸ measure_mono hsub)

private lemma cartesian_gauss_moment (n k : ℕ) [NeZero n] :
    ∫ x : EuclideanSpace ℝ (Fin n),
        (x 0) ^ (2 * k) * Real.exp (-‖x‖ ^ 2 / 2) ∂volume =
      (∫ t : ℝ, t ^ (2 * k) * Real.exp (-t ^ 2 / 2)) *
        (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (n - 1) := by
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin n)
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toHomeomorph
  let g : Fin n → ℝ → ℝ := fun i t ↦
    if i = 0 then t ^ (2 * k) * Real.exp (-t ^ 2 / 2) else Real.exp (-t ^ 2 / 2)
  have h_eq : ∫ x : EuclideanSpace ℝ (Fin n), (x 0) ^ (2 * k) * Real.exp (-‖x‖ ^ 2 / 2) ∂volume =
      ∫ y : Fin n → ℝ, ∏ i : Fin n, g i (y i) ∂volume := by
    rw [← hmp.integral_comp e.measurableEmbedding]
    congr 1 with x
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    have hsplit : (∏ i : Fin n, g i (x i)) =
        g 0 (x 0) * ∏ i ∈ Finset.univ.erase 0, g i (x i) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)).symm
    have hexp_split : (∏ i : Fin n, Real.exp (-(x i ^ 2 / 2))) =
        Real.exp (-(x 0 ^ 2 / 2)) *
          ∏ i ∈ Finset.univ.erase 0, Real.exp (-(x i ^ 2 / 2)) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)).symm
    rw [hsplit, hexp_split]
    have herase : ∏ i ∈ Finset.univ.erase (0 : Fin n), g i (x i) =
        ∏ i ∈ Finset.univ.erase (0 : Fin n), Real.exp (-(x i ^ 2 / 2)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp [g, hi0, neg_div]
    rw [herase]
    simp only [g, ↓reduceIte, neg_div]
    ring
  rw [h_eq, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  have hprod_split : (∏ i : Fin n, ∫ t : ℝ, g i t) =
      (∫ t : ℝ, g 0 t) * ∏ i ∈ Finset.univ.erase 0, ∫ t : ℝ, g i t :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)).symm
  rw [hprod_split]
  have herase_int : ∏ i ∈ Finset.univ.erase (0 : Fin n), ∫ t : ℝ, g i t =
      (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (n - 1) := by
    have hconst : ∀ i ∈ Finset.univ.erase (0 : Fin n),
        ∫ t : ℝ, g i t = ∫ t : ℝ, Real.exp (-t ^ 2 / 2) := fun i hi ↦ by
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp [g, hi0]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin]
  rw [herase_int]
  simp [g]

private lemma integrable_cartesian_gauss (n k : ℕ) [NeZero n] :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (x 0) ^ (2 * k) * Real.exp (-‖x‖ ^ 2 / 2)) volume := by
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin n)
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toHomeomorph
  let g : Fin n → ℝ → ℝ := fun i t ↦
    if i = 0 then t ^ (2 * k) * Real.exp (-t ^ 2 / 2) else Real.exp (-t ^ 2 / 2)
  have hint_prod : Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, g i (y i)) volume := by
    refine Integrable.fintype_prod fun i ↦ ?_
    by_cases hi : i = 0
    · subst hi; simpa [g] using integrable_pow_mul_exp_neg_half_sq (2 * k)
    · simpa [g, hi] using integrable_pow_mul_exp_neg_half_sq 0
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (x 0) ^ (2 * k) * Real.exp (-‖x‖ ^ 2 / 2)) =
      (fun y : Fin n → ℝ ↦ ∏ i : Fin n, g i (y i)) ∘ (@WithLp.ofLp 2 (Fin n → ℝ)) := by
    ext x
    simp only [Function.comp_apply]
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    have hsplit : (∏ i : Fin n, g i (x i)) =
        g 0 (x 0) * ∏ i ∈ Finset.univ.erase 0, g i (x i) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)).symm
    have hexp_split : (∏ i : Fin n, Real.exp (-(x i ^ 2 / 2))) =
        Real.exp (-(x 0 ^ 2 / 2)) *
          ∏ i ∈ Finset.univ.erase 0, Real.exp (-(x i ^ 2 / 2)) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)).symm
    rw [hsplit, hexp_split]
    have herase : ∏ i ∈ Finset.univ.erase (0 : Fin n), g i (x i) =
        ∏ i ∈ Finset.univ.erase (0 : Fin n), Real.exp (-(x i ^ 2 / 2)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp [g, hi0, neg_div]
    rw [herase]
    simp only [g, ↓reduceIte, neg_div]
    ring
  rw [heq]
  exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_prod

private lemma polar_gauss_moment (n k : ℕ) [NeZero n] :
    ∫ x : EuclideanSpace ℝ (Fin n),
        (x 0) ^ (2 * k) * Real.exp (-‖x‖ ^ 2 / 2) ∂volume =
      (∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
        (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1 + 2 * k) * Real.exp (-r ^ 2 / 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F : E → ℝ := fun x ↦ (x 0) ^ (2 * k) * Real.exp (-‖x‖ ^ 2 / 2)
  have h1 : ∫ x : E, F x ∂volume = ∫ x in ({0} : Set E)ᶜ, F x ∂volume := by
    have hsplit := integral_add_compl (measurableSet_singleton (0 : E))
      (integrable_cartesian_gauss n k)
    have hzero : ∫ x in ({0} : Set E), F x ∂volume = 0 := by
      rw [setIntegral_congr_set (ae_eq_empty.mpr (measure_singleton (0 : E))), setIntegral_empty]
    rw [hzero, zero_add] at hsplit
    exact hsplit.symm
  have h2 : ∫ x in ({0}ᶜ : Set E), F x ∂volume =
      ∫ x : ({0}ᶜ : Set E), F x.1 ∂(volume.comap Subtype.val) :=
    (integral_subtype_comap (measurableSet_singleton (0 : E)).compl F).symm
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)
  have h3 : ∫ x : ({0}ᶜ : Set E), F x.1 ∂(volume.comap Subtype.val) =
      ∫ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ),
        F ((homeomorphUnitSphereProd E).symm p).1
          ∂((volume : Measure E).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _)]
    congr 1 with x
    simp
  rw [h1, h2, h3, finrank_euclideanSpace_fin]
  have hprod_fn : (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦
      F ((homeomorphUnitSphereProd E).symm p).1) =
      fun p ↦ ((p.1 : E) 0) ^ (2 * k) *
        ((p.2 : ℝ) ^ (2 * k) * Real.exp (-(p.2 : ℝ) ^ 2 / 2)) := by
    ext ⟨ℓ, r⟩
    have hval : ((homeomorphUnitSphereProd E).symm (ℓ, r)).1 = (r : ℝ) • (ℓ : E) := rfl
    have hnorm : ‖(r : ℝ) • (ℓ : E)‖ = (r : ℝ) := by
      have hℓ1 : ‖(ℓ : E)‖ = 1 := by simp
      rw [norm_smul, Real.norm_of_nonneg r.2.out.le, hℓ1, mul_one]
    dsimp only [F]
    rw [hval, hnorm, PiLp.smul_apply, smul_eq_mul, mul_pow]
    ring
  have hint_prod : Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦
      ((p.1 : E) 0) ^ (2 * k) * ((p.2 : ℝ) ^ (2 * k) * Real.exp (-(p.2 : ℝ) ^ 2 / 2)))
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hprod_fn]
    have hcomp_int : Integrable (fun x : ({0}ᶜ : Set E) ↦ F x.1) (volume.comap Subtype.val) :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).mp
        (integrable_cartesian_gauss n k).integrableOn
    have h12 : Integrable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) ↦
        F ((homeomorphUnitSphereProd E).symm p).1)
        ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      refine (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp ?_
      refine hcomp_int.congr (ae_of_all _ fun x ↦ ?_)
      simp only [Function.comp_apply, homeomorphUnitSphereProd_symm_apply_coe,
        homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
      rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2)]
    rw [finrank_euclideanSpace_fin] at h12
    exact h12
  rw [hprod_fn, integral_prod _ hint_prod]
  simp only [integral_const_mul, integral_mul_const]
  congr 1
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul]
  · rw [integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ ↦ (ENNReal.ofReal (r ^ (n - 1))).toReal •
        (r ^ (2 * k) * Real.exp (-r ^ 2 / 2)))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_nonneg : 0 ≤ r := (Set.mem_Ioi.mp hr).le
    rw [ENNReal.toReal_ofReal (pow_nonneg hr_nonneg _), smul_eq_mul, ← mul_assoc, ← pow_add]
  · exact (measurable_subtype_coe.pow_const _).ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

/-- Closed-form even spherical moments:
$\mathbb{E}_{\ell \sim \mathcal{S}^{n-1}}[\ell_0^{2k}] =
\frac{(2k)!}{4^k k!} \frac{\Gamma(n/2)}{\Gamma(n/2 + k)}$ for all $n \ge 1$ and
$k \in \mathbb{N}$. -/
theorem integral_sphere_coord_pow_even (n : ℕ) [NeZero n] (k : ℕ) :
    ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k) ∂sphereUniformMeasure n =
      ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ)) *
        (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + k)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hcart_k := cartesian_gauss_moment n k
  have hcart_0 := cartesian_gauss_moment n 0
  have hpol_k := polar_gauss_moment n k
  have hpol_0 := polar_gauss_moment n 0
  have hG0 : ∫ t : ℝ, Real.exp (-t ^ 2 / 2) = √(2 * Real.pi) := by
    simpa using gauss_even_moment 0
  have hGk := gauss_even_moment k
  have hR_k := radial_gauss_moment n k
  have hR0_pos := radial_gauss_moment_zero_pos n
  have htoSphere_pos :
      0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    have hball : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one),
        measure_ball_lt_top⟩
    positivity
  have h_unnorm_0 :
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / 2)) =
      (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ n := by
    have h0_eq : ∫ x : EuclideanSpace ℝ (Fin n),
        (x 0) ^ (2 * 0) * Real.exp (-‖x‖ ^ 2 / 2) ∂volume =
        (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ n := by
      rw [hcart_0]
      simp only [Nat.mul_zero, pow_zero, one_mul]
      have hn1 : 1 + (n - 1) = n := Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
      calc (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) * (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (n - 1)
        _ = (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ 1 * (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (n - 1) := by
          rw [pow_one]
        _ = (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (1 + (n - 1)) := (pow_add _ 1 (n - 1)).symm
        _ = (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ n := by rw [hn1]
    have hpol0_simp : ∫ x : EuclideanSpace ℝ (Fin n),
        (x 0) ^ (2 * 0) * Real.exp (-‖x‖ ^ 2 / 2) ∂volume =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
          (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / 2)) := by
      rw [hpol_0]
      simp [Measure.real]
    linarith
  have hnorm_rel :
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k) ∂sphereUniformMeasure n =
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ)⁻¹ *
          ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    rw [sphereUniformMeasure_def, integral_smul_measure]
    simp [Measure.real, ENNReal.toReal_inv]
  have heq_both :
      (∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
        (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1 + 2 * k) * Real.exp (-r ^ 2 / 2)) =
      (∫ t : ℝ, t ^ (2 * k) * Real.exp (-t ^ 2 / 2)) *
        (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (n - 1) := hpol_k.symm.trans hcart_k
  rw [hR_k, hGk] at heq_both
  have hGn_split : (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ n =
      √(2 * Real.pi) * (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (n - 1) := by
    have hn1 : 1 + (n - 1) = n := Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
    calc (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ n
      _ = (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (1 + (n - 1)) := by rw [hn1]
      _ = (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) * (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (n - 1) := by
        rw [pow_add, pow_one]
      _ = √(2 * Real.pi) * (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (n - 1) := by rw [hG0]
  rw [hnorm_rel]
  have hGamma_nk_ne : Real.Gamma ((n : ℝ) / 2 + k) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGamma_n_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk_fac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h4k_eq : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have hcancel_target :
      (∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
        (2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2)) *
          ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / 2)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        (((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ)) *
          (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + k))) *
        (2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2)) *
          ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / 2)) := by
    rw [heq_both]
    calc ((2 * k).factorial : ℝ) / (2 ^ k * (k.factorial : ℝ)) * √(2 * Real.pi) *
          (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (n - 1)
      _ = ((2 * k).factorial : ℝ) / (2 ^ k * (k.factorial : ℝ)) *
            (√(2 * Real.pi) * (∫ t : ℝ, Real.exp (-t ^ 2 / 2)) ^ (n - 1)) := by ring
      _ = ((2 * k).factorial : ℝ) / (2 ^ k * (k.factorial : ℝ)) *
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
              ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / 2)) := by
        rw [← hGn_split, ← h_unnorm_0]
      _ = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
            (((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ)) *
              (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + k))) *
            (2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2)) *
              ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / 2)) := by
        rw [h4k_eq]
        field_simp [hGamma_nk_ne, hGamma_n_ne, hk_fac_ne]
  have hfactor_ne : 2 ^ k * (Real.Gamma ((n : ℝ) / 2 + k) / Real.Gamma ((n : ℝ) / 2)) *
      (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-r ^ 2 / 2)) ≠ 0 := by
    positivity
  have h_unnorm_eq := mul_right_cancel₀ hfactor_ne hcancel_target
  rw [h_unnorm_eq, ← mul_assoc, inv_mul_cancel₀ htoSphere_pos.ne', one_mul]

/-- Closed-form modified Bessel representation for $n \ge 2$ and $z > 0$:
$\phi_n(z) = \Gamma(n/2)(2/z)^{(n-2)/2} I_{(n-2)/2}(z)$. -/
theorem sphericalEnergyRadial_eq_besselI {n : ℕ} [NeZero n] (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    sphericalEnergyRadial n z =
      Real.Gamma ((n : ℝ) / 2) * (2 / z) ^ (((n : ℝ) - 2) / 2) *
        Real.besselI (((n : ℝ) - 2) / 2) z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have _ := hn
  have h_inner : ∀ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      inner ℝ (ℓ : EuclideanSpace ℝ (Fin n))
        (z • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) =
      z * (ℓ : EuclideanSpace ℝ (Fin n)) 0 := fun ℓ ↦ by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp
  have h_exp_series : ∀ x : ℝ,
      HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := fun x ↦ by
    have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x
    rw [Real.exp_eq_exp_ℝ]
    refine hs.congr_fun fun m ↦ ?_
    rw [NormedSpace.expSeries_apply_eq_div]
  have h_sum_term : ∀ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      HasSum (fun m : ℕ ↦ (z ^ m / (m.factorial : ℝ)) *
        ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ m)
        (Real.exp (z * (ℓ : EuclideanSpace ℝ (Fin n)) 0)) := fun ℓ ↦ by
    refine (h_exp_series (z * (ℓ : EuclideanSpace ℝ (Fin n)) 0)).congr_fun fun m ↦ ?_
    rw [mul_pow, div_mul_eq_mul_div]
  have h_int_series : HasSum
      (fun m : ℕ ↦ (z ^ m / (m.factorial : ℝ)) *
        ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ m ∂sphereUniformMeasure n)
      (sphericalEnergyRadial n z) := by
    rw [sphericalEnergyRadial_def, sphericalEnergy_def]
    simp_rw [h_inner]
    have hdom := hasSum_integral_of_dominated_convergence
      (μ := sphereUniformMeasure n)
      (F := fun (m : ℕ) (ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        (z ^ m / (m.factorial : ℝ)) * ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ m)
      (bound := fun (m : ℕ) (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        |z| ^ m / (m.factorial : ℝ))
      (f := fun ℓ ↦ Real.exp (z * (ℓ : EuclideanSpace ℝ (Fin n)) 0))
      (fun m ↦ by fun_prop)
      (fun m ↦ Filter.Eventually.of_forall fun ℓ ↦ by
        have hℓ0 : |(ℓ : EuclideanSpace ℝ (Fin n)) 0| ≤ 1 := by
          have hℓ1 : ‖(ℓ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
          calc |(ℓ : EuclideanSpace ℝ (Fin n)) 0|
            _ ≤ ‖(ℓ : EuclideanSpace ℝ (Fin n))‖ :=
                PiLp.norm_apply_le (ℓ : EuclideanSpace ℝ (Fin n)) (0 : Fin n)
            _ = 1 := hℓ1
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_pow]
        have hpow_le : |(ℓ : EuclideanSpace ℝ (Fin n)) 0| ^ m ≤ 1 :=
          pow_le_one₀ (abs_nonneg _) hℓ0
        exact mul_le_of_le_one_right (by positivity) hpow_le)
      (Filter.Eventually.of_forall fun _ ↦ (h_exp_series |z|).summable)
      (integrable_const _)
      (Filter.Eventually.of_forall h_sum_term)
    refine hdom.congr_fun fun m ↦ ?_
    rw [integral_const_mul]
  have heven_sum : Summable (fun k : ℕ ↦ (z ^ (2 * k) / ((2 * k).factorial : ℝ)) *
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k) ∂sphereUniformMeasure n) :=
    h_int_series.summable.comp_injective (fun a b h ↦ by omega)
  have hodd_sum : Summable (fun k : ℕ ↦ (z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k + 1) ∂sphereUniformMeasure n) :=
    h_int_series.summable.comp_injective (fun a b h ↦ by omega)
  have h_even_odd := HasSum.even_add_odd
    (f := fun m : ℕ ↦ (z ^ m / (m.factorial : ℝ)) *
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ m ∂sphereUniformMeasure n)
    heven_sum.hasSum hodd_sum.hasSum
  have h_sum_eq : ∑' k : ℕ, (z ^ (2 * k) / ((2 * k).factorial : ℝ)) *
      ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k) ∂sphereUniformMeasure n =
      sphericalEnergyRadial n z := by
    have h_odd_zero : ∑' k : ℕ, (z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
        ∫ ℓ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((ℓ : EuclideanSpace ℝ (Fin n)) 0) ^ (2 * k + 1) ∂sphereUniformMeasure n = 0 := by
      simp_rw [integral_sphere_coord_pow_odd, mul_zero, tsum_zero]
    rw [h_odd_zero, add_zero] at h_even_odd
    exact h_even_odd.unique h_int_series
  have h_even_hasSum : HasSum
      (fun k : ℕ ↦ Real.Gamma ((n : ℝ) / 2) * (2 / z) ^ (((n : ℝ) - 2) / 2) *
        ((z / 2) ^ (2 * (k : ℝ) + ((n : ℝ) - 2) / 2) /
          ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ((n : ℝ) - 2) / 2 + 1))))
      (sphericalEnergyRadial n z) := by
    rw [← h_sum_eq]
    refine heven_sum.hasSum.congr_fun fun k ↦ ?_
    rw [integral_sphere_coord_pow_even]
    have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    have hk_fac_ne : (k.factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hGam_ne : Real.Gamma ((n : ℝ) / 2 + k) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have harg_eq : (k : ℝ) + ((n : ℝ) - 2) / 2 + 1 = (n : ℝ) / 2 + k := by ring
    rw [harg_eq]
    have hz2_pos : 0 < z / 2 := by positivity
    have hpow_z : (2 / z) ^ (((n : ℝ) - 2) / 2) *
        (z / 2) ^ (2 * (k : ℝ) + ((n : ℝ) - 2) / 2) = (z / 2) ^ (2 * k) := by
      have h2z : 2 / z = (z / 2)⁻¹ := by field_simp [hz.ne']
      rw [h2z, Real.inv_rpow hz2_pos.le, ← Real.rpow_neg hz2_pos.le,
        ← Real.rpow_add hz2_pos]
      have hexp : -(((n : ℝ) - 2) / 2) + (2 * (k : ℝ) + ((n : ℝ) - 2) / 2) =
          ((2 * k : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hz_split : z ^ (2 * k) / 4 ^ k = (z / 2) ^ (2 * k) := by
      have h4 : (4 : ℝ) ^ k = 2 ^ (2 * k) := by
        rw [pow_mul]; norm_num
      rw [h4, ← div_pow]
    calc Real.Gamma ((n : ℝ) / 2) * (2 / z) ^ (((n : ℝ) - 2) / 2) *
          ((z / 2) ^ (2 * (k : ℝ) + ((n : ℝ) - 2) / 2) /
            ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)))
      _ = Real.Gamma ((n : ℝ) / 2) *
            ((2 / z) ^ (((n : ℝ) - 2) / 2) * (z / 2) ^ (2 * (k : ℝ) + ((n : ℝ) - 2) / 2)) /
            ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) := by ring
      _ = Real.Gamma ((n : ℝ) / 2) * (z / 2) ^ (2 * k) /
            ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) := by rw [hpow_z]
      _ = z ^ (2 * k) / ((2 * k).factorial : ℝ) *
            (((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ)) *
              (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + k))) := by
        rw [← hz_split]
        field_simp [hfac_ne, hk_fac_ne, hGam_ne]
  have hbessel := (Real.hasSum_besselI (((n : ℝ) - 2) / 2) z).mul_left
    (Real.Gamma ((n : ℝ) / 2) * (2 / z) ^ (((n : ℝ) - 2) / 2))
  exact h_even_hasSum.unique hbessel

end SphericalMoments

end

end Papers.arxiv_2503_14347
