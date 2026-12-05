module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Volkov, Oleksandr Volkov, Nataliia
   Voinalovych, "Mixed exponential statistical structures and their approximation operators",
   arXiv:2512.07870, https://arxiv.org/abs/2512.07870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_07870.ExamplesH

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Quadratic Examples of Statistical Structures H, Part II (`arXiv:2512.07870`, Lemma 3)

Provides the remaining three quadratic families of Lemma 3 (`matstud__6_.tex:295-321`) and the
complete existence theorem `exists_structureH_quadratic`:
- Structure `(1, 0, 0)`: inverse-Gamma densities on `(0, ∞)` (`invGammaStructureH`),
- Structure `(0, 0, 1)`: Gaussian densities on `ℝ` (`gaussianStructureH`),
- Structure `(1, 0, 1)`: exponential-arctangent Student-type densities on `ℝ`
  (`arctanCauchyStructureH`).
-/

namespace Papers.arxiv_2512_07870

open scoped Topology Interval

public section

private noncomputable def arctanCosIntegral (p k : ℕ) : ℝ :=
  ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.exp ((k : ℝ) * θ) * Real.cos θ ^ p

private lemma arctanCosIntegral_pos (p k : ℕ) : 0 < arctanCosIntegral p k :=
  intervalIntegral.integral_pos (by linarith [Real.pi_pos]) (Continuous.continuousOn (by fun_prop))
    (fun θ hθ ↦ mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩) p))
    ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩

private lemma integral_exp_mul_arctan_mul_inv_sqrt_pow (n k : ℕ) (hn : 3 ≤ n) :
    ∫ t : ℝ, Real.exp ((k : ℝ) * Real.arctan t) * ((Real.sqrt (1 + t ^ 2)) ^ n)⁻¹ =
      arctanCosIntegral (n - 2) k := by
  let s : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have himg : Real.tan '' s = Set.univ := by
    ext t; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨Real.arctan t,
      ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩, Real.tan_arctan t⟩⟩
  have hderiv : ∀ θ ∈ s, HasDerivAt Real.tan (Real.cos θ ^ 2)⁻¹ θ := fun θ hθ ↦ by
    simpa [one_div] using Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hmono : MonotoneOn Real.tan s := monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun θ hθ ↦ (hderiv θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ (hderiv θ (interior_subset hθ)).differentiableAt.differentiableWithinAt)
    (fun θ hθ ↦ by rw [(hderiv θ (interior_subset hθ)).deriv]; positivity)
  rw [← MeasureTheory.setIntegral_univ, ← himg,
    MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
      (fun θ hθ ↦ (hderiv θ hθ).hasDerivWithinAt) hmono]
  have hcongr : (∫ θ in s, (Real.cos θ ^ 2)⁻¹ • (Real.exp ((k : ℝ) * Real.arctan (Real.tan θ)) *
      ((Real.sqrt (1 + Real.tan θ ^ 2)) ^ n)⁻¹)) =
      ∫ θ in s, Real.exp ((k : ℝ) * θ) * Real.cos θ ^ (n - 2) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    rw [Real.arctan_tan hθ.1 hθ.2, smul_eq_mul]
    have h1tan : Real.sqrt (1 + Real.tan θ ^ 2) = (Real.cos θ)⁻¹ := by
      have hsq : 1 + Real.tan θ ^ 2 = ((Real.cos θ)⁻¹) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne'),
          Real.cos_sq_add_sin_sq, one_div, inv_pow]
      rw [hsq, Real.sqrt_sq (inv_nonneg.mpr hcos_pos.le)]
    rw [h1tan, inv_pow, inv_inv]; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel, pow_add]; field_simp [hcos_pos.ne']
  rw [hcongr, arctanCosIntegral, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma invGamma_kernel_integrableOn {k p : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t ^ p)⁻¹ * Real.exp (-(k : ℝ) / t)) (Set.Ioi 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← inv_image_Ioi, MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    measurableSet_Ioi (fun x hx ↦ (hasDerivAt_inv hx.ne').hasDerivWithinAt)
    (fun _ hx _ _ hxy ↦ inv_anti₀ hx hxy)]
  have hle : (1 : ℝ) ≤ (p - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
  have h1 : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ x ^ (((p - 1 : ℕ) : ℝ) - 1) * Real.exp (-(k : ℝ) * x ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) zero_lt_one hk_pos
  refine h1.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  obtain ⟨d, rfl⟩ : ∃ d, p = d + 2 := ⟨p - 2, by omega⟩
  have hsub : (((d + 2 - 1 : ℕ) : ℝ) - 1) = (d : ℝ) := by
    rw [show d + 2 - 1 = d + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
  dsimp only; rw [hsub, Real.rpow_natCast, Real.rpow_one, smul_eq_mul, neg_neg,
    inv_pow, inv_inv, div_inv_eq_mul, pow_add]; field_simp [hx.ne']

private lemma integrableOn_invGamma_poly {k p : ℕ} (hk : 1 ≤ k) (P : Polynomial ℝ)
    (hP : P.natDegree + 2 ≤ p) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ P.eval t * ((t ^ p)⁻¹ * Real.exp (-(k : ℝ) / t)))
      (Set.Ioi 0) := by
  refine integrableOn_poly_mul_of_le_Ioi P
    (by fun_prop (disch := intro t (ht : 0 < t); positivity))
    (fun _ ht ↦ by rw [abs_of_pos (by positivity)]) fun i hi ↦ ?_
  refine (invGamma_kernel_integrableOn hk (by omega : 2 ≤ p - i)).congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  obtain ⟨d, hd⟩ : ∃ d, p = i + d := ⟨p - i, by omega⟩
  dsimp only; simp only [hd, Nat.add_sub_cancel_left, pow_add, mul_inv]; field_simp [ht.ne']

private lemma integrable_gaussian_poly {n k : ℕ} (hn : 1 ≤ n) (P : Polynomial ℝ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ P.eval t * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
      Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine integrable_poly_mul_of_le_univ P (by fun_prop)
    (fun _ ↦ by rw [abs_of_nonneg (by positivity)]) fun i _ ↦ ?_
  have hb : MeasureTheory.Integrable (fun u : ℝ ↦ Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
      ((2 : ℝ) ^ i * (u ^ (2 * i) + 1 + |(k : ℝ) / (n : ℝ)| ^ i) *
        Real.exp (-((n : ℝ) / 2) * u ^ 2))) := by
    have hi_gt : (-1 : ℝ) < ((2 * i : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ (2 * i : ℕ) := Nat.cast_nonneg _; linarith
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < (n : ℝ) / 2)
      hi_gt).const_mul (Real.sqrt ((n : ℝ) / (2 * Real.pi)) * (2 : ℝ) ^ i)
    have h2 := (integrable_rpow_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < (n : ℝ) / 2)
      (by norm_num : (-1 : ℝ) < 0)).const_mul
      (Real.sqrt ((n : ℝ) / (2 * Real.pi)) * ((2 : ℝ) ^ i * (1 + |(k : ℝ) / (n : ℝ)| ^ i)))
    refine (h1.add h2).congr (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Pi.add_apply, Real.rpow_natCast, Real.rpow_zero]; ring
  refine (hb.comp_sub_right ((k : ℝ) / (n : ℝ))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set u := t - (k : ℝ) / (n : ℝ)
  have hu2 : 0 ≤ u ^ (2 * i) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) i
  have hu_pow : |u| ^ i ≤ u ^ (2 * i) + 1 := by
    rcases le_or_gt |u| 1 with hu1 | hu1
    · exact (pow_le_one₀ (abs_nonneg _) hu1).trans (by linarith)
    · calc |u| ^ i ≤ |u| ^ (2 * i) := pow_le_pow_right₀ hu1.le (by omega)
        _ = u ^ (2 * i) := by rw [pow_mul, sq_abs, ← pow_mul]
        _ ≤ u ^ (2 * i) + 1 := by linarith
  have hle : |t| ≤ |u| + |(k : ℝ) / (n : ℝ)| := by
    simpa [u] using abs_add_le u ((k : ℝ) / (n : ℝ))
  have htri : |t| ^ i ≤ (2 : ℝ) ^ i * (u ^ (2 * i) + 1 + |(k : ℝ) / (n : ℝ)| ^ i) := by
    rcases le_or_gt |u| |(k : ℝ) / (n : ℝ)| with h | h
    · calc |t| ^ i ≤ (2 * |(k : ℝ) / (n : ℝ)|) ^ i :=
            pow_le_pow_left₀ (abs_nonneg _) (by linarith) i
        _ = (2 : ℝ) ^ i * |(k : ℝ) / (n : ℝ)| ^ i := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ i * (u ^ (2 * i) + 1 + |(k : ℝ) / (n : ℝ)| ^ i) := by
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ i * (u ^ (2 * i) + 1) by positivity]
    · calc |t| ^ i ≤ (2 * |u|) ^ i := pow_le_pow_left₀ (abs_nonneg _) (by linarith) i
        _ = (2 : ℝ) ^ i * |u| ^ i := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ i * (u ^ (2 * i) + 1) := mul_le_mul_of_nonneg_left hu_pow (by positivity)
        _ ≤ (2 : ℝ) ^ i * (u ^ (2 * i) + 1 + |(k : ℝ) / (n : ℝ)| ^ i) := by
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ i * |(k : ℝ) / (n : ℝ)| ^ i by positivity]
  exact (mul_le_mul_of_nonneg_right htri (by positivity)).trans_eq (by ring)

private lemma integrable_arctan_poly {n k : ℕ} (P : Polynomial ℝ) (hP : P.natDegree + 1 < n) :
    MeasureTheory.Integrable (fun t : ℝ ↦ P.eval t * ((arctanCosIntegral (n - 2) k)⁻¹ *
      Real.exp ((k : ℝ) * Real.arctan t) * ((Real.sqrt (1 + t ^ 2)) ^ n)⁻¹)) := by
  have hc_nn : 0 ≤ (arctanCosIntegral (n - 2) k)⁻¹ :=
    inv_nonneg.mpr (arctanCosIntegral_pos _ _).le
  refine integrable_poly_mul_of_le_univ P (by fun_prop (disch := intro t; positivity))
    (fun t ↦ by rw [abs_of_nonneg (by positivity)]) fun i hi ↦ ?_
  have hgt : (Module.finrank ℝ ℝ : ℝ) < ((n - i : ℕ) : ℝ) := by
    simp only [Module.finrank_self, Nat.cast_one]; exact_mod_cast (show 1 < n - i by omega)
  refine ((integrable_rpow_neg_one_add_norm_sq hgt).const_mul
    ((arctanCosIntegral (n - 2) k)⁻¹ * Real.exp ((k : ℝ) * (Real.pi / 2)))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop (disch := intro t; positivity)))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have harc : Real.exp ((k : ℝ) * Real.arctan t) ≤ Real.exp ((k : ℝ) * (Real.pi / 2)) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two t).le (by positivity))
  have habs_le : |t| ≤ Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  obtain ⟨d, rfl⟩ : ∃ d, n = i + d := ⟨n - i, by omega⟩
  have hrpow : ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹ = (1 + ‖t‖ ^ 2) ^ (-((i + d - i : ℕ) : ℝ) / 2) := by
    rw [Nat.add_sub_cancel_left, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]; ring_nf
  rw [← hrpow, pow_add, mul_inv]
  have hpow_le : |t| ^ i * (((Real.sqrt (1 + t ^ 2)) ^ i)⁻¹ * ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹) ≤
      ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹ := by
    calc |t| ^ i * (((Real.sqrt (1 + t ^ 2)) ^ i)⁻¹ * ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹) ≤
          (Real.sqrt (1 + t ^ 2)) ^ i *
            (((Real.sqrt (1 + t ^ 2)) ^ i)⁻¹ * ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs_le i) (by positivity)
      _ = ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Real.sqrt_pos.mpr hpos).ne'), one_mul]
  have h1_nn : 0 ≤ (arctanCosIntegral (i + d - 2) k)⁻¹ * Real.exp ((k : ℝ) * (Real.pi / 2)) :=
    by positivity
  have h2_nn : 0 ≤ |t| ^ i *
      (((Real.sqrt (1 + t ^ 2)) ^ i)⁻¹ * ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹) := by positivity
  calc |t| ^ i * ((arctanCosIntegral (i + d - 2) k)⁻¹ * Real.exp ((k : ℝ) * Real.arctan t) *
          (((Real.sqrt (1 + t ^ 2)) ^ i)⁻¹ * ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹)) =
        ((arctanCosIntegral (i + d - 2) k)⁻¹ * Real.exp ((k : ℝ) * Real.arctan t)) *
          (|t| ^ i * (((Real.sqrt (1 + t ^ 2)) ^ i)⁻¹ * ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹)) := by
          ring
    _ ≤ ((arctanCosIntegral (i + d - 2) k)⁻¹ * Real.exp ((k : ℝ) * (Real.pi / 2))) *
          ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left harc hc_nn) hpow_le h2_nn h1_nn

/-! ### Lemma 3, Structures 4–6 (`matstud__6_.tex:295-321`) -/

/-- Structure `(1, 0, 0)` (`arXiv:2512.07870`, Lemma 3): inverse-Gamma densities on `(0, ∞)`. -/
noncomputable def invGammaStructureH : StatisticalStructureH :=
  mkStructureHIoi 4 (fun _ k ↦ 1 ≤ k) (fun n m ↦ m + 2 ≤ n)
    (fun n k t ↦ ((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹ *
      Real.exp (-(k : ℝ) / t))
    (fun n k t ↦ ((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) *
      ((k : ℝ) * (t ^ (n + 2))⁻¹ - (n : ℝ) * (t ^ (n + 1))⁻¹) * Real.exp (-(k : ℝ) / t))
    (fun t ↦ t ^ 2) (fun _ ↦ sq_nonneg _) (fun _ ht ↦ by positivity)
    (by
      intro n k hn hk; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      simp_rw [mul_assoc]; rw [MeasureTheory.integral_const_mul, ← inv_image_Ioi,
        MeasureTheory.integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi
          (fun x hx ↦ (hasDerivAt_inv hx.ne').hasDerivWithinAt)
          (fun _ hx _ _ hxy ↦ inv_anti₀ hx hxy)]
      have hcongr : (∫ x in Set.Ioi (0 : ℝ), (- -(x ^ 2)⁻¹) •
            (((x⁻¹) ^ n)⁻¹ * Real.exp (-(k : ℝ) / x⁻¹))) =
          ∫ x in Set.Ioi (0 : ℝ), x ^ (((n - 1 : ℕ) : ℝ) - 1) * Real.exp (-((k : ℝ) * x)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
        have hsub : (((d + 2 - 1 : ℕ) : ℝ) - 1) = (d : ℝ) := by
          rw [show d + 2 - 1 = d + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
        rw [hsub, Real.rpow_natCast, smul_eq_mul, neg_neg, inv_pow, inv_inv,
          div_inv_eq_mul, pow_add]; field_simp [hx.ne']
      have h_int := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((n - 1 : ℕ) : ℝ)) (r := (k : ℝ))
        (Nat.cast_pos.mpr (by omega)) hk_pos
      have hgam : Real.Gamma (((n - 1 : ℕ) : ℝ)) = (((n - 2).factorial : ℕ) : ℝ) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        simp [Real.Gamma_nat_eq_factorial]
      rw [hcongr, h_int, hgam, one_div, Real.inv_rpow hk_pos.le,
        ← Real.rpow_natCast (k : ℝ) (n - 1), ← Real.rpow_neg hk_pos.le,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hnf : (((n - 2).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      calc ((k : ℝ) ^ ((n : ℝ) - 1) / (((n - 2).factorial : ℕ) : ℝ)) *
              ((k : ℝ) ^ (-((n : ℝ) - 1)) * (((n - 2).factorial : ℕ) : ℝ)) =
            ((((n - 2).factorial : ℕ) : ℝ) / (((n - 2).factorial : ℕ) : ℝ)) *
              ((k : ℝ) ^ ((n : ℝ) - 1) * (k : ℝ) ^ (-((n : ℝ) - 1))) := by ring
        _ = 1 := by
            rw [div_self hnf, ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one])
    (by
      intro n k t _ ht
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s ^ n)⁻¹)
          (-(((n : ℝ) * t ^ (n - 1)) / (t ^ n) ^ 2)) t := by
        convert ((hasDerivAt_pow n t).inv (pow_ne_zero _ ht.ne')) using 1; ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(k : ℝ) / s))
          (Real.exp (-(k : ℝ) / t) * ((k : ℝ) / t ^ 2)) t := by
        convert (((hasDerivAt_inv ht.ne').const_mul (-(k : ℝ))).exp) using 1
        · ext s; simp [div_eq_mul_inv]
        · rw [div_eq_mul_inv]; ring
      convert ((hd1.mul hd2).const_mul ((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ))) using 1
      · ext s; simp only [Pi.mul_apply]; ring
      · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel, pow_succ t m, pow_succ t (m + 1)]; field_simp [ht.ne']; ring)
    (by
      intro n k t _ ht
      calc t ^ 2 * (((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * ((k : ℝ) * (t ^ (n + 2))⁻¹ -
              (n : ℝ) * (t ^ (n + 1))⁻¹) * Real.exp (-(k : ℝ) / t)) =
          ((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * ((k : ℝ) * (t ^ 2 * (t ^ (n + 2))⁻¹) -
            (n : ℝ) * (t ^ 2 * (t ^ (n + 1))⁻¹)) * Real.exp (-(k : ℝ) / t) := by ring
        _ = ((k : ℝ) - (n : ℝ) * t) * (((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) *
              (t ^ n)⁻¹ * Real.exp (-(k : ℝ) / t)) := by
            rw [pow_succ t (n + 1), pow_succ t n]; field_simp [ht.ne'])
    (fun hn ↦ by omega) (fun hle h ↦ by omega)
    (fun {n k m} _ hk hm ↦ by
      have hdegm : (Polynomial.X ^ m : Polynomial ℝ).natDegree + 2 ≤ n := by
        have := Polynomial.natDegree_X_pow_le (R := ℝ) (n := m); omega
      exact MeasureTheory.IntegrableOn.congr_fun
        ((integrableOn_invGamma_poly (p := n) hk (Polynomial.X ^ m) hdegm).const_mul
          ((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)))
        (fun t _ ↦ by simp only [Polynomial.eval_pow, Polynomial.eval_X]; ring) measurableSet_Ioi)
    (by
      intro n k _ hk Hpoly Q hcov hdeg
      let C := (k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)
      have hHq : Hpoly = Polynomial.X ^ 2 :=
        Polynomial.eq_of_infinite_eval_eq Hpoly _
          ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ by simp [← hcov t ht])
      have hdeg2 : (Hpoly * Q).natDegree ≤ Q.natDegree + 2 :=
        Polynomial.natDegree_mul_le.trans (by rw [hHq]; simp; omega)
      have h1 := integrableOn_invGamma_poly (p := n + 2) hk (Hpoly * Q) (by omega)
      have h2 := integrableOn_invGamma_poly (p := n + 1) hk (Hpoly * Q) (by omega)
      refine MeasureTheory.IntegrableOn.congr_fun
        ((h1.const_mul (C * (k : ℝ))).sub (h2.const_mul (C * (n : ℝ))))
        (fun t _ ↦ by simp only [Pi.sub_apply]; dsimp [C]; ring) measurableSet_Ioi)
    (fun {n k} _ hk Hpoly Q hcov hdeg ↦ by
      have hHq : Hpoly = Polynomial.X ^ 2 :=
        Polynomial.eq_of_infinite_eval_eq Hpoly _
          ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ by simp [← hcov t ht])
      have hH : Hpoly.natDegree ≤ 2 := by rw [hHq]; simp
      exact MeasureTheory.IntegrableOn.congr_fun
        ((integrableOn_invGamma_poly (p := n) hk (Polynomial.derivative (Hpoly * Q))
          (by have := natDegree_deriv_mul_lt hH hdeg; omega)).const_mul
          ((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ))) (fun t _ ↦ by ring) measurableSet_Ioi)
    (by
      intro n k _ hk Hpoly Q _ _
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      let P := Hpoly * Q; let m := n + 1
      let C := (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
        (((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * ((m.factorial : ℝ) / (k : ℝ) ^ m))
      have ht_lim : Filter.Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] 0) (𝓝 0) := by
        simpa [mul_zero] using
          ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds).const_mul C
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht_lim
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht_pos : 0 < t := ht.1
      have hP := abs_eval_le_absPolyEval P t; rw [abs_of_pos ht_pos, absPolyEval_def] at hP
      have hP' : |P.eval t| ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| :=
        hP.trans (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (abs_nonneg _)
          (pow_le_one₀ ht_pos.le ht.2.le))
      have hexp : Real.exp (-(k : ℝ) / t) ≤ (m.factorial : ℝ) / ((k : ℝ) / t) ^ m := by
        have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) / t by positivity) (m + 1)
        have hterm := Finset.single_le_sum (f := fun j ↦ ((k : ℝ) / t) ^ j / (j.factorial : ℝ))
          (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
        have hle : ((k : ℝ) / t) ^ m / (m.factorial : ℝ) ≤ Real.exp ((k : ℝ) / t) :=
          hterm.trans hsum
        have hexp_pos0 : 0 < Real.exp ((k : ℝ) / t) := Real.exp_pos _
        rw [neg_div, Real.exp_neg, inv_eq_one_div,
          div_le_div_iff₀ hexp_pos0 (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hle; linarith
      have hc1 : (0 : ℝ) < (k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ) := by positivity
      have hinv_pos : 0 < (t ^ n)⁻¹ := by positivity
      have hexp_pos : 0 < Real.exp (-(k : ℝ) / t) := Real.exp_pos _
      have hn1 : 0 ≤ ((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹ := by positivity
      have hn2 : 0 ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
          (((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹) := by positivity
      calc ‖P.eval t * (((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹ *
              Real.exp (-(k : ℝ) / t))‖ =
            |P.eval t| * (((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹) *
              Real.exp (-(k : ℝ) / t) := by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hc1,
                abs_of_pos hinv_pos, abs_of_pos hexp_pos]; ring
        _ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
              (((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹) *
              ((m.factorial : ℝ) / ((k : ℝ) / t) ^ m) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_right hP' hn1) hexp hexp_pos.le hn2
        _ = C * t := by
              dsimp [C, m]; rw [div_pow, pow_succ t n]; field_simp [ht_pos.ne', hk_pos.ne'])
    (by
      intro n k _ hk Hpoly Q hcov hdeg
      have hHq : Hpoly = Polynomial.X ^ 2 :=
        Polynomial.eq_of_infinite_eval_eq Hpoly _
          ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ by simp [← hcov t ht])
      have hH : Hpoly.natDegree ≤ 2 := by rw [hHq]; simp
      have hdeg_P : (Hpoly * Q).natDegree < n := natDegree_mul_lt hH hdeg
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      let P := Hpoly * Q
      let C := (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
        ((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ))
      have hc1 : (0 : ℝ) < (k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ) := by positivity
      have hlt : (P.natDegree : ℝ) - (n : ℝ) < 0 := by
        have : (P.natDegree : ℝ) < (n : ℝ) := by exact_mod_cast hdeg_P
        linarith
      have ht_lim : Filter.Tendsto (fun t : ℝ ↦ C * t ^ ((P.natDegree : ℝ) - (n : ℝ)))
          Filter.atTop (𝓝 0) := by
        simpa [neg_neg, mul_zero] using
          (tendsto_rpow_neg_atTop (by linarith : 0 < -((P.natDegree : ℝ) - (n : ℝ)))).const_mul C
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht_lim
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht1
      have ht : 0 < t := by linarith
      have hinv_pos : 0 < (t ^ n)⁻¹ := by positivity
      have hexp_pos : 0 < Real.exp (-(k : ℝ) / t) := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hc1,
        abs_of_pos hinv_pos, abs_of_pos hexp_pos]
      have hexp1 : Real.exp (-(k : ℝ) / t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith : -(k : ℝ) ≤ 0) ht.le)
      have hn1 : 0 ≤ ((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹ := by positivity
      have hn2 : 0 ≤ ((∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * t ^ P.natDegree) *
          (((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹) := by positivity
      calc |P.eval t| * (((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹ *
              Real.exp (-(k : ℝ) / t)) ≤
            ((∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * t ^ P.natDegree) *
              (((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹) * 1 := by
              rw [← mul_assoc]
              exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_eval_le_sum_mul_pow P ht1.le) hn1)
                hexp1 hexp_pos.le hn2
        _ = C * t ^ ((P.natDegree : ℝ) - (n : ℝ)) := by
              dsimp [C]; rw [← Real.rpow_natCast t P.natDegree, ← Real.rpow_natCast t n,
                ← Real.rpow_neg ht.le, sub_eq_add_neg, Real.rpow_add ht]; ring)

/-- Structure `(0, 0, 1)` (`arXiv:2512.07870`, Lemma 3): Gaussian densities on `ℝ`. -/
noncomputable def gaussianStructureH : StatisticalStructureH :=
  mkStructureHUniv 1 (fun _ _ ↦ True) (fun _ _ ↦ True)
    (fun n k t ↦ Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
      Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2))
    (fun n k t ↦ ((k : ℝ) - (n : ℝ) * t) * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
      Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2)))
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ by positivity)
    (by
      intro n k hn _; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-((n : ℝ) / 2) * t ^ 2))
          ((k : ℝ) / (n : ℝ)), integral_gaussian ((n : ℝ) / 2)]
      have hdiv : Real.pi / ((n : ℝ) / 2) = ((n : ℝ) / (2 * Real.pi))⁻¹ := by
        field_simp [hn_pos.ne', Real.pi_ne_zero]
      rw [hdiv, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))])
    (by
      intro n k t hn; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      convert (((((hasDerivAt_id t).sub_const ((k : ℝ) / (n : ℝ))).pow 2).const_mul
        (-((n : ℝ) / 2))).exp).const_mul (Real.sqrt ((n : ℝ) / (2 * Real.pi))) using 1
      · ext s; simp only [Pi.pow_apply, id_eq]
      · simp only [Pi.pow_apply, id_eq]; norm_num; field_simp [hn0]; ring)
    (fun _ ↦ by simp) (fun _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun {n k m} hn _ _ ↦ (integrable_gaussian_poly (k := k) hn (Polynomial.X ^ m)).congr
      (Filter.Eventually.of_forall fun t ↦ by simp only [Polynomial.eval_pow, Polynomial.eval_X]))
    (fun {n k} hn _ Hpoly Q _ _ ↦
      (integrable_gaussian_poly (k := k) hn ((Hpoly * Q) * (Polynomial.C (k : ℝ) -
        Polynomial.C (n : ℝ) * Polynomial.X))).congr (Filter.Eventually.of_forall fun t ↦ by
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
          ring))
    (fun {n k} hn _ Hpoly Q _ _ ↦
      integrable_gaussian_poly (k := k) hn (Polynomial.derivative (Hpoly * Q)))
    (by
      intro n k hn _ Hpoly Q _ _
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hderiv : ∀ t ∈ Set.Iic (0 : ℝ), HasDerivAt (fun s ↦ (Hpoly * Q).eval s *
            (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              Real.exp (-((n : ℝ) / 2) * (s - (k : ℝ) / (n : ℝ)) ^ 2)))
          ((Polynomial.derivative (Hpoly * Q)).eval t *
            (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2)) +
            (Hpoly * Q).eval t * (((k : ℝ) - (n : ℝ) * t) *
              (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
                Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2)))) t := by
        intro t _
        have hd := (((((hasDerivAt_id t).sub_const ((k : ℝ) / (n : ℝ))).pow 2).const_mul
          (-((n : ℝ) / 2))).exp).const_mul (Real.sqrt ((n : ℝ) / (2 * Real.pi)))
        have hd' : HasDerivAt (fun s ↦ Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
            Real.exp (-((n : ℝ) / 2) * (s - (k : ℝ) / (n : ℝ)) ^ 2))
            (((k : ℝ) - (n : ℝ) * t) * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2))) t := by
          convert hd using 1
          · ext s; simp only [Pi.pow_apply, id_eq]
          · simp only [Pi.pow_apply, id_eq]; norm_num; field_simp [hn0]; ring
        exact ((hasDerivAt_poly_eval (Hpoly * Q) t).mul hd').congr_deriv (by ring)
      have h1 := integrable_gaussian_poly (k := k) hn (Polynomial.derivative (Hpoly * Q))
      have h2 := integrable_gaussian_poly (k := k) hn
        ((Hpoly * Q) * (Polynomial.C (k : ℝ) - Polynomial.C (n : ℝ) * Polynomial.X))
      have h2' : MeasureTheory.Integrable (fun t ↦ (Hpoly * Q).eval t * (((k : ℝ) - (n : ℝ) * t) *
          (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
            Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2)))) :=
        h2.congr (Filter.Eventually.of_forall fun t ↦ by
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
          ring)
      exact MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Iic hderiv
        (h1.add h2').integrableOn (integrable_gaussian_poly (k := k) hn (Hpoly * Q)).integrableOn)
    (by
      intro n k hn _ Hpoly Q _ _
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s ↦ (Hpoly * Q).eval s *
            (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              Real.exp (-((n : ℝ) / 2) * (s - (k : ℝ) / (n : ℝ)) ^ 2)))
          ((Polynomial.derivative (Hpoly * Q)).eval t *
            (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2)) +
            (Hpoly * Q).eval t * (((k : ℝ) - (n : ℝ) * t) *
              (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
                Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2)))) t := by
        intro t _
        have hd := (((((hasDerivAt_id t).sub_const ((k : ℝ) / (n : ℝ))).pow 2).const_mul
          (-((n : ℝ) / 2))).exp).const_mul (Real.sqrt ((n : ℝ) / (2 * Real.pi)))
        have hd' : HasDerivAt (fun s ↦ Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
            Real.exp (-((n : ℝ) / 2) * (s - (k : ℝ) / (n : ℝ)) ^ 2))
            (((k : ℝ) - (n : ℝ) * t) * (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
              Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2))) t := by
          convert hd using 1
          · ext s; simp only [Pi.pow_apply, id_eq]
          · simp only [Pi.pow_apply, id_eq]; norm_num; field_simp [hn0]; ring
        exact ((hasDerivAt_poly_eval (Hpoly * Q) t).mul hd').congr_deriv (by ring)
      have h1 := integrable_gaussian_poly (k := k) hn (Polynomial.derivative (Hpoly * Q))
      have h2 := integrable_gaussian_poly (k := k) hn
        ((Hpoly * Q) * (Polynomial.C (k : ℝ) - Polynomial.C (n : ℝ) * Polynomial.X))
      have h2' : MeasureTheory.Integrable (fun t ↦ (Hpoly * Q).eval t * (((k : ℝ) - (n : ℝ) * t) *
          (Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
            Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2)))) :=
        h2.congr (Filter.Eventually.of_forall fun t ↦ by
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
          ring)
      exact MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv
        (h1.add h2').integrableOn (integrable_gaussian_poly (k := k) hn (Hpoly * Q)).integrableOn)

private lemma arctan_poly_norm_le {n k : ℕ} (P : Polynomial ℝ) (hP : P.natDegree < n)
    {t : ℝ} (ht : 1 ≤ |t|) :
    ‖P.eval t * ((arctanCosIntegral (n - 2) k)⁻¹ * Real.exp ((k : ℝ) * Real.arctan t) *
        ((Real.sqrt (1 + t ^ 2)) ^ n)⁻¹)‖ ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
        ((arctanCosIntegral (n - 2) k)⁻¹ * Real.exp ((k : ℝ) * (Real.pi / 2))) * |t|⁻¹ := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hc_nn : 0 ≤ (arctanCosIntegral (n - 2) k)⁻¹ :=
    inv_nonneg.mpr (arctanCosIntegral_pos _ _).le
  have harc : Real.exp ((k : ℝ) * Real.arctan t) ≤ Real.exp ((k : ℝ) * (Real.pi / 2)) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two t).le (by positivity))
  have habs_le : |t| ≤ Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + t ^ 2) := ht.trans habs_le
  have hP_eval : |P.eval t| ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * |t| ^ P.natDegree := by
    refine (abs_eval_le_absPolyEval P t).trans ?_
    rw [absPolyEval_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (abs_nonneg _)
  obtain ⟨d, hd, rfl⟩ : ∃ d, 1 ≤ d ∧ n = P.natDegree + d := ⟨n - P.natDegree, by omega, by omega⟩
  have hsqrt_pow : ((Real.sqrt (1 + t ^ 2)) ^ (P.natDegree + d))⁻¹ =
      ((Real.sqrt (1 + t ^ 2)) ^ P.natDegree)⁻¹ * ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹ := by
    rw [pow_add, mul_inv]
  have hfac1 : |t| ^ P.natDegree * ((Real.sqrt (1 + t ^ 2)) ^ P.natDegree)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos (by linarith) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le P.natDegree
  have hfac2 : ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹ ≤ |t|⁻¹ := by
    rw [inv_le_inv₀ (pow_pos (by linarith) _) (by linarith)]
    exact habs_le.trans (le_self_pow₀ hsqrt_ge1 (by omega))
  have hnorm_eq : ‖P.eval t * ((arctanCosIntegral (P.natDegree + d - 2) k)⁻¹ *
      Real.exp ((k : ℝ) * Real.arctan t) *
        ((Real.sqrt (1 + t ^ 2)) ^ (P.natDegree + d))⁻¹)‖ =
      |P.eval t| * ((arctanCosIntegral (P.natDegree + d - 2) k)⁻¹ *
        Real.exp ((k : ℝ) * Real.arctan t)) *
        (((Real.sqrt (1 + t ^ 2)) ^ P.natDegree)⁻¹ * ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_nn,
      abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _)), hsqrt_pow]
    ring
  rw [hnorm_eq]
  have hC1 : (0 : ℝ) ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hstep1 : |P.eval t| * ((arctanCosIntegral (P.natDegree + d - 2) k)⁻¹ *
        Real.exp ((k : ℝ) * Real.arctan t)) ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * |t| ^ P.natDegree *
        ((arctanCosIntegral (P.natDegree + d - 2) k)⁻¹ * Real.exp ((k : ℝ) * (Real.pi / 2))) :=
    mul_le_mul hP_eval (mul_le_mul_of_nonneg_left harc hc_nn) (by positivity) (by positivity)
  have hstep2 : (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * |t| ^ P.natDegree *
        ((arctanCosIntegral (P.natDegree + d - 2) k)⁻¹ * Real.exp ((k : ℝ) * (Real.pi / 2))) *
        (((Real.sqrt (1 + t ^ 2)) ^ P.natDegree)⁻¹ * ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹) =
      (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
        ((arctanCosIntegral (P.natDegree + d - 2) k)⁻¹ * Real.exp ((k : ℝ) * (Real.pi / 2))) *
        ((|t| ^ P.natDegree * ((Real.sqrt (1 + t ^ 2)) ^ P.natDegree)⁻¹) *
          ((Real.sqrt (1 + t ^ 2)) ^ d)⁻¹) := by ring
  refine (mul_le_mul_of_nonneg_right hstep1 (by positivity)).trans (hstep2 ▸ ?_)
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hfac1 (by positivity)).trans (by simpa using hfac2))
    (by positivity)

/-- Structure `(1, 0, 1)` (`arXiv:2512.07870`, Lemma 3): exponential-arctangent Student-type
densities on `ℝ`. -/
noncomputable def arctanCauchyStructureH : StatisticalStructureH :=
  mkStructureHUniv 4 (fun _ _ ↦ True) (fun n m ↦ m + 2 ≤ n)
    (fun n k t ↦ (arctanCosIntegral (n - 2) k)⁻¹ * Real.exp ((k : ℝ) * Real.arctan t) *
      ((Real.sqrt (1 + t ^ 2)) ^ n)⁻¹)
    (fun n k t ↦ (((k : ℝ) - (n : ℝ) * t) / (1 + t ^ 2)) * ((arctanCosIntegral (n - 2) k)⁻¹ *
      Real.exp ((k : ℝ) * Real.arctan t) * ((Real.sqrt (1 + t ^ 2)) ^ n)⁻¹))
    (fun t ↦ 1 + t ^ 2) (fun _ ↦ by positivity)
    (fun {n k _} _ ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (arctanCosIntegral_pos _ _).le)
      (Real.exp_pos _).le) (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _)))
    (by
      intro n k hn _; simp_rw [mul_assoc]; rw [MeasureTheory.integral_const_mul,
        integral_exp_mul_arctan_mul_inv_sqrt_pow n k (by omega),
        inv_mul_cancel₀ (arctanCosIntegral_pos (n - 2) k).ne'])
    (by
      intro n k t hn; have hpos : 0 < 1 + t ^ 2 := by positivity
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp ((k : ℝ) * Real.arctan s))
          (Real.exp ((k : ℝ) * Real.arctan t) * ((k : ℝ) * (1 + t ^ 2)⁻¹)) t :=
        (((Real.hasDerivAt_arctan t).const_mul (k : ℝ)).exp).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((Real.sqrt (1 + s ^ 2)) ^ n)⁻¹)
          ((-(n : ℝ) / 2) * (1 + t ^ 2) ^ (-(n : ℝ) / 2 - 1) * (2 * t)) t := by
        convert ((((hasDerivAt_id t).pow 2).const_add 1).rpow_const (Or.inl hpos.ne')) using 1
        · ext s; have hs : 0 < 1 + s ^ 2 := by positivity
          simp only [Pi.pow_apply, id_eq]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
            ← Real.rpow_neg hs.le]
        · simp only [Pi.pow_apply, id_eq]; ring_nf
      convert ((hd1.mul hd2).const_mul (arctanCosIntegral (n - 2) k)⁻¹) using 1
      · ext s; simp only [Pi.mul_apply]; ring
      · have hrpow_n : ((Real.sqrt (1 + t ^ 2)) ^ n)⁻¹ = (1 + t ^ 2) ^ (-(n : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
            ← Real.rpow_neg hpos.le]
          ring_nf
        have hsub : (1 + t ^ 2) ^ (-(n : ℝ) / 2 - 1) =
            (1 + t ^ 2) ^ (-(n : ℝ) / 2) * (1 + t ^ 2)⁻¹ := by
          rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv]
        rw [hsub, ← hrpow_n]; field_simp [hpos.ne']; ring)
    (fun {n k t} _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : 1 + t ^ 2 ≠ 0)])
    (fun hn ↦ by omega) (fun hle h ↦ by omega)
    (fun {n k m} _ _ hm ↦
      (integrable_arctan_poly (n := n) (k := k) (Polynomial.X ^ m) (by simp; omega)).congr
        (Filter.Eventually.of_forall fun t ↦ by simp only [Polynomial.eval_pow, Polynomial.eval_X]))
    (by
      intro n k hn _ Hpoly Q hcov hdeg
      have hHq := eq_X_sq_add_one hcov
      have hdeg_q :
          (Q * (Polynomial.C (k : ℝ) - Polynomial.C (n : ℝ) * Polynomial.X)).natDegree + 1 < n := by
        have h2 : (Polynomial.C (k : ℝ) - Polynomial.C (n : ℝ) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
        have := Polynomial.natDegree_mul_le (p := Q)
          (q := Polynomial.C (k : ℝ) - Polynomial.C (n : ℝ) * Polynomial.X); omega
      refine (integrable_arctan_poly (n := n) (k := k)
        (Q * (Polynomial.C (k : ℝ) - Polynomial.C (n : ℝ) * Polynomial.X)) hdeg_q).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [hHq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_C]
      field_simp [show 1 + t ^ 2 ≠ 0 by positivity]; ring)
    (fun {n k} _ _ Hpoly Q hcov hdeg ↦ by
      have hH : Hpoly.natDegree ≤ 2 := by
        rw [eq_X_sq_add_one hcov]; exact (Polynomial.natDegree_add_le _ _).trans (by simp)
      exact integrable_arctan_poly (n := n) (k := k)
        (Polynomial.derivative (Hpoly * Q)) (natDegree_deriv_mul_lt hH hdeg))
    (fun {n k} _ _ Hpoly Q hcov hdeg ↦ by
      have hH : Hpoly.natDegree ≤ 2 := by
        rw [eq_X_sq_add_one hcov]; exact (Polynomial.natDegree_add_le _ _).trans (by simp)
      let P := Hpoly * Q
      let C := (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
        ((arctanCosIntegral (n - 2) k)⁻¹ * Real.exp ((k : ℝ) * (Real.pi / 2)))
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [mul_zero, neg_zero] using (tendsto_inv_atBot_zero.neg.const_mul C)))
      filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with t ht
      exact (arctan_poly_norm_le P (natDegree_mul_lt hH hdeg)
        (by rw [abs_of_nonpos (by linarith)]; linarith)).trans_eq
        (by rw [abs_of_nonpos (by linarith), inv_neg]; dsimp [C]; ring))
    (fun {n k} _ _ Hpoly Q hcov hdeg ↦ by
      have hH : Hpoly.natDegree ≤ 2 := by
        rw [eq_X_sq_add_one hcov]; exact (Polynomial.natDegree_add_le _ _).trans (by simp)
      let P := Hpoly * Q
      let C := (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
        ((arctanCosIntegral (n - 2) k)⁻¹ * Real.exp ((k : ℝ) * (Real.pi / 2)))
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa [mul_zero] using (tendsto_inv_atTop_zero.const_mul C)))
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      exact (arctan_poly_norm_le P (natDegree_mul_lt hH hdeg)
        (by rw [abs_of_nonneg (by linarith)]; exact ht)).trans_eq
        (by rw [abs_of_nonneg (by linarith)]))

/-! ### Public API Lemmas (`invGammaStructureH`, `gaussianStructureH`, `arctanCauchyStructureH`) -/

@[simp] theorem invGammaStructureH_support : invGammaStructureH.support = Set.Ioi 0 := by
  rw [invGammaStructureH, mkStructureHIoi_support]
@[simp] theorem invGammaStructureH_covChar (t : ℝ) : invGammaStructureH.covChar t = t ^ 2 := by
  rw [invGammaStructureH, mkStructureHIoi_covChar]
@[simp] theorem invGammaStructureH_minOrder : invGammaStructureH.minOrder = 4 := by
  rw [invGammaStructureH, mkStructureHIoi_minOrder]
@[simp] theorem invGammaStructureH_validIndex (n k : ℕ) :
    invGammaStructureH.validIndex n k ↔ 1 ≤ k := by
  rw [invGammaStructureH, mkStructureHIoi_validIndex]
@[simp] theorem invGammaStructureH_momentAdmissible (n m : ℕ) :
    invGammaStructureH.momentAdmissible n m ↔ m + 2 ≤ n := by
  rw [invGammaStructureH, mkStructureHIoi_momentAdmissible]
@[simp] theorem invGammaStructureH_density (n k : ℕ) (t : ℝ) :
    invGammaStructureH.density n k t =
      if 0 < t then
        ((k : ℝ) ^ (n - 1) / ((n - 2).factorial : ℝ)) * (t ^ n)⁻¹ * Real.exp (-(k : ℝ) / t)
      else 0 := by
  rw [invGammaStructureH, mkStructureHIoi_density]

@[simp] theorem gaussianStructureH_support : gaussianStructureH.support = Set.univ := by
  rw [gaussianStructureH, mkStructureHUniv_support]
@[simp] theorem gaussianStructureH_covChar (t : ℝ) : gaussianStructureH.covChar t = 1 := by
  rw [gaussianStructureH, mkStructureHUniv_covChar]
@[simp] theorem gaussianStructureH_minOrder : gaussianStructureH.minOrder = 1 := by
  rw [gaussianStructureH, mkStructureHUniv_minOrder]
@[simp] theorem gaussianStructureH_validIndex (n k : ℕ) :
    gaussianStructureH.validIndex n k ↔ True := by
  rw [gaussianStructureH, mkStructureHUniv_validIndex]
@[simp] theorem gaussianStructureH_momentAdmissible (n m : ℕ) :
    gaussianStructureH.momentAdmissible n m ↔ True := by
  rw [gaussianStructureH, mkStructureHUniv_momentAdmissible]
@[simp] theorem gaussianStructureH_density (n k : ℕ) (t : ℝ) :
    gaussianStructureH.density n k t =
      Real.sqrt ((n : ℝ) / (2 * Real.pi)) *
        Real.exp (-((n : ℝ) / 2) * (t - (k : ℝ) / (n : ℝ)) ^ 2) := by
  rw [gaussianStructureH, mkStructureHUniv_density]

@[simp] theorem arctanCauchyStructureH_support : arctanCauchyStructureH.support = Set.univ := by
  rw [arctanCauchyStructureH, mkStructureHUniv_support]
@[simp] theorem arctanCauchyStructureH_covChar (t : ℝ) :
    arctanCauchyStructureH.covChar t = 1 + t ^ 2 := by
  rw [arctanCauchyStructureH, mkStructureHUniv_covChar]
@[simp] theorem arctanCauchyStructureH_minOrder : arctanCauchyStructureH.minOrder = 4 := by
  rw [arctanCauchyStructureH, mkStructureHUniv_minOrder]
@[simp] theorem arctanCauchyStructureH_validIndex (n k : ℕ) :
    arctanCauchyStructureH.validIndex n k ↔ True := by
  rw [arctanCauchyStructureH, mkStructureHUniv_validIndex]
@[simp] theorem arctanCauchyStructureH_momentAdmissible (n m : ℕ) :
    arctanCauchyStructureH.momentAdmissible n m ↔ m + 2 ≤ n := by
  rw [arctanCauchyStructureH, mkStructureHUniv_momentAdmissible]
@[simp] theorem arctanCauchyStructureH_density (n k : ℕ) (t : ℝ) :
    arctanCauchyStructureH.density n k t =
      (∫ θ in -(Real.pi / 2)..(Real.pi / 2),
        Real.exp ((k : ℝ) * θ) * Real.cos θ ^ (n - 2))⁻¹ *
        Real.exp ((k : ℝ) * Real.arctan t) * ((Real.sqrt (1 + t ^ 2)) ^ n)⁻¹ := by
  rw [arctanCauchyStructureH, mkStructureHUniv_density]; dsimp only [arctanCosIntegral]

/-- Existence of a statistical structure **H** for each of the six canonical quadratic
covariance characteristics `h(t) = a * t^2 + b * t + c` (`arXiv:2512.07870`, Lemma 3). -/
theorem exists_structureH_quadratic {a b c : ℝ}
    (h : (a = -1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨
         (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨
         (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1)) :
    ∃ H : StatisticalStructureH, ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨betaStructureH, fun t _ ↦ by simp only [betaStructureH_covChar]; ring⟩
  · exact ⟨betaPrimeStructureH, fun t _ ↦ by simp only [betaPrimeStructureH_covChar]; ring⟩
  · exact ⟨gammaStructureH, fun t _ ↦ by simp only [gammaStructureH_covChar]; ring⟩
  · exact ⟨invGammaStructureH, fun t _ ↦ by simp only [invGammaStructureH_covChar]; ring⟩
  · exact ⟨gaussianStructureH, fun t _ ↦ by simp only [gaussianStructureH_covChar]; ring⟩
  · exact ⟨arctanCauchyStructureH, fun t _ ↦ by simp only [arctanCauchyStructureH_covChar]; ring⟩

end

end Papers.arxiv_2512_07870
