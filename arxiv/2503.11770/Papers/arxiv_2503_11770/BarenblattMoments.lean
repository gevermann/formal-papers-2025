module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djalil Chafaï, Max Fathi, Nikita Simonov,
   "On the cutoff phenomenon for fast diffusion and porous medium equations", arXiv:2503.11770,
   https://arxiv.org/abs/2503.11770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2503_11770.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Exact Beta–Gamma Moments and Distribution Identifications for Barenblatt Profiles

Radial Beta/Gamma moment formulas and distributional identifications from Djalil Chafaï,
Max Fathi, and Nikita Simonov, *On the cutoff phenomenon for fast diffusion and porous medium
equations* (`arXiv:2503.11770`), Sections 3 and 4, formalized under standard Lean axioms.
-/

@[expose] public section

public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_11770

/-! ### Euclidean sphere area and radial integration -/

/-- Surface area $2\pi^{d/2}/\Gamma(d/2)$ of the unit sphere in $\mathbb{R}^d$ ($d \ge 1$). -/
theorem toSphere_real_univ_eq {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hball := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (R := 1)
  have hrad : ∫ s in Ioo (0 : ℝ) 1, s ^ (d - 1) = 1 / (d : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow, zero_pow (by omega), sub_zero, one_pow]
    norm_cast; rw [Nat.sub_add_cancel hd]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1) =
      π ^ ((d : ℝ) / 2) / (((d : ℝ) / 2) * Gamma ((d : ℝ) / 2)) := by
    rw [measureReal_def, EuclideanSpace.volume_ball (Fin d) 0 1, Fintype.card_fin,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity), sqrt_eq_rpow,
      ← rpow_natCast, ← rpow_mul pi_nonneg, one_div_mul_eq_div,
      Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0)]
  rw [hdim, hrad, hvol] at hball
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd0] at hball ⊢; linarith

/-- Polar-coordinate integration formula for radial functions on $\mathbb{R}^d$ ($d \ge 1$). -/
theorem integral_radial_euclideanSpace {d : ℕ} (hd : 1 ≤ d) (g : ℝ → ℝ)
    (hg : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) volume) :
    ∫ x : EuclideanSpace ℝ (Fin d), g ‖x‖ =
      (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ ((d : ℝ) - 1) * g r := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg, hdim]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (d - 1) • ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        g ‖r • (u : EuclideanSpace ℝ (Fin d))‖ ∂volume.toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ *
        (r ^ ((d : ℝ) - 1) * g r) := by
    intro r hr; rw [mem_Ioi] at hr
    have hsp : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        g ‖r • (u : EuclideanSpace ℝ (Fin d))‖ = g r := fun u ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
    simp_rw [hsp]; rw [integral_const, smul_eq_mul, smul_eq_mul, ← rpow_natCast,
      Nat.cast_sub hd, Nat.cast_one]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, toSphere_real_univ_eq hd]

/-- Radial integrability criterion on $\mathbb{R}^d$ ($d \ge 1$) from integrability on $(0, \infty)$
with respect to $r^{d - 1}\,dr$. -/
theorem integrable_radial_of_Ioi {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) - 1) * g r) (Ioi 0)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) volume := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))),
    hdim]
  refine hg.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  rw [mem_Ioi] at hr; rw [smul_eq_mul, ← rpow_natCast, Nat.cast_sub hd, Nat.cast_one]

private lemma integral_Ioi_fullSpace_rad {c b s p : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hs : 0 < s) (hsp : s < 2 * p) :
    ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * (c + b * r ^ 2) ^ (-p) =
      (c / b) ^ (s / 2) * c ^ (-p) * (beta (s / 2) (p - s / 2) / 2) := by
  set L := Real.sqrt (c / b); have hL : 0 < L := sqrt_pos.mpr (div_pos hc hb)
  have hLsq : b * L ^ 2 = c := by
    rw [sq_sqrt (div_nonneg hc.le hb.le)]; exact mul_div_cancel₀ c hb.ne'
  have hscale := integral_comp_mul_left_Ioi
    (fun r : ℝ ↦ r ^ (s - 1) * (c + b * r ^ 2) ^ (-p)) 0 hL
  rw [mul_zero, smul_eq_mul] at hscale
  have hrew : ∫ y in Ioi (0 : ℝ), (L * y) ^ (s - 1) * (c + b * (L * y) ^ 2) ^ (-p) =
      (L ^ (s - 1) * c ^ (-p)) *
        ∫ y in Ioi (0 : ℝ), y ^ (s - 1) * (1 + y ^ 2) ^ (-(2 * p) / 2) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [mem_Ioi] at hy
    have hbase : c + b * (L * y) ^ 2 = c * (1 + y ^ 2) := by linear_combination y ^ 2 * hLsq
    rw [mul_rpow hL.le hy.le, hbase, mul_rpow hc.le (by positivity),
      show -(2 * p) / 2 = -p by ring]; ring
  rw [← mul_inv_cancel_left₀ hL.ne' (∫ r in Ioi (0 : ℝ), r ^ (s - 1) * (c + b * r ^ 2) ^ (-p)),
    ← hscale, hrew, TauCeti.integral_rpow_mul_one_add_sq_rpow hs hsp,
    show (2 * p - s) / 2 = p - s / 2 by ring]
  have h1 : L * L ^ (s - 1) = (c / b) ^ (s / 2) := by
    nth_rw 1 [← rpow_one L]; rw [← rpow_add hL, add_sub_cancel]; dsimp only [L]
    rw [sqrt_eq_rpow, ← rpow_mul (div_nonneg hc.le hb.le), one_div_mul_eq_div]
  calc L * ((L ^ (s - 1) * c ^ (-p)) * (beta (s / 2) (p - s / 2) / 2)) =
      ((L * L ^ (s - 1)) * c ^ (-p)) * (beta (s / 2) (p - s / 2) / 2) := by ring
    _ = _ := by rw [h1]

/-- Radial Beta integral on $(0, R)$:
$\int_0^R r^{s - 1} (R^2 - r^2)^{q - 1}\,dr =
\frac{1}{2} R^{s + 2(q - 1)} \mathrm{Beta}(s/2, q)$. -/
theorem integral_Ioo_beta_rad {R s q : ℝ} (hR : 0 < R) (hs : 0 < s) (hq : 0 < q) :
    ∫ r in Ioo (0 : ℝ) R, r ^ (s - 1) * (R ^ 2 - r ^ 2) ^ (q - 1) =
      R ^ (s + 2 * (q - 1)) * (beta (s / 2) q / 2) := by
  have himg1 : (fun t : ℝ ↦ R * t) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) R := by
    ext r; simp only [mem_image, mem_Ioo]
    exact ⟨by rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨mul_pos hR ht0, by nlinarith⟩,
      by rintro ⟨hr0, hrR⟩; exact ⟨r / R, ⟨div_pos hr0 hR, (div_lt_one hR).mpr hrR⟩,
        mul_div_cancel₀ r hR.ne'⟩⟩
  have hlin := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun t _ ↦ ((hasDerivAt_id t).const_mul R).hasDerivWithinAt)
    (mul_right_injective₀ hR.ne').injOn (fun r : ℝ ↦ r ^ (s - 1) * (R ^ 2 - r ^ 2) ^ (q - 1))
  dsimp only [id] at hlin; rw [himg1] at hlin
  have hlin' : ∫ r in Ioo (0 : ℝ) R, r ^ (s - 1) * (R ^ 2 - r ^ 2) ^ (q - 1) =
      R ^ (s + 2 * (q - 1)) * ∫ t in Ioo (0 : ℝ) 1, t ^ (s - 1) * (1 - t ^ 2) ^ (q - 1) := by
    rw [hlin, ← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hdiff : R ^ 2 - (R * t) ^ 2 = R ^ 2 * (1 - t ^ 2) := by ring
    rw [smul_eq_mul, mul_one, abs_of_pos hR, mul_rpow hR.le ht.1.le, hdiff,
      mul_rpow (sq_nonneg R) (by nlinarith [ht.1, ht.2]), ← rpow_natCast R 2, ← rpow_mul hR.le,
      Nat.cast_ofNat]
    have hRpow : R * (R ^ (s - 1) * R ^ (2 * (q - 1))) = R ^ (s + 2 * (q - 1)) := by
      nth_rw 1 [← rpow_one R]; rw [← rpow_add hR, ← rpow_add hR]; congr 1; ring
    rw [← hRpow]; ring
  have himg2 : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    exact ⟨by rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨sq_pos_of_pos ht0, by nlinarith⟩,
      fun ⟨hu0, hu1⟩ ↦ ⟨Real.sqrt u, ⟨sqrt_pos.mpr hu0,
        by rw [← sqrt_one]; exact sqrt_lt_sqrt hu0.le hu1⟩, sq_sqrt hu0.le⟩⟩
  have hsq := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      have := congrArg Real.sqrt h; simpa [sqrt_sq ht₁.1.le, sqrt_sq ht₂.1.le] using this)
    (fun u : ℝ ↦ u ^ (s / 2 - 1) * (1 - u) ^ (q - 1))
  rw [himg2, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hq] at hsq
  have hsq' : 2 * ∫ t in Ioo (0 : ℝ) 1, t ^ (s - 1) * (1 - t ^ 2) ^ (q - 1) = beta (s / 2) q := by
    rw [hsq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, _⟩ ↦ ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (by positivity : 0 < 2 * t)]
    have htp : (t ^ 2) ^ (s / 2 - 1) * t = t ^ (s - 1) := by
      rw [← rpow_natCast t 2, ← rpow_mul ht0.le, Nat.cast_ofNat, ← rpow_add_one ht0.ne']
      congr 1; ring
    rw [← htp]; ring
  rw [hlin', show ∫ t in Ioo (0 : ℝ) 1, t ^ (s - 1) * (1 - t ^ 2) ^ (q - 1) =
    beta (s / 2) q / 2 by linarith]

/-- Integrability of the radial Beta integrand on $(0, R)$ for $R, s, q > 0$. -/
theorem integrableOn_Ioo_beta_rad {R s q : ℝ} (hR : 0 < R) (hs : 0 < s) (hq : 0 < q) :
    IntegrableOn (fun r : ℝ ↦ r ^ (s - 1) * (R ^ 2 - r ^ 2) ^ (q - 1)) (Ioo 0 R) := by
  refine Integrable.of_integral_ne_zero ?_; rw [integral_Ioo_beta_rad hR hs hq]
  have hbpos := beta_pos (by positivity : 0 < s / 2) hq; positivity

private lemma integrable_and_integral_fullSpaceKernel {d : ℕ} {p b c a : ℝ}
    (hd : 1 ≤ d) (hc : 0 < c) (hb : 0 < b) (ha0 : -(d : ℝ) < a) (hap : a < 2 * p - (d : ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ a * (c + b * ‖x‖ ^ 2) ^ (-p)) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ a * (c + b * ‖x‖ ^ 2) ^ (-p) =
        (π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)) * (c / b) ^ (((d : ℝ) + a) / 2) * c ^ (-p) *
          (Gamma (((d : ℝ) + a) / 2) * Gamma (p - ((d : ℝ) + a) / 2) / Gamma p) := by
  have hs : 0 < (d : ℝ) + a := by linarith
  have hsp : (d : ℝ) + a < 2 * p := by linarith
  have hq : 0 < p - ((d : ℝ) + a) / 2 := by linarith
  have hpow : ∀ r ∈ Ioi (0 : ℝ), r ^ ((d : ℝ) - 1) * (r ^ a * (c + b * r ^ 2) ^ (-p)) =
      r ^ ((d : ℝ) + a - 1) * (c + b * r ^ 2) ^ (-p) := fun r hr ↦ by
    rw [mem_Ioi] at hr; rw [← mul_assoc, ← rpow_add hr]
    rw [show (d : ℝ) - 1 + a = (d : ℝ) + a - 1 by ring]
  have hbase_int : IntegrableOn
      (fun r : ℝ ↦ r ^ ((d : ℝ) + a - 1) * (c + b * r ^ 2) ^ (-p)) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_; rw [integral_Ioi_fullSpace_rad hc hb hs hsp]
    have hbpos := beta_pos (by positivity : 0 < ((d : ℝ) + a) / 2) hq; positivity
  have hint := integrable_radial_of_Ioi hd
    (hbase_int.congr_fun (fun r hr ↦ (hpow r hr).symm) measurableSet_Ioi)
  refine ⟨hint, ?_⟩
  rw [integral_radial_euclideanSpace hd (fun r ↦ r ^ a * (c + b * r ^ 2) ^ (-p)) hint,
    setIntegral_congr_fun measurableSet_Ioi hpow, integral_Ioi_fullSpace_rad hc hb hs hsp, beta,
    show ((d : ℝ) + a) / 2 + (p - ((d : ℝ) + a) / 2) = p by ring]; ring

private lemma integrable_and_integral_compactKernel {d : ℕ} {p b c a : ℝ}
    (hd : 1 ≤ d) (hc : 0 < c) (hb : 0 < b) (hp : 0 < p) (ha0 : -(d : ℝ) < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ a * (max (c - b * ‖x‖ ^ 2) 0) ^ p) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ a * (max (c - b * ‖x‖ ^ 2) 0) ^ p =
        (π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)) * (c / b) ^ (((d : ℝ) + a) / 2) * c ^ p *
          (Gamma (((d : ℝ) + a) / 2) * Gamma (p + 1) / Gamma (p + 1 + ((d : ℝ) + a) / 2)) := by
  have hs : 0 < (d : ℝ) + a := by linarith
  set R := Real.sqrt (c / b); have hR : 0 < R := sqrt_pos.mpr (div_pos hc hb)
  have hRsq : b * R ^ 2 = c := by
    rw [sq_sqrt (div_nonneg hc.le hb.le)]; exact mul_div_cancel₀ c hb.ne'
  have hrew : ∀ r ∈ Ioi (0 : ℝ),
      r ^ ((d : ℝ) - 1) * (r ^ a * (max (c - b * r ^ 2) 0) ^ p) =
        (Ioo (0 : ℝ) R).indicator
          (fun r ↦ b ^ p * (r ^ ((d : ℝ) + a - 1) * (R ^ 2 - r ^ 2) ^ ((p + 1) - 1))) r := by
    intro r hr; rw [mem_Ioi] at hr
    by_cases hrR : r < R
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨hr, hrR⟩), add_sub_cancel_right]
      have hdiff : c - b * r ^ 2 = b * (R ^ 2 - r ^ 2) := by rw [← hRsq]; ring
      have hpos : 0 < R ^ 2 - r ^ 2 := by
        nlinarith [show 0 < R - r by linarith, show 0 < R + r by linarith]
      rw [hdiff, max_eq_left (by positivity), mul_rpow hb.le hpos.le,
        ← mul_assoc, ← rpow_add hr, show (d : ℝ) - 1 + a = (d : ℝ) + a - 1 by ring]; ring
    · rw [indicator_of_notMem (fun h ↦ hrR (mem_Ioo.mp h).2)]
      have hle : c - b * r ^ 2 ≤ 0 := by
        rw [← hRsq]; exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (by nlinarith) hb.le)
      rw [max_eq_right hle, zero_rpow hp.ne', mul_zero, mul_zero]
  have hsub : IntegrableOn
      (fun r : ℝ ↦ b ^ p * (r ^ ((d : ℝ) + a - 1) * (R ^ 2 - r ^ 2) ^ ((p + 1) - 1)))
      (Ioo 0 R) := (integrableOn_Ioo_beta_rad hR hs (by linarith : 0 < p + 1)).const_mul (b ^ p)
  have hint := integrable_radial_of_Ioi hd ((hsub.integrable_indicator measurableSet_Ioo)
    |>.integrableOn.congr_fun (fun r hr ↦ (hrew r hr).symm) measurableSet_Ioi)
  refine ⟨hint, ?_⟩
  rw [integral_radial_euclideanSpace hd (fun r ↦ r ^ a * (max (c - b * r ^ 2) 0) ^ p) hint,
    setIntegral_congr_fun measurableSet_Ioi hrew, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self, integral_const_mul,
    integral_Ioo_beta_rad hR hs (by linarith : 0 < p + 1), beta,
    show ((d : ℝ) + a) / 2 + (p + 1) = p + 1 + ((d : ℝ) + a) / 2 by ring]
  have hRpow : b ^ p * R ^ (((d : ℝ) + a) + 2 * (p + 1 - 1)) =
      (c / b) ^ (((d : ℝ) + a) / 2) * c ^ p := by
    dsimp only [R]; rw [sqrt_eq_rpow, ← rpow_mul (div_nonneg hc.le hb.le),
      show (1 / 2 : ℝ) * (((d : ℝ) + a) + 2 * (p + 1 - 1)) = ((d : ℝ) + a) / 2 + p by ring,
      rpow_add (div_pos hc hb)]; simp_rw [div_rpow hc.le hb.le]; field_simp
  calc (2 * π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)) *
        (b ^ p * (R ^ (((d : ℝ) + a) + 2 * (p + 1 - 1)) *
          (Gamma (((d : ℝ) + a) / 2) * Gamma (p + 1) / Gamma (p + 1 + ((d : ℝ) + a) / 2) / 2))) =
      (π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)) * (b ^ p * R ^ (((d : ℝ) + a) + 2 * (p + 1 - 1))) *
        (Gamma (((d : ℝ) + a) / 2) * Gamma (p + 1) / Gamma (p + 1 + ((d : ℝ) + a) / 2)) := by ring
    _ = _ := by rw [hRpow]; ring

private lemma c_pow_eval_aux {L b D s q : ℝ} (hL : 0 < L) (hb : 0 < b) (hD : D ≠ 0) :
    (L ^ (2 / D) / b) ^ s * (L ^ (2 / D)) ^ q = L ^ (2 * (s + q) / D) * (b ^ s)⁻¹ := by
  rw [div_rpow (rpow_nonneg hL.le _) hb.le, ← rpow_mul hL.le, ← rpow_mul hL.le,
    div_eq_mul_inv (L ^ _), mul_right_comm (L ^ _) ((b ^ s)⁻¹), ← rpow_add hL]
  congr 2; field_simp [hD]

private lemma fullSpace_c_pow_eval {d : ℕ} {p b s q : ℝ}
    (hd : 1 ≤ d) (hp : (d : ℝ) / 2 < p) (hb : 0 < b) :
    let c := fullSpaceBarenblattConst d p b
    let K := π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / (b ^ ((d : ℝ) / 2) * Gamma p)
    (c / b) ^ s * c ^ (-q) = K ^ (2 * (s - q) / (2 * p - (d : ℝ))) * (b ^ s)⁻¹ := by
  intro c K; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hp0 : 0 < p := by linarith
  have hden : 2 * p - (d : ℝ) ≠ 0 := by linarith
  have hK : 0 < K := div_pos (mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by linarith)))
    (mul_pos (rpow_pos_of_pos hb _) (Gamma_pos_of_pos hp0))
  rw [show c = K ^ (2 / (2 * p - (d : ℝ))) from fullSpaceBarenblattConst_of_ne hden,
    c_pow_eval_aux (q := -q) hK hb hden, ← sub_eq_add_neg]

private lemma compact_c_pow_eval {d : ℕ} {p b s q : ℝ}
    (hd : 1 ≤ d) (hp : 0 < p) (hb : 0 < b) :
    let c := compactBarenblattConst d p b
    let L := b ^ ((d : ℝ) / 2) * Gamma (p + 1 + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma (p + 1))
    (c / b) ^ s * c ^ q = L ^ (2 * (s + q) / (2 * p + (d : ℝ))) * (b ^ s)⁻¹ := by
  intro c L; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 2 * p + (d : ℝ) ≠ 0 := by positivity
  have hL : 0 < L := div_pos (mul_pos (rpow_pos_of_pos hb _) (Gamma_pos_of_pos (by positivity)))
    (mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by positivity)))
  rw [show c = L ^ (2 / (2 * p + (d : ℝ))) from compactBarenblattConst_of_ne hden,
    c_pow_eval_aux hL hb hden]

private lemma fullSpace_alpha_params {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα : 1 / 2 < α) (hdα : 4 * α - 2 < (d : ℝ)) :
    let m := barenblattExponentOfAlpha d α; let p := 1 / (1 - m); let b := (1 - m) / (2 * m)
    0 < m ∧ 0 < b ∧ (d : ℝ) / 2 + 1 < p ∧ (d : ℝ) / (2 * m) < p ∧
      2 * p - (d : ℝ) = (d : ℝ) / (2 * α - 1) ∧ p - (d : ℝ) / 2 = (d : ℝ) / (2 * (2 * α - 1)) ∧
      p = (d : ℝ) / 2 * (2 * α / (2 * α - 1)) ∧ p * m = (((d : ℝ) - 2) * α + 1) / (2 * α - 1) := by
  intro m p b
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα0 : α ≠ 0 := by linarith
  have h2α : 0 < 2 * α - 1 := by linarith
  have hm_eq := barenblattExponentOfAlpha_of_ne (d := d) (by omega) hα0
  have h1m : 1 - m = (2 * α - 1) / ((d : ℝ) * α) := by
    dsimp only [m]; rw [hm_eq]; field_simp [hd0, hα0]; ring
  have hp_eq : p = (d : ℝ) * α / (2 * α - 1) := by
    dsimp only [p]; rw [h1m]; field_simp [hd0, hα0, h2α.ne']
  have hm_pos : 0 < m := by
    have hnum : 0 < ((d : ℝ) - 2) * α + 1 := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · norm_num at hdα ⊢; linarith
      · have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        nlinarith
    dsimp only [m]; rw [hm_eq]; positivity
  have hb_pos : 0 < b := div_pos (by rw [h1m]; positivity) (mul_pos two_pos hm_pos)
  have hpm_eq : p * m = (((d : ℝ) - 2) * α + 1) / (2 * α - 1) := by
    dsimp only [m]; rw [hp_eq, hm_eq]; field_simp [hd0, hα0, h2α.ne']
  refine ⟨hm_pos, hb_pos, ?_, ?_, ?_, ?_, ?_, hpm_eq⟩
  · rw [hp_eq, div_add_one two_ne_zero, div_lt_div_iff₀ two_pos h2α]; nlinarith
  · rw [div_lt_iff₀ (mul_pos two_pos hm_pos), show p * (2 * m) = 2 * (p * m) by ring, hpm_eq,
      ← mul_div_assoc, lt_div_iff₀ h2α]; nlinarith
  · rw [hp_eq]; field_simp [h2α.ne']; ring
  · rw [hp_eq, ← div_div]; linear_combination (d : ℝ) / 2 * inv_mul_cancel₀ h2α.ne'
  · rw [hp_eq]; field_simp [h2α.ne']

private lemma compact_alpha_params {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / 2) :
    let m := barenblattExponentOfAlpha d α; let p := 1 / (m - 1); let b := (m - 1) / (2 * m)
    let β := 1 - 2 * α
    0 < m ∧ 0 < p ∧ 0 < b ∧ m - 1 = β / ((d : ℝ) * α) ∧ p = (d : ℝ) * α / β ∧
      (d : ℝ) + 2 * p = (d : ℝ) / β ∧ p + 1 = 1 + (d : ℝ) * α / β ∧
      p + 1 + (d : ℝ) / 2 = 1 + (d : ℝ) / (2 * β) ∧ p * m = p + 1 := by
  intro m p b β
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  have h12α' : 1 - α * 2 ≠ 0 := by linarith
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hm_eq : m = 1 + β / ((d : ℝ) * α) := barenblattExponentOfAlpha_eq_one_add (by omega) hα0.ne'
  have hm1 : m - 1 = β / ((d : ℝ) * α) := by rw [hm_eq]; ring
  have hp_eq : p = (d : ℝ) * α / β := by dsimp only [p]; rw [hm1]; field_simp [hd0, hα0.ne', hβ.ne']
  refine ⟨by rw [hm_eq]; positivity, by rw [hp_eq]; positivity,
    div_pos (by rw [hm1]; positivity) (mul_pos two_pos (by rw [hm_eq]; positivity)),
    hm1, hp_eq, ?_, ?_, ?_, ?_⟩
  · rw [hp_eq]; dsimp only [β]; field_simp [h12α]; ring
  · rw [hp_eq]; ring
  · rw [hp_eq]; dsimp only [β]; field_simp [h12α']; ring
  · rw [hp_eq, hm_eq]; dsimp only [β]; field_simp [hd0, hα0.ne', h12α']

/-! ### Full-space Barenblatt exact moments -/

/-- Integrability of the full-space Barenblatt profile for $p > d/2$ and $b > 0$. -/
theorem integrable_fullSpaceBarenblatt {d : ℕ} {p b : ℝ}
    (hd : 1 ≤ d) (hp : (d : ℝ) / 2 < p) (hb : 0 < b) :
    Integrable (fullSpaceBarenblatt d p b) volume := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h := (integrable_and_integral_fullSpaceKernel (d := d) (a := 0) hd
    (fullSpaceBarenblattConst_pos hp hb) hb
    (by linarith : -(d : ℝ) < 0) (by linarith : (0 : ℝ) < 2 * p - (d : ℝ))).1
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ (0 : ℝ) * (fullSpaceBarenblattConst d p b + b * ‖x‖ ^ 2) ^ (-p)) =
      fullSpaceBarenblatt d p b := by funext x; rw [fullSpaceBarenblatt_def, rpow_zero, one_mul]
  rwa [heq] at h

/-- Exact radial $a$-moment formula for the full-space Barenblatt profile. -/
theorem integral_norm_rpow_mul_fullSpaceBarenblatt {d : ℕ} {p b a : ℝ}
    (hd : 1 ≤ d) (hp : (d : ℝ) / 2 < p) (hb : 0 < b)
    (ha0 : -(d : ℝ) < a) (hap : a < 2 * p - (d : ℝ)) :
    ∫ x, ‖x‖ ^ a * fullSpaceBarenblatt d p b x =
      (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p - (d : ℝ) / 2) / (b ^ p * Real.Gamma p)) ^
          (a / (2 * p - (d : ℝ))) *
        (Real.Gamma (((d : ℝ) + a) / 2) * Real.Gamma (p - ((d : ℝ) + a) / 2) /
          (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p - (d : ℝ) / 2))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hp0 : 0 < p := by linarith
  have hden : 2 * p - (d : ℝ) ≠ 0 := by linarith
  set K := π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / (b ^ ((d : ℝ) / 2) * Gamma p)
  have hK : 0 < K := div_pos (mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by linarith)))
    (mul_pos (rpow_pos_of_pos hb _) (Gamma_pos_of_pos hp0))
  simp_rw [fullSpaceBarenblatt_def]
  rw [(integrable_and_integral_fullSpaceKernel (d := d) (a := a) hd
      (fullSpaceBarenblattConst_pos hp hb) hb ha0 hap).2,
    mul_assoc (π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)), fullSpace_c_pow_eval hd hp hb]
  have hexpK : 2 * (((d : ℝ) + a) / 2 - p) / (2 * p - (d : ℝ)) = -1 + a / (2 * p - (d : ℝ)) := by
    field_simp [hden]; ring
  rw [hexpK, rpow_add hK, rpow_neg_one]
  set base := π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / (b ^ p * Gamma p)
  have hbase_eq : base = K * b ^ (-((2 * p - (d : ℝ)) / 2)) := by
    dsimp only [base, K]; rw [rpow_neg hb.le]; field_simp
    rw [mul_assoc (Gamma _), ← rpow_add hb]; congr 1; ring
  have hb_split : (b ^ (((d : ℝ) + a) / 2))⁻¹ =
      (b ^ (-((2 * p - (d : ℝ)) / 2))) ^ (a / (2 * p - (d : ℝ))) * b ^ (-((d : ℝ) / 2)) := by
    rw [← rpow_neg hb.le, ← rpow_mul hb.le, ← rpow_add hb]; congr 1; field_simp [hden]; ring
  rw [hbase_eq, mul_rpow hK.le (rpow_nonneg hb.le _), hb_split]
  dsimp only [K]; rw [inv_div]; simp_rw [rpow_neg hb.le]; field_simp

/-- Unit-mass normalization of the full-space Barenblatt density. -/
theorem integral_fullSpaceBarenblatt_eq_one {d : ℕ} {p b : ℝ}
    (hd : 1 ≤ d) (hp : (d : ℝ) / 2 < p) (hb : 0 < b) :
    ∫ x, fullSpaceBarenblatt d p b x = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h := integral_norm_rpow_mul_fullSpaceBarenblatt (d := d) (p := p) (b := b) (a := 0)
    hd hp hb (by linarith) (by linarith)
  simp only [rpow_zero, one_mul, zero_div, add_zero] at h
  rw [h, div_self (mul_ne_zero (Gamma_pos_of_pos (by positivity : 0 < (d : ℝ) / 2)).ne'
    (Gamma_pos_of_pos (by linarith : 0 < p - (d : ℝ) / 2)).ne')]

/-- Second moment of the full-space Barenblatt profile for $p > d/2 + 1$. -/
theorem integral_fullSpaceBarenblatt_secondMoment {d : ℕ} {p b : ℝ}
    (hd : 1 ≤ d) (hp : (d : ℝ) / 2 + 1 < p) (hb : 0 < b) :
    ∫ x, ‖x‖ ^ 2 * fullSpaceBarenblatt d p b x =
      (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (p - (d : ℝ) / 2) / (b ^ p * Real.Gamma p)) ^
          (2 / (2 * p - (d : ℝ))) *
        ((d : ℝ) / (2 * p - (d : ℝ) - 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h := integral_norm_rpow_mul_fullSpaceBarenblatt (d := d) (p := p) (b := b) (a := 2)
    hd (by linarith) hb (by linarith) (by linarith)
  simp only [rpow_two] at h; rw [h]; congr 1
  have h3 : Gamma (p - (d : ℝ) / 2) = (p - (d : ℝ) / 2 - 1) * Gamma (p - (d : ℝ) / 2 - 1) := by
    rw [show p - (d : ℝ) / 2 = (p - (d : ℝ) / 2 - 1) + 1 by ring]
    simpa using Gamma_add_one (by linarith : p - (d : ℝ) / 2 - 1 ≠ 0)
  rw [show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring,
    show p - ((d : ℝ) / 2 + 1) = p - (d : ℝ) / 2 - 1 by ring,
    Gamma_add_one (by positivity), h3, mul_div_mul_comm,
    mul_div_cancel_right₀ _ (Gamma_pos_of_pos (by positivity)).ne',
    div_mul_cancel_right₀ (Gamma_pos_of_pos (by linarith)).ne' _]; field_simp

/-- Second moment along the curve of constant scaling exponent $\alpha > 1/2$ for
$d > 4\alpha - 2$. -/
theorem integral_fullSpaceBarenblatt_secondMoment_of_alpha {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα : 1 / 2 < α) (hdα : 4 * α - 2 < (d : ℝ)) :
    let m := barenblattExponentOfAlpha d α
    let p := 1 / (1 - m)
    let b := (1 - m) / (2 * m)
    ∫ x, ‖x‖ ^ 2 * fullSpaceBarenblatt d p b x =
      Real.pi ^ (2 * α - 1) / b ^ (2 * α) *
        (Real.Gamma ((d : ℝ) / (2 * (2 * α - 1))) /
          Real.Gamma ((d : ℝ) / 2 * (2 * α / (2 * α - 1)))) ^ (2 * (2 * α - 1) / (d : ℝ)) *
        ((d : ℝ) * (2 * α - 1) / ((d : ℝ) + 2 - 4 * α)) := by
  intro m p b
  obtain ⟨_, hb_pos, hp_gt, _, h2pd, hpd2, hp_form, _⟩ := fullSpace_alpha_params hd hα hdα
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2α : 0 < 2 * α - 1 := by linarith
  have hexp : 2 / (2 * p - (d : ℝ)) = 2 * (2 * α - 1) / (d : ℝ) := by
    rw [h2pd]; field_simp [hd0, h2α.ne']
  have hrat : (d : ℝ) / (2 * p - (d : ℝ) - 2) =
      (d : ℝ) * (2 * α - 1) / ((d : ℝ) + 2 - 4 * α) := by rw [h2pd]; field_simp [h2α.ne']; ring
  have hbase_split : π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / (b ^ p * Gamma p) =
      π ^ ((d : ℝ) / 2) * (b ^ p)⁻¹ * (Gamma (p - (d : ℝ) / 2) / Gamma p) := by ring
  have hΓ_nonneg : 0 ≤ Gamma (p - (d : ℝ) / 2) / Gamma p :=
    div_nonneg (Gamma_pos_of_pos (by linarith)).le (Gamma_pos_of_pos (by linarith)).le
  rw [integral_fullSpaceBarenblatt_secondMoment hd hp_gt hb_pos, hbase_split, hexp,
    mul_rpow (by positivity) hΓ_nonneg,
    mul_rpow (rpow_nonneg pi_nonneg _) (inv_nonneg.mpr (rpow_nonneg hb_pos.le _)),
    ← rpow_mul pi_nonneg, inv_rpow (rpow_nonneg hb_pos.le p), ← rpow_mul hb_pos.le,
    ← div_eq_mul_inv, hpd2, ← hp_form, hrat]
  congr 2; congr 1
  · field_simp [hd0]
  · dsimp only [b, p, m]; congr 1; rw [hp_form]; field_simp [hd0, h2α.ne']

/-- Exact $L^m$ integral of the full-space Barenblatt density for $p > d/(2m)$. -/
theorem integral_fullSpaceBarenblatt_rpow {d : ℕ} {p b m : ℝ}
    (hd : 1 ≤ d) (hp : (d : ℝ) / 2 < p) (hb : 0 < b) (hm : 0 < m)
    (hpm : (d : ℝ) / (2 * m) < p) :
    ∫ x, (fullSpaceBarenblatt d p b x) ^ m =
      (Real.pi / b) ^ ((d : ℝ) * p * (1 - m) / (2 * p - (d : ℝ))) *
        (Real.Gamma p / Real.Gamma (p - (d : ℝ) / 2)) ^
          ((2 * p * m - (d : ℝ)) / (2 * p - (d : ℝ))) *
        (Real.Gamma (p * m - (d : ℝ) / 2) / Real.Gamma (p * m)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hp0 : 0 < p := by linarith
  have hden : 2 * p - (d : ℝ) ≠ 0 := by linarith
  set c := fullSpaceBarenblattConst d p b; have hc := fullSpaceBarenblattConst_pos hp hb
  have hpm_gt : (d : ℝ) / 2 < p * m := by rw [div_lt_iff₀ (mul_pos two_pos hm)] at hpm; linarith
  have hrew : ∀ x : EuclideanSpace ℝ (Fin d),
      (fullSpaceBarenblatt d p b x) ^ m = ‖x‖ ^ (0 : ℝ) * (c + b * ‖x‖ ^ 2) ^ (-(p * m)) :=
    fun x ↦ by rw [fullSpaceBarenblatt_def, rpow_zero, one_mul, ← rpow_mul (by positivity), neg_mul]
  simp_rw [hrew]
  rw [(integrable_and_integral_fullSpaceKernel (d := d) (a := 0) hd hc hb
    (by linarith) (by linarith)).2, add_zero,
    mul_assoc (π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)), fullSpace_c_pow_eval hd hp hb]
  set K := π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / (b ^ ((d : ℝ) / 2) * Gamma p)
  have hexpK : 2 * ((d : ℝ) / 2 - p * m) / (2 * p - (d : ℝ)) =
      -((2 * p * m - (d : ℝ)) / (2 * p - (d : ℝ))) := by field_simp [hden]; ring
  have hK_split : K = (π / b) ^ ((d : ℝ) / 2) * (Gamma (p - (d : ℝ) / 2) / Gamma p) := by
    dsimp only [K]; rw [div_rpow pi_nonneg hb.le]; ring
  have hK_nonneg : 0 ≤ Gamma (p - (d : ℝ) / 2) / Gamma p :=
    div_nonneg (Gamma_pos_of_pos (by linarith)).le (Gamma_pos_of_pos hp0).le
  rw [hexpK, hK_split, mul_rpow (rpow_nonneg (div_nonneg pi_nonneg hb.le) _) hK_nonneg,
    ← rpow_mul (div_nonneg pi_nonneg hb.le), rpow_neg hK_nonneg, ← inv_rpow hK_nonneg, inv_div]
  have hpib : π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2) * (b ^ ((d : ℝ) / 2))⁻¹ *
      Gamma ((d : ℝ) / 2) = (π / b) ^ ((d : ℝ) / 2) := by
    rw [div_rpow pi_nonneg hb.le]; field_simp
  calc _ = ((π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2) * (b ^ ((d : ℝ) / 2))⁻¹ *
        Gamma ((d : ℝ) / 2)) *
        (π / b) ^ ((d : ℝ) / 2 * -((2 * p * m - (d : ℝ)) / (2 * p - (d : ℝ))))) *
        (Gamma p / Gamma (p - (d : ℝ) / 2)) ^ ((2 * p * m - (d : ℝ)) / (2 * p - (d : ℝ))) *
        (Gamma (p * m - (d : ℝ) / 2) / Gamma (p * m)) := by ring
    _ = _ := by rw [hpib, ← rpow_add (div_pos pi_pos hb)]; congr 2; congr 1; field_simp [hden]; ring

/-- Exact $L^m$ integral along the curve of constant scaling exponent $\alpha > 1/2$ for
$d > 4\alpha - 2$. -/
theorem integral_fullSpaceBarenblatt_rpow_of_alpha {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα : 1 / 2 < α) (hdα : 4 * α - 2 < (d : ℝ)) :
    let m := barenblattExponentOfAlpha d α
    let p := 1 / (1 - m)
    let b := (1 - m) / (2 * m)
    ∫ x, (fullSpaceBarenblatt d p b x) ^ m =
      (Real.pi / b) ^ (2 * α - 1) *
        (Real.Gamma ((d : ℝ) / (2 * (2 * α - 1))) /
          Real.Gamma ((d : ℝ) / 2 * (2 * α / (2 * α - 1)))) ^ (2 * (2 * α - 1) / (d : ℝ)) *
        ((2 * α * ((d : ℝ) - 2) + 2) / ((d : ℝ) + 2 - 4 * α)) := by
  intro m p b
  obtain ⟨hm_pos, hb_pos, hp_gt, hpm_gt, h2pd, hpd2, hp_form, hpm_eq⟩ :=
    fullSpace_alpha_params hd hα hdα
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2α : 0 < 2 * α - 1 := by linarith
  have hp_pos : 0 < p := by linarith
  have h1m : 1 - m = (2 * α - 1) / ((d : ℝ) * α) := by
    dsimp only [m]; rw [barenblattExponentOfAlpha_of_ne (by omega) (by linarith)]
    field_simp [hd0]; ring
  rw [integral_fullSpaceBarenblatt_rpow hd (by linarith) hb_pos hm_pos hpm_gt]
  have hexp1 : (d : ℝ) * p * (1 - m) / (2 * p - (d : ℝ)) = 2 * α - 1 := by
    dsimp only [p, m]; rw [h2pd, hp_form, h1m]; field_simp [hd0, (by linarith : α ≠ 0), h2α.ne']
  have hexp2 : (2 * p * m - (d : ℝ)) / (2 * p - (d : ℝ)) = 1 - 2 * (2 * α - 1) / (d : ℝ) := by
    rw [mul_assoc 2 p m, hpm_eq, h2pd]; field_simp [hd0, h2α.ne']; ring
  have hp_step : p = p * m + 1 := by
    dsimp only [p, m]; rw [hpm_eq, hp_form]; field_simp [h2α.ne']; ring
  have hpm_pos := mul_pos hp_pos hm_pos
  have hpmd_pos : 0 < p * m - (d : ℝ) / 2 := by
    rw [hpm_eq, sub_pos, div_lt_div_iff₀ two_pos h2α]; nlinarith
  have hΓp : Gamma p ≠ 0 := (Gamma_pos_of_pos hp_pos).ne'
  have hΓpd : Gamma (p - (d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have h1 : Gamma p = (p * m) * Gamma (p * m) := by
    conv_lhs => rw [hp_step]; exact Gamma_add_one hpm_pos.ne'
  have h2 : Gamma (p - (d : ℝ) / 2) = (p * m - (d : ℝ) / 2) * Gamma (p * m - (d : ℝ) / 2) := by
    rw [show p - (d : ℝ) / 2 = (p * m - (d : ℝ) / 2) + 1 by linarith [hp_step],
      Gamma_add_one hpmd_pos.ne']
  have hΓratio : Gamma (p * m - (d : ℝ) / 2) / Gamma (p * m) =
      (Gamma (p - (d : ℝ) / 2) / Gamma p) * ((p * m) / (p * m - (d : ℝ) / 2)) := by
    rw [h2, h1, div_mul_div_comm,
      show ((p * m - (d : ℝ) / 2) * Gamma (p * m - (d : ℝ) / 2)) * (p * m) =
        Gamma (p * m - (d : ℝ) / 2) * ((p * m - (d : ℝ) / 2) * (p * m)) by ring,
      show (p * m * Gamma (p * m)) * (p * m - (d : ℝ) / 2) =
        Gamma (p * m) * ((p * m - (d : ℝ) / 2) * (p * m)) by ring,
      mul_div_mul_right _ _ (mul_ne_zero hpmd_pos.ne' hpm_pos.ne')]
  have hbase_pos : 0 < Gamma p / Gamma (p - (d : ℝ) / 2) :=
    div_pos (Gamma_pos_of_pos hp_pos) (Gamma_pos_of_pos (by linarith))
  have hrat : (p * m) / (p * m - (d : ℝ) / 2) =
      (2 * α * ((d : ℝ) - 2) + 2) / ((d : ℝ) + 2 - 4 * α) := by
    rw [hpm_eq]; field_simp [h2α.ne']; ring
  rw [hexp1, hexp2, hΓratio, rpow_sub hbase_pos, rpow_one,
    div_eq_mul_inv (Gamma p / _), ← inv_rpow hbase_pos.le, inv_div, hrat]
  calc (π / b) ^ (2 * α - 1) *
        ((Gamma p / Gamma (p - (d : ℝ) / 2)) *
          (Gamma (p - (d : ℝ) / 2) / Gamma p) ^ (2 * (2 * α - 1) / (d : ℝ))) *
        (Gamma (p - (d : ℝ) / 2) / Gamma p *
          ((2 * α * ((d : ℝ) - 2) + 2) / ((d : ℝ) + 2 - 4 * α))) =
      (π / b) ^ (2 * α - 1) *
        (Gamma (p - (d : ℝ) / 2) / Gamma p) ^ (2 * (2 * α - 1) / (d : ℝ)) *
        ((Gamma p / Gamma (p - (d : ℝ) / 2)) * (Gamma (p - (d : ℝ) / 2) / Gamma p)) *
        ((2 * α * ((d : ℝ) - 2) + 2) / ((d : ℝ) + 2 - 4 * α)) := by ring
    _ = _ := by rw [div_mul_div_cancel₀ hΓpd, div_self hΓp, mul_one, hpd2, ← hp_form]

/-! ### Compactly supported Barenblatt exact moments -/

/-- Integrability of the compactly supported Barenblatt profile for $p > 0$ and $b > 0$. -/
theorem integrable_compactBarenblatt {d : ℕ} {p b : ℝ}
    (hd : 1 ≤ d) (hp : 0 < p) (hb : 0 < b) :
    Integrable (compactBarenblatt d p b) volume := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h := (integrable_and_integral_compactKernel (d := d) (a := 0) hd
    (compactBarenblattConst_pos (d := d) hp hb) hb hp (by linarith)).1
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x‖ ^ (0 : ℝ) * (max (compactBarenblattConst d p b - b * ‖x‖ ^ 2) 0) ^ p) =
      compactBarenblatt d p b := by funext x; rw [compactBarenblatt_def, rpow_zero, one_mul]
  rwa [heq] at h

/-- Exact radial $a$-moment formula for the compactly supported Barenblatt profile. -/
theorem integral_norm_rpow_mul_compactBarenblatt {d : ℕ} {p b a : ℝ}
    (hd : 1 ≤ d) (hp : 0 < p) (hb : 0 < b) (ha : 0 ≤ a) :
    ∫ x, ‖x‖ ^ a * compactBarenblatt d p b x =
      (Real.Gamma (p + 1 + (d : ℝ) / 2) / (Real.pi ^ ((d : ℝ) / 2) * b ^ p * Real.Gamma (p + 1))) ^
          (a / ((d : ℝ) + 2 * p)) *
        (Real.Gamma (p + 1 + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + a) / 2) /
          (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p + 1 + ((d : ℝ) + a) / 2))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 2 * p + (d : ℝ) ≠ 0 := by positivity
  set L := b ^ ((d : ℝ) / 2) * Gamma (p + 1 + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma (p + 1))
  have hL : 0 < L := div_pos (mul_pos (rpow_pos_of_pos hb _) (Gamma_pos_of_pos (by positivity)))
    (mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by positivity)))
  simp_rw [compactBarenblatt_def]
  rw [(integrable_and_integral_compactKernel (d := d) (a := a) hd
      (compactBarenblattConst_pos (d := d) hp hb) hb hp (by linarith)).2,
    mul_assoc (π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)), compact_c_pow_eval hd hp hb]
  have hexpL : 2 * (((d : ℝ) + a) / 2 + p) / (2 * p + (d : ℝ)) = 1 + a / ((d : ℝ) + 2 * p) := by
    field_simp [hden]; ring
  rw [hexpL, rpow_add hL, rpow_one]
  set base := Gamma (p + 1 + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * b ^ p * Gamma (p + 1))
  have hbase_eq : base = L * b ^ (-((2 * p + (d : ℝ)) / 2)) := by
    dsimp only [base, L]; rw [rpow_neg hb.le]; field_simp; rw [← rpow_add hb]; congr 1; ring
  have hb_split : (b ^ (((d : ℝ) + a) / 2))⁻¹ =
      (b ^ (-((2 * p + (d : ℝ)) / 2))) ^ (a / ((d : ℝ) + 2 * p)) * b ^ (-((d : ℝ) / 2)) := by
    rw [← rpow_neg hb.le, ← rpow_mul hb.le, ← rpow_add hb]; congr 1; field_simp [hden]; ring
  rw [hbase_eq, mul_rpow hL.le (rpow_nonneg hb.le _), hb_split]
  dsimp only [L]; rw [rpow_neg hb.le]; field_simp
  rw [← rpow_add hb, add_neg_cancel, rpow_zero]

/-- Unit-mass normalization of the compactly supported Barenblatt density. -/
theorem integral_compactBarenblatt_eq_one {d : ℕ} {p b : ℝ}
    (hd : 1 ≤ d) (hp : 0 < p) (hb : 0 < b) :
    ∫ x, compactBarenblatt d p b x = 1 := by
  have h := integral_norm_rpow_mul_compactBarenblatt (d := d) (p := p) (b := b) (a := 0)
    hd hp hb le_rfl
  simp only [rpow_zero, one_mul, zero_div, add_zero] at h; rw [h]; field_simp

/-- Second moment of the compactly supported Barenblatt profile for $p > 0$ and $b > 0$. -/
theorem integral_compactBarenblatt_secondMoment {d : ℕ} {p b : ℝ}
    (hd : 1 ≤ d) (hp : 0 < p) (hb : 0 < b) :
    ∫ x, ‖x‖ ^ 2 * compactBarenblatt d p b x =
      (Real.Gamma (p + 1 + (d : ℝ) / 2) / (Real.pi ^ ((d : ℝ) / 2) * b ^ p * Real.Gamma (p + 1))) ^
          (2 / ((d : ℝ) + 2 * p)) *
        ((d : ℝ) / (2 * p + 2 + (d : ℝ))) := by
  have h := integral_norm_rpow_mul_compactBarenblatt (d := d) (p := p) (b := b) (a := 2)
    hd hp hb (by norm_num)
  simp only [rpow_two] at h; rw [h]; congr 1
  rw [show p + 1 + ((d : ℝ) + 2) / 2 = (p + 1 + (d : ℝ) / 2) + 1 by ring,
    show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring,
    Gamma_add_one (by positivity), Gamma_add_one (by positivity)]; field_simp

/-- Second moment along the curve of constant scaling exponent $0 < \alpha < 1/2$. -/
theorem integral_compactBarenblatt_secondMoment_of_alpha {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / 2) :
    let m := barenblattExponentOfAlpha d α
    let p := 1 / (m - 1)
    let b := (m - 1) / (2 * m)
    let β := 1 - 2 * α
    ∫ x, ‖x‖ ^ 2 * compactBarenblatt d p b x =
      Real.pi ^ (-(d : ℝ) * (m - 1) * α) * b ^ (-2 * α) *
        (Real.Gamma (1 + (d : ℝ) / (2 * β)) /
          Real.Gamma (1 + (d : ℝ) * α / β)) ^ (2 * β / (d : ℝ)) *
        (β * (d : ℝ) / ((d : ℝ) + 2 * β)) := by
  intro m p b β
  obtain ⟨_, hp_pos, hb_pos, hm1, hp_eq, hd2p, hp1, hp1d, _⟩ := compact_alpha_params hd hα0 hα
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h12α : 1 - 2 * α ≠ 0 := by linarith
  have hexp : 2 / ((d : ℝ) + 2 * p) = 2 * β / (d : ℝ) := by
    dsimp only [β, p, m]; rw [hd2p]; field_simp [hd0, h12α]
  have hrat : (d : ℝ) / (2 * p + 2 + (d : ℝ)) = β * (d : ℝ) / ((d : ℝ) + 2 * β) := by
    dsimp only [β, p, m]
    rw [show 2 * (1 / (barenblattExponentOfAlpha d α - 1)) + 2 + (d : ℝ) =
      (d : ℝ) + 2 * (1 / (barenblattExponentOfAlpha d α - 1)) + 2 by ring, hd2p]
    field_simp [h12α]
  have hbase_split : Gamma (p + 1 + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * b ^ p * Gamma (p + 1)) =
      (π ^ ((d : ℝ) / 2))⁻¹ * (b ^ p)⁻¹ * (Gamma (p + 1 + (d : ℝ) / 2) / Gamma (p + 1)) := by ring
  rw [integral_compactBarenblatt_secondMoment hd hp_pos hb_pos, hbase_split, hexp,
    mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    inv_rpow (rpow_nonneg pi_nonneg _), ← rpow_mul pi_nonneg, ← rpow_neg pi_nonneg,
    inv_rpow (rpow_nonneg hb_pos.le _), ← rpow_mul hb_pos.le, ← rpow_neg hb_pos.le, hrat]
  congr 1
  · congr 1
    · congr 1
      · congr 1; dsimp only [β, m]; rw [hm1]; field_simp [hd0, hα0.ne', h12α]
      · congr 1; dsimp only [β, p, m]; rw [hp_eq]; field_simp [hd0, show 1 - α * 2 ≠ 0 by linarith]
    · dsimp only [β, p, m]; rw [hp1d, hp1]

/-- Second moment of the compactly supported Barenblatt profile for fixed $m > 1$. -/
theorem integral_compactBarenblatt_secondMoment_fixedExponent {d : ℕ} {m : ℝ}
    (hd : 1 ≤ d) (hm : 1 < m) :
    let p := 1 / (m - 1)
    let b := (m - 1) / (2 * m)
    ∫ x, ‖x‖ ^ 2 * compactBarenblatt d p b x =
      (Real.Gamma (p + 1 + (d : ℝ) / 2) / (Real.pi ^ ((d : ℝ) / 2) * b ^ p * Real.Gamma (p + 1))) ^
          (2 / ((d : ℝ) + 2 * p)) *
        ((d : ℝ) / (2 * p + 2 + (d : ℝ))) := by
  intro p b; have hm1 := sub_pos.mpr hm
  exact integral_compactBarenblatt_secondMoment hd (one_div_pos.mpr hm1)
    (div_pos hm1 (mul_pos two_pos (zero_lt_one.trans hm)))

/-- Exact $L^m$ integral of the compactly supported Barenblatt density. -/
theorem integral_compactBarenblatt_rpow {d : ℕ} {p b m : ℝ}
    (hd : 1 ≤ d) (hp : 0 < p) (hb : 0 < b) (hm : 0 < m) :
    ∫ x, (compactBarenblatt d p b x) ^ m =
      (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p * m + 1 + (d : ℝ) / 2)) *
        (Real.Gamma (p * m + 1) / Real.Gamma (p + 1)) *
        (b ^ ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2) *
          (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p + 1))) ^
          (2 * p * (m - 1) / (2 * p + (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 2 * p + (d : ℝ) ≠ 0 := by positivity
  set c := compactBarenblattConst d p b
  have hrew : ∀ x : EuclideanSpace ℝ (Fin d),
      (compactBarenblatt d p b x) ^ m = ‖x‖ ^ (0 : ℝ) * (max (c - b * ‖x‖ ^ 2) 0) ^ (p * m) :=
    fun x ↦ by rw [compactBarenblatt_def, rpow_zero, one_mul, ← rpow_mul (le_max_right _ _)]
  simp_rw [hrew]
  rw [(integrable_and_integral_compactKernel (d := d) (a := 0) hd
      (compactBarenblattConst_pos (d := d) hp hb) hb (mul_pos hp hm) (by linarith)).2,
    add_zero, mul_assoc (π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)), compact_c_pow_eval hd hp hb]
  set L := b ^ ((d : ℝ) / 2) * Gamma (p + 1 + (d : ℝ) / 2) / (π ^ ((d : ℝ) / 2) * Gamma (p + 1))
  have hL : 0 < L := div_pos (mul_pos (rpow_pos_of_pos hb _) (Gamma_pos_of_pos (by positivity)))
    (mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by positivity)))
  have hexpL : 2 * ((d : ℝ) / 2 + p * m) / (2 * p + (d : ℝ)) =
      1 + 2 * p * (m - 1) / (2 * p + (d : ℝ)) := by field_simp [hden]; ring
  rw [hexpL, rpow_add hL, rpow_one]
  have hL_form : L = b ^ ((d : ℝ) / 2) / π ^ ((d : ℝ) / 2) *
      (Gamma (p + 1 + (d : ℝ) / 2) / Gamma (p + 1)) := by dsimp only [L]; ring
  rw [hL_form]; field_simp

/-- Exact $L^m$ integral along the curve of constant scaling exponent $0 < \alpha < 1/2$. -/
theorem integral_compactBarenblatt_rpow_of_alpha {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / 2) :
    let m := barenblattExponentOfAlpha d α
    let p := 1 / (m - 1)
    let b := (m - 1) / (2 * m)
    let β := 1 - 2 * α
    ∫ x, (compactBarenblatt d p b x) ^ m =
      (b / Real.pi) ^ ((d : ℝ) * (m - 1) * α) *
        (Real.Gamma (1 + (d : ℝ) / (2 * β)) /
          Real.Gamma (1 + (d : ℝ) * α / β)) ^ (2 * β / (d : ℝ)) *
        ((2 * (d : ℝ) * α + 2 * β) / ((d : ℝ) + 2 * β)) := by
  intro m p b β
  obtain ⟨hm_pos, hp_pos, hb_pos, hm1, hp_eq, h2pd', hp1, hp1d, hpm_step⟩ :=
    compact_alpha_params hd hα0 hα
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_pos : 0 < 1 - 2 * α := by linarith
  have hexp : 2 * p * (m - 1) / (2 * p + (d : ℝ)) = 2 * β / (d : ℝ) := by
    dsimp only [β, p, m]
    rw [show 2 * (1 / (barenblattExponentOfAlpha d α - 1)) + (d : ℝ) =
      (d : ℝ) + 2 * (1 / (barenblattExponentOfAlpha d α - 1)) by ring, h2pd', hp_eq, hm1]
    field_simp [hd0, hα0.ne', hβ_pos.ne']
  have hΓrat : (Gamma (p + 1 + (d : ℝ) / 2) / Gamma (p * m + 1 + (d : ℝ) / 2)) *
      (Gamma (p * m + 1) / Gamma (p + 1)) = (2 * (d : ℝ) * α + 2 * β) / ((d : ℝ) + 2 * β) := by
    dsimp only [β, p, m]
    rw [hpm_step, Gamma_add_one (by positivity),
      show 1 / (barenblattExponentOfAlpha d α - 1) + 1 + 1 + (d : ℝ) / 2 =
        (1 / (barenblattExponentOfAlpha d α - 1) + 1 + (d : ℝ) / 2) + 1 by ring,
      Gamma_add_one (by positivity), hp1d, hp1]
    field_simp [hβ_pos.ne']; ring
  rw [integral_compactBarenblatt_rpow hd hp_pos hb_pos hm_pos, hexp, hΓrat,
    ← div_rpow hb_pos.le pi_nonneg,
    mul_rpow (rpow_nonneg (div_nonneg hb_pos.le pi_nonneg) _) (by positivity),
    ← rpow_mul (div_nonneg hb_pos.le pi_nonneg), mul_comm ((2 * (d : ℝ) * α + 2 * β) / _)]
  congr 1
  · congr 1
    · congr 1; dsimp only [β, m]; rw [hm1]; field_simp [hd0, hα0.ne', hβ_pos.ne']
    · dsimp only [β, p, m]; rw [hp1d, hp1]

/-- Exact $L^m$ integral of the compactly supported Barenblatt density for fixed $m > 1$. -/
theorem integral_compactBarenblatt_rpow_fixedExponent {d : ℕ} {m : ℝ}
    (hd : 1 ≤ d) (hm : 1 < m) :
    let p := 1 / (m - 1)
    let b := (m - 1) / (2 * m)
    ∫ x, (compactBarenblatt d p b x) ^ m =
      (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p * m + 1 + (d : ℝ) / 2)) *
        (Real.Gamma (p * m + 1) / Real.Gamma (p + 1)) *
        (b ^ ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2) *
          (Real.Gamma (p + 1 + (d : ℝ) / 2) / Real.Gamma (p + 1))) ^
          (2 * p * (m - 1) / (2 * p + (d : ℝ))) := by
  intro p b; have hm0 := zero_lt_one.trans hm; have hm1 := sub_pos.mpr hm
  exact integral_compactBarenblatt_rpow hd (one_div_pos.mpr hm1)
    (div_pos hm1 (mul_pos two_pos hm0)) hm0

end Papers.arxiv_2503_11770
end
