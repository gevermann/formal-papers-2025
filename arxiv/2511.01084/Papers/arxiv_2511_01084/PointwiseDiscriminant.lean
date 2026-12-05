module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Gjokaj, David Kalaj, Djordjije
   Vujadinovic, "On generalized M. Riesz conjugate function theorem for harmonic mappings",
   arXiv:2511.01084, https://arxiv.org/abs/2511.01084. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2511_01084.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Master Discriminant Inequalities for `arXiv:2511.01084`

This module proves the tangent, power-tangent, and strict/non-strict master discriminant
inequalities used to close the quadratic majorization step in Theorem 1.4:
- `tan_sq_bound`, `low_p_c_const_bound`, `rpow_tangent_bound`;
- `master_discriminant_lt` and `master_discriminant_ineq`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2511_01084

open Real Set

public section

/-! ### Private analytic helpers -/

private lemma hasDerivAt_fadd {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun u ↦ f u + g u) (f' + g') x :=
  (hf.add hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (Pi.add_apply f g u).symm)

private lemma hasDerivAt_fsub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun u ↦ f u - g u) (f' - g') x :=
  (hf.sub hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (Pi.sub_apply f g u).symm)

private lemma hasDerivAt_fneg {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u ↦ -f u) (-f') x :=
  hf.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (Pi.neg_apply f u).symm)

private lemma hasDerivAt_fmul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun u ↦ f u * g u) (f' * g x + f x * g') x :=
  (hf.mul hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (Pi.mul_apply f g u).symm)

private lemma hasDerivAt_fpow {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun u ↦ f u ^ n) (↑n * f x ^ (n - 1) * f') x :=
  (hf.pow n).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ (Pi.pow_apply f n u).symm)

private lemma hasDerivAt_fcomp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u ↦ g (f u)) (g' * f') x :=
  (hg.comp x hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma cos_pi_div_pos' {p : ℝ} (hp : 2 < p) : 0 < Real.cos (Real.pi / p) := by
  apply Real.cos_pos_of_mem_Ioo
  refine ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by linarith : (0 : ℝ) < p)], ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  nlinarith [Real.pi_pos]

private lemma sin_pi_div_pos' {p : ℝ} (hp : 2 ≤ p) : 0 < Real.sin (Real.pi / p) := by
  apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

private lemma mono_nonneg_of_deriv {f f' : ℝ → ℝ} {a x : ℝ} (hax : a ≤ x)
    (hf : ∀ t ∈ Icc a x, HasDerivAt f (f' t) t) (hnonneg : ∀ t ∈ Icc a x, 0 ≤ f' t) :
    f a ≤ f x := by
  have hmono : MonotoneOn f (Icc a x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a x)
    · exact fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf t (Ioo_subset_Icc_self ht)).deriv]
      exact hnonneg t (Ioo_subset_Icc_self ht)
  exact hmono (left_mem_Icc.mpr hax) (right_mem_Icc.mpr hax) hax

private lemma anti_nonpos_of_deriv {f f' : ℝ → ℝ} {a x : ℝ} (hax : a ≤ x)
    (hf : ∀ t ∈ Icc a x, HasDerivAt f (f' t) t) (hnonpos : ∀ t ∈ Icc a x, f' t ≤ 0) :
    f x ≤ f a := by
  have h := mono_nonneg_of_deriv hax (fun t ht ↦ hasDerivAt_fneg (hf t ht))
    (fun t ht ↦ by linarith [hnonpos t ht])
  linarith

private lemma strict_concave_pos_of_endpoints {f f' f'' : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hax : a < x) (hxb : x < b)
    (hfa : f a = 0) (hfb : f b = 0)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Ioo a b, f'' t < 0) :
    0 < f x := by
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hf'_anti : StrictAntiOn f' (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    · exact fun t ht ↦ (hf' t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf' t (Ioo_subset_Icc_self ht)).deriv]
      exact hf'' t ht
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_zero hab hf_cont (by rw [hfa, hfb])
    (fun t ht ↦ hf t (Ioo_subset_Icc_self ht))
  rcases le_or_gt x c with hxc | hcx
  · have hstrict : StrictMonoOn f (Icc a c) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a c)
      · exact hf_cont.mono (Icc_subset_Icc_right hc.2.le)
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hf t ⟨ht.1.le, ht.2.le.trans hc.2.le⟩).deriv]
        have := hf'_anti ⟨ht.1.le, ht.2.le.trans hc.2.le⟩ ⟨hc.1.le, hc.2.le⟩ ht.2
        linarith
    have := hstrict (left_mem_Icc.mpr hc.1.le) ⟨hax.le, hxc⟩ hax
    linarith
  · have hstrict : StrictAntiOn f (Icc c b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc c b)
      · exact hf_cont.mono (Icc_subset_Icc_left hc.1.le)
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hf t ⟨hc.1.le.trans ht.1.le, ht.2.le⟩).deriv]
        have := hf'_anti ⟨hc.1.le, hc.2.le⟩ ⟨hc.1.le.trans ht.1.le, ht.2.le⟩ ht.1
        linarith
    have := hstrict ⟨hcx.le, hxb.le⟩ (right_mem_Icc.mpr hc.2.le) hxb
    linarith

private lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht ↦ by
    have := mono_nonneg_of_deriv ht
      (f := fun u ↦ Real.cos u - (1 - u ^ 2 / 2))
      (f' := fun u ↦ u - Real.sin u)
      (fun u _ ↦ by
        convert hasDerivAt_fsub (Real.hasDerivAt_cos u)
          (hasDerivAt_fsub (hasDerivAt_const u (1 : ℝ)) ((hasDerivAt_pow 2 u).div_const 2)) using 1
        norm_num; ring)
      (fun u hu ↦ by linarith [Real.sin_le hu.1])
    simpa using this
  have := mono_nonneg_of_deriv hx
    (f := fun u ↦ Real.sin u - (u - u ^ 3 / 6))
    (f' := fun u ↦ Real.cos u - (1 - u ^ 2 / 2))
    (fun u _ ↦ by
      convert hasDerivAt_fsub (Real.hasDerivAt_sin u)
        (hasDerivAt_fsub (hasDerivAt_id' u) ((hasDerivAt_pow 3 u).div_const 6)) using 1
      norm_num; ring)
    (fun u hu ↦ by linarith [h1 u hu.1])
  simpa using this

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := mono_nonneg_of_deriv hx
    (f := fun u ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
    (f' := fun u ↦ Real.sin u - (u - u ^ 3 / 6))
    (fun u _ ↦ by
      convert hasDerivAt_fsub
        (hasDerivAt_fadd
          (hasDerivAt_fsub (hasDerivAt_const u (1 : ℝ)) ((hasDerivAt_pow 2 u).div_const 2))
          ((hasDerivAt_pow 4 u).div_const 24))
        (Real.hasDerivAt_cos u) using 1
      norm_num; ring)
    (fun u hu ↦ by linarith [sin_ge_sub_cube hu.1])
  simpa using this

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := mono_nonneg_of_deriv hx
    (f := fun u ↦ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
    (f' := fun u ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
    (fun u _ ↦ by
      convert hasDerivAt_fsub
        (hasDerivAt_fadd
          (hasDerivAt_fsub (hasDerivAt_id' u) ((hasDerivAt_pow 3 u).div_const 6))
          ((hasDerivAt_pow 5 u).div_const 120))
        (Real.hasDerivAt_sin u) using 1
      norm_num; ring)
    (fun u hu ↦ by linarith [cos_le_taylor4 hu.1])
  simpa using this

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have := mono_nonneg_of_deriv hx
    (f := fun u ↦ Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
    (f' := fun u ↦ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
    (fun u _ ↦ by
      convert hasDerivAt_fsub (Real.hasDerivAt_cos u)
        (hasDerivAt_fsub
          (hasDerivAt_fadd
            (hasDerivAt_fsub (hasDerivAt_const u (1 : ℝ)) ((hasDerivAt_pow 2 u).div_const 2))
            ((hasDerivAt_pow 4 u).div_const 24))
          ((hasDerivAt_pow 6 u).div_const 720)) using 1
      norm_num; ring)
    (fun u hu ↦ by linarith [sin_le_taylor5 hu.1])
  simpa using this

private lemma cos_sq_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ^ 2 ≤ 1 - x ^ 2 + x ^ 4 / 3 := by
  have h2 := cos_le_taylor4 (show 0 ≤ 2 * x by linarith)
  have hcos : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
  linarith

private lemma exp_neg_ge_pade {t : ℝ} (ht : 0 ≤ t) :
    (2 - t) / (2 + t) ≤ Real.exp (-t) := by
  rw [div_le_iff₀ (by linarith)]
  have h := mono_nonneg_of_deriv ht
    (f := fun u ↦ (2 + u) * Real.exp (-u) - (2 - u))
    (f' := fun u ↦ 1 - (1 + u) * Real.exp (-u))
    (fun u _ ↦ by
      have hexp : HasDerivAt (fun v ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
        convert (hasDerivAt_neg u).exp using 1; ring
      convert hasDerivAt_fsub
        (hasDerivAt_fmul (hasDerivAt_fadd (hasDerivAt_const u (2 : ℝ)) (hasDerivAt_id' u)) hexp)
        (hasDerivAt_fsub (hasDerivAt_const u (2 : ℝ)) (hasDerivAt_id' u)) using 1
      ring)
    (fun u _ ↦ by
      have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-u)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith)
  simp only [add_zero, neg_zero, Real.exp_zero, mul_one, sub_zero, sub_self] at h
  linarith

private lemma one_sub_exp_neg_div_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x)) / x ≤ 2 / (2 + x) := by
  have hp := exp_neg_ge_pade hx.le
  rw [div_le_iff₀ hx]
  have hpos : (0 : ℝ) < 2 + x := by linarith
  have : 1 - (2 - x) / (2 + x) = 2 * x / (2 + x) := by field_simp; ring
  have hle : 1 - Real.exp (-x) ≤ 2 * x / (2 + x) := by linarith
  have hmul : 2 / (2 + x) * x = 2 * x / (2 + x) := by ring
  linarith

private lemma one_sub_exp_neg_div_le_quad {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 4) :
    (1 - Real.exp (-x)) / x ≤ 16 / (4 + x) ^ 2 := by
  have hp := exp_neg_ge_pade (show 0 ≤ x / 2 by linarith)
  have h0 : 0 ≤ (2 - x / 2) / (2 + x / 2) := div_nonneg (by linarith) (by linarith)
  have hsq : ((2 - x / 2) / (2 + x / 2)) ^ 2 ≤ Real.exp (-x) := by
    have h1 := pow_le_pow_left₀ h0 hp 2
    have h2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  have halg : 1 - ((2 - x / 2) / (2 + x / 2)) ^ 2 = 16 * x / (4 + x) ^ 2 := by
    have h1 : (2 + x / 2 : ℝ) ≠ 0 := by linarith
    have h2 : (4 + x : ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [div_le_iff₀ hx]
  have hmul : 16 / (4 + x) ^ 2 * x = 16 * x / (4 + x) ^ 2 := by ring
  linarith

private lemma sinh_ge_self {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have := mono_nonneg_of_deriv hu
    (f := fun t ↦ Real.sinh t - t)
    (f' := fun t ↦ Real.cosh t - 1)
    (fun t _ ↦ hasDerivAt_fsub (Real.hasDerivAt_sinh t) (hasDerivAt_id' t))
    (fun t _ ↦ by linarith [Real.one_le_cosh t])
  simpa using this

private lemma sinh_mul_le {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : 0 ≤ u) :
    Real.sinh (α * u) ≤ α * Real.sinh u := by
  have := mono_nonneg_of_deriv hu
    (f := fun t ↦ α * Real.sinh t - Real.sinh (α * t))
    (f' := fun t ↦ α * (Real.cosh t - Real.cosh (α * t)))
    (fun t _ ↦ by
      have hc : HasDerivAt (fun v ↦ Real.sinh (α * v)) (Real.cosh (α * t) * α) t := by
        convert ((hasDerivAt_id' t).const_mul α).sinh using 1; ring
      convert hasDerivAt_fsub ((Real.hasDerivAt_sinh t).const_mul α) hc using 1
      ring)
    (fun t ht ↦ by
      apply mul_nonneg hα0
      have hle : α * t ≤ t := by nlinarith [ht.1]
      have hge : 0 ≤ α * t := mul_nonneg hα0 ht.1
      have hcosh : Real.cosh (α * t) ≤ Real.cosh t := by
        rw [Real.cosh_le_cosh, abs_of_nonneg hge, abs_of_nonneg ht.1]
        exact hle
      linarith)
  simpa using this


/-! ### Item 7: Elementary one-variable inequalities for the main pointwise bound -/

private lemma tan_sq_fn_anti :
    AntitoneOn (fun p : ℝ ↦ (p - 2) * Real.tan (Real.pi / p) ^ 2) (Ioi 2) := by
  have hsin_aux : ∀ q ∈ Ioo 0 (Real.pi / 2),
      0 < 4 * q - 8 * q ^ 2 / Real.pi - Real.sin (2 * q) := by
    intro q hq
    refine strict_concave_pos_of_endpoints (a := 0) (b := Real.pi / 2)
      (f := fun t ↦ 4 * t - 8 * t ^ 2 / Real.pi - Real.sin (2 * t))
      (f' := fun t ↦ 4 - 16 * t / Real.pi - 2 * Real.cos (2 * t))
      (f'' := fun t ↦ -(16 / Real.pi) + 4 * Real.sin (2 * t))
      (by positivity) hq.1 hq.2 (by simp) ?_ ?_ ?_ ?_
    · have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [h1, Real.sin_pi]; field_simp; ring
    · intro t _
      have h2t : HasDerivAt (fun v ↦ Real.sin (2 * v)) (Real.cos (2 * t) * 2) t := by
        convert ((hasDerivAt_id' t).const_mul 2).sin using 1; ring
      convert hasDerivAt_fsub
        (hasDerivAt_fsub ((hasDerivAt_id' t).const_mul 4)
          (((hasDerivAt_pow 2 t).const_mul 8).div_const Real.pi))
        h2t using 1
      norm_num; ring
    · intro t _
      have h2t : HasDerivAt (fun v ↦ Real.cos (2 * v)) (-Real.sin (2 * t) * 2) t := by
        convert ((hasDerivAt_id' t).const_mul 2).cos using 1; ring
      convert hasDerivAt_fsub
        (hasDerivAt_fsub (hasDerivAt_const t (4 : ℝ))
          (((hasDerivAt_id' t).const_mul 16).div_const Real.pi))
        (h2t.const_mul 2) using 1
      ring
    · intro t _
      have h4 : 4 < 16 / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
      have hsin1 : Real.sin (2 * t) ≤ 1 := Real.sin_le_one _
      linarith
  have hderiv : ∀ p ∈ Ioi (2 : ℝ),
      HasDerivAt (fun v ↦ (v - 2) * Real.tan (Real.pi / v) ^ 2)
        (Real.tan (Real.pi / p) / (2 * Real.cos (Real.pi / p) ^ 2) *
          (Real.sin (2 * (Real.pi / p)) - 4 * (Real.pi / p) +
            8 * (Real.pi / p) ^ 2 / Real.pi)) p := by
    intro p hp
    have hp0 : 0 < p := by linarith [mem_Ioi.mp hp]
    have hcos : 0 < Real.cos (Real.pi / p) := cos_pi_div_pos' hp
    have hinv : HasDerivAt (fun v ↦ Real.pi / v) (-Real.pi / p ^ 2) p := by
      have h1 : HasDerivAt (fun v ↦ Real.pi * v⁻¹) (Real.pi * -(p ^ 2)⁻¹) p :=
        (hasDerivAt_inv hp0.ne').const_mul Real.pi
      convert h1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ (div_eq_mul_inv Real.pi v)) using 1
      ring
    have htan : HasDerivAt (fun v ↦ Real.tan (Real.pi / v))
        ((-Real.pi / p ^ 2) / Real.cos (Real.pi / p) ^ 2) p := by
      convert hasDerivAt_fcomp (Real.hasDerivAt_tan hcos.ne') hinv using 1
      ring
    have htan2 : HasDerivAt (fun v ↦ Real.tan (Real.pi / v) ^ 2)
        (2 * Real.tan (Real.pi / p) * ((-Real.pi / p ^ 2) / Real.cos (Real.pi / p) ^ 2)) p := by
      convert hasDerivAt_fpow htan 2 using 1
      norm_num
    have hmul := hasDerivAt_fmul
      (hasDerivAt_fsub (hasDerivAt_id' p) (hasDerivAt_const p (2 : ℝ))) htan2
    convert hmul using 1
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hcos_ne : Real.cos (Real.pi / p) ≠ 0 := hcos.ne'
    have hp_ne : p ≠ 0 := hp0.ne'
    field_simp; ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 2)
  · exact fun p hp ↦ (hderiv p hp).continuousAt.continuousWithinAt
  · exact fun p hp ↦ (hderiv p (interior_subset hp)).differentiableAt.differentiableWithinAt
  · intro p hp
    rw [interior_Ioi] at hp
    rw [(hderiv p hp).deriv]
    have hq : Real.pi / p ∈ Ioo 0 (Real.pi / 2) := by
      refine ⟨div_pos Real.pi_pos (by linarith [mem_Ioi.mp hp]), ?_⟩
      rw [div_lt_div_iff₀ (by linarith [mem_Ioi.mp hp]) (by positivity)]
      nlinarith [Real.pi_pos, mem_Ioi.mp hp]
    have htan_pos : 0 < Real.tan (Real.pi / p) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (sin_pi_div_pos' (le_of_lt hp)) (cos_pi_div_pos' hp)
    have hcos_pos : 0 < Real.cos (Real.pi / p) := cos_pi_div_pos' hp
    have hneg := hsin_aux (Real.pi / p) hq
    have hpos : 0 < Real.tan (Real.pi / p) / (2 * Real.cos (Real.pi / p) ^ 2) := by positivity
    nlinarith

/-- Tangent squared bound `(p - 2) * tan(π / p) ^ 2 ≤ 4` for `p ≥ 11 / 4`. -/
theorem tan_sq_bound {p : ℝ} (hp : 11 / 4 ≤ p) :
    (p - 2) * Real.tan (Real.pi / p) ^ 2 ≤ 4 := by
  have hanti := tan_sq_fn_anti (show (11 / 4 : ℝ) ∈ Ioi 2 by norm_num)
    (mem_Ioi.mpr (by linarith)) hp
  dsimp only at hanti
  set x := 3 * Real.pi / 22
  have hx_lo : (0.428 : ℝ) < x := by
    simp only [x]; linarith [Real.pi_gt_d4]
  have hx_hi : x < 0.43 := by
    simp only [x]; linarith [Real.pi_lt_d4]
  have hsin_x : (0.41 : ℝ) < Real.sin x := by
    have h1 := sin_ge_sub_cube (show 0 ≤ x by linarith)
    nlinarith [sq_nonneg x]
  have hsin_pos : 0 < Real.sin x := by linarith
  have h411 : Real.pi / (11 / 4 : ℝ) = Real.pi / 2 - x := by simp only [x]; ring
  have htan_eq : Real.tan (Real.pi / (11 / 4 : ℝ)) ^ 2 = (1 - Real.sin x ^ 2) / Real.sin x ^ 2 := by
    rw [h411, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, div_pow]
    congr 1
    linarith [Real.sin_sq_add_cos_sq x]
  have hval : ((11 / 4 : ℝ) - 2) * Real.tan (Real.pi / (11 / 4 : ℝ)) ^ 2 ≤ 4 := by
    rw [htan_eq]
    have hden : 0 < Real.sin x ^ 2 := sq_pos_of_pos hsin_pos
    rw [show ((11 / 4 : ℝ) - 2) * ((1 - Real.sin x ^ 2) / Real.sin x ^ 2) =
      (3 / 4 * (1 - Real.sin x ^ 2)) / Real.sin x ^ 2 by ring]
    rw [div_le_iff₀ hden]
    nlinarith only [hsin_x, hsin_pos]
  linarith

private lemma c_const_ratio_bound_aux {p c : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4)
    (hc0 : 0 ≤ c) (hpoly : ∀ x ∈ Icc (0 : ℝ) (Real.pi / 2 - Real.pi / p),
      c * (2 / Real.pi ^ 2) * (1 - x ^ 2 + x ^ 4 / 3) ≤
        (1 - x ^ 2 / 6) * ((1 - 2 / Real.pi) - x / 2 + (1 / Real.pi - 1 / 6) * x ^ 2 +
          x ^ 3 / 25 - 2 * x ^ 4 / (25 * Real.pi))) :
    c * ((p - 2) ^ 2 * Real.sin (Real.pi / p) ^ 2 / (2 * p ^ 2)) ≤
      Real.cos (Real.pi / p) * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) := by
  set x := Real.pi / 2 - Real.pi / p
  have hp0 : 0 < p := by linarith
  have hx0 : 0 ≤ x := by
    simp only [x, sub_nonneg]
    rw [div_le_div_iff₀ hp0 (by norm_num)]
    nlinarith only [Real.pi_pos, hp2]
  have hx4 : x ≤ Real.pi / 4 := by
    simp only [x]
    have : Real.pi / 4 ≤ Real.pi / p := by
      rw [div_le_div_iff₀ (by norm_num) hp0]; nlinarith only [Real.pi_pos, hp4]
    linarith
  have hx_lt : x ≤ 0.79 := by linarith [Real.pi_lt_d4]
  have hcos_p : Real.cos (Real.pi / p) = Real.sin x := by
    rw [show Real.pi / p = Real.pi / 2 - x by simp only [x]; ring, Real.cos_pi_div_two_sub]
  have hsin_p : Real.sin (Real.pi / p) = Real.cos x := by
    rw [show Real.pi / p = Real.pi / 2 - x by simp only [x]; ring, Real.sin_pi_div_two_sub]
  have hp2_ratio : (p - 2) / p = 2 * x / Real.pi := by
    simp only [x]; field_simp
  have h2p_ratio : 2 / p = 1 - 2 * x / Real.pi := by
    simp only [x]; field_simp; ring
  have hlhs :
      (p - 2) ^ 2 * Real.sin (Real.pi / p) ^ 2 / (2 * p ^ 2) =
        2 * x ^ 2 * Real.cos x ^ 2 / Real.pi ^ 2 := by
    rw [hsin_p, show (p - 2) ^ 2 * Real.cos x ^ 2 / (2 * p ^ 2) =
      ((p - 2) / p) ^ 2 * Real.cos x ^ 2 / 2 by ring, hp2_ratio]
    ring
  have hrhs :
      Real.cos (Real.pi / p) * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) =
        Real.sin x * (-1 + Real.sin x + (1 - 2 * x / Real.pi) * Real.cos x) := by
    rw [hcos_p, hsin_p, show 2 * Real.cos x / p = (2 / p) * Real.cos x by ring, h2p_ratio]
  rw [hlhs, hrhs]
  have hsin_lb : x - x ^ 3 / 6 ≤ Real.sin x := sin_ge_sub_cube hx0
  have hcos_lb : 1 - x ^ 2 / 2 + x ^ 4 / 25 ≤ Real.cos x := by
    have h6 := cos_ge_taylor6 hx0
    have hrest : x ^ 6 / 720 ≤ (1 / 24 - 1 / 25) * x ^ 4 := by
      have hx2 : x ^ 2 ≤ 0.79 ^ 2 := by nlinarith only [hx0, hx_lt]
      have hx4' : 0 ≤ x ^ 4 := by positivity
      have hx6 : x ^ 6 = x ^ 4 * x ^ 2 := by ring
      nlinarith only [hx2, hx4', hx6]
    linarith only [h6, hrest]
  have h1m : 0 ≤ 1 - 2 * x / Real.pi := by
    rw [← h2p_ratio]; positivity
  have hbrack :
      x * ((1 - 2 / Real.pi) - x / 2 + (1 / Real.pi - 1 / 6) * x ^ 2 +
          x ^ 3 / 25 - 2 * x ^ 4 / (25 * Real.pi)) ≤
        -1 + Real.sin x + (1 - 2 * x / Real.pi) * Real.cos x := by
    have hmul : (1 - 2 * x / Real.pi) * (1 - x ^ 2 / 2 + x ^ 4 / 25) ≤
        (1 - 2 * x / Real.pi) * Real.cos x :=
      mul_le_mul_of_nonneg_left hcos_lb h1m
    have hexp :
        x * ((1 - 2 / Real.pi) - x / 2 + (1 / Real.pi - 1 / 6) * x ^ 2 +
            x ^ 3 / 25 - 2 * x ^ 4 / (25 * Real.pi)) =
          -1 + (x - x ^ 3 / 6) + (1 - 2 * x / Real.pi) * (1 - x ^ 2 / 2 + x ^ 4 / 25) := by ring
    linarith only [hsin_lb, hmul, hexp]
  have hsin_lb_nonneg : 0 ≤ x - x ^ 3 / 6 := by nlinarith only [hx0, hx_lt, sq_nonneg x]
  have hbrack_nonneg : 0 ≤ x * ((1 - 2 / Real.pi) - x / 2 + (1 / Real.pi - 1 / 6) * x ^ 2 +
      x ^ 3 / 25 - 2 * x ^ 4 / (25 * Real.pi)) := by
    have hp_ineq := hpoly x ⟨hx0, le_rfl⟩
    have h1x : 0 ≤ 1 - x ^ 2 + x ^ 4 / 3 := by nlinarith only [sq_nonneg (x ^ 2 - 3 / 2)]
    have hfac : 0 < 1 - x ^ 2 / 6 := by nlinarith only [hx0, hx_lt]
    have h0 : 0 ≤ c * (2 / Real.pi ^ 2) * (1 - x ^ 2 + x ^ 4 / 3) := by positivity
    have hq : 0 ≤ (1 - 2 / Real.pi) - x / 2 + (1 / Real.pi - 1 / 6) * x ^ 2 +
        x ^ 3 / 25 - 2 * x ^ 4 / (25 * Real.pi) := by
      nlinarith only [hp_ineq, h0, hfac]
    exact mul_nonneg hx0 hq
  have hrhs_ge :
      x ^ 2 * ((1 - x ^ 2 / 6) * ((1 - 2 / Real.pi) - x / 2 + (1 / Real.pi - 1 / 6) * x ^ 2 +
          x ^ 3 / 25 - 2 * x ^ 4 / (25 * Real.pi))) ≤
        Real.sin x * (-1 + Real.sin x + (1 - 2 * x / Real.pi) * Real.cos x) := by
    have hmul := mul_le_mul hsin_lb hbrack hbrack_nonneg
      (by linarith only [hsin_lb, hsin_lb_nonneg])
    have hfac : (x - x ^ 3 / 6) * (x * ((1 - 2 / Real.pi) - x / 2 + (1 / Real.pi - 1 / 6) * x ^ 2 +
          x ^ 3 / 25 - 2 * x ^ 4 / (25 * Real.pi))) =
        x ^ 2 * ((1 - x ^ 2 / 6) * ((1 - 2 / Real.pi) - x / 2 + (1 / Real.pi - 1 / 6) * x ^ 2 +
          x ^ 3 / 25 - 2 * x ^ 4 / (25 * Real.pi))) := by ring
    linarith only [hmul, hfac]
  have hlhs_le :
      c * (2 * x ^ 2 * Real.cos x ^ 2 / Real.pi ^ 2) ≤
        x ^ 2 * (c * (2 / Real.pi ^ 2) * (1 - x ^ 2 + x ^ 4 / 3)) := by
    have hcs := cos_sq_le_taylor4 hx0
    have hcoeff : 0 ≤ c * (2 * x ^ 2 / Real.pi ^ 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcs hcoeff
    convert h1 using 1 <;> ring
  have hmid := mul_le_mul_of_nonneg_left (hpoly x ⟨hx0, le_rfl⟩) (sq_nonneg x)
  linarith only [hlhs_le, hmid, hrhs_ge]

/-- Lower bound for `cos(π / p) * (-1 + cos(π / p) + 2 sin(π / p) / p)` when `2 ≤ p ≤ 11 / 4`. -/
theorem low_p_c_const_bound {p : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 11 / 4) :
    (p - 2) ^ 2 * Real.sin (Real.pi / p) ^ 2 / (2 * p ^ 2) ≤
      Real.cos (Real.pi / p) *
        (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) := by
  have h := c_const_ratio_bound_aux (c := 1) hp2 (by linarith) (by norm_num) ?_
  · simpa using h
  · intro x hx
    have hx_hi : x ≤ 0.43 := by
      have h1 : Real.pi / 2 - Real.pi / p ≤ 3 * Real.pi / 22 := by
        have hp0 : 0 < p := by linarith
        have : Real.pi / (11 / 4 : ℝ) ≤ Real.pi / p := by
          rw [div_le_div_iff₀ (by norm_num) hp0]; nlinarith only [Real.pi_pos, hp4]
        linarith
      linarith [hx.2, Real.pi_lt_d4]
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hinv_lo : (0.3183 : ℝ) < 1 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith
    have hinv_hi : 1 / Real.pi < 0.31832 := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith
    set invp := 1 / Real.pi
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
    have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx.1 4
    have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx.1 6
    have hexpand :
        (1 - x ^ 2 / 6) * ((1 - 2 * invp) - x / 2 + (invp - 1 / 6) * x ^ 2 +
            x ^ 3 / 25 - 2 * x ^ 4 * invp / 25) -
          1 * (2 * invp ^ 2) * (1 - x ^ 2 + x ^ 4 / 3) =
        (1 - 2 * invp - 2 * invp ^ 2) - x / 2 +
          ((invp - 1 / 6) - (1 - 2 * invp) / 6 + 2 * invp ^ 2) * x ^ 2 +
          (1 / 25 + 1 / 12) * x ^ 3 +
          (-(2 * invp / 25) - (invp - 1 / 6) / 6 - 2 * invp ^ 2 / 3) * x ^ 4 -
          x ^ 5 / 150 + invp * x ^ 6 / 75 := by ring
    have ha0 : (0.1606 : ℝ) ≤ 1 - 2 * invp - 2 * invp ^ 2 := by
      nlinarith only [hinv_lo, hinv_hi]
    have ha2 : (0.293 : ℝ) ≤ (invp - 1 / 6) - (1 - 2 * invp) / 6 + 2 * invp ^ 2 := by
      nlinarith only [hinv_lo, hinv_hi]
    have ha4 : (-0.119 : ℝ) ≤ -(2 * invp / 25) - (invp - 1 / 6) / 6 - 2 * invp ^ 2 / 3 := by
      nlinarith only [hinv_lo, hinv_hi]
    have h45 : (-0.023 : ℝ) * x ^ 2 ≤ (-0.119) * x ^ 4 - x ^ 5 / 150 := by
      have h1 : x ^ 2 ≤ 0.43 ^ 2 := by nlinarith only [hx.1, hx_hi]
      have h2 : x ^ 3 ≤ 0.43 ^ 3 := by nlinarith only [hx.1, hx_hi, h1]
      have h4eq : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      have h5eq : x ^ 5 = x ^ 2 * x ^ 3 := by ring
      nlinarith only [hx2, h1, h2, h4eq, h5eq]
    have hcub : (0 : ℝ) ≤ 0.1606 - x / 2 + 0.27 * x ^ 2 + 0.123 * x ^ 3 := by
      have hfac : 0.1606 - x / 2 + 0.27 * x ^ 2 + 0.123 * x ^ 3 =
          0.005302361 + (0.43 - x) *
            (0.5 - 0.27 * (x + 0.43) - 0.123 * (x ^ 2 + 0.43 * x + 0.43 ^ 2)) := by
        ring
      rw [hfac]
      have hinner : 0 ≤ 0.5 - 0.27 * (x + 0.43) - 0.123 * (x ^ 2 + 0.43 * x + 0.43 ^ 2) := by
        nlinarith only [hx.1, hx_hi]
      nlinarith only [hx_hi, hinner]
    have hterm6 : 0 ≤ invp * x ^ 6 / 75 := by positivity
    have hrew : 1 * (2 / Real.pi ^ 2) * (1 - x ^ 2 + x ^ 4 / 3) =
        1 * (2 * invp ^ 2) * (1 - x ^ 2 + x ^ 4 / 3) := by simp only [invp]; ring
    have hrew2 : (1 - x ^ 2 / 6) * ((1 - 2 / Real.pi) - x / 2 + (1 / Real.pi - 1 / 6) * x ^ 2 +
          x ^ 3 / 25 - 2 * x ^ 4 / (25 * Real.pi)) =
        (1 - x ^ 2 / 6) * ((1 - 2 * invp) - x / 2 + (invp - 1 / 6) * x ^ 2 +
          x ^ 3 / 25 - 2 * x ^ 4 * invp / 25) := by simp only [invp]; ring
    rw [hrew, hrew2]
    nlinarith only [hexpand, ha0, ha2, ha4, h45, hcub, hterm6, hx2, hx3, hx4]

/-- Tangent comparison bound `s ^ (p / 2) - 1 - (p / 2) * (s - 1) ≤ p * (p - 2) / 8 * ((1 - s)^2/s)`
for `p ≥ 2` and `s ∈ (0, 1]`. -/
theorem rpow_tangent_bound {p s : ℝ} (hp : 2 ≤ p) (hs : s ∈ Ioc 0 1) :
    s ^ (p / 2) - 1 - p / 2 * (s - 1) ≤ p * (p - 2) / 8 * ((1 - s) ^ 2 / s) := by
  let g : ℝ → ℝ := fun t ↦ p * (p - 2) / 8 * (t⁻¹ - 2 + t) - (t ^ (p / 2) - 1 - p / 2 * (t - 1))
  let g' : ℝ → ℝ := fun t ↦ p * (p - 2) / 8 * (-t ^ (-2 : ℤ) + 1) - p / 2 * (t ^ (p / 2 - 1) - 1)
  let g'' : ℝ → ℝ := fun t ↦ p * (p - 2) / 4 * (t ^ (-3 : ℝ) - t ^ (p / 2 - 2))
  have hg_deriv : ∀ t ∈ Icc s 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht0 : 0 < t := hs.1.trans_le ht.1
    have hinv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0.ne'
    have h1 : HasDerivAt (fun u : ℝ ↦ u⁻¹ - 2 + u) (-(t ^ 2)⁻¹ + 1) t := by
      convert hasDerivAt_fadd (hasDerivAt_fsub hinv (hasDerivAt_const t 2))
        (hasDerivAt_id' t) using 1
      ring
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (p / 2)) (p / 2 * t ^ (p / 2 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (p / 2) - 1 - p / 2 * (u - 1))
        (p / 2 * t ^ (p / 2 - 1) - p / 2) t := by
      convert hasDerivAt_fsub (hasDerivAt_fsub hpow (hasDerivAt_const t 1))
        ((hasDerivAt_fsub (hasDerivAt_id' t) (hasDerivAt_const t 1)).const_mul (p / 2)) using 1
      ring
    convert hasDerivAt_fsub (h1.const_mul (p * (p - 2) / 8)) h2 using 1
    simp only [g', zpow_neg, zpow_two]; ring
  have hg'_deriv : ∀ t ∈ Icc s 1, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have ht0 : 0 < t := hs.1.trans_le ht.1
    have hz : HasDerivAt (fun u : ℝ ↦ u ^ (-2 : ℤ)) ((-2 : ℤ) * t ^ (-2 - 1 : ℤ)) t :=
      hasDerivAt_zpow (-2) t (Or.inl ht0.ne')
    have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ (-2 : ℤ) + 1) (-((-2 : ℤ) * t ^ (-2 - 1 : ℤ))) t := by
      convert hasDerivAt_fadd (hasDerivAt_fneg hz) (hasDerivAt_const t 1) using 1
      ring
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (p / 2 - 1))
        ((p / 2 - 1) * t ^ (p / 2 - 1 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    convert hasDerivAt_fsub (h1.const_mul (p * (p - 2) / 8))
      ((hasDerivAt_fsub hpow (hasDerivAt_const t 1)).const_mul (p / 2)) using 1
    simp only [g'']
    have h3 : t ^ (-2 - 1 : ℤ) = t ^ (-3 : ℝ) := by norm_num
    have hexp : p / 2 - 1 - 1 = p / 2 - 2 := by ring
    rw [h3, hexp]; push_cast; ring
  have hg'_nonpos : ∀ t ∈ Icc s 1, g' t ≤ 0 := fun t ht ↦ by
    have h := mono_nonneg_of_deriv ht.2
      (fun u hu ↦ hg'_deriv u ⟨ht.1.trans hu.1, hu.2⟩)
      (fun u hu ↦ by
        simp only [g'']
        have hu0 : 0 < u := hs.1.trans_le (ht.1.trans hu.1)
        have hpow : u ^ (p / 2 - 2) ≤ u ^ (-3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hu0 hu.2 (by linarith)
        have hcoeff : 0 ≤ p * (p - 2) / 4 := by nlinarith only [hp]
        nlinarith only [hpow, hcoeff])
    have hg'1 : g' 1 = 0 := by simp [g']
    linarith
  have hg_ge : g 1 ≤ g s := anti_nonpos_of_deriv hs.2 hg_deriv hg'_nonpos
  have hg1 : g 1 = 0 := by simp only [g, inv_one, Real.one_rpow]; ring
  have hrewrite : (1 - s) ^ 2 / s = s⁻¹ - 2 + s := by
    have hs0 : s ≠ 0 := hs.1.ne'
    field_simp; ring
  rw [hrewrite]
  simp only [g] at hg_ge hg1
  linarith

/-! ### Master discriminant inequality -/

private lemma mid_p_c_const_bound {p : ℝ} (hp2 : 2 ≤ p) (hp4 : p ≤ 4) :
    (3 / 5 : ℝ) * ((p - 2) ^ 2 * Real.sin (Real.pi / p) ^ 2 / (2 * p ^ 2)) ≤
      Real.cos (Real.pi / p) *
        (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) := by
  refine c_const_ratio_bound_aux (c := 3 / 5) hp2 hp4 (by norm_num) ?_
  intro x hx
  have hx_hi : x ≤ 0.786 := by
    have h1 : Real.pi / 2 - Real.pi / p ≤ Real.pi / 4 := by
      have hp0 : 0 < p := by linarith
      have : Real.pi / 4 ≤ Real.pi / p := by
        rw [div_le_div_iff₀ (by norm_num) hp0]; nlinarith only [Real.pi_pos, hp4]
      linarith
    linarith [hx.2, Real.pi_lt_d4]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hinv_lo : (0.3183 : ℝ) < 1 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith
  have hinv_hi : 1 / Real.pi < 0.31832 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith
  set invp := 1 / Real.pi
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
  have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx.1 4
  have hx5 : 0 ≤ x ^ 5 := pow_nonneg hx.1 5
  have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx.1 6
  have hexpand :
      (1 - x ^ 2 / 6) * ((1 - 2 * invp) - x / 2 + (invp - 1 / 6) * x ^ 2 +
          x ^ 3 / 25 - 2 * x ^ 4 * invp / 25) -
        (3 / 5 : ℝ) * (2 * invp ^ 2) * (1 - x ^ 2 + x ^ 4 / 3) =
      (1 - 2 * invp - 6 / 5 * invp ^ 2) - x / 2 +
        ((invp - 1 / 6) - (1 - 2 * invp) / 6 + 6 / 5 * invp ^ 2) * x ^ 2 +
        (1 / 25 + 1 / 12) * x ^ 3 +
        (-(2 * invp / 25) - (invp - 1 / 6) / 6 - 2 / 5 * invp ^ 2) * x ^ 4 -
        x ^ 5 / 150 + invp * x ^ 6 / 75 := by ring
  have ha0 : (0.2417 : ℝ) ≤ 1 - 2 * invp - 6 / 5 * invp ^ 2 := by
    nlinarith only [hinv_lo, hinv_hi]
  have ha2 : (0.2126 : ℝ) ≤ (invp - 1 / 6) - (1 - 2 * invp) / 6 + 6 / 5 * invp ^ 2 := by
    nlinarith only [hinv_lo, hinv_hi]
  have ha4 : (-0.0914 : ℝ) ≤ -(2 * invp / 25) - (invp - 1 / 6) / 6 - 2 / 5 * invp ^ 2 := by
    nlinarith only [hinv_lo, hinv_hi]
  have hpoly_nonneg :
      (0 : ℝ) ≤ 0.2417 - 0.5 * x + 0.2126 * x ^ 2 + 0.1233 * x ^ 3 -
        0.0914 * x ^ 4 - 0.0067 * x ^ 5 := by
    let P : ℝ → ℝ := fun t ↦ 0.2417 - 0.5 * t + 0.2126 * t ^ 2 + 0.1233 * t ^ 3 -
      0.0914 * t ^ 4 - 0.0067 * t ^ 5
    let P' : ℝ → ℝ := fun t ↦ -0.5 + 0.4252 * t + 0.3699 * t ^ 2 -
      0.3656 * t ^ 3 - 0.0335 * t ^ 4
    have hanti := anti_nonpos_of_deriv hx_hi
      (f := P) (f' := P')
      (fun t _ ↦ by
        convert hasDerivAt_fsub
          (hasDerivAt_fsub
            (hasDerivAt_fadd
              (hasDerivAt_fadd
                (hasDerivAt_fsub (hasDerivAt_const t (0.2417 : ℝ))
                  ((hasDerivAt_id' t).const_mul 0.5))
                ((hasDerivAt_pow 2 t).const_mul 0.2126))
              ((hasDerivAt_pow 3 t).const_mul 0.1233))
            ((hasDerivAt_pow 4 t).const_mul 0.0914))
          ((hasDerivAt_pow 5 t).const_mul 0.0067) using 1
        dsimp only [P']; norm_num; ring)
      (fun t ht ↦ by
        simp only [P']
        have ht0 : 0 ≤ t := hx.1.trans ht.1
        have ht2 : t ^ 2 ≤ 0.786 ^ 2 := by nlinarith only [ht0, ht.2]
        have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
        have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
        nlinarith only [ht.2, ht2, ht3, ht4])
    have hval : (0 : ℝ) ≤ P 0.786 := by norm_num [P]
    exact hval.trans hanti
  have hterm6 : 0 ≤ invp * x ^ 6 / 75 := by positivity
  have hrew : (3 / 5 : ℝ) * (2 / Real.pi ^ 2) * (1 - x ^ 2 + x ^ 4 / 3) =
      (3 / 5 : ℝ) * (2 * invp ^ 2) * (1 - x ^ 2 + x ^ 4 / 3) := by simp only [invp]; ring
  have hrew2 : (1 - x ^ 2 / 6) * ((1 - 2 / Real.pi) - x / 2 + (1 / Real.pi - 1 / 6) * x ^ 2 +
        x ^ 3 / 25 - 2 * x ^ 4 / (25 * Real.pi)) =
      (1 - x ^ 2 / 6) * ((1 - 2 * invp) - x / 2 + (invp - 1 / 6) * x ^ 2 +
        x ^ 3 / 25 - 2 * x ^ 4 * invp / 25) := by simp only [invp]; ring
  rw [hrew, hrew2]
  nlinarith only [hexpand, ha0, ha2, ha4, hpoly_nonneg, hterm6, hx2, hx3, hx4, hx5]

private lemma high_p_c_const_quarter {p : ℝ} (hp : 4 ≤ p) :
    (1 / 4 : ℝ) * ((p - 2) ^ 2 * Real.sin (Real.pi / p) ^ 2 / (2 * p ^ 2)) <
      Real.cos (Real.pi / p) *
        (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) := by
  set q := Real.pi / p
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := div_pos Real.pi_pos hp0
  have hq4 : q ≤ Real.pi / 4 := by
    simp only [q]
    rw [div_le_div_iff₀ hp0 (by norm_num)]; nlinarith only [Real.pi_pos, hp]
  have hq_hi : q ≤ 0.79 := by linarith [Real.pi_lt_d4]
  have h2p : 2 / p = 2 * q / Real.pi := by simp only [q]; field_simp
  have hp2 : (p - 2) / p = 1 - 2 * q / Real.pi := by simp only [q]; field_simp
  have hsin_le : Real.sin q ≤ q := Real.sin_le hq0.le
  have hsin_ge : q - q ^ 3 / 6 ≤ Real.sin q := sin_ge_sub_cube hq0.le
  have hcos_ge : 1 - q ^ 2 / 2 + q ^ 4 / 25 ≤ Real.cos q := by
    have h6 := cos_ge_taylor6 hq0.le
    have hrest : q ^ 6 / 720 ≤ (1 / 24 - 1 / 25) * q ^ 4 := by
      have hq2 : q ^ 2 ≤ 0.79 ^ 2 := by nlinarith only [hq0, hq_hi]
      have hq4' : 0 ≤ q ^ 4 := pow_nonneg hq0.le 4
      have hq6 : q ^ 6 = q ^ 4 * q ^ 2 := by ring
      nlinarith only [hq2, hq4', hq6]
    linarith only [h6, hrest]
  have hcos_ge2 : 1 - q ^ 2 / 2 ≤ Real.cos q := by nlinarith only [hcos_ge, pow_nonneg hq0.le 4]
  have hinv_lo : (0.3183 : ℝ) < 1 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d4]
  have hinv_hi : 1 / Real.pi < 0.31832 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
  have hbrack : q ^ 2 * (0.1365 - 0.067 * q ^ 2) ≤ -1 + Real.cos q + 2 * Real.sin q / p := by
    rw [show 2 * Real.sin q / p = (2 / p) * Real.sin q by ring, h2p]
    have h1 : 2 * q / Real.pi * (q - q ^ 3 / 6) ≤ 2 * q / Real.pi * Real.sin q :=
      mul_le_mul_of_nonneg_left hsin_ge (by positivity)
    have h2 : q ^ 2 * (0.1365 - 0.067 * q ^ 2) ≤
        -1 + (1 - q ^ 2 / 2 + q ^ 4 / 25) + 2 * q / Real.pi * (q - q ^ 3 / 6) := by
      have hrew : -1 + (1 - q ^ 2 / 2 + q ^ 4 / 25) + 2 * q / Real.pi * (q - q ^ 3 / 6) =
          q ^ 2 * ((2 * (1 / Real.pi) - 1 / 2) + (1 / 25 - (1 / Real.pi) / 3) * q ^ 2) := by ring
      rw [hrew]
      have : 0.1365 - 0.067 * q ^ 2 ≤
          (2 * (1 / Real.pi) - 1 / 2) + (1 / 25 - (1 / Real.pi) / 3) * q ^ 2 := by
        nlinarith only [hinv_lo, hinv_hi, sq_nonneg q]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg q)
    linarith only [hcos_ge, h1, h2]
  have hbrack_pos : 0 < 0.1365 - 0.067 * q ^ 2 := by nlinarith only [hq0, hq_hi]
  have hcos_pos2 : 0 ≤ 1 - q ^ 2 / 2 := by nlinarith only [hq0, hq_hi]
  have hrhs_ge : q ^ 2 * ((1 - q ^ 2 / 2) * (0.1365 - 0.067 * q ^ 2)) ≤
      Real.cos q * (-1 + Real.cos q + 2 * Real.sin q / p) := by
    have := mul_le_mul hcos_ge2 hbrack (by positivity) (by linarith only [hcos_ge2, hcos_pos2])
    linarith only [this]
  have hlhs_le :
      (1 / 4 : ℝ) * ((p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2)) ≤
        q ^ 2 * (1 / 8 * (1 - 0.6365 * q) ^ 2) := by
    have h1 : (p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2) =
        ((p - 2) / p) ^ 2 * Real.sin q ^ 2 / 2 := by ring
    rw [h1, hp2]
    have hsin2 : Real.sin q ^ 2 ≤ q ^ 2 :=
      pow_le_pow_left₀ (sin_pi_div_pos' (by linarith)).le hsin_le 2
    have h1m : 1 - 2 * q / Real.pi ≤ 1 - 0.6365 * q := by
      have hrew : 2 * q / Real.pi = 2 * (1 / Real.pi) * q := by ring
      nlinarith only [hrew, hinv_lo, hq0]
    have h1m_nonneg : 0 ≤ 1 - 2 * q / Real.pi := by
      rw [← hp2]; exact div_nonneg (by linarith) hp0.le
    have hsq : (1 - 2 * q / Real.pi) ^ 2 ≤ (1 - 0.6365 * q) ^ 2 :=
      pow_le_pow_left₀ h1m_nonneg h1m 2
    nlinarith only [hsin2, hsq, sq_nonneg (1 - 2 * q / Real.pi), sq_nonneg q]
  have hstrict :
      1 / 8 * (1 - 0.6365 * q) ^ 2 < (1 - q ^ 2 / 2) * (0.1365 - 0.067 * q ^ 2) := by
    have h4 : 0 ≤ 0.0335 * q ^ 4 := by positivity
    nlinarith only [h4, sq_nonneg (q - 0.4), hq0, hq_hi]
  have hmul_lt := mul_lt_mul_of_pos_left hstrict (sq_pos_of_pos hq0)
  linarith only [hlhs_le, hmul_lt, hrhs_ge]

private lemma mid_high_p_c_const_two_fifths {p : ℝ} (hp4 : 4 ≤ p) (hp8 : p ≤ 8) :
    (2 / 5 : ℝ) * ((p - 2) ^ 2 * Real.sin (Real.pi / p) ^ 2 / (2 * p ^ 2)) ≤
      Real.cos (Real.pi / p) *
        (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) := by
  set q := Real.pi / p
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := div_pos Real.pi_pos hp0
  have hq_lo : (0.39 : ℝ) ≤ q := by
    have : Real.pi / 8 ≤ q := by
      simp only [q]; rw [div_le_div_iff₀ (by norm_num) hp0]; nlinarith only [Real.pi_pos, hp8]
    linarith [Real.pi_gt_d4]
  have hq_hi : q ≤ 0.79 := by
    have : q ≤ Real.pi / 4 := by
      simp only [q]; rw [div_le_div_iff₀ hp0 (by norm_num)]; nlinarith only [Real.pi_pos, hp4]
    linarith [Real.pi_lt_d4]
  have h2p : 2 / p = 2 * q / Real.pi := by simp only [q]; field_simp
  have hp2 : (p - 2) / p = 1 - 2 * q / Real.pi := by simp only [q]; field_simp
  have hsin_le : Real.sin q ≤ q := Real.sin_le hq0.le
  have hsin_ge : q - q ^ 3 / 6 ≤ Real.sin q := sin_ge_sub_cube hq0.le
  have hcos_ge : 1 - q ^ 2 / 2 + q ^ 4 / 25 ≤ Real.cos q := by
    have h6 := cos_ge_taylor6 hq0.le
    have hrest : q ^ 6 / 720 ≤ (1 / 24 - 1 / 25) * q ^ 4 := by
      have hq2 : q ^ 2 ≤ 0.79 ^ 2 := by nlinarith only [hq0, hq_hi]
      have hq4' : 0 ≤ q ^ 4 := pow_nonneg hq0.le 4
      have hq6 : q ^ 6 = q ^ 4 * q ^ 2 := by ring
      nlinarith only [hq2, hq4', hq6]
    linarith only [h6, hrest]
  have hinv_lo : (0.3183 : ℝ) < 1 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d4]
  have hinv_hi : 1 / Real.pi < 0.31832 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
  have hbrack : q ^ 2 * (0.1365 - 0.0662 * q ^ 2) ≤ -1 + Real.cos q + 2 * Real.sin q / p := by
    rw [show 2 * Real.sin q / p = (2 / p) * Real.sin q by ring, h2p]
    have h1 : 2 * q / Real.pi * (q - q ^ 3 / 6) ≤ 2 * q / Real.pi * Real.sin q :=
      mul_le_mul_of_nonneg_left hsin_ge (by positivity)
    have h2 : q ^ 2 * (0.1365 - 0.0662 * q ^ 2) ≤
        -1 + (1 - q ^ 2 / 2 + q ^ 4 / 25) + 2 * q / Real.pi * (q - q ^ 3 / 6) := by
      have hrew : -1 + (1 - q ^ 2 / 2 + q ^ 4 / 25) + 2 * q / Real.pi * (q - q ^ 3 / 6) =
          q ^ 2 * ((2 * (1 / Real.pi) - 1 / 2) + (1 / 25 - (1 / Real.pi) / 3) * q ^ 2) := by ring
      rw [hrew]
      have : 0.1365 - 0.0662 * q ^ 2 ≤
          (2 * (1 / Real.pi) - 1 / 2) + (1 / 25 - (1 / Real.pi) / 3) * q ^ 2 := by
        nlinarith only [hinv_lo, hinv_hi, sq_nonneg q]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg q)
    linarith only [hcos_ge, h1, h2]
  have hbrack_pos : 0 ≤ 0.1365 - 0.0662 * q ^ 2 := by nlinarith only [hq0, hq_hi]
  have hcos_pos2 : 0 ≤ 1 - q ^ 2 / 2 + q ^ 4 / 25 := by
    nlinarith only [hq0, hq_hi, pow_nonneg hq0.le 4]
  have hrhs_ge : q ^ 2 * ((1 - q ^ 2 / 2 + q ^ 4 / 25) * (0.1365 - 0.0662 * q ^ 2)) ≤
      Real.cos q * (-1 + Real.cos q + 2 * Real.sin q / p) := by
    have := mul_le_mul hcos_ge hbrack (by positivity) (by linarith only [hcos_ge, hcos_pos2])
    linarith only [this]
  have hlhs_le :
      (2 / 5 : ℝ) * ((p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2)) ≤
        q ^ 2 * (1 / 5 * (1 - 0.6365 * q) ^ 2) := by
    have h1 : (p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2) =
        ((p - 2) / p) ^ 2 * Real.sin q ^ 2 / 2 := by ring
    rw [h1, hp2]
    have hsin2 : Real.sin q ^ 2 ≤ q ^ 2 :=
      pow_le_pow_left₀ (sin_pi_div_pos' (by linarith)).le hsin_le 2
    have h1m : 1 - 2 * q / Real.pi ≤ 1 - 0.6365 * q := by
      have hrew : 2 * q / Real.pi = 2 * (1 / Real.pi) * q := by ring
      nlinarith only [hrew, hinv_lo, hq0]
    have h1m_nonneg : 0 ≤ 1 - 2 * q / Real.pi := by
      rw [← hp2]; exact div_nonneg (by linarith) hp0.le
    have hsq : (1 - 2 * q / Real.pi) ^ 2 ≤ (1 - 0.6365 * q) ^ 2 :=
      pow_le_pow_left₀ h1m_nonneg h1m 2
    nlinarith only [hsin2, hsq, sq_nonneg (1 - 2 * q / Real.pi), sq_nonneg q]
  have hmid :
      1 / 5 * (1 - 0.6365 * q) ^ 2 ≤
        (1 - q ^ 2 / 2 + q ^ 4 / 25) * (0.1365 - 0.0662 * q ^ 2) := by
    have hq2_lo : (0.39 : ℝ) ^ 2 ≤ q ^ 2 := by nlinarith only [hq_lo]
    have hq2_hi : q ^ 2 ≤ 0.79 ^ 2 := by nlinarith only [hq_lo, hq_hi]
    have hq4_nonneg : 0 ≤ q ^ 4 := pow_nonneg hq0.le 4
    have hq6_le : 0.002648 * q ^ 6 ≤ 0.002 * q ^ 4 := by
      have h6eq : q ^ 6 = q ^ 4 * q ^ 2 := by ring
      nlinarith only [h6eq, hq2_hi, hq4_nonneg]
    have hq4_ge : 0.00545 * q ^ 2 ≤ 0.03656 * q ^ 4 := by
      have h4eq : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      nlinarith only [h4eq, hq2_lo, sq_nonneg q]
    have hexp : (1 - q ^ 2 / 2 + q ^ 4 / 25) * (0.1365 - 0.0662 * q ^ 2) =
        0.1365 - 0.13445 * q ^ 2 + 0.03856 * q ^ 4 - 0.002648 * q ^ 6 := by ring
    have hquad_lb : 0.1365 - 0.129 * q ^ 2 ≤
        (1 - q ^ 2 / 2 + q ^ 4 / 25) * (0.1365 - 0.0662 * q ^ 2) := by
      linarith only [hexp, hq6_le, hq4_ge]
    have hconc : 0 ≤ (0.79 - q) * (q - 0.39) := mul_nonneg (by linarith) (by linarith)
    have hquad : 1 / 5 * (1 - 0.6365 * q) ^ 2 ≤ 0.1365 - 0.129 * q ^ 2 := by
      nlinarith only [hq_lo, hconc, sq_nonneg q]
    linarith only [hquad_lb, hquad]
  have hmul := mul_le_mul_of_nonneg_left hmid (sq_nonneg q)
  linarith only [hlhs_le, hmul, hrhs_ge]

private lemma tan_sq_bound_eight {p : ℝ} (hp : 8 ≤ p) :
    (p - 2) * Real.tan (Real.pi / p) ^ 2 ≤ 8 / 7 := by
  have hanti := tan_sq_fn_anti (show (8 : ℝ) ∈ Ioi 2 by norm_num)
    (mem_Ioi.mpr (by linarith)) hp
  dsimp only at hanti
  set t := Real.tan (Real.pi / 8)
  have ht_pos : 0 < t := by
    simp only [t, Real.tan_eq_sin_div_cos]
    exact div_pos (sin_pi_div_pos' (by norm_num)) (cos_pi_div_pos' (by norm_num))
  have hcos_ne : Real.cos (Real.pi / 8) ≠ 0 := (cos_pi_div_pos' (by norm_num)).ne'
  have h1mt : 1 - t ^ 2 ≠ 0 := by
    have h2 : Real.cos (Real.pi / 4) = Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 := by
      rw [show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.cos_two_mul']
    have h2pos : 0 < Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]; positivity
    have : 1 - t ^ 2 = (Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2) /
        Real.cos (Real.pi / 8) ^ 2 := by
      simp only [t, Real.tan_eq_sin_div_cos]; field_simp
    rw [this, ← h2]
    exact (div_pos h2pos (sq_pos_of_pos (cos_pi_div_pos' (by norm_num)))).ne'
  have hquad : t ^ 2 + 2 * t - 1 = 0 := by
    have h1 : Real.tan (Real.pi / 4) = 1 := Real.tan_pi_div_four
    have h2 : Real.tan (Real.pi / 4) = 2 * t / (1 - t ^ 2) := by
      rw [show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.tan_eq_sin_div_cos,
        Real.sin_two_mul, Real.cos_two_mul']
      simp only [t, Real.tan_eq_sin_div_cos]
      field_simp
    have h3 : 2 * t / (1 - t ^ 2) = 1 := by linarith
    rw [div_eq_iff h1mt] at h3
    linarith
  have ht_lt : t < 0.42 := by nlinarith only [ht_pos, hquad]
  have hval : ((8 : ℝ) - 2) * t ^ 2 ≤ 8 / 7 := by nlinarith only [ht_pos, ht_lt]
  linarith

private lemma staircase_step {x a b : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) (ha : 0 ≤ a)
    (hb : b ≤ 2)
    (hnum : (16 / (4 + a) ^ 2) ^ 2 < 1 / 4 + 7 / 2 * ((18 - 7 * b) / (18 + 7 * b)) ^ 3) :
    (16 / (4 + x) ^ 2) ^ 2 < 1 / 4 + 7 / 2 * ((18 - 7 * x) / (18 + 7 * x)) ^ 3 := by
  have h1 : (16 / (4 + x) ^ 2) ^ 2 ≤ (16 / (4 + a) ^ 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : ((18 - 7 * b) / (18 + 7 * b)) ^ 3 ≤ ((18 - 7 * x) / (18 + 7 * x)) ^ 3 := by
    apply pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  linarith

private lemma one_sub_cos_lt_two_sin_div_aux {p : ℝ} (hp : 2 < p) :
    0 < -1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p := by
  have hcos : 0 < Real.cos (Real.pi / p) := cos_pi_div_pos' hp
  have hsin : 0 < Real.sin (Real.pi / p) := sin_pi_div_pos' hp.le
  have hp0 : 0 < p := by linarith
  have hL : 0 < (p - 2) ^ 2 * Real.sin (Real.pi / p) ^ 2 / (2 * p ^ 2) := by
    have : 0 < p - 2 := sub_pos.mpr hp
    positivity
  have hprod : 0 < Real.cos (Real.pi / p) *
      (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) := by
    by_cases hp4 : p ≤ 4
    · linarith [mid_p_c_const_bound hp.le hp4]
    · linarith [high_p_c_const_quarter (le_of_not_ge hp4)]
  exact pos_of_mul_pos_right hprod hcos.le

private lemma sq_sub_one_div_two_mul_eq_sinh {w : ℝ} (hw : 0 < w) :
    (w - 1) ^ 2 / (2 * w) = 2 * Real.sinh (Real.log w / 2) ^ 2 := by
  set t := Real.log w
  have hw_exp : w = Real.exp t := (Real.exp_log hw).symm
  rw [hw_exp, Real.sinh_eq, div_eq_iff (by positivity)]
  have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (Real.exp t - 1) ^ 2 = Real.exp t ^ 2 - 2 * Real.exp t + 1 := by ring
    _ = Real.exp t ^ 2 - 2 * Real.exp t + Real.exp t * Real.exp (-t) := by rw [h4]
    _ = Real.exp t * (Real.exp t + Real.exp (-t) - 2) := by ring
    _ = Real.exp t * (Real.exp (t / 2) ^ 2 + Real.exp (-(t / 2)) ^ 2 -
          2 * (Real.exp (t / 2) * Real.exp (-(t / 2)))) := by rw [h1, h2, h3]; ring
    _ = 2 * ((Real.exp (t / 2) - Real.exp (-(t / 2))) / 2) ^ 2 * (2 * Real.exp t) := by ring

private lemma one_sub_exp_sq_eq_sinh (u : ℝ) :
    (1 - Real.exp u) ^ 2 = 4 * Real.exp u * Real.sinh (u / 2) ^ 2 := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (1 - Real.exp u) ^ 2 = Real.exp u ^ 2 - 2 * Real.exp u + 1 := by ring
    _ = Real.exp u ^ 2 - 2 * Real.exp u + Real.exp u * Real.exp (-u) := by rw [h4]
    _ = Real.exp u * (Real.exp u + Real.exp (-u) - 2) := by ring
    _ = Real.exp u * (Real.exp (u / 2) ^ 2 + Real.exp (-(u / 2)) ^ 2 -
          2 * (Real.exp (u / 2) * Real.exp (-(u / 2)))) := by rw [h1, h2, h3]; ring
    _ = 4 * Real.exp u * ((Real.exp (u / 2) - Real.exp (-(u / 2))) / 2) ^ 2 := by ring

private lemma deriv_const_le_four {p : ℝ} (hp : 2 < p) (hp4 : p ≤ 4) :
    ((p - 2) / 2) * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) <
      (((p - 2) / 2) + 1) * (2 * (p - 2) * Real.cos (Real.pi / p) / p ^ 2) := by
  set q := Real.pi / p
  set α := (p - 2) / 2
  have hp0 : 0 < p := by linarith
  have hα_pos : 0 < α := by simp only [α]; linarith
  have hiff :
      (α + 1) * (2 * (p - 2) * Real.cos q / p ^ 2) -
          α * (-1 + Real.cos q + 2 * Real.sin q / p) =
        α * (1 - Real.cos q + 2 * (Real.cos q - Real.sin q) / p) := by
    simp only [α]; field_simp; ring
  rw [← sub_pos, hiff]
  apply mul_pos hα_pos
  set x := Real.pi / 2 - q
  have hx0 : 0 < x := by
    simp only [x, q, sub_pos]
    rw [div_lt_div_iff₀ hp0 (by norm_num)]; nlinarith only [Real.pi_pos, hp]
  have hx4 : x ≤ Real.pi / 4 := by
    simp only [x, q]
    have : Real.pi / 4 ≤ Real.pi / p := by
      rw [div_le_div_iff₀ (by norm_num) hp0]; nlinarith only [Real.pi_pos, hp4]
    linarith
  have hcq : Real.cos q = Real.sin x := by
    rw [show q = Real.pi / 2 - x by simp only [x]; ring, Real.cos_pi_div_two_sub]
  have hsq : Real.sin q = Real.cos x := by
    rw [show q = Real.pi / 2 - x by simp only [x]; ring, Real.sin_pi_div_two_sub]
  have h2p : 2 / p = 1 - 2 * x / Real.pi := by simp only [x, q]; field_simp; ring
  have hrew : 1 - Real.cos q + 2 * (Real.cos q - Real.sin q) / p =
      (1 - Real.cos x) + (2 * x / Real.pi) * (Real.cos x - Real.sin x) := by
    rw [hcq, hsq, show 2 * (Real.sin x - Real.cos x) / p =
      (2 / p) * (Real.sin x - Real.cos x) by ring, h2p]
    ring
  rw [hrew]
  have h1mc : 0 < 1 - Real.cos x := by
    have hsinx : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
    nlinarith only [Real.sin_sq_add_cos_sq x, sq_pos_of_pos hsinx]
  have hcs : Real.sin x ≤ Real.cos x := by
    have h1 : Real.cos x - Real.sin x = Real.sqrt 2 * Real.sin (Real.pi / 4 - x) := by
      rw [Real.sin_sub (Real.pi / 4) x, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination -((Real.cos x - Real.sin x) / 2) * hsq2
    have h2 : 0 ≤ Real.sin (Real.pi / 4 - x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have : 0 ≤ Real.cos x - Real.sin x := by rw [h1]; positivity
    linarith
  have h2xp : 0 < 2 * x / Real.pi := by positivity
  nlinarith only [h1mc, hcs, h2xp]

private lemma master_discriminant_lt_le_four {p w : ℝ} (hp : 2 < p) (hp4 : p ≤ 4)
    (hw : 0 < w) (hw1 : w ≠ 1) :
    Real.sin (Real.pi / p) ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2 <
      Real.cos (Real.pi / p) * ((w - 1) ^ 2 / (2 * w)) *
        ((-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) +
          2 * (p - 2) * Real.cos (Real.pi / p) / p ^ 2 * w ^ (p - 1)) := by
  set q := Real.pi / p
  set c_const := -1 + Real.cos q + 2 * Real.sin q / p
  set c_w := 2 * (p - 2) * Real.cos q / p ^ 2
  set α := (p - 2) / 2
  set t := Real.log w
  have hp0 : 0 < p := by linarith
  have hcos : 0 < Real.cos q := cos_pi_div_pos' hp
  have hcc_pos : 0 < c_const := one_sub_cos_lt_two_sin_div_aux hp
  have hcw_pos : 0 < c_w := by simp only [c_w]; positivity
  have hα_pos : 0 < α := by simp only [α]; linarith
  have hα1 : α ≤ 1 := by simp only [α]; linarith
  have ht_ne : t ≠ 0 := by
    intro h0; exact hw1 (by rw [← Real.exp_log hw, show Real.log w = 0 from h0, Real.exp_zero])
  have hw_alpha : w ^ (p / 2 - 1) = Real.exp (α * t) := by
    rw [Real.rpow_def_of_pos hw]; congr 1; simp only [α, t]; ring
  have hw_pm1 : w ^ (p - 1) = Real.exp ((2 * α + 1) * t) := by
    rw [Real.rpow_def_of_pos hw]; congr 1; simp only [α, t]; ring
  have hsinh_w : (w - 1) ^ 2 / (2 * w) = 2 * Real.sinh (t / 2) ^ 2 :=
    sq_sub_one_div_two_mul_eq_sinh hw
  have hsinh_a : (1 - w ^ (p / 2 - 1)) ^ 2 = 4 * Real.exp (α * t) * Real.sinh (α * t / 2) ^ 2 := by
    rw [hw_alpha]; exact one_sub_exp_sq_eq_sinh (α * t)
  have hsinh_le : Real.sinh (α * t / 2) ^ 2 ≤ α ^ 2 * Real.sinh (t / 2) ^ 2 := by
    have h1 : |Real.sinh (α * t / 2)| ≤ α * |Real.sinh (t / 2)| := by
      rw [Real.abs_sinh, Real.abs_sinh, abs_div, abs_mul, abs_of_pos hα_pos,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_div,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num), mul_div_assoc]
      exact sinh_mul_le hα_pos.le hα1 (div_nonneg (abs_nonneg t) (by norm_num))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs, mul_pow] using h2
  have hsinh_pos : 0 < Real.sinh (t / 2) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro h0
    exact ht_ne (by have := Real.sinh_eq_zero.mp h0; linarith)
  have hderiv_const : α * c_const < (α + 1) * c_w := deriv_const_le_four hp hp4
  suffices hcore :
      (p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2) <
        Real.cos q * (c_const * Real.exp (-(α * t)) + c_w * Real.exp ((α + 1) * t)) by
    rw [hsinh_a, hsinh_w, hw_pm1]
    have hlhs :
        Real.sin q ^ 2 / p ^ 2 * (4 * Real.exp (α * t) * Real.sinh (α * t / 2) ^ 2) ≤
          2 * Real.exp (α * t) * Real.sinh (t / 2) ^ 2 *
            ((p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2)) := by
      have h1 : 2 * Real.exp (α * t) * Real.sinh (t / 2) ^ 2 *
            ((p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2)) =
          Real.sin q ^ 2 / p ^ 2 * (4 * Real.exp (α * t) * (α ^ 2 * Real.sinh (t / 2) ^ 2)) := by
        simp only [α]; ring
      rw [h1]
      have hfac : 0 ≤ Real.sin q ^ 2 / p ^ 2 * (4 * Real.exp (α * t)) := by positivity
      nlinarith only [hsinh_le, hfac]
    have hrhs :
        Real.cos q * (2 * Real.sinh (t / 2) ^ 2) * (c_const + c_w * Real.exp ((2 * α + 1) * t)) =
          2 * Real.exp (α * t) * Real.sinh (t / 2) ^ 2 *
            (Real.cos q * (c_const * Real.exp (-(α * t)) + c_w * Real.exp ((α + 1) * t))) := by
      have he1 : Real.exp (α * t) * Real.exp (-(α * t)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he2 : Real.exp (α * t) * Real.exp ((α + 1) * t) = Real.exp ((2 * α + 1) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination
        -2 * Real.cos q * Real.sinh (t / 2) ^ 2 * c_const * he1 -
        2 * Real.cos q * Real.sinh (t / 2) ^ 2 * c_w * he2
    rw [hrhs]
    have hpos : 0 < 2 * Real.exp (α * t) * Real.sinh (t / 2) ^ 2 := by positivity
    exact lt_of_le_of_lt hlhs (mul_lt_mul_of_pos_left hcore hpos)
  have hF_inc_pos : ∀ s : ℝ, 0 ≤ s →
      c_const + c_w ≤ c_const * Real.exp (-(α * s)) + c_w * Real.exp ((α + 1) * s) := by
    intro s hs
    have h := mono_nonneg_of_deriv hs
      (f := fun v ↦ c_const * Real.exp (-(α * v)) + c_w * Real.exp ((α + 1) * v))
      (f' := fun v ↦ Real.exp (-(α * v)) *
        ((α + 1) * c_w * Real.exp ((2 * α + 1) * v) - α * c_const))
      (fun v _ ↦ by
        have h1 : HasDerivAt (fun u ↦ Real.exp (-(α * u)))
            (Real.exp (-(α * v)) * (-α)) v := by
          convert (hasDerivAt_fneg ((hasDerivAt_id' v).const_mul α)).exp using 1; ring
        have h2 : HasDerivAt (fun u ↦ Real.exp ((α + 1) * u))
            (Real.exp ((α + 1) * v) * (α + 1)) v := by
          convert ((hasDerivAt_id' v).const_mul (α + 1)).exp using 1; ring
        convert hasDerivAt_fadd (h1.const_mul c_const) (h2.const_mul c_w) using 1
        have he : Real.exp (-(α * v)) * Real.exp ((2 * α + 1) * v) =
            Real.exp ((α + 1) * v) := by rw [← Real.exp_add]; congr 1; ring
        rw [← he]; ring)
      (fun v hv ↦ by
        apply mul_nonneg (Real.exp_pos _).le
        have h1 : 1 ≤ Real.exp ((2 * α + 1) * v) :=
          Real.one_le_exp (mul_nonneg (by linarith) hv.1)
        have hpos : 0 < (α + 1) * c_w := mul_pos (by linarith) hcw_pos
        have hmul : (α + 1) * c_w ≤ (α + 1) * c_w * Real.exp ((2 * α + 1) * v) :=
          le_mul_of_one_le_right hpos.le h1
        linarith only [hderiv_const, hmul])
    simpa using h
  by_cases hp11 : p ≤ 11 / 4
  · have hlow := low_p_c_const_bound hp.le hp11
    have hF_gt : c_const < c_const * Real.exp (-(α * t)) + c_w * Real.exp ((α + 1) * t) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · linarith only [hF_inc_pos t ht0, hcw_pos]
      · have h1 : c_const ≤ c_const * Real.exp (-(α * t)) :=
          le_mul_of_one_le_right hcc_pos.le (Real.one_le_exp (by nlinarith only [hα_pos, ht0]))
        have h2 : 0 < c_w * Real.exp ((α + 1) * t) := by positivity
        linarith only [h1, h2]
    have hmul := mul_lt_mul_of_pos_left hF_gt hcos
    linarith only [hlow, hmul]
  · have hp11' : 11 / 4 ≤ p := le_of_not_ge hp11
    have htan := tan_sq_bound hp11'
    have hcw_ge : (p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2) ≤ Real.cos q * c_w := by
      rw [Real.tan_eq_sin_div_cos, div_pow, ← mul_div_assoc] at htan
      have h1 : (p - 2) * Real.sin q ^ 2 ≤ 4 * Real.cos q ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hcos)).mp htan
      have h2 : Real.cos q * c_w = 2 * (p - 2) * Real.cos q ^ 2 / p ^ 2 := by
        simp only [c_w]; ring
      rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (by linarith : 0 ≤ p - 2) (sq_nonneg p))
      convert hmul using 1 <;> ring
    rcases le_or_gt 0 t with ht0 | ht0
    · have hF := hF_inc_pos t ht0
      have h1 : Real.cos q * c_w < Real.cos q * (c_const + c_w) := by
        nlinarith only [hcos, hcc_pos]
      have h2 := mul_le_mul_of_nonneg_left hF hcos.le
      linarith only [hcw_ge, h1, h2]
    · set u := Real.exp (-(α * t))
      have hu_pos : 0 < u := Real.exp_pos _
      have hpow_ge : u ^ (-4 : ℤ) ≤ Real.exp ((α + 1) * t) := by
        have h1 : u ^ (-4 : ℤ) = Real.exp (4 * α * t) := by
          simp only [u, zpow_neg]
          rw [show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1; push_cast; ring
        rw [h1]
        apply Real.exp_le_exp.mpr
        have hα_ge : (3 / 8 : ℝ) ≤ α := by simp only [α]; linarith
        nlinarith only [hα_ge, ht0]
      have hmid := mid_p_c_const_bound hp.le hp4
      have hpoly : 1 < (3 / 5 : ℝ) * u + u ^ (-4 : ℤ) := by
        have hrew : u ^ (-4 : ℤ) = (u ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
        rw [hrew]
        have h5 : 0 < 3 * u ^ 5 - 5 * u ^ 4 + 5 := by
          have hid : 81 * (3 * u ^ 5 - 5 * u ^ 4 + 5) =
              (3 * u - 4) ^ 2 * (27 * u ^ 3 + 27 * u ^ 2 + 24 * u + 16) + 149 := by ring
          have hnn : 0 ≤ (3 * u - 4) ^ 2 * (27 * u ^ 3 + 27 * u ^ 2 + 24 * u + 16) := by
            positivity
          linarith only [hid, hnn]
        have hdiv := div_pos h5 (show 0 < 5 * u ^ 4 by positivity)
        have hrew2 : (3 * u ^ 5 - 5 * u ^ 4 + 5) / (5 * u ^ 4) =
            3 / 5 * u + (u ^ 4)⁻¹ - 1 := by field_simp; ring
        linarith only [hdiv, hrew2]
      set L := (p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2)
      have hL_pos : 0 < L := by
        have hsin : 0 < Real.sin q := sin_pi_div_pos' hp.le
        simp only [L]; have : 0 < p - 2 := sub_pos.mpr hp; positivity
      have h1 : (3 / 5 : ℝ) * L * u ≤ Real.cos q * c_const * u :=
        mul_le_mul_of_nonneg_right hmid hu_pos.le
      have h2 : L * u ^ (-4 : ℤ) ≤ Real.cos q * c_w * Real.exp ((α + 1) * t) := by
        have ha : L * u ^ (-4 : ℤ) ≤ Real.cos q * c_w * u ^ (-4 : ℤ) :=
          mul_le_mul_of_nonneg_right hcw_ge (by positivity)
        have hb : Real.cos q * c_w * u ^ (-4 : ℤ) ≤ Real.cos q * c_w * Real.exp ((α + 1) * t) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
        linarith only [ha, hb]
      have h3 : L < L * (3 / 5 * u + u ^ (-4 : ℤ)) := by nlinarith only [hL_pos, hpoly]
      linarith only [h1, h2, h3]

private lemma master_discriminant_lt_gt_four_lt_one {p w : ℝ} (hp4 : 4 < p)
    (hw : 0 < w) (hw1 : w < 1) :
    Real.sin (Real.pi / p) ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2 <
      Real.cos (Real.pi / p) * ((w - 1) ^ 2 / (2 * w)) *
        ((-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) +
          2 * (p - 2) * Real.cos (Real.pi / p) / p ^ 2 * w ^ (p - 1)) := by
  set s := -Real.log w
  have hs_pos : 0 < s := neg_pos.mpr (Real.log_neg hw hw1)
  have hp : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  set q := Real.pi / p
  set α := (p - 2) / 2
  set x := α * s
  set c_const := -1 + Real.cos q + 2 * Real.sin q / p
  set c_w := 2 * (p - 2) * Real.cos q / p ^ 2
  have hcos : 0 < Real.cos q := cos_pi_div_pos' hp
  have hcw_pos : 0 < c_w := by simp only [c_w]; positivity
  have hα_pos : 0 < α := by simp only [α]; linarith
  have hx_pos : 0 < x := mul_pos hα_pos hs_pos
  have hsinh_ge : s ^ 2 / 2 ≤ (w - 1) ^ 2 / (2 * w) := by
    rw [sq_sub_one_div_two_mul_eq_sinh hw]
    have h1 : s / 2 ≤ Real.sinh (s / 2) := sinh_ge_self (by linarith)
    have h2 : Real.sinh (Real.log w / 2) ^ 2 = Real.sinh (s / 2) ^ 2 := by
      rw [show Real.log w / 2 = -(s / 2) by simp only [s]; ring, Real.sinh_neg, neg_sq]
    rw [h2]; nlinarith only [hs_pos, h1]
  have h1me : (1 - w ^ (p / 2 - 1)) ^ 2 = (1 - Real.exp (-x)) ^ 2 := by
    rw [Real.rpow_def_of_pos hw]; congr 3; simp only [x, s, α]; ring
  have hw_pm1' : w ^ (p - 1) = Real.exp (-((2 + 1 / α) * x)) := by
    rw [Real.rpow_def_of_pos hw]; congr 1
    simp only [x, s, α]; field_simp [hα_pos.ne']; ring
  set L := (p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2)
  have hL_pos : 0 < L := by
    have hsin : 0 < Real.sin q := sin_pi_div_pos' hp.le
    simp only [L]; have : 0 < p - 2 := sub_pos.mpr hp; positivity
  suffices hmain :
      ((1 - Real.exp (-x)) / x) ^ 2 * L <
        Real.cos q * (c_const + c_w * Real.exp (-((2 + 1 / α) * x))) by
    rw [h1me, hw_pm1']
    have hlhs_eq :
        Real.sin q ^ 2 / p ^ 2 * (1 - Real.exp (-x)) ^ 2 =
          s ^ 2 / 2 * (((1 - Real.exp (-x)) / x) ^ 2 * L) := by
      simp only [L, x, α]; field_simp [hs_pos.ne', hα_pos.ne']
    rw [hlhs_eq]
    have h1 := mul_lt_mul_of_pos_left hmain (show 0 < s ^ 2 / 2 by positivity)
    have hcc_pos : 0 < c_const := one_sub_cos_lt_two_sin_div_aux hp
    have h2 : s ^ 2 / 2 * (Real.cos q * (c_const + c_w * Real.exp (-((2 + 1 / α) * x)))) ≤
        Real.cos q * ((w - 1) ^ 2 / (2 * w)) *
          (c_const + c_w * Real.exp (-((2 + 1 / α) * x))) := by
      have hpos : 0 ≤ Real.cos q * (c_const + c_w * Real.exp (-((2 + 1 / α) * x))) := by
        positivity
      nlinarith only [hsinh_ge, hpos]
    linarith only [h1, h2]
  have h0_1m : 0 ≤ (1 - Real.exp (-x)) / x :=
    div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]) hx_pos.le
  by_cases hp8 : p ≤ 8
  · have hR1 : (2 / 5 : ℝ) * L ≤ Real.cos q * c_const :=
      mid_high_p_c_const_two_fifths hp4.le hp8
    have htan4 : (p - 2) * Real.tan q ^ 2 ≤ 2 := by
      have hanti := tan_sq_fn_anti (show (4 : ℝ) ∈ Ioi 2 by norm_num)
        (mem_Ioi.mpr hp) hp4.le
      dsimp only at hanti
      have h4val : ((4 : ℝ) - 2) * Real.tan (Real.pi / 4) ^ 2 = 2 := by
        rw [Real.tan_pi_div_four]; norm_num
      linarith only [hanti, h4val]
    have hR2 : 2 * L ≤ Real.cos q * c_w := by
      rw [Real.tan_eq_sin_div_cos, div_pow, ← mul_div_assoc] at htan4
      have h1 : (p - 2) * Real.sin q ^ 2 ≤ 2 * Real.cos q ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hcos)).mp htan4
      have h2 : Real.cos q * c_w = 2 * (p - 2) * Real.cos q ^ 2 / p ^ 2 := by
        simp only [c_w]; ring
      rw [h2]; simp only [L]
      rw [show 2 * ((p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2)) =
        (p - 2) ^ 2 * Real.sin q ^ 2 / p ^ 2 by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (by linarith : 0 ≤ p - 2) (sq_nonneg p))
      convert hmul using 1 <;> ring
    have hexp_ge : Real.exp (-(3 * x)) ≤ Real.exp (-((2 + 1 / α) * x)) := by
      apply Real.exp_le_exp.mpr
      have hα1 : 1 ≤ α := by simp only [α]; linarith
      have hinv : 1 / α ≤ 1 := (div_le_one hα_pos).mpr hα1
      nlinarith only [hinv, hx_pos]
    have h1m_le : ((1 - Real.exp (-x)) / x) ^ 2 ≤ (2 / (2 + x)) ^ 2 :=
      pow_le_pow_left₀ h0_1m (one_sub_exp_neg_div_le hx_pos) 2
    by_cases hx12 : 1.2 ≤ x
    · have hlt : (2 / (2 + x)) ^ 2 < 2 / 5 := by
        rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith only [hx12]
      have hpos2 : 0 < Real.cos q * c_w * Real.exp (-((2 + 1 / α) * x)) := by positivity
      have hlt2 := mul_lt_mul_of_pos_right (lt_of_le_of_lt h1m_le hlt) hL_pos
      linarith only [hlt2, hR1, hpos2]
    · have hx12' : x ≤ 1.2 := le_of_not_ge hx12
      have hpade3 : ((2 - x) / (2 + x)) ^ 3 ≤ Real.exp (-(3 * x)) := by
        have h1 := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
          (exp_neg_ge_pade hx_pos.le) 3
        have h2 : Real.exp (-x) ^ 3 = Real.exp (-(3 * x)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        linarith only [h1, h2]
      have hstrict : (2 / (2 + x)) ^ 2 < 2 / 5 + 2 * ((2 - x) / (2 + x)) ^ 3 := by
        have hden : 0 < 5 * (2 + x) ^ 3 := by positivity
        have hnum : 0 < 14 - 29 * x + 18 * x ^ 2 - 2 * x ^ 3 := by
          have h3 : 2 * x ^ 3 ≤ 2.4 * x ^ 2 := by nlinarith only [hx12', sq_nonneg x]
          nlinarith only [h3, sq_nonneg (x - 29 / 31.2)]
        have hid : (2 / 5 + 2 * ((2 - x) / (2 + x)) ^ 3) - (2 / (2 + x)) ^ 2 =
            4 * (14 - 29 * x + 18 * x ^ 2 - 2 * x ^ 3) / (5 * (2 + x) ^ 3) := by
          have hne : (2 + x : ℝ) ≠ 0 := by linarith
          field_simp; ring
        have hpos : 0 < 4 * (14 - 29 * x + 18 * x ^ 2 - 2 * x ^ 3) / (5 * (2 + x) ^ 3) :=
          div_pos (by linarith only [hnum]) hden
        linarith only [hid, hpos]
      have hlt1 : ((1 - Real.exp (-x)) / x) ^ 2 < 2 / 5 + 2 * Real.exp (-(3 * x)) := by
        linarith only [h1m_le, hstrict, hpade3]
      have hlt2 := mul_lt_mul_of_pos_right hlt1 hL_pos
      have hterm2 : (2 * L) * Real.exp (-(3 * x)) ≤
          Real.cos q * c_w * Real.exp (-((2 + 1 / α) * x)) :=
        mul_le_mul hR2 hexp_ge (Real.exp_pos _).le (by positivity)
      linarith only [hlt2, hR1, hterm2]
  · have hp8' : 8 ≤ p := le_of_not_ge hp8
    have hR1 : (1 / 4 : ℝ) * L < Real.cos q * c_const := high_p_c_const_quarter hp4.le
    have htan8 : (p - 2) * Real.tan q ^ 2 ≤ 8 / 7 := tan_sq_bound_eight hp8'
    have hR2 : (7 / 2 : ℝ) * L ≤ Real.cos q * c_w := by
      rw [Real.tan_eq_sin_div_cos, div_pow, ← mul_div_assoc] at htan8
      have h1 : (p - 2) * Real.sin q ^ 2 ≤ 8 / 7 * Real.cos q ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hcos)).mp htan8
      have h2 : Real.cos q * c_w = 2 * (p - 2) * Real.cos q ^ 2 / p ^ 2 := by
        simp only [c_w]; ring
      rw [h2]; simp only [L]
      rw [show (7 / 2 : ℝ) * ((p - 2) ^ 2 * Real.sin q ^ 2 / (2 * p ^ 2)) =
        7 * (p - 2) ^ 2 * Real.sin q ^ 2 / (4 * p ^ 2) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (by linarith : 0 ≤ 7 * (p - 2)) (sq_nonneg p))
      convert hmul using 1 <;> ring
    by_cases hx17 : 1.7 ≤ x
    · have hle : ((1 - Real.exp (-x)) / x) ^ 2 ≤ 1 / 4 := by
        by_cases hx4 : x ≤ 4
        · have hq := one_sub_exp_neg_div_le_quad hx_pos hx4
          have hq' : 16 / (4 + x) ^ 2 ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith only [hx17]
          have := pow_le_pow_left₀ h0_1m (hq.trans hq') 2
          linarith only [this]
        · have hx4' : 4 ≤ x := le_of_not_ge hx4
          have h1 : (1 - Real.exp (-x)) / x ≤ 1 / 2 := by
            rw [div_le_iff₀ hx_pos]; linarith [Real.exp_pos (-x)]
          have := pow_le_pow_left₀ h0_1m h1 2
          linarith only [this]
      have hpos2 : 0 < Real.cos q * c_w * Real.exp (-((2 + 1 / α) * x)) := by positivity
      have hle2 := mul_le_mul_of_nonneg_right hle hL_pos.le
      linarith only [hle2, hR1, hpos2]
    · have hx17' : x ≤ 1.7 := le_of_not_ge hx17
      have hq := one_sub_exp_neg_div_le_quad hx_pos (by linarith)
      have h1m_le : ((1 - Real.exp (-x)) / x) ^ 2 ≤ (16 / (4 + x) ^ 2) ^ 2 :=
        pow_le_pow_left₀ h0_1m hq 2
      have hexp_ge : Real.exp (-(7 / 3 * x)) ≤ Real.exp (-((2 + 1 / α) * x)) := by
        apply Real.exp_le_exp.mpr
        have hα3 : 3 ≤ α := by simp only [α]; linarith
        have hinv : 1 / α ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hα_pos (by norm_num)]; linarith
        nlinarith only [hinv, hx_pos]
      have hpade3 : ((18 - 7 * x) / (18 + 7 * x)) ^ 3 ≤ Real.exp (-(7 / 3 * x)) := by
        have h1 := exp_neg_ge_pade (show 0 ≤ 7 * x / 9 by positivity)
        have hrew : (2 - 7 * x / 9) / (2 + 7 * x / 9) = (18 - 7 * x) / (18 + 7 * x) := by
          have hne1 : (2 + 7 * x / 9 : ℝ) ≠ 0 := by linarith
          have hne2 : (18 + 7 * x : ℝ) ≠ 0 := by linarith
          field_simp; ring
        rw [hrew] at h1
        have h2 := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 3
        have h3 : Real.exp (-(7 * x / 9)) ^ 3 = Real.exp (-(7 / 3 * x)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        linarith only [h2, h3]
      have hstair :
          (16 / (4 + x) ^ 2) ^ 2 < 1 / 4 + 7 / 2 * ((18 - 7 * x) / (18 + 7 * x)) ^ 3 := by
        by_cases h1 : x ≤ 0.64
        · exact staircase_step hx_pos.le h1 (by norm_num) (by norm_num) (by norm_num)
        · by_cases h2 : x ≤ 0.99
          · exact staircase_step (le_of_not_ge h1) h2 (by norm_num) (by norm_num) (by norm_num)
          · by_cases h3 : x ≤ 1.21
            · exact staircase_step (le_of_not_ge h2) h3 (by norm_num) (by norm_num) (by norm_num)
            · by_cases h4 : x ≤ 1.37
              · exact staircase_step (le_of_not_ge h3) h4 (by norm_num) (by norm_num) (by norm_num)
              · by_cases h5 : x ≤ 1.52
                · exact staircase_step (le_of_not_ge h4) h5 (by norm_num) (by norm_num)
                    (by norm_num)
                · exact staircase_step (le_of_not_ge h5) hx17' (by norm_num) (by norm_num)
                    (by norm_num)
      have hlt1 : ((1 - Real.exp (-x)) / x) ^ 2 < 1 / 4 + 7 / 2 * Real.exp (-(7 / 3 * x)) := by
        linarith only [h1m_le, hstair, hpade3]
      have hlt2 := mul_lt_mul_of_pos_right hlt1 hL_pos
      have hterm2 : (7 / 2 * L) * Real.exp (-(7 / 3 * x)) ≤
          Real.cos q * c_w * Real.exp (-((2 + 1 / α) * x)) :=
        mul_le_mul hR2 hexp_ge (Real.exp_pos _).le (by positivity)
      linarith only [hlt2, hR1, hterm2]

private lemma master_discriminant_lt_gt_four_gt_one {p w : ℝ} (hp4 : 4 < p) (hw1 : 1 < w) :
    Real.sin (Real.pi / p) ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2 <
      Real.cos (Real.pi / p) * ((w - 1) ^ 2 / (2 * w)) *
        ((-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) +
          2 * (p - 2) * Real.cos (Real.pi / p) / p ^ 2 * w ^ (p - 1)) := by
  have hp : 2 < p := by linarith
  have hw : 0 < w := by linarith
  set t := Real.log w
  set α := (p - 2) / 2
  set q := Real.pi / p
  have hcos : 0 < Real.cos q := cos_pi_div_pos' hp
  have hα_pos : 0 < α := by simp only [α]; linarith
  have ht_pos : 0 < t := Real.log_pos hw1
  set c_const := -1 + Real.cos q + 2 * Real.sin q / p
  set c_w := 2 * (p - 2) * Real.cos q / p ^ 2
  have hcc_pos : 0 < c_const := one_sub_cos_lt_two_sin_div_aux hp
  have hw_exp : w = Real.exp t := (Real.exp_log hw).symm
  have hw_alpha : w ^ (p / 2 - 1) = Real.exp (α * t) := by
    rw [Real.rpow_def_of_pos hw]; congr 1; simp only [α, t]; ring
  have hw_pm1 : w ^ (p - 1) = Real.exp ((2 * α + 1) * t) := by
    rw [Real.rpow_def_of_pos hw]; congr 1; simp only [α, t]; ring
  have htan : (p - 2) * Real.tan q ^ 2 ≤ 4 := tan_sq_bound (by linarith)
  have h1 : 1 - Real.exp (-(α * t)) ≤ α * t := by
    linarith [Real.add_one_le_exp (-(α * t))]
  have h0 : 0 ≤ 1 - Real.exp (-(α * t)) := by
    have : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hα_pos, ht_pos])
    linarith
  have h2 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hratio : (1 - Real.exp (-(α * t))) ^ 2 ≤ α ^ 2 * (Real.exp t - 1) ^ 2 := by
    have hle : 1 - Real.exp (-(α * t)) ≤ α * (Real.exp t - 1) := by
      nlinarith only [h1, h2, hα_pos]
    have hsq := pow_le_pow_left₀ h0 hle 2
    simpa [mul_pow] using hsq
  have htrig : Real.sin q ^ 2 * α ^ 2 ≤ (p - 2) * Real.cos q ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, ← mul_div_assoc] at htan
    have h3 : (p - 2) * Real.sin q ^ 2 ≤ 4 * Real.cos q ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hcos)).mp htan
    simp only [α]
    nlinarith only [h3, hp, sq_nonneg (Real.sin q)]
  have hlhs_eq :
      Real.sin q ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2 =
        Real.exp (2 * α * t) / p ^ 2 * (Real.sin q ^ 2 * (1 - Real.exp (-(α * t))) ^ 2) := by
    rw [hw_alpha]
    have h4 : Real.exp (2 * α * t) * (1 - Real.exp (-(α * t))) ^ 2 =
        (1 - Real.exp (α * t)) ^ 2 := by
      have he1 : Real.exp (2 * α * t) * Real.exp (-(α * t)) = Real.exp (α * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (2 * α * t) * Real.exp (-(α * t)) ^ 2 = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add,
          show 2 * α * t + (-(α * t) + -(α * t)) = 0 by ring, Real.exp_zero]
      have he3 : Real.exp (α * t) ^ 2 = Real.exp (2 * α * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      linear_combination -2 * he1 + he2 - he3
    linear_combination -(Real.sin q ^ 2 / p ^ 2) * h4
  have hrhs_term :
      Real.cos q * ((w - 1) ^ 2 / (2 * w)) * (c_w * w ^ (p - 1)) =
        Real.exp (2 * α * t) / p ^ 2 * ((p - 2) * Real.cos q ^ 2 * (Real.exp t - 1) ^ 2) := by
    rw [hw_pm1, hw_exp]
    have he' : Real.exp ((2 * α + 1) * t) = Real.exp (2 * α * t) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he']
    simp only [c_w]
    have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hp_ne : p ≠ 0 := by linarith
    field_simp
  have hle_w :
      Real.sin q ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2 ≤
        Real.cos q * ((w - 1) ^ 2 / (2 * w)) * (c_w * w ^ (p - 1)) := by
    rw [hlhs_eq, hrhs_term]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hstep1 : Real.sin q ^ 2 * (1 - Real.exp (-(α * t))) ^ 2 ≤
        Real.sin q ^ 2 * (α ^ 2 * (Real.exp t - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
    have hstep2 : Real.sin q ^ 2 * α ^ 2 * (Real.exp t - 1) ^ 2 ≤
        (p - 2) * Real.cos q ^ 2 * (Real.exp t - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right htrig (sq_nonneg _)
    linarith only [hstep1, hstep2]
  have hcc_term : 0 < Real.cos q * ((w - 1) ^ 2 / (2 * w)) * c_const := by
    have hwm1 : 0 < (w - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    positivity
  linarith only [hle_w, hcc_term]

/-- Strict master discriminant inequality for `p > 2`, `w > 0`, and `w ≠ 1`. -/
theorem master_discriminant_lt {p w : ℝ} (hp : 2 < p) (hw : 0 < w) (hw1 : w ≠ 1) :
    Real.sin (Real.pi / p) ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2 <
      Real.cos (Real.pi / p) * ((w - 1) ^ 2 / (2 * w)) *
        ((-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) +
          2 * (p - 2) * Real.cos (Real.pi / p) / p ^ 2 * w ^ (p - 1)) := by
  by_cases hp4 : p ≤ 4
  · exact master_discriminant_lt_le_four hp hp4 hw hw1
  · rcases lt_or_gt_of_ne hw1 with hlt | hgt
    · exact master_discriminant_lt_gt_four_lt_one (lt_of_not_ge hp4) hw hlt
    · exact master_discriminant_lt_gt_four_gt_one (lt_of_not_ge hp4) hgt

/-- Master discriminant inequality for `p > 2` and `w > 0`. -/
theorem master_discriminant_ineq {p w : ℝ} (hp : 2 < p) (hw : 0 < w) :
    Real.sin (Real.pi / p) ^ 2 / p ^ 2 * (1 - w ^ (p / 2 - 1)) ^ 2 ≤
      Real.cos (Real.pi / p) * ((w - 1) ^ 2 / (2 * w)) *
        ((-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) +
          2 * (p - 2) * Real.cos (Real.pi / p) / p ^ 2 * w ^ (p - 1)) := by
  by_cases hw1 : w = 1
  · subst hw1; simp
  · exact (master_discriminant_lt hp hw hw1).le

end

end Papers.arxiv_2511_01084
