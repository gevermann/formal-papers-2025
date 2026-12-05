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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2511_01084.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

/-!
# Pointwise Analytic and Elementary Inequalities

This module proves the core pointwise real-variable lemmas used in the proof of the sharp
pointwise majorant for the generalized M. Riesz conjugate function theorem:
- `one_sub_cos_le_two_sin_div` and `one_sub_cos_lt_two_sin_div`;
- `H_lemaimpo`, `Phi_leka`, `Phi_leka_nonpos`, and `lemma_leka` (third derivative bound);
- `lemma_lemaimpo` (trigonometric majorization on `[0, π]`);
- `lemma_shtune_limit` and `lemma_shtune`;
- `U_lemapm`, `V_lemapm`, `g_lemapm`, and `lemma_lemapm_ge`;
- `claim_rpow_le_quad`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2511_01084

open Real Set

public section

/-! ### Private analytic helpers -/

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
  have h := mono_nonneg_of_deriv hax (fun t ht ↦ (hf t ht).neg)
    (fun t ht ↦ by linarith [hnonpos t ht])
  simp only [Pi.neg_apply] at h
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


private lemma sinh_ge_self {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have := mono_nonneg_of_deriv hu
    (f := fun t ↦ Real.sinh t - t)
    (f' := fun t ↦ Real.cosh t - 1)
    (fun t _ ↦ (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t))
    (fun t _ ↦ by linarith [Real.one_le_cosh t])
  simpa using this


/-! ### Item 1: Positivity of `-1 + cos (π / p) + 2 sin (π / p) / p` -/

/-- Strict positivity `-1 + cos(π / p) + 2 sin(π / p) / p > 0` for `p > 2`. -/
theorem one_sub_cos_lt_two_sin_div {p : ℝ} (hp : 2 < p) :
    0 < -1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p := by
  set x := Real.pi / (2 * p)
  have hx0 : 0 < x := div_pos Real.pi_pos (by linarith)
  have hx4 : x < Real.pi / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    nlinarith [Real.pi_pos]
  have h2x : Real.pi / p = 2 * x := by simp only [x]; ring
  have h2p : 2 / p = 4 * x / Real.pi := by
    simp only [x]; field_simp; ring
  have hfactor :
      -1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p =
        2 * Real.sin x * (4 / Real.pi * x * Real.cos x - Real.sin x) := by
    rw [h2x, Real.cos_two_mul', Real.sin_two_mul]
    have hmul : 2 * (2 * Real.sin x * Real.cos x) / p =
        (2 / p) * (2 * Real.sin x * Real.cos x) := by ring
    rw [hmul, h2p]
    linear_combination Real.sin_sq_add_cos_sq x
  rw [hfactor]
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hfpos : 0 < 4 / Real.pi * x * Real.cos x - Real.sin x := by
    refine strict_concave_pos_of_endpoints (a := 0) (b := Real.pi / 4)
      (f := fun t ↦ 4 / Real.pi * t * Real.cos t - Real.sin t)
      (f' := fun t ↦ (4 / Real.pi - 1) * Real.cos t - 4 / Real.pi * t * Real.sin t)
      (f'' := fun t ↦ (1 - 8 / Real.pi) * Real.sin t - 4 / Real.pi * t * Real.cos t)
      (by positivity) hx0 hx4 (by simp) ?_ ?_ ?_ ?_
    · have h1 : 4 / Real.pi * (Real.pi / 4) = 1 := by field_simp
      rw [h1, one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four, sub_self]
    · intro t _
      have h1 : HasDerivAt (fun u ↦ 4 / Real.pi * u) (4 / Real.pi) t := by
        simpa using (hasDerivAt_id' t).const_mul (4 / Real.pi)
      convert (h1.fun_mul (Real.hasDerivAt_cos t)).fun_sub (Real.hasDerivAt_sin t) using 1
      ring
    · intro t _
      have h1 : HasDerivAt (fun u ↦ 4 / Real.pi * u) (4 / Real.pi) t := by
        simpa using (hasDerivAt_id' t).const_mul (4 / Real.pi)
      convert ((Real.hasDerivAt_cos t).const_mul (4 / Real.pi - 1)).fun_sub
        (h1.fun_mul (Real.hasDerivAt_sin t)) using 1
      ring
    · intro t ht
      have ht0 : 0 < t := ht.1
      have hst : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
      have hct : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have h18 : 1 - 8 / Real.pi < 0 := by
        rw [sub_lt_zero, one_lt_div Real.pi_pos]; linarith
      have hterm2 : 0 < 4 / Real.pi * t * Real.cos t := by
        have : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
        positivity
      nlinarith
  positivity

/-- Nonnegativity `0 ≤ -1 + cos(π / p) + 2 sin(π / p) / p` for `p ≥ 2`. -/
theorem one_sub_cos_le_two_sin_div {p : ℝ} (hp : 2 ≤ p) :
    0 ≤ -1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  · exact (one_sub_cos_lt_two_sin_div hgt).le

/-! ### Item 2: Auxiliary functions `H_lemaimpo`, `Phi_leka`, and third derivative bound -/

/-- Auxiliary function `H(y)` in the proof of the trigonometric majorization lemma. -/
noncomputable def H_lemaimpo (p y : ℝ) : ℝ :=
  Real.cos (Real.pi / p) - Real.cos (2 * Real.arccos y / p) +
    2 * y * Real.sin (Real.pi / p) / p -
    y ^ 2 * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)

/-- Defining equation for `H_lemaimpo`. -/
theorem H_lemaimpo_def (p y : ℝ) :
    H_lemaimpo p y =
      Real.cos (Real.pi / p) - Real.cos (2 * Real.arccos y / p) +
        2 * y * Real.sin (Real.pi / p) / p -
        y ^ 2 * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) := by rfl

/-- Numerator `Φ(p, s)` of the third derivative `H'''(cos s)`. -/
noncomputable def Phi_leka (p s : ℝ) : ℝ :=
  6 * p * Real.cos (2 * s / p) * Real.sin (2 * s) -
    2 * (-4 + p ^ 2 + 2 * (2 + p ^ 2) * Real.cos s ^ 2) * Real.sin (2 * s / p)

/-- Defining equation for `Phi_leka`. -/
theorem Phi_leka_def (p s : ℝ) :
    Phi_leka p s =
      6 * p * Real.cos (2 * s / p) * Real.sin (2 * s) -
        2 * (-4 + p ^ 2 + 2 * (2 + p ^ 2) * Real.cos s ^ 2) * Real.sin (2 * s / p) := by rfl

/-- Nonpositivity `Phi_leka p s ≤ 0` for `p ≥ 2` and `s ∈ [0, π]`. -/
theorem Phi_leka_nonpos {p s : ℝ} (hp : 2 ≤ p) (hs : s ∈ Icc 0 Real.pi) :
    Phi_leka p s ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have h2sp_mem : ∀ t ∈ Icc 0 s, 2 * t / p ∈ Icc 0 Real.pi := fun t ht ↦ by
    refine ⟨div_nonneg (by linarith [ht.1]) hp0.le, ?_⟩
    rw [div_le_iff₀ hp0]
    have htpi : t ≤ Real.pi := ht.2.trans hs.2
    nlinarith [Real.pi_pos]
  have hg_nonneg : ∀ t ∈ Icc 0 s,
      0 ≤ 2 * Real.cos (2 * t / p) * Real.sin t - p * Real.cos t * Real.sin (2 * t / p) := by
    intro t ht
    have h0 := mono_nonneg_of_deriv ht.1
      (f := fun u ↦ 2 * Real.cos (2 * u / p) * Real.sin u -
        p * Real.cos u * Real.sin (2 * u / p))
      (f' := fun u ↦ (p - 4 / p) * Real.sin u * Real.sin (2 * u / p))
      (fun u _ ↦ by
        have hlin : HasDerivAt (fun v ↦ 2 * v / p) (2 / p) u := by
          simpa using ((hasDerivAt_id' u).const_mul 2).div_const p
        have hc : HasDerivAt (fun v ↦ Real.cos (2 * v / p))
            (-Real.sin (2 * u / p) * (2 / p)) u := (Real.hasDerivAt_cos _).comp u hlin
        have hsn : HasDerivAt (fun v ↦ Real.sin (2 * v / p))
            (Real.cos (2 * u / p) * (2 / p)) u := (Real.hasDerivAt_sin _).comp u hlin
        convert ((hc.const_mul 2).fun_mul (Real.hasDerivAt_sin u)).fun_sub
          (((Real.hasDerivAt_cos u).const_mul p).fun_mul hsn) using 1
        field_simp; ring)
      (fun u hu ↦ by
        have hu' : u ∈ Icc 0 s := ⟨hu.1, hu.2.trans ht.2⟩
        have hsu : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu'.1 (hu'.2.trans hs.2)
        have hsu2 : 0 ≤ Real.sin (2 * u / p) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (h2sp_mem u hu').1 (h2sp_mem u hu').2
        have hp4 : 0 ≤ p - 4 / p := by
          rw [sub_nonneg, div_le_iff₀ hp0]; nlinarith
        positivity)
    simpa using h0
  have hPhi_anti := anti_nonpos_of_deriv hs.1
    (f := Phi_leka p)
    (f' := fun u ↦ -(8 * (p ^ 2 - 1) / p) * Real.sin u *
      (2 * Real.cos (2 * u / p) * Real.sin u - p * Real.cos u * Real.sin (2 * u / p)))
    (fun u _ ↦ by
      have hfun : Phi_leka p = fun v ↦
          6 * p * Real.cos (2 * v / p) * Real.sin (2 * v) -
            2 * (-4 + p ^ 2 + 2 * (2 + p ^ 2) * Real.cos v ^ 2) * Real.sin (2 * v / p) := by
        ext v; exact Phi_leka_def p v
      rw [hfun]
      have hlin : HasDerivAt (fun v ↦ 2 * v / p) (2 / p) u := by
        simpa using ((hasDerivAt_id' u).const_mul 2).div_const p
      have hc : HasDerivAt (fun v ↦ Real.cos (2 * v / p))
          (-Real.sin (2 * u / p) * (2 / p)) u := (Real.hasDerivAt_cos _).comp u hlin
      have hsn : HasDerivAt (fun v ↦ Real.sin (2 * v / p))
          (Real.cos (2 * u / p) * (2 / p)) u := (Real.hasDerivAt_sin _).comp u hlin
      have hmul2 : HasDerivAt (fun v ↦ 2 * v) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul 2
      have h2u : HasDerivAt (fun v ↦ Real.sin (2 * v)) (Real.cos (2 * u) * 2) u :=
        (Real.hasDerivAt_sin (2 * u)).comp u hmul2
      have hcos2 : HasDerivAt (fun v ↦ Real.cos v ^ 2) (2 * Real.cos u * (-Real.sin u)) u := by
        convert (Real.hasDerivAt_cos u).fun_pow 2 using 1
        norm_num
      have hpoly : HasDerivAt (fun v ↦ 2 * (-4 + p ^ 2 + 2 * (2 + p ^ 2) * Real.cos v ^ 2))
          (2 * (2 * (2 + p ^ 2) * (2 * Real.cos u * (-Real.sin u)))) u := by
        simpa using (((hasDerivAt_const u (-4 + p ^ 2)).fun_add
          (hcos2.const_mul (2 * (2 + p ^ 2)))).const_mul 2)
      convert ((hc.const_mul (6 * p)).fun_mul h2u).fun_sub (hpoly.fun_mul hsn) using 1
      have hsin2 : Real.sin (2 * u) = 2 * Real.sin u * Real.cos u := Real.sin_two_mul u
      have hcos2' : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := Real.cos_two_mul u
      have hpyth : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq u]
      rw [hsin2, hcos2']
      field_simp
      linear_combination -16 * (p ^ 2 - 1) * Real.cos (2 * u / p) * hpyth)
    (fun u hu ↦ by
      have hsu : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans hs.2)
      have hg := hg_nonneg u hu
      have hp1 : 0 ≤ 8 * (p ^ 2 - 1) / p := by
        apply div_nonneg (by nlinarith) hp0.le
      have hprod : 0 ≤ 8 * (p ^ 2 - 1) / p * Real.sin u *
          (2 * Real.cos (2 * u / p) * Real.sin u - p * Real.cos u * Real.sin (2 * u / p)) := by
        positivity
      linarith)
  have hPhi0 : Phi_leka p 0 = 0 := by simp [Phi_leka_def]
  linarith

private lemma hasDerivAt_H_lemaimpo {p y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    HasDerivAt (H_lemaimpo p)
      (-(2 / p) * Real.sin (2 * Real.arccos y / p) / Real.sqrt (1 - y ^ 2) +
        2 * Real.sin (Real.pi / p) / p -
        2 * y * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)) y := by
  have hfun : H_lemaimpo p = fun v ↦
      Real.cos (Real.pi / p) - Real.cos (2 * Real.arccos v / p) +
        2 * v * Real.sin (Real.pi / p) / p -
        v ^ 2 * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) := by
    ext v; exact H_lemaimpo_def p v
  rw [hfun]
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - y ^ 2))) y :=
    Real.hasDerivAt_arccos (by linarith [hy.1]) (by linarith [hy.2])
  have harg : HasDerivAt (fun v ↦ 2 * Real.arccos v / p)
      (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p) y := (harc.const_mul 2).div_const p
  have hcos : HasDerivAt (fun v ↦ Real.cos (2 * Real.arccos v / p))
      (-Real.sin (2 * Real.arccos y / p) * (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p)) y :=
    (Real.hasDerivAt_cos _).comp y harg
  have hlin : HasDerivAt (fun v ↦ 2 * v * Real.sin (Real.pi / p) / p)
      (2 * Real.sin (Real.pi / p) / p) y := by
    have h1 : HasDerivAt (fun v ↦ v * (2 * Real.sin (Real.pi / p) / p))
        (1 * (2 * Real.sin (Real.pi / p) / p)) y := (hasDerivAt_id' y).mul_const _
    simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using h1
  have hquad : HasDerivAt
      (fun v ↦ v ^ 2 * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p))
      (2 * y * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)) y := by
    simpa using (hasDerivAt_pow 2 y).mul_const
      (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)
  convert (((hasDerivAt_const y _).fun_sub hcos).fun_add hlin).fun_sub hquad using 1
  ring

private lemma hasDerivAt_H1_lemaimpo {p y : ℝ} (hp : 0 < p) (hy : y ∈ Ioo (-1) 1) :
    HasDerivAt
      (fun v ↦ -(2 / p) * Real.sin (2 * Real.arccos v / p) / Real.sqrt (1 - v ^ 2) +
        2 * Real.sin (Real.pi / p) / p -
        2 * v * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p))
      (4 / p ^ 2 * Real.cos (2 * Real.arccos y / p) / (1 - y ^ 2) -
        2 / p * y * Real.sin (2 * Real.arccos y / p) / (Real.sqrt (1 - y ^ 2)) ^ 3 -
        2 * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)) y := by
  have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hsq_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr h1y
  have hsq2 : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1y.le
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - y ^ 2))) y :=
    Real.hasDerivAt_arccos (by linarith [hy.1]) (by linarith [hy.2])
  have harg : HasDerivAt (fun v ↦ 2 * Real.arccos v / p)
      (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p) y := (harc.const_mul 2).div_const p
  have hsin : HasDerivAt (fun v ↦ Real.sin (2 * Real.arccos v / p))
      (Real.cos (2 * Real.arccos y / p) * (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p)) y :=
    (Real.hasDerivAt_sin _).comp y harg
  have hsqrt : HasDerivAt (fun v ↦ Real.sqrt (1 - v ^ 2))
      ((-2 * y) / (2 * Real.sqrt (1 - y ^ 2))) y := by
    have hinner : HasDerivAt (fun v ↦ 1 - v ^ 2) (-2 * y) y := by
      convert (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y) using 1; ring
    exact hinner.sqrt h1y.ne'
  have hquot : HasDerivAt
      (fun v ↦ -(2 / p) * Real.sin (2 * Real.arccos v / p) / Real.sqrt (1 - v ^ 2))
      (((-(2 / p) * (Real.cos (2 * Real.arccos y / p) * (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p))) *
          Real.sqrt (1 - y ^ 2) -
        (-(2 / p) * Real.sin (2 * Real.arccos y / p)) * ((-2 * y) / (2 * Real.sqrt (1 - y ^ 2)))) /
        Real.sqrt (1 - y ^ 2) ^ 2) y :=
    (hsin.const_mul (-(2 / p))).fun_div hsqrt hsq_pos.ne'
  have hlin : HasDerivAt
      (fun v ↦ 2 * v * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p))
      (2 * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)) y := by
    simpa using ((hasDerivAt_id' y).const_mul 2).mul_const
      (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)
  convert (hquot.fun_add (hasDerivAt_const y _)).fun_sub hlin using 1
  have hsq_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := hsq_pos.ne'
  have hp_ne : p ≠ 0 := hp.ne'
  have h1y_ne : 1 - y ^ 2 ≠ 0 := h1y.ne'
  field_simp
  rw [show Real.sqrt (1 - y ^ 2) ^ 3 = Real.sqrt (1 - y ^ 2) ^ 2 * Real.sqrt (1 - y ^ 2) by ring,
    hsq2]
  ring

private lemma hasDerivAt_H2_lemaimpo {p y : ℝ} (hp : 0 < p) (hy : y ∈ Ioo (-1) 1) :
    HasDerivAt
      (fun v ↦ 4 / p ^ 2 * Real.cos (2 * Real.arccos v / p) / (1 - v ^ 2) -
        2 / p * v * Real.sin (2 * Real.arccos v / p) / (Real.sqrt (1 - v ^ 2)) ^ 3 -
        2 * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p))
      ((12 * p * y * Real.sqrt (1 - y ^ 2) * Real.cos (2 * Real.arccos y / p) -
        2 * (-4 + p ^ 2 + 2 * (2 + p ^ 2) * y ^ 2) * Real.sin (2 * Real.arccos y / p)) /
        (p ^ 3 * Real.sqrt (1 - y ^ 2) ^ 5)) y := by
  have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hsq_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr h1y
  have hsq2 : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1y.le
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - y ^ 2))) y :=
    Real.hasDerivAt_arccos (by linarith [hy.1]) (by linarith [hy.2])
  have harg : HasDerivAt (fun v ↦ 2 * Real.arccos v / p)
      (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p) y := (harc.const_mul 2).div_const p
  have hcos : HasDerivAt (fun v ↦ Real.cos (2 * Real.arccos v / p))
      (-Real.sin (2 * Real.arccos y / p) * (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p)) y :=
    (Real.hasDerivAt_cos _).comp y harg
  have hsin : HasDerivAt (fun v ↦ Real.sin (2 * Real.arccos v / p))
      (Real.cos (2 * Real.arccos y / p) * (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p)) y :=
    (Real.hasDerivAt_sin _).comp y harg
  have hinner : HasDerivAt (fun v ↦ 1 - v ^ 2) (-2 * y) y := by
    convert (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y) using 1; ring
  have hsqrt : HasDerivAt (fun v ↦ Real.sqrt (1 - v ^ 2))
      ((-2 * y) / (2 * Real.sqrt (1 - y ^ 2))) y :=
    hinner.sqrt h1y.ne'
  have hsqrt3 : HasDerivAt (fun v ↦ Real.sqrt (1 - v ^ 2) ^ 3)
      (3 * Real.sqrt (1 - y ^ 2) ^ 2 * ((-2 * y) / (2 * Real.sqrt (1 - y ^ 2)))) y :=
    hsqrt.fun_pow 3
  have ht1 : HasDerivAt (fun v ↦ 4 / p ^ 2 * Real.cos (2 * Real.arccos v / p) / (1 - v ^ 2))
      (((4 / p ^ 2 * (-Real.sin (2 * Real.arccos y / p) * (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p))) *
          (1 - y ^ 2) -
        (4 / p ^ 2 * Real.cos (2 * Real.arccos y / p)) * (-2 * y)) / (1 - y ^ 2) ^ 2) y :=
    (hcos.const_mul (4 / p ^ 2)).fun_div hinner h1y.ne'
  have hnum2 : HasDerivAt (fun v ↦ 2 / p * v * Real.sin (2 * Real.arccos v / p))
      (2 / p * Real.sin (2 * Real.arccos y / p) +
        2 / p * y * (Real.cos (2 * Real.arccos y / p) *
          (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p))) y := by
    have hlin2 : HasDerivAt (fun v ↦ 2 / p * v) (2 / p) y := by
      simpa using (hasDerivAt_id' y).const_mul (2 / p)
    exact hlin2.fun_mul hsin
  have ht2 : HasDerivAt
      (fun v ↦ 2 / p * v * Real.sin (2 * Real.arccos v / p) / Real.sqrt (1 - v ^ 2) ^ 3)
      (((2 / p * Real.sin (2 * Real.arccos y / p) +
          2 / p * y * (Real.cos (2 * Real.arccos y / p) *
            (2 * -(1 / Real.sqrt (1 - y ^ 2)) / p))) * Real.sqrt (1 - y ^ 2) ^ 3 -
        (2 / p * y * Real.sin (2 * Real.arccos y / p)) *
          (3 * Real.sqrt (1 - y ^ 2) ^ 2 * ((-2 * y) / (2 * Real.sqrt (1 - y ^ 2))))) /
        (Real.sqrt (1 - y ^ 2) ^ 3) ^ 2) y :=
    hnum2.fun_div hsqrt3 (pow_ne_zero 3 hsq_pos.ne')
  convert (ht1.fun_sub ht2).fun_sub (hasDerivAt_const y _) using 1
  set s := Real.sqrt (1 - y ^ 2)
  have hs_ne : s ≠ 0 := hsq_pos.ne'
  have hp_ne : p ≠ 0 := hp.ne'
  have h1y_eq : 1 - y ^ 2 = s ^ 2 := hsq2.symm
  rw [h1y_eq]
  field_simp
  ring_nf
  rw [show y ^ 2 = 1 - s ^ 2 by linarith [h1y_eq]]
  ring

private lemma iteratedDeriv_three_H_lemaimpo {p y : ℝ} (hp : 0 < p) (hy : y ∈ Ioo (-1) 1) :
    iteratedDeriv 3 (H_lemaimpo p) y =
      (12 * p * y * Real.sqrt (1 - y ^ 2) * Real.cos (2 * Real.arccos y / p) -
        2 * (-4 + p ^ 2 + 2 * (2 + p ^ 2) * y ^ 2) * Real.sin (2 * Real.arccos y / p)) /
        (p ^ 3 * Real.sqrt (1 - y ^ 2) ^ 5) := by
  let H1 : ℝ → ℝ := fun v ↦
    -(2 / p) * Real.sin (2 * Real.arccos v / p) / Real.sqrt (1 - v ^ 2) +
      2 * Real.sin (Real.pi / p) / p -
      2 * v * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)
  let H2 : ℝ → ℝ := fun v ↦
    4 / p ^ 2 * Real.cos (2 * Real.arccos v / p) / (1 - v ^ 2) -
      2 / p * v * Real.sin (2 * Real.arccos v / p) / (Real.sqrt (1 - v ^ 2)) ^ 3 -
      2 * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)
  have hopen : IsOpen (Ioo (-1 : ℝ) 1) := isOpen_Ioo
  have h1_ev : deriv (H_lemaimpo p) =ᶠ[nhds y] H1 := by
    filter_upwards [hopen.mem_nhds hy] with v hv
    exact (hasDerivAt_H_lemaimpo hv).deriv
  have h2_ev : deriv (deriv (H_lemaimpo p)) =ᶠ[nhds y] H2 := by
    filter_upwards [hopen.mem_nhds hy] with v hv
    have hev : deriv (H_lemaimpo p) =ᶠ[nhds v] H1 := by
      filter_upwards [hopen.mem_nhds hv] with w hw
      exact (hasDerivAt_H_lemaimpo hw).deriv
    rw [hev.deriv_eq]
    exact (hasDerivAt_H1_lemaimpo hp hv).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2_ev.deriv_eq]
  exact (hasDerivAt_H2_lemaimpo hp hy).deriv

/-- Third derivative formula and nonpositivity `H'''(cos s) ≤ 0` for `p ≥ 2` and `s ∈ (0, π)`. -/
theorem lemma_leka {p s : ℝ} (hp : 2 ≤ p) (hs : s ∈ Ioo 0 Real.pi) :
    iteratedDeriv 3 (H_lemaimpo p) (Real.cos s) =
      Phi_leka p s / (p ^ 3 * Real.sin s ^ 5) ∧
    iteratedDeriv 3 (H_lemaimpo p) (Real.cos s) ≤ 0 := by
  have hp0 : 0 < p := by linarith
  have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hcos_mem : Real.cos s ∈ Ioo (-1) 1 := by
    have hsq : Real.cos s ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq s, sq_pos_of_pos hsin_pos]
    exact ⟨by nlinarith, by nlinarith⟩
  have hsq : Real.sqrt (1 - Real.cos s ^ 2) = Real.sin s := by
    rw [show 1 - Real.cos s ^ 2 = Real.sin s ^ 2 by linarith [Real.sin_sq_add_cos_sq s]]
    exact Real.sqrt_sq hsin_pos.le
  have harc : Real.arccos (Real.cos s) = s := Real.arccos_cos hs.1.le hs.2.le
  have heq : iteratedDeriv 3 (H_lemaimpo p) (Real.cos s) =
      Phi_leka p s / (p ^ 3 * Real.sin s ^ 5) := by
    rw [iteratedDeriv_three_H_lemaimpo hp0 hcos_mem, hsq, harc, Phi_leka_def, Real.sin_two_mul]
    congr 1; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg (Phi_leka_nonpos hp (Ioo_subset_Icc_self hs)) (by positivity)

/-! ### Item 3: Trigonometric majorization lemma -/

private lemma H_lemaimpo_nonneg {p y : ℝ} (hp : 2 ≤ p) (hy : y ∈ Icc (-1) 1) :
    0 ≤ H_lemaimpo p y := by
  have hp0 : 0 < p := by linarith
  let H1 : ℝ → ℝ := fun v ↦
    -(2 / p) * Real.sin (2 * Real.arccos v / p) / Real.sqrt (1 - v ^ 2) +
      2 * Real.sin (Real.pi / p) / p -
      2 * v * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)
  let H2 : ℝ → ℝ := fun v ↦
    4 / p ^ 2 * Real.cos (2 * Real.arccos v / p) / (1 - v ^ 2) -
      2 / p * v * Real.sin (2 * Real.arccos v / p) / (Real.sqrt (1 - v ^ 2)) ^ 3 -
      2 * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p)
  have hH_cont : ContinuousOn (H_lemaimpo p) (Icc (-1) 1) := by
    have hfun : H_lemaimpo p = fun v ↦
        Real.cos (Real.pi / p) - Real.cos (2 * Real.arccos v / p) +
          2 * v * Real.sin (Real.pi / p) / p -
          v ^ 2 * (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) := by
      ext v; exact H_lemaimpo_def p v
    rw [hfun]
    fun_prop
  have hH0 : H_lemaimpo p 0 = 0 := by
    rw [H_lemaimpo_def, Real.arccos_zero]
    have : 2 * (Real.pi / 2) / p = Real.pi / p := by ring
    rw [this]; ring
  have hH1_val : H_lemaimpo p 1 = 0 := by
    rw [H_lemaimpo_def, Real.arccos_one]
    simp; ring
  have hH1_zero : H1 0 = 0 := by
    simp only [H1, Real.arccos_zero]
    have : 2 * (Real.pi / 2) / p = Real.pi / p := by ring
    rw [this]; norm_num; ring
  have hH2_anti : AntitoneOn H2 (Ioo (-1) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo (-1) 1)
    · exact fun v hv ↦ (hasDerivAt_H2_lemaimpo hp0 hv).continuousAt.continuousWithinAt
    · exact fun v hv ↦
        (hasDerivAt_H2_lemaimpo hp0 (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ioo] at hv
      have hdv := (hasDerivAt_H2_lemaimpo hp0 hv).deriv
      rw [hdv]
      set s := Real.arccos v
      have hs : s ∈ Ioo 0 Real.pi := by
        refine ⟨?_, ?_⟩
        · have h1 := Real.arccos_lt_arccos hv.1.le hv.2 le_rfl
          rwa [Real.arccos_one] at h1
        · have h2 := Real.arccos_lt_arccos le_rfl hv.1 hv.2.le
          rwa [Real.arccos_neg_one] at h2
      have hcos : Real.cos s = v := Real.cos_arccos hv.1.le hv.2.le
      have hsin_pos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
      have hsq : Real.sqrt (1 - v ^ 2) = Real.sin s := by
        rw [← hcos, show 1 - Real.cos s ^ 2 = Real.sin s ^ 2 by linarith [Real.sin_sq_add_cos_sq s]]
        exact Real.sqrt_sq hsin_pos.le
      have hnum :
          12 * p * v * Real.sqrt (1 - v ^ 2) * Real.cos (2 * Real.arccos v / p) -
            2 * (-4 + p ^ 2 + 2 * (2 + p ^ 2) * v ^ 2) * Real.sin (2 * Real.arccos v / p) =
            Phi_leka p s := by
        rw [show Real.arccos v = s from rfl, hsq, ← hcos, Phi_leka_def, Real.sin_two_mul]
        ring
      rw [hnum, hsq]
      exact div_nonpos_of_nonpos_of_nonneg (Phi_leka_nonpos hp (Ioo_subset_Icc_self hs))
        (by positivity)
  obtain ⟨c, hc, hHc⟩ := exists_hasDerivAt_eq_zero (show (0 : ℝ) < 1 by norm_num)
    (hH_cont.mono (Icc_subset_Icc_left (by norm_num)))
    (by rw [hH0, hH1_val])
    (fun v hv ↦ hasDerivAt_H_lemaimpo ⟨by linarith [hv.1], hv.2⟩)
  have hH1c : H1 c = 0 := hHc
  have hH1_neg_left : ∀ v ∈ Ioo (-1) 0, H1 v ≤ 0 := by
    intro v hv
    obtain ⟨ξ1, hξ1, h1⟩ := exists_hasDerivAt_eq_slope H1 H2 hv.2
      (fun w hw ↦ (hasDerivAt_H1_lemaimpo hp0
        ⟨hv.1.trans_le hw.1, hw.2.trans_lt (by norm_num)⟩).continuousAt.continuousWithinAt)
      (fun w hw ↦ hasDerivAt_H1_lemaimpo hp0 ⟨hv.1.trans hw.1, hw.2.trans (by norm_num)⟩)
    obtain ⟨ξ2, hξ2, h2⟩ := exists_hasDerivAt_eq_slope H1 H2 hc.1
      (fun w hw ↦ (hasDerivAt_H1_lemaimpo hp0
        ⟨by linarith [hw.1], hw.2.trans_lt hc.2⟩).continuousAt.continuousWithinAt)
      (fun w hw ↦ hasDerivAt_H1_lemaimpo hp0 ⟨by linarith [hw.1], hw.2.trans hc.2⟩)
    rw [hH1_zero] at h1 h2
    rw [hH1c, sub_self, zero_div] at h2
    have hge : H2 ξ2 ≤ H2 ξ1 := hH2_anti
      ⟨hv.1.trans hξ1.1, hξ1.2.trans (by norm_num)⟩
      ⟨by linarith [hξ2.1], hξ2.2.trans hc.2⟩
      (hξ1.2.le.trans hξ2.1.le)
    rw [h1, h2] at hge
    have : 0 ≤ (0 - H1 v) / (0 - v) := hge
    rw [le_div_iff₀ (by linarith [hv.2])] at this
    linarith
  have hH1_pos_mid : ∀ v ∈ Ioo 0 c, 0 ≤ H1 v := by
    intro v hv
    obtain ⟨ξ1, hξ1, h1⟩ := exists_hasDerivAt_eq_slope H1 H2 hv.1
      (fun w hw ↦ (hasDerivAt_H1_lemaimpo hp0
        ⟨by linarith [hw.1], hw.2.trans_lt (hv.2.trans hc.2)⟩).continuousAt.continuousWithinAt)
      (fun w hw ↦ hasDerivAt_H1_lemaimpo hp0 ⟨by linarith [hw.1], hw.2.trans (hv.2.trans hc.2)⟩)
    obtain ⟨ξ2, hξ2, h2⟩ := exists_hasDerivAt_eq_slope H1 H2 hv.2
      (fun w hw ↦ (hasDerivAt_H1_lemaimpo hp0
        ⟨by linarith [hv.1, hw.1], hw.2.trans_lt hc.2⟩).continuousAt.continuousWithinAt)
      (fun w hw ↦ hasDerivAt_H1_lemaimpo hp0 ⟨by linarith [hv.1, hw.1], hw.2.trans hc.2⟩)
    rw [hH1_zero] at h1
    rw [hH1c] at h2
    have hge : H2 ξ2 ≤ H2 ξ1 := hH2_anti
      ⟨by linarith [hξ1.1], hξ1.2.trans (hv.2.trans hc.2)⟩
      ⟨by linarith [hv.1, hξ2.1], hξ2.2.trans hc.2⟩
      (hξ1.2.le.trans hξ2.1.le)
    rw [h1, h2] at hge
    have hsum : 0 ≤ H1 v * (1 / v + 1 / (c - v)) := by
      have : (0 - H1 v) / (c - v) ≤ (H1 v - 0) / (v - 0) := hge
      have h1' : (H1 v - 0) / (v - 0) - (0 - H1 v) / (c - v) = H1 v * (1 / v + 1 / (c - v)) := by
        field_simp [hv.1.ne', (sub_pos.mpr hv.2).ne']; ring
      linarith
    have hpos : 0 < 1 / v + 1 / (c - v) :=
      add_pos (div_pos one_pos hv.1) (div_pos one_pos (sub_pos.mpr hv.2))
    nlinarith
  have hH1_neg_right : ∀ v ∈ Ioo c 1, H1 v ≤ 0 := by
    intro v hv
    obtain ⟨ξ1, hξ1, h1⟩ := exists_hasDerivAt_eq_slope H1 H2 hc.1
      (fun w hw ↦ (hasDerivAt_H1_lemaimpo hp0
        ⟨by linarith [hw.1], hw.2.trans_lt hc.2⟩).continuousAt.continuousWithinAt)
      (fun w hw ↦ hasDerivAt_H1_lemaimpo hp0 ⟨by linarith [hw.1], hw.2.trans hc.2⟩)
    obtain ⟨ξ2, hξ2, h2⟩ := exists_hasDerivAt_eq_slope H1 H2 hv.1
      (fun w hw ↦ (hasDerivAt_H1_lemaimpo hp0
        ⟨by linarith [hc.1, hw.1], hw.2.trans_lt hv.2⟩).continuousAt.continuousWithinAt)
      (fun w hw ↦ hasDerivAt_H1_lemaimpo hp0 ⟨by linarith [hc.1, hw.1], hw.2.trans hv.2⟩)
    rw [hH1_zero, hH1c, sub_self, zero_div] at h1
    rw [hH1c] at h2
    have hge : H2 ξ2 ≤ H2 ξ1 := hH2_anti
      ⟨by linarith [hξ1.1], hξ1.2.trans hc.2⟩
      ⟨by linarith [hc.1, hξ2.1], hξ2.2.trans hv.2⟩
      (hξ1.2.le.trans hξ2.1.le)
    rw [h1, h2] at hge
    have : (H1 v - 0) / (v - c) ≤ 0 := hge
    rw [div_le_iff₀ (sub_pos.mpr hv.1)] at this
    linarith
  rcases le_or_gt y 0 with hy0 | hy0
  · have hanti : AntitoneOn (H_lemaimpo p) (Icc (-1) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
      · exact hH_cont.mono (Icc_subset_Icc_right (by norm_num))
      · intro v hv
        rw [interior_Icc] at hv
        exact (hasDerivAt_H_lemaimpo
          ⟨hv.1, hv.2.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        rw [(hasDerivAt_H_lemaimpo ⟨hv.1, hv.2.trans (by norm_num)⟩).deriv]
        exact hH1_neg_left v hv
    have := hanti ⟨hy.1, hy0⟩ (right_mem_Icc.mpr (by norm_num)) hy0
    linarith
  · rcases le_or_gt y c with hyc | hyc
    · have hmono : MonotoneOn (H_lemaimpo p) (Icc 0 c) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
        · exact hH_cont.mono (Icc_subset_Icc (by norm_num) hc.2.le)
        · intro v hv
          rw [interior_Icc] at hv
          exact (hasDerivAt_H_lemaimpo
            ⟨by linarith [hv.1], hv.2.trans hc.2⟩).differentiableAt.differentiableWithinAt
        · intro v hv
          rw [interior_Icc] at hv
          rw [(hasDerivAt_H_lemaimpo ⟨by linarith [hv.1], hv.2.trans hc.2⟩).deriv]
          exact hH1_pos_mid v hv
      have := hmono (left_mem_Icc.mpr hc.1.le) ⟨hy0.le, hyc⟩ hy0.le
      linarith
    · have hanti : AntitoneOn (H_lemaimpo p) (Icc c 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc c 1)
        · exact hH_cont.mono (Icc_subset_Icc_left (by linarith [hc.1]))
        · intro v hv
          rw [interior_Icc] at hv
          exact (hasDerivAt_H_lemaimpo
            ⟨by linarith [hc.1, hv.1], hv.2⟩).differentiableAt.differentiableWithinAt
        · intro v hv
          rw [interior_Icc] at hv
          rw [(hasDerivAt_H_lemaimpo ⟨by linarith [hc.1, hv.1], hv.2⟩).deriv]
          exact hH1_neg_right v hv
      have := hanti ⟨hyc.le, hy.2⟩ (right_mem_Icc.mpr hc.2.le) hy.2
      linarith

/-- Trigonometric majorization inequality on `[0, π]` for `p ≥ 2`. -/
theorem lemma_lemaimpo {p x : ℝ} (hp : 2 ≤ p) (hx : x ∈ Icc 0 Real.pi) :
    0 ≤ Real.cos (Real.pi / p) - Real.cos x +
      2 * Real.cos (p * x / 2) * Real.sin (Real.pi / p) / p -
      Real.cos (p * x / 2) ^ 2 *
        (-1 + Real.cos (Real.pi / p) + 2 * Real.sin (Real.pi / p) / p) := by
  have hp0 : 0 < p := by linarith
  set y := Real.cos (p * x / 2)
  have hy : y ∈ Icc (-1) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hH : 0 ≤ H_lemaimpo p y := H_lemaimpo_nonneg hp hy
  set x' := 2 * Real.arccos y / p
  have hx'0 : 0 ≤ x' := div_nonneg (mul_nonneg (by norm_num) (Real.arccos_nonneg y)) hp0.le
  have hx'le : x' ≤ x := by
    have harc_le : Real.arccos (Real.cos (p * x / 2)) ≤ p * x / 2 := by
      by_cases hpi : p * x / 2 ≤ Real.pi
      · have hx0 : 0 ≤ x := hx.1
        rw [Real.arccos_cos (by positivity) hpi]
      · exact (Real.arccos_le_pi _).trans (le_of_not_ge hpi)
    rw [show x' = 2 * Real.arccos (Real.cos (p * x / 2)) / p by rfl]
    rw [div_le_iff₀ hp0]
    linarith
  have hcos_le : Real.cos x ≤ Real.cos x' :=
    Real.strictAntiOn_cos.antitoneOn ⟨hx'0, hx'le.trans hx.2⟩ hx hx'le
  rw [H_lemaimpo_def] at hH
  linarith

/-! ### Item 4: Limit and main exponential-ratio inequality -/

/-- Limiting inequality `b * (log b) ^ 2 / (1 - b) ^ 2 ≤ 1` for `b ∈ (0, 1)`. -/
theorem lemma_shtune_limit {b : ℝ} (hb : b ∈ Ioo 0 1) :
    b * Real.log b ^ 2 / (1 - b) ^ 2 ≤ 1 := by
  set c := -(Real.log b) / 2
  have hlog : Real.log b < 0 := Real.log_neg hb.1 hb.2
  have hc0 : 0 < c := by simp only [c]; linarith
  have hb_exp : b = Real.exp (-2 * c) := by
    have h1 : -2 * c = Real.log b := by simp only [c]; ring
    rw [h1, Real.exp_log hb.1]
  have h1mb : 1 - b = 2 * Real.exp (-c) * Real.sinh c := by
    rw [hb_exp, Real.sinh_eq]
    have h1 : Real.exp (-c) * Real.exp c = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-c) * Real.exp (-c) = Real.exp (-2 * c) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hden : (1 - b) ^ 2 = 4 * b * Real.sinh c ^ 2 := by
    rw [h1mb, hb_exp]
    have h2 : Real.exp (-c) ^ 2 = Real.exp (-2 * c) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc
      (2 * Real.exp (-c) * Real.sinh c) ^ 2 = 4 * Real.exp (-c) ^ 2 * Real.sinh c ^ 2 := by ring
      _ = 4 * Real.exp (-2 * c) * Real.sinh c ^ 2 := by rw [h2]
  have hnum : b * Real.log b ^ 2 = 4 * b * c ^ 2 := by
    have hlog2 : Real.log b = -2 * c := by simp only [c]; ring
    rw [hlog2]; ring
  rw [div_le_one (sq_pos_of_pos (sub_pos.mpr hb.2)), hden, hnum]
  have hsinh := sinh_ge_self hc0.le
  have hsq : c ^ 2 ≤ Real.sinh c ^ 2 := by nlinarith
  nlinarith [hb.1]

/-- Exponential-ratio inequality `4 (b - b^(p/2))^2 / ((1 - b)^2 b (p - 2)^2) ≤ 1` for
`p > 2` and `b ∈ (0, 1)` (with the limiting bound at `p → 2⁺` proved in `lemma_shtune_limit`). -/
theorem lemma_shtune {p b : ℝ} (hp : 2 < p) (hb : b ∈ Ioo 0 1) :
    4 * (b - b ^ (p / 2)) ^ 2 / ((1 - b) ^ 2 * b * (p - 2) ^ 2) ≤ 1 := by
  set α := (p - 2) / 2
  set t := -Real.log b
  have hα : 0 < α := by simp only [α]; linarith
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hb.1 hb.2)
  have hpow : b ^ (p / 2) = b * Real.exp (-(α * t)) := by
    rw [Real.rpow_def_of_pos hb.1]
    have h1 : Real.log b * (p / 2) = Real.log b + -(α * t) := by
      simp only [α, t]; ring
    rw [h1, Real.exp_add, Real.exp_log hb.1]
  have hsub : b - b ^ (p / 2) = b * (1 - Real.exp (-(α * t))) := by
    rw [hpow]; ring
  have h0 : 0 ≤ 1 - Real.exp (-(α * t)) := by
    have : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hle : 1 - Real.exp (-(α * t)) ≤ α * t := by
    linarith [Real.add_one_le_exp (-(α * t))]
  have hsq : (b - b ^ (p / 2)) ^ 2 ≤ b ^ 2 * (α * t) ^ 2 := by
    rw [hsub, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2) (sq_nonneg b)
  have hden_pos : 0 < (1 - b) ^ 2 * b * (p - 2) ^ 2 := by
    have hb0 : 0 < b := hb.1
    have h1mb : 0 < 1 - b := sub_pos.mpr hb.2
    have hp2 : 0 < p - 2 := sub_pos.mpr hp
    positivity
  have h4 : 4 * (b - b ^ (p / 2)) ^ 2 ≤ b ^ 2 * (p - 2) ^ 2 * Real.log b ^ 2 := by
    have h1 : 4 * (b ^ 2 * (α * t) ^ 2) = b ^ 2 * (p - 2) ^ 2 * Real.log b ^ 2 := by
      simp only [α, t]; ring
    linarith
  have hdiv :
      4 * (b - b ^ (p / 2)) ^ 2 / ((1 - b) ^ 2 * b * (p - 2) ^ 2) ≤
        b * Real.log b ^ 2 / (1 - b) ^ 2 := by
    have h1 : b * Real.log b ^ 2 / (1 - b) ^ 2 =
        (b ^ 2 * (p - 2) ^ 2 * Real.log b ^ 2) / ((1 - b) ^ 2 * b * (p - 2) ^ 2) := by
      have hb0 : b ≠ 0 := hb.1.ne'
      have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
      have h1b : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
      field_simp
    rw [h1]
    exact div_le_div_of_nonneg_right h4 hden_pos.le
  exact hdiv.trans (lemma_shtune_limit hb)

/-! ### Item 5: Algebraic radical lower bound -/

/-- Linear radical auxiliary polynomial `U(p, u, v)`. -/
noncomputable def U_lemapm (p u v : ℝ) : ℝ :=
  1 + 2 * u - 3 * u * v + (1 - 2 * v + u * (-2 + 3 * v)) * Real.cos (Real.pi / p)

/-- Defining equation for `U_lemapm`. -/
theorem U_lemapm_def (p u v : ℝ) :
    U_lemapm p u v =
      1 + 2 * u - 3 * u * v + (1 - 2 * v + u * (-2 + 3 * v)) * Real.cos (Real.pi / p) := by rfl

/-- Radicand auxiliary polynomial `V(p, u, v)`. -/
noncomputable def V_lemapm (p u v : ℝ) : ℝ :=
  (v - 1) * (1 - u ^ 2 + (1 + u ^ 2 - 2 * v) * Real.cos (Real.pi / p)) *
    (-1 - v + (-1 + v) * Real.cos (Real.pi / p))

/-- Defining equation for `V_lemapm`. -/
theorem V_lemapm_def (p u v : ℝ) :
    V_lemapm p u v =
      (v - 1) * (1 - u ^ 2 + (1 + u ^ 2 - 2 * v) * Real.cos (Real.pi / p)) *
        (-1 - v + (-1 + v) * Real.cos (Real.pi / p)) := by rfl

/-- Auxiliary radical function `g(p, u, v) = -cos(π / p) * (U(p, u, v) + sqrt(V(p, u, v)))`. -/
noncomputable def g_lemapm (p u v : ℝ) : ℝ :=
  -Real.cos (Real.pi / p) * (U_lemapm p u v + Real.sqrt (V_lemapm p u v))

/-- Defining equation for `g_lemapm`. -/
theorem g_lemapm_def (p u v : ℝ) :
    g_lemapm p u v =
      -Real.cos (Real.pi / p) * (U_lemapm p u v + Real.sqrt (V_lemapm p u v)) := by rfl

/-- Nonnegativity of `V_lemapm`, nonnegativity of `g_lemapm p v v`, and monotonicity
`g_lemapm p v v ≤ g_lemapm p u v` for `p > 2`, `1 ≤ v ≤ (1 + (cos(π/p))⁻¹) / 2`, and `v ≤ u`. -/
theorem lemma_lemapm_ge {p u v : ℝ} (hp : 2 < p) (hv1 : 1 ≤ v)
    (hv2 : v ≤ (1 + (Real.cos (Real.pi / p))⁻¹) / 2) (hvu : v ≤ u) :
    0 ≤ V_lemapm p u v ∧ 0 ≤ g_lemapm p v v ∧ g_lemapm p v v ≤ g_lemapm p u v := by
  set c := Real.cos (Real.pi / p)
  have hc_pos : 0 < c := cos_pi_div_pos' hp
  have hc_lt1 : c < 1 := by
    have hsin : 0 < Real.sin (Real.pi / p) := sin_pi_div_pos' hp.le
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / p), sq_pos_of_pos hsin]
  have h1mc : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hcap : 0 ≤ 1 + c - 2 * v * c := by
    have h1 : 2 * v ≤ 1 + c⁻¹ := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hc_pos.le
    have h3 : (1 + c⁻¹) * c = c + 1 := by field_simp
    linarith
  set S := 1 + c + v * (1 - c)
  have hS_pos : 0 < S := by simp only [S]; nlinarith
  set A := (v - 1) * S
  have hA_nonneg : 0 ≤ A := mul_nonneg (by linarith) hS_pos.le
  set d := u - v
  have hd_nonneg : 0 ≤ d := sub_nonneg.mpr hvu
  have hV_eq : V_lemapm p u v = A ^ 2 + A * (1 - c) * (2 * v * d + d ^ 2) := by
    rw [V_lemapm_def]
    simp only [A, S, d, c]
    ring
  have hV_nonneg : 0 ≤ V_lemapm p u v := by
    rw [hV_eq]
    have : 0 ≤ 2 * v * d + d ^ 2 := by nlinarith
    positivity
  have hV_diag : Real.sqrt (V_lemapm p v v) = A := by
    have h1 : V_lemapm p v v = A ^ 2 := by
      rw [V_lemapm_def]; simp only [A, S, c]; ring
    rw [h1, Real.sqrt_sq hA_nonneg]
  have hg_diag : g_lemapm p v v = 2 * (v - 1) * v * (1 - c) * c := by
    rw [g_lemapm_def, hV_diag, U_lemapm_def]
    simp only [A, S, c]; ring
  have hg_diag_nonneg : 0 ≤ g_lemapm p v v := by
    rw [hg_diag]
    have : 0 ≤ v - 1 := by linarith
    positivity
  refine ⟨hV_nonneg, hg_diag_nonneg, ?_⟩
  set B := (3 * v - 2) * (1 - c)
  have hB_nonneg : 0 ≤ B := mul_nonneg (by linarith) h1mc.le
  set W := A + B * d
  have hW_nonneg : 0 ≤ W := by positivity
  have hdiff : g_lemapm p u v - g_lemapm p v v = c * (W - Real.sqrt (V_lemapm p u v)) := by
    rw [g_lemapm_def, hg_diag, U_lemapm_def]
    simp only [W, A, B, S, d, c]; ring
  have hWsq :
      W ^ 2 - V_lemapm p u v =
        d * (4 * A * (1 - c) * (v - 1) +
          d * (1 - c) * (8 * (v - 1) ^ 2 + (4 * v - 3) * (1 + c - 2 * v * c))) := by
    rw [hV_eq]
    simp only [W, A, B, S]; ring
  have hW_ge_sqrt : Real.sqrt (V_lemapm p u v) ≤ W := by
    have hge : V_lemapm p u v ≤ W ^ 2 := by
      have hterm : 0 ≤ 4 * A * (1 - c) * (v - 1) +
          d * (1 - c) * (8 * (v - 1) ^ 2 + (4 * v - 3) * (1 + c - 2 * v * c)) := by
        have hv1' : 0 ≤ v - 1 := by linarith
        have h4v : 0 ≤ 4 * v - 3 := by linarith
        positivity
      have : 0 ≤ W ^ 2 - V_lemapm p u v := by rw [hWsq]; positivity
      linarith
    calc
      Real.sqrt (V_lemapm p u v) ≤ Real.sqrt (W ^ 2) := Real.sqrt_le_sqrt hge
      _ = W := Real.sqrt_sq hW_nonneg
  have : 0 ≤ g_lemapm p u v - g_lemapm p v v := by
    rw [hdiff]
    exact mul_nonneg hc_pos.le (sub_nonneg.mpr hW_ge_sqrt)
  linarith

/-! ### Item 6: Quadratic upper bound on `(1 - z) ^ (2 / p)` -/

/-- Quadratic upper bound `(1 - z) ^ (2 / p) ≤ 1 - 2 z / p - (p - 2) z ^ 2 / p ^ 2` for
`p ≥ 2` and `z ∈ [0, 1]`. -/
theorem claim_rpow_le_quad {p z : ℝ} (hp : 2 ≤ p) (hz : z ∈ Icc 0 1) :
    (1 - z) ^ (2 / p) ≤ 1 - 2 * z / p - (p - 2) * z ^ 2 / p ^ 2 := by
  have hp0 : 0 < p := by linarith
  let φ : ℝ → ℝ := fun t ↦ (1 - t) ^ (2 / p) - 1 + 2 * t / p + (p - 2) * t ^ 2 / p ^ 2
  let φ' : ℝ → ℝ := fun t ↦ -(2 / p) * (1 - t) ^ (2 / p - 1) + 2 / p + 2 * (p - 2) * t / p ^ 2
  let φ'' : ℝ → ℝ := fun t ↦ 2 * (p - 2) / p ^ 2 * (1 - (1 - t) ^ (2 / p - 2))
  have hφ_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hpow : HasDerivAt (fun u ↦ (1 - u) ^ (2 / p))
        ((-1) * (2 / p) * (1 - t) ^ (2 / p - 1)) t := by
      have hlin : HasDerivAt (fun u ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      exact hlin.rpow_const (Or.inl h1t.ne')
    have h2 : HasDerivAt (fun u ↦ 2 * u / p) (2 / p) t := by
      simpa using ((hasDerivAt_id' t).const_mul 2).div_const p
    have h3 : HasDerivAt (fun u ↦ (p - 2) * u ^ 2 / p ^ 2) (2 * (p - 2) * t / p ^ 2) t := by
      convert (((hasDerivAt_pow 2 t).const_mul (p - 2)).div_const (p ^ 2)) using 1; ring
    convert ((hpow.fun_sub (hasDerivAt_const t 1)).fun_add h2).fun_add h3 using 1
    simp only [φ']; ring
  have hφ'_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hpow : HasDerivAt (fun u ↦ (1 - u) ^ (2 / p - 1))
        ((-1) * (2 / p - 1) * (1 - t) ^ (2 / p - 1 - 1)) t := by
      have hlin : HasDerivAt (fun u ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      exact hlin.rpow_const (Or.inl h1t.ne')
    have hlin2 : HasDerivAt (fun u ↦ 2 * (p - 2) * u / p ^ 2) (2 * (p - 2) / p ^ 2) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * (p - 2))).div_const (p ^ 2)
    convert ((hpow.const_mul (-(2 / p))).fun_add (hasDerivAt_const t _)).fun_add hlin2 using 1
    simp only [φ'']
    have hexp : 2 / p - 1 - 1 = 2 / p - 2 := by ring
    rw [hexp]; field_simp; ring
  have hφ'_nonpos : ∀ t ∈ Ico (0 : ℝ) 1, φ' t ≤ 0 := fun t ht ↦ by
    have h := anti_nonpos_of_deriv ht.1
      (fun u hu ↦ hφ'_deriv u ⟨hu.1, hu.2.trans_lt ht.2⟩)
      (fun u hu ↦ by
        simp only [φ'']
        have h1u : 0 < 1 - u := by linarith [hu.2, ht.2]
        have h1u_le : 1 - u ≤ 1 := by linarith [hu.1]
        have hexp : 2 / p - 2 ≤ 0 := by
          have : 2 / p ≤ 1 := (div_le_one hp0).mpr hp
          linarith
        have hge1 : 1 ≤ (1 - u) ^ (2 / p - 2) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge h1u h1u_le hexp
        have hcoeff : 0 ≤ 2 * (p - 2) / p ^ 2 := div_nonneg (by linarith) (sq_nonneg p)
        nlinarith)
    have hφ'0 : φ' 0 = 0 := by simp [φ']
    linarith
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (2 / p)) (Icc 0 1) := by
      apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      intro _ _; right; positivity
    exact ((h1.sub continuousOn_const).add
      ((continuousOn_const.mul continuousOn_id).div_const p)).add
      ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const (p ^ 2))
  have hφ_anti : AntitoneOn φ (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hφ_cont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hφ_deriv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφ_deriv t ⟨ht.1.le, ht.2⟩).deriv]
      exact hφ'_nonpos t ⟨ht.1.le, ht.2⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hle := hφ_anti (left_mem_Icc.mpr (by norm_num)) hz hz.1
  simp only [φ] at hle hφ0
  linarith


end

end Papers.arxiv_2511_01084
