module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20065.Basic
public import Papers.arxiv_2510_20065.SchwarzianComparison
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.Nevanlinna.Schwarzian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian

/-!
# Schwarzian Convexity Criteria on the Unit Disk

This module formalizes Theorem 5.2, Remark 5.3, and Corollary 5.4 of Section 5 of Hugo Arbeláez,
Martin Chuaqui, Rodrigo Hernández, and Willy Sierra, *On the localization of the poles of the best
Möbius approximations of $f$* (`arXiv:2510.20065`, `BMA-Polos_1.tex`, lines 611–651).

## Main declarations

* `Papers.«arxiv-2510.20065».existsUnique_two_mul_tan_eq_one`,
  `Papers.«arxiv-2510.20065».two_mul_tan_eq_one_bounds`: existence, uniqueness, and bounds
  `1 / 2 < a < π / 4` for the first positive solution of `2 * a * Real.tan a = 1`.
* `Papers.«arxiv-2510.20065».theorem_5_2_i`, `Papers.«arxiv-2510.20065».theorem_5_2_ii`:
  Schwarzian convexity criteria (`|S f z| ≤ 2 * a^2` and
  `|S f z| ≤ n * |z|^(n - 1) - (1 / 2) * |z|^(2 * n)` with `f''(0) = 0`).
* `Papers.«arxiv-2510.20065».remark_5_3`: counterexample `f z = exp (2 * a * z)` showing
  `f''(0) = 0` cannot be omitted in Theorem 5.2(i).
* `Papers.«arxiv-2510.20065».corollary_5_4`: monomial Schwarzian convexity criterion
  `|S f z| ≤ (m + 1 / 2) * |z|^m` with `f''(0) = 0`.

## Source correspondence

Corresponds to `BMA-Polos_1.tex` (Section 5, lines 611–651):

* Theorem 5.2 (`\label{Teoconv}`): `theorem_5_2_i`, `theorem_5_2_ii`.
* Remark 5.3: `remark_5_3`.
* Corollary 5.4: `corollary_5_4`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology Filter

/-! ### Private analytic and polynomial helpers -/

section Helpers

private lemma ofReal_mem_ball_iff {x : ℝ} :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 ↔ x ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp [Metric.mem_ball, abs_lt]

private lemma cos_ne_zero_of_norm_lt_pi_div_two {w : ℂ} (hw : ‖w‖ < Real.pi / 2) :
    Complex.cos w ≠ 0 := by
  intro hcos
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hnorm : ‖w‖ = |2 * (k : ℝ) + 1| * (Real.pi / 2) := by
    rw [hk, show ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) =
        (((2 * (k : ℝ) + 1) * (Real.pi / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  have hge1 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    rcases le_or_gt 0 k with hk0 | hk0
    · have : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : (1 : ℤ) ≤ 2 * k + 1)
      exact this.trans (le_abs_self _)
    · have : (1 : ℝ) ≤ -(2 * (k : ℝ) + 1) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -(2 * k + 1))
      exact this.trans (neg_le_abs _)
  nlinarith [Real.pi_pos]

private lemma im_eq_zero_on_Ioo_of_hasDerivAt_real {F G : ℂ → ℂ}
    (hF0 : (F 0).im = 0)
    (hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (G z) z)
    (hG_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (G (x : ℂ)).im = 0) :
    ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0 := by
  let φ : ℝ → ℝ := fun x ↦ (F (x : ℂ)).im
  have hφ_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ 0 x := fun x hx ↦ by
    have hxc : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := ofReal_mem_ball_iff.mpr hx
    have h1 : HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).im) ((G (x : ℂ)).im) x := by
      convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv (x : ℂ) hxc).comp_ofReal <;>
        rfl
    simpa [φ, hG_real x hxc] using h1
  have hφ_diff : DifferentiableOn ℝ φ (Set.Ioo (-1 : ℝ) 1) :=
    fun x hx ↦ (hφ_deriv x hx).differentiableAt.differentiableWithinAt
  have hφ_deriv0 : (Set.Ioo (-1 : ℝ) 1).EqOn (deriv φ) 0 :=
    fun x hx ↦ (hφ_deriv x hx).deriv
  intro x hx
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hφ_diff hφ_deriv0
    (ofReal_mem_ball_iff.mp hx) h0_mem
  simpa [φ, hF0] using hconst

private lemma isConvexOnDisc_of_norm_mul_preSchwarzian_lt_one {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f)
    (hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * preSchwarzian f z‖ < 1) :
    IsConvexOnDisc f := by
  refine ⟨hf, fun z hz ↦ ?_⟩
  have hre : -(z * preSchwarzian f z).re ≤ ‖z * preSchwarzian f z‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hlt_z := hlt z hz
  simp only [add_re, one_re]
  linarith

private lemma one_le_norm_bmaPole_of_preSchwarzian_le {f : ℂ → ℂ} {z : ℂ} {B : ℝ}
    (h1 : deriv f z ≠ 0) (h2 : iteratedDeriv 2 f z ≠ 0)
    (hP_le : ‖preSchwarzian f z‖ ≤ B) (hB_ineq : 2 / B - ‖z‖ ≥ 1) :
    1 ≤ ‖bmaPole f z‖ := by
  have hP_pos : 0 < ‖preSchwarzian f z‖ := norm_pos_iff.mpr (div_ne_zero h2 h1)
  have hinv : 2 / B ≤ 2 / ‖preSchwarzian f z‖ := div_le_div_of_nonneg_left zero_le_two hP_pos hP_le
  have htri : ‖2 / preSchwarzian f z‖ - ‖z‖ ≤ ‖z + 2 / preSchwarzian f z‖ := by
    have h := norm_sub_norm_le (2 / preSchwarzian f z) (-z)
    simpa [norm_neg, sub_neg_eq_add, add_comm] using h
  rw [bmaPole_eq_add_two_div_preSchwarzian]
  rw [norm_div, Complex.norm_ofNat] at htri
  linarith

private lemma nat_mul_rpow_mul_one_sub_sq_le_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (n : ℝ) * r ^ (n - 1) * (1 - r ^ 2) ^ 2 ≤ 1 := by
  have h1r2_nonneg : 0 ≤ 1 - r ^ 2 := by nlinarith
  have h1r2_le : 1 - r ^ 2 ≤ 1 := by nlinarith
  rcases Nat.lt_or_ge n 5 with hn5 | hn5
  · interval_cases n
    · simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
      nlinarith
    · simp only [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, pow_one]
      have hsq : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
      have h1r4 : 0 ≤ 1 - r ^ 4 := by nlinarith
      nlinarith
    · have hu : 0 ≤ (3 * r ^ 2 - 1) ^ 2 * (4 - 3 * r ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith)
      norm_num at *
      nlinarith
    · have hr3_le : r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
      have hu : 0 ≤ (3 * r ^ 2 - 1) ^ 2 * (4 - 3 * r ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith)
      have h4u : (4 : ℝ) * r ^ 2 * (1 - r ^ 2) ^ 2 ≤ 1 := by nlinarith
      have hmul : (4 : ℝ) * r ^ 3 * (1 - r ^ 2) ^ 2 ≤ 4 * r ^ 2 * (1 - r ^ 2) ^ 2 := by
        gcongr
      norm_num at *
      linarith
  · set k : ℕ := (n - 1) / 2
    have hk2 : 2 ≤ k := by omega
    have hk_le : 2 * k ≤ n - 1 := by omega
    have hn_le : n ≤ 2 * k + 2 := by omega
    have hr_pow : r ^ (n - 1) ≤ (r ^ 2) ^ k := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hr0 hr1.le hk_le
    have hchoose_ge : n ≤ (k + 2).choose k := by
      have hsymm : (k + 2).choose k = (k + 2).choose 2 := by
        rw [← Nat.choose_symm (by omega : k ≤ k + 2), show k + 2 - k = 2 by omega]
      rw [hsymm, Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega]
      exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by nlinarith)
    have hbin : (1 : ℝ) = ∑ j ∈ Finset.range (k + 3),
        (r ^ 2) ^ j * (1 - r ^ 2) ^ (k + 2 - j) * ((k + 2).choose j : ℝ) := by
      have hadd := add_pow (r ^ 2) (1 - r ^ 2) (k + 2)
      rw [show r ^ 2 + (1 - r ^ 2) = (1 : ℝ) by ring, one_pow,
        show k + 2 + 1 = k + 3 by omega] at hadd
      exact hadd
    have hterm : ((k + 2).choose k : ℝ) * (r ^ 2) ^ k * (1 - r ^ 2) ^ 2 ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun j ↦
          (r ^ 2) ^ j * (1 - r ^ 2) ^ (k + 2 - j) * ((k + 2).choose j : ℝ))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega : k < k + 3))
      have hle' := hle.trans hbin.symm.le
      rw [show k + 2 - k = 2 by omega] at hle'
      linarith
    have hn_real : (n : ℝ) ≤ ((k + 2).choose k : ℝ) := by exact_mod_cast hchoose_ge
    calc (n : ℝ) * r ^ (n - 1) * (1 - r ^ 2) ^ 2
        ≤ ((k + 2).choose k : ℝ) * (r ^ 2) ^ k * (1 - r ^ 2) ^ 2 := by gcongr
      _ ≤ 1 := hterm

end Helpers

/-! ### Constant `a` for Theorem 5.2(i) and Remark 5.3 -/

section ConstantA

private lemma two_mul_tan_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ 2 * x * Real.tan x) (Set.Ico (0 : ℝ) (Real.pi / 2)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have htan : 0 < Real.tan y := Real.tan_pos_of_pos_of_lt_pi_div_two hxy hy.2
    have hy0 : 0 < 2 * y * Real.tan y := mul_pos (by linarith) htan
    simpa using hy0
  · have htan_x : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx0 hx.2
    have htan_lt : Real.tan x < Real.tan y :=
      Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hx.1 hy.2 hxy
    exact mul_lt_mul' (by linarith) htan_lt htan_x.le (by linarith)

/-- Bounds and first-positive property for any solution `a ∈ (0, π / 2)` of
`2 * a * Real.tan a = 1`. -/
theorem two_mul_tan_eq_one_bounds {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (ha_eq : 2 * a * Real.tan a = 1) :
    1 / 2 < a ∧ a < Real.pi / 4 ∧ ∀ x : ℝ, 0 < x → x < a → 2 * x * Real.tan x ≠ 1 := by
  have hhalf_lt_pi4 : (1 / 2 : ℝ) < Real.pi / 4 := by linarith [Real.pi_gt_three]
  have hpi4_lt_pi2 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hhalf_val : 2 * (1 / 2 : ℝ) * Real.tan (1 / 2) < 1 := by
    have hlt := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by norm_num) hpi4_lt_pi2 hhalf_lt_pi4
    rw [Real.tan_pi_div_four] at hlt
    linarith
  have hpi4_val : (1 : ℝ) < 2 * (Real.pi / 4) * Real.tan (Real.pi / 4) := by
    rw [Real.tan_pi_div_four]
    linarith [Real.pi_gt_three]
  have hlo : 1 / 2 < a := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have hmono := two_mul_tan_strictMonoOn ⟨ha.1.le, ha.2⟩
        ⟨by norm_num, hhalf_lt_pi4.trans hpi4_lt_pi2⟩ hlt
      linarith
  have hhi : a < Real.pi / 4 := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have hmono := two_mul_tan_strictMonoOn ⟨by positivity, hpi4_lt_pi2⟩ ⟨ha.1.le, ha.2⟩ hlt
      linarith
  refine ⟨hlo, hhi, fun x hx0 hxa heq ↦ ?_⟩
  have hmono := two_mul_tan_strictMonoOn ⟨hx0.le, hxa.trans ha.2⟩ ⟨ha.1.le, ha.2⟩ hxa
  linarith

/-- There exists a unique `a ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)` satisfying `2 * a * Real.tan a = 1`,
and it obeys `1 / 2 < a < Real.pi / 4`. -/
theorem existsUnique_two_mul_tan_eq_one :
    ∃! a : ℝ, a ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧ 2 * a * Real.tan a = 1 := by
  have hhalf_lt_pi4 : (1 / 2 : ℝ) < Real.pi / 4 := by linarith [Real.pi_gt_three]
  have hpi4_lt_pi2 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  let φ : ℝ → ℝ := fun x ↦ 2 * x * Real.tan x
  have hcont : ContinuousOn φ (Set.Icc (1 / 2 : ℝ) (Real.pi / 4)) := by
    intro x hx
    have hcos : Real.cos x ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
    exact ((continuousAt_id.const_mul 2).mul
      (Real.hasDerivAt_tan hcos).continuousAt).continuousWithinAt
  have hfa : φ (1 / 2) < 1 := by
    have hlt := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by norm_num) hpi4_lt_pi2 hhalf_lt_pi4
    rw [Real.tan_pi_div_four] at hlt
    dsimp [φ]
    linarith
  have hfb : (1 : ℝ) < φ (Real.pi / 4) := by
    dsimp [φ]
    rw [Real.tan_pi_div_four]
    linarith [Real.pi_gt_three]
  obtain ⟨a, ha_mem, ha_eq⟩ :=
    intermediate_value_Icc hhalf_lt_pi4.le hcont ⟨hfa.le, hfb.le⟩
  refine ⟨a, ⟨⟨by linarith [ha_mem.1], ha_mem.2.trans_lt hpi4_lt_pi2⟩, ha_eq⟩, ?_⟩
  rintro b ⟨hb_mem, hb_eq⟩
  rcases lt_trichotomy b a with hba | rfl | hab
  · exfalso
    have hmono := two_mul_tan_strictMonoOn ⟨hb_mem.1.le, hb_mem.2⟩
      ⟨by linarith [ha_mem.1], ha_mem.2.trans_lt hpi4_lt_pi2⟩ hba
    linarith
  · rfl
  · exfalso
    have hmono := two_mul_tan_strictMonoOn ⟨by linarith [ha_mem.1], ha_mem.2.trans_lt hpi4_lt_pi2⟩
      ⟨hb_mem.1.le, hb_mem.2⟩ hab
    linarith

end ConstantA

/-! ### Theorem 5.2, Remark 5.3, and Corollary 5.4 -/

section Theorem52

private lemma exists_tanExtremal_props {a : ℝ} (ha0 : 0 < a) (ha_lt : a < Real.pi / 4) :
    let F₁ : ℂ → ℂ := fun z ↦ Complex.tan ((a : ℂ) * z) / (a : ℂ)
    IsLocallyUnivalentOnDisc F₁ ∧ F₁ 0 = 0 ∧ deriv F₁ 0 = 1 ∧ iteratedDeriv 2 F₁ 0 = 0 ∧
      (∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F₁ (x : ℂ)).im = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        preSchwarzian F₁ z = 2 * (a : ℂ) * Complex.tan ((a : ℂ) * z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, TauCeti.schwarzian F₁ z = 2 * (a : ℂ) ^ 2) := by
  intro F₁
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hcos : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.cos ((a : ℂ) * z) ≠ 0 := fun z hz ↦ by
    apply cos_ne_zero_of_norm_lt_pi_div_two
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have hpi4 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt F₁ (1 / Complex.cos ((a : ℂ) * z) ^ 2) z := fun z hz ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w) (a : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (a : ℂ)
    have htan : HasDerivAt (fun w : ℂ ↦ Complex.tan ((a : ℂ) * w))
        ((1 / Complex.cos ((a : ℂ) * z) ^ 2) * (a : ℂ)) z :=
      (Complex.hasDerivAt_tan (hcos z hz)).comp z hlin
    exact (htan.div_const (a : ℂ)).congr_deriv (by field_simp [hac])
  have hF₁_lu : IsLocallyUnivalentOnDisc F₁ :=
    ⟨fun z hz ↦ (hd1 z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ by
      rw [(hd1 z hz).deriv]
      exact div_ne_zero one_ne_zero (pow_ne_zero 2 (hcos z hz))⟩
  have hpre : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      preSchwarzian F₁ z = 2 * (a : ℂ) * Complex.tan ((a : ℂ) * z) := fun z hz ↦ by
    have hev : deriv F₁ =ᶠ[𝓝 z] fun w ↦ 1 / Complex.cos ((a : ℂ) * w) ^ 2 :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hd1 w hw).deriv
    have hlin : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w) (a : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (a : ℂ)
    have hcos_d : HasDerivAt (fun w : ℂ ↦ Complex.cos ((a : ℂ) * w))
        (-Complex.sin ((a : ℂ) * z) * (a : ℂ)) z :=
      hlin.ccos
    have hcos2_d : HasDerivAt (fun w : ℂ ↦ Complex.cos ((a : ℂ) * w) ^ 2)
        (2 * Complex.cos ((a : ℂ) * z) * (-Complex.sin ((a : ℂ) * z) * (a : ℂ))) z := by
      simpa [pow_one] using hcos_d.fun_pow 2
    have hinv_d := (hasDerivAt_const z (1 : ℂ)).fun_div hcos2_d (pow_ne_zero 2 (hcos z hz))
    rw [preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      hinv_d.deriv, (hd1 z hz).deriv, Complex.tan_eq_sin_div_cos]
    field_simp [hcos z hz]
    ring
  have hd2_0 : iteratedDeriv 2 F₁ 0 = 0 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hp0 := hpre 0 h0
    rw [preSchwarzian_apply, mul_zero, Complex.tan_zero, mul_zero] at hp0
    exact (div_eq_zero_iff.mp hp0).resolve_right (hF₁_lu.deriv_ne_zero h0)
  have hF₁_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F₁ (x : ℂ)).im = 0 := by
    intro x _
    dsimp [F₁]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_tan, ← Complex.ofReal_div, Complex.ofReal_im]
  have hS : ∀ z ∈ Metric.ball (0 : ℂ) 1, TauCeti.schwarzian F₁ z = 2 * (a : ℂ) ^ 2 := fun z hz ↦ by
    have hS_eq := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (hF₁_lu.analyticAt hz)
      (hF₁_lu.deriv_ne_zero hz)
    have hP_eq : logDeriv (deriv F₁) = preSchwarzian F₁ :=
      funext fun w ↦ (preSchwarzian_eq_logDeriv_deriv F₁ w).symm
    have hevP : preSchwarzian F₁ =ᶠ[𝓝 z] fun w ↦ 2 * (a : ℂ) * Complex.tan ((a : ℂ) * w) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hpre
    have hlin : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w) (a : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (a : ℂ)
    have htan_d : HasDerivAt (fun w : ℂ ↦ Complex.tan ((a : ℂ) * w))
        ((1 / Complex.cos ((a : ℂ) * z) ^ 2) * (a : ℂ)) z :=
      (Complex.hasDerivAt_tan (hcos z hz)).comp z hlin
    have hdP : HasDerivAt (fun w : ℂ ↦ 2 * (a : ℂ) * Complex.tan ((a : ℂ) * w))
        (2 * (a : ℂ) * ((1 / Complex.cos ((a : ℂ) * z) ^ 2) * (a : ℂ))) z :=
      htan_d.const_mul (2 * (a : ℂ))
    rw [hP_eq, hevP.deriv_eq, hdP.deriv, hpre z hz] at hS_eq
    rw [hS_eq, Complex.tan_eq_sin_div_cos]
    have h1 : Complex.sin ((a : ℂ) * z) ^ 2 = 1 - Complex.cos ((a : ℂ) * z) ^ 2 :=
      eq_sub_of_add_eq (Complex.sin_sq_add_cos_sq _)
    field_simp [hcos z hz]
    rw [h1]
    ring
  refine ⟨hF₁_lu, by simp [F₁], ?_, hd2_0, hF₁_real, hpre, hS⟩
  rw [(hd1 0 (mem_ball_self zero_lt_one)).deriv]
  simp

/-- **Theorem 5.2 (i)**: if `f` is locally univalent on `Metric.ball (0 : ℂ) 1`, `f''(0) = 0`,
`a ∈ (0, π / 2)` is the first positive solution of `2 * a * Real.tan a = 1`, and
`‖TauCeti.schwarzian f z‖ ≤ 2 * a ^ 2` throughout `Metric.ball 0 1`, then `f` is convex on the
unit disk (`IsConvexOnDisc f`). Moreover, `1 ≤ ‖bmaPole f z‖` at every `z ∈ Metric.ball 0 1`
with `f''(z) ≠ 0`. -/
theorem theorem_5_2_i {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (hf2 : iteratedDeriv 2 f 0 = 0) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (ha_eq : 2 * a * Real.tan a = 1)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖TauCeti.schwarzian f z‖ ≤ 2 * a ^ 2) :
    IsConvexOnDisc f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 → 1 ≤ ‖bmaPole f z‖ := by
  have ha_lt : a < Real.pi / 4 := (two_mul_tan_eq_one_bounds ha ha_eq).2.1
  let F₁ : ℂ → ℂ := fun z ↦ Complex.tan ((a : ℂ) * z) / (a : ℂ)
  obtain ⟨hF₁_lu, _, _, hF₁_d20, hF₁_real, hF₁_pre, hF₁_S⟩ :=
    exists_tanExtremal_props ha.1 ha_lt
  have hS_cmp : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f z‖ ≤ (TauCeti.schwarzian F₁ (‖z‖ : ℂ)).re := fun z hz ↦ by
    have hr_ball : (‖z‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      ofReal_mem_ball_iff.mpr ⟨by linarith [norm_nonneg z], mem_ball_zero_iff.mp hz⟩
    rw [hF₁_S (‖z‖ : ℂ) hr_ball]
    norm_cast
    exact hS z hz
  have hpre_cmp := lemma_5_1_ineq hf hf2 hF₁_lu hF₁_d20 hF₁_real hS_cmp
  have hpre_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖preSchwarzian f z‖ ≤ 2 * a * Real.tan (a * ‖z‖) := fun z hz ↦ by
    have hr_ball : (‖z‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      ofReal_mem_ball_iff.mpr ⟨by linarith [norm_nonneg z], mem_ball_zero_iff.mp hz⟩
    have hle := hpre_cmp z hz
    rw [hF₁_pre (‖z‖ : ℂ) hr_ball, ← Complex.ofReal_mul, ← Complex.ofReal_tan,
      show (2 : ℂ) * (a : ℂ) * (Real.tan (a * ‖z‖) : ℂ) =
        ((2 * a * Real.tan (a * ‖z‖) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re] at hle
    exact hle
  have htan_ineq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 + ‖z‖) * a * Real.tan (a * ‖z‖) < 1 := fun z hz ↦ by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
    · rw [← hz0]; simp
    · have htan_lt : Real.tan (a * ‖z‖) < Real.tan a :=
        Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (mul_nonneg ha.1.le hz_pos.le) ha.2
          (by nlinarith [ha.1])
      have htan_pos : 0 < Real.tan (a * ‖z‖) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos ha.1 hz_pos)
          (lt_trans (by nlinarith [ha.1]) ha.2)
      calc (1 + ‖z‖) * a * Real.tan (a * ‖z‖)
          = (1 + ‖z‖) * (a * Real.tan (a * ‖z‖)) := by ring
        _ < 2 * (a * Real.tan (a * ‖z‖)) :=
            mul_lt_mul_of_pos_right (by linarith) (mul_pos ha.1 htan_pos)
        _ < 2 * (a * Real.tan a) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left htan_lt ha.1) zero_lt_two
        _ = 1 := by linarith
  refine ⟨isConvexOnDisc_of_norm_mul_preSchwarzian_lt_one hf fun z hz ↦ ?_, fun z hz h2 ↦ ?_⟩
  · have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have htan_nonneg : 0 ≤ Real.tan (a * ‖z‖) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg ha.1.le (norm_nonneg z))
        (by nlinarith [ha.1, ha.2])
    rw [norm_mul]
    calc ‖z‖ * ‖preSchwarzian f z‖
        ≤ ‖z‖ * (2 * a * Real.tan (a * ‖z‖)) :=
          mul_le_mul_of_nonneg_left (hpre_bound z hz) (norm_nonneg z)
      _ ≤ (1 + ‖z‖) * a * Real.tan (a * ‖z‖) := by
          have h2z : 2 * ‖z‖ ≤ 1 + ‖z‖ := by linarith
          have hmul := mul_le_mul_of_nonneg_right h2z (mul_nonneg ha.1.le htan_nonneg)
          linarith
      _ < 1 := htan_ineq z hz
  · have hP_ne : preSchwarzian f z ≠ 0 := div_ne_zero h2 (hf.deriv_ne_zero hz)
    have hz_pos : 0 < ‖z‖ := by
      have hP_pos : 0 < ‖preSchwarzian f z‖ := norm_pos_iff.mpr hP_ne
      by_contra hle
      have hz0 : ‖z‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg z)
      have h0 := hpre_bound z hz
      rw [hz0, mul_zero, Real.tan_zero, mul_zero] at h0
      linarith
    have htan_pos : 0 < Real.tan (a * ‖z‖) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos ha.1 hz_pos)
        (lt_trans (by nlinarith [mem_ball_zero_iff.mp hz, ha.1]) ha.2)
    have hB_pos : 0 < 2 * a * Real.tan (a * ‖z‖) := mul_pos (by linarith [ha.1]) htan_pos
    have hge1 : 2 / (2 * a * Real.tan (a * ‖z‖)) - ‖z‖ ≥ 1 := by
      rw [ge_iff_le, le_sub_iff_add_le, le_div_iff₀ hB_pos]
      linarith [htan_ineq z hz]
    exact one_le_norm_bmaPole_of_preSchwarzian_le (hf.deriv_ne_zero hz) h2
      (hpre_bound z hz) hge1

private lemma exists_powExtremal_props {n : ℕ} (hn : 1 ≤ n) :
    ∃ F₂ : ℂ → ℂ, IsInNehariNormalizedClass F₂ ∧
      (∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F₂ (x : ℂ)).im = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, preSchwarzian F₂ z = z ^ n) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        TauCeti.schwarzian F₂ z = (n : ℂ) * z ^ (n - 1) - (1 / 2 : ℂ) * z ^ (2 * n)) := by
  let G : ℂ → ℂ := fun z ↦ Complex.exp (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) := fun z _ ↦
    (((differentiableAt_id.pow (n + 1)).div_const _).cexp).differentiableWithinAt
  obtain ⟨F₂, hF₂0, hF₂_deriv⟩ := hG_diff.isExactOn_ball.with_val_at 0 0
  have hF₂_lu : IsLocallyUnivalentOnDisc F₂ :=
    ⟨fun z hz ↦ (hF₂_deriv z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ by
      rw [(hF₂_deriv z hz).deriv]; exact Complex.exp_ne_zero _⟩
  have hnc : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_deriv : ∀ z : ℂ, HasDerivAt G (z ^ n * G z) z := fun z ↦ by
    have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) (z ^ n) z := by
      have h1 := (hasDerivAt_pow (n + 1) z).div_const ((n + 1 : ℕ) : ℂ)
      refine h1.congr_deriv ?_
      push_cast
      field_simp [hnc]
    have hexp := (Complex.hasDerivAt_exp (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ))).comp z hpow
    exact hexp.congr_deriv (by dsimp [G]; ring)
  have hF₂_d2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 F₂ z = z ^ n * G z := fun z hz ↦ by
    have hev : deriv F₂ =ᶠ[𝓝 z] G :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hF₂_deriv w hw).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, (hG_deriv z).deriv]
  have hF₂_pre : ∀ z ∈ Metric.ball (0 : ℂ) 1, preSchwarzian F₂ z = z ^ n := fun z hz ↦ by
    rw [preSchwarzian_apply, hF₂_d2 z hz, (hF₂_deriv z hz).deriv]
    have hG_ne : G z ≠ 0 := Complex.exp_ne_zero _
    field_simp [hG_ne]
  have hF₂_S : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      TauCeti.schwarzian F₂ z = (n : ℂ) * z ^ (n - 1) - (1 / 2 : ℂ) * z ^ (2 * n) := fun z hz ↦ by
    have hS_eq := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (hF₂_lu.analyticAt hz)
      (hF₂_lu.deriv_ne_zero hz)
    have hP_eq : logDeriv (deriv F₂) = preSchwarzian F₂ :=
      funext fun w ↦ (preSchwarzian_eq_logDeriv_deriv F₂ w).symm
    have hevP : preSchwarzian F₂ =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ n :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hF₂_pre
    rw [hP_eq, hevP.deriv_eq, (hasDerivAt_pow n z).deriv, hF₂_pre z hz] at hS_eq
    rw [hS_eq]
    ring_nf
  have hF₂_N0 : IsInNehariNormalizedClass F₂ := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    refine ⟨⟨hF₂_lu, fun z hz ↦ ?_⟩, hF₂0, ?_, ?_⟩
    · have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [hF₂_S z hz]
      have htri : ‖(n : ℂ) * z ^ (n - 1) - (1 / 2 : ℂ) * z ^ (2 * n)‖ ≤
          (n : ℝ) * ‖z‖ ^ (n - 1) + (1 / 2 : ℝ) * ‖z‖ ^ (2 * n) := by
        refine (norm_sub_le _ _).trans ?_
        simp [norm_pow]
      have hmul : ((n : ℝ) * ‖z‖ ^ (n - 1) + (1 / 2 : ℝ) * ‖z‖ ^ (2 * n)) *
          (1 - ‖z‖ ^ 2) ^ 2 ≤ 2 := by
        have h1 := nat_mul_rpow_mul_one_sub_sq_le_one hn (norm_nonneg z) hz_lt
        have h2 : ‖z‖ ^ (2 * n) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_lt.le
        have h3 : (1 - ‖z‖ ^ 2) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      exact (le_div_iff₀ (sq_pos_of_pos h1z_pos)).mpr
        (by linarith [mul_le_mul_of_nonneg_right htri (sq_nonneg (1 - ‖z‖ ^ 2))])
    · rw [(hF₂_deriv 0 h0).deriv]; simp [G]
    · rw [hF₂_d2 0 h0, zero_pow (by omega : n ≠ 0), zero_mul]
  have hF₂_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F₂ (x : ℂ)).im = 0 :=
    im_eq_zero_on_Ioo_of_hasDerivAt_real (by rw [hF₂0, zero_im]) hF₂_deriv fun x _ ↦ by
      dsimp [G]
      rw [show ((x : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) =
          ((x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_exp, Complex.ofReal_im]
  exact ⟨F₂, hF₂_N0, hF₂_real, hF₂_pre, hF₂_S⟩

/-- **Theorem 5.2 (ii)**: if `f` is locally univalent on `Metric.ball (0 : ℂ) 1`, `f''(0) = 0`,
and `‖TauCeti.schwarzian f z‖ ≤ n * ‖z‖ ^ (n - 1) - (1 / 2) * ‖z‖ ^ (2 * n)` throughout
`Metric.ball 0 1` for some `n ≥ 1`, then `f` is convex on the unit disk (`IsConvexOnDisc f`).
Moreover, `1 ≤ ‖bmaPole f z‖` whenever `f''(z) ≠ 0`. -/
theorem theorem_5_2_ii {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (hf2 : iteratedDeriv 2 f 0 = 0) {n : ℕ} (hn : 1 ≤ n)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f z‖ ≤ (n : ℝ) * ‖z‖ ^ (n - 1) - (1 / 2 : ℝ) * ‖z‖ ^ (2 * n)) :
    IsConvexOnDisc f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 → 1 ≤ ‖bmaPole f z‖ := by
  obtain ⟨F₂, hF₂_N0, hF₂_real, hF₂_pre, hF₂_S⟩ := exists_powExtremal_props hn
  have hS_cmp : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f z‖ ≤ (TauCeti.schwarzian F₂ (‖z‖ : ℂ)).re := fun z hz ↦ by
    have hr_ball : (‖z‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      ofReal_mem_ball_iff.mpr ⟨by linarith [norm_nonneg z], mem_ball_zero_iff.mp hz⟩
    rw [hF₂_S (‖z‖ : ℂ) hr_ball,
      show (n : ℂ) * (‖z‖ : ℂ) ^ (n - 1) - (1 / 2 : ℂ) * (‖z‖ : ℂ) ^ (2 * n) =
        (((n : ℝ) * ‖z‖ ^ (n - 1) - (1 / 2 : ℝ) * ‖z‖ ^ (2 * n) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    exact hS z hz
  have hpre_cmp := lemma_5_1_ineq hf hf2 hF₂_N0.1.1 hF₂_N0.2.2.2 hF₂_real hS_cmp
  have hpre_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖preSchwarzian f z‖ ≤ ‖z‖ ^ n := fun z hz ↦ by
    have hr_ball : (‖z‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      ofReal_mem_ball_iff.mpr ⟨by linarith [norm_nonneg z], mem_ball_zero_iff.mp hz⟩
    have hle := hpre_cmp z hz
    rw [hF₂_pre (‖z‖ : ℂ) hr_ball, ← Complex.ofReal_pow, Complex.ofReal_re] at hle
    exact hle
  refine ⟨isConvexOnDisc_of_norm_mul_preSchwarzian_lt_one hf fun z hz ↦ ?_, fun z hz h2 ↦ ?_⟩
  · have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [norm_mul]
    calc ‖z‖ * ‖preSchwarzian f z‖
        ≤ ‖z‖ * ‖z‖ ^ n := mul_le_mul_of_nonneg_left (hpre_bound z hz) (norm_nonneg z)
      _ = ‖z‖ ^ (n + 1) := (pow_succ' ‖z‖ n).symm
      _ < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  · have hP_ne : preSchwarzian f z ≠ 0 := div_ne_zero h2 (hf.deriv_ne_zero hz)
    have hP_pos : 0 < ‖preSchwarzian f z‖ := norm_pos_iff.mpr hP_ne
    have hzn_pos : 0 < ‖z‖ ^ n := lt_of_lt_of_le hP_pos (hpre_bound z hz)
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hzn_le : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_lt.le
    have h2_ge : 2 / ‖z‖ ^ n - ‖z‖ ≥ 1 := by
      have : 2 ≤ 2 / ‖z‖ ^ n := (le_div_iff₀ hzn_pos).mpr (by nlinarith)
      linarith
    exact one_le_norm_bmaPole_of_preSchwarzian_le (hf.deriv_ne_zero hz) h2
      (hpre_bound z hz) h2_ge

/-- **Remark 5.3**: the hypothesis `f''(0) = 0` cannot be omitted in Theorem 5.2(i). For
`f(z) = Complex.exp (2 * a * z)`, `f` is locally univalent on `Metric.ball 0 1` with
`‖TauCeti.schwarzian f z‖ = 2 * a ^ 2` throughout `Metric.ball 0 1`, yet `f''(0) ≠ 0` and `f` is
not convex on `Metric.ball 0 1`. -/
theorem remark_5_3 {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    (ha_eq : 2 * a * Real.tan a = 1) :
    let f : ℂ → ℂ := fun z ↦ Complex.exp ((2 * a : ℂ) * z)
    IsLocallyUnivalentOnDisc f ∧ iteratedDeriv 2 f 0 ≠ 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖TauCeti.schwarzian f z‖ = 2 * a ^ 2) ∧
      ¬ IsConvexOnDisc f := by
  intro f
  have h12_lt_a : 1 / 2 < a := (two_mul_tan_eq_one_bounds ha ha_eq).1
  have ha0 : a ≠ 0 := ha.1.ne'
  have hd1 : ∀ z : ℂ, HasDerivAt f ((2 * (a : ℂ)) * f z) z := fun z ↦ by
    have h := (Complex.hasDerivAt_exp ((2 * (a : ℂ)) * z)).comp z
      (by simpa using (hasDerivAt_id z).const_mul (2 * (a : ℂ)))
    exact h.congr_deriv (by dsimp [f]; ring)
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
  have h2a_ne : 2 * (a : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hac
  have hlu : IsLocallyUnivalentOnDisc f :=
    ⟨fun z _ ↦ (hd1 z).differentiableAt.differentiableWithinAt, fun z _ ↦ by
      rw [(hd1 z).deriv]; exact mul_ne_zero h2a_ne (Complex.exp_ne_zero _)⟩
  have hd2_0 : iteratedDeriv 2 f 0 ≠ 0 := by
    have hev : deriv f = fun z ↦ (2 * (a : ℂ)) * f z := funext fun z ↦ (hd1 z).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev]
    have hd := (hd1 0).const_mul (2 * (a : ℂ))
    rw [hd.deriv]
    simp [f, ha0]
  have hS : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖TauCeti.schwarzian f z‖ = 2 * a ^ 2 := fun z _ ↦ by
    have h := ValueDistribution.schwarzian_exp_mul h2a_ne z
    dsimp [f]
    rw [h, show -(2 * (a : ℂ)) ^ 2 / 2 = (((-(2 * a ^ 2) : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have hnot_conv : ¬ IsConvexOnDisc f := by
    intro hconv
    let r : ℝ := -((1 / (2 * a) + 1) / 2)
    have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [ofReal_mem_ball_iff]
      have hpos : 0 < 1 / (2 * a) := div_pos one_pos (by linarith [ha.1])
      have hlt1 : 1 / (2 * a) < 1 := (div_lt_one (by linarith [ha.1])).mpr (by linarith)
      exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    have hre_pos := hconv.2 (r : ℂ) hr_mem
    have hpre_r : preSchwarzian f (r : ℂ) = 2 * (a : ℂ) := by
      have hev : deriv f = fun z ↦ (2 * (a : ℂ)) * f z := funext fun z ↦ (hd1 z).deriv
      have hd2 : iteratedDeriv 2 f (r : ℂ) = (2 * (a : ℂ)) * ((2 * (a : ℂ)) * f (r : ℂ)) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hev]
        exact ((hd1 (r : ℂ)).const_mul (2 * (a : ℂ))).deriv
      have hf_ne : f (r : ℂ) ≠ 0 := Complex.exp_ne_zero _
      rw [preSchwarzian_apply, hd2, (hd1 (r : ℂ)).deriv]
      field_simp [hf_ne]
    rw [hpre_r] at hre_pos
    have hval : (1 + (r : ℂ) * (2 * (a : ℂ))).re = (1 - 2 * a) / 2 := by
      rw [show (1 : ℂ) + (r : ℂ) * (2 * (a : ℂ)) = (((1 + r * (2 * a) : ℝ) : ℂ)) by
          push_cast; ring, Complex.ofReal_re]
      dsimp [r]
      field_simp [ha0]
      ring
    linarith
  exact ⟨hlu, hd2_0, hS, hnot_conv⟩

/-- **Corollary 5.4**: if `f` is locally univalent on `Metric.ball (0 : ℂ) 1`, `f''(0) = 0`, and
`‖TauCeti.schwarzian f z‖ ≤ (m + 1 / 2) * ‖z‖ ^ m` throughout `Metric.ball 0 1` for some
`m : ℕ`, then `f` is convex on the unit disk (`IsConvexOnDisc f`). Moreover, `1 ≤ ‖bmaPole f z‖`
whenever `f''(z) ≠ 0`. -/
theorem corollary_5_4 {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    (hf2 : iteratedDeriv 2 f 0 = 0) (m : ℕ)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f z‖ ≤ ((m : ℝ) + 1 / 2) * ‖z‖ ^ m) :
    IsConvexOnDisc f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 → 1 ≤ ‖bmaPole f z‖ := by
  refine theorem_5_2_ii hf hf2 (Nat.le_add_left 1 m) fun z hz ↦ ?_
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpow : ‖z‖ ^ (2 * (m + 1)) ≤ ‖z‖ ^ m := by
    rw [show 2 * (m + 1) = m + (m + 2) by omega, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) m)
      (pow_le_one₀ (norm_nonneg z) hz_lt.le)
  have hle := hS z hz
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linarith

end Theorem52

end Papers.arxiv_2510_20065
