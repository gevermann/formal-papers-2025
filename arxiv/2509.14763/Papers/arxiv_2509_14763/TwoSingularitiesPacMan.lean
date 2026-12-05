module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Slit-Disk (Pac-Man) Cauchy Derivative Bounds for Section 5 (`arXiv:2509.14763`)

Defines the two-slit star-shaped Pac-Man domain
`pacManDomain χ₀ δ = B(0, ‖χ₀‖(1 + 2δ)) \ ({t χ₀ : t ≥ 1} ∪ {t \bar{χ}_0 : t ≥ 1})`
for a fourth-quadrant singulant `χ₀` (`0 < χ₀.re`, `χ₀.im < 0`) and proves the algebraic-branch
Darboux/Cauchy Taylor coefficient estimate `pacMan_iteratedDeriv_bound`: any function holomorphic on
`pacManDomain χ₀ δ` satisfying
`‖f z‖ ≤ M (‖χ₀ - z‖^{-1/2} + ‖\bar{χ}_0 - z‖^{-1/2})`
has Taylor coefficients at `0` bounded by `C / (√(k + 1) ‖χ₀‖^k)` for all `k : ℕ`.

The proof avoids improper Hankel integrals by choosing a `k`-dependent inner Cauchy circle radius
`r_k = ‖χ₀‖ exp(-η_k)` (`η_k = (log 2 / 2) / (k + 1)`) and applying
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` on two compact slit-free polar
rectangles `[ -η_k, log(1 + δ) ] × [ ε_k, θ_- - ε_k ]` and
`[ -η_k, log(1 + δ) ] × [ θ_- + ε_k, 2π - ε_k ]`.
-/

public section

noncomputable section

open Complex Filter Function Metric MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2509_14763

/-- Radial slit `{t w : t ≥ 1}` starting at `w : ℂ`. -/
def radialSlit (w : ℂ) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ, 1 ≤ t ∧ z = (t : ℂ) * w}

theorem radialSlit_def (w : ℂ) :
    radialSlit w = {z : ℂ | ∃ t : ℝ, 1 ≤ t ∧ z = (t : ℂ) * w} := by
  rw [radialSlit]

/-- Star-shaped two-slit Pac-Man domain
`B(0, ‖χ₀‖(1 + 2δ)) \ (radialSlit χ₀ ∪ radialSlit (conj χ₀))`. -/
def pacManDomain (χ₀ : ℂ) (δ : ℝ) : Set ℂ :=
  Metric.ball 0 (‖χ₀‖ * (1 + 2 * δ)) \ (radialSlit χ₀ ∪ radialSlit (starRingEnd ℂ χ₀))

theorem pacManDomain_def (χ₀ : ℂ) (δ : ℝ) :
    pacManDomain χ₀ δ =
      Metric.ball 0 (‖χ₀‖ * (1 + 2 * δ)) \
        (radialSlit χ₀ ∪ radialSlit (starRingEnd ℂ χ₀)) := by
  rw [pacManDomain]

theorem norm_le_of_mem_radialSlit {w z : ℂ} (hz : z ∈ radialSlit w) :
    ‖w‖ ≤ ‖z‖ := by
  rcases hz with ⟨t, ht, rfl⟩
  rw [norm_mul, Complex.norm_of_nonneg (by linarith)]
  exact le_mul_of_one_le_left (norm_nonneg w) ht

theorem isClosed_radialSlit {w : ℂ} (hw : w ≠ 0) : IsClosed (radialSlit w) := by
  have heq : radialSlit w = {z : ℂ | 1 ≤ (z / w).re ∧ (z / w).im = 0} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 1 ≤ ((t : ℂ) * w / w).re ∧ ((t : ℂ) * w / w).im = 0
      rw [mul_div_cancel_right₀ (t : ℂ) hw]
      exact ⟨by simpa using ht, Complex.ofReal_im t⟩
    · rintro ⟨hre, him⟩
      refine ⟨(z / w).re, hre, ?_⟩
      have hzw : ((z / w).re : ℂ) = z / w := by
        apply Complex.ext <;> simp [him]
      rw [hzw, div_mul_cancel₀ z hw]
  rw [heq]
  have hdiv : Continuous fun z : ℂ ↦ z / w := continuous_id.div_const w
  exact (isClosed_le continuous_const (Complex.continuous_re.comp hdiv)).inter
    (isClosed_eq (Complex.continuous_im.comp hdiv) continuous_const)

theorem isOpen_pacManDomain {χ₀ : ℂ} (hχ₀ : χ₀ ≠ 0) (δ : ℝ) :
    IsOpen (pacManDomain χ₀ δ) := by
  have hconj : starRingEnd ℂ χ₀ ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective (starRingEnd ℂ))).mpr hχ₀
  exact isOpen_ball.sdiff ((isClosed_radialSlit hχ₀).union (isClosed_radialSlit hconj))

theorem ball_subset_pacManDomain (χ₀ : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.ball 0 ‖χ₀‖ ⊆ pacManDomain χ₀ δ := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]
    have hle : ‖χ₀‖ ≤ ‖χ₀‖ * (1 + 2 * δ) :=
      le_mul_of_one_le_right (norm_nonneg χ₀) (by linarith)
    exact lt_of_lt_of_le hz hle
  · rintro (hs | hs)
    · exact not_le_of_gt hz (norm_le_of_mem_radialSlit hs)
    · have hn := norm_le_of_mem_radialSlit hs
      rw [Complex.norm_conj] at hn
      exact not_le_of_gt hz hn

theorem closedBall_subset_pacManDomain {χ₀ : ℂ} {r δ : ℝ} (hr : r < ‖χ₀‖) (hδ : 0 ≤ δ) :
    Metric.closedBall 0 r ⊆ pacManDomain χ₀ δ :=
  (Metric.closedBall_subset_ball hr).trans (ball_subset_pacManDomain χ₀ hδ)

theorem zero_mem_pacManDomain {χ₀ : ℂ} (hχ₀ : χ₀ ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (0 : ℂ) ∈ pacManDomain χ₀ δ :=
  ball_subset_pacManDomain χ₀ hδ (mem_ball_self (norm_pos_iff.mpr hχ₀))

/-- Star-shapedness of `pacManDomain χ₀ δ` with respect to the origin `0`. -/
theorem mul_mem_pacManDomain {χ₀ z : ℂ} {δ s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hz : z ∈ pacManDomain χ₀ δ) : (s : ℂ) * z ∈ pacManDomain χ₀ δ := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp only [Complex.ofReal_zero, zero_mul]
    have hball : 0 < ‖χ₀‖ * (1 + 2 * δ) :=
      (norm_nonneg z).trans_lt (mem_ball_zero_iff.mp hz.1)
    refine ⟨mem_ball_self hball, ?_⟩
    rintro (⟨t, ht, h0⟩ | ⟨t, ht, h0⟩)
    · have hχ0 : χ₀ = 0 := by
        rcases mul_eq_zero.mp h0.symm with ht0 | hχ
        · exact absurd ht0 (Complex.ofReal_ne_zero.mpr (by linarith))
        · exact hχ
      rw [hχ0, norm_zero, zero_mul] at hball
      exact lt_irrefl 0 hball
    · have hχ0 : χ₀ = 0 := by
        rcases mul_eq_zero.mp h0.symm with ht0 | hχ
        · exact absurd ht0 (Complex.ofReal_ne_zero.mpr (by linarith))
        · exact (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp hχ
      rw [hχ0, norm_zero, zero_mul] at hball
      exact lt_irrefl 0 hball
  · refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs0]
      exact (mul_le_of_le_one_left (norm_nonneg z) hs1).trans_lt (mem_ball_zero_iff.mp hz.1)
    · rintro (⟨t, ht, heq⟩ | ⟨t, ht, heq⟩)
      · apply hz.2; left
        refine ⟨t / s, (one_le_div hs_pos).mpr (hs1.trans ht), ?_⟩
        have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
        push_cast
        field_simp [hs_ne]
        linear_combination heq
      · apply hz.2; right
        refine ⟨t / s, (one_le_div hs_pos).mpr (hs1.trans ht), ?_⟩
        have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
        push_cast
        field_simp [hs_ne]
        linear_combination heq

theorem conj_mem_pacManDomain {χ₀ z : ℂ} {δ : ℝ} (hz : z ∈ pacManDomain χ₀ δ) :
    starRingEnd ℂ z ∈ pacManDomain χ₀ δ := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_conj]
    exact mem_ball_zero_iff.mp hz.1
  · rintro (⟨t, ht, heq⟩ | ⟨t, ht, heq⟩)
    · apply hz.2; right
      refine ⟨t, ht, ?_⟩
      have h := congr_arg (starRingEnd ℂ) heq
      simpa using h
    · apply hz.2; left
      refine ⟨t, ht, ?_⟩
      have h := congr_arg (starRingEnd ℂ) heq
      simpa using h

/-! ### Polar geometry and elementary trigonometric/exponential inequalities -/

private lemma conj_div_arg_in_Ioo {χ₀ : ℂ} (hre : 0 < χ₀.re) (him : χ₀.im < 0) :
    0 < (starRingEnd ℂ χ₀ / χ₀).arg ∧ (starRingEnd ℂ χ₀ / χ₀).arg < Real.pi ∧
      χ₀ * Complex.exp (((starRingEnd ℂ χ₀ / χ₀).arg : ℂ) * I) = starRingEnd ℂ χ₀ := by
  have hχ_ne : χ₀ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  set q : ℂ := starRingEnd ℂ χ₀ / χ₀
  have hnorm_q : ‖q‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_pos_iff.mpr hχ_ne).ne']
  have him_q : 0 < q.im := by
    have hsq : 0 < Complex.normSq χ₀ := Complex.normSq_pos.mpr hχ_ne
    have hsq_ne : (Complex.normSq χ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
    have hq_mul : q * (Complex.normSq χ₀ : ℂ) = starRingEnd ℂ χ₀ * starRingEnd ℂ χ₀ := by
      dsimp only [q]
      rw [← Complex.mul_conj χ₀]
      field_simp [hχ_ne]
    have hq_eq : q = (((Complex.normSq χ₀)⁻¹ : ℝ) : ℂ) *
        (starRingEnd ℂ χ₀ * starRingEnd ℂ χ₀) := by
      rw [Complex.ofReal_inv, ← hq_mul]
      field_simp [hsq_ne]
    rw [hq_eq, Complex.im_ofReal_mul]
    have hnum_im : (starRingEnd ℂ χ₀ * starRingEnd ℂ χ₀).im = -2 * χ₀.re * χ₀.im := by
      simp [Complex.mul_im]
      ring
    rw [hnum_im]
    exact mul_pos (inv_pos.mpr hsq) (by nlinarith)
  have hsin_pos : 0 < Real.sin q.arg := by
    rw [Complex.sin_arg, hnorm_q, div_one]
    exact him_q
  have harg_pos : 0 < q.arg := by
    by_contra hlt
    have hle : q.arg ≤ 0 := le_of_not_gt hlt
    have hgt := Complex.neg_pi_lt_arg q
    have hnonneg : 0 ≤ Real.sin (-q.arg) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hnonneg
    linarith
  have harg_lt_pi : q.arg < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi q) ?_
    intro hpi
    rw [hpi, Real.sin_pi] at hsin_pos
    exact lt_irrefl 0 hsin_pos
  refine ⟨harg_pos, harg_lt_pi, ?_⟩
  have hexp := Complex.norm_mul_exp_arg_mul_I q
  rw [hnorm_q, Complex.ofReal_one, one_mul] at hexp
  calc
    χ₀ * Complex.exp ((q.arg : ℂ) * I) = χ₀ * q := by rw [hexp]
    _ = starRingEnd ℂ χ₀ := mul_div_cancel₀ _ hχ_ne

private lemma exp_polar_mem_pacManDomain {χ₀ : ℂ} {δ : ℝ} (hχ_ne : χ₀ ≠ 0) (hδ : 0 < δ)
    {θm : ℝ} (hθm_pos : 0 < θm) (hθm_lt : θm < Real.pi)
    (hexp_θm : χ₀ * Complex.exp ((θm : ℂ) * I) = starRingEnd ℂ χ₀)
    {w : ℂ} (hu : w.re ≤ Real.log (1 + δ))
    (hθ : (0 < w.im ∧ w.im < θm) ∨ (θm < w.im ∧ w.im < 2 * Real.pi)) :
    χ₀ * Complex.exp w ∈ pacManDomain χ₀ δ := by
  have hR_pos : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have h1δ_pos : 0 < 1 + δ := by linarith
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp]
    have hexp_le : Real.exp w.re ≤ 1 + δ := by
      rw [← Real.exp_log h1δ_pos]
      exact Real.exp_le_exp.mpr hu
    have hlt : 1 + δ < 1 + 2 * δ := by linarith
    exact (mul_le_mul_of_nonneg_left hexp_le hR_pos.le).trans_lt
      (mul_lt_mul_of_pos_left hlt hR_pos)
  · rintro (⟨t, ht, heq⟩ | ⟨t, ht, heq⟩)
    · have hexp_eq : Complex.exp w = (t : ℂ) :=
        mul_left_cancel₀ hχ_ne (heq.trans (mul_comm (t : ℂ) χ₀))
      have him0 : Real.exp w.re * Real.sin w.im = 0 := by
        have h := congr_arg Complex.im hexp_eq
        simpa [Complex.exp_im] using h
      have hsin0 : Real.sin w.im = 0 :=
        (mul_eq_zero.mp him0).resolve_left (Real.exp_pos w.re).ne'
      have hre_eq : Real.exp w.re * Real.cos w.im = t := by
        have h := congr_arg Complex.re hexp_eq
        simpa [Complex.exp_re] using h
      have hcos_pos : 0 < Real.cos w.im :=
        (mul_pos_iff_of_pos_left (Real.exp_pos w.re)).mp (by linarith)
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hcos_n : Real.cos w.im = (-1 : ℝ) ^ n := by
        rw [← hn, Real.cos_int_mul_pi]
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h2m : ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [h2m] at hn
        rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
        · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
          have hneg : w.im < 0 := by nlinarith [Real.pi_pos]
          rcases hθ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        · simp at hn
          rcases hθ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          have hge : 2 * Real.pi ≤ w.im := by nlinarith [Real.pi_pos]
          rcases hθ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      · have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
          rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
            one_zpow, one_mul, zpow_one]
        linarith [hcos_n, hodd]
    · rw [← hexp_θm] at heq
      have hexp_eq : Complex.exp (w - (θm : ℂ) * I) = (t : ℂ) := by
        rw [Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _)]
        exact mul_left_cancel₀ hχ_ne (by linear_combination heq)
      have him0 : Real.exp w.re * Real.sin (w.im - θm) = 0 := by
        have h := congr_arg Complex.im hexp_eq
        simpa [Complex.exp_im] using h
      have hsin0 : Real.sin (w.im - θm) = 0 :=
        (mul_eq_zero.mp him0).resolve_left (Real.exp_pos w.re).ne'
      have hre_eq : Real.exp w.re * Real.cos (w.im - θm) = t := by
        have h := congr_arg Complex.re hexp_eq
        simpa [Complex.exp_re] using h
      have hcos_pos : 0 < Real.cos (w.im - θm) :=
        (mul_pos_iff_of_pos_left (Real.exp_pos w.re)).mp (by linarith)
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hcos_n : Real.cos (w.im - θm) = (-1 : ℝ) ^ n := by
        rw [← hn, Real.cos_int_mul_pi]
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h2m : ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [h2m] at hn
        rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
        · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
          have hle : w.im - θm ≤ -2 * Real.pi := by nlinarith [Real.pi_pos]
          rcases hθ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        · simp at hn
          rcases hθ with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
        · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          have hge : 2 * Real.pi ≤ w.im - θm := by nlinarith [Real.pi_pos]
          rcases hθ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      · have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
          rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
            one_zpow, one_mul, zpow_one]
        linarith [hcos_n, hodd]

private lemma sin_ge_of_mem_Icc_pi_sub {α φ : ℝ} (hα0 : 0 ≤ α) (hα_half : α ≤ Real.pi / 2)
    (h1 : α ≤ φ) (h2 : φ ≤ Real.pi - α) :
    Real.sin α ≤ Real.sin φ := by
  rcases le_or_gt φ (Real.pi / 2) with hle | hgt
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle h1
  · rw [← Real.sin_pi_sub φ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma norm_sub_exp_ge_im {χ₀ : ℂ} (u θ : ℝ) :
    ‖χ₀‖ * Real.exp u * |Real.sin θ| ≤ ‖χ₀ - χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ := by
  have hfac : χ₀ - χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I) =
      χ₀ * (1 - Complex.exp ((u : ℂ) + (θ : ℂ) * I)) := by ring
  rw [hfac, norm_mul]
  have him : |(1 - Complex.exp ((u : ℂ) + (θ : ℂ) * I)).im| ≤
      ‖1 - Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ := Complex.abs_im_le_norm _
  have him_eq : |(1 - Complex.exp ((u : ℂ) + (θ : ℂ) * I)).im| =
      Real.exp u * |Real.sin θ| := by
    have h1 : (1 - Complex.exp ((u : ℂ) + (θ : ℂ) * I)).im = -(Real.exp u * Real.sin θ) := by
      simp [Complex.exp_im]
    rw [h1, abs_neg, abs_mul, abs_of_pos (Real.exp_pos u)]
  rw [him_eq] at him
  exact (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left him (norm_nonneg χ₀))

private lemma norm_conj_sub_exp_ge_im {χ₀ : ℂ} {θm : ℝ}
    (hexp_θm : χ₀ * Complex.exp ((θm : ℂ) * I) = starRingEnd ℂ χ₀) (u θ : ℝ) :
    ‖χ₀‖ * Real.exp u * |Real.sin (θ - θm)| ≤
      ‖starRingEnd ℂ χ₀ - χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ := by
  rw [← hexp_θm]
  have hrew : χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I) =
      (χ₀ * Complex.exp ((θm : ℂ) * I)) * Complex.exp ((u : ℂ) + ((θ - θm : ℝ) : ℂ) * I) := by
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hrew]
  have h := norm_sub_exp_ge_im (χ₀ := χ₀ * Complex.exp ((θm : ℂ) * I)) u (θ - θm)
  rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h

private lemma one_sub_exp_neg_ge_half {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    η / 2 ≤ 1 - Real.exp (-η) := by
  have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hpos : 0 < 1 + η := by linarith
  have hexp_inv : Real.exp (-η) ≤ 1 / (1 + η) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos h1
  have h2 : η / 2 ≤ 1 - 1 / (1 + η) := by
    have hsub : 1 - 1 / (1 + η) = η / (1 + η) := by field_simp [hpos.ne']; ring
    rw [hsub, div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  linarith

private lemma one_add_mul_le_pow_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 + (n : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hnn : 0 ≤ (n : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg δ)
    have hexp : (1 + (n : ℝ) * δ) * (1 + δ) = 1 + ((n : ℝ) + 1) * δ + (n : ℝ) * δ ^ 2 := by ring
    linarith

private lemma rpow_neg_half_le_of_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-(1 / 2 : ℝ)) ≤ a ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _)
    (Real.rpow_le_rpow ha.le hab (by positivity))

private lemma rpow_neg_half_eq_inv_sqrt {a : ℝ} (ha : 0 ≤ a) :
    a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
  rw [Real.rpow_neg ha, Real.sqrt_eq_rpow]

private lemma integral_exp_neg_mul_le {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) :
    ∫ u in a..b, Real.exp (-(k : ℝ) * u) ≤ Real.exp (-(k : ℝ) * a) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd : ∀ u ∈ uIcc a b, HasDerivAt
      (fun x : ℝ ↦ -(Real.exp (-(k : ℝ) * x) / (k : ℝ))) (Real.exp (-(k : ℝ) * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ ↦ -(k : ℝ) * x) (-(k : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (-(k : ℝ))
    have hexp := ((Real.hasDerivAt_exp _).comp u hlin).div_const (k : ℝ)
    refine hexp.neg.congr_deriv ?_
    field_simp [hk_pos.ne']
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-(k : ℝ) * u)) volume a b :=
    (Continuous.comp Real.continuous_exp (continuous_const.mul continuous_id)).intervalIntegrable
      a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hpos : 0 ≤ Real.exp (-(k : ℝ) * b) / (k : ℝ) :=
    div_nonneg (Real.exp_pos _).le hk_pos.le
  linarith

/-! ### Cauchy formula in polar coordinates -/

private lemma iteratedDeriv_div_factorial_eq_polar_integral {f : ℂ → ℂ} {χ₀ : ℂ} (hχ₀ : χ₀ ≠ 0)
    {η : ℝ} (hη : 0 < η) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : DifferentiableOn ℂ f (pacManDomain χ₀ δ)) (k : ℕ) :
    iteratedDeriv k f 0 / (k.factorial : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I)) ^ (-((k : ℤ))) *
            f (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I)) := by
  set R : ℝ := ‖χ₀‖ * Real.exp (-η)
  have hR_pos : 0 < R := mul_pos (norm_pos_iff.mpr hχ₀) (Real.exp_pos _)
  have hR_lt : R < ‖χ₀‖ := by
    have hexp_lt : Real.exp (-η) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hη)
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hχ₀) hexp_lt
  have hsub : Metric.closedBall 0 R ⊆ pacManDomain χ₀ δ :=
    closedBall_subset_pacManDomain hR_lt hδ
  have hcauchy := (hf.mono hsub).circleIntegral_one_div_sub_center_pow_smul hR_pos k
  simp only [sub_zero, smul_eq_mul] at hcauchy
  set ψ₀ : ℝ := χ₀.arg
  have hχ_polar : (‖χ₀‖ : ℂ) * Complex.exp ((ψ₀ : ℂ) * I) = χ₀ :=
    Complex.norm_mul_exp_arg_mul_I χ₀
  have hmap_shift : ∀ θ : ℝ,
      circleMap 0 R (θ + ψ₀) = χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I) := by
    intro θ
    simp only [circleMap, zero_add, R, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    calc
      (‖χ₀‖ : ℂ) * Complex.exp (-η : ℂ) * Complex.exp (((θ + ψ₀ : ℝ) : ℂ) * I)
        = ((‖χ₀‖ : ℂ) * Complex.exp ((ψ₀ : ℂ) * I)) *
            (Complex.exp (-η : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]
          ring
      _ = χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I) := by
          rw [hχ_polar, ← Complex.exp_add]
  set h : ℝ → ℂ := fun θ ↦
    deriv (circleMap 0 R) θ * ((1 / circleMap 0 R θ ^ (k + 1)) * f (circleMap 0 R θ))
  have h_per : Periodic h (2 * Real.pi) := by
    intro θ
    simp only [h, deriv_circleMap, periodic_circleMap 0 R θ]
  have hshift : (∫ θ in (0 : ℝ)..2 * Real.pi, h θ) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, h (θ + ψ₀) := by
    rw [intervalIntegral.integral_comp_add_right h ψ₀]
    simpa [zero_add, add_comm] using (h_per.intervalIntegral_add_eq ψ₀ 0).symm
  have h_eval : ∀ θ : ℝ, h (θ + ψ₀) =
      I * ((χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I)) ^ (-((k : ℤ))) *
        f (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I))) := by
    intro θ
    have hz_ne : circleMap 0 R (θ + ψ₀) ≠ 0 := circleMap_ne_center hR_pos.ne'
    dsimp only [h]
    rw [deriv_circleMap 0 R (θ + ψ₀), pow_succ, one_div, mul_inv, zpow_neg, zpow_natCast,
      ← hmap_shift θ]
    field_simp [hz_ne]
  have hint_eq : (∮ z in C(0, R), 1 / z ^ (k + 1) * f z) =
      I * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I)) ^ (-((k : ℤ))) *
          f (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I)) := by
    change (∫ θ in (0 : ℝ)..2 * Real.pi, h θ) = _
    rw [hshift, intervalIntegral.integral_congr (fun θ _ ↦ h_eval θ),
      intervalIntegral.integral_const_mul]
  rw [hint_eq] at hcauchy
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hI_cancel : (2 * Real.pi / (k.factorial : ℂ)) * iteratedDeriv k f 0 =
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I)) ^ (-((k : ℤ))) *
          f (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I)) := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination -hcauchy
  rw [← hI_cancel]
  field_simp [h2pi_ne, hfac_ne]

/-! ### Main Pac-Man Darboux/Cauchy derivative bound -/

private lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have hmul : 1 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
    mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg x)
  rwa [one_mul, Real.mul_self_sqrt (by linarith)] at hmul

private lemma tip_algebra_eq {ε₀ η₀ M R₀ N : ℝ} {k : ℕ} (hR₀ : 0 < R₀) (hη₀ : 0 < η₀)
    (hN : 0 < N) :
    (4 * (ε₀ / N) / (2 * Real.pi)) *
      ((R₀ ^ k)⁻¹ * Real.exp η₀ * (M * (2 / Real.sqrt (R₀ * ((η₀ / N) / 2))))) =
      ((2 * ε₀ / Real.pi) * M * Real.exp η₀ * (2 / Real.sqrt (R₀ * (η₀ / 2)))) /
        (Real.sqrt N * R₀ ^ k) := by
  have hsq : Real.sqrt (R₀ * ((η₀ / N) / 2)) = Real.sqrt (R₀ * (η₀ / 2)) / Real.sqrt N := by
    have hrew : R₀ * ((η₀ / N) / 2) = (R₀ * (η₀ / 2)) / N := by ring
    rw [hrew, Real.sqrt_div (by positivity)]
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have h1 : Real.sqrt (R₀ * (η₀ / 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : R₀ ^ k ≠ 0 := pow_ne_zero k hR₀.ne'
  rw [hsq]
  field_simp [Real.pi_ne_zero, hN.ne', hsqrtN_pos.ne', h1, h2]
  rw [Real.sq_sqrt hN.le]
  ring

private lemma out_algebra_eq {M R₀ δ N : ℝ} {k : ℕ} (hR₀ : 0 < R₀) (hδ : 0 < δ) (hN : 0 < N) :
    1 * ((R₀ ^ k)⁻¹ * ((2 / δ) / Real.sqrt N) * (2 * M / Real.sqrt (R₀ * δ))) =
      (2 * M / Real.sqrt (R₀ * δ) * (2 / δ)) / (Real.sqrt N * R₀ ^ k) := by
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have h1 : Real.sqrt (R₀ * δ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : R₀ ^ k ≠ 0 := pow_ne_zero k hR₀.ne'
  field_simp [hδ.ne', hsqrtN_pos.ne', h1, h2]

private lemma rad_algebra_eq {η₀ M R₀ N A : ℝ} {k : ℕ} (hR₀ : 0 < R₀) (hN : 0 < N) :
    (4 / (2 * Real.pi)) * ((R₀ ^ k)⁻¹ * (2 * Real.exp η₀ / N) * M * (A * Real.sqrt N)) =
      ((4 / (2 * Real.pi)) * M * (2 * Real.exp η₀) * A) / (Real.sqrt N * R₀ ^ k) := by
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have h2 : R₀ ^ k ≠ 0 := pow_ne_zero k hR₀.ne'
  field_simp [Real.pi_ne_zero, hN.ne', hsqrtN_pos.ne', h2]
  rw [Real.sq_sqrt hN.le]
  ring

private lemma inv_half_mul_eq (δ S : ℝ) : ((δ / 2) * S)⁻¹ = (2 / δ) / S := by
  rw [mul_inv, inv_div, ← div_eq_mul_inv]

private lemma div_mul_div_N {a b c d : ℝ} (hd : d ≠ 0) :
    a / (b * (c / d)) = (a / (b * c)) * d := by
  by_cases hb : b = 0
  · simp [hb]
  · by_cases hc : c = 0
    · simp [hc]
    · field_simp [hb, hc, hd]

/-- Polar-rectangle Cauchy Taylor bound on `pacManDomain χ₀ δ`: if `f` is holomorphic on
`pacManDomain χ₀ δ` (`0 < χ₀.re`, `χ₀.im < 0`, `0 < δ`) with inverse-square-root growth at both
conjugate branch points `χ₀` and `\bar{χ}_0`, then
`‖iteratedDeriv k f 0 / k!‖ ≤ C / (√(k + 1) * ‖χ₀‖ ^ k)` for all `k : ℕ`. -/
theorem pacMan_iteratedDeriv_bound {f : ℂ → ℂ} {χ₀ : ℂ} {δ M : ℝ}
    (hre : 0 < χ₀.re) (him : χ₀.im < 0) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (pacManDomain χ₀ δ))
    (hbound : ∀ z ∈ pacManDomain χ₀ δ,
      ‖f z‖ ≤ M * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) + ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)))) :
    ∃ C > 0, ∀ k : ℕ,
      ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ C / (Real.sqrt (k + 1) * ‖χ₀‖ ^ k) := by
  have hχ_ne : χ₀ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  set R₀ : ℝ := ‖χ₀‖
  have hR₀ : 0 < R₀ := norm_pos_iff.mpr hχ_ne
  obtain ⟨hθm_pos, hθm_lt, hexp_θm⟩ := conj_div_arg_in_Ioo hre him
  set θm : ℝ := (starRingEnd ℂ χ₀ / χ₀).arg
  set α₀ : ℝ := min (θm / 2) ((Real.pi - θm) / 2)
  have hα₀_pos : 0 < α₀ := lt_min (half_pos hθm_pos) (half_pos (sub_pos.mpr hθm_lt))
  have hα₀_le_pi4 : α₀ ≤ Real.pi / 4 := by
    have hsum : θm / 2 + (Real.pi - θm) / 2 = Real.pi / 2 := by ring
    have hmin : 2 * α₀ ≤ θm / 2 + (Real.pi - θm) / 2 :=
      by linarith [min_le_left (θm / 2) ((Real.pi - θm) / 2),
        min_le_right (θm / 2) ((Real.pi - θm) / 2)]
    linarith
  have hsin_α₀_pos : 0 < Real.sin α₀ :=
    Real.sin_pos_of_pos_of_lt_pi hα₀_pos (by linarith [Real.pi_pos])
  set ε₀ : ℝ := α₀ / 2
  have hε₀_pos : 0 < ε₀ := half_pos hα₀_pos
  set η₀ : ℝ := Real.log 2 / 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hη₀_pos : 0 < η₀ := half_pos hlog2_pos
  have hη₀_lt_one : η₀ < 1 := by dsimp only [η₀]; linarith
  set u₁ : ℝ := Real.log (1 + δ)
  have hu₁_pos : 0 < u₁ := Real.log_pos (by linarith)
  -- Explicit constant dominating `k = 0` and all `5` contour segments for `k ≥ 1`
  set C_tip : ℝ := (2 * ε₀ / Real.pi) * M * Real.exp η₀ * (2 / Real.sqrt (R₀ * (η₀ / 2)))
  set C_out : ℝ := 2 * M / Real.sqrt (R₀ * δ) * (2 / δ)
  set C_rad : ℝ := (4 / (2 * Real.pi)) * M * (2 * Real.exp η₀) *
    (Real.sqrt (Real.pi / (R₀ * ε₀)) + 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2)))
  set C_tot : ℝ := max 1 (‖f 0‖ + C_tip + C_out + C_rad)
  have hC_pos : 0 < C_tot := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_tot, hC_pos, fun k ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero,
      zero_add, Real.sqrt_one, pow_zero, mul_one, div_one]
    have hnonneg : 0 ≤ C_tip + C_out + C_rad := by positivity
    exact (by linarith : ‖f 0‖ ≤ ‖f 0‖ + C_tip + C_out + C_rad).trans (le_max_right _ _)
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    set N : ℝ := (k : ℝ) + 1
    have hN_pos : 0 < N := by positivity
    have hN_ge2 : 2 ≤ N := by dsimp only [N]; exact_mod_cast Nat.succ_le_succ hk1
    set ε : ℝ := ε₀ / N
    set η : ℝ := η₀ / N
    have hε_pos : 0 < ε := div_pos hε₀_pos hN_pos
    have hη_pos : 0 < η := div_pos hη₀_pos hN_pos
    have hε_le : ε ≤ ε₀ := div_le_self hε₀_pos.le (by linarith)
    have hη_le : η ≤ η₀ := div_le_self hη₀_pos.le (by linarith)
    have hη_le_log2 : η ≤ Real.log 2 := by dsimp only [η₀] at hη_le; linarith
    have hθ_ord1 : ε < θm - ε := by
      have h1 : 2 * α₀ ≤ θm := by
        have := min_le_left (θm / 2) ((Real.pi - θm) / 2); linarith
      dsimp only [ε₀] at hε_le; linarith
    have hθ_ord2 : θm + ε < 2 * Real.pi - ε := by
      have h1 : 2 * α₀ ≤ Real.pi - θm := by
        have := min_le_right (θm / 2) ((Real.pi - θm) / 2); linarith
      dsimp only [ε₀] at hε_le; linarith [Real.pi_pos]
    set G : ℂ → ℂ := fun w ↦ (χ₀ * Complex.exp w) ^ (-((k : ℤ))) * f (χ₀ * Complex.exp w)
    have hG_diff_at : ∀ w : ℂ, χ₀ * Complex.exp w ∈ pacManDomain χ₀ δ →
        DifferentiableAt ℂ G w := by
      intro w hw
      have hmap : DifferentiableAt ℂ (fun z : ℂ ↦ χ₀ * Complex.exp z) w :=
        Complex.differentiable_exp.differentiableAt.const_mul χ₀
      have hne : χ₀ * Complex.exp w ≠ 0 := mul_ne_zero hχ_ne (Complex.exp_ne_zero w)
      have hzpow : DifferentiableAt ℂ (fun z : ℂ ↦ (χ₀ * Complex.exp z) ^ (-((k : ℤ)))) w :=
        hmap.zpow (Or.inl hne)
      have hfw : DifferentiableAt ℂ (fun z : ℂ ↦ f (χ₀ * Complex.exp z)) w :=
        (hf.differentiableAt ((isOpen_pacManDomain hχ_ne δ).mem_nhds hw)).comp w hmap
      exact hzpow.mul hfw
    -- Cauchy polar integral representation at `u = -η`
    have hpolar := iteratedDeriv_div_factorial_eq_polar_integral hχ_ne hη_pos hδ.le hf k
    -- Continuity along `-η + θ * I` for splitting `[0, 2π]` into 5 subintervals
    have hcont_inner : Continuous fun θ : ℝ ↦ G ((-η : ℂ) + (θ : ℂ) * I) := by
      rw [continuous_iff_continuousAt]
      intro θ
      have hw : χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I) ∈ pacManDomain χ₀ δ := by
        refine ball_subset_pacManDomain χ₀ hδ.le ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp]
        have hre_w : ((-η : ℂ) + (θ : ℂ) * I).re = -η := by simp
        rw [hre_w]
        exact mul_lt_of_lt_one_right hR₀
          (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hη_pos))
      have hlin : Continuous fun t : ℝ ↦ (-η : ℂ) + (t : ℂ) * I := by fun_prop
      exact ContinuousAt.comp (g := G) (f := fun t : ℝ ↦ (-η : ℂ) + (t : ℂ) * I)
        (hG_diff_at _ hw).continuousAt hlin.continuousAt
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ ↦ G ((-η : ℂ) + (θ : ℂ) * I)) volume a b :=
      fun a b ↦ hcont_inner.intervalIntegrable a b
    have hsplit5 :
        (∫ θ in (0 : ℝ)..2 * Real.pi, G ((-η : ℂ) + (θ : ℂ) * I)) =
          (∫ θ in (0 : ℝ)..ε, G ((-η : ℂ) + (θ : ℂ) * I)) +
          (∫ θ in ε..(θm - ε), G ((-η : ℂ) + (θ : ℂ) * I)) +
          (∫ θ in (θm - ε)..(θm + ε), G ((-η : ℂ) + (θ : ℂ) * I)) +
          (∫ θ in (θm + ε)..(2 * Real.pi - ε), G ((-η : ℂ) + (θ : ℂ) * I)) +
          (∫ θ in (2 * Real.pi - ε)..2 * Real.pi, G ((-η : ℂ) + (θ : ℂ) * I)) := by
      calc
        (∫ θ in (0 : ℝ)..2 * Real.pi, G ((-η : ℂ) + (θ : ℂ) * I))
          = (∫ θ in (0 : ℝ)..(2 * Real.pi - ε), G ((-η : ℂ) + (θ : ℂ) * I)) +
              (∫ θ in (2 * Real.pi - ε)..2 * Real.pi, G ((-η : ℂ) + (θ : ℂ) * I)) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hint 0 (2 * Real.pi - ε)) (hint (2 * Real.pi - ε) (2 * Real.pi))).symm
        _ = (∫ θ in (0 : ℝ)..(θm + ε), G ((-η : ℂ) + (θ : ℂ) * I)) +
              (∫ θ in (θm + ε)..(2 * Real.pi - ε), G ((-η : ℂ) + (θ : ℂ) * I)) +
              (∫ θ in (2 * Real.pi - ε)..2 * Real.pi, G ((-η : ℂ) + (θ : ℂ) * I)) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint 0 (θm + ε)) (hint (θm + ε) (2 * Real.pi - ε))]
        _ = (∫ θ in (0 : ℝ)..(θm - ε), G ((-η : ℂ) + (θ : ℂ) * I)) +
              (∫ θ in (θm - ε)..(θm + ε), G ((-η : ℂ) + (θ : ℂ) * I)) +
              (∫ θ in (θm + ε)..(2 * Real.pi - ε), G ((-η : ℂ) + (θ : ℂ) * I)) +
              (∫ θ in (2 * Real.pi - ε)..2 * Real.pi, G ((-η : ℂ) + (θ : ℂ) * I)) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint 0 (θm - ε)) (hint (θm - ε) (θm + ε))]
        _ = _ := by
            rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 ε) (hint ε (θm - ε))]
    -- Helper: rectangle Cauchy bound on `[ -η, u₁ ] × [ a, b ]` inside a slit-free band
    have hrect_bound : ∀ a b : ℝ, a ≤ b →
        ((0 < a ∧ b < θm) ∨ (θm < a ∧ b < 2 * Real.pi)) →
        ‖∫ θ in a..b, G ((-η : ℂ) + (θ : ℂ) * I)‖ ≤
          ‖∫ θ in a..b, G ((u₁ : ℂ) + (θ : ℂ) * I)‖ +
          ‖∫ u in (-η)..u₁, G ((u : ℂ) + (a : ℂ) * I)‖ +
          ‖∫ u in (-η)..u₁, G ((u : ℂ) + (b : ℂ) * I)‖ := by
      intro a b hab hband
      set z0 : ℂ := (-η : ℂ) + (a : ℂ) * I
      set w0 : ℂ := (u₁ : ℂ) + (b : ℂ) * I
      have hz0_re : z0.re = -η := by simp [z0]
      have hz0_im : z0.im = a := by simp [z0]
      have hw0_re : w0.re = u₁ := by simp [w0]
      have hw0_im : w0.im = b := by simp [w0]
      have hdiff_rect : DifferentiableOn ℂ G ([[z0.re, w0.re]] ×ℂ [[z0.im, w0.im]]) := by
        intro w hw
        refine (hG_diff_at w ?_).differentiableWithinAt
        rw [hz0_re, hw0_re, hz0_im, hw0_im] at hw
        have hw_re := (uIcc_of_le (by linarith : -η ≤ u₁) ▸ hw.1 : w.re ∈ Icc (-η) u₁)
        have hw_im := (uIcc_of_le hab ▸ hw.2 : w.im ∈ Icc a b)
        refine exp_polar_mem_pacManDomain hχ_ne hδ hθm_pos hθm_lt hexp_θm hw_re.2 ?_
        rcases hband with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; exact ⟨lt_of_lt_of_le ha hw_im.1, lt_of_le_of_lt hw_im.2 hb⟩
        · right; exact ⟨lt_of_lt_of_le ha hw_im.1, lt_of_le_of_lt hw_im.2 hb⟩
      have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z0 w0 hdiff_rect
      rw [hz0_re, hz0_im, hw0_re, hw0_im] at hzero
      simp only [smul_eq_mul, Complex.ofReal_neg] at hzero
      have heq_I : I * (∫ y in a..b, G ((-η : ℂ) + (y : ℂ) * I)) =
          I * (∫ y in a..b, G ((u₁ : ℂ) + (y : ℂ) * I)) +
          (∫ x in (-η)..u₁, G ((x : ℂ) + (a : ℂ) * I)) -
          (∫ x in (-η)..u₁, G ((x : ℂ) + (b : ℂ) * I)) := by
        linear_combination -hzero
      have hnorm_I : ‖∫ y in a..b, G ((-η : ℂ) + (y : ℂ) * I)‖ =
          ‖I * (∫ y in a..b, G ((-η : ℂ) + (y : ℂ) * I))‖ := by
        rw [norm_mul, norm_I, one_mul]
      rw [hnorm_I, heq_I]
      have htri1 := norm_sub_le
        (I * (∫ y in a..b, G ((u₁ : ℂ) + (y : ℂ) * I)) +
          (∫ x in (-η)..u₁, G ((x : ℂ) + (a : ℂ) * I)))
        (∫ x in (-η)..u₁, G ((x : ℂ) + (b : ℂ) * I))
      have htri2 := norm_add_le
        (I * (∫ y in a..b, G ((u₁ : ℂ) + (y : ℂ) * I)))
        (∫ x in (-η)..u₁, G ((x : ℂ) + (a : ℂ) * I))
      rw [norm_mul, norm_I, one_mul] at htri2
      linarith
    -- Pointwise norm formula for `G (u + θ * I)`
    have hG_norm : ∀ u θ : ℝ,
        ‖G ((u : ℂ) + (θ : ℂ) * I)‖ =
          R₀ ^ (-((k : ℤ))) * Real.exp (-(k : ℝ) * u) *
            ‖f (χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I))‖ := by
      intro u θ
      simp only [G, norm_mul, norm_zpow, Complex.norm_exp]
      have hre_w : ((u : ℂ) + (θ : ℂ) * I).re = u := by simp
      rw [hre_w, mul_zpow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
        ← Real.exp_nat_mul, ← Real.exp_neg]
      ring_nf
    have hR₀_zpow : R₀ ^ (-((k : ℤ))) = (R₀ ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    -- Bound 1: inner keyhole tip arcs at `u = -η`
    have hG_tip : ∀ θ : ℝ,
        ‖G ((-η : ℂ) + (θ : ℂ) * I)‖ ≤
          (R₀ ^ k)⁻¹ * Real.exp η₀ * (M * (2 / Real.sqrt (R₀ * (η / 2)))) := by
      intro θ
      have hz_mem : χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I) ∈ pacManDomain χ₀ δ := by
        refine ball_subset_pacManDomain χ₀ hδ.le ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp]
        have hre_w : ((-η : ℂ) + (θ : ℂ) * I).re = -η := by simp
        rw [hre_w]
        exact mul_lt_of_lt_one_right hR₀
          (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hη_pos))
      have hη_le1 : η ≤ 1 := hη_le.trans hη₀_lt_one.le
      have hgap : R₀ * (η / 2) ≤ R₀ * (1 - Real.exp (-η)) :=
        mul_le_mul_of_nonneg_left (one_sub_exp_neg_ge_half hη_pos.le hη_le1) hR₀.le
      have hgap_pos : 0 < R₀ * (η / 2) := mul_pos hR₀ (half_pos hη_pos)
      have hz_norm : ‖χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I)‖ = R₀ * Real.exp (-η) := by
        rw [norm_mul, Complex.norm_exp]
        simp [R₀]
      have hd1 : R₀ * (η / 2) ≤ ‖χ₀ - χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I)‖ := by
        have h := norm_sub_norm_le χ₀ (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I))
        rw [hz_norm] at h
        linarith
      have hd2 : R₀ * (η / 2) ≤
          ‖starRingEnd ℂ χ₀ - χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I)‖ := by
        have h := norm_sub_norm_le (starRingEnd ℂ χ₀)
          (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I))
        rw [Complex.norm_conj, hz_norm] at h
        linarith
      have hf_le := hbound _ hz_mem
      have hr1 := rpow_neg_half_le_of_ge hgap_pos hd1
      have hr2 := rpow_neg_half_le_of_ge hgap_pos hd2
      rw [rpow_neg_half_eq_inv_sqrt hgap_pos.le] at hr1 hr2
      have hf_le' : ‖f (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I))‖ ≤
          M * (2 / Real.sqrt (R₀ * (η / 2))) := by
        calc
          ‖f (χ₀ * Complex.exp ((-η : ℂ) + (θ : ℂ) * I))‖
            ≤ M * ((Real.sqrt (R₀ * (η / 2)))⁻¹ + (Real.sqrt (R₀ * (η / 2)))⁻¹) :=
              hf_le.trans (mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) hM)
          _ = M * (2 / Real.sqrt (R₀ * (η / 2))) := by ring
      have hexp_le : Real.exp (-(k : ℝ) * (-η)) ≤ Real.exp η₀ := by
        rw [neg_mul_neg]
        apply Real.exp_le_exp.mpr
        dsimp only [η, N]
        have hkN : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        calc
          (k : ℝ) * (η₀ / ((k : ℝ) + 1)) = η₀ * ((k : ℝ) / ((k : ℝ) + 1)) := by ring
          _ ≤ η₀ * 1 := mul_le_mul_of_nonneg_left hkN hη₀_pos.le
          _ = η₀ := mul_one η₀
      have hg := hG_norm (-η) θ
      simp only [Complex.ofReal_neg] at hg
      rw [hg, hR₀_zpow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (pow_nonneg hR₀.le k)))
        hf_le' (norm_nonneg _) (by positivity)
    have htip_seg : ∀ a b : ℝ, a ≤ b →
        ‖∫ θ in a..b, G ((-η : ℂ) + (θ : ℂ) * I)‖ ≤
          (b - a) * ((R₀ ^ k)⁻¹ * Real.exp η₀ * (M * (2 / Real.sqrt (R₀ * (η / 2))))) := by
      intro a b hab
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := (R₀ ^ k)⁻¹ * Real.exp η₀ * (M * (2 / Real.sqrt (R₀ * (η / 2)))))
        (fun θ _ ↦ hG_tip θ)
      rwa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at h
    -- Bound 2: outer arcs at `u = u₁ = log (1 + δ)` inside slit-free bands
    have hG_outer : ∀ θ : ℝ, ((0 < θ ∧ θ < θm) ∨ (θm < θ ∧ θ < 2 * Real.pi)) →
        ‖G ((u₁ : ℂ) + (θ : ℂ) * I)‖ ≤
          (R₀ ^ k)⁻¹ * ((1 + δ) ^ k)⁻¹ * (2 * M / Real.sqrt (R₀ * δ)) := by
      intro θ hθ
      have hz_mem : χ₀ * Complex.exp ((u₁ : ℂ) + (θ : ℂ) * I) ∈ pacManDomain χ₀ δ :=
        exp_polar_mem_pacManDomain hχ_ne hδ hθm_pos hθm_lt hexp_θm
          (by simp [u₁]) (by simpa using hθ)
      have hz_norm : ‖χ₀ * Complex.exp ((u₁ : ℂ) + (θ : ℂ) * I)‖ = R₀ * (1 + δ) := by
        rw [norm_mul, Complex.norm_exp]
        simp [R₀, u₁, Real.exp_log (by linarith : 0 < 1 + δ)]
      have hgap_pos : 0 < R₀ * δ := mul_pos hR₀ hδ
      have hd1 : R₀ * δ ≤ ‖χ₀ - χ₀ * Complex.exp ((u₁ : ℂ) + (θ : ℂ) * I)‖ := by
        rw [norm_sub_rev]
        have h := norm_sub_norm_le (χ₀ * Complex.exp ((u₁ : ℂ) + (θ : ℂ) * I)) χ₀
        rw [hz_norm] at h
        linarith
      have hd2 : R₀ * δ ≤
          ‖starRingEnd ℂ χ₀ - χ₀ * Complex.exp ((u₁ : ℂ) + (θ : ℂ) * I)‖ := by
        rw [norm_sub_rev]
        have h := norm_sub_norm_le (χ₀ * Complex.exp ((u₁ : ℂ) + (θ : ℂ) * I)) (starRingEnd ℂ χ₀)
        rw [hz_norm, Complex.norm_conj] at h
        linarith
      have hr1 := rpow_neg_half_le_of_ge hgap_pos hd1
      have hr2 := rpow_neg_half_le_of_ge hgap_pos hd2
      rw [rpow_neg_half_eq_inv_sqrt hgap_pos.le] at hr1 hr2
      have hf_le : ‖f (χ₀ * Complex.exp ((u₁ : ℂ) + (θ : ℂ) * I))‖ ≤
          2 * M / Real.sqrt (R₀ * δ) := by
        calc
          ‖f (χ₀ * Complex.exp ((u₁ : ℂ) + (θ : ℂ) * I))‖
            ≤ M * ((Real.sqrt (R₀ * δ))⁻¹ + (Real.sqrt (R₀ * δ))⁻¹) :=
              (hbound _ hz_mem).trans (mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) hM)
          _ = 2 * M / Real.sqrt (R₀ * δ) := by ring
      have hexp_eq : Real.exp (-(k : ℝ) * u₁) = ((1 + δ) ^ k)⁻¹ := by
        rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith : 0 < 1 + δ)]
      rw [hG_norm u₁ θ, hR₀_zpow, hexp_eq]
      exact mul_le_mul_of_nonneg_left hf_le (by positivity)
    -- Bound 3: radial keyhole sides `u ∈ [-η, u₁]` at the 4 angles `ε, θm - ε, θm + ε, 2π - ε`
    have hsin_ε : 2 / Real.pi * ε ≤ Real.sin ε := by
      refine Real.mul_le_sin hε_pos.le ?_
      have : ε₀ ≤ Real.pi / 8 := by dsimp only [ε₀]; linarith
      linarith
    have hrad_side : ∀ θ : ℝ,
        (θ = ε ∨ θ = θm - ε ∨ θ = θm + ε ∨ θ = 2 * Real.pi - ε) →
        ‖∫ u in (-η)..u₁, G ((u : ℂ) + (θ : ℂ) * I)‖ ≤
          (R₀ ^ k)⁻¹ * (2 * Real.exp η₀ / N) * M *
            (Real.sqrt (Real.pi / (R₀ * ε)) + 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2))) := by
      intro θ hθ_choice
      have hθ_band : (0 < θ ∧ θ < θm) ∨ (θm < θ ∧ θ < 2 * Real.pi) := by
        rcases hθ_choice with rfl | rfl | rfl | rfl
        · left; exact ⟨hε_pos, by linarith⟩
        · left; exact ⟨by linarith, by linarith⟩
        · right; exact ⟨by linarith, by linarith⟩
        · right; exact ⟨by linarith, by linarith⟩
      -- Check the angle separation `|sin θ|` and `|sin (θ - θm)|`
      have h_angles : (2 / Real.pi * ε ≤ |Real.sin θ| ∧ Real.sin α₀ ≤ |Real.sin (θ - θm)|) ∨
          (Real.sin α₀ ≤ |Real.sin θ| ∧ 2 / Real.pi * ε ≤ |Real.sin (θ - θm)|) := by
        have h2α_θm : 2 * α₀ ≤ θm := by
          have := min_le_left (θm / 2) ((Real.pi - θm) / 2); linarith
        have h2α_pi : 2 * α₀ ≤ Real.pi - θm := by
          have := min_le_right (θm / 2) ((Real.pi - θm) / 2); linarith
        have hε_α2 : ε ≤ α₀ / 2 := hε_le
        rcases hθ_choice with rfl | rfl | rfl | rfl
        · left
          refine ⟨hsin_ε.trans (le_abs_self _), ?_⟩
          have h1 : Real.sin (ε - θm) = -Real.sin (θm - ε) := by
            rw [← Real.sin_neg]; congr 1; ring
          rw [h1, abs_neg]
          exact (sin_ge_of_mem_Icc_pi_sub hα₀_pos.le (by linarith) (by linarith)
            (by linarith)).trans (le_abs_self _)
        · right
          refine ⟨(sin_ge_of_mem_Icc_pi_sub hα₀_pos.le (by linarith) (by linarith)
            (by linarith)).trans (le_abs_self _), ?_⟩
          have h1 : θm - ε - θm = -ε := by ring
          rw [h1, Real.sin_neg, abs_neg]
          exact hsin_ε.trans (le_abs_self _)
        · right
          refine ⟨(sin_ge_of_mem_Icc_pi_sub hα₀_pos.le (by linarith) (by linarith)
            (by linarith)).trans (le_abs_self _), ?_⟩
          have h1 : θm + ε - θm = ε := by ring
          rw [h1]
          exact hsin_ε.trans (le_abs_self _)
        · left
          have h1 : Real.sin (2 * Real.pi - ε) = -Real.sin ε := Real.sin_two_pi_sub ε
          refine ⟨by rw [h1, abs_neg]; exact hsin_ε.trans (le_abs_self _), ?_⟩
          have h2 : 2 * Real.pi - ε - θm = 2 * Real.pi - (θm + ε) := by ring
          rw [h2, Real.sin_two_pi_sub, abs_neg]
          exact (sin_ge_of_mem_Icc_pi_sub hα₀_pos.le (by linarith) (by linarith)
            (by linarith)).trans (le_abs_self _)
      set K_θ : ℝ := M * (Real.sqrt (Real.pi / (R₀ * ε)) +
        1 / Real.sqrt (R₀ * (Real.sin α₀ / 2)))
      have hpt : ∀ u ∈ Icc (-η) u₁,
          ‖G ((u : ℂ) + (θ : ℂ) * I)‖ ≤ (R₀ ^ k)⁻¹ * K_θ * Real.exp (-(k : ℝ) * u) := by
        intro u hu
        have hz_mem : χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I) ∈ pacManDomain χ₀ δ :=
          exp_polar_mem_pacManDomain hχ_ne hδ hθm_pos hθm_lt hexp_θm
            (by simpa using hu.2) (by simpa using hθ_band)
        have hexp_u_ge : (1 / 2 : ℝ) ≤ Real.exp u := by
          have hle : -Real.log 2 ≤ u := by linarith [hu.1, hη_le_log2]
          have h := Real.exp_le_exp.mpr hle
          rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at h
        have hd_near_pos : 0 < R₀ * ε / Real.pi := div_pos (mul_pos hR₀ hε_pos) Real.pi_pos
        have hd_far_pos : 0 < R₀ * (Real.sin α₀ / 2) := mul_pos hR₀ (half_pos hsin_α₀_pos)
        have hsum_le : ‖χ₀ - χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ ^ (-(1 / 2 : ℝ)) +
            ‖starRingEnd ℂ χ₀ - χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ ^ (-(1 / 2 : ℝ)) ≤
            Real.sqrt (Real.pi / (R₀ * ε)) + 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2)) := by
          have hrew_near : (R₀ * ε / Real.pi) ^ (-(1 / 2 : ℝ)) =
              Real.sqrt (Real.pi / (R₀ * ε)) := by
            rw [rpow_neg_half_eq_inv_sqrt hd_near_pos.le, Real.sqrt_div (mul_pos hR₀ hε_pos).le,
              inv_div, ← Real.sqrt_div Real.pi_pos.le]
          have hrew_far : (R₀ * (Real.sin α₀ / 2)) ^ (-(1 / 2 : ℝ)) =
              1 / Real.sqrt (R₀ * (Real.sin α₀ / 2)) := by
            rw [rpow_neg_half_eq_inv_sqrt hd_far_pos.le, one_div]
          rcases h_angles with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
          · have hb1 : R₀ * ε / Real.pi ≤ ‖χ₀ - χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ := by
              have h := norm_sub_exp_ge_im (χ₀ := χ₀) u θ
              have hm : R₀ * (1 / 2) * (2 / Real.pi * ε) ≤ R₀ * Real.exp u * |Real.sin θ| :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_u_ge hR₀.le) ha1 (by positivity)
                  (by positivity)
              have heq : R₀ * (1 / 2) * (2 / Real.pi * ε) = R₀ * ε / Real.pi := by ring
              linarith
            have hb2 : R₀ * (Real.sin α₀ / 2) ≤
                ‖starRingEnd ℂ χ₀ - χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ := by
              have h := norm_conj_sub_exp_ge_im hexp_θm u θ
              have hm : R₀ * (1 / 2) * Real.sin α₀ ≤ R₀ * Real.exp u * |Real.sin (θ - θm)| :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_u_ge hR₀.le) ha2 hsin_α₀_pos.le
                  (by positivity)
              linarith
            rw [← hrew_near, ← hrew_far]
            exact add_le_add (rpow_neg_half_le_of_ge hd_near_pos hb1)
              (rpow_neg_half_le_of_ge hd_far_pos hb2)
          · have hb1 : R₀ * (Real.sin α₀ / 2) ≤
                ‖χ₀ - χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ := by
              have h := norm_sub_exp_ge_im (χ₀ := χ₀) u θ
              have hm : R₀ * (1 / 2) * Real.sin α₀ ≤ R₀ * Real.exp u * |Real.sin θ| :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_u_ge hR₀.le) ha1 hsin_α₀_pos.le
                  (by positivity)
              linarith
            have hb2 : R₀ * ε / Real.pi ≤
                ‖starRingEnd ℂ χ₀ - χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I)‖ := by
              have h := norm_conj_sub_exp_ge_im hexp_θm u θ
              have hm : R₀ * (1 / 2) * (2 / Real.pi * ε) ≤
                  R₀ * Real.exp u * |Real.sin (θ - θm)| :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_u_ge hR₀.le) ha2 (by positivity)
                  (by positivity)
              have heq : R₀ * (1 / 2) * (2 / Real.pi * ε) = R₀ * ε / Real.pi := by ring
              linarith
            rw [add_comm (Real.sqrt _), ← hrew_near, ← hrew_far]
            exact add_le_add (rpow_neg_half_le_of_ge hd_far_pos hb1)
              (rpow_neg_half_le_of_ge hd_near_pos hb2)
        have hf_le : ‖f (χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I))‖ ≤ K_θ :=
          (hbound _ hz_mem).trans (mul_le_mul_of_nonneg_left hsum_le hM)
        rw [hG_norm u θ, hR₀_zpow]
        calc
          (R₀ ^ k)⁻¹ * Real.exp (-(k : ℝ) * u) *
              ‖f (χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I))‖
            ≤ (R₀ ^ k)⁻¹ * Real.exp (-(k : ℝ) * u) * K_θ :=
              mul_le_mul_of_nonneg_left hf_le (by positivity)
          _ = (R₀ ^ k)⁻¹ * K_θ * Real.exp (-(k : ℝ) * u) := by ring
      have hcont_u : ContinuousOn (fun u : ℝ ↦ G ((u : ℂ) + (θ : ℂ) * I)) (uIcc (-η) u₁) := by
        rw [uIcc_of_le (by linarith)]
        intro u hu
        have hz_mem : χ₀ * Complex.exp ((u : ℂ) + (θ : ℂ) * I) ∈ pacManDomain χ₀ δ :=
          exp_polar_mem_pacManDomain hχ_ne hδ hθm_pos hθm_lt hexp_θm
            (by simpa using hu.2) (by simpa using hθ_band)
        have hlin : Continuous fun x : ℝ ↦ (x : ℂ) + (θ : ℂ) * I := by fun_prop
        exact (ContinuousAt.comp (g := G) (f := fun x : ℝ ↦ (x : ℂ) + (θ : ℂ) * I)
          (hG_diff_at _ hz_mem).continuousAt hlin.continuousAt).continuousWithinAt
      have hint_norm : IntervalIntegrable (fun u : ℝ ↦ ‖G ((u : ℂ) + (θ : ℂ) * I)‖)
          volume (-η) u₁ := (continuous_norm.comp_continuousOn hcont_u).intervalIntegrable
      have hint_rhs : IntervalIntegrable
          (fun u : ℝ ↦ (R₀ ^ k)⁻¹ * K_θ * Real.exp (-(k : ℝ) * u)) volume (-η) u₁ :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on (by linarith : -η ≤ u₁) hint_norm hint_rhs
        hpt
      rw [intervalIntegral.integral_const_mul] at hmono
      have hexp_int := integral_exp_neg_mul_le hk1 (-η) u₁
      have hexp_num : Real.exp (-(k : ℝ) * (-η)) / (k : ℝ) ≤ 2 * Real.exp η₀ / N := by
        rw [neg_mul_neg]
        have hexp_le : Real.exp ((k : ℝ) * η) ≤ Real.exp η₀ := by
          apply Real.exp_le_exp.mpr
          dsimp only [η, N]
          have hkN : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by linarith)
          calc
            (k : ℝ) * (η₀ / ((k : ℝ) + 1)) = η₀ * ((k : ℝ) / ((k : ℝ) + 1)) := by ring
            _ ≤ η₀ * 1 := mul_le_mul_of_nonneg_left hkN hη₀_pos.le
            _ = η₀ := mul_one η₀
        have hk_ge_half : N / 2 ≤ (k : ℝ) := by
          dsimp only [N]
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        calc
          Real.exp ((k : ℝ) * η) / (k : ℝ) ≤ Real.exp η₀ / (N / 2) :=
            div_le_div₀ (Real.exp_pos _).le hexp_le (half_pos hN_pos) hk_ge_half
          _ = 2 * Real.exp η₀ / N := by rw [div_div_eq_mul_div]; ring
      calc
        ‖∫ u in (-η)..u₁, G ((u : ℂ) + (θ : ℂ) * I)‖
          ≤ ∫ u in (-η)..u₁, ‖G ((u : ℂ) + (θ : ℂ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ (R₀ ^ k)⁻¹ * K_θ * (Real.exp (-(k : ℝ) * (-η)) / (k : ℝ)) :=
            hmono.trans (mul_le_mul_of_nonneg_left hexp_int (by positivity))
        _ ≤ (R₀ ^ k)⁻¹ * K_θ * (2 * Real.exp η₀ / N) :=
            mul_le_mul_of_nonneg_left hexp_num (by positivity)
        _ = (R₀ ^ k)⁻¹ * (2 * Real.exp η₀ / N) * M *
              (Real.sqrt (Real.pi / (R₀ * ε)) + 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2))) := by
            dsimp only [K_θ]; ring
    -- Combine the 5 pieces!
    have hrectA := hrect_bound ε (θm - ε) hθ_ord1.le (Or.inl ⟨hε_pos, by linarith⟩)
    have hrectB := hrect_bound (θm + ε) (2 * Real.pi - ε) hθ_ord2.le
      (Or.inr ⟨by linarith, by linarith⟩)
    have houtA : ‖∫ θ in ε..(θm - ε), G ((u₁ : ℂ) + (θ : ℂ) * I)‖ ≤
        (θm - 2 * ε) * ((R₀ ^ k)⁻¹ * ((1 + δ) ^ k)⁻¹ * (2 * M / Real.sqrt (R₀ * δ))) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := θm - ε)
        (C := (R₀ ^ k)⁻¹ * ((1 + δ) ^ k)⁻¹ * (2 * M / Real.sqrt (R₀ * δ)))
        (fun θ hθ ↦ by
          rw [uIoc_of_le hθ_ord1.le] at hθ
          exact hG_outer θ (Or.inl ⟨lt_trans hε_pos hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩))
      rw [abs_of_nonneg (by linarith)] at h
      exact h.trans_eq (by ring)
    have houtB : ‖∫ θ in (θm + ε)..(2 * Real.pi - ε), G ((u₁ : ℂ) + (θ : ℂ) * I)‖ ≤
        (2 * Real.pi - θm - 2 * ε) *
          ((R₀ ^ k)⁻¹ * ((1 + δ) ^ k)⁻¹ * (2 * M / Real.sqrt (R₀ * δ))) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := θm + ε) (b := 2 * Real.pi - ε)
        (C := (R₀ ^ k)⁻¹ * ((1 + δ) ^ k)⁻¹ * (2 * M / Real.sqrt (R₀ * δ)))
        (fun θ hθ ↦ by
          rw [uIoc_of_le hθ_ord2.le] at hθ
          exact hG_outer θ
            (Or.inr ⟨lt_trans (by linarith) hθ.1, lt_of_le_of_lt hθ.2 (by linarith)⟩))
      rw [abs_of_nonneg (by linarith)] at h
      exact h.trans_eq (by ring)
    have htip1 := htip_seg 0 ε hε_pos.le
    have htip2 := htip_seg (θm - ε) (θm + ε) (by linarith)
    have htip3 := htip_seg (2 * Real.pi - ε) (2 * Real.pi) (by linarith)
    have hrad1 := hrad_side ε (Or.inl rfl)
    have hrad2 := hrad_side (θm - ε) (Or.inr (Or.inl rfl))
    have hrad3 := hrad_side (θm + ε) (Or.inr (Or.inr (Or.inl rfl)))
    have hrad4 := hrad_side (2 * Real.pi - ε) (Or.inr (Or.inr (Or.inr rfl)))
    -- Simplify each group to `(C_i / (√N * R₀ ^ k))`
    have hsqrt_N_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have htip_simp :
        (4 * ε / (2 * Real.pi)) *
          ((R₀ ^ k)⁻¹ * Real.exp η₀ * (M * (2 / Real.sqrt (R₀ * (η / 2))))) =
          C_tip / (Real.sqrt N * R₀ ^ k) :=
      tip_algebra_eq hR₀ hη₀_pos hN_pos
    have hout_pow_le : ((1 + δ) ^ k)⁻¹ ≤ (2 / δ) / Real.sqrt N := by
      have hpow : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := one_add_mul_le_pow_nonneg hδ.le k
      have hk_ge : N / 2 ≤ (k : ℝ) := by
        dsimp only [N]
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hsqrt_le : Real.sqrt N ≤ N := sqrt_le_self_of_one_le (by linarith)
      have hden_ge : (δ / 2) * Real.sqrt N ≤ (1 + δ) ^ k := by
        calc
          (δ / 2) * Real.sqrt N ≤ (δ / 2) * N :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = (N / 2) * δ := by ring
          _ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right hk_ge hδ.le
          _ ≤ 1 + (k : ℝ) * δ := by linarith
          _ ≤ (1 + δ) ^ k := hpow
      have hinv := inv_anti₀ (mul_pos (half_pos hδ) hsqrt_N_pos) hden_ge
      exact hinv.trans_eq (inv_half_mul_eq δ (Real.sqrt N))
    have hout_simp :
        ((2 * Real.pi - 4 * ε) / (2 * Real.pi)) *
          ((R₀ ^ k)⁻¹ * ((1 + δ) ^ k)⁻¹ * (2 * M / Real.sqrt (R₀ * δ))) ≤
          C_out / (Real.sqrt N * R₀ ^ k) := by
      have hfrac_le : (2 * Real.pi - 4 * ε) / (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      calc
        ((2 * Real.pi - 4 * ε) / (2 * Real.pi)) *
            ((R₀ ^ k)⁻¹ * ((1 + δ) ^ k)⁻¹ * (2 * M / Real.sqrt (R₀ * δ)))
          ≤ 1 * ((R₀ ^ k)⁻¹ * ((2 / δ) / Real.sqrt N) * (2 * M / Real.sqrt (R₀ * δ))) := by
            refine mul_le_mul hfrac_le ?_ (by positivity) zero_le_one
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hout_pow_le (by positivity)) (by positivity)
        _ = C_out / (Real.sqrt N * R₀ ^ k) := out_algebra_eq hR₀ hδ hN_pos
    have hrad_simp :
        (4 / (2 * Real.pi)) *
          ((R₀ ^ k)⁻¹ * (2 * Real.exp η₀ / N) * M *
            (Real.sqrt (Real.pi / (R₀ * ε)) + 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2)))) ≤
          C_rad / (Real.sqrt N * R₀ ^ k) := by
      have hsq_ε : Real.sqrt (Real.pi / (R₀ * ε)) =
          Real.sqrt (Real.pi / (R₀ * ε₀)) * Real.sqrt N := by
        have hrew : Real.pi / (R₀ * ε) = (Real.pi / (R₀ * ε₀)) * N := div_mul_div_N hN_pos.ne'
        rw [hrew, Real.sqrt_mul (by positivity)]
      have h1_le_sqN : 1 ≤ Real.sqrt N := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsum_le : Real.sqrt (Real.pi / (R₀ * ε)) + 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2)) ≤
          (Real.sqrt (Real.pi / (R₀ * ε₀)) + 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2))) *
            Real.sqrt N := by
        have h2_le := le_mul_of_one_le_right
          (by positivity : 0 ≤ 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2))) h1_le_sqN
        rw [hsq_ε, add_mul]
        linarith
      calc
        (4 / (2 * Real.pi)) *
            ((R₀ ^ k)⁻¹ * (2 * Real.exp η₀ / N) * M *
              (Real.sqrt (Real.pi / (R₀ * ε)) + 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2))))
          ≤ (4 / (2 * Real.pi)) *
              ((R₀ ^ k)⁻¹ * (2 * Real.exp η₀ / N) * M *
                ((Real.sqrt (Real.pi / (R₀ * ε₀)) + 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2))) *
                  Real.sqrt N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
              (by positivity)
        _ = C_rad / (Real.sqrt N * R₀ ^ k) := rad_algebra_eq hR₀ hN_pos
    -- Assemble total integral bound
    have hnorm_2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, norm_inv, Complex.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    rw [hpolar, norm_mul, hnorm_2pi, hsplit5]
    set I1 : ℂ := ∫ θ in (0 : ℝ)..ε, G ((-η : ℂ) + (θ : ℂ) * I)
    set I2 : ℂ := ∫ θ in ε..(θm - ε), G ((-η : ℂ) + (θ : ℂ) * I)
    set I3 : ℂ := ∫ θ in (θm - ε)..(θm + ε), G ((-η : ℂ) + (θ : ℂ) * I)
    set I4 : ℂ := ∫ θ in (θm + ε)..(2 * Real.pi - ε), G ((-η : ℂ) + (θ : ℂ) * I)
    set I5 : ℂ := ∫ θ in (2 * Real.pi - ε)..2 * Real.pi, G ((-η : ℂ) + (θ : ℂ) * I)
    set B_tip : ℝ := (R₀ ^ k)⁻¹ * Real.exp η₀ * (M * (2 / Real.sqrt (R₀ * (η / 2))))
    set B_out : ℝ := (R₀ ^ k)⁻¹ * ((1 + δ) ^ k)⁻¹ * (2 * M / Real.sqrt (R₀ * δ))
    set B_rad : ℝ := (R₀ ^ k)⁻¹ * (2 * Real.exp η₀ / N) * M *
      (Real.sqrt (Real.pi / (R₀ * ε)) + 1 / Real.sqrt (R₀ * (Real.sin α₀ / 2)))
    have hnorm_C_f0 : 0 ≤ ‖f 0‖ := norm_nonneg (f 0)
    have hC_tot_ge : C_tip + C_out + C_rad ≤ C_tot :=
      (by linarith : C_tip + C_out + C_rad ≤ ‖f 0‖ + C_tip + C_out + C_rad).trans
        (le_max_right _ _)
    clear_value I1 I2 I3 I4 I5 B_tip B_out B_rad C_tip C_out C_rad C_tot R₀ N ε η θm α₀ ε₀ η₀ u₁ G
    have hnorm5 : ‖I1 + I2 + I3 + I4 + I5‖ ≤ ‖I1‖ + ‖I2‖ + ‖I3‖ + ‖I4‖ + ‖I5‖ := by
      have h1 := norm_add_le (I1 + I2 + I3 + I4) I5
      have h2 := norm_add_le (I1 + I2 + I3) I4
      have h3 := norm_add_le (I1 + I2) I3
      have h4 := norm_add_le I1 I2
      linarith
    have htotal_raw : ‖I1‖ + ‖I2‖ + ‖I3‖ + ‖I4‖ + ‖I5‖ ≤
        4 * ε * B_tip + (2 * Real.pi - 4 * ε) * B_out + 4 * B_rad := by
      linarith
    have hsum_all :
        (2 * Real.pi)⁻¹ * (‖I1‖ + ‖I2‖ + ‖I3‖ + ‖I4‖ + ‖I5‖) ≤
          (C_tip + C_out + C_rad) / (Real.sqrt N * R₀ ^ k) := by
      calc
        (2 * Real.pi)⁻¹ * (‖I1‖ + ‖I2‖ + ‖I3‖ + ‖I4‖ + ‖I5‖)
          ≤ (2 * Real.pi)⁻¹ * (4 * ε * B_tip + (2 * Real.pi - 4 * ε) * B_out + 4 * B_rad) :=
            mul_le_mul_of_nonneg_left htotal_raw (by positivity)
        _ = (4 * ε / (2 * Real.pi)) * B_tip +
              ((2 * Real.pi - 4 * ε) / (2 * Real.pi)) * B_out +
              (4 / (2 * Real.pi)) * B_rad := by ring
        _ ≤ C_tip / (Real.sqrt N * R₀ ^ k) + C_out / (Real.sqrt N * R₀ ^ k) +
              C_rad / (Real.sqrt N * R₀ ^ k) :=
            add_le_add (add_le_add htip_simp.le hout_simp) hrad_simp
        _ = (C_tip + C_out + C_rad) / (Real.sqrt N * R₀ ^ k) := by ring
    calc
      (2 * Real.pi)⁻¹ * ‖I1 + I2 + I3 + I4 + I5‖
        ≤ (C_tip + C_out + C_rad) / (Real.sqrt N * R₀ ^ k) :=
          (mul_le_mul_of_nonneg_left hnorm5 (by positivity)).trans hsum_all
      _ ≤ C_tot / (Real.sqrt N * R₀ ^ k) :=
          div_le_div_of_nonneg_right hC_tot_ge (by positivity)

end Papers.arxiv_2509_14763
