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

public import Papers.arxiv_2509_14763.TwoSingularitiesConformal

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Global Branch-Point Square-Root Equivalence on `tsShrunkPacMan` (`arXiv:2509.14763`, Section 5)

Proves global two-sided square-root branch-point distance bounds
`c₁ ‖χ_0 - z‖^{1/2} ≤ ‖X(z) - X_+‖ ≤ C₁ ‖χ_0 - z‖^{1/2}` (and conjugate bounds at `X_-`) across
`tsShrunkPacMan b c = pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c / 2)`.
-/

public section

noncomputable section

open Complex Filter Function Metric MeasureTheory Set Topology
open scoped Interval NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Shrunk Pac-Man domain and global branch-point square-root equivalence -/

/-- Shrunk Pac-Man domain `pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c / 2)`. -/
def tsShrunkPacMan (b c : ℝ) : Set ℂ :=
  pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c / 2)

theorem tsShrunkPacMan_def (b c : ℝ) :
    tsShrunkPacMan b c = pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c / 2) := by
  rw [tsShrunkPacMan]

theorem tsShrunkPacMan_subset {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    tsShrunkPacMan b c ⊆ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
  pacManDomain_mono (half_le_self (tsPacManDelta_pos hb hc).le)

theorem isOpen_tsShrunkPacMan {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IsOpen (tsShrunkPacMan b c) :=
  isOpen_pacManDomain (tsSingulant₀_ne_zero hb.ne' hc) (tsPacManDelta b c / 2)

theorem zero_mem_tsShrunkPacMan {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (0 : ℂ) ∈ tsShrunkPacMan b c :=
  zero_mem_pacManDomain (tsSingulant₀_ne_zero hb.ne' hc) (half_pos (tsPacManDelta_pos hb hc)).le

theorem conj_mem_tsShrunkPacMan {b c : ℝ} {z : ℂ} (hz : z ∈ tsShrunkPacMan b c) :
    starRingEnd ℂ z ∈ tsShrunkPacMan b c :=
  conj_mem_pacManDomain hz

private lemma sub_arctan_le_quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    x - Real.arctan x ≤ (1 / 4) * x ^ 2 := by
  set g : ℝ → ℝ := fun t ↦ (1 / 4) * t ^ 2 - t + Real.arctan t
  have hg0 : g 0 = 0 := by simp [g]
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt g (t * (t - 1) ^ 2 / (2 * (1 + t ^ 2))) t := by
    intro t _
    have h1 := ((hasDerivAt_id' t).pow 2).const_mul (1 / 4 : ℝ)
    have h2 := (h1.sub (hasDerivAt_id' t)).add (Real.hasDerivAt_arctan t)
    have hfun :
        (((fun y : ℝ ↦ (1 / 4) * ((fun x : ℝ ↦ x) ^ 2) y) - fun x : ℝ ↦ x) + Real.arctan) = g :=
      rfl
    rw [hfun] at h2
    refine h2.congr_deriv ?_
    have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hd t ht0).deriv]
    exact div_nonneg (mul_nonneg ht0 (sq_nonneg _)) (by positivity)
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

private lemma log_one_sub_I_mul_real (y : ℝ) :
    Complex.log (1 - Complex.I * (y : ℂ)) =
      (((1 / 2) * Real.log (1 + y ^ 2) : ℝ) : ℂ) + ((-Real.arctan y : ℝ) : ℂ) * Complex.I := by
  set r : ℝ := Real.sqrt (1 + y ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  set θ : ℝ := -Real.arctan y
  have hθ_mem : θ ∈ Ioc (-Real.pi) Real.pi := by
    dsimp only [θ]
    have h1 := Real.neg_pi_div_two_lt_arctan y
    have h2 := Real.arctan_lt_pi_div_two y
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpol : (1 : ℂ) - Complex.I * (y : ℂ) =
      (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [θ]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    dsimp only [r] at hr_ne ⊢
    push_cast
    field_simp [hr_ne]
    ring
  have hnorm : ‖(1 : ℂ) - Complex.I * (y : ℂ)‖ = r := by
    have heq : (1 : ℂ) - Complex.I * (y : ℂ) = ((1 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; dsimp only [r]; congr 1; ring
  have harg : ((1 : ℂ) - Complex.I * (y : ℂ)).arg = θ := by
    rw [hpol]; exact Complex.arg_mul_cos_add_sin_mul_I hr_pos hθ_mem
  apply Complex.ext
  · rw [Complex.log_re, hnorm]; dsimp only [r]
    rw [Real.log_sqrt (by positivity)]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    ring
  · rw [Complex.log_im, harg]
    simp

private lemma tsChiLift_straight_ray {b c s : ℝ} (hb : 0 < b) (hc : 0 < c) :
    let X : ℂ := ((1 - s : ℝ) : ℂ) * tsBranchPlus b c
    let L : ℂ := Complex.log (1 - Complex.I * ((c / b * s : ℝ) : ℂ)) -
      Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))
    let τ : ℝ := c / b
    tsChiLift b c X L =
      (tsLambdaPer b c : ℂ) * ((((1 / 2) * Real.log (1 + τ ^ 2 * s ^ 2) -
          τ ^ 2 * s ^ 2 * (1 - τ ^ 2) / (2 * (1 + τ ^ 2)) : ℝ) : ℂ) +
        ((τ * s - τ ^ 3 * s ^ 2 / (1 + τ ^ 2) - Real.arctan (τ * s) : ℝ) : ℂ) * Complex.I) := by
  intro X L τ
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have h1τ_r : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
  have hrat_eq : (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
      (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2) =
      (tsLambdaPer b c : ℂ) * (Complex.I * (τ : ℂ) * (s : ℂ) -
        ((τ ^ 2 * s ^ 2 / (2 * (1 + τ ^ 2)) : ℝ) : ℂ) *
          (((1 - τ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (τ : ℂ))) := by
    have hcoeff : tsLambdaPer b c * (τ ^ 2 * s ^ 2 / (2 * (1 + τ ^ 2))) =
        b ^ 2 * s ^ 2 / (2 * c) := by
      dsimp only [τ]; rw [tsLambdaPer_def]
      have hbc : b ^ 2 + c ^ 2 ≠ 0 := by positivity
      field_simp [hb.ne', hc.ne', hbc]
    have hrhs : (tsLambdaPer b c : ℂ) * (Complex.I * (τ : ℂ) * (s : ℂ) -
        ((τ ^ 2 * s ^ 2 / (2 * (1 + τ ^ 2)) : ℝ) : ℂ) *
          (((1 - τ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (τ : ℂ))) =
        (tsLambdaPer b c : ℂ) * Complex.I * (τ : ℂ) * (s : ℂ) -
          ((b ^ 2 * s ^ 2 / (2 * c) : ℝ) : ℂ) *
            (((1 - τ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (τ : ℂ)) := by
      rw [← hcoeff]; push_cast; ring
    have hsq_X : ((c : ℂ) + X) ^ 2 = (c : ℂ) ^ 2 * (s : ℂ) ^ 2 -
        (b : ℂ) ^ 2 * (1 - (s : ℂ)) ^ 2 +
        2 * Complex.I * (b : ℂ) * (c : ℂ) * (s : ℂ) * (1 - (s : ℂ)) := by
      dsimp only [X]; rw [tsBranchPlus_def]; push_cast
      linear_combination (b : ℂ) ^ 2 * (1 - (s : ℂ)) ^ 2 * Complex.I_sq
    rw [hrhs, hsq_X]
    dsimp only [X, τ]
    rw [tsBranchPlus_def, tsLambdaPer_def]
    push_cast
    field_simp [hc_c, hb_c]
    ring
  have hL_add : L + Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ)) =
      Complex.log (1 - Complex.I * ((τ * s : ℝ) : ℂ)) := by
    dsimp only [L, τ]; ring
  rw [tsChiLift_def, hrat_eq, hL_add, log_one_sub_I_mul_real (τ * s)]
  apply Complex.ext <;>
  · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    field_simp [h1τ_r]
    ring

private lemma tsSingulant₀_tau_form {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    let τ : ℝ := c / b
    tsSingulant₀ b c =
      (tsLambdaPer b c : ℂ) * ((((1 / 2) * Real.log (1 + τ ^ 2) -
          τ ^ 2 * (1 - τ ^ 2) / (2 * (1 + τ ^ 2)) : ℝ) : ℂ) +
        ((τ / (1 + τ ^ 2) - Real.arctan τ : ℝ) : ℂ) * Complex.I) := by
  intro τ
  have h1 := tsChiLift_straight_ray (s := 1) hb hc
  dsimp only at h1
  have hX0 : ((1 - (1 : ℝ) : ℝ) : ℂ) * tsBranchPlus b c = 0 := by simp
  have hL0 : Complex.log (1 - Complex.I * ((c / b * (1 : ℝ) : ℝ) : ℂ)) -
      Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ)) = 0 := by
    rw [mul_one]
    have hrw : (1 : ℂ) - Complex.I * ((c / b : ℝ) : ℂ) =
        1 - Complex.I * (c : ℂ) / (b : ℂ) := by push_cast; ring
    rw [hrw, sub_self]
  have hchi0 : tsChiLift b c 0 0 = tsSingulant₀ b c := by
    rw [tsChiLift_def, tsSingulant₀_def, tsLambdaPer_def]
    have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    push_cast; field_simp [hc_c]; ring
  rw [hX0, hL0, hchi0, show c / b = τ from rfl] at h1
  rw [h1]
  have hd : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
  have hre_eq : (1 / 2) * Real.log (1 + τ ^ 2 * (1 : ℝ) ^ 2) -
      τ ^ 2 * (1 : ℝ) ^ 2 * (1 - τ ^ 2) / (2 * (1 + τ ^ 2)) =
      (1 / 2) * Real.log (1 + τ ^ 2) - τ ^ 2 * (1 - τ ^ 2) / (2 * (1 + τ ^ 2)) := by
    rw [one_pow, mul_one]
  have him_eq : τ * (1 : ℝ) - τ ^ 3 * (1 : ℝ) ^ 2 / (1 + τ ^ 2) - Real.arctan (τ * 1) =
      τ / (1 + τ ^ 2) - Real.arctan τ := by
    rw [one_pow, mul_one, mul_one]
    field_simp [hd]; ring
  rw [hre_eq, him_eq]

private lemma straight_ray_gR_deriv (τ u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2) * Real.log (1 + τ ^ 2 * x ^ 2) +
        τ ^ 2 * (τ ^ 2 - 1) * x ^ 2 / (2 * (1 + τ ^ 2)))
      (τ ^ 4 * u * (2 - u ^ 2 + τ ^ 2 * u ^ 2) / ((1 + τ ^ 2) * (1 + τ ^ 2 * u ^ 2))) u := by
  have hquad : HasDerivAt (fun x : ℝ ↦ 1 + τ ^ 2 * x ^ 2) (2 * τ ^ 2 * u) u := by
    have h1 := (((hasDerivAt_id' u).pow 2).const_mul (τ ^ 2)).const_add (1 : ℝ)
    exact h1.congr_deriv (by simp; ring)
  have hlog : HasDerivAt (fun x : ℝ ↦ (1 / 2) * Real.log (1 + τ ^ 2 * x ^ 2))
      ((1 / 2) * (2 * τ ^ 2 * u / (1 + τ ^ 2 * u ^ 2))) u :=
    (hquad.log (by positivity)).const_mul (1 / 2 : ℝ)
  have hp : HasDerivAt (fun x : ℝ ↦ τ ^ 2 * (τ ^ 2 - 1) * x ^ 2 / (2 * (1 + τ ^ 2)))
      (τ ^ 2 * (τ ^ 2 - 1) * (2 * u ^ (2 - 1) * 1) / (2 * (1 + τ ^ 2))) u :=
    (((hasDerivAt_id' u).pow 2).const_mul (τ ^ 2 * (τ ^ 2 - 1))).div_const (2 * (1 + τ ^ 2))
  have hsum := HasDerivAt.add hlog hp
  have hfun : (fun x : ℝ ↦ (1 / 2) * Real.log (1 + τ ^ 2 * x ^ 2)) +
      (fun x : ℝ ↦ τ ^ 2 * (τ ^ 2 - 1) * x ^ 2 / (2 * (1 + τ ^ 2))) =
      fun x : ℝ ↦ (1 / 2) * Real.log (1 + τ ^ 2 * x ^ 2) +
        τ ^ 2 * (τ ^ 2 - 1) * x ^ 2 / (2 * (1 + τ ^ 2)) := rfl
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have hd1 : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
  have hd2 : (1 : ℝ) + τ ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hd1, hd2]
  ring

private lemma straight_ray_fI_deriv (τ u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.arctan (τ * x) - τ * x + τ ^ 3 * x ^ 2 / (1 + τ ^ 2))
      (τ ^ 3 * u * (2 - u + τ ^ 2 * u * (2 * u - 1)) /
        ((1 + τ ^ 2) * (1 + τ ^ 2 * u ^ 2))) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ τ * x) (τ * 1) u := (hasDerivAt_id' u).const_mul τ
  have hat : HasDerivAt (fun x : ℝ ↦ Real.arctan (τ * x))
      (1 / (1 + (τ * u) ^ 2) * (τ * 1)) u :=
    HasDerivAt.comp (h := fun x ↦ τ * x) (h₂ := Real.arctan) u
      (Real.hasDerivAt_arctan (τ * u)) hlin
  have hp : HasDerivAt (fun x : ℝ ↦ τ ^ 3 * x ^ 2 / (1 + τ ^ 2))
      (τ ^ 3 * (2 * u ^ (2 - 1) * 1) / (1 + τ ^ 2)) u :=
    (((hasDerivAt_id' u).pow 2).const_mul (τ ^ 3)).div_const (1 + τ ^ 2)
  have hsum := (hat.sub hlin).add hp
  have hfun : ((fun x : ℝ ↦ Real.arctan (τ * x)) - (fun x : ℝ ↦ τ * x)) +
      (fun x : ℝ ↦ τ ^ 3 * x ^ 2 / (1 + τ ^ 2)) =
      fun x : ℝ ↦ Real.arctan (τ * x) - τ * x + τ ^ 3 * x ^ 2 / (1 + τ ^ 2) := rfl
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have hd1 : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
  have hd2 : (1 : ℝ) + τ ^ 2 * u ^ 2 ≠ 0 := by positivity
  have hd3 : (1 : ℝ) + (τ * u) ^ 2 = 1 + τ ^ 2 * u ^ 2 := by ring
  rw [hd3]
  field_simp [hd1, hd2]
  ring

private lemma straight_ray_fI_le_one {τ s : ℝ} (hτ_pos : 0 < τ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Real.arctan (τ * s) - τ * s + τ ^ 3 * s ^ 2 / (1 + τ ^ 2) ≤
      Real.arctan τ - τ / (1 + τ ^ 2) := by
  set fI : ℝ → ℝ := fun u ↦ Real.arctan (τ * u) - τ * u + τ ^ 3 * u ^ 2 / (1 + τ ^ 2)
  have hfI_deriv : ∀ u : ℝ, HasDerivAt fI
      (τ ^ 3 * u * (2 - u + τ ^ 2 * u * (2 * u - 1)) /
        ((1 + τ ^ 2) * (1 + τ ^ 2 * u ^ 2))) u :=
    straight_ray_fI_deriv τ
  have hfI1_eq : fI 1 = Real.arctan τ - τ / (1 + τ ^ 2) := by
    dsimp only [fI]
    have hd : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
    field_simp [hd]; ring
  rw [← hfI1_eq]
  change fI s ≤ fI 1
  rcases le_or_gt τ 3 with hτ3 | hτ3
  · have hmono : MonotoneOn fI (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun u _ ↦ (hfI_deriv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hfI_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
      rw [interior_Icc] at hu
      rw [(hfI_deriv u).deriv]
      have hnum : 0 ≤ 2 - u + τ ^ 2 * u * (2 * u - 1) := by
        rcases le_or_gt (1 / 2 : ℝ) u with hu_h | hu_h
        · have h2 : 0 ≤ τ ^ 2 * u * (2 * u - 1) :=
            mul_nonneg (mul_nonneg (sq_nonneg τ) hu.1.le) (by linarith)
          linarith [hu.2]
        · have hu_prod : u * (1 - 2 * u) ≤ 1 / 8 := by
            have hsq : 0 ≤ (4 * u - 1) ^ 2 := sq_nonneg _
            linarith [show u * (1 - 2 * u) = 1 / 8 - (4 * u - 1) ^ 2 / 8 by ring]
          have hτ_sq : τ ^ 2 ≤ 9 := by
            have hp : 0 ≤ (3 - τ) * (3 + τ) := mul_nonneg (by linarith) (by linarith)
            linarith [show τ ^ 2 = 9 - (3 - τ) * (3 + τ) by ring]
          have hu_nn : 0 ≤ u * (1 - 2 * u) := mul_nonneg hu.1.le (by linarith)
          have hmul : τ ^ 2 * (u * (1 - 2 * u)) ≤ 9 * (1 / 8) :=
            mul_le_mul hτ_sq hu_prod hu_nn (by norm_num)
          have hrew : τ ^ 2 * u * (2 * u - 1) = -(τ ^ 2 * (u * (1 - 2 * u))) := by ring
          linarith
      exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hu.1.le) hnum) (by positivity)
    exact hmono ⟨hs0.le, hs1⟩ ⟨zero_le_one, le_rfl⟩ hs1
  · rcases le_or_gt (1 / 2 : ℝ) s with hs_half | hs_half
    · have hmono : MonotoneOn fI (Icc (1 / 2) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1)
          (fun u _ ↦ (hfI_deriv u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hfI_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
        rw [interior_Icc] at hu
        rw [(hfI_deriv u).deriv]
        have h2 : 0 ≤ τ ^ 2 * u * (2 * u - 1) :=
          mul_nonneg (mul_nonneg (sq_nonneg τ) (by linarith [hu.1])) (by linarith [hu.1])
        exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith [hu.1]))
          (by linarith [hu.2])) (by positivity)
      exact hmono ⟨hs_half, hs1⟩ ⟨by norm_num, le_rfl⟩ hs1
    · rcases le_or_gt 1 (τ ^ 2 * s) with hts1 | hts1
      · have hat_le : Real.arctan (τ * s) ≤ Real.arctan τ :=
          Real.arctan_mono (mul_le_of_le_one_right hτ_pos.le hs1)
        have hrat_pos : 0 ≤ τ * (τ ^ 2 * s - 1) * (1 - s) / (1 + τ ^ 2) :=
          div_nonneg (mul_nonneg (mul_nonneg hτ_pos.le (by linarith)) (by linarith))
            (by positivity)
        have hdiff_eq : fI 1 - fI s =
            (Real.arctan τ - Real.arctan (τ * s)) +
              τ * (τ ^ 2 * s - 1) * (1 - s) / (1 + τ ^ 2) := by
          dsimp only [fI]
          have hd : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
          field_simp [hd]; ring
        linarith
      · have hat_le_self : Real.arctan (τ * s) ≤ τ * s := by
          set x := τ * s
          have hx0 : 0 ≤ x := by positivity
          have hg : MonotoneOn (fun t : ℝ ↦ t - Real.arctan t) (Ici 0) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (by fun_prop)
              (fun t _ ↦ ((hasDerivAt_id' t).sub
                (Real.hasDerivAt_arctan t)).differentiableAt.differentiableWithinAt)
              fun t ht ↦ ?_
            have hd := (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)
            have hfun : (fun u : ℝ ↦ u) - Real.arctan = fun u : ℝ ↦ u - Real.arctan u := rfl
            rw [hfun] at hd
            rw [hd.deriv]
            have h1 : 1 / (1 + t ^ 2) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith [sq_nonneg t])
            linarith
          have h0 := hg (le_rfl : (0 : ℝ) ∈ Ici 0) hx0 hx0
          simp only [sub_zero, Real.arctan_zero] at h0
          linarith
        have hfI_s_le : fI s < 1 / 3 := by
          have h1 : fI s ≤ τ ^ 3 * s ^ 2 / (1 + τ ^ 2) := by dsimp only [fI]; linarith
          have h2 : τ ^ 3 * s ^ 2 < 1 / τ := by
            rw [lt_div_iff₀ hτ_pos]
            have hpos_ts : 0 < τ ^ 2 * s := by positivity
            have hsq : (τ ^ 2 * s) * (τ ^ 2 * s) < 1 * 1 :=
              mul_self_lt_mul_self hpos_ts.le hts1
            linarith [show τ ^ 3 * s ^ 2 * τ = (τ ^ 2 * s) * (τ ^ 2 * s) by ring]
          have h3 : τ ^ 3 * s ^ 2 / (1 + τ ^ 2) < (1 / τ) / (1 + τ ^ 2) :=
            div_lt_div_of_pos_right h2 (by positivity)
          have h4 : (1 / τ) / (1 + τ ^ 2) < 1 / 3 := by
            rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            have : 0 ≤ τ * τ ^ 2 := by positivity
            linarith
          linarith
        have hat_gt : 3 / 4 < Real.arctan τ := by
          have h1 : Real.arctan 1 ≤ Real.arctan τ := Real.arctan_mono (by linarith)
          rw [Real.arctan_one] at h1
          have hpi_gt : 3 < Real.pi := Real.pi_gt_three
          linarith
        have hfrac_lt : τ / (1 + τ ^ 2) < 1 / 3 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hp : 0 < (τ - 3) * τ + 1 := add_pos (mul_pos (by linarith) hτ_pos) zero_lt_one
          linarith [show 1 + τ ^ 2 - 3 * τ = (τ - 3) * τ + 1 by ring]
        rw [hfI1_eq]
        linarith

private lemma straight_ray_neg_delta_lt {τ s Λ z_re z_im chi0_re chi0_im : ℝ}
    (hτ_pos : 0 < τ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hΛ_pos : 0 < Λ)
    (hz_re_nn : 0 ≤ z_re)
    (hsub_re : chi0_re - z_re =
      Λ * ((1 / 2) * Real.log (1 + τ ^ 2 * s ^ 2) +
        τ ^ 2 * (τ ^ 2 - 1) * s ^ 2 / (2 * (1 + τ ^ 2))))
    (hchi0_re : chi0_re =
      Λ * ((1 / 2) * Real.log (1 + τ ^ 2) +
        τ ^ 2 * (τ ^ 2 - 1) / (2 * (1 + τ ^ 2))))
    (hz_im : z_im = chi0_im +
      Λ * (Real.arctan (τ * s) - τ * s + τ ^ 3 * s ^ 2 / (1 + τ ^ 2)))
    (him0_gt : -(Real.pi / 2) * Λ < chi0_im)
    (hΔ_neg : Real.arctan (τ * s) - τ * s + τ ^ 3 * s ^ 2 / (1 + τ ^ 2) < 0) :
    z_re * z_re + z_im * z_im < chi0_re * chi0_re + chi0_im * chi0_im := by
  set ΔI : ℝ := Real.arctan (τ * s) - τ * s + τ ^ 3 * s ^ 2 / (1 + τ ^ 2)
  have hq := sub_arctan_le_quarter_sq (mul_nonneg hτ_pos.le hs0.le)
  have hΔ_ge : -(1 / 4) * τ ^ 2 * s ^ 2 + τ ^ 3 * s ^ 2 / (1 + τ ^ 2) ≤ ΔI := by
    dsimp only [ΔI]
    linarith [show (τ * s) ^ 2 = τ ^ 2 * s ^ 2 by ring]
  have hτ_big : 37 / 10 < τ := by
    by_contra hle37
    have hle37' : τ ≤ 37 / 10 := le_of_not_gt hle37
    rcases le_or_gt 1 τ with h1τ | hτ1
    · have hfrac : (1 / 4 : ℝ) * (1 + τ ^ 2) < τ := by
        have hp : 0 ≤ (τ - 3 / 10) * (37 / 10 - τ) := mul_nonneg (by linarith) (by linarith)
        linarith [show τ - (1 / 4 : ℝ) * (1 + τ ^ 2) =
          (1 / 4 : ℝ) * (τ - 3 / 10) * (37 / 10 - τ) + 11 / 400 by ring]
      have hpos_coef : 0 < -(1 / 4 : ℝ) + τ / (1 + τ ^ 2) := by
        have hlt_d : (1 / 4 : ℝ) < τ / (1 + τ ^ 2) :=
          (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
        linarith
      have hpos_Δ : 0 < -(1 / 4) * τ ^ 2 * s ^ 2 + τ ^ 3 * s ^ 2 / (1 + τ ^ 2) := by
        have hrew : -(1 / 4) * τ ^ 2 * s ^ 2 + τ ^ 3 * s ^ 2 / (1 + τ ^ 2) =
            τ ^ 2 * s ^ 2 * (-(1 / 4 : ℝ) + τ / (1 + τ ^ 2)) := by
          have hd : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
          field_simp [hd]
        rw [hrew]
        exact mul_pos (by positivity) hpos_coef
      linarith
    · set fI : ℝ → ℝ := fun u ↦ Real.arctan (τ * u) - τ * u + τ ^ 3 * u ^ 2 / (1 + τ ^ 2)
      have hfI_deriv := straight_ray_fI_deriv τ
      have hmono : StrictMonoOn fI (Icc 0 1) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
          (fun u _ ↦ (hfI_deriv u).continuousAt.continuousWithinAt) fun u hu ↦ ?_
        rw [interior_Icc] at hu
        rw [(hfI_deriv u).deriv]
        have hnum : 0 < 2 - u + τ ^ 2 * u * (2 * u - 1) := by
          have hsq : τ ^ 2 ≤ 1 := by
            have hp : 0 ≤ (1 - τ) * (1 + τ) := mul_nonneg (by linarith) (by linarith)
            linarith [show τ ^ 2 = 1 - (1 - τ) * (1 + τ) by ring]
          rcases le_or_gt (1 / 2 : ℝ) u with huh | huh
          · have : 0 ≤ τ ^ 2 * u * (2 * u - 1) :=
              mul_nonneg (mul_nonneg (sq_nonneg τ) hu.1.le) (by linarith)
            linarith [hu.2]
          · have hm : τ ^ 2 * (u * (1 - 2 * u)) ≤ 1 * (u * (1 - 2 * u)) :=
              mul_le_mul_of_nonneg_right hsq (mul_nonneg hu.1.le (by linarith))
            have h2u : 0 ≤ 2 * u ^ 2 := by positivity
            linarith [show τ ^ 2 * u * (2 * u - 1) = -(τ ^ 2 * (u * (1 - 2 * u))) by ring,
              show 1 * (u * (1 - 2 * u)) = u - 2 * u ^ 2 by ring]
        exact div_pos (mul_pos (mul_nonneg (by positivity) hu.1.le |>.lt_of_ne'
          (mul_ne_zero (by positivity) hu.1.ne')) hnum) (by positivity)
      have hf0 : fI 0 = 0 := by simp [fI]
      have hpos : 0 < ΔI := by
        change fI s > 0
        rw [← hf0]
        exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hs0.le, hs1⟩ hs0
      linarith
  have hneg_Δ_le_q : -ΔI ≤ (1 / 4) * τ ^ 2 * s ^ 2 := by
    have hp : 0 ≤ τ ^ 3 * s ^ 2 / (1 + τ ^ 2) := by positivity
    dsimp only [ΔI] at hq ⊢
    linarith [show (τ * s) ^ 2 = τ ^ 2 * s ^ 2 by ring]
  have hneg_Δ_le_τ : -ΔI ≤ τ := by
    have hat_nn : 0 ≤ Real.arctan (τ * s) := Real.arctan_nonneg.mpr (by positivity)
    have hpos_t : 0 ≤ τ ^ 3 * s ^ 2 / (1 + τ ^ 2) := by positivity
    have hts : τ * s ≤ τ := mul_le_of_le_one_right hτ_pos.le hs1
    dsimp only [ΔI]; linarith
  have him0_abs : -chi0_im < 2 * Λ := by
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hm := mul_lt_mul_of_pos_right (show Real.pi / 2 < 2 by linarith) hΛ_pos
    linarith
  have him_diff : z_im * z_im - chi0_im * chi0_im ≤
      Λ ^ 2 * (1 + τ / 4) * τ ^ 2 * s ^ 2 := by
    have hz_im' : z_im = chi0_im + Λ * ΔI := hz_im
    rw [hz_im']
    have hexp : (chi0_im + Λ * ΔI) * (chi0_im + Λ * ΔI) - chi0_im * chi0_im =
        2 * (-chi0_im) * Λ * (-ΔI) + Λ ^ 2 * (-ΔI) * (-ΔI) := by ring
    rw [hexp]
    have ht1 : 2 * (-chi0_im) * Λ * (-ΔI) ≤
        2 * (2 * Λ) * Λ * ((1 / 4) * τ ^ 2 * s ^ 2) := by
      have h1 : 2 * (-chi0_im) * Λ ≤ 2 * (2 * Λ) * Λ :=
        mul_le_mul_of_nonneg_right (by linarith) hΛ_pos.le
      exact mul_le_mul h1 hneg_Δ_le_q (by linarith) (by positivity)
    have ht2 : Λ ^ 2 * (-ΔI) * (-ΔI) ≤ Λ ^ 2 * τ * ((1 / 4) * τ ^ 2 * s ^ 2) := by
      have h1 : Λ ^ 2 * (-ΔI) ≤ Λ ^ 2 * τ :=
        mul_le_mul_of_nonneg_left hneg_Δ_le_τ (sq_nonneg Λ)
      exact mul_le_mul h1 hneg_Δ_le_q (by linarith) (by positivity)
    linarith [show 2 * (2 * Λ) * Λ * ((1 / 4) * τ ^ 2 * s ^ 2) +
        Λ ^ 2 * τ * ((1 / 4) * τ ^ 2 * s ^ 2) =
        Λ ^ 2 * (1 + τ / 4) * τ ^ 2 * s ^ 2 by ring]
  have hτ_coef : (3 / 8 : ℝ) ≤ (τ ^ 2 - 1) / (2 * (1 + τ ^ 2)) := by
    rw [le_div_iff₀ (by positivity)]
    have hp : 0 < (τ - 3) * (τ + 3) + 2 :=
      add_pos (mul_pos (by linarith) (by linarith)) two_pos
    linarith [show τ ^ 2 - 1 - (3 / 8) * (2 * (1 + τ ^ 2)) =
      (1 / 4) * ((τ - 3) * (τ + 3) + 2) by ring]
  have hgR_s_ge : (3 / 8) * τ ^ 2 * s ^ 2 ≤
      (1 / 2) * Real.log (1 + τ ^ 2 * s ^ 2) +
        τ ^ 2 * (τ ^ 2 - 1) * s ^ 2 / (2 * (1 + τ ^ 2)) := by
    have hlog_nn : 0 ≤ (1 / 2) * Real.log (1 + τ ^ 2 * s ^ 2) :=
      mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith [show 0 ≤ τ ^ 2 * s ^ 2 by positivity]))
    have hm := mul_le_mul_of_nonneg_left hτ_coef (by positivity : 0 ≤ τ ^ 2 * s ^ 2)
    linarith [show τ ^ 2 * s ^ 2 * ((τ ^ 2 - 1) / (2 * (1 + τ ^ 2))) =
        τ ^ 2 * (τ ^ 2 - 1) * s ^ 2 / (2 * (1 + τ ^ 2)) by ring,
      show (3 / 8) * τ ^ 2 * s ^ 2 = τ ^ 2 * s ^ 2 * (3 / 8) by ring]
  have hgR_1_ge : (3 / 8) * τ ^ 2 ≤
      (1 / 2) * Real.log (1 + τ ^ 2) +
        τ ^ 2 * (τ ^ 2 - 1) / (2 * (1 + τ ^ 2)) := by
    have hlog_nn : 0 ≤ (1 / 2) * Real.log (1 + τ ^ 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [sq_nonneg τ]))
    have hm := mul_le_mul_of_nonneg_left hτ_coef (sq_nonneg τ)
    linarith [show τ ^ 2 * ((τ ^ 2 - 1) / (2 * (1 + τ ^ 2))) =
        τ ^ 2 * (τ ^ 2 - 1) / (2 * (1 + τ ^ 2)) by ring,
      show (3 / 8) * τ ^ 2 = τ ^ 2 * (3 / 8) by ring]
  have hre_diff : Λ ^ 2 * (9 / 64) * τ ^ 4 * s ^ 2 ≤
      chi0_re * chi0_re - z_re * z_re := by
    have hsum_ge : Λ * ((3 / 8) * τ ^ 2) ≤ chi0_re + z_re := by
      have : Λ * ((3 / 8) * τ ^ 2) ≤ chi0_re := by
        rw [hchi0_re]; exact mul_le_mul_of_nonneg_left hgR_1_ge hΛ_pos.le
      linarith [hz_re_nn]
    have hsub_ge : Λ * ((3 / 8) * τ ^ 2 * s ^ 2) ≤ chi0_re - z_re := by
      rw [hsub_re]; exact mul_le_mul_of_nonneg_left hgR_s_ge hΛ_pos.le
    have hsum_nn : 0 ≤ chi0_re + z_re := by
      have : 0 ≤ Λ * ((3 / 8) * τ ^ 2) := by positivity
      linarith
    have hprod := mul_le_mul hsum_ge hsub_ge (by positivity) hsum_nn
    linarith [show (Λ * ((3 / 8) * τ ^ 2)) * (Λ * ((3 / 8) * τ ^ 2 * s ^ 2)) =
        Λ ^ 2 * (9 / 64) * τ ^ 4 * s ^ 2 by ring,
      show (chi0_re + z_re) * (chi0_re - z_re) =
        chi0_re * chi0_re - z_re * z_re by ring]
  have hstrict : Λ ^ 2 * (1 + τ / 4) * τ ^ 2 * s ^ 2 < Λ ^ 2 * (9 / 64) * τ ^ 4 * s ^ 2 := by
    have hpoly : 1 + τ / 4 < (9 / 64) * τ ^ 2 := by
      have hp : 0 < (10 * τ - 37) * ((9 / 640) * τ + 173 / 6400) :=
        mul_pos (by linarith) (by positivity)
      linarith [show (9 / 64) * τ ^ 2 - (1 + τ / 4) =
        (10 * τ - 37) * ((9 / 640) * τ + 173 / 6400) + 1 / 6400 by ring]
    have hpos : 0 < Λ ^ 2 * τ ^ 2 * s ^ 2 := by positivity
    have hm := mul_lt_mul_of_pos_left hpoly hpos
    linarith [show Λ ^ 2 * τ ^ 2 * s ^ 2 * (1 + τ / 4) =
        Λ ^ 2 * (1 + τ / 4) * τ ^ 2 * s ^ 2 by ring,
      show Λ ^ 2 * τ ^ 2 * s ^ 2 * ((9 / 64) * τ ^ 2) =
        Λ ^ 2 * (9 / 64) * τ ^ 4 * s ^ 2 by ring]
  linarith

private lemma straight_ray_norm_lt_chi0 {b c s : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let X : ℂ := ((1 - s : ℝ) : ℂ) * tsBranchPlus b c
    let L : ℂ := Complex.log (1 - Complex.I * ((c / b * s : ℝ) : ℂ)) -
      Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))
    ‖tsSingulant₀ b c - tsChiLift b c X L‖ < ‖tsSingulant₀ b c‖ := by
  intro X L
  set τ : ℝ := c / b
  have hτ_pos : 0 < τ := div_pos hc hb
  set Λ : ℝ := tsLambdaPer b c
  have hΛ_pos : 0 < Λ := by dsimp only [Λ]; rw [tsLambdaPer_def]; positivity
  set z : ℂ := tsSingulant₀ b c - tsChiLift b c X L
  have hchi1_eq : tsChiLift b c X L =
      (Λ : ℂ) * ((((1 / 2) * Real.log (1 + τ ^ 2 * s ^ 2) -
          τ ^ 2 * s ^ 2 * (1 - τ ^ 2) / (2 * (1 + τ ^ 2)) : ℝ) : ℂ) +
        ((τ * s - τ ^ 3 * s ^ 2 / (1 + τ ^ 2) - Real.arctan (τ * s) : ℝ) : ℂ) * Complex.I) :=
    tsChiLift_straight_ray hb hc
  have hchi0_eq : tsSingulant₀ b c =
      (Λ : ℂ) * ((((1 / 2) * Real.log (1 + τ ^ 2) -
          τ ^ 2 * (1 - τ ^ 2) / (2 * (1 + τ ^ 2)) : ℝ) : ℂ) +
        ((τ / (1 + τ ^ 2) - Real.arctan τ : ℝ) : ℂ) * Complex.I) :=
    tsSingulant₀_tau_form hb hc
  suffices hsq : ‖z‖ ^ 2 < ‖tsSingulant₀ b c‖ ^ 2 by
    nlinarith [norm_nonneg z, norm_nonneg (tsSingulant₀ b c)]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have hz_re : z.re = (tsSingulant₀ b c).re -
      Λ * ((1 / 2) * Real.log (1 + τ ^ 2 * s ^ 2) +
        τ ^ 2 * (τ ^ 2 - 1) * s ^ 2 / (2 * (1 + τ ^ 2))) := by
    dsimp only [z]
    rw [Complex.sub_re, hchi1_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero]
    ring
  set ΔI : ℝ := Real.arctan (τ * s) - τ * s + τ ^ 3 * s ^ 2 / (1 + τ ^ 2)
  have hz_im : z.im = (tsSingulant₀ b c).im + Λ * ΔI := by
    dsimp only [z, ΔI]
    rw [Complex.sub_im, hchi1_eq]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    ring
  set gR : ℝ → ℝ := fun u ↦ (1 / 2) * Real.log (1 + τ ^ 2 * u ^ 2) +
    τ ^ 2 * (τ ^ 2 - 1) * u ^ 2 / (2 * (1 + τ ^ 2))
  have hgR_deriv : ∀ u : ℝ, HasDerivAt gR
      (τ ^ 4 * u * (2 - u ^ 2 + τ ^ 2 * u ^ 2) / ((1 + τ ^ 2) * (1 + τ ^ 2 * u ^ 2))) u :=
    straight_ray_gR_deriv τ
  have hgR_strict : StrictMonoOn gR (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun u _ ↦ (hgR_deriv u).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hgR_deriv u).deriv]
    have hu2 : 0 < 2 - u ^ 2 + τ ^ 2 * u ^ 2 := by
      have : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
      have : 0 ≤ τ ^ 2 * u ^ 2 := by positivity
      linarith
    exact div_pos (mul_pos (mul_pos (by positivity) hu.1) hu2) (by positivity)
  have hgR_0 : gR 0 = 0 := by simp [gR]
  have hgR_1 : Λ * gR 1 = (tsSingulant₀ b c).re := by
    rw [hchi0_eq]
    simp only [gR, one_pow, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im, mul_zero]
    ring
  have hgR_pos : 0 < gR s := by
    rw [← hgR_0]
    exact hgR_strict ⟨le_rfl, zero_le_one⟩ ⟨hs0.le, hs1⟩ hs0
  have hgR_le : gR s ≤ gR 1 :=
    hgR_strict.monotoneOn ⟨hs0.le, hs1⟩ ⟨zero_le_one, le_rfl⟩ hs1
  have hz_re_nonneg : 0 ≤ z.re := by
    rw [hz_re, show (1 / 2) * Real.log (1 + τ ^ 2 * s ^ 2) +
      τ ^ 2 * (τ ^ 2 - 1) * s ^ 2 / (2 * (1 + τ ^ 2)) = gR s from rfl, ← hgR_1]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hgR_le hΛ_pos.le)
  have hz_re_lt : z.re < (tsSingulant₀ b c).re := by
    rw [hz_re, show (1 / 2) * Real.log (1 + τ ^ 2 * s ^ 2) +
      τ ^ 2 * (τ ^ 2 - 1) * s ^ 2 / (2 * (1 + τ ^ 2)) = gR s from rfl]
    linarith [mul_pos hΛ_pos hgR_pos]
  have hre_sq_lt : z.re * z.re < (tsSingulant₀ b c).re * (tsSingulant₀ b c).re :=
    mul_self_lt_mul_self hz_re_nonneg hz_re_lt
  obtain ⟨him0_gt, _⟩ := tsSingulant₀_im_bounds hb hc
  rw [← tsLambdaPer_def] at him0_gt
  by_cases hΔ_nonneg : 0 ≤ ΔI
  · have h_im_eq : -(tsSingulant₀ b c).im = Λ * (Real.arctan τ - τ / (1 + τ ^ 2)) := by
      rw [hchi0_eq]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, add_zero, mul_one]
      ring
    have hfI_le := straight_ray_fI_le_one hτ_pos hs0 hs1
    have hz_im_nonpos : z.im ≤ 0 := by
      rw [hz_im]
      have hm := mul_le_mul_of_nonneg_left hfI_le hΛ_pos.le
      dsimp only [ΔI]
      linarith [h_im_eq]
    have hz_im_ge : (tsSingulant₀ b c).im ≤ z.im := by
      rw [hz_im]; linarith [mul_nonneg hΛ_pos.le hΔ_nonneg]
    have him_sq_le : z.im * z.im ≤ (tsSingulant₀ b c).im * (tsSingulant₀ b c).im := by
      set yi := z.im
      set y0 := (tsSingulant₀ b c).im
      have h1 : -yi ≤ -y0 := by linarith
      have h2 := mul_self_le_mul_self (by linarith) h1
      linarith [show (-yi) * (-yi) = yi * yi by ring, show (-y0) * (-y0) = y0 * y0 by ring]
    exact add_lt_add_of_lt_of_le hre_sq_lt him_sq_le
  · have hsub_re : (tsSingulant₀ b c).re - z.re =
        Λ * ((1 / 2) * Real.log (1 + τ ^ 2 * s ^ 2) +
          τ ^ 2 * (τ ^ 2 - 1) * s ^ 2 / (2 * (1 + τ ^ 2))) := by linarith [hz_re]
    have hchi0_re : (tsSingulant₀ b c).re =
        Λ * ((1 / 2) * Real.log (1 + τ ^ 2) +
          τ ^ 2 * (τ ^ 2 - 1) / (2 * (1 + τ ^ 2))) := by
      rw [← hgR_1]; dsimp only [gR]; rw [one_pow, mul_one, mul_one]
    exact straight_ray_neg_delta_lt hτ_pos hs0 hs1 hΛ_pos hz_re_nonneg hsub_re hchi0_re
      hz_im him0_gt (lt_of_not_ge hΔ_nonneg)

/-- Along the straight segment `X_t = t * X_+` (`t ∈ [0, 1)`), the forward singulant point
`z_t = χ_0 - χ_1(t * X_+)` lies in `Metric.ball 0 ‖χ_0‖ ⊆ tsShrunkPacMan b c` and satisfies
`tsInvSingulant b c z_t = t * X_+`. -/
private lemma tsInvSingulant_along_straight_ray {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ t ∈ Ico (0 : ℝ) 1,
      let L_t : ℂ := Complex.log (1 - Complex.I * ((c / b * (1 - t) : ℝ) : ℂ)) -
        Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))
      let z_t : ℂ := tsSingulant₀ b c - tsChiLift b c ((t : ℂ) * tsBranchPlus b c) L_t
      z_t ∈ tsShrunkPacMan b c ∧ tsInvSingulant b c z_t = (t : ℂ) * tsBranchPlus b c := by
  set σ : ℝ → ℂ := fun t ↦ (t : ℂ) * tsBranchPlus b c
  set Lc : ℝ → ℂ := fun t ↦
    Complex.log (1 - Complex.I * ((c / b * (1 - t) : ℝ) : ℂ)) -
      Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))
  set zc : ℝ → ℂ := fun t ↦ tsSingulant₀ b c - tsChiLift b c (σ t) (Lc t)
  have hz_in_ball : ∀ t ∈ Ico (0 : ℝ) 1, ‖zc t‖ < ‖tsSingulant₀ b c‖ := by
    intro t ht
    have hs0 : 0 < 1 - t := sub_pos.mpr ht.2
    have hs1 : 1 - t ≤ 1 := by linarith [ht.1]
    have h := straight_ray_norm_lt_chi0 hb hc hs0 hs1
    have hσ : ((1 - (1 - t) : ℝ) : ℂ) * tsBranchPlus b c = σ t := by
      dsimp only [σ]; push_cast; ring
    simpa [zc, Lc, hσ] using h
  have hz_mem : ∀ t ∈ Ico (0 : ℝ) 1, zc t ∈ tsShrunkPacMan b c := fun t ht ↦
    ball_subset_pacManDomain (tsSingulant₀ b c) (half_pos (tsPacManDelta_pos hb hc)).le
      (mem_ball_zero_iff.mpr (hz_in_ball t ht))
  have hLc_cont : Continuous Lc := by
    dsimp only [Lc]
    refine Continuous.sub ?_ continuous_const
    rw [continuous_iff_continuousAt]
    intro t
    have hslit : (1 : ℂ) - Complex.I * ((c / b * (1 - t) : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      have heq : (1 : ℂ) - Complex.I * ((c / b * (1 - t) : ℝ) : ℂ) =
          ((1 : ℝ) : ℂ) + ((-(c / b * (1 - t)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq]; simp
    have hinner : Continuous fun u : ℝ ↦ (1 : ℂ) - Complex.I * ((c / b * (1 - u) : ℝ) : ℂ) := by
      fun_prop
    exact ContinuousAt.comp
      (f := fun u : ℝ ↦ (1 : ℂ) - Complex.I * ((c / b * (1 - u) : ℝ) : ℂ))
      (g := Complex.log) (Complex.hasDerivAt_log hslit).continuousAt hinner.continuousAt
  have hzc_cont : Continuous zc := by
    dsimp only [zc]
    refine continuous_const.sub ?_
    have hrew : (fun t ↦ tsChiLift b c (σ t) (Lc t)) = fun t ↦
        (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + σ t) ^ 2 -
          (b : ℂ) ^ 2 * ((c : ℂ) + 2 * σ t)) / (2 * (c : ℂ) ^ 2) +
          (tsLambdaPer b c : ℂ) * (Lc t + Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))) := by
      ext t; exact tsChiLift_def _ _ _ _
    rw [hrew]
    have hσ_cont : Continuous σ := by dsimp only [σ]; fun_prop
    exact (((continuous_const.add (continuous_const.mul ((continuous_const.add hσ_cont).pow 2))).sub
      (continuous_const.mul (continuous_const.add (continuous_const.mul hσ_cont)))).div_const _).add
      (continuous_const.mul (hLc_cont.add continuous_const))
  have hDc_inv : ∀ t : ℝ, tsD b c (σ t) = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp (Lc t) := by
    intro t
    have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have h1_ne : (1 : ℂ) - Complex.I * ((c / b * (1 - t) : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      have heq : (1 : ℂ) - Complex.I * ((c / b * (1 - t) : ℝ) : ℂ) =
          ((1 : ℝ) : ℂ) + ((-(c / b * (1 - t)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq] at hre; simp at hre
    have h2_ne : (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ) ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      have heq : (1 : ℂ) - Complex.I * (c : ℂ) / (b : ℂ) =
          ((1 : ℝ) : ℂ) + (-(c / b) : ℝ) * Complex.I := by push_cast; ring
      rw [heq] at hre; simp at hre
    dsimp only [Lc, σ]
    rw [Complex.exp_sub, Complex.exp_log h1_ne, Complex.exp_log h2_ne, tsD_def, tsBranchPlus_def,
      mul_div_assoc', eq_div_iff h2_ne]
    push_cast
    field_simp [hb_c]
    linear_combination -((b : ℂ) * (c : ℂ) ^ 2 * (t : ℂ)) * Complex.I_sq
  -- Connectedness clopen bootstrap on `Ico 0 1`
  suffices h_eq : ∀ t ∈ Ico (0 : ℝ) 1, tsInvSingulant b c (zc t) = σ t from
    fun t ht ↦ ⟨hz_mem t ht, h_eq t ht⟩
  intro t_goal ht_goal
  by_contra hne_goal
  set Bad : Set ℝ := {t ∈ Icc (0 : ℝ) t_goal | tsInvSingulant b c (zc t) ≠ σ t}
  have hBad_ne : Bad.Nonempty := ⟨t_goal, ⟨ht_goal.1, le_rfl⟩, hne_goal⟩
  have hBad_bdd : BddBelow Bad := ⟨0, fun t ht ↦ ht.1.1⟩
  set t₀ : ℝ := sInf Bad
  have ht₀_ge0 : 0 ≤ t₀ := le_csInf hBad_ne fun t ht ↦ ht.1.1
  have ht₀_le : t₀ ≤ t_goal := csInf_le hBad_bdd ⟨⟨ht_goal.1, le_rfl⟩, hne_goal⟩
  have ht₀_mem_Ico : t₀ ∈ Ico (0 : ℝ) 1 := ⟨ht₀_ge0, ht₀_le.trans_lt ht_goal.2⟩
  have hzc_t0 : zc t₀ ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
    tsShrunkPacMan_subset hb hc (hz_mem t₀ ht₀_mem_Ico)
  have hX_cont_t0 : ContinuousAt (fun t ↦ tsInvSingulant b c (zc t)) t₀ :=
    ContinuousAt.comp (g := tsInvSingulant b c)
      (analyticAt_and_hasDerivAt_tsInvSingulant hb hc hzc_t0).1.continuousAt hzc_cont.continuousAt
  -- By continuity from the left (or `t₀ = 0`), `tsInvSingulant b c (zc t₀) = σ t₀`
  have ht₀_eq : tsInvSingulant b c (zc t₀) = σ t₀ := by
    rcases eq_or_lt_of_le ht₀_ge0 with ht0_z | ht₀_pos
    · rw [← ht0_z]
      have hz0 : zc 0 = 0 := by
        dsimp only [zc, σ, Lc]
        simp only [Complex.ofReal_zero, zero_mul, sub_zero, mul_one]
        have h1 : Complex.log (1 - Complex.I * ((c / b : ℝ) : ℂ)) -
            Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ)) = 0 := by
          have hrw : (1 : ℂ) - Complex.I * ((c / b : ℝ) : ℂ) =
              1 - Complex.I * (c : ℂ) / (b : ℂ) := by push_cast; ring
          rw [hrw, sub_self]
        rw [h1, tsChiLift_def, tsSingulant₀_def, tsLambdaPer_def]
        push_cast; ring
      rw [hz0, tsInvSingulant_zero hb hc]
      simp [σ]
    · have hleft : ∀ᶠ t in 𝓝[<] t₀, tsInvSingulant b c (zc t) = σ t := by
        filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht
        by_contra hne
        have hmem : t ∈ Bad := ⟨⟨ht.1.le, ht.2.le.trans ht₀_le⟩, hne⟩
        exact not_lt_of_ge (csInf_le hBad_bdd hmem) ht.2
      have hlim1 : Tendsto (fun t ↦ tsInvSingulant b c (zc t)) (𝓝[<] t₀)
          (𝓝 (tsInvSingulant b c (zc t₀))) := hX_cont_t0.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto σ (𝓝[<] t₀) (𝓝 (σ t₀)) :=
        ((by dsimp only [σ]; fun_prop : Continuous σ).continuousAt).mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (hlim1.congr' hleft) hlim2
  -- Local injectivity of the `k = 0` forward singulant around `X₀ = σ t₀`
  set X₀ : ℂ := σ t₀
  have hS0_ne : tsS b c X₀ ≠ 0 := by
    rw [tsS_eq_mul_branches]
    refine mul_ne_zero ?_ ?_
    · have hsub : X₀ - tsBranchPlus b c = ((t₀ - 1 : ℝ) : ℂ) * tsBranchPlus b c := by
        dsimp only [X₀, σ]; push_cast; ring
      rw [hsub]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [ht₀_mem_Ico.2])) ?_
      rw [tsBranchPlus_def]
      intro h0
      have him := congr_arg Complex.im h0
      simp at him; linarith
    · intro h0
      have him := congr_arg Complex.im h0
      dsimp only [X₀, σ] at him
      rw [tsBranchPlus_def, tsBranchMinus_def] at him
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.neg_im, Complex.I_re, Complex.I_im, zero_mul,
        add_zero, sub_eq_add_neg, Complex.zero_im] at him
      nlinarith [ht₀_mem_Ico.1]
  have hD0_ne : tsD b c X₀ ≠ 0 := by
    rw [hDc_inv t₀]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  -- Local analytic forward map `F(X) = zc t₀ - (P(X) - P(X₀) + Λ_per * log(D(X) / D(X₀)))`
  set P_poly : ℂ → ℂ := fun X ↦
    (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + X) ^ 2 -
      (b : ℂ) ^ 2 * ((c : ℂ) + 2 * X)) / (2 * (c : ℂ) ^ 2)
  set F_loc : ℂ → ℂ := fun X ↦
    zc t₀ - (P_poly X - P_poly X₀ +
      (tsLambdaPer b c : ℂ) * Complex.log (tsD b c X / tsD b c X₀))
  have hF_an : AnalyticAt ℂ F_loc X₀ := by
    have hP_an : AnalyticAt ℂ P_poly X₀ :=
      (((analyticAt_const.add
        (analyticAt_const.mul ((analyticAt_const.add analyticAt_id).pow 2))).sub
        (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id)))).mul
        analyticAt_const)
    set U_slit : Set ℂ := {X : ℂ | tsD b c X / tsD b c X₀ ∈ Complex.slitPlane}
    have hU_open : IsOpen U_slit := by
      refine Complex.isOpen_slitPlane.preimage ?_
      have hD_eq : tsD b c = fun X ↦ (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X) := by
        ext X; exact tsD_def _ _ _
      rw [hD_eq]; fun_prop
    have hX0_U : X₀ ∈ U_slit := by
      change tsD b c X₀ / tsD b c X₀ ∈ Complex.slitPlane
      rw [div_self hD0_ne]; exact Complex.one_mem_slitPlane
    have hlog_diff : DifferentiableOn ℂ (fun X ↦ Complex.log (tsD b c X / tsD b c X₀)) U_slit := by
      intro X hX
      have hd_D : DifferentiableAt ℂ (fun w ↦ tsD b c w / tsD b c X₀) X := by
        have hD_eq : tsD b c = fun w ↦ (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + w) := by
          ext w; exact tsD_def _ _ _
        rw [hD_eq]; fun_prop
      exact ((Complex.differentiableAt_log hX).comp X hd_D).differentiableWithinAt
    exact analyticAt_const.sub ((hP_an.sub analyticAt_const).add
      (analyticAt_const.mul (hlog_diff.analyticAt (hU_open.mem_nhds hX0_U))))
  have hF_deriv_ne : deriv F_loc X₀ ≠ 0 := by
    have hd_P : HasDerivAt P_poly
        ((2 * (c : ℂ) * ((c : ℂ) + X₀) - 2 * (b : ℂ) ^ 2) / (2 * (c : ℂ) ^ 2)) X₀ := by
      have h1 : HasDerivAt (fun X : ℂ ↦ (c : ℂ) + X) (0 + 1) X₀ :=
        (hasDerivAt_const X₀ (c : ℂ)).add (hasDerivAt_id X₀)
      have h2 : HasDerivAt (fun X : ℂ ↦ (c : ℂ) + 2 * X) (0 + 2 * 1) X₀ :=
        (hasDerivAt_const X₀ (c : ℂ)).add ((hasDerivAt_id X₀).const_mul 2)
      have hn := ((hasDerivAt_const X₀ (2 * Complex.I * (b : ℂ) ^ 3)).add
        ((h1.pow 2).const_mul (c : ℂ))).sub (h2.const_mul ((b : ℂ) ^ 2))
      exact (hn.div_const (2 * (c : ℂ) ^ 2)).congr_deriv (by ring)
    have hd_D : HasDerivAt (fun X ↦ tsD b c X / tsD b c X₀) ((c : ℂ) / tsD b c X₀) X₀ := by
      have hfun : (fun X ↦ tsD b c X / tsD b c X₀) =
          fun X ↦ ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X)) / tsD b c X₀ := by
        ext X; rw [tsD_def]
      rw [hfun]
      exact (((hasDerivAt_const X₀ ((b : ℂ) ^ 2)).add
        (((hasDerivAt_const X₀ (c : ℂ)).add (hasDerivAt_id' X₀)).const_mul (c : ℂ))).div_const
        (tsD b c X₀)).congr_deriv (by ring)
    have hslit0 : tsD b c X₀ / tsD b c X₀ ∈ Complex.slitPlane := by
      rw [div_self hD0_ne]; exact Complex.one_mem_slitPlane
    have hd_log := (Complex.hasDerivAt_log hslit0).comp X₀ hd_D
    have hd_F : HasDerivAt F_loc (-tsS b c X₀ / tsD b c X₀) X₀ := by
      refine ((hasDerivAt_const X₀ (zc t₀)).sub
        ((hd_P.sub_const (P_poly X₀)).add (hd_log.const_mul (tsLambdaPer b c : ℂ)))).congr_deriv ?_
      have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hD0_exp := hD0_ne; rw [tsD_def] at hD0_exp
      rw [tsLambdaPer_def, tsS_def, tsD_def]
      push_cast; field_simp [hc_c, hD0_exp]; ring
    rw [hd_F.deriv]
    exact div_ne_zero (neg_ne_zero.mpr hS0_ne) hD0_ne
  let g_inv := hF_an.hasStrictDerivAt.localInverse F_loc (deriv F_loc X₀) X₀ hF_deriv_ne
  have hg_left : ∀ᶠ X in 𝓝 X₀, g_inv (F_loc X) = X :=
    HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hF_deriv_ne)
  -- Both `tsInvSingulant b c (zc t)` and `σ t` satisfy `F_loc(·) = zc t` for `t` near `t₀`
  have hL_X_cont : ContinuousAt (fun t ↦ tsLogLift b c (zc t)) t₀ :=
    ContinuousAt.comp (g := tsLogLift b c)
      (continuousAt_tsInvSingulant_and_logLift hb hc hzc_t0).2 hzc_cont.continuousAt
  obtain ⟨_, hDX0_inv, hchiX0_inv⟩ := tsInvSingulant_invariants hb hc hzc_t0
  rw [ht₀_eq] at hDX0_inv hchiX0_inv
  have hev_both : ∀ᶠ t in 𝓝 t₀, tsInvSingulant b c (zc t) = σ t := by
    have hσ_cont : Continuous σ := by dsimp only [σ]; fun_prop
    have h1 : ∀ᶠ t in 𝓝 t₀, g_inv (F_loc (tsInvSingulant b c (zc t))) =
        tsInvSingulant b c (zc t) := by
      have hc0 : ContinuousAt (fun t ↦ tsInvSingulant b c (zc t)) t₀ := hX_cont_t0
      rw [ContinuousAt, ht₀_eq] at hc0
      exact hc0.eventually hg_left
    have h2 : ∀ᶠ t in 𝓝 t₀, g_inv (F_loc (σ t)) = σ t :=
      hσ_cont.continuousAt.eventually hg_left
    have h3 : ∀ᶠ t in 𝓝 t₀, zc t ∈ pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
      hzc_cont.continuousAt.eventually
        ((isOpen_pacManDomain (tsSingulant₀_ne_zero hb.ne' hc) (tsPacManDelta b c)).mem_nhds hzc_t0)
    have h4 : ∀ᶠ t in 𝓝 t₀, ‖tsLogLift b c (zc t) - tsLogLift b c (zc t₀)‖ < 1 := by
      have hc_n : ContinuousAt
          (fun t ↦ ‖tsLogLift b c (zc t) - tsLogLift b c (zc t₀)‖) t₀ :=
        continuous_norm.continuousAt.comp (hL_X_cont.sub continuousAt_const)
      have hv0 : ‖tsLogLift b c (zc t₀) - tsLogLift b c (zc t₀)‖ = 0 := by simp
      rw [ContinuousAt, hv0] at hc_n
      exact hc_n.eventually (gt_mem_nhds zero_lt_one)
    have h5 : ∀ᶠ t in 𝓝 t₀, ‖Lc t - Lc t₀‖ < 1 := by
      have hc_n : ContinuousAt (fun t ↦ ‖Lc t - Lc t₀‖) t₀ :=
        continuous_norm.continuousAt.comp (hLc_cont.continuousAt.sub continuousAt_const)
      have hv0 : ‖Lc t₀ - Lc t₀‖ = 0 := by simp
      rw [ContinuousAt, hv0] at hc_n
      exact hc_n.eventually (gt_mem_nhds zero_lt_one)
    have h6 : ∀ᶠ t in 𝓝 t₀, ‖tsD b c (tsInvSingulant b c (zc t)) / tsD b c X₀ - 1‖ < 1 / 2 := by
      have hcD : ContinuousAt (fun t ↦ tsD b c (tsInvSingulant b c (zc t))) t₀ := by
        have hD_eq : tsD b c = fun X ↦ (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X) := by
          ext X; exact tsD_def _ _ _
        rw [hD_eq]
        exact continuousAt_const.add (continuousAt_const.mul (continuousAt_const.add hX_cont_t0))
      have hc_n : ContinuousAt
          (fun t ↦ ‖tsD b c (tsInvSingulant b c (zc t)) / tsD b c X₀ - 1‖) t₀ :=
        continuous_norm.continuousAt.comp ((hcD.div_const (tsD b c X₀)).sub continuousAt_const)
      have hv0 : ‖tsD b c (tsInvSingulant b c (zc t₀)) / tsD b c X₀ - 1‖ = 0 := by
        rw [ht₀_eq, div_self hD0_ne, sub_self, norm_zero]
      rw [ContinuousAt, hv0] at hc_n
      exact hc_n.eventually (gt_mem_nhds (by norm_num))
    have h7 : ∀ᶠ t in 𝓝 t₀, ‖tsD b c (σ t) / tsD b c X₀ - 1‖ < 1 / 2 := by
      have hcD : ContinuousAt (fun t ↦ tsD b c (σ t)) t₀ := by
        have hD_eq : tsD b c = fun X ↦ (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + X) := by
          ext X; exact tsD_def _ _ _
        rw [hD_eq]
        exact continuousAt_const.add (continuousAt_const.mul
          (continuousAt_const.add hσ_cont.continuousAt))
      have hc_n : ContinuousAt (fun t ↦ ‖tsD b c (σ t) / tsD b c X₀ - 1‖) t₀ :=
        continuous_norm.continuousAt.comp ((hcD.div_const (tsD b c X₀)).sub continuousAt_const)
      have hv0 : ‖tsD b c (σ t₀) / tsD b c X₀ - 1‖ = 0 := by
        dsimp only [X₀]; rw [div_self hD0_ne, sub_self, norm_zero]
      rw [ContinuousAt, hv0] at hc_n
      exact hc_n.eventually (gt_mem_nhds (by norm_num))
    -- Helper proving `F_loc Y = zc t` from `(Y, L_Y)` invariant + proximity
    have hF_eval : ∀ (Y L_Y L_0 : ℂ) (t : ℝ),
        tsD b c Y = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp L_Y →
        tsD b c X₀ = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * Complex.exp L_0 →
        tsChiLift b c Y L_Y = tsSingulant₀ b c - zc t →
        tsChiLift b c X₀ L_0 = tsSingulant₀ b c - zc t₀ →
        ‖L_Y - L_0‖ < 1 →
        ‖tsD b c Y / tsD b c X₀ - 1‖ < 1 / 2 →
        F_loc Y = zc t := by
      intro Y L_Y L_0 t hDY hD0_e hchiY hchi0_e hL_lt hD_lt
      set u : ℂ := tsD b c Y / tsD b c X₀ - 1
      have hu_ne : 1 + u ≠ 0 := by
        intro h0
        have : (1 : ℝ) = ‖u‖ := by
          have hm1 : u = -1 := by linear_combination h0
          rw [hm1, norm_neg, norm_one]
        linarith [hD_lt]
      have h1u : 1 + u = tsD b c Y / tsD b c X₀ := by dsimp only [u]; ring
      have hexp : Complex.exp (L_Y - L_0) = Complex.exp (Complex.log (1 + u)) := by
        rw [Complex.exp_sub, Complex.exp_log hu_ne, h1u, hDY, hD0_e]
        have hbc_ne : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [hbc_ne, Complex.exp_ne_zero L_0]
      obtain ⟨k, hk⟩ := exp_eq_exp_exists_int hexp
      have hk0 : k = 0 := by
        by_contra hkne
        have hk_abs : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
        have hlog_le : ‖Complex.log (1 + u)‖ ≤ 3 / 4 := by
          have := Complex.norm_log_one_add_half_le_self hD_lt.le; linarith
        have htri : ‖2 * Real.pi * Complex.I * (k : ℂ)‖ ≤ ‖L_Y - L_0‖ + ‖Complex.log (1 + u)‖ := by
          have hrw : 2 * Real.pi * Complex.I * (k : ℂ) = (L_Y - L_0) - Complex.log (1 + u) := by
            linear_combination -hk
          rw [hrw]; exact norm_sub_le _ _
        rw [norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
          norm_I, mul_one, Complex.norm_intCast] at htri
        have hpi_gt : 3 < Real.pi := Real.pi_gt_three
        nlinarith
      rw [hk0] at hk
      simp only [Int.cast_zero, mul_zero, add_zero, h1u] at hk
      have hdiff_chi : tsChiLift b c Y L_Y - tsChiLift b c X₀ L_0 = -zc t + zc t₀ := by
        rw [hchiY, hchi0_e]; ring
      dsimp only [F_loc, P_poly]
      simp only [tsChiLift_def] at hdiff_chi
      linear_combination -hdiff_chi + (tsLambdaPer b c : ℂ) * hk
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with t hg1 hg2 hzt hL1 hL2 hD1 hD2
    obtain ⟨_, hDY1, hchiY1⟩ := tsInvSingulant_invariants hb hc hzt
    have hF1 := hF_eval (tsInvSingulant b c (zc t)) (tsLogLift b c (zc t))
      (tsLogLift b c (zc t₀)) t hDY1 hDX0_inv hchiY1 hchiX0_inv hL1 hD1
    have hchi_σ : ∀ u : ℝ, tsChiLift b c (σ u) (Lc u) = tsSingulant₀ b c - zc u := by
      intro u; dsimp only [zc]; ring
    have hF2 := hF_eval (σ t) (Lc t) (Lc t₀) t (hDc_inv t) (hDc_inv t₀)
      (hchi_σ t) (hchi_σ t₀) hL2 hD2
    rw [← hg1, ← hg2, hF1, hF2]
  obtain ⟨ε, hε, hball_eq⟩ := Metric.eventually_nhds_iff_ball.mp hev_both
  rcases eq_or_lt_of_le ht₀_le with ht0_eq_g | hlt_goal
  · dsimp only [X₀] at ht₀_eq; rw [ht0_eq_g] at ht₀_eq; exact hne_goal ht₀_eq
  · set δ_step := min (ε / 2) (t_goal - t₀)
    have hδ_pos : 0 < δ_step := lt_min (half_pos hε) (sub_pos.mpr hlt_goal)
    obtain ⟨t_bad, ht_bad_mem, ht_bad_lt⟩ := exists_lt_of_csInf_lt hBad_ne
      (lt_add_of_pos_right t₀ hδ_pos)
    have ht_in_ball : t_bad ∈ Metric.ball t₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (csInf_le hBad_bdd ht_bad_mem))]
      have h1 : δ_step ≤ ε / 2 := min_le_left _ _
      linarith
    exact ht_bad_mem.2 (hball_eq t_bad ht_in_ball)

/-- Proximity bootstrap on `tsShrunkPacMan b c`: for any `r₀ > 0`, there exists `d₁ > 0` such that
every `z ∈ tsShrunkPacMan b c` with `‖tsSingulant₀ b c - z‖ < d₁` satisfies
`‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ r₀`. -/
theorem exists_tsInvSingulant_near_branchPlus {b c r₀ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hr₀ : 0 < r₀) :
    ∃ d₁ > 0, ∀ z ∈ tsShrunkPacMan b c,
      ‖tsSingulant₀ b c - z‖ < d₁ → ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ r₀ := by
  obtain ⟨rp, hrp_pos, C_q, hCq_pos, hquad⟩ := tsInvSingulant_quad_branchPlus hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  obtain ⟨_, him0_lt⟩ := tsSingulant₀_im_bounds hb hc
  have hbc_pos : 0 < Real.sqrt (b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set r₁ : ℝ := min r₀ (min rp (1 / (2 * C_q * Real.sqrt (b ^ 2 + c ^ 2))))
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (lt_min hrp_pos (div_pos zero_lt_one (by positivity)))
  have hr₁_le_rp : r₁ ≤ rp := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁_le_r0 : r₁ ≤ r₀ := min_le_left _ _
  -- Forbidden-annulus radius `d₁`
  set δ := tsPacManDelta b c
  have hδ : 0 < δ := tsPacManDelta_pos hb hc
  set d₁ : ℝ := min (min ((δ / 2) * ‖χ₀‖) (-(χ₀.im) / 2))
    (r₁ ^ 2 / (16 * Real.sqrt (b ^ 2 + c ^ 2)))
  have hd₁_pos : 0 < d₁ := by
    dsimp only [d₁]
    exact lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  -- Every `z ∈ Metric.ball χ₀ d₁ \ radialSlit χ₀` lies in `tsShrunkPacMan b c`
  have hV_sub : ∀ z : ℂ, ‖χ₀ - z‖ < d₁ → z ∉ radialSlit χ₀ → z ∈ tsShrunkPacMan b c := by
    intro z hdist hnot_slit
    rw [tsShrunkPacMan_def, pacManDomain_def]
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have htri : ‖z‖ ≤ ‖χ₀‖ + ‖χ₀ - z‖ := by
        calc ‖z‖ = ‖χ₀ - (χ₀ - z)‖ := by ring_nf
          _ ≤ ‖χ₀‖ + ‖χ₀ - z‖ := norm_sub_le _ _
      have hd_le : d₁ ≤ (δ / 2) * ‖χ₀‖ := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    · rintro (hm | hm)
      · exact hnot_slit hm
      · rw [radialSlit_def] at hm
        rcases hm with ⟨t, ht, rfl⟩
        have hz_im : ((t : ℂ) * starRingEnd ℂ χ₀).im = -t * χ₀.im := by
          simp [Complex.mul_im]
        have hpos_im : 0 < ((t : ℂ) * starRingEnd ℂ χ₀).im := by
          rw [hz_im]; nlinarith
        have hdiff_im : |(χ₀ - (t : ℂ) * starRingEnd ℂ χ₀).im| ≤
            ‖χ₀ - (t : ℂ) * starRingEnd ℂ χ₀‖ := Complex.abs_im_le_norm _
        have hd_im : d₁ ≤ -(χ₀.im) / 2 := (min_le_left _ _).trans (min_le_right _ _)
        rw [Complex.sub_im] at hdiff_im
        rw [abs_le] at hdiff_im
        linarith [hdiff_im.1]
  -- Quadratic gap: on `tsShrunkPacMan b c`, `‖χ₀ - z‖ < d₁` and `‖w‖ ≤ r₁` forces `‖w‖ < r₁ / 2`!
  have hgap : ∀ z ∈ tsShrunkPacMan b c, ‖χ₀ - z‖ < d₁ →
      ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ r₁ →
      ‖tsInvSingulant b c z - tsBranchPlus b c‖ < r₁ / 2 := by
    intro z hz hd_lt hw_le
    set w := tsInvSingulant b c z - tsBranchPlus b c
    have hz_big := tsShrunkPacMan_subset hb hc hz
    have hq := hquad z hz_big (hw_le.trans hr₁_le_rp)
    have hcm_norm : ‖(c : ℂ) - Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
      have heq : (c : ℂ) - Complex.I * (b : ℂ) = ((c : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]
      congr 1; ring
    have hmain_norm : ‖w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))‖ =
        ‖w‖ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) := by
      rw [norm_div, Complex.norm_pow, hcm_norm]
    have htri : ‖w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))‖ - ‖χ₀ - z‖ ≤
        ‖(χ₀ - z) - w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))‖ := by
      have := norm_sub_norm_le (w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))) (χ₀ - z)
      rwa [norm_sub_rev (w ^ 2 / _) (χ₀ - z)] at this
    rw [hmain_norm] at htri
    have hr₁_cq : r₁ ≤ 1 / (2 * C_q * Real.sqrt (b ^ 2 + c ^ 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hcq_w : C_q * ‖w‖ ≤ 1 / (2 * Real.sqrt (b ^ 2 + c ^ 2)) := by
      calc
        C_q * ‖w‖ ≤ C_q * r₁ := mul_le_mul_of_nonneg_left hw_le hCq_pos.le
        _ ≤ C_q * (1 / (2 * C_q * Real.sqrt (b ^ 2 + c ^ 2))) :=
          mul_le_mul_of_nonneg_left hr₁_cq hCq_pos.le
        _ = 1 / (2 * Real.sqrt (b ^ 2 + c ^ 2)) := by field_simp [hCq_pos.ne', hbc_pos.ne']
    have hcub : C_q * ‖w‖ ^ 3 ≤ (1 / (2 * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ ^ 2 := by
      calc
        C_q * ‖w‖ ^ 3 = (C_q * ‖w‖) * ‖w‖ ^ 2 := by ring
        _ ≤ (1 / (2 * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcq_w (sq_nonneg _)
    have hhalf_sq : ‖w‖ ^ 2 / (2 * Real.sqrt (b ^ 2 + c ^ 2)) ≤ ‖χ₀ - z‖ := by
      have h1 : ‖w‖ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) -
          (1 / (2 * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ ^ 2 =
          ‖w‖ ^ 2 / (2 * Real.sqrt (b ^ 2 + c ^ 2)) := by field_simp [hbc_pos.ne']; ring
      linarith
    have hd_r1 : d₁ ≤ r₁ ^ 2 / (16 * Real.sqrt (b ^ 2 + c ^ 2)) := min_le_right _ _
    have hw_sq_lt : ‖w‖ ^ 2 < (r₁ / 2) ^ 2 := by
      have hlt : ‖w‖ ^ 2 / (2 * Real.sqrt (b ^ 2 + c ^ 2)) <
          r₁ ^ 2 / (16 * Real.sqrt (b ^ 2 + c ^ 2)) :=
        hhalf_sq.trans_lt (hd_lt.trans_le hd_r1)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
      nlinarith [hbc_pos]
    nlinarith [norm_nonneg w, hr₁_pos]
  -- Exhibit one basepoint `z_*` in `V` from the straight ray as `t → 1⁻`
  have hex_pt : ∃ z₀ : ℂ, 0 < ‖χ₀ - z₀‖ ∧ ‖χ₀ - z₀‖ < d₁ ∧ z₀ ∉ radialSlit χ₀ ∧
      ‖tsInvSingulant b c z₀ - tsBranchPlus b c‖ < r₁ / 2 := by
    set Lc : ℝ → ℂ := fun t ↦
      Complex.log (1 - Complex.I * ((c / b * (1 - t) : ℝ) : ℂ)) -
        Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))
    set zc : ℝ → ℂ := fun t ↦ χ₀ - tsChiLift b c ((t : ℂ) * tsBranchPlus b c) (Lc t)
    -- As `t → 1⁻`, `Lc t → -log(1 - i c / b)`, so `tsChiLift → 0` (`χ₀ - zc t → 0`) and
    -- `t * X_+ - X_+ → 0`
    have hchi_lim0 : Tendsto (fun t : ℝ ↦ χ₀ - zc t) (𝓝 1) (𝓝 0) := by
      have hLc_1 : Tendsto Lc (𝓝 1) (𝓝 (-Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ)))) := by
        dsimp only [Lc]
        have hinner : Continuous fun t : ℝ ↦
            (1 : ℂ) - Complex.I * ((c / b * (1 - t) : ℝ) : ℂ) := by fun_prop
        have hslit1 : (1 : ℂ) - Complex.I * ((c / b * (1 - (1 : ℝ)) : ℝ) : ℂ) ∈
            Complex.slitPlane := by simp [Complex.one_mem_slitPlane]
        have hlog_c := ContinuousAt.comp
          (f := fun t : ℝ ↦ (1 : ℂ) - Complex.I * ((c / b * (1 - t) : ℝ) : ℂ))
          (g := Complex.log)
          (Complex.hasDerivAt_log hslit1).continuousAt (hinner.continuousAt (x := 1))
        have hsub := hlog_c.tendsto.sub
          (tendsto_const_nhds (x := Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))))
        simpa [Function.comp_def] using hsub
      have hrew : (fun t : ℝ ↦ χ₀ - zc t) = fun t : ℝ ↦
          (2 * Complex.I * (b : ℂ) ^ 3 + (c : ℂ) * ((c : ℂ) + (t : ℂ) * tsBranchPlus b c) ^ 2 -
            (b : ℂ) ^ 2 * ((c : ℂ) + 2 * ((t : ℂ) * tsBranchPlus b c))) / (2 * (c : ℂ) ^ 2) +
            (tsLambdaPer b c : ℂ) * (Lc t + Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))) := by
        ext t; dsimp only [zc]; rw [sub_sub_cancel, tsChiLift_def]
      rw [hrew]
      have hpoly_lim : Tendsto
          (fun t : ℝ ↦ (2 * Complex.I * (b : ℂ) ^ 3 +
            (c : ℂ) * ((c : ℂ) + (t : ℂ) * tsBranchPlus b c) ^ 2 -
            (b : ℂ) ^ 2 * ((c : ℂ) + 2 * ((t : ℂ) * tsBranchPlus b c))) / (2 * (c : ℂ) ^ 2))
          (𝓝 1) (𝓝 0) := by
        have hc_p : Continuous fun t : ℝ ↦ (2 * Complex.I * (b : ℂ) ^ 3 +
            (c : ℂ) * ((c : ℂ) + (t : ℂ) * tsBranchPlus b c) ^ 2 -
            (b : ℂ) ^ 2 * ((c : ℂ) + 2 * ((t : ℂ) * tsBranchPlus b c))) / (2 * (c : ℂ) ^ 2) := by
          fun_prop
        have hv1 : (2 * Complex.I * (b : ℂ) ^ 3 +
            (c : ℂ) * ((c : ℂ) + tsBranchPlus b c) ^ 2 -
            (b : ℂ) ^ 2 * ((c : ℂ) + 2 * tsBranchPlus b c)) /
            (2 * (c : ℂ) ^ 2) = 0 := by
          have hnum : 2 * Complex.I * (b : ℂ) ^ 3 +
              (c : ℂ) * ((c : ℂ) + tsBranchPlus b c) ^ 2 -
              (b : ℂ) ^ 2 * ((c : ℂ) + 2 * tsBranchPlus b c) = 0 := by
            rw [tsBranchPlus_def]
            linear_combination (b : ℂ) ^ 2 * (c : ℂ) * Complex.I_sq
          rw [hnum, zero_div]
        have ht1 := hc_p.tendsto 1
        simp only [Complex.ofReal_one, one_mul] at ht1
        rwa [hv1] at ht1
      have hlog_sum := (hLc_1.add
        (tendsto_const_nhds (x := Complex.log (1 - Complex.I * (c : ℂ) / (b : ℂ))))).const_mul
        (tsLambdaPer b c : ℂ)
      simpa using hpoly_lim.add hlog_sum
    have hnorm_chi : Tendsto (fun t : ℝ ↦ ‖χ₀ - zc t‖) (𝓝 1) (𝓝 0) := by
      simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hchi_lim0
    have hw_lim : Tendsto (fun t : ℝ ↦ ‖(t : ℂ) * tsBranchPlus b c - tsBranchPlus b c‖)
        (𝓝 1) (𝓝 0) := by
      have hc_w : Continuous fun t : ℝ ↦ ‖(t : ℂ) * tsBranchPlus b c - tsBranchPlus b c‖ := by
        fun_prop
      simpa using hc_w.tendsto 1
    have hev1 := hnorm_chi.eventually (gt_mem_nhds hd₁_pos)
    have hev2 := hw_lim.eventually (gt_mem_nhds (half_pos hr₁_pos))
    obtain ⟨δ_t, hδ_t, hball_t⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
    set tstar : ℝ := max (1 / 2) (1 - δ_t / 2)
    have ht_lt1 : tstar < 1 := max_lt (by norm_num) (by linarith)
    have ht_ge0 : 0 ≤ tstar := le_trans (by norm_num) (le_max_left _ _)
    have ht_in : tstar ∈ Metric.ball (1 : ℝ) δ_t := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      have : 1 - δ_t / 2 ≤ tstar := le_max_right _ _
      linarith
    obtain ⟨hd_star, hw_star⟩ := hball_t tstar ht_in
    obtain ⟨hz_mem_s, hX_eq_s⟩ := tsInvSingulant_along_straight_ray hb hc tstar ⟨ht_ge0, ht_lt1⟩
    have hz_not_slit : zc tstar ∉ radialSlit χ₀ := by
      have hm := hz_mem_s
      rw [tsShrunkPacMan_def, pacManDomain_def] at hm
      exact fun hs ↦ hm.2 (Or.inl hs)
    have hz_ne_chi0 : 0 < ‖χ₀ - zc tstar‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro heq
      apply hz_not_slit
      rw [← heq, radialSlit_def]
      exact ⟨1, le_rfl, by simp⟩
    exact ⟨zc tstar, hz_ne_chi0, hd_star, hz_not_slit, by rwa [hX_eq_s]⟩
  obtain ⟨z₀, hz₀_pos, hz₀_lt, hz₀_nslit, hz₀_w⟩ := hex_pt
  refine ⟨d₁, hd₁_pos, fun z hz hd_lt ↦ ?_⟩
  rcases eq_or_ne z χ₀ with rfl | hz_ne
  · exfalso
    rw [tsShrunkPacMan_def, pacManDomain_def] at hz
    exact hz.2 (Or.inl (by rw [radialSlit_def]; exact ⟨1, le_rfl, by simp [χ₀]⟩))
  · -- Connect `z₀` and `z` inside `Metric.ball χ₀ d₁ \ radialSlit χ₀` via polar rectangle
    set ψ₀ : ℝ := χ₀.arg
    set φ_pol : ℝ × ℝ → ℂ := fun p ↦ χ₀ + (p.1 : ℂ) * Complex.exp (((p.2 + ψ₀ : ℝ) : ℂ) * Complex.I)
    have hφ_in_V : ∀ p ∈ Ioo (0 : ℝ) d₁ ×ˢ Ioo (0 : ℝ) (2 * Real.pi),
        φ_pol p ∈ tsShrunkPacMan b c ∧ ‖χ₀ - φ_pol p‖ < d₁ := by
      intro p hp
      have hsub : χ₀ - φ_pol p = -(p.1 : ℂ) * Complex.exp (((p.2 + ψ₀ : ℝ) : ℂ) * Complex.I) := by
        dsimp only [φ_pol]; ring
      have hnorm_p : ‖χ₀ - φ_pol p‖ = p.1 := by
        rw [hsub, norm_mul, norm_neg, Complex.norm_of_nonneg hp.1.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨hV_sub (φ_pol p) (hnorm_p.trans_lt hp.1.2) ?_, hnorm_p.trans_lt hp.1.2⟩
      rw [radialSlit_def]
      rintro ⟨t, ht1, ht_eq⟩
      have hdiff_eq : (p.1 : ℂ) * Complex.exp (((p.2 + ψ₀ : ℝ) : ℂ) * Complex.I) =
          ((t - 1 : ℝ) : ℂ) * χ₀ := by
        dsimp only [φ_pol] at ht_eq
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
        linear_combination ht_eq
      have hχ_pol : (‖χ₀‖ : ℂ) * Complex.exp ((ψ₀ : ℂ) * Complex.I) = χ₀ :=
        Complex.norm_mul_exp_arg_mul_I χ₀
      have hn_eq := congr_arg norm hdiff_eq
      rw [norm_mul, Complex.norm_of_nonneg hp.1.1.le, Complex.norm_exp_ofReal_mul_I, mul_one,
        norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht1)] at hn_eq
      have ht_gt1 : 0 < t - 1 := by
        by_contra hle; have h0 : t - 1 = 0 := le_antisymm (le_of_not_gt hle) (sub_nonneg.mpr ht1)
        rw [h0, zero_mul] at hn_eq; linarith [hp.1.1]
      have hp1_eq : (p.1 : ℂ) = (((t - 1) * ‖χ₀‖ : ℝ) : ℂ) := by rw [hn_eq]
      have hnz : (((t - 1) * ‖χ₀‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos ht_gt1 hR₀).ne'
      have hexp_eq : Complex.exp (((p.2 + ψ₀ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((ψ₀ : ℂ) * Complex.I) := by
        apply mul_left_cancel₀ hnz
        calc
          (((t - 1) * ‖χ₀‖ : ℝ) : ℂ) * Complex.exp (((p.2 + ψ₀ : ℝ) : ℂ) * Complex.I)
            = (p.1 : ℂ) * Complex.exp (((p.2 + ψ₀ : ℝ) : ℂ) * Complex.I) := by rw [hp1_eq]
          _ = ((t - 1 : ℝ) : ℂ) * χ₀ := hdiff_eq
          _ = ((t - 1 : ℝ) : ℂ) * ((‖χ₀‖ : ℂ) * Complex.exp ((ψ₀ : ℂ) * Complex.I)) := by
              rw [hχ_pol]
          _ = (((t - 1) * ‖χ₀‖ : ℝ) : ℂ) * Complex.exp ((ψ₀ : ℂ) * Complex.I) := by
              push_cast; ring
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have him_k := congr_arg Complex.im hk
      have h2pi_im : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (k : ℝ) := by
        have hrw : (k : ℂ) * (2 * Real.pi * Complex.I) =
            ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrw]; simp
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, zero_mul, add_zero, Complex.add_im, h2pi_im] at him_k
      have hp2_eq : p.2 = 2 * Real.pi * (k : ℝ) := by linarith
      rcases le_or_gt k 0 with hk0 | hk0
      · have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        nlinarith [hp.2.1, Real.pi_pos]
      · have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        nlinarith [hp.2.2, Real.pi_pos]
    -- Every `w ∈ tsShrunkPacMan b c` with `0 < ‖χ₀ - w‖ < d₁` lies in the polar rectangle
    have hex_pol : ∀ w ∈ tsShrunkPacMan b c, 0 < ‖χ₀ - w‖ → ‖χ₀ - w‖ < d₁ →
        ∃ p ∈ Ioo (0 : ℝ) d₁ ×ˢ Ioo (0 : ℝ) (2 * Real.pi), φ_pol p = w := by
      intro w hw hw_pos hw_lt
      set u : ℂ := (w - χ₀) / χ₀
      have hu_ne : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr (fun h ↦ by
        rw [h, sub_self, norm_zero] at hw_pos; exact lt_irrefl 0 hw_pos)) hχ_ne
      -- Note `u` cannot be a nonnegative real (`w = (1 + r) χ₀ ∈ radialSlit χ₀`)!
      have hu_arg_ne0 : u.arg ≠ 0 := by
        intro harg0
        have hu_re_pos : 0 < u.re := by
          have hc := Complex.cos_arg hu_ne
          rw [harg0, Real.cos_zero] at hc
          exact (div_eq_one_iff_eq (norm_pos_iff.mpr hu_ne).ne').mp hc.symm ▸
            norm_pos_iff.mpr hu_ne
        have hu_im0 : u.im = 0 := by
          have hs := Complex.sin_arg u
          rw [harg0, Real.sin_zero] at hs
          exact (div_eq_zero_iff.mp hs.symm).resolve_right (norm_pos_iff.mpr hu_ne).ne'
        have hw_slit : w ∈ radialSlit χ₀ := by
          rw [radialSlit_def]
          refine ⟨1 + u.re, by linarith, ?_⟩
          have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simp [hu_im0])
          have hmul : w - χ₀ = u * χ₀ := div_mul_cancel₀ (w - χ₀) hχ_ne |>.symm
          rw [hu_eq] at hmul
          rw [Complex.ofReal_add, Complex.ofReal_one]
          linear_combination hmul
        rw [tsShrunkPacMan_def, pacManDomain_def] at hw
        exact hw.2 (Or.inl hw_slit)
      set θ : ℝ := if 0 < u.arg then u.arg else u.arg + 2 * Real.pi
      have hθ_mem : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
        dsimp only [θ]
        split_ifs with hpos
        · exact ⟨hpos, (Complex.arg_le_pi u).trans_lt (by linarith [Real.pi_pos])⟩
        · have hlt0 : u.arg < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hu_arg_ne0
          exact ⟨by linarith [Complex.neg_pi_lt_arg u, Real.pi_pos], by linarith⟩
      refine ⟨(‖χ₀ - w‖, θ), ⟨⟨hw_pos, hw_lt⟩, hθ_mem⟩, ?_⟩
      dsimp only [φ_pol]
      have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp ((u.arg : ℂ) * Complex.I) := by
        dsimp only [θ]
        split_ifs with hpos
        · rfl
        · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
          have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
            simpa [mul_assoc] using Complex.exp_two_pi_mul_I
          rw [h2pi, mul_one]
      have hχ_pol : (‖χ₀‖ : ℂ) * Complex.exp ((ψ₀ : ℂ) * Complex.I) = χ₀ :=
        Complex.norm_mul_exp_arg_mul_I χ₀
      have hu_pol : (‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I) = u :=
        Complex.norm_mul_exp_arg_mul_I u
      have hnorm_u : ‖χ₀ - w‖ = ‖u‖ * ‖χ₀‖ := by
        dsimp only [u]; rw [norm_div, div_mul_cancel₀ _ hR₀.ne', norm_sub_rev]
      calc
        χ₀ + (‖χ₀ - w‖ : ℂ) * Complex.exp (((θ + ψ₀ : ℝ) : ℂ) * Complex.I)
          = χ₀ + ((‖u‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((‖χ₀‖ : ℂ) * Complex.exp ((ψ₀ : ℂ) * Complex.I)) := by
            rw [hnorm_u, Complex.ofReal_add, add_mul, Complex.exp_add]
            push_cast; ring
        _ = χ₀ + u * χ₀ := by rw [hexp_θ, hu_pol, hχ_pol]
        _ = w := by dsimp only [u]; rw [div_mul_cancel₀ _ hχ_ne]; ring
    have hz₀_mem : z₀ ∈ tsShrunkPacMan b c := hV_sub z₀ hz₀_lt hz₀_nslit
    obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := hex_pol z₀ hz₀_mem hz₀_pos hz₀_lt
    obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := hex_pol z hz (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne.symm))
      hd_lt
    -- Apply IVT along segment `(1 - t) • p₀ + t • p₁` in the convex rectangle
    by_contra hgt_r0
    have hgt_r1 : r₁ < ‖tsInvSingulant b c z - tsBranchPlus b c‖ :=
      hr₁_le_r0.trans_lt (lt_of_not_ge hgt_r0)
    have hconv : Convex ℝ (Ioo (0 : ℝ) d₁ ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) :=
      (convex_Ioo 0 d₁).prod (convex_Ioo 0 (2 * Real.pi))
    set g_seg : ℝ → ℝ := fun t ↦
      ‖tsInvSingulant b c (φ_pol ((1 - t) • p₀ + t • p₁)) - tsBranchPlus b c‖
    have hg_cont : ContinuousOn g_seg (Icc 0 1) := by
      intro t ht
      have hp_mem : (1 - t) • p₀ + t • p₁ ∈ Ioo (0 : ℝ) d₁ ×ˢ Ioo (0 : ℝ) (2 * Real.pi) :=
        hconv hp₀_mem hp₁_mem (by linarith [ht.2]) ht.1 (by ring)
      have hz_p : φ_pol ((1 - t) • p₀ + t • p₁) ∈
          pacManDomain (tsSingulant₀ b c) (tsPacManDelta b c) :=
        tsShrunkPacMan_subset hb hc (hφ_in_V _ hp_mem).1
      have hφ_cont : Continuous fun u : ℝ ↦ φ_pol ((1 - u) • p₀ + u • p₁) := by
        dsimp only [φ_pol]; fun_prop
      have hX_c : ContinuousAt (fun u : ℝ ↦
          tsInvSingulant b c (φ_pol ((1 - u) • p₀ + u • p₁))) t :=
        ContinuousAt.comp (g := tsInvSingulant b c)
          (analyticAt_and_hasDerivAt_tsInvSingulant hb hc hz_p).1.continuousAt
          hφ_cont.continuousAt
      exact (continuous_norm.continuousAt.comp
        (hX_c.sub continuousAt_const)).continuousWithinAt
    have hg0 : g_seg 0 < r₁ / 2 := by
      simpa [g_seg, hp₀_eq] using hz₀_w
    have hg1 : r₁ < g_seg 1 := by
      simpa [g_seg, hp₁_eq] using hgt_r1
    have hmem_iv : r₁ / 2 ∈ Icc (g_seg 0) (g_seg 1) := ⟨hg0.le, by linarith⟩
    obtain ⟨t_mid, ht_mid, hval_mid⟩ := intermediate_value_Icc zero_le_one hg_cont hmem_iv
    have hp_mid : (1 - t_mid) • p₀ + t_mid • p₁ ∈
        Ioo (0 : ℝ) d₁ ×ˢ Ioo (0 : ℝ) (2 * Real.pi) :=
      hconv hp₀_mem hp₁_mem (by linarith [ht_mid.2]) ht_mid.1 (by ring)
    obtain ⟨hz_mid_mem, hz_mid_lt⟩ := hφ_in_V _ hp_mid
    have hlt_half := hgap _ hz_mid_mem hz_mid_lt (by dsimp only [g_seg] at hval_mid; linarith)
    dsimp only [g_seg] at hval_mid
    linarith

/-- Global two-sided square-root branch-point distance equivalence across `tsShrunkPacMan b c` at
both `X_+` (`z → χ_0`) and `X_-` (`z → \bar{χ}_0`). -/
theorem exists_branch_dist_equiv {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ c₁ > 0, ∃ C₁ > 0, ∀ z ∈ tsShrunkPacMan b c,
      c₁ * ‖tsSingulant₀ b c - z‖ ^ (1 / 2 : ℝ) ≤
          ‖tsInvSingulant b c z - tsBranchPlus b c‖ ∧
      ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤
          C₁ * ‖tsSingulant₀ b c - z‖ ^ (1 / 2 : ℝ) ∧
      c₁ * ‖starRingEnd ℂ (tsSingulant₀ b c) - z‖ ^ (1 / 2 : ℝ) ≤
          ‖tsInvSingulant b c z - tsBranchMinus b c‖ ∧
      ‖tsInvSingulant b c z - tsBranchMinus b c‖ ≤
          C₁ * ‖starRingEnd ℂ (tsSingulant₀ b c) - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨rp, hrp_pos, C_q, hCq_pos, hquad⟩ := tsInvSingulant_quad_branchPlus hb hc
  have hbc_pos : 0 < Real.sqrt (b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set r₀ : ℝ := min rp (1 / (2 * C_q * Real.sqrt (b ^ 2 + c ^ 2)))
  have hr₀_pos : 0 < r₀ := lt_min hrp_pos (div_pos zero_lt_one (by positivity))
  obtain ⟨d₁, hd₁_pos, hnear⟩ := exists_tsInvSingulant_near_branchPlus hb hc hr₀_pos
  set R_max : ℝ := 3 * ‖tsSingulant₀ b c‖ + 1
  have hR_max_pos : 0 < R_max := by dsimp only [R_max]; positivity
  have hz_dist_ub : ∀ z ∈ tsShrunkPacMan b c, ‖tsSingulant₀ b c - z‖ ≤ R_max := by
    intro z hz
    rw [tsShrunkPacMan_def, pacManDomain_def] at hz
    have hlt := (mem_ball_zero_iff.mp hz.1).le
    have hδ8 := tsPacManDelta_le_eighth b c
    have htri := norm_sub_le (tsSingulant₀ b c) z
    dsimp only [R_max]
    nlinarith [norm_nonneg (tsSingulant₀ b c)]
  have hMX_pos : 0 < tsMaxX b c := by rw [tsMaxX_def]; positivity
  set W_max : ℝ := tsMaxX b c + Real.sqrt (b ^ 2 + c ^ 2) + 1
  have hW_max_pos : 0 < W_max := by dsimp only [W_max]; positivity
  have hw_ub : ∀ z ∈ tsShrunkPacMan b c,
      ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ W_max := by
    intro z hz
    have hX := norm_tsInvSingulant_le hb hc (tsShrunkPacMan_subset hb hc hz)
    have hXp : ‖tsBranchPlus b c‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
      have heq : tsBranchPlus b c = ((-c : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := by
        rw [tsBranchPlus_def]; push_cast; ring
      rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
    have htri := norm_sub_le (tsInvSingulant b c z) (tsBranchPlus b c)
    dsimp only [W_max]; linarith
  set c₁ : ℝ := min (Real.sqrt (2 * Real.sqrt (b ^ 2 + c ^ 2) / 3)) (r₀ / Real.sqrt R_max)
  have hc₁_pos : 0 < c₁ := lt_min (Real.sqrt_pos.mpr (by positivity))
    (div_pos hr₀_pos (Real.sqrt_pos.mpr hR_max_pos))
  set C₁ : ℝ := max (Real.sqrt (2 * Real.sqrt (b ^ 2 + c ^ 2))) (W_max / Real.sqrt d₁)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _)
  have hplus_bounds : ∀ z ∈ tsShrunkPacMan b c,
      c₁ * ‖tsSingulant₀ b c - z‖ ^ (1 / 2 : ℝ) ≤
          ‖tsInvSingulant b c z - tsBranchPlus b c‖ ∧
      ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤
          C₁ * ‖tsSingulant₀ b c - z‖ ^ (1 / 2 : ℝ) := by
    intro z hz
    set w := tsInvSingulant b c z - tsBranchPlus b c
    set d := ‖tsSingulant₀ b c - z‖
    have hd_sqrt : d ^ (1 / 2 : ℝ) = Real.sqrt d := (Real.sqrt_eq_rpow d).symm
    rw [hd_sqrt]
    rcases le_or_gt ‖w‖ r₀ with hw_le | hw_gt
    · -- Local quadratic regime `‖w‖ ≤ r₀`
      have hq := hquad z (tsShrunkPacMan_subset hb hc hz) (hw_le.trans (min_le_left _ _))
      have hcm_norm : ‖(c : ℂ) - Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
        have heq : (c : ℂ) - Complex.I * (b : ℂ) =
            ((c : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
      have hmain : ‖w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))‖ =
          ‖w‖ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) := by
        rw [norm_div, Complex.norm_pow, hcm_norm]
      have hcq_w : C_q * ‖w‖ ≤ 1 / (2 * Real.sqrt (b ^ 2 + c ^ 2)) := by
        calc
          C_q * ‖w‖ ≤ C_q * (1 / (2 * C_q * Real.sqrt (b ^ 2 + c ^ 2))) :=
            mul_le_mul_of_nonneg_left (hw_le.trans (min_le_right _ _)) hCq_pos.le
          _ = 1 / (2 * Real.sqrt (b ^ 2 + c ^ 2)) := by field_simp [hCq_pos.ne', hbc_pos.ne']
      have hcub : C_q * ‖w‖ ^ 3 ≤ (1 / (2 * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ ^ 2 := by
        calc
          C_q * ‖w‖ ^ 3 = (C_q * ‖w‖) * ‖w‖ ^ 2 := by ring
          _ ≤ (1 / (2 * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcq_w (sq_nonneg _)
      have hd_upper : d ≤ (3 / (2 * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ ^ 2 := by
        have htri := norm_sub_norm_le (tsSingulant₀ b c - z)
          (w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ)))
        rw [hmain] at htri
        have hsum : ‖w‖ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) +
            (1 / (2 * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ ^ 2 =
            (3 / (2 * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ ^ 2 := by
          field_simp [hbc_pos.ne']; ring
        dsimp only [d]; linarith
      have hd_lower : ‖w‖ ^ 2 / (2 * Real.sqrt (b ^ 2 + c ^ 2)) ≤ d := by
        have htri := norm_sub_norm_le (w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ)))
          (tsSingulant₀ b c - z)
        rw [norm_sub_rev (w ^ 2 / _) (tsSingulant₀ b c - z), hmain] at htri
        have hsub : ‖w‖ ^ 2 / Real.sqrt (b ^ 2 + c ^ 2) -
            (1 / (2 * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ ^ 2 =
            ‖w‖ ^ 2 / (2 * Real.sqrt (b ^ 2 + c ^ 2)) := by
          field_simp [hbc_pos.ne']; ring
        dsimp only [d]; linarith
      refine ⟨?_, ?_⟩
      · have hm : (2 * Real.sqrt (b ^ 2 + c ^ 2) / 3) * d ≤ ‖w‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hd_upper
            (by positivity : 0 ≤ 2 * Real.sqrt (b ^ 2 + c ^ 2) / 3)
          have hrw : (2 * Real.sqrt (b ^ 2 + c ^ 2) / 3) *
              ((3 / (2 * Real.sqrt (b ^ 2 + c ^ 2))) * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by
            field_simp [hbc_pos.ne']
          linarith
        have hsq := Real.sqrt_le_sqrt hm
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg w)] at hsq
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg d)).trans hsq
      · have hm : ‖w‖ ^ 2 ≤ (2 * Real.sqrt (b ^ 2 + c ^ 2)) * d := by
          rwa [div_le_iff₀ (by positivity), mul_comm] at hd_lower
        have hsq := Real.sqrt_le_sqrt hm
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg w)] at hsq
        exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg d))
    · -- Away from `X_+`: `‖w‖ > r₀` implies `d ≥ d₁`
      have hd_ge : d₁ ≤ d := by
        by_contra hlt
        exact not_le_of_gt hw_gt (hnear z hz (lt_of_not_ge hlt))
      refine ⟨?_, ?_⟩
      · calc
          c₁ * Real.sqrt d ≤ (r₀ / Real.sqrt R_max) * Real.sqrt R_max :=
            mul_le_mul (min_le_right _ _) (Real.sqrt_le_sqrt (hz_dist_ub z hz))
              (Real.sqrt_nonneg d) (by positivity)
          _ = r₀ := div_mul_cancel₀ r₀ (Real.sqrt_pos.mpr hR_max_pos).ne'
          _ ≤ ‖w‖ := hw_gt.le
      · calc
          ‖w‖ ≤ W_max := hw_ub z hz
          _ = (W_max / Real.sqrt d₁) * Real.sqrt d₁ :=
            (div_mul_cancel₀ W_max (Real.sqrt_pos.mpr hd₁_pos).ne').symm
          _ ≤ C₁ * Real.sqrt d :=
            mul_le_mul (le_max_right _ _) (Real.sqrt_le_sqrt hd_ge)
              (Real.sqrt_nonneg d₁) hC₁_pos.le
  refine ⟨c₁, hc₁_pos, C₁, hC₁_pos, fun z hz ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := hplus_bounds z hz
  obtain ⟨hm1, hm2⟩ := hplus_bounds (starRingEnd ℂ z) (conj_mem_tsShrunkPacMan hz)
  have hcz_big := tsShrunkPacMan_subset hb hc hz
  have hw_conj : ‖tsInvSingulant b c (starRingEnd ℂ z) - tsBranchPlus b c‖ =
      ‖tsInvSingulant b c z - tsBranchMinus b c‖ := by
    have hrw : tsInvSingulant b c (starRingEnd ℂ z) - tsBranchPlus b c =
        starRingEnd ℂ (tsInvSingulant b c z - tsBranchMinus b c) := by
      rw [tsInvSingulant_conj hb hc hcz_big, tsBranchPlus_def, tsBranchMinus_def]
      simp [sub_eq_add_neg]
    rw [hrw, Complex.norm_conj]
  have hd_conj : ‖tsSingulant₀ b c - starRingEnd ℂ z‖ =
      ‖starRingEnd ℂ (tsSingulant₀ b c) - z‖ := by
    have hrw : tsSingulant₀ b c - starRingEnd ℂ z =
        starRingEnd ℂ (starRingEnd ℂ (tsSingulant₀ b c) - z) := by simp
    rw [hrw, Complex.norm_conj]
  rw [hw_conj, hd_conj] at hm1 hm2
  exact ⟨hp1, hp2, hm1, hm2⟩

end Papers.arxiv_2509_14763
