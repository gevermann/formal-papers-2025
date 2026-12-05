module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16613.Defs
public import Papers.arxiv_2510_16613.Characteristics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 3.2 Comment 3 Relativistic Counterexample (`arXiv:2510.16613`)

Explicit smooth Cauchy data `(comment3P₀, comment3E₀)` (`comment3P₀_def`, `comment3E₀_def`)
satisfying the nonrelativistic smoothness condition `p₀² + 2e₀ - 1 ≤ -1/25` everywhere on `ℝ`
while breaking on `[0, π]`:

* `comment3P₀`, `comment3E₀`, `ContDiff ℝ ∞`, `plasmaC 0 ≠ plasmaC 1`, and global
  nonrelativistic criterion bound (`comment3_nonrel_criterion`).
* Verified 32-step centered Hermite cubic ODE trajectory (`numSol`) and two-stage decoupled
  Grönwall estimate proving `charQ comment3P₀ comment3E₀ 3 0 < 0`.
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff

/-! ### Initial Data and Nonrelativistic Criterion -/

/-- Explicit Comment 3 initial momentum profile: `P₀(ρ) = 1 - (2/5) arctan ρ`. -/
def comment3P₀ (ρ : ℝ) : ℝ := 1 - (2 / 5 : ℝ) * Real.arctan ρ

theorem comment3P₀_def (ρ : ℝ) : comment3P₀ ρ = 1 - (2 / 5 : ℝ) * Real.arctan ρ := by rfl

@[simp]
theorem comment3P₀_apply (ρ : ℝ) : comment3P₀ ρ = 1 - (2 / 5 : ℝ) * Real.arctan ρ := by rfl

/-- Explicit Comment 3 initial electric field profile: `E₀(ρ) = -1/2 + (2/5) arctan ρ`. -/
def comment3E₀ (ρ : ℝ) : ℝ := -(1 / 2 : ℝ) + (2 / 5 : ℝ) * Real.arctan ρ

theorem comment3E₀_def (ρ : ℝ) : comment3E₀ ρ = -(1 / 2 : ℝ) + (2 / 5 : ℝ) * Real.arctan ρ := by
  rfl

@[simp]
theorem comment3E₀_apply (ρ : ℝ) : comment3E₀ ρ = -(1 / 2 : ℝ) + (2 / 5 : ℝ) * Real.arctan ρ := by
  rfl

theorem contDiff_comment3P₀ : ContDiff ℝ ∞ comment3P₀ := by
  have heq : comment3P₀ = fun ρ ↦ 1 - (2 / 5 : ℝ) * Real.arctan ρ := by ext ρ; rfl
  rw [heq]; exact contDiff_const.sub (contDiff_const.mul Real.contDiff_arctan)

theorem contDiff_comment3E₀ : ContDiff ℝ ∞ comment3E₀ := by
  have heq : comment3E₀ = fun ρ ↦ -(1 / 2 : ℝ) + (2 / 5 : ℝ) * Real.arctan ρ := by ext ρ; rfl
  rw [heq]; exact contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)

private lemma hasDerivAt_comment3P₀ (ρ : ℝ) :
    HasDerivAt comment3P₀ (-(2 / 5 : ℝ) / (1 + ρ ^ 2)) ρ := by
  have h := ((Real.hasDerivAt_arctan ρ).const_mul (2 / 5 : ℝ)).const_sub 1
  change HasDerivAt comment3P₀ _ ρ at h; exact h.congr_deriv (by ring)

private lemma hasDerivAt_comment3E₀ (ρ : ℝ) :
    HasDerivAt comment3E₀ ((2 / 5 : ℝ) / (1 + ρ ^ 2)) ρ := by
  have h := ((Real.hasDerivAt_arctan ρ).const_mul (2 / 5 : ℝ)).const_add (-(1 / 2 : ℝ))
  change HasDerivAt comment3E₀ _ ρ at h; exact h.congr_deriv (by ring)

theorem plasmaC_comment3_zero_ne_one :
    plasmaC comment3P₀ comment3E₀ 0 ≠ plasmaC comment3P₀ comment3E₀ 1 := by
  rw [plasmaC_apply, plasmaC_apply, comment3P₀_apply, comment3E₀_apply,
    comment3P₀_apply, comment3E₀_apply, Real.arctan_zero, Real.arctan_one]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hP1 : (1 - (2 / 5 : ℝ) * (Real.pi / 4)) ^ 2 < (1 - (2 / 5 : ℝ) * 0) ^ 2 := by nlinarith
  have hE1 : (-(1 / 2 : ℝ) + (2 / 5 : ℝ) * (Real.pi / 4)) ^ 2 <
      (-(1 / 2 : ℝ) + (2 / 5 : ℝ) * 0) ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 + (1 - (2 / 5 : ℝ) * (Real.pi / 4)) ^ 2) <
      Real.sqrt (1 + (1 - (2 / 5 : ℝ) * 0) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith [hP1])
  linarith [hE1, hsq]

theorem comment3_nonrel_criterion (ρ : ℝ) :
    (deriv comment3P₀ ρ) ^ 2 + 2 * deriv comment3E₀ ρ - 1 ≤ -(1 / 25 : ℝ) := by
  rw [(hasDerivAt_comment3P₀ ρ).deriv, (hasDerivAt_comment3E₀ ρ).deriv]
  set u : ℝ := (1 + ρ ^ 2)⁻¹
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by dsimp [u]; exact inv_le_one_of_one_le₀ (by nlinarith)
  rw [show (-(2 / 5 : ℝ) / (1 + ρ ^ 2)) ^ 2 + 2 * ((2 / 5 : ℝ) / (1 + ρ ^ 2)) - 1 =
      (4 / 25 : ℝ) * u ^ 2 + (4 / 5 : ℝ) * u - 1 by dsimp [u]; ring]
  nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]

/-! ### Higher Derivatives & Taylor Bounds for `relVel` and `plasmaK` -/

private def plasmaK1 (P : ℝ) : ℝ := -3 * P / ((1 + P ^ 2) ^ 2 * Real.sqrt (1 + P ^ 2))
private def plasmaK2 (P : ℝ) : ℝ := (12 * P ^ 2 - 3) / ((1 + P ^ 2) ^ 3 * Real.sqrt (1 + P ^ 2))
private def plasmaK3 (P : ℝ) : ℝ :=
  (45 * P - 60 * P ^ 3) / ((1 + P ^ 2) ^ 4 * Real.sqrt (1 + P ^ 2))

private lemma hasDerivAt_sqrt1 (P : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) (P / Real.sqrt (1 + P ^ 2)) P :=
  (((hasDerivAt_pow 2 P).const_add 1).sqrt (by positivity)).congr_deriv (by ring)

private lemma hasDerivAt_plasmaK (P : ℝ) : HasDerivAt plasmaK (plasmaK1 P) P := by
  have h1 : 0 < 1 + P ^ 2 := by positivity
  have hu : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * P) P := by
    simpa using (hasDerivAt_pow 2 P).const_add 1
  have hinv := (hu.mul (hasDerivAt_sqrt1 P)).inv (mul_ne_zero h1.ne' (Real.sqrt_pos.mpr h1).ne')
  change HasDerivAt (fun x : ℝ ↦ ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))⁻¹) _ P at hinv
  rw [show (fun x : ℝ ↦ ((1 + x ^ 2) * Real.sqrt (1 + x ^ 2))⁻¹) = plasmaK from
    funext fun x ↦ (plasmaK_apply x).symm] at hinv
  refine hinv.congr_deriv ?_; rw [plasmaK1]; dsimp only [Pi.mul_apply, Pi.pow_apply]
  field_simp [(Real.sqrt_pos.mpr h1).ne', h1.ne']; rw [Real.sq_sqrt h1.le]; ring

private lemma hasDerivAt_plasmaK1 (P : ℝ) : HasDerivAt plasmaK1 (plasmaK2 P) P := by
  have h1 : 0 < 1 + P ^ 2 := by positivity
  have hu : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * P) P := by
    simpa using (hasDerivAt_pow 2 P).const_add 1
  have hdiv := ((hasDerivAt_id P).const_mul (-3)).div ((hu.pow 2).mul (hasDerivAt_sqrt1 P))
    (mul_ne_zero (pow_pos h1 2).ne' (Real.sqrt_pos.mpr h1).ne')
  change HasDerivAt plasmaK1 _ P at hdiv; refine hdiv.congr_deriv ?_; rw [plasmaK2]
  dsimp only [Pi.mul_apply, Pi.pow_apply, id]
  field_simp [(Real.sqrt_pos.mpr h1).ne', h1.ne']; rw [Real.sq_sqrt h1.le]; ring

private lemma hasDerivAt_plasmaK2 (P : ℝ) : HasDerivAt plasmaK2 (plasmaK3 P) P := by
  have h1 : 0 < 1 + P ^ 2 := by positivity
  have hu : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * P) P := by
    simpa using (hasDerivAt_pow 2 P).const_add 1
  have hnum : HasDerivAt (fun x : ℝ ↦ 12 * x ^ 2 - 3) (24 * P) P :=
    (((hasDerivAt_pow 2 P).const_mul 12).sub_const 3).congr_deriv (by ring)
  have hdiv := hnum.div ((hu.pow 3).mul (hasDerivAt_sqrt1 P))
    (mul_ne_zero (pow_pos h1 3).ne' (Real.sqrt_pos.mpr h1).ne')
  change HasDerivAt plasmaK2 _ P at hdiv; refine hdiv.congr_deriv ?_; rw [plasmaK3]
  dsimp only [Pi.mul_apply, Pi.pow_apply]
  field_simp [(Real.sqrt_pos.mpr h1).ne', h1.ne']; rw [Real.sq_sqrt h1.le]; ring

private lemma abs_plasmaK1_le_one (P : ℝ) : |plasmaK1 P| ≤ 1 := by
  have hden : 0 < (1 + P ^ 2) ^ 2 * Real.sqrt (1 + P ^ 2) := by positivity
  have h1 : 1 ≤ Real.sqrt (1 + P ^ 2) := by simpa [relGamma_apply] using one_le_relGamma P
  rw [plasmaK1, abs_div, abs_of_pos hden, div_le_one hden]
  have hnum : |-3 * P| ≤ (1 + P ^ 2) ^ 2 := by
    rw [abs_mul, show |-3| = (3 : ℝ) by norm_num]
    nlinarith [sq_abs P, sq_nonneg (|P| ^ 2 - 1 / 2), sq_nonneg (|P| - 1 / 2)]
  exact hnum.trans (le_mul_of_one_le_right (by positivity) h1)

private lemma abs_plasmaK_sub_le (P₁ P₂ : ℝ) : |plasmaK P₁ - plasmaK P₂| ≤ |P₁ - P₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_plasmaK x).hasDerivWithinAt)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using abs_plasmaK1_le_one x)
    convex_univ (mem_univ P₂) (mem_univ P₁)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h; exact h

private lemma abs_plasmaK2_le_three (P : ℝ) : |plasmaK2 P| ≤ 3 := by
  have hden : 0 < (1 + P ^ 2) ^ 3 * Real.sqrt (1 + P ^ 2) := by positivity
  have h1 : 1 ≤ Real.sqrt (1 + P ^ 2) := by simpa [relGamma_apply] using one_le_relGamma P
  rw [plasmaK2, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hnum : |12 * P ^ 2 - 3| ≤ 3 * (1 + P ^ 2) ^ 3 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (P ^ 2 - 1), sq_nonneg P]
  nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ (1 + P ^ 2) ^ 3) h1]

private lemma abs_plasmaK3_le_fifteen (P : ℝ) : |plasmaK3 P| ≤ 15 := by
  have hden : 0 < (1 + P ^ 2) ^ 4 * Real.sqrt (1 + P ^ 2) := by positivity
  have h1 : 1 ≤ Real.sqrt (1 + P ^ 2) := by simpa [relGamma_apply] using one_le_relGamma P
  rw [plasmaK3, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have htri : |45 * P - 60 * P ^ 3| ≤ 45 * |P| + 60 * |P| ^ 3 :=
    (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_pow]; norm_num)
  have hsos1 : 3 * |P| ≤ 1 + (9 / 4 : ℝ) * |P| ^ 2 := by nlinarith [sq_nonneg (3 * |P| - 2)]
  have hsos2 : 4 * |P| ^ 3 ≤ (3 / 2 : ℝ) * |P| ^ 2 + (8 / 3 : ℝ) * |P| ^ 4 := by
    nlinarith [mul_nonneg (abs_nonneg P) (sq_nonneg (3 - 4 * |P|))]
  have hpow : (1 + P ^ 2) ^ 4 = 1 + 4 * |P| ^ 2 + 6 * |P| ^ 4 + 4 * |P| ^ 6 + |P| ^ 8 := by
    rw [← sq_abs P]; ring
  have hnum : |45 * P - 60 * P ^ 3| ≤ 15 * (1 + P ^ 2) ^ 4 := by
    linarith [htri, hsos1, hsos2, hpow,
      (by positivity : 0 ≤ 4 * |P| ^ 6 + |P| ^ 8), sq_nonneg |P|, sq_nonneg (|P| ^ 2)]
  nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ (1 + P ^ 2) ^ 4) h1]

private lemma abs_le_pow_of_deriv {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0) {k : ℕ} {C : ℝ} (hb : ∀ t ≥ 0, |f' t| ≤ C * (k + 1 : ℝ) * t ^ k) :
    ∀ s ≥ 0, |f s| ≤ C * s ^ (k + 1) := fun s hs ↦ by
  have hmono : ∀ σ : ℝ, (∀ t ≥ 0, σ * f' t ≤ C * (k + 1 : ℝ) * t ^ k) →
      σ * f s ≤ C * s ^ (k + 1) := fun σ hσ ↦ by
    let g : ℝ → ℝ := fun t ↦ C * t ^ (k + 1) - σ * f t
    have hg_d : ∀ t ∈ interior (Ici (0 : ℝ)),
        HasDerivWithinAt g (C * (k + 1 : ℝ) * t ^ k - σ * f' t) (interior (Ici 0)) t :=
      fun t _ ↦ (((hasDerivAt_pow (k + 1) t).const_mul C).sub
        ((hf t).const_mul σ)).congr_deriv (by push_cast; ring) |>.hasDerivWithinAt
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      ((continuous_const.mul (continuous_pow (k + 1))).sub (continuous_const.mul
        (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt))).continuousOn hg_d
      fun t ht ↦ by rw [interior_Ici, mem_Ioi] at ht; linarith [hσ t ht.le]
    have hle := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    change C * (0 : ℝ) ^ (k + 1) - σ * f 0 ≤ C * s ^ (k + 1) - σ * f s at hle
    rw [hf0, zero_pow (Nat.succ_ne_zero k), mul_zero, mul_zero, sub_zero] at hle; linarith
  rw [abs_le]
  exact ⟨by linarith [hmono (-1) (fun t ht ↦ by linarith [(abs_le.mp (hb t ht)).1])],
    by linarith [hmono 1 (fun t ht ↦ by linarith [(abs_le.mp (hb t ht)).2])]⟩

private lemma taylor2_rem_bound {f f' f'' f''' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x, HasDerivAt f'' (f''' x) x) {M : ℝ} (hM : ∀ x, |f''' x| ≤ M) (x₀ x : ℝ) :
    |f x - (f x₀ + f' x₀ * (x - x₀) + (1 / 2) * f'' x₀ * (x - x₀) ^ 2)| ≤
      (M / 6) * |x - x₀| ^ 3 := by
  have bound_pos : ∀ (g g' g'' g''' : ℝ → ℝ),
      (∀ t, HasDerivAt g (g' t) t) → (∀ t, HasDerivAt g' (g'' t) t) →
      (∀ t, HasDerivAt g'' (g''' t) t) → (∀ t, |g''' t| ≤ M) → ∀ s ≥ 0,
      |g (x₀ + s) - (g x₀ + g' x₀ * s + (1 / 2) * g'' x₀ * s ^ 2)| ≤ (M / 6) * s ^ 3 := by
    intro g g' g'' g''' hg hg' hg'' hMg s hs
    let r2 : ℝ → ℝ := fun t ↦ g'' (x₀ + t) - g'' x₀
    let r1 : ℝ → ℝ := fun t ↦ g' (x₀ + t) - g' x₀ - g'' x₀ * t
    let r0 : ℝ → ℝ := fun t ↦ g (x₀ + t) - (g x₀ + g' x₀ * t + (1 / 2) * g'' x₀ * t ^ 2)
    have hr2 : ∀ t ≥ 0, |r2 t| ≤ M * t ^ 1 := abs_le_pow_of_deriv (k := 0) (C := M)
      (fun t ↦ (((hg'' (x₀ + t)).comp t ((hasDerivAt_id t).const_add x₀)).sub_const
        _).congr_deriv (by ring)) (by dsimp [r2]; simp) fun t _ ↦ by simpa using hMg (x₀ + t)
    have hr1 : ∀ t ≥ 0, |r1 t| ≤ (M / 2) * t ^ 2 := abs_le_pow_of_deriv (f' := r2) (k := 1)
      (C := M / 2) (fun t ↦ ((((hg' (x₀ + t)).comp t ((hasDerivAt_id t).const_add x₀)).sub_const
        _).sub ((hasDerivAt_id t).const_mul (g'' x₀))).congr_deriv (by dsimp [r2]; ring))
      (by dsimp [r1]; simp) fun t ht ↦ by have h := hr2 t ht; rw [pow_one] at h; push_cast; linarith
    exact abs_le_pow_of_deriv (f' := r1) (k := 2) (C := M / 6) (fun t ↦ by
      have hd := (hg (x₀ + t)).comp t ((hasDerivAt_id t).const_add x₀)
      have hlin : HasDerivAt (fun z ↦ g x₀ + g' x₀ * z + (1 / 2) * g'' x₀ * z ^ 2)
          (g' x₀ + g'' x₀ * t) t :=
        (((hasDerivAt_id t).const_mul (g' x₀)).const_add (g x₀) |>.add
          ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * g'' x₀))).congr_deriv (by ring)
      exact (hd.sub hlin).congr_deriv (by dsimp [r1]; ring))
      (by dsimp [r0]; simp) (fun t ht ↦ by have h := hr1 t ht; push_cast; linarith) s hs
  rcases le_total x₀ x with hle | hle
  · simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using
      bound_pos f f' f'' f''' hf hf' hf'' hM (x - x₀) (sub_nonneg.mpr hle)
  · have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * x₀ - s) (-1) t :=
      fun t ↦ ((hasDerivAt_id t).const_sub (2 * x₀)).congr_deriv (by ring)
    have h := bound_pos (fun t ↦ f (2 * x₀ - t)) (fun t ↦ -f' (2 * x₀ - t))
      (fun t ↦ f'' (2 * x₀ - t)) (fun t ↦ -f''' (2 * x₀ - t))
      (fun t ↦ ((hf (2 * x₀ - t)).comp t (hlin t)).congr_deriv (by ring))
      (fun t ↦ (((hf' (2 * x₀ - t)).comp t (hlin t)).neg).congr_deriv (by ring))
      (fun t ↦ ((hf'' (2 * x₀ - t)).comp t (hlin t)).congr_deriv (by ring))
      (fun t ↦ by simpa using hM (2 * x₀ - t)) (x₀ - x) (sub_nonneg.mpr hle)
    rw [show 2 * x₀ - (x₀ + (x₀ - x)) = x by ring, show 2 * x₀ - x₀ = x₀ by ring] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    calc |f x - (f x₀ + f' x₀ * (x - x₀) + 1 / 2 * f'' x₀ * (x - x₀) ^ 2)|
      _ = |f x - (f x₀ + -f' x₀ * (x₀ - x) + 1 / 2 * f'' x₀ * (x₀ - x) ^ 2)| := by ring_nf
      _ ≤ M / 6 * (x₀ - x) ^ 3 := h
      _ = M / 6 * (-(x - x₀)) ^ 3 := by rw [show -(x - x₀) = x₀ - x by ring]

private lemma taylor2_poly_err {f f' f'' f''' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x, HasDerivAt f'' (f''' x) x) {M : ℝ} (hM : ∀ x, |f''' x| ≤ M)
    {P Pm a0 a1 a2 e0 e1 e2 dP_bd : ℝ} (hP : |P - Pm| ≤ dP_bd)
    (he0 : |a0 - f Pm| ≤ e0) (he1 : |a1 - f' Pm| ≤ e1) (he2 : |a2 - f'' Pm| ≤ e2) :
    |f P - (a0 + a1 * (P - Pm) + (1 / 2) * a2 * (P - Pm) ^ 2)| ≤
      e0 + e1 * dP_bd + (1 / 2) * e2 * dP_bd ^ 2 + (M / 6) * dP_bd ^ 3 := by
  have htay := taylor2_rem_bound hf hf' hf'' hM Pm P
  set Δ := P - Pm
  have h0 : 0 ≤ dP_bd := (abs_nonneg Δ).trans hP
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have he1_nn : 0 ≤ e1 := (abs_nonneg _).trans he1
  have he2_nn : 0 ≤ e2 := (abs_nonneg _).trans he2
  have h1 : |f P - (f Pm + f' Pm * Δ + (1 / 2) * f'' Pm * Δ ^ 2)| ≤ (M / 6) * dP_bd ^ 3 :=
    htay.trans (by gcongr)
  have hhalf : |1 / 2 * (f'' Pm - a2) * Δ ^ 2| = (1 / 2) * |f'' Pm - a2| * |Δ| ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
  have hlin : |(f Pm - a0) + (f' Pm - a1) * Δ + (1 / 2) * (f'' Pm - a2) * Δ ^ 2| ≤
      |a0 - f Pm| + |a1 - f' Pm| * |Δ| + (1 / 2) * |a2 - f'' Pm| * |Δ| ^ 2 := by
    calc |(f Pm - a0) + (f' Pm - a1) * Δ + (1 / 2) * (f'' Pm - a2) * Δ ^ 2|
      _ ≤ |(f Pm - a0) + (f' Pm - a1) * Δ| + |(1 / 2) * (f'' Pm - a2) * Δ ^ 2| := abs_add_le _ _
      _ ≤ |f Pm - a0| + |(f' Pm - a1) * Δ| + |(1 / 2) * (f'' Pm - a2) * Δ ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ = |a0 - f Pm| + |a1 - f' Pm| * |Δ| + (1 / 2) * |a2 - f'' Pm| * |Δ| ^ 2 := by
          rw [abs_mul, hhalf, abs_sub_comm (f Pm), abs_sub_comm (f' Pm), abs_sub_comm (f'' Pm)]
  have h2 : |(f Pm - a0) + (f' Pm - a1) * Δ + (1 / 2) * (f'' Pm - a2) * Δ ^ 2| ≤
      e0 + e1 * dP_bd + (1 / 2) * e2 * dP_bd ^ 2 := hlin.trans (by gcongr)
  calc |f P - (a0 + a1 * Δ + (1 / 2) * a2 * Δ ^ 2)|
    _ = |(f P - (f Pm + f' Pm * Δ + (1 / 2) * f'' Pm * Δ ^ 2)) +
        ((f Pm - a0) + (f' Pm - a1) * Δ + (1 / 2) * (f'' Pm - a2) * Δ ^ 2)| := by ring_nf
    _ ≤ |f P - (f Pm + f' Pm * Δ + (1 / 2) * f'' Pm * Δ ^ 2)| +
        |(f Pm - a0) + (f' Pm - a1) * Δ + (1 / 2) * (f'' Pm - a2) * Δ ^ 2| := abs_add_le _ _
    _ ≤ (M / 6) * dP_bd ^ 3 + (e0 + e1 * dP_bd + (1 / 2) * e2 * dP_bd ^ 2) := add_le_add h1 h2
    _ = _ := by ring

private lemma approx_quot_err {a b d r s x : ℝ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hs2 : s ^ 2 = x) :
    |a - b / (d * s)| ≤ |a * d * r - b| + |b| * (|r * r - x| / 2) := by
  have hsr : |s - r| ≤ |r * r - x| / 2 := by
    have hdiff : s - r = -(r * r - x) / (r + s) := by
      rw [← hs2]; field_simp [show r + s ≠ 0 by linarith]; ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by linarith : 0 < r + s)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
  have hid : a - b / (d * s) = (a * d * r - b) / (d * r) + b * (s - r) / (d * r * s) := by
    field_simp [show d ≠ 0 by linarith, show r ≠ 0 by linarith, show s ≠ 0 by linarith]; ring
  have hdr : 1 ≤ d * r := one_le_mul_of_one_le_of_one_le hd hr
  have hdrs : 1 ≤ d * r * s := one_le_mul_of_one_le_of_one_le hdr hs
  calc |a - b / (d * s)|
    _ ≤ |(a * d * r - b) / (d * r)| + |b * (s - r) / (d * r * s)| := by
        rw [hid]; exact abs_add_le _ _
    _ = |a * d * r - b| / (d * r) + |b| * |s - r| / (d * r * s) := by
        rw [abs_div, abs_div, abs_mul b (s - r),
          abs_of_pos (by linarith : 0 < d * r), abs_of_pos (by linarith : 0 < d * r * s)]
    _ ≤ |a * d * r - b| / 1 + |b| * |s - r| / 1 := by gcongr
    _ ≤ |a * d * r - b| + |b| * (|r * r - x| / 2) := by rw [div_one, div_one]; gcongr

/-! #### Verified Centered Hermite Cubic Trajectory & Pure-`ℤ` Certificate (`N = 32`) -/

private def polyEvalZ : List ℤ → ℝ → ℝ | [], _ => 0 | a :: as, x => (a : ℝ) + x * polyEvalZ as x
private def polyBound2 : List ℤ → ℤ
  | [] => 0 | a :: as => (Int.natAbs a : ℤ) * (2 ^ (as.length + 1) : ℕ) + polyBound2 as
private def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], q => q | p, [] => p | a :: as, b :: bs => (a + b) :: polyAddZ as bs
private def polyScaleZ (c : ℤ) : List ℤ → List ℤ | [] => [] | a :: as => (c * a) :: polyScaleZ c as
private def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => [] | a :: as, q => polyAddZ (polyScaleZ a q) (0 :: polyMulZ as q)

private lemma polyEvalZ_add (p q : List ℤ) (x : ℝ) :
    polyEvalZ (polyAddZ p q) x = polyEvalZ p x + polyEvalZ q x := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyAddZ, polyEvalZ]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddZ, polyEvalZ]
    | cons b bs => simp only [polyAddZ, polyEvalZ, Int.cast_add, ih bs]; ring

private lemma polyEvalZ_scale (c : ℤ) (p : List ℤ) (x : ℝ) :
    polyEvalZ (polyScaleZ c p) x = (c : ℝ) * polyEvalZ p x := by
  induction p with
  | nil => simp [polyScaleZ, polyEvalZ]
  | cons a as ih => simp only [polyScaleZ, polyEvalZ, Int.cast_mul, ih]; ring

private lemma polyEvalZ_mul (p q : List ℤ) (x : ℝ) :
    polyEvalZ (polyMulZ p q) x = polyEvalZ p x * polyEvalZ q x := by
  induction p with
  | nil => simp [polyMulZ, polyEvalZ]
  | cons a as ih =>
    simp only [polyMulZ, polyEvalZ_add, polyEvalZ_scale, polyEvalZ, Int.cast_zero, zero_add, ih]
    ring

private lemma abs_polyEvalZ_le (p : List ℤ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |polyEvalZ p x| ≤ (polyBound2 p : ℝ) / ((2 : ℝ) ^ p.length) := by
  rw [le_div_iff₀ (by positivity)]
  induction p with
  | nil => simp [polyEvalZ, polyBound2]
  | cons a as ih =>
    simp only [polyEvalZ, polyBound2, List.length_cons, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    have htri : |(a : ℝ) + x * polyEvalZ as x| ≤ |(a : ℝ)| + (1 / 2) * |polyEvalZ as x| :=
      (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
    have hmul := mul_le_mul_of_nonneg_right htri
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (as.length + 1))
    have habs : |(a : ℝ)| = (a.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hpow : (1 / 2 : ℝ) * |polyEvalZ as x| * (2 : ℝ) ^ (as.length + 1) =
        |polyEvalZ as x| * (2 : ℝ) ^ as.length := by rw [pow_succ]; ring
    rw [habs, add_mul, hpow] at hmul; push_cast; linarith

private lemma poly_div_le_of_int {p : List ℤ} {v D : ℝ} {K C M : ℤ}
    (hv : |v| ≤ 1 / 2) (hK : 0 < (K : ℝ)) (hD : 0 < D) (hDM : (M : ℝ) = D)
    (hchk : polyBound2 p * K ≤ C * ((2 : ℤ) ^ p.length) * M) :
    |polyEvalZ p v| / D ≤ (C : ℝ) / (K : ℝ) := by
  have h1 : (polyBound2 p : ℝ) * (K : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ p.length * D := by
    rw [← hDM]; exact_mod_cast hchk
  have h2 := (abs_polyEvalZ_le p hv).trans
    (div_le_div_of_nonneg_right ((le_div_iff₀ hK).mpr h1) (by positivity))
  rw [div_le_iff₀ hD]
  calc |polyEvalZ p v| ≤ (C : ℝ) * (2 : ℝ) ^ p.length * D / (K : ℝ) / (2 : ℝ) ^ p.length := h2
    _ = (C : ℝ) / (K : ℝ) * D := by field_simp

private lemma natAbs_div_le {a : ℤ} {D M K : ℝ} (hD : 0 < D) (hK : 0 < K)
    (h : (a.natAbs : ℝ) * K ≤ M * D) : |(a : ℝ)| / D ≤ M / K := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, div_le_iff₀ hD]
  calc (a.natAbs : ℝ) = (a.natAbs : ℝ) * K / K := by field_simp
    _ ≤ (M * D) / K := div_le_div_of_nonneg_right h hK.le
    _ = M / K * D := by ring

private lemma approx_quot_int_bound {a b d r s x : ℝ} {z : ℤ} {den M B : ℝ}
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hs : 1 ≤ s) (hs2 : s ^ 2 = x)
    (hden : 0 < den) (hdiff : a * d * r - b = (z : ℝ) / den)
    (hz : (z.natAbs : ℝ) * 1000000 ≤ M * den) (hb : |b| ≤ B)
    (herr : |r * r - x| / 2 ≤ 1 / 1000000) :
    |a - b / (d * s)| ≤ (M + B) / 1000000 := by
  have h1 := natAbs_div_le hden (by norm_num : (0 : ℝ) < 1000000) hz
  rw [← abs_of_pos hden, ← abs_div, ← hdiff] at h1
  have hq := approx_quot_err (a := a) (b := b) hd hr hs hs2
  have hmul := mul_le_mul hb herr (by positivity) ((abs_nonneg b).trans hb)
  linarith

private lemma midpoint_bounds {p0 rm Vm Km dKm ddKm : ℤ}
    (hrm1 : (1000000 : ℤ) ≤ rm) (hp0_bd : (p0.natAbs : ℤ) * 4 ≤ 5 * 256000000)
    (herr_rm : ((65536 * rm * rm - (256000000 * 256000000 + p0 * p0)).natAbs : ℤ) * 1000000 ≤
      2 * 256000000 * 256000000)
    (htV : ((256 * Vm * rm - p0 * 1000000).natAbs : ℤ) * 1000000 ≤ 256 * 1000000 * 1000000)
    (htK : ((Km * (256000000 * 256000000 + p0 * p0) * rm -
      1000000 * 1000000 * 256000000 * 256000000).natAbs : ℤ) * 1000000 ≤
      2 * 1000000 * 1000000 * 256000000 * 256000000)
    (htdK : ((dKm * (256000000 * 256000000 + p0 * p0) * (256000000 * 256000000 + p0 * p0) * rm +
      3 * p0 * 1000000 * 1000000 * 256000000 * 256000000 * 256000000).natAbs : ℤ) * 1000000 ≤
      5 * 1000000 * 1000000 * 256000000 ^ 4)
    (htddK : ((ddKm * (256000000 * 256000000 + p0 * p0) ^ 3 * rm - 1000000 * 1000000 *
      256000000 ^ 4 * (12 * p0 * p0 - 3 * 256000000 * 256000000)).natAbs : ℤ) * 1000000 ≤
      10 * 1000000 * 1000000 * 256000000 ^ 6) :
    let Pm : ℝ := (p0 : ℝ) / 256000000
    |Pm| ≤ 5 / 4 ∧ |(Vm : ℝ) / 1000000 - relVel Pm| ≤ 3 / 1000000 ∧
      |(Km : ℝ) / 1000000 - plasmaK Pm| ≤ 3 / 1000000 ∧
      |(dKm : ℝ) / 1000000 - plasmaK1 Pm| ≤ 9 / 1000000 ∧
      |(ddKm : ℝ) / 1000000 - plasmaK2 Pm| ≤ 26 / 1000000 := by
  set D : ℝ := 1000000; set A : ℝ := 256000000; set Pm : ℝ := (p0 : ℝ) / A
  set x_num : ℤ := 256000000 * 256000000 + p0 * p0
  have hPm_bd : |Pm| ≤ 5 / 4 := by
    rw [show |Pm| = |(p0 : ℝ)| / A by
      dsimp only [Pm]; rw [abs_div, abs_of_pos (by norm_num [A] : 0 < A)]]
    exact natAbs_div_le (by norm_num [A]) (by norm_num)
      ((by exact_mod_cast hp0_bd : (p0.natAbs : ℝ) * 4 ≤ 5 * 256000000).trans_eq (by dsimp [A]))
  have hs_ge1 : 1 ≤ Real.sqrt (1 + Pm ^ 2) := by
    simpa [relGamma_apply] using one_le_relGamma Pm
  have hx_eq : (x_num : ℝ) = A ^ 2 + (p0 : ℝ) ^ 2 := by dsimp [x_num, A]; push_cast; ring
  have hs2 : Real.sqrt (1 + Pm ^ 2) ^ 2 = (x_num : ℝ) / A ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hx_eq]; dsimp only [Pm]
    field_simp [show A ≠ 0 by norm_num [A]]
  have hx1 : 1 ≤ (x_num : ℝ) / A ^ 2 := by
    rw [hx_eq, le_div_iff₀ (by positivity : 0 < A ^ 2), one_mul]; linarith [sq_nonneg (p0 : ℝ)]
  have hrm1R : 1 ≤ (rm : ℝ) / D := by
    rw [le_div_iff₀ (by norm_num [D]), one_mul]; exact (by exact_mod_cast hrm1 : (1000000 : ℝ) ≤ rm)
  have herr : |(rm : ℝ) / D * ((rm : ℝ) / D) - (x_num : ℝ) / A ^ 2| / 2 ≤ 1 / 1000000 := by
    have h := natAbs_div_le (a := 65536 * rm * rm - x_num) (D := A ^ 2) (M := 2) (K := 1000000)
      (by positivity) (by norm_num)
      ((by exact_mod_cast herr_rm :
        ((65536 * rm * rm - x_num).natAbs : ℝ) * 1000000 ≤ 2 * 256000000 * 256000000).trans_eq
        (by dsimp [A]; norm_num))
    rw [show (rm : ℝ) / D * ((rm : ℝ) / D) - (x_num : ℝ) / A ^ 2 =
        ((65536 * rm * rm - x_num : ℤ) : ℝ) / A ^ 2 by push_cast [D, A]; ring,
      abs_div, abs_of_pos (by positivity : 0 < A ^ 2)]; linarith
  have hx_s : (x_num : ℝ) / A ^ 2 = 1 + Pm ^ 2 := hs2.symm.trans (Real.sq_sqrt (by positivity))
  have he_V : |(Vm : ℝ) / D - relVel Pm| ≤ 3 / 1000000 := by
    rw [relVel_apply]
    have h := approx_quot_int_bound (a := (Vm : ℝ) / D) (b := Pm) (d := 1) (r := (rm : ℝ) / D)
      (s := Real.sqrt (1 + Pm ^ 2)) (x := (x_num : ℝ) / A ^ 2) (z := 256 * Vm * rm - p0 * 1000000)
      (den := 256 * D ^ 2) (M := 1) (B := 5 / 4) le_rfl hrm1R hs_ge1 hs2 (by positivity)
      (by push_cast [D, A, Pm]; ring)
      ((by exact_mod_cast htV :
        ((256 * Vm * rm - p0 * 1000000).natAbs : ℝ) * 1000000 ≤ 256 * 1000000 * 1000000).trans_eq
        (by dsimp [D]; norm_num)) hPm_bd herr
    rw [one_mul] at h; linarith
  have he_K : |(Km : ℝ) / D - plasmaK Pm| ≤ 3 / 1000000 := by
    rw [plasmaK_apply]
    have h := approx_quot_int_bound (a := (Km : ℝ) / D) (b := 1) (d := (x_num : ℝ) / A ^ 2)
      (r := (rm : ℝ) / D) (s := Real.sqrt (1 + Pm ^ 2)) (x := (x_num : ℝ) / A ^ 2)
      (z := Km * x_num * rm - 1000000 * 1000000 * 256000000 * 256000000) (den := D ^ 2 * A ^ 2)
      (M := 2) (B := 1) hx1 hrm1R hs_ge1 hs2 (by positivity) (by push_cast [D, A]; ring)
      ((by exact_mod_cast htK :
        ((Km * x_num * rm - 1000000 * 1000000 * 256000000 * 256000000).natAbs : ℝ) * 1000000 ≤
          2 * 1000000 * 1000000 * 256000000 * 256000000).trans_eq (by dsimp [D, A]; norm_num))
      (by norm_num) herr
    rw [hx_s, one_div] at h; linarith
  have he_dK : |(dKm : ℝ) / D - plasmaK1 Pm| ≤ 9 / 1000000 := by
    rw [plasmaK1]
    have h := approx_quot_int_bound (a := (dKm : ℝ) / D) (b := -3 * Pm)
      (d := ((x_num : ℝ) / A ^ 2) ^ 2) (r := (rm : ℝ) / D) (s := Real.sqrt (1 + Pm ^ 2))
      (x := (x_num : ℝ) / A ^ 2)
      (z := dKm * x_num * x_num * rm + 3 * p0 * 1000000 * 1000000 * 256000000 * 256000000 *
        256000000) (den := D ^ 2 * A ^ 4) (M := 5) (B := 15 / 4) (one_le_pow₀ hx1) hrm1R hs_ge1
      hs2 (by positivity) (by push_cast [D, A, Pm]; ring)
      ((by exact_mod_cast htdK :
        ((dKm * x_num * x_num * rm + 3 * p0 * 1000000 * 1000000 * 256000000 * 256000000 *
          256000000).natAbs : ℝ) * 1000000 ≤ 5 * 1000000 * 1000000 * 256000000 ^ 4).trans_eq
        (by dsimp [D, A]; norm_num))
      (by rw [abs_mul, show |(-3 : ℝ)| = 3 by norm_num]; linarith) herr
    rw [hx_s] at h; linarith
  have he_ddK : |(ddKm : ℝ) / D - plasmaK2 Pm| ≤ 26 / 1000000 := by
    rw [plasmaK2]
    have hPm_sq : Pm ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs Pm]; exact pow_le_pow_left₀ (abs_nonneg _) hPm_bd 2
    have h12P : |12 * Pm ^ 2 - 3| ≤ 16 := by rw [abs_le]; constructor <;> linarith [sq_nonneg Pm]
    have h := approx_quot_int_bound (a := (ddKm : ℝ) / D) (b := 12 * Pm ^ 2 - 3)
      (d := ((x_num : ℝ) / A ^ 2) ^ 3) (r := (rm : ℝ) / D) (s := Real.sqrt (1 + Pm ^ 2))
      (x := (x_num : ℝ) / A ^ 2)
      (z := ddKm * x_num ^ 3 * rm - 1000000 * 1000000 * 256000000 ^ 4 *
        (12 * p0 * p0 - 3 * 256000000 * 256000000)) (den := D ^ 2 * A ^ 6) (M := 10) (B := 16)
      (one_le_pow₀ hx1) hrm1R hs_ge1 hs2 (by positivity) (by push_cast [D, A, Pm]; ring)
      ((by exact_mod_cast htddK :
        ((ddKm * x_num ^ 3 * rm - 1000000 * 1000000 * 256000000 ^ 4 *
          (12 * p0 * p0 - 3 * 256000000 * 256000000)).natAbs : ℝ) * 1000000 ≤
          10 * 1000000 * 1000000 * 256000000 ^ 6).trans_eq (by dsimp [D, A]; norm_num)) h12P herr
    rw [hx_s] at h; linarith
  exact ⟨hPm_bd, he_V, he_K, he_dK, he_ddK⟩

private def nodesData : List ℤ := [
  1000000, -500000, 1000000, -400000, 707107, -141421, 1043745, -432983, 986589, -436874, 722076,
  -144651, 1081145, -364702, 972877, -472476, 734119, -147920, 1112095, -295416, 958845, -506778,
  743588, -151492, 1136511, -225351, 944455, -539748, 750756, -155585, 1154330, -154714, 929650,
  -571351, 755825, -160390, 1165508, -83695, 914354, -601543, 758937, -166088, 1170017, -12472,
  898475, -630274, 760178, -172862, 1167846, 58781, 881903, -657485, 759581, -180906, 1159000,
  129891, 864509, -683105, 757131, -190437, 1143501, 200683, 846142, -707050, 752760, -201702,
  1121387, 270970, 826627, -729221, 746347, -214988, 1092716, 340554, 805758, -749500, 737711,
  -230626, 1057562, 409214, 783299, -767751, 726605, -248998, 1016025, 476705, 758972, -783811,
  712705, -270537, 968226, 542746, 732459, -797490, 695601, -295717, 914315, 607014, 703396,
  -808567, 674781, -325025, 854478, 669132, 671374, -816784, 649622, -358912, 788934, 728659,
  635947, -821843, 619383, -397691, 717951, 785081, 596653, -823403, 583208, -441366, 641847,
  837796, 553054, -821081, 540156, -489383, 561001, 886115, 504803, -814455, 489268, -540277,
  475862, 929262, 451748, -803081, 429692, -591272, 386953, 966393, 394072, -786513, 360877,
  -637985, 294879, 996637, 332444, -764345, 282838, -674486, 200325, 1019162, 268135, -736262,
  196422, -694066, 104049, 1033262, 203022, -702095, 103491, -690845, 6867, 1038451, 139412,
  -661875, 6867, -661828, -90375, 1034542, 79696, -615857, -90009, -608388, -186829, 1021676,
  25928, -564505, -183651, -536188, -281673, 1000301, -20509, -508448, -271123, -453429, -374141,
  971097, -59021, -448408, -350418, -368406, -463535, 934885, -89720, -385127, -420551, -287615 ]

private def midsData : List ℤ := [
  1430325, 714983, 341740, -512482, 779755, 1459620, 728440, 321574, -481455, 748561, 1484708,
  739157, 305546, -456346, 720121, 1505292, 747446, 293182, -436735, 696127, 1521146, 753543,
  284111, -422226, 677454, 1532104, 757619, 278058, -412495, 664516, 1538057, 759788, 274842,
  -407309, 657492, 1538946, 760109, 274366, -406541, 656444, 1534761, 758591, 276616, -410171,
  661380, 1525545, 755192, 281660, -418291, 672260, 1511389, 749819, 289649, -431095, 688958,
  1492437, 742321, 300823, -448878, 711160, 1468896, 732485, 315520, -472015, 738185, 1441035,
  720027, 334177, -500925, 768680, 1409202, 704583, 357339, -535995, 800126, 1373830, 685692,
  385657, -577455, 828073, 1335457, 662788, 419866, -625138, 845010, 1294738, 635189, 460738,
  -678104, 838824, 1252467, 602095, 508981, -734043, 790975, 1209588, 562602, 565051, -788448,
  675008, 1167216, 515749, 628850, -833595, 456941, 1126630, 460610, 699287, -857687, 100502,
  1089260, 396455, 773758, -844867, -418904, 1056629, 322980, 847680, -777332, -1089723, 1030261,
  240586, 914447, -640622, -1836563, 1011539, 150614, 966167, -431576, -2511449, 1001540, 55433,
  995394, -165280, -2931267, 1000873, -41763, 997385, 124853, -2960887, 1009580, -137436, 971801,
  396879, -2590196, 1027128, -228308, 922841, 615382, -1940285, 1052496, -311877, 857707, 762470,
  -1193159, 1084334, -386654, 784351, 839056, -505306 ]

private def nAt (i k : ℕ) : ℤ := nodesData.getD (6 * i + k) 0
private def mAt (i k : ℕ) : ℤ := midsData.getD (5 * i + k) 0

private lemma nAt_0 :
    (nAt 0 0, nAt 0 1, nAt 0 2, nAt 0 3) = (1000000, -500000, 1000000, -400000) := by decide
private lemma nAt_32_2 : nAt 32 2 = -89720 := by decide

private def hermZ (y0 y1 s0 s1 : ℤ) : List ℤ :=
  [128 * (y0 + y1) + 3 * (s0 - s1), 384 * (y1 - y0) - 6 * (s0 + s1),
    12 * (s1 - s0), 512 * (y0 - y1) + 24 * (s0 + s1)]

private def hermDerivZ (y0 y1 s0 s1 : ℤ) : List ℤ :=
  [64 * (y1 - y0) - (s0 + s1), 4 * (s1 - s0), 256 * (y0 - y1) + 12 * (s0 + s1)]

private def checkInt (i : ℕ) : Bool :=
  let D : ℤ := 1000000; let A : ℤ := 256000000
  let cP := hermZ (nAt i 0) (nAt (i + 1) 0) (-nAt i 1) (-nAt (i + 1) 1)
  let dpP := hermDerivZ (nAt i 0) (nAt (i + 1) 0) (-nAt i 1) (-nAt (i + 1) 1)
  let cE := hermZ (nAt i 1) (nAt (i + 1) 1) (nAt i 4) (nAt (i + 1) 4)
  let dpE := hermDerivZ (nAt i 1) (nAt (i + 1) 1) (nAt i 4) (nAt (i + 1) 4)
  let cq := hermZ (nAt i 2) (nAt (i + 1) 2) (nAt i 5) (nAt (i + 1) 5)
  let dpq := hermDerivZ (nAt i 2) (nAt (i + 1) 2) (nAt i 5) (nAt (i + 1) 5)
  let cpb := hermZ (nAt i 3) (nAt (i + 1) 3) (-(nAt i 2 - 600000)) (-(nAt (i + 1) 2 - 600000))
  let dppb :=
    hermDerivZ (nAt i 3) (nAt (i + 1) 3) (-(nAt i 2 - 600000)) (-(nAt (i + 1) 2 - 600000))
  let rm := mAt i 0; let Vm := mAt i 1; let Km := mAt i 2; let dKm := mAt i 3; let ddKm := mAt i 4
  let p0 := cP.headD 0; let deltaP := 0 :: cP.tail; let deltaP2 := polyMulZ deltaP deltaP
  let x_num := A * A + p0 * p0
  let Vpoly := polyAddZ (polyScaleZ (2 * A * A) [Vm])
    (polyAddZ (polyScaleZ (2 * A * Km) deltaP) (polyScaleZ dKm deltaP2))
  let Kpoly := polyAddZ (polyScaleZ (2 * A * A) [Km])
    (polyAddZ (polyScaleZ (2 * A * dKm) deltaP) (polyScaleZ ddKm deltaP2))
  let p1 := polyAddZ (polyScaleZ 64 dpP) cE
  let pE := polyAddZ (polyScaleZ (A * A / 2) dpE) (polyScaleZ (-1) Vpoly)
  let pq := polyAddZ (polyScaleZ (A * A * A / 2) dpq) (polyScaleZ (-1) (polyMulZ Kpoly cpb))
  let p4 := polyAddZ (polyScaleZ 64 dppb) (polyAddZ cq [-3 * A / 5])
  decide (1000000 ≤ rm) && decide ((p0.natAbs : ℤ) * 4 ≤ 5 * A) &&
    decide (((65536 * rm * rm - x_num).natAbs : ℤ) * 1000000 ≤ 2 * A * A) &&
    decide (((256 * Vm * rm - p0 * D).natAbs : ℤ) * 1000000 ≤ 256 * D * D) &&
    decide (((Km * x_num * rm - D * D * A * A).natAbs : ℤ) * 1000000 ≤ 2 * D * D * A * A) &&
    decide (((dKm * x_num * x_num * rm + 3 * p0 * D * D * A * A * A).natAbs : ℤ) * 1000000 ≤
      5 * D * D * A ^ 4) &&
    decide (((ddKm * x_num ^ 3 * rm - D * D * A ^ 4 * (12 * p0 * p0 - 3 * A * A)).natAbs : ℤ) *
      1000000 ≤ 10 * D * D * A ^ 6) &&
    decide (polyBound2 deltaP * 1000 ≤ 49 * ((2 : ℤ) ^ deltaP.length) * A) &&
    decide (polyBound2 cpb * 100 ≤ 83 * ((2 : ℤ) ^ cpb.length) * A) &&
    decide (polyBound2 p1 * 100000 ≤ 17 * ((2 : ℤ) ^ p1.length) * A) &&
    decide (polyBound2 pE * 1000000 ≤ 105 * ((2 : ℤ) ^ pE.length) * (2 * D * A * A)) &&
    decide (polyBound2 pq * 1000000 ≤ 315 * ((2 : ℤ) ^ pq.length) * (2 * D * A * A * A)) &&
    decide (polyBound2 p4 * 100000 ≤ 50 * ((2 : ℤ) ^ p4.length) * A)

private def checkRange : ℕ → Bool | 0 => true | k + 1 => checkInt k && checkRange k
private lemma checkRange_ok : checkRange 32 = true := by decide

private lemma checkInt_of_lt {i : ℕ} (hi : i < 32) : checkInt i = true := by
  have h : ∀ n, checkRange n = true → ∀ j < n, checkInt j = true := fun n hn j hj ↦ by
    induction n with | zero => omega | succ n ih =>
      simp only [checkRange, Bool.and_eq_true] at hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl; exacts [ih hn.2 hlt, hn.1]
  exact h 32 checkRange_ok i hi

private lemma hermZ_endpoints (y0 y1 s0 s1 : ℤ) :
    polyEvalZ (hermZ y0 y1 s0 s1) (-1 / 2) / (256000000 : ℝ) = (y0 : ℝ) / 1000000 ∧
      polyEvalZ (hermZ y0 y1 s0 s1) (1 / 2) / (256000000 : ℝ) = (y1 : ℝ) / 1000000 := by
  simp only [hermZ, polyEvalZ]; constructor <;> (push_cast; ring)

private lemma hasDerivAt_hermZ (y0 y1 s0 s1 : ℤ) (t0 t : ℝ) :
    HasDerivAt (fun s ↦ polyEvalZ (hermZ y0 y1 s0 s1) ((s - t0) / (3 / 32 : ℝ) - 1 / 2) /
        (256000000 : ℝ))
      (polyEvalZ (hermDerivZ y0 y1 s0 s1) ((t - t0) / (3 / 32 : ℝ) - 1 / 2) / (4000000 : ℝ)) t := by
  let v : ℝ → ℝ := fun s ↦ (s - t0) / (3 / 32 : ℝ) - 1 / 2
  have hv : HasDerivAt v ((3 / 32 : ℝ)⁻¹) t :=
    ((((hasDerivAt_id t).sub_const t0).div_const (3 / 32 : ℝ)).sub_const (1 / 2)).congr_deriv
      (by ring)
  simp only [hermZ, hermDerivZ, polyEvalZ]
  set c0 : ℝ := ((128 * (y0 + y1) + 3 * (s0 - s1) : ℤ) : ℝ)
  set c1 : ℝ := ((384 * (y1 - y0) - 6 * (s0 + s1) : ℤ) : ℝ)
  set c2 : ℝ := ((12 * (s1 - s0) : ℤ) : ℝ)
  set c3 : ℝ := ((512 * (y0 - y1) + 24 * (s0 + s1) : ℤ) : ℝ)
  have hpoly : HasDerivAt (fun x : ℝ ↦ (c0 + x * (c1 + x * (c2 + x * (c3 + x * 0)))) / 256000000)
      ((c1 + 2 * c2 * v t + 3 * c3 * v t ^ 2) / 256000000) (v t) := by
    have hsum := (((hasDerivAt_const (v t) c0).add ((hasDerivAt_id (v t)).const_mul c1)).add
      ((hasDerivAt_pow 2 (v t)).const_mul c2)).add ((hasDerivAt_pow 3 (v t)).const_mul c3)
    refine ((hsum.div_const 256000000).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_))
      |>.congr_deriv (by ring)
    dsimp only [Pi.add_apply, id]; ring
  refine (hpoly.comp t hv).congr_deriv ?_; push_cast [c1, c2, c3, v]; ring

private def pieceVal (i : ℕ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let v := (t - (i : ℝ) * (3 / 32 : ℝ)) / (3 / 32 : ℝ) - 1 / 2
  ( polyEvalZ (hermZ (nAt i 0) (nAt (i + 1) 0) (-nAt i 1) (-nAt (i + 1) 1)) v / 256000000,
    polyEvalZ (hermZ (nAt i 1) (nAt (i + 1) 1) (nAt i 4) (nAt (i + 1) 4)) v / 256000000,
    polyEvalZ (hermZ (nAt i 2) (nAt (i + 1) 2) (nAt i 5) (nAt (i + 1) 5)) v / 256000000,
    polyEvalZ (hermZ (nAt i 3) (nAt (i + 1) 3) (-(nAt i 2 - 600000))
      (-(nAt (i + 1) 2 - 600000))) v / 256000000 )

private def pieceDeriv (i : ℕ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let v := (t - (i : ℝ) * (3 / 32 : ℝ)) / (3 / 32 : ℝ) - 1 / 2
  ( polyEvalZ (hermDerivZ (nAt i 0) (nAt (i + 1) 0) (-nAt i 1) (-nAt (i + 1) 1)) v / 4000000,
    polyEvalZ (hermDerivZ (nAt i 1) (nAt (i + 1) 1) (nAt i 4) (nAt (i + 1) 4)) v / 4000000,
    polyEvalZ (hermDerivZ (nAt i 2) (nAt (i + 1) 2) (nAt i 5) (nAt (i + 1) 5)) v / 4000000,
    polyEvalZ (hermDerivZ (nAt i 3) (nAt (i + 1) 3) (-(nAt i 2 - 600000))
      (-(nAt (i + 1) 2 - 600000))) v / 4000000 )

private def nodeVec (i : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  ((nAt i 0 : ℝ) / 1000000, (nAt i 1 : ℝ) / 1000000,
    (nAt i 2 : ℝ) / 1000000, (nAt i 3 : ℝ) / 1000000)

private def numSol (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if t < 0 then nodeVec 0 else if 3 ≤ t then nodeVec 32
  else pieceVal (min (Nat.floor (t / (3 / 32 : ℝ))) 31) t

private def numDeriv (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  pieceDeriv (min (Nat.floor (t / (3 / 32 : ℝ))) 31) t

private lemma pieceVal_continuous (i : ℕ) : Continuous (pieceVal i) := by
  have hc : ∀ y0 y1 s0 s1 : ℤ, Continuous fun t : ℝ ↦
      polyEvalZ (hermZ y0 y1 s0 s1) ((t - (i : ℝ) * (3 / 32 : ℝ)) / (3 / 32 : ℝ) - 1 / 2) /
        256000000 :=
    fun y0 y1 s0 s1 ↦ continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_hermZ y0 y1 s0 s1 ((i : ℝ) * (3 / 32 : ℝ)) t).continuousAt
  exact (hc _ _ _ _).prodMk ((hc _ _ _ _).prodMk ((hc _ _ _ _).prodMk (hc _ _ _ _)))

private lemma pieceVal_endpoints (i : ℕ) :
    pieceVal i ((i : ℝ) * (3 / 32 : ℝ)) = nodeVec i ∧
      pieceVal i (((i + 1 : ℕ) : ℝ) * (3 / 32 : ℝ)) = nodeVec (i + 1) := by
  have hL : ((i : ℝ) * (3 / 32 : ℝ) - (i : ℝ) * (3 / 32 : ℝ)) / (3 / 32 : ℝ) - 1 / 2 = -1 / 2 := by
    norm_num
  have hR : ((((i + 1 : ℕ) : ℝ) * (3 / 32 : ℝ)) - (i : ℝ) * (3 / 32 : ℝ)) / (3 / 32 : ℝ) - 1 / 2 =
      1 / 2 := by push_cast; ring
  dsimp only [pieceVal, nodeVec]; constructor
  · rw [hL, (hermZ_endpoints _ _ _ _).1, (hermZ_endpoints _ _ _ _).1,
      (hermZ_endpoints _ _ _ _).1, (hermZ_endpoints _ _ _ _).1]
  · rw [hR, (hermZ_endpoints _ _ _ _).2, (hermZ_endpoints _ _ _ _).2,
      (hermZ_endpoints _ _ _ _).2, (hermZ_endpoints _ _ _ _).2]

private lemma numSol_eq_pieceVal {i : ℕ} (hi : i < 32) {t : ℝ}
    (ht1 : (i : ℝ) * (3 / 32 : ℝ) ≤ t) (ht2 : t < ((i + 1 : ℕ) : ℝ) * (3 / 32 : ℝ)) :
    numSol t = pieceVal i t := by
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1
  have ht3 : t < 3 := lt_of_lt_of_le ht2 (by
    have hle : ((i + 1 : ℕ) : ℝ) ≤ 32 := by exact_mod_cast hi
    nlinarith)
  have hfl : Nat.floor (t / (3 / 32 : ℝ)) = i := by
    rw [Nat.floor_eq_iff (div_nonneg ht0 (by norm_num))]
    exact ⟨(le_div_iff₀ (by norm_num)).mpr ht1,
      (div_lt_iff₀ (by norm_num)).mpr (by simpa using ht2)⟩
  rw [numSol, ite_eq_right (not_lt.mpr ht0), ite_eq_right (not_le.mpr ht3),
    show min (Nat.floor (t / (3 / 32 : ℝ))) 31 = i by rw [hfl]; omega]

private lemma numSol_continuousOn : ContinuousOn numSol (Icc 0 3) := by
  have hseg : ∀ k : ℕ, k ≤ 32 → ContinuousOn numSol (Icc 0 ((k : ℝ) * (3 / 32 : ℝ))) := by
    intro k hk; induction k with
    | zero => simp [continuousOn_singleton]
    | succ k ih =>
      have hk32 : k < 32 := hk
      have heq_on : EqOn numSol (pieceVal k)
          (Icc ((k : ℝ) * (3 / 32 : ℝ)) (((k + 1 : ℕ) : ℝ) * (3 / 32 : ℝ))) := by
        rintro t ⟨ht1, ht2⟩
        rcases eq_or_lt_of_le ht2 with rfl | ht_lt
        · rw [(pieceVal_endpoints k).2]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq31
          · rw [numSol_eq_pieceVal (Nat.succ_lt_succ hlt) le_rfl (by push_cast; linarith),
              (pieceVal_endpoints (k + 1)).1]
          · rw [heq31, show (((31 + 1 : ℕ) : ℝ) * (3 / 32 : ℝ)) = 3 by norm_num,
              numSol, ite_eq_right (by norm_num)]; simp only [le_rfl, ↓reduceIte]
        · exact numSol_eq_pieceVal hk32 ht1 ht_lt
      have hunion : Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) * (3 / 32 : ℝ)) =
          Icc 0 ((k : ℝ) * (3 / 32 : ℝ)) ∪
            Icc ((k : ℝ) * (3 / 32 : ℝ)) (((k + 1 : ℕ) : ℝ) * (3 / 32 : ℝ)) := by
        symm; exact Icc_union_Icc_eq_Icc (by positivity) (by push_cast; linarith)
      push_cast at hunion ⊢; rw [hunion]
      exact (ih hk32.le).union_of_isClosed ((pieceVal_continuous k).continuousOn.congr
        (by push_cast at heq_on; exact heq_on)) isClosed_Icc isClosed_Icc
  simpa [show (32 : ℝ) * (3 / 32 : ℝ) = 3 by norm_num] using hseg 32 le_rfl

private lemma numSol_interval_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 3) :
    let i := Nat.floor (t / (3 / 32 : ℝ))
    i < 32 ∧ (i : ℝ) * (3 / 32 : ℝ) ≤ t ∧ t < ((i + 1 : ℕ) : ℝ) * (3 / 32 : ℝ) ∧
      Ico t (((i + 1 : ℕ) : ℝ) * (3 / 32 : ℝ)) ∈ 𝓝[Ici t] t := by
  set i := Nat.floor (t / (3 / 32 : ℝ))
  have hi : i < 32 := by
    rw [Nat.floor_lt (div_nonneg ht.1 (by norm_num))]
    exact (div_lt_iff₀ (by norm_num)).mpr (by norm_num; exact ht.2)
  have hlo : (i : ℝ) * (3 / 32 : ℝ) ≤ t :=
    (le_div_iff₀ (by norm_num)).mp (Nat.floor_le (div_nonneg ht.1 (by norm_num)))
  have hhi : t < ((i + 1 : ℕ) : ℝ) * (3 / 32 : ℝ) := by
    push_cast; exact (div_lt_iff₀ (by norm_num)).mp (Nat.lt_floor_add_one _)
  exact ⟨hi, hlo, hhi, inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds hhi)⟩

private lemma numSol_hasDerivWithinAt_PE {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 3) :
    HasDerivWithinAt (fun s ↦ ((numSol s).1, (numSol s).2.1))
      ((numDeriv t).1, (numDeriv t).2.1) (Ici t) t := by
  obtain ⟨hi, hlo, hhi, hnhd⟩ := numSol_interval_mem ht
  set i := Nat.floor (t / (3 / 32 : ℝ))
  rw [numDeriv, show min i 31 = i by omega]
  have hd := ((hasDerivAt_hermZ (nAt i 0) (nAt (i + 1) 0) (-nAt i 1) (-nAt (i + 1) 1)
    ((i : ℝ) * (3 / 32 : ℝ)) t).prodMk (hasDerivAt_hermZ (nAt i 1) (nAt (i + 1) 1)
      (nAt i 4) (nAt (i + 1) 4) ((i : ℝ) * (3 / 32 : ℝ)) t)).hasDerivWithinAt (s := Ici t)
  change HasDerivWithinAt (fun s ↦ ((pieceVal i s).1, (pieceVal i s).2.1))
    ((pieceDeriv i t).1, (pieceDeriv i t).2.1) (Ici t) t at hd
  exact hd.congr_of_eventuallyEq
    (Filter.mem_of_superset hnhd fun s hs ↦ by
      change ((numSol s).1, (numSol s).2.1) = ((pieceVal i s).1, (pieceVal i s).2.1)
      rw [numSol_eq_pieceVal hi (hlo.trans hs.1) hs.2])
    (by rw [numSol_eq_pieceVal hi hlo hhi])

private lemma numSol_hasDerivWithinAt_qp {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 3) :
    HasDerivWithinAt (fun s ↦ ((numSol s).2.2.1, (numSol s).2.2.2))
      ((numDeriv t).2.2.1, (numDeriv t).2.2.2) (Ici t) t := by
  obtain ⟨hi, hlo, hhi, hnhd⟩ := numSol_interval_mem ht
  set i := Nat.floor (t / (3 / 32 : ℝ))
  rw [numDeriv, show min i 31 = i by omega]
  have hd := ((hasDerivAt_hermZ (nAt i 2) (nAt (i + 1) 2) (nAt i 5) (nAt (i + 1) 5)
    ((i : ℝ) * (3 / 32 : ℝ)) t).prodMk (hasDerivAt_hermZ (nAt i 3) (nAt (i + 1) 3)
      (-(nAt i 2 - 600000)) (-(nAt (i + 1) 2 - 600000))
      ((i : ℝ) * (3 / 32 : ℝ)) t)).hasDerivWithinAt (s := Ici t)
  change HasDerivWithinAt (fun s ↦ ((pieceVal i s).2.2.1, (pieceVal i s).2.2.2))
    ((pieceDeriv i t).2.2.1, (pieceDeriv i t).2.2.2) (Ici t) t at hd
  exact hd.congr_of_eventuallyEq
    (Filter.mem_of_superset hnhd fun s hs ↦ by
      change ((numSol s).2.2.1, (numSol s).2.2.2) = ((pieceVal i s).2.2.1, (pieceVal i s).2.2.2)
      rw [numSol_eq_pieceVal hi (hlo.trans hs.1) hs.2])
    (by rw [numSol_eq_pieceVal hi hlo hhi])

private lemma numSol_residuals {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 3) :
    dist ((numDeriv t).1, (numDeriv t).2.1) (-(numSol t).2.1, relVel (numSol t).1) ≤
        (17 / 100000 : ℝ) ∧
      dist ((numDeriv t).2.2.1, (numDeriv t).2.2.2)
          (plasmaK (numSol t).1 * (numSol t).2.2.2, -((numSol t).2.2.1 - 3 / 5)) ≤
        (57 / 100000 : ℝ) ∧
      |(numSol t).2.2.2| ≤ (83 / 100 : ℝ) := by
  obtain ⟨hi, hlo, hhi, _⟩ := numSol_interval_mem ht
  set i := Nat.floor (t / (3 / 32 : ℝ))
  rw [numSol_eq_pieceVal hi hlo hhi, numDeriv, show min i 31 = i by omega]
  set v : ℝ := (t - (i : ℝ) * (3 / 32 : ℝ)) / (3 / 32 : ℝ) - 1 / 2
  have hv_bd : |v| ≤ 1 / 2 := by
    have h1 : 0 ≤ (t - (i : ℝ) * (3 / 32 : ℝ)) / (3 / 32 : ℝ) :=
      div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
    have h2 : (t - (i : ℝ) * (3 / 32 : ℝ)) / (3 / 32 : ℝ) ≤ 1 :=
      (div_le_one (by norm_num)).mpr (by push_cast at hhi; linarith)
    rw [abs_le]; dsimp only [v]; constructor <;> linarith
  have hchk := checkInt_of_lt hi
  simp only [checkInt, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrm1, hp0_bd⟩, herr_rm⟩, htV⟩, htK⟩, htdK⟩, htddK⟩, hdP_chk⟩,
    hpb_chk⟩, hr1_chk⟩, hresE_chk⟩, hresq_chk⟩, hr4_chk⟩
  set D : ℝ := 1000000; set A : ℝ := 256000000
  set cP := hermZ (nAt i 0) (nAt (i + 1) 0) (-nAt i 1) (-nAt (i + 1) 1)
  set dpP := hermDerivZ (nAt i 0) (nAt (i + 1) 0) (-nAt i 1) (-nAt (i + 1) 1)
  set cE := hermZ (nAt i 1) (nAt (i + 1) 1) (nAt i 4) (nAt (i + 1) 4)
  set dpE := hermDerivZ (nAt i 1) (nAt (i + 1) 1) (nAt i 4) (nAt (i + 1) 4)
  set cq := hermZ (nAt i 2) (nAt (i + 1) 2) (nAt i 5) (nAt (i + 1) 5)
  set dpq := hermDerivZ (nAt i 2) (nAt (i + 1) 2) (nAt i 5) (nAt (i + 1) 5)
  set cpb := hermZ (nAt i 3) (nAt (i + 1) 3) (-(nAt i 2 - 600000)) (-(nAt (i + 1) 2 - 600000))
  set dppb :=
    hermDerivZ (nAt i 3) (nAt (i + 1) 3) (-(nAt i 2 - 600000)) (-(nAt (i + 1) 2 - 600000))
  set p0 := cP.headD 0; set deltaP := 0 :: cP.tail
  set Vpoly := polyAddZ (polyScaleZ (2 * 256000000 * 256000000) [mAt i 1])
    (polyAddZ (polyScaleZ (2 * 256000000 * mAt i 2) deltaP)
      (polyScaleZ (mAt i 3) (polyMulZ deltaP deltaP)))
  set Kpoly := polyAddZ (polyScaleZ (2 * 256000000 * 256000000) [mAt i 2])
    (polyAddZ (polyScaleZ (2 * 256000000 * mAt i 3) deltaP)
      (polyScaleZ (mAt i 4) (polyMulZ deltaP deltaP)))
  set Pm : ℝ := (p0 : ℝ) / A
  have hdP_eval : (pieceVal i t).1 - Pm = polyEvalZ deltaP v / A := by
    dsimp only [pieceVal, Pm]
    conv_lhs => rw [show hermZ _ _ _ _ = cP from rfl, show cP = p0 :: cP.tail from rfl]
    simp only [polyEvalZ, deltaP, Int.cast_zero, zero_add]; ring
  have hdp : polyEvalZ deltaP v = A * ((pieceVal i t).1 - Pm) := by
    rw [hdP_eval]; field_simp [show A ≠ 0 by norm_num [A]]
  have hdP_abs : |(pieceVal i t).1 - Pm| ≤ 49 / 1000 := by
    rw [hdP_eval, abs_div, abs_of_pos (by norm_num [A] : 0 < A)]
    exact poly_div_le_of_int hv_bd (by norm_num) (by norm_num [A]) (by norm_num [A]) hdP_chk
  have hpb_abs : |(pieceVal i t).2.2.2| ≤ 83 / 100 := by
    dsimp only [pieceVal]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256000000)]
    exact poly_div_le_of_int (D := 256000000) (M := 256000000) hv_bd (by norm_num) (by norm_num)
      rfl hpb_chk
  obtain ⟨_, he_V, he_K, he_dK, he_ddK⟩ := midpoint_bounds hrm1 hp0_bd herr_rm htV htK htdK htddK
  have hV_err : |relVel (pieceVal i t).1 - polyEvalZ Vpoly v / (2 * D * A ^ 2)| ≤ 64 / 1000000 := by
    have hpoly : polyEvalZ Vpoly v / (2 * D * A ^ 2) = (mAt i 1 : ℝ) / D +
        (mAt i 2 : ℝ) / D * ((pieceVal i t).1 - Pm) +
          (1 / 2) * ((mAt i 3 : ℝ) / D) * ((pieceVal i t).1 - Pm) ^ 2 := by
      simp only [Vpoly, polyEvalZ_add, polyEvalZ_scale, polyEvalZ_mul, polyEvalZ]
      rw [hdp]; push_cast [D, A]; ring
    rw [hpoly]
    have htay := taylor2_poly_err hasDerivAt_relVel hasDerivAt_plasmaK hasDerivAt_plasmaK1
      abs_plasmaK2_le_three hdP_abs he_V he_K he_dK
    linarith
  have hK_err : |plasmaK (pieceVal i t).1 - polyEvalZ Kpoly v / (2 * D * A ^ 2)| ≤
      298 / 1000000 := by
    have hpoly : polyEvalZ Kpoly v / (2 * D * A ^ 2) = (mAt i 2 : ℝ) / D +
        (mAt i 3 : ℝ) / D * ((pieceVal i t).1 - Pm) +
          (1 / 2) * ((mAt i 4 : ℝ) / D) * ((pieceVal i t).1 - Pm) ^ 2 := by
      simp only [Kpoly, polyEvalZ_add, polyEvalZ_scale, polyEvalZ_mul, polyEvalZ]
      rw [hdp]; push_cast [D, A]; ring
    rw [hpoly]
    have htay := taylor2_poly_err hasDerivAt_plasmaK hasDerivAt_plasmaK1 hasDerivAt_plasmaK2
      abs_plasmaK3_le_fifteen hdP_abs he_K he_dK he_ddK
    linarith
  have hd1 : dist (pieceDeriv i t).1 (-(pieceVal i t).2.1) ≤ 17 / 100000 := by
    rw [Real.dist_eq, show (pieceDeriv i t).1 - -(pieceVal i t).2.1 =
        polyEvalZ (polyAddZ (polyScaleZ 64 dpP) cE) v / A by
      dsimp only [pieceDeriv, pieceVal, dpP, cE]; rw [polyEvalZ_add, polyEvalZ_scale]
      norm_num [A]; ring, abs_div, abs_of_pos (by norm_num [A] : 0 < A)]
    exact poly_div_le_of_int hv_bd (by norm_num) (by norm_num [A]) (by norm_num [A]) hr1_chk
  have hd2 : dist (pieceDeriv i t).2.1 (relVel (pieceVal i t).1) ≤ 17 / 100000 := by
    let pE := polyAddZ (polyScaleZ (256000000 * 256000000 / 2) dpE) (polyScaleZ (-1) Vpoly)
    rw [Real.dist_eq, show (pieceDeriv i t).2.1 - relVel (pieceVal i t).1 =
        polyEvalZ pE v / (2 * D * A ^ 2) +
          (polyEvalZ Vpoly v / (2 * D * A ^ 2) - relVel (pieceVal i t).1) by
      dsimp only [pieceDeriv, dpE, pE]; rw [polyEvalZ_add, polyEvalZ_scale, polyEvalZ_scale]
      norm_num [D, A]; ring]
    have hresE : |polyEvalZ pE v| / (2 * D * A ^ 2) ≤ 105 / 1000000 :=
      poly_div_le_of_int hv_bd (by norm_num) (by positivity) (by norm_num [D, A]) hresE_chk
    rw [← abs_of_pos (by positivity : 0 < 2 * D * A ^ 2), ← abs_div] at hresE
    have htri := abs_add_le (polyEvalZ pE v / (2 * D * A ^ 2))
      (polyEvalZ Vpoly v / (2 * D * A ^ 2) - relVel (pieceVal i t).1)
    rw [abs_sub_comm (polyEvalZ Vpoly v / (2 * D * A ^ 2))] at htri; linarith
  have hd3 : dist (pieceDeriv i t).2.2.1 (plasmaK (pieceVal i t).1 * (pieceVal i t).2.2.2) ≤
      57 / 100000 := by
    let pq := polyAddZ (polyScaleZ (256000000 * 256000000 * 256000000 / 2) dpq)
      (polyScaleZ (-1) (polyMulZ Kpoly cpb))
    rw [Real.dist_eq, show (pieceDeriv i t).2.2.1 -
        plasmaK (pieceVal i t).1 * (pieceVal i t).2.2.2 =
        polyEvalZ pq v / (2 * D * A ^ 3) +
          (polyEvalZ Kpoly v / (2 * D * A ^ 2) - plasmaK (pieceVal i t).1) *
            (pieceVal i t).2.2.2 by
      dsimp only [pieceDeriv, pieceVal, dpq, cpb, pq]
      rw [polyEvalZ_add, polyEvalZ_scale, polyEvalZ_scale, polyEvalZ_mul]; norm_num [D, A]; ring]
    have hresq : |polyEvalZ pq v| / (2 * D * A ^ 3) ≤ 315 / 1000000 :=
      poly_div_le_of_int hv_bd (by norm_num) (by positivity) (by norm_num [D, A]) hresq_chk
    rw [← abs_of_pos (by positivity : 0 < 2 * D * A ^ 3), ← abs_div] at hresq
    have htri := abs_add_le (polyEvalZ pq v / (2 * D * A ^ 3))
      ((polyEvalZ Kpoly v / (2 * D * A ^ 2) - plasmaK (pieceVal i t).1) * (pieceVal i t).2.2.2)
    have hmul : |(polyEvalZ Kpoly v / (2 * D * A ^ 2) - plasmaK (pieceVal i t).1) *
        (pieceVal i t).2.2.2| ≤ (298 / 1000000 : ℝ) * (83 / 100) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul hK_err hpb_abs (abs_nonneg _) (by positivity)
    linarith [htri, hresq, hmul]
  have hd4 : dist (pieceDeriv i t).2.2.2 (-((pieceVal i t).2.2.1 - 3 / 5)) ≤ 57 / 100000 := by
    rw [Real.dist_eq, show (pieceDeriv i t).2.2.2 - -((pieceVal i t).2.2.1 - 3 / 5) =
        polyEvalZ (polyAddZ (polyScaleZ 64 dppb) (polyAddZ cq [-3 * 256000000 / 5])) v / A by
      dsimp only [pieceDeriv, pieceVal, dppb, cq]
      rw [polyEvalZ_add, polyEvalZ_scale, polyEvalZ_add, polyEvalZ, polyEvalZ]; norm_num [A]; ring]
    have h1 : |polyEvalZ _ v| / A ≤ 50 / 100000 :=
      poly_div_le_of_int hv_bd (by norm_num) (by norm_num [A]) (by norm_num [A]) hr4_chk
    rw [abs_div, abs_of_pos (by norm_num [A] : 0 < A)]; linarith
  exact ⟨max_le hd1 hd2, max_le hd3 hd4, hpb_abs⟩

private lemma gronwall_stage_bound {v : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hv : ∀ t, LipschitzWith 1 (v t)) {f g g' : ℝ → ℝ × ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf_c : ContinuousOn f (Icc 0 3))
    (hf_d : ∀ t ∈ Ico (0 : ℝ) 3, HasDerivWithinAt f (v t (f t)) (Ici t) t)
    (hg_c : ContinuousOn g (Icc 0 3))
    (hg_d : ∀ t ∈ Ico (0 : ℝ) 3, HasDerivWithinAt g (g' t) (Ici t) t)
    (hres : ∀ t ∈ Ico (0 : ℝ) 3, dist (g' t) (v t (g t)) ≤ ε) (h0 : f 0 = g 0) :
    ∀ t ∈ Icc (0 : ℝ) 3, dist (f t) (g t) ≤ ε * (39 / 2) := by
  have hgron := dist_le_of_approx_trajectories_ODE (a := (0 : ℝ)) (b := 3) hv
    hf_c hf_d (fun t _ ↦ by rw [dist_self]) hg_c hg_d hres
    (by rw [h0, dist_self] : dist (f 0) (g 0) ≤ 0)
  have hexp3 : Real.exp 3 - 1 ≤ (39 / 2 : ℝ) := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    linarith [pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 3,
      show (2.7182818286 : ℝ) ^ 3 ≤ 41 / 2 by norm_num]
  intro t ht; have hd := hgron t ht
  rw [NNReal.coe_one, zero_add, sub_zero, gronwallBound_of_K_ne_0 one_ne_zero] at hd
  dsimp only at hd; rw [zero_mul, zero_add, one_mul, div_one] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left
    (le_trans (sub_le_sub_right (Real.exp_le_exp.mpr ht.2) 1) hexp3) hε)

theorem charQ_comment3_three_zero_neg :
    charQ comment3P₀ comment3E₀ 3 0 < 0 := by
  let P_ex : ℝ → ℝ := fun θ ↦ charP comment3P₀ comment3E₀ θ 0
  let E_ex : ℝ → ℝ := fun θ ↦ charE comment3P₀ comment3E₀ θ 0
  let q_ex : ℝ → ℝ := fun θ ↦ charQ comment3P₀ comment3E₀ θ 0
  let pb_ex : ℝ → ℝ := fun θ ↦ charPBar comment3P₀ comment3E₀ θ 0
  let eb_ex : ℝ → ℝ := fun θ ↦ charEBar comment3P₀ comment3E₀ θ 0
  have hlin := isExtLinCharSolOn_iff.mp
    (isExtLinCharSolOn_charDeriv (contDiff_comment3P₀.of_le (by simp))
      (contDiff_comment3E₀.of_le (by simp)) 0)
  have hP0 : P_ex 0 = 1 := by simp [P_ex, comment3P₀_apply]
  have hE0 : E_ex 0 = -(1 / 2 : ℝ) := by simp [E_ex, comment3E₀_apply]
  have hq0 : q_ex 0 = 1 := by simp [q_ex]
  have hpb0 : pb_ex 0 = -(2 / 5 : ℝ) := by
    rw [show pb_ex 0 = deriv comment3P₀ 0 from charPBar_zero _ _ _]
    exact (hasDerivAt_comment3P₀ 0).deriv.trans (by norm_num)
  have heb0 : eb_ex 0 = (2 / 5 : ℝ) := by
    rw [show eb_ex 0 = deriv comment3E₀ 0 from charEBar_zero _ _ _]
    exact (hasDerivAt_comment3E₀ 0).deriv.trans (by norm_num)
  have heb_eq : ∀ θ : ℝ, eb_ex θ = q_ex θ - 3 / 5 := fun θ ↦ by
    have hdiff : ∀ s : ℝ, HasDerivAt (fun t ↦ eb_ex t - q_ex t) 0 s := fun s ↦ by
      obtain ⟨_, dE, dq⟩ := hlin s (mem_univ s)
      exact ((hasDerivWithinAt_univ.mp dE).sub (hasDerivWithinAt_univ.mp dq)).congr_deriv
        (sub_self _)
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
      (fun s ↦ (hdiff s).deriv) θ 0
    linarith [heb0, hq0]
  have hnum0 : numSol 0 = (1, -(1 / 2 : ℝ), 1, -(2 / 5 : ℝ)) := by
    rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) * (3 / 32 : ℝ) by norm_num,
      numSol_eq_pieceVal (by norm_num) le_rfl (by norm_num), (pieceVal_endpoints 0).1]
    dsimp only [nodeVec]; have h := nAt_0
    rw [show nAt 0 0 = 1000000 from congrArg Prod.fst h,
      show nAt 0 1 = -500000 from congrArg (fun z ↦ z.2.1) h,
      show nAt 0 2 = 1000000 from congrArg (fun z ↦ z.2.2.1) h,
      show nAt 0 3 = -400000 from congrArg (fun z ↦ z.2.2.2) h]; norm_num
  let v1 : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ u ↦ (-u.2, relVel u.1)
  have hv1_lip : ∀ t : ℝ, LipschitzWith 1 (v1 t) := fun _ ↦
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      rw [Prod.dist_eq, Prod.dist_eq]; simp only [NNReal.coe_one, one_mul]
      refine max_le (le_trans ?_ (le_max_right _ _)) (le_trans ?_ (le_max_left _ _))
      · dsimp only [v1]; rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, Real.dist_eq]
      · simpa [v1, Real.dist_eq, Real.norm_eq_abs] using norm_relVel_sub_le u₁.1 u₂.1
  let f1 : ℝ → ℝ × ℝ := fun θ ↦ (P_ex θ, E_ex θ)
  have hf1_d : ∀ θ : ℝ, HasDerivAt f1 (v1 θ (f1 θ)) θ := fun θ ↦ by
    have h1 := hasDerivAt_charPPt (comment3P₀ 0) (comment3E₀ 0) θ
    have h2 := hasDerivAt_charEPt (comment3P₀ 0) (comment3E₀ 0) θ
    have heqP : charPPt (comment3P₀ 0) (comment3E₀ 0) = P_ex := funext fun s ↦ (charP_apply ..).symm
    have heqE : charEPt (comment3P₀ 0) (comment3E₀ 0) = E_ex := funext fun s ↦ (charE_apply ..).symm
    rw [heqP] at h1 h2; rw [heqE] at h1 h2; exact h1.prodMk h2
  let g1 : ℝ → ℝ × ℝ := fun θ ↦ ((numSol θ).1, (numSol θ).2.1)
  have hP_err : ∀ t ∈ Icc (0 : ℝ) 3,
      |P_ex t - (numSol t).1| ≤ (17 / 100000 : ℝ) * (39 / 2 : ℝ) := fun t ht ↦ by
    have hb := gronwall_stage_bound hv1_lip (by norm_num)
      (continuous_iff_continuousAt.mpr fun s ↦ (hf1_d s).continuousAt).continuousOn
      (fun s _ ↦ (hf1_d s).hasDerivWithinAt)
      ((continuous_fst.comp_continuousOn numSol_continuousOn).prodMk
        ((continuous_fst.comp continuous_snd).comp_continuousOn numSol_continuousOn))
      (fun s hs ↦ numSol_hasDerivWithinAt_PE hs) (fun s hs ↦ (numSol_residuals hs).1)
      (by dsimp only [Function.comp_apply, f1, g1]; rw [hP0, hE0, hnum0]) t ht
    exact (by rw [← Real.dist_eq]; exact le_max_left _ _ :
      |P_ex t - (numSol t).1| ≤ dist (f1 t) (g1 t)).trans hb
  let v2 : ℝ → ℝ × ℝ → ℝ × ℝ := fun t u ↦ (plasmaK (P_ex t) * u.2, -(u.1 - 3 / 5))
  have hv2_lip : ∀ t : ℝ, LipschitzWith 1 (v2 t) := fun t ↦
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      rw [Prod.dist_eq, Prod.dist_eq]; simp only [NNReal.coe_one, one_mul]
      refine max_le (le_trans ?_ (le_max_right _ _)) (le_trans ?_ (le_max_left _ _))
      · dsimp only [v2]; rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (plasmaK_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (plasmaK_le_one _)
      · dsimp only [v2]; rw [Real.dist_eq, Real.dist_eq, abs_sub_comm u₁.1 u₂.1]
        exact le_of_eq (congrArg abs (by ring))
  let f2 : ℝ → ℝ × ℝ := fun θ ↦ (q_ex θ, pb_ex θ)
  have hf2_d : ∀ θ : ℝ, HasDerivAt f2 (v2 θ (f2 θ)) θ := fun θ ↦ by
    obtain ⟨dp, _, dq⟩ := hlin θ (mem_univ θ)
    have dp' : HasDerivAt pb_ex (-(q_ex θ - 3 / 5)) θ := by
      have h : HasDerivAt pb_ex (-eb_ex θ) θ := hasDerivWithinAt_univ.mp dp
      rwa [heb_eq θ] at h
    exact (hasDerivWithinAt_univ.mp dq).prodMk dp'
  let g2 : ℝ → ℝ × ℝ := fun θ ↦ ((numSol θ).2.2.1, (numSol θ).2.2.2)
  let ε2 : ℝ := (57 / 100000 : ℝ) + (83 / 100 : ℝ) * ((17 / 100000 : ℝ) * (39 / 2 : ℝ))
  have hg2_bd : ∀ t ∈ Ico (0 : ℝ) 3,
      dist ((numDeriv t).2.2.1, (numDeriv t).2.2.2) (v2 t (g2 t)) ≤ ε2 := fun t ht ↦ by
    obtain ⟨_, hres, hpb⟩ := numSol_residuals ht
    have hK_diff : |plasmaK (numSol t).1 - plasmaK (P_ex t)| ≤ (17 / 100000 : ℝ) * (39 / 2 : ℝ) :=
      (abs_plasmaK_sub_le _ _).trans (by rw [abs_sub_comm]; exact hP_err t (Ico_subset_Icc_self ht))
    have htri := dist_triangle ((numDeriv t).2.2.1, (numDeriv t).2.2.2)
      (plasmaK (numSol t).1 * (numSol t).2.2.2, -((numSol t).2.2.1 - 3 / 5)) (v2 t (g2 t))
    have hdist2 : dist (plasmaK (numSol t).1 * (numSol t).2.2.2, -((numSol t).2.2.1 - 3 / 5))
        (v2 t (g2 t)) ≤ (83 / 100 : ℝ) * ((17 / 100000 : ℝ) * (39 / 2 : ℝ)) := by
      dsimp only [v2, g2]; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      refine max_le ?_ (by positivity)
      rw [← sub_mul, abs_mul, mul_comm (83 / 100 : ℝ)]
      exact mul_le_mul hK_diff hpb (abs_nonneg _) (by positivity)
    dsimp only [ε2]; linarith [htri, hres, hdist2]
  have hq3_err : |q_ex 3 - (numSol 3).2.2.1| ≤ ε2 * (39 / 2 : ℝ) := by
    have hb := gronwall_stage_bound hv2_lip (by dsimp [ε2]; positivity)
      (continuous_iff_continuousAt.mpr fun s ↦ (hf2_d s).continuousAt).continuousOn
      (fun s _ ↦ (hf2_d s).hasDerivWithinAt)
      (((continuous_fst.comp continuous_snd).comp continuous_snd |>.comp_continuousOn
        numSol_continuousOn).prodMk
        ((continuous_snd.comp continuous_snd).comp continuous_snd |>.comp_continuousOn
          numSol_continuousOn))
      (fun s hs ↦ numSol_hasDerivWithinAt_qp hs) hg2_bd
      (by dsimp only [Function.comp_apply, f2, g2]; rw [hq0, hpb0, hnum0])
      3 (right_mem_Icc.mpr (by norm_num))
    exact (by rw [← Real.dist_eq]; exact le_max_left _ _ :
      |q_ex 3 - (numSol 3).2.2.1| ≤ dist (f2 3) (g2 3)).trans hb
  have hnum3 : (numSol 3).2.2.1 = -(89720 / 1000000 : ℝ) := by
    rw [numSol, ite_eq_right (by norm_num)]; simp only [le_rfl, ↓reduceIte]
    dsimp only [nodeVec]; rw [nAt_32_2]; norm_num
  have hq_lt : q_ex 3 ≤ (numSol 3).2.2.1 + ε2 * (39 / 2 : ℝ) := by linarith [(abs_le.mp hq3_err).2]
  have hnum_lt : (numSol 3).2.2.1 + ε2 * (39 / 2 : ℝ) < 0 := by
    rw [hnum3]; dsimp only [ε2]; norm_num
  exact hq_lt.trans_lt hnum_lt

theorem not_exists_isColdPlasma1DCauchySolOn_comment3 :
    ¬ ∃ P E : ℝ × ℝ → ℝ,
      IsColdPlasma1DCauchySolOn (Icc 0 Real.pi) comment3P₀ comment3E₀ P E := by
  rintro ⟨P, E, hsol⟩
  have hpos := charQ_pos_of_isColdPlasma1DCauchySolOn_Icc Real.pi_pos.le
    (contDiff_comment3P₀.of_le (by simp)) (contDiff_comment3E₀.of_le (by simp)) hsol
    ⟨by norm_num, Real.pi_gt_three.le⟩ 0
  linarith [charQ_comment3_three_zero_neg]

end

end

end Papers.arxiv_2510_16613
