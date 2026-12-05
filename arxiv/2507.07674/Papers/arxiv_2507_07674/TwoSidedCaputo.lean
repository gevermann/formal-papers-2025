module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

/-!
# Anchored Two-Sided Caputo Fractional Derivative (`arxiv-2507.07674`)

Develops the anchored two-sided Caputo fractional derivative `twoSidedCaputoDerivOrder` used in
Section 2 of Barsha Shaw and Md Abu Talhamainuddin Ansary, *An Adaptive Order Caputo Fractional
Gradient Descent Method for Multi-objective Optimization Problems* (`arXiv:2507.07674v1`),
combining the left-sided Caputo derivative for `c ≤ x` with the negated right-sided Caputo
derivative for `x < c`:

- **Algebraic and structural properties**: left/right branch reductions, reflection symmetry
  `twoSidedCaputoDerivOrder_comp_neg`, interval locality `twoSidedCaputoDerivOrder_congr`,
  linearity on `C^n` functions (`twoSidedCaputoDerivOrder_add`, `twoSidedCaputoDerivOrder_neg`,
  `twoSidedCaputoDerivOrder_const_smul`), and vanishing on constants and integer ceiling orders.
- **Exact polynomial evaluations**: closed-form evaluations on `id`, `t ↦ t - c`,
  `t ↦ (t - c) ^ 2`, affine functions, and the normalized smoothed quadratic formula
  `twoSidedCaputoDerivOrder_quadratic_normalized`.

## Main declarations

- `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_def`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_of_le`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_of_lt`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_one_of_le`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_of_lt_eq_left`.
- `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_same`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_const`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_comp_neg`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_congr`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_add`.
- `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_one_id`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_one_id_pos`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_one_id_ne_zero`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_one_sub_const`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_one_sq_sub_const`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_two_one_add_affine`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_two_one_add_sq_sub_const`,
  `Papers.arxiv_2507_07674.twoSidedCaputoDerivOrder_quadratic_normalized`.

## Source correspondence

* `AOCFGD.tex` (`arXiv:2507.07674v1`):
  - Section 2 (`\label{sec2}`, lines 97–104): `twoSidedCaputoDerivOrder` and its linearity,
    reflection symmetry, and polynomial evaluations.
  - Section 2, Lemma 2.1 (`\label{thm1}`, lines 113–125) and Section 4 (lines 299–322):
    `twoSidedCaputoDerivOrder_one_id`, `twoSidedCaputoDerivOrder_one_sq_sub_const`,
    `twoSidedCaputoDerivOrder_two_one_add_sq_sub_const`,
    `twoSidedCaputoDerivOrder_quadratic_normalized`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Filter Set MeasureTheory

/-! ### Two-Sided Anchored Caputo Fractional Derivative -/

section TwoSidedCaputo

/-- Two-sided Caputo fractional derivative of integer ceiling `n`, order `α`, anchored at `c`:
equals the left-sided derivative `caputoDerivOrder n α c g x` for `c ≤ x` and
`-caputoDerivRightOrder n α c g x` for `x < c`. -/
noncomputable def twoSidedCaputoDerivOrder (n : ℕ) (α c : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if c ≤ x then caputoDerivOrder n α c g x else -caputoDerivRightOrder n α c g x

/-- Definitional unfolding of `twoSidedCaputoDerivOrder`. -/
lemma twoSidedCaputoDerivOrder_def (n : ℕ) (α c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    twoSidedCaputoDerivOrder n α c g x =
      if c ≤ x then caputoDerivOrder n α c g x else -caputoDerivRightOrder n α c g x := rfl

/-- On the right of the anchor (`c ≤ x`), `twoSidedCaputoDerivOrder` reduces to
`caputoDerivOrder`. -/
theorem twoSidedCaputoDerivOrder_of_le {n : ℕ} {α c x : ℝ} (h : c ≤ x) (g : ℝ → ℝ) :
    twoSidedCaputoDerivOrder n α c g x = caputoDerivOrder n α c g x := by
  simp [twoSidedCaputoDerivOrder_def, h]

/-- On the left of the anchor (`x < c`), `twoSidedCaputoDerivOrder` reduces to
`-caputoDerivRightOrder`. -/
theorem twoSidedCaputoDerivOrder_of_lt {n : ℕ} {α c x : ℝ} (h : x < c) (g : ℝ → ℝ) :
    twoSidedCaputoDerivOrder n α c g x = -caputoDerivRightOrder n α c g x := by
  simp [twoSidedCaputoDerivOrder_def, not_le_of_gt h]

/-- For `n = 1` and `c ≤ x`, `twoSidedCaputoDerivOrder 1 α c g x = caputoDeriv α c g x`. -/
theorem twoSidedCaputoDerivOrder_one_of_le {α c x : ℝ} (h : c ≤ x) (g : ℝ → ℝ) :
    twoSidedCaputoDerivOrder 1 α c g x = caputoDeriv α c g x := by
  rw [twoSidedCaputoDerivOrder_of_le h, caputoDerivOrder_one]

/-- Left-sided reduction on `x < c` via the reflection `t ↦ c - t`. -/
theorem twoSidedCaputoDerivOrder_of_lt_eq_left {n : ℕ} {α c x : ℝ} (h : x < c) (g : ℝ → ℝ) :
    twoSidedCaputoDerivOrder n α c g x =
      -caputoDerivOrder n α 0 (fun t ↦ g (c - t)) (c - x) := by
  rw [twoSidedCaputoDerivOrder_of_lt h, caputoDerivRightOrder_eq_left_comp_sub n α 0 c g x,
    zero_add]

@[simp, grind =] theorem twoSidedCaputoDerivOrder_same (n : ℕ) (α c : ℝ) (g : ℝ → ℝ) :
    twoSidedCaputoDerivOrder n α c g c = 0 := by
  rw [twoSidedCaputoDerivOrder_of_le le_rfl, caputoDerivOrder_same]

@[simp, grind =] theorem twoSidedCaputoDerivOrder_zero (n : ℕ) (α c x : ℝ) :
    twoSidedCaputoDerivOrder n α c (0 : ℝ → ℝ) x = 0 := by
  rw [twoSidedCaputoDerivOrder_def]
  split_ifs <;> simp

@[simp, grind =] theorem twoSidedCaputoDerivOrder_neg (n : ℕ) (α c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    twoSidedCaputoDerivOrder n α c (-g) x = -twoSidedCaputoDerivOrder n α c g x := by
  rw [twoSidedCaputoDerivOrder_def, twoSidedCaputoDerivOrder_def]
  split_ifs <;> simp

@[simp, grind =] theorem twoSidedCaputoDerivOrder_const_smul (n : ℕ) (α c r : ℝ)
    (g : ℝ → ℝ) (x : ℝ) :
    twoSidedCaputoDerivOrder n α c (r • g) x = r * twoSidedCaputoDerivOrder n α c g x := by
  rw [twoSidedCaputoDerivOrder_def, twoSidedCaputoDerivOrder_def]
  split_ifs <;> simp [smul_eq_mul]

@[simp] theorem twoSidedCaputoDerivOrder_const {n : ℕ} (hn : 1 ≤ n)
    (α c r x : ℝ) : twoSidedCaputoDerivOrder n α c (fun _ ↦ r) x = 0 := by
  rw [twoSidedCaputoDerivOrder_def]
  split_ifs
  · exact caputoDerivOrder_const hn α c r x
  · rw [caputoDerivRightOrder_const hn α c r x, neg_zero]

@[simp, grind =] theorem twoSidedCaputoDerivOrder_self (n : ℕ) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    twoSidedCaputoDerivOrder n (n : ℝ) c g x = 0 := by
  rw [twoSidedCaputoDerivOrder_def]
  split_ifs
  · exact caputoDerivOrder_self n c g x
  · rw [caputoDerivRightOrder_eq_left_comp_sub n (n : ℝ) 0 c g x, caputoDerivOrder_self,
      neg_zero]

/-- Reflection symmetry of `twoSidedCaputoDerivOrder` under `t ↦ -t` and `(c, x) ↦ (-c, -x)`. -/
theorem twoSidedCaputoDerivOrder_comp_neg (n : ℕ) (α c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    twoSidedCaputoDerivOrder n α c g x =
      -twoSidedCaputoDerivOrder n α (-c) (fun t ↦ g (-t)) (-x) := by
  rcases lt_trichotomy c x with hcx | rfl | hxc
  · rw [twoSidedCaputoDerivOrder_of_le hcx.le,
      twoSidedCaputoDerivOrder_of_lt (neg_lt_neg hcx), neg_neg,
      caputoDerivRightOrder_eq_left_comp_sub n α c (-c) (fun t ↦ g (-t)) (-x)]
    simp only [add_neg_cancel, zero_sub, neg_neg]
  · simp
  · rw [twoSidedCaputoDerivOrder_of_lt hxc,
      twoSidedCaputoDerivOrder_of_le (neg_le_neg hxc.le),
      caputoDerivRightOrder_eq_left_comp_sub n α (-c) c g x]
    simp only [neg_add_cancel, zero_sub]

/-- Locality of `twoSidedCaputoDerivOrder` on the open interval between `c` and `x`. -/
theorem twoSidedCaputoDerivOrder_congr {n : ℕ} {α c x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : EqOn g₁ g₂ (Ioo (min c x) (max c x))) :
    twoSidedCaputoDerivOrder n α c g₁ x = twoSidedCaputoDerivOrder n α c g₂ x := by
  rcases lt_trichotomy c x with hcx | rfl | hxc
  · rw [twoSidedCaputoDerivOrder_of_le hcx.le, twoSidedCaputoDerivOrder_of_le hcx.le]
    refine caputoDerivOrder_congr ?_
    rwa [min_eq_left hcx.le, max_eq_right hcx.le] at h
  · simp
  · rw [twoSidedCaputoDerivOrder_of_lt hxc, twoSidedCaputoDerivOrder_of_lt hxc]
    congr 1
    refine caputoDerivRightOrder_congr ?_
    rwa [min_eq_right hxc.le, max_eq_left hxc.le] at h

private lemma caputoDerivOrder_add {n : ℕ} {α c x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hα : α < (n : ℝ)) (hg₁ : ContDiff ℝ n g₁) (hg₂ : ContDiff ℝ n g₂) :
    caputoDerivOrder n α c (g₁ + g₂) x =
      caputoDerivOrder n α c g₁ x + caputoDerivOrder n α c g₂ x := by
  rcases le_or_gt x c with hxc | hcx
  · rw [caputoDerivOrder_of_le hxc, caputoDerivOrder_of_le hxc,
      caputoDerivOrder_of_le hxc, add_zero]
  · rw [caputoDerivOrder_def, caputoDerivOrder_def, caputoDerivOrder_def]
    have hd : iteratedDeriv n (g₁ + g₂) = iteratedDeriv n g₁ + iteratedDeriv n g₂ := by
      ext t
      exact iteratedDeriv_add hg₁.contDiffAt hg₂.contDiffAt
    have hi₁ : RiemannLiouvilleIntegrable ((n : ℝ) - α) c (iteratedDeriv n g₁) x :=
      ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα)
        (hg₁.continuous_iteratedDeriv n le_rfl).continuousOn
    have hi₂ : RiemannLiouvilleIntegrable ((n : ℝ) - α) c (iteratedDeriv n g₂) x :=
      ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα)
        (hg₂.continuous_iteratedDeriv n le_rfl).continuousOn
    rw [hd, riemannLiouvilleIntegral_add hi₁ hi₂]

/-- Additivity of `twoSidedCaputoDerivOrder` on `C^n` functions for `α < n`. -/
theorem twoSidedCaputoDerivOrder_add {n : ℕ} {α c x : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hα : α < (n : ℝ)) (hg₁ : ContDiff ℝ n g₁) (hg₂ : ContDiff ℝ n g₂) :
    twoSidedCaputoDerivOrder n α c (g₁ + g₂) x =
      twoSidedCaputoDerivOrder n α c g₁ x + twoSidedCaputoDerivOrder n α c g₂ x := by
  rcases le_or_gt c x with hcx | hxc
  · rw [twoSidedCaputoDerivOrder_of_le hcx, twoSidedCaputoDerivOrder_of_le hcx,
      twoSidedCaputoDerivOrder_of_le hcx]
    exact caputoDerivOrder_add hα hg₁ hg₂
  · rw [twoSidedCaputoDerivOrder_of_lt_eq_left hxc, twoSidedCaputoDerivOrder_of_lt_eq_left hxc,
      twoSidedCaputoDerivOrder_of_lt_eq_left hxc]
    have hcomp₁ : ContDiff ℝ n (fun t ↦ g₁ (c - t)) :=
      hg₁.comp (contDiff_const.sub contDiff_id)
    have hcomp₂ : ContDiff ℝ n (fun t ↦ g₂ (c - t)) :=
      hg₂.comp (contDiff_const.sub contDiff_id)
    change -caputoDerivOrder n α 0 ((fun t ↦ g₁ (c - t)) + (fun t ↦ g₂ (c - t))) (c - x) = _
    rw [caputoDerivOrder_add hα hcomp₁ hcomp₂, neg_add]

/-- Exact evaluation of `twoSidedCaputoDerivOrder 1 α c id x` for `α < 1`. -/
theorem twoSidedCaputoDerivOrder_one_id {α c x : ℝ} (hα : α < 1) :
    twoSidedCaputoDerivOrder 1 α c (id : ℝ → ℝ) x =
      |x - c| ^ (1 - α) / Real.Gamma (2 - α) := by
  rcases le_or_gt c x with hcx | hxc
  · rw [twoSidedCaputoDerivOrder_one_of_le hcx, caputoDeriv_def, deriv_id',
      riemannLiouvilleIntegral_const (sub_pos.mpr hα) hcx (1 : ℝ),
      abs_of_nonneg (sub_nonneg.mpr hcx), smul_eq_mul, mul_one]
    congr 2
    ring
  · rw [twoSidedCaputoDerivOrder_of_lt_eq_left hxc, caputoDerivOrder_one, caputoDeriv_def]
    have hd : (deriv fun t : ℝ ↦ id (c - t)) = fun _ ↦ (-1 : ℝ) := by
      ext t
      exact ((hasDerivAt_const t c).sub (hasDerivAt_id' t)).deriv.trans (by ring)
    have hcx' : 0 ≤ c - x := (sub_pos.mpr hxc).le
    rw [hd, riemannLiouvilleIntegral_const (sub_pos.mpr hα) hcx' (-1 : ℝ), sub_zero,
      smul_eq_mul, mul_neg_one, neg_neg, abs_of_neg (sub_neg.mpr hxc), neg_sub]
    congr 2
    ring

/-- Strict positivity of `twoSidedCaputoDerivOrder 1 α c id x` whenever `α < 1` and `x ≠ c`. -/
theorem twoSidedCaputoDerivOrder_one_id_pos {α c x : ℝ} (hα : α < 1) (hx : x ≠ c) :
    0 < twoSidedCaputoDerivOrder 1 α c (id : ℝ → ℝ) x := by
  rw [twoSidedCaputoDerivOrder_one_id hα]
  exact div_pos (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) _)
    (Real.Gamma_pos_of_pos (by linarith))

/-- Nonvanishing of `twoSidedCaputoDerivOrder 1 α c id x` whenever `α < 1` and `x ≠ c`. -/
theorem twoSidedCaputoDerivOrder_one_id_ne_zero {α c x : ℝ} (hα : α < 1) (hx : x ≠ c) :
    twoSidedCaputoDerivOrder 1 α c (id : ℝ → ℝ) x ≠ 0 :=
  (twoSidedCaputoDerivOrder_one_id_pos hα hx).ne'

/-- Exact evaluation of `twoSidedCaputoDerivOrder 1 α c (fun t ↦ t - c) x` for `α < 1`. -/
theorem twoSidedCaputoDerivOrder_one_sub_const {α c x : ℝ} (hα : α < 1) :
    twoSidedCaputoDerivOrder 1 α c (fun t ↦ t - c) x =
      |x - c| ^ (1 - α) / Real.Gamma (2 - α) := by
  have hsplit : (fun t : ℝ ↦ t - c) = (id : ℝ → ℝ) + fun _ ↦ (-c) := by
    ext t; simp [sub_eq_add_neg]
  rw [hsplit, twoSidedCaputoDerivOrder_add (n := 1) (by simpa using hα) contDiff_id contDiff_const,
    twoSidedCaputoDerivOrder_const le_rfl, add_zero, twoSidedCaputoDerivOrder_one_id hα]

private lemma caputoDerivOrder_one_sq_sub_const {α c x : ℝ} (hα : α < 1) (hcx : c ≤ x) :
    caputoDerivOrder 1 α c (fun t ↦ (t - c) ^ 2) x =
      2 / Real.Gamma (3 - α) * |x - c| ^ (1 - α) * (x - c) := by
  rcases eq_or_lt_of_le hcx with rfl | hlt
  · simp
  · rw [caputoDerivOrder_one, caputoDeriv_def]
    have hd : deriv (fun t : ℝ ↦ (t - c) ^ 2) = (2 : ℝ) • fun t : ℝ ↦ (t - c) ^ (1 : ℝ) := by
      ext t
      simp [smul_eq_mul]
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by simp
    rw [hd, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα) (by norm_num) hlt,
      show (1 : ℝ) + 1 = 2 by ring,
      show 1 - α + 1 + 1 = 3 - α by ring,
      show 1 - α + 1 = 2 - α by ring, hG2]
    have hpow : (x - c) ^ (2 - α) = (x - c) ^ (1 - α) * (x - c) := by
      rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.rpow_add (sub_pos.mpr hlt),
        Real.rpow_one]
    rw [hpow, abs_of_pos (sub_pos.mpr hlt)]
    ring

/-- Exact evaluation of `twoSidedCaputoDerivOrder 1 α c (fun t ↦ (t - c) ^ 2) x` for `α < 1`. -/
theorem twoSidedCaputoDerivOrder_one_sq_sub_const {α c x : ℝ} (hα : α < 1) :
    twoSidedCaputoDerivOrder 1 α c (fun t ↦ (t - c) ^ 2) x =
      2 / Real.Gamma (3 - α) * |x - c| ^ (1 - α) * (x - c) := by
  rcases le_or_gt c x with hcx | hxc
  · rw [twoSidedCaputoDerivOrder_of_le hcx, caputoDerivOrder_one_sq_sub_const hα hcx]
  · rw [twoSidedCaputoDerivOrder_of_lt_eq_left hxc]
    have hfun : (fun t : ℝ ↦ ((c - t) - c) ^ 2) = fun t ↦ (t - 0) ^ 2 := by
      ext t; ring
    rw [hfun, caputoDerivOrder_one_sq_sub_const hα (sub_pos.mpr hxc).le, sub_zero, abs_sub_comm]
    ring

/-- Order-`2` two-sided Caputo derivative of an affine function vanishes identically. -/
theorem twoSidedCaputoDerivOrder_two_one_add_affine (α c a₀ a₁ x : ℝ) :
    twoSidedCaputoDerivOrder 2 (1 + α) c (fun t ↦ a₀ + a₁ * (t - c)) x = 0 := by
  have hd2_gen : ∀ b₀ b₁ : ℝ, iteratedDeriv 2 (fun t : ℝ ↦ b₀ + b₁ * t) = 0 := by
    intro b₀ b₁
    ext t
    have hd1 : deriv (fun s : ℝ ↦ b₀ + b₁ * s) = fun _ ↦ b₁ := by
      ext s
      simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]; rfl
  rcases le_or_gt c x with hcx | hxc
  · rw [twoSidedCaputoDerivOrder_of_le hcx, caputoDerivOrder_def]
    have heq : (fun t : ℝ ↦ a₀ + a₁ * (t - c)) = fun t ↦ (a₀ - a₁ * c) + a₁ * t := by
      ext t; ring
    rw [heq, hd2_gen, riemannLiouvilleIntegral_zero]
  · rw [twoSidedCaputoDerivOrder_of_lt_eq_left hxc, caputoDerivOrder_def]
    have heq : (fun t : ℝ ↦ a₀ + a₁ * ((c - t) - c)) = fun t ↦ a₀ + (-a₁) * t := by
      ext t; ring
    rw [heq, hd2_gen, riemannLiouvilleIntegral_zero, neg_zero]

private lemma caputoDerivOrder_two_one_add_sq_sub_const {α c x : ℝ} (hα : α < 1) (hcx : c ≤ x) :
    caputoDerivOrder 2 (1 + α) c (fun t ↦ (t - c) ^ 2) x =
      2 / Real.Gamma (2 - α) * (x - c) ^ (1 - α) := by
  rw [caputoDerivOrder_def]
  have hd1 : deriv (fun t : ℝ ↦ (t - c) ^ 2) = fun t ↦ 2 * (t - c) := by
    ext t
    simp
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ (t - c) ^ 2) = fun _ ↦ (2 : ℝ) := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    simp
  rw [hd2, show ((2 : ℕ) : ℝ) - (1 + α) = 1 - α by norm_num; ring,
    riemannLiouvilleIntegral_const (sub_pos.mpr hα) hcx (2 : ℝ),
    show 1 - α + 1 = 2 - α by ring, smul_eq_mul]
  ring

/-- Exact evaluation of `|x - c| * twoSidedCaputoDerivOrder 2 (1 + α) c (fun t ↦ (t - c) ^ 2) x`
for `α < 1`. -/
theorem twoSidedCaputoDerivOrder_two_one_add_sq_sub_const {α c x : ℝ} (hα : α < 1) :
    |x - c| * twoSidedCaputoDerivOrder 2 (1 + α) c (fun t ↦ (t - c) ^ 2) x =
      2 / Real.Gamma (2 - α) * |x - c| ^ (1 - α) * (x - c) := by
  rcases le_or_gt c x with hcx | hxc
  · rw [twoSidedCaputoDerivOrder_of_le hcx, caputoDerivOrder_two_one_add_sq_sub_const hα hcx,
      abs_of_nonneg (sub_nonneg.mpr hcx)]
    ring
  · rw [twoSidedCaputoDerivOrder_of_lt_eq_left hxc]
    have hfun : (fun t : ℝ ↦ ((c - t) - c) ^ 2) = fun t ↦ (t - 0) ^ 2 := by
      ext t; ring
    rw [hfun, caputoDerivOrder_two_one_add_sq_sub_const hα (sub_pos.mpr hxc).le, sub_zero,
      abs_of_neg (sub_neg.mpr hxc), neg_sub]
    ring

/-- Exact evaluation of `twoSidedCaputoDerivOrder 1 α c` on a scalar quadratic polynomial
`t ↦ a₀ + a₁ * (t - c) + (1 / 2) * a₂ * (t - c) ^ 2` for `α < 1`. -/
theorem twoSidedCaputoDerivOrder_one_quadratic {α c a₀ a₁ a₂ x : ℝ} (hα : α < 1) :
    twoSidedCaputoDerivOrder 1 α c
        (fun t ↦ a₀ + a₁ * (t - c) + (1 / 2 : ℝ) * a₂ * (t - c) ^ 2) x =
      a₁ * (|x - c| ^ (1 - α) / Real.Gamma (2 - α)) +
        ((1 / 2 : ℝ) * a₂) * (2 / Real.Gamma (3 - α) * |x - c| ^ (1 - α) * (x - c)) := by
  have hc_aff : ContDiff ℝ 1 (fun t : ℝ ↦ a₀ + a₁ * (t - c)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hc_sq : ContDiff ℝ 1 (fun t : ℝ ↦ ((1 / 2 : ℝ) * a₂) * (t - c) ^ 2) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hsplit :
      (fun t : ℝ ↦ a₀ + a₁ * (t - c) + (1 / 2 : ℝ) * a₂ * (t - c) ^ 2) =
        (fun t ↦ a₀ + a₁ * (t - c)) + fun t ↦ ((1 / 2 : ℝ) * a₂) * (t - c) ^ 2 := by
    ext t; rfl
  have haff :
      (fun t : ℝ ↦ a₀ + a₁ * (t - c)) = (fun _ ↦ a₀) + a₁ • fun t ↦ t - c := by
    ext t; simp [smul_eq_mul]
  have hsq :
      (fun t : ℝ ↦ ((1 / 2 : ℝ) * a₂) * (t - c) ^ 2) =
        ((1 / 2 : ℝ) * a₂) • fun t ↦ (t - c) ^ 2 := by
    ext t; simp [smul_eq_mul]
  have hcd_smul : ContDiff ℝ 1 (a₁ • fun t : ℝ ↦ t - c) :=
    (contDiff_id.sub contDiff_const).const_smul a₁
  rw [hsplit, twoSidedCaputoDerivOrder_add (n := 1) (by simpa using hα) hc_aff hc_sq,
    haff, twoSidedCaputoDerivOrder_add (n := 1) (by simpa using hα) contDiff_const hcd_smul,
    twoSidedCaputoDerivOrder_const le_rfl, zero_add, twoSidedCaputoDerivOrder_const_smul,
    twoSidedCaputoDerivOrder_one_sub_const hα, hsq, twoSidedCaputoDerivOrder_const_smul,
    twoSidedCaputoDerivOrder_one_sq_sub_const hα]

/-- Exact evaluation of `|x - c| * twoSidedCaputoDerivOrder 2 (1 + α) c` on a scalar quadratic
polynomial `t ↦ a₀ + a₁ * (t - c) + (1 / 2) * a₂ * (t - c) ^ 2` for `α < 1`. -/
theorem twoSidedCaputoDerivOrder_two_one_add_quadratic {α c a₀ a₁ a₂ x : ℝ} (hα : α < 1) :
    |x - c| * twoSidedCaputoDerivOrder 2 (1 + α) c
        (fun t ↦ a₀ + a₁ * (t - c) + (1 / 2 : ℝ) * a₂ * (t - c) ^ 2) x =
      ((1 / 2 : ℝ) * a₂) * (2 / Real.Gamma (2 - α) * |x - c| ^ (1 - α) * (x - c)) := by
  have hc_aff : ContDiff ℝ 2 (fun t : ℝ ↦ a₀ + a₁ * (t - c)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hc_sq : ContDiff ℝ 2 (fun t : ℝ ↦ ((1 / 2 : ℝ) * a₂) * (t - c) ^ 2) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hsplit :
      (fun t : ℝ ↦ a₀ + a₁ * (t - c) + (1 / 2 : ℝ) * a₂ * (t - c) ^ 2) =
        (fun t ↦ a₀ + a₁ * (t - c)) + fun t ↦ ((1 / 2 : ℝ) * a₂) * (t - c) ^ 2 := by
    ext t; rfl
  have hsq :
      (fun t : ℝ ↦ ((1 / 2 : ℝ) * a₂) * (t - c) ^ 2) =
        ((1 / 2 : ℝ) * a₂) • fun t ↦ (t - c) ^ 2 := by
    ext t; simp [smul_eq_mul]
  rw [hsplit, twoSidedCaputoDerivOrder_add (n := 2) (by push_cast; linarith) hc_aff hc_sq,
    twoSidedCaputoDerivOrder_two_one_add_affine, zero_add, hsq,
    twoSidedCaputoDerivOrder_const_smul, mul_left_comm,
    twoSidedCaputoDerivOrder_two_one_add_sq_sub_const hα]

/-- Exact normalized smoothed Caputo derivative of a scalar quadratic polynomial around `c`
for `α ∈ (0, 1)` and `x ≠ c`. -/
theorem twoSidedCaputoDerivOrder_quadratic_normalized {α β c a₀ a₁ a₂ x : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hx : x ≠ c) :
    (twoSidedCaputoDerivOrder 1 α c (id : ℝ → ℝ) x)⁻¹ *
      (twoSidedCaputoDerivOrder 1 α c
          (fun t ↦ a₀ + a₁ * (t - c) + (1 / 2 : ℝ) * a₂ * (t - c) ^ 2) x +
        β * |x - c| * twoSidedCaputoDerivOrder 2 (1 + α) c
          (fun t ↦ a₀ + a₁ * (t - c) + (1 / 2 : ℝ) * a₂ * (t - c) ^ 2) x) =
      a₁ + (1 / (2 - α) + β) * a₂ * (x - c) := by
  have hα1 : α < 1 := hα.2
  have h2α : 2 - α ≠ 0 := by linarith
  have hG2 : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one h2α]
  have hrpow : |x - c| ^ (1 - α) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) _).ne'
  rw [twoSidedCaputoDerivOrder_one_id hα1, twoSidedCaputoDerivOrder_one_quadratic hα1,
    mul_assoc β, twoSidedCaputoDerivOrder_two_one_add_quadratic hα1, hG3]
  field_simp [h2α, hG2, hrpow]
  ring

end TwoSidedCaputo

end Papers.arxiv_2507_07674
