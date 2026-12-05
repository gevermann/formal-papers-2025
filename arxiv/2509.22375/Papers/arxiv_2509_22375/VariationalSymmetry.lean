module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Iñaki Esnaola, "Symmetry
   of concentration and scaling for self-bounding functions", arXiv:2509.22375,
   https://arxiv.org/abs/2509.22375. Original paper copyright (c) 2025 George Crowley,
   Iñaki Esnaola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_22375.Defs
public import «Papers».arxiv_2509_22375.EntropyAndHarris
public import PaperLib.Probability.Concentration.SubGamma

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Variational Legendre Optimization Symmetry and Sub-Gamma Rate Bounds

This module formalizes the variational Legendre optimization symmetry results (Theorem 7) and the
rational sub-Gamma rate and Chernoff exponent lower bounds from Section 4.1 of Crowley and
Esnaola (`arXiv:2509.22375`):

1. **Unified optimal exponential tilts (`lamStarUpper`, `lamStarLower`)**: closed-form optimizers
   $\lambda^*_+(M, \gamma, v, t) = \frac{2}{\gamma M}(1 - (1 + \gamma t / v)^{-1/2})$ and
   $\lambda^*_-(M, \gamma, v, t) = \frac{2}{\gamma M}(1 - (1 - \gamma t / v)^{-1/2})$ for
   $\gamma > 0$, extending continuously at $\gamma = 0$ to the sub-Gaussian tilts
   $t / (v M)$ and $-t / (v M)$.
2. **Variational optimization symmetry (Theorem 7)**: exact evaluation at the optimizers, global
   upper bounds over $(-\infty, 2 / (a M))$ and $(-\infty, 0]$, and `sSup` characterizations
   on $(0, 2 / (a M))$ and $(-\infty, 0)$ in terms of `ProbabilityTheory.subGammaRate`.
3. **Massart's rational sub-Gamma rate bounds and Chernoff exponent lower bounds**: the rational
   lower bounds $x^2 / (1 + x) \leq 2\,s(x)$ for $x \geq 0$ and
   $x^2 / (1 + x) \leq 2\,s(-x)$ for $0 \leq x \leq 1 / 2$, together with the unified
   Chernoff exponent lower bound $t^2 / (M (2 v + \gamma t))$ for all $\gamma \geq 0$.

## Main declarations

* `Papers.«arxiv-2509.22375».lamStarUpper`, `Papers.«arxiv-2509.22375».lamStarUpper_def`,
  `Papers.«arxiv-2509.22375».lamStarUpper_apply`,
  `Papers.«arxiv-2509.22375».lamStarUpper_zero_gamma`,
  `Papers.«arxiv-2509.22375».lamStarUpper_of_ne_zero`,
  `Papers.«arxiv-2509.22375».lamStarUpper_pos`, `Papers.«arxiv-2509.22375».lamStarUpper_lt`,
  `Papers.«arxiv-2509.22375».lamStarUpper_mem_Ioo`: unified upper-tail optimal exponential tilt
  and its interval bounds.
* `Papers.«arxiv-2509.22375».lamStarLower`, `Papers.«arxiv-2509.22375».lamStarLower_def`,
  `Papers.«arxiv-2509.22375».lamStarLower_apply`,
  `Papers.«arxiv-2509.22375».lamStarLower_zero_gamma`,
  `Papers.«arxiv-2509.22375».lamStarLower_of_ne_zero`,
  `Papers.«arxiv-2509.22375».lamStarLower_neg`: unified lower-tail optimal exponential tilt
  and its strict negativity.
* `Papers.«arxiv-2509.22375».optimisation_upper_eq`,
  `Papers.«arxiv-2509.22375».optimisation_upper_le`,
  `Papers.«arxiv-2509.22375».sSup_optimisation_upper`,
  `Papers.«arxiv-2509.22375».optimisation_lower_eq`,
  `Papers.«arxiv-2509.22375».optimisation_lower_le`,
  `Papers.«arxiv-2509.22375».sSup_optimisation_lower`: Theorem 7 variational optimization
  symmetry identities, global upper bounds, and `sSup` evaluations.
* `Papers.«arxiv-2509.22375».div_le_two_mul_subGammaRate`,
  `Papers.«arxiv-2509.22375».div_le_two_mul_subGammaRate_neg`: Massart's rational lower bounds on
  `ProbabilityTheory.subGammaRate`.
* `Papers.«arxiv-2509.22375».t_mul_lamStarUpper_sub_cgf_ge`,
  `Papers.«arxiv-2509.22375».neg_t_mul_lamStarLower_sub_cgf_ge`: unified Chernoff exponent lower
  bounds for all $\gamma \geq 0$.

## Source correspondence

* `Draft.tex`:
  - Section 4.1, Theorem 7 (`\label{theorem:optimisation_symmetry}`, lines 290–313):
    `lamStarUpper`, `lamStarLower`, `optimisation_upper_eq`, `optimisation_upper_le`,
    `sSup_optimisation_upper`, `optimisation_lower_eq`, `optimisation_lower_le`,
    `sSup_optimisation_lower`.
  - Section 4.1, proof of Theorem 3 (lines 374–383): `div_le_two_mul_subGammaRate`,
    `div_le_two_mul_subGammaRate_neg`, `t_mul_lamStarUpper_sub_cgf_ge`,
    `neg_t_mul_lamStarLower_sub_cgf_ge`.
-/

public section

namespace Papers.arxiv_2509_22375

open ProbabilityTheory Set

/-! ### 1. Unified Optimal Exponential Tilts -/

section OptimalTilts

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = (√x)⁻¹ := by
  rw [Real.rpow_neg hx (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]

/-- Unified upper-tail optimal exponential tilt $\lambda^*_+(M, \gamma, v, t)$, equal to
$t / (v M)$ when $\gamma = 0$ and
$\frac{2}{\gamma M}\left(1 - \left(1 + \frac{\gamma t}{v}\right)^{-1/2}\right)$
when $\gamma \neq 0$. -/
@[expose] noncomputable def lamStarUpper (M gamma v t : ℝ) : ℝ :=
  if gamma = 0 then t / (v * M)
  else (2 / (gamma * M)) * (1 - (1 + gamma * t / v) ^ (-(1 / 2 : ℝ)))

/-- Definitional unfolding of `lamStarUpper`. -/
theorem lamStarUpper_def (M gamma v t : ℝ) :
    lamStarUpper M gamma v t =
      if gamma = 0 then t / (v * M)
      else (2 / (gamma * M)) * (1 - (1 + gamma * t / v) ^ (-(1 / 2 : ℝ))) :=
  rfl

/-- Pointwise evaluation of `lamStarUpper`. -/
@[simp, grind =]
theorem lamStarUpper_apply (M gamma v t : ℝ) :
    lamStarUpper M gamma v t =
      if gamma = 0 then t / (v * M)
      else (2 / (gamma * M)) * (1 - (1 + gamma * t / v) ^ (-(1 / 2 : ℝ))) :=
  rfl

/-- Specialization of `lamStarUpper` at $\gamma = 0$. -/
theorem lamStarUpper_zero_gamma (M v t : ℝ) :
    lamStarUpper M 0 v t = t / (v * M) := by
  simp

/-- Closed-form expression for `lamStarUpper` when $\gamma \neq 0$. -/
theorem lamStarUpper_of_ne_zero {gamma : ℝ} (hga : gamma ≠ 0) (M v t : ℝ) :
    lamStarUpper M gamma v t =
      (2 / (gamma * M)) * (1 - (1 + gamma * t / v) ^ (-(1 / 2 : ℝ))) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hga

/-- Strict positivity of `lamStarUpper M gamma v t` for `M, v, t > 0` and `0 ≤ gamma`. -/
theorem lamStarUpper_pos {M gamma v t : ℝ}
    (hM : 0 < M) (hga : 0 ≤ gamma) (hv : 0 < v) (ht : 0 < t) :
    0 < lamStarUpper M gamma v t := by
  rcases hga.eq_or_lt with rfl | hga_pos
  · rw [lamStarUpper_zero_gamma]
    positivity
  · have hx : 1 < 1 + gamma * t / v := by linarith [show 0 < gamma * t / v by positivity]
    have hsqrt : 1 < √(1 + gamma * t / v) := by
      rw [Real.lt_sqrt zero_le_one]
      linarith
    have hinv : (√(1 + gamma * t / v))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt
    rw [lamStarUpper_of_ne_zero hga_pos.ne', rpow_neg_half_eq_inv_sqrt (by positivity)]
    exact mul_pos (by positivity) (sub_pos.mpr hinv)

/-- Strict upper bound `lamStarUpper M gamma v t < 2 / (gamma * M)` for `M, gamma, v > 0` and
`0 ≤ t`. -/
theorem lamStarUpper_lt {M gamma v t : ℝ}
    (hM : 0 < M) (hga : 0 < gamma) (hv : 0 < v) (ht : 0 ≤ t) :
    lamStarUpper M gamma v t < 2 / (gamma * M) := by
  have hsqrt_pos : 0 < √(1 + gamma * t / v) := Real.sqrt_pos.mpr (by positivity)
  rw [lamStarUpper_of_ne_zero hga.ne', rpow_neg_half_eq_inv_sqrt (by positivity)]
  have hlt : 1 - (√(1 + gamma * t / v))⁻¹ < 1 := by
    linarith [inv_pos.mpr hsqrt_pos]
  calc (2 / (gamma * M)) * (1 - (√(1 + gamma * t / v))⁻¹)
      < (2 / (gamma * M)) * 1 := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = 2 / (gamma * M) := mul_one _

/-- `lamStarUpper M gamma v t` lies in `(0, 2 / (gamma * M))` for `M, gamma, v, t > 0`. -/
theorem lamStarUpper_mem_Ioo {M gamma v t : ℝ}
    (hM : 0 < M) (hga : 0 < gamma) (hv : 0 < v) (ht : 0 < t) :
    lamStarUpper M gamma v t ∈ Ioo 0 (2 / (gamma * M)) :=
  ⟨lamStarUpper_pos hM hga.le hv ht, lamStarUpper_lt hM hga hv ht.le⟩

/-- Unified lower-tail optimal exponential tilt $\lambda^*_-(M, \gamma, v, t)$, equal to
$-t / (v M)$ when $\gamma = 0$ and
$\frac{2}{\gamma M}\left(1 - \left(1 - \frac{\gamma t}{v}\right)^{-1/2}\right)$
when $\gamma \neq 0$. -/
@[expose] noncomputable def lamStarLower (M gamma v t : ℝ) : ℝ :=
  if gamma = 0 then -t / (v * M)
  else (2 / (gamma * M)) * (1 - (1 - gamma * t / v) ^ (-(1 / 2 : ℝ)))

/-- Definitional unfolding of `lamStarLower`. -/
theorem lamStarLower_def (M gamma v t : ℝ) :
    lamStarLower M gamma v t =
      if gamma = 0 then -t / (v * M)
      else (2 / (gamma * M)) * (1 - (1 - gamma * t / v) ^ (-(1 / 2 : ℝ))) :=
  rfl

/-- Pointwise evaluation of `lamStarLower`. -/
@[simp, grind =]
theorem lamStarLower_apply (M gamma v t : ℝ) :
    lamStarLower M gamma v t =
      if gamma = 0 then -t / (v * M)
      else (2 / (gamma * M)) * (1 - (1 - gamma * t / v) ^ (-(1 / 2 : ℝ))) :=
  rfl

/-- Specialization of `lamStarLower` at $\gamma = 0$. -/
theorem lamStarLower_zero_gamma (M v t : ℝ) :
    lamStarLower M 0 v t = -t / (v * M) := by
  simp

/-- Closed-form expression for `lamStarLower` when $\gamma \neq 0$. -/
theorem lamStarLower_of_ne_zero {gamma : ℝ} (hga : gamma ≠ 0) (M v t : ℝ) :
    lamStarLower M gamma v t =
      (2 / (gamma * M)) * (1 - (1 - gamma * t / v) ^ (-(1 / 2 : ℝ))) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hga

/-- Strict negativity of `lamStarLower M gamma v t` for `M, v, t > 0`, `0 ≤ gamma`, and
`gamma * t < v`. -/
theorem lamStarLower_neg {M gamma v t : ℝ}
    (hM : 0 < M) (hga : 0 ≤ gamma) (hv : 0 < v) (ht : 0 < t) (hgt : gamma * t < v) :
    lamStarLower M gamma v t < 0 := by
  rcases hga.eq_or_lt with rfl | hga_pos
  · rw [lamStarLower_zero_gamma]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (mul_pos hv hM)
  · have hx0 : 0 < 1 - gamma * t / v := sub_pos.mpr ((div_lt_one hv).mpr hgt)
    have hx1 : 1 - gamma * t / v < 1 := by linarith [show 0 < gamma * t / v by positivity]
    have hsqrt_pos : 0 < √(1 - gamma * t / v) := Real.sqrt_pos.mpr hx0
    have hsqrt_lt : √(1 - gamma * t / v) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith
    have hinv : 1 < (√(1 - gamma * t / v))⁻¹ := (one_lt_inv₀ hsqrt_pos).mpr hsqrt_lt
    rw [lamStarLower_of_ne_zero hga_pos.ne', rpow_neg_half_eq_inv_sqrt hx0.le]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hinv)

end OptimalTilts

/-! ### 2. Variational Optimization Symmetry (Theorem 7) -/

section OptimisationSymmetry

/-- Exact evaluation of the upper-tail Legendre objective at `lamStarUpper M a v t`. -/
theorem optimisation_upper_eq {a M v t : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hv : 0 < v) (ht : 0 ≤ t) :
    t * lamStarUpper M a v t -
        (v * M * lamStarUpper M a v t ^ 2) / (2 * (1 - a * M * lamStarUpper M a v t / 2)) =
      (4 * v / (a ^ 2 * M)) * subGammaRate (a * t / (2 * v)) := by
  let u : ℝ := a * t / (2 * v)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let r : ℝ := √(1 + 2 * u)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h12u : 1 + a * t / v = 1 + 2 * u := by dsimp [u]; ring
  have hlam : lamStarUpper M a v t = (2 / (a * M)) * (1 - r⁻¹) := by
    rw [lamStarUpper_of_ne_zero ha.ne', rpow_neg_half_eq_inv_sqrt (by positivity), h12u]
  rw [hlam, subGammaRate_def,
    show a * t / (2 * v) = u from rfl,
    show 1 - a * M * ((2 / (a * M)) * (1 - r⁻¹)) / 2 = r⁻¹ by field_simp; ring,
    show t = 2 * v * u / a by dsimp [u]; field_simp]
  field_simp
  linear_combination 2 * Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * u)

/-- Global upper bound for the upper-tail Legendre objective over all `a * M * lam < 2`. -/
theorem optimisation_upper_le {a M v t lam : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hv : 0 < v) (ht : 0 ≤ t) (hlam : a * M * lam < 2) :
    t * lam - (v * M * lam ^ 2) / (2 * (1 - a * M * lam / 2)) ≤
      (4 * v / (a ^ 2 * M)) * subGammaRate (a * t / (2 * v)) := by
  let w : ℝ := 1 - a * M * lam / 2
  have hw : 0 < w := by dsimp [w]; linarith
  let u : ℝ := a * t / (2 * v)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  let r : ℝ := √(1 + 2 * u)
  have hdiff :
      (4 * v / (a ^ 2 * M)) * subGammaRate (a * t / (2 * v)) -
        (t * lam - (v * M * lam ^ 2) / (2 * (1 - a * M * lam / 2))) =
      2 * v * (r * w - 1) ^ 2 / (a ^ 2 * M * w) := by
    rw [subGammaRate_def, show a * t / (2 * v) = u from rfl]
    change (4 * v / (a ^ 2 * M)) * (1 + u - r) -
        (t * lam - (v * M * lam ^ 2) / (2 * w)) =
      2 * v * (r * w - 1) ^ 2 / (a ^ 2 * M * w)
    rw [show t = 2 * v * u / a by dsimp [u]; field_simp,
      show lam = 2 * (1 - w) / (a * M) by dsimp [w]; field_simp; ring]
    field_simp
    linear_combination -2 * w ^ 2 * Real.sq_sqrt (by positivity : 0 ≤ 1 + 2 * u)
  have hnonneg : 0 ≤ 2 * v * (r * w - 1) ^ 2 / (a ^ 2 * M * w) := by positivity
  linarith

/-- Exact supremum value in the upper-tail variational problem of Theorem 7. -/
theorem sSup_optimisation_upper {a M v t : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hv : 0 < v) (ht : 0 < t) :
    sSup {y : ℝ | ∃ lam ∈ Ioo 0 (2 / (a * M)),
        y = t * lam - (v * M * lam ^ 2) / (2 * (1 - a * M * lam / 2))} =
      (4 * v / (a ^ 2 * M)) * subGammaRate (a * t / (2 * v)) := by
  set S : Set ℝ := {y : ℝ | ∃ lam ∈ Ioo 0 (2 / (a * M)),
    y = t * lam - (v * M * lam ^ 2) / (2 * (1 - a * M * lam / 2))}
  have hmem : (4 * v / (a ^ 2 * M)) * subGammaRate (a * t / (2 * v)) ∈ S :=
    ⟨lamStarUpper M a v t, lamStarUpper_mem_Ioo hM ha hv ht,
      (optimisation_upper_eq ha hM hv ht.le).symm⟩
  have hbdd : BddAbove S := by
    refine ⟨(4 * v / (a ^ 2 * M)) * subGammaRate (a * t / (2 * v)), ?_⟩
    rintro y ⟨lam, hlam, rfl⟩
    have hlam' : a * M * lam < 2 := by
      have hlt := (lt_div_iff₀ (mul_pos ha hM)).mp hlam.2
      linarith
    exact optimisation_upper_le ha hM hv ht.le hlam'
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup hbdd hmem)
  rintro y ⟨lam, hlam, rfl⟩
  have hlam' : a * M * lam < 2 := by
    have hlt := (lt_div_iff₀ (mul_pos ha hM)).mp hlam.2
    linarith
  exact optimisation_upper_le ha hM hv ht.le hlam'

/-- Exact evaluation of the lower-tail Legendre objective at `lamStarLower M a v t`. -/
theorem optimisation_lower_eq {a M v t : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hv : 0 < v) (ht : 0 ≤ t) (hat : a * t < v) :
    -t * lamStarLower M a v t -
        (v * M * lamStarLower M a v t ^ 2) / (2 * (1 - a * M * lamStarLower M a v t / 2)) =
      (4 * v / (a ^ 2 * M)) * subGammaRate (-a * t / (2 * v)) := by
  let u : ℝ := a * t / (2 * v)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : 0 < 1 - 2 * u := by
    have hlt : a * t / v < 1 := (div_lt_one hv).mpr hat
    have h2 : 2 * u = a * t / v := by dsimp [u]; ring
    linarith
  let r : ℝ := √(1 - 2 * u)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hu1
  have h12u : 1 - a * t / v = 1 - 2 * u := by dsimp [u]; ring
  have h2u : 1 + 2 * (-a * t / (2 * v)) = 1 - 2 * u := by dsimp [u]; ring
  have hlam : lamStarLower M a v t = (2 / (a * M)) * (1 - r⁻¹) := by
    rw [lamStarLower_of_ne_zero ha.ne', rpow_neg_half_eq_inv_sqrt (by linarith [h12u]), h12u]
  rw [hlam, subGammaRate_def, h2u,
    show -a * t / (2 * v) = -u by dsimp [u]; ring,
    show 1 - a * M * ((2 / (a * M)) * (1 - r⁻¹)) / 2 = r⁻¹ by field_simp; ring,
    show t = 2 * v * u / a by dsimp [u]; field_simp]
  field_simp
  linear_combination 2 * Real.sq_sqrt hu1.le

/-- Global upper bound for the lower-tail Legendre objective over all `lam ≤ 0` and
`a * t ≤ v`. -/
theorem optimisation_lower_le {a M v t lam : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hv : 0 < v) (ht : 0 ≤ t) (hat : a * t ≤ v) (hlam : lam ≤ 0) :
    -t * lam - (v * M * lam ^ 2) / (2 * (1 - a * M * lam / 2)) ≤
      (4 * v / (a ^ 2 * M)) * subGammaRate (-a * t / (2 * v)) := by
  let w : ℝ := 1 - a * M * lam / 2
  have hw : 0 < w := by
    have hprod : a * M * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hlam
    dsimp [w]
    linarith
  let u : ℝ := a * t / (2 * v)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : 0 ≤ 1 - 2 * u := by
    have hle : a * t / v ≤ 1 := (div_le_one hv).mpr hat
    have h2 : 2 * u = a * t / v := by dsimp [u]; ring
    linarith
  let r : ℝ := √(1 - 2 * u)
  have h2u : 1 + 2 * (-a * t / (2 * v)) = 1 - 2 * u := by dsimp [u]; ring
  have hdiff :
      (4 * v / (a ^ 2 * M)) * subGammaRate (-a * t / (2 * v)) -
        (-t * lam - (v * M * lam ^ 2) / (2 * (1 - a * M * lam / 2))) =
      2 * v * (r * w - 1) ^ 2 / (a ^ 2 * M * w) := by
    rw [subGammaRate_def, h2u, show -a * t / (2 * v) = -u by dsimp [u]; ring]
    change (4 * v / (a ^ 2 * M)) * (1 + -u - r) -
        (-t * lam - (v * M * lam ^ 2) / (2 * w)) =
      2 * v * (r * w - 1) ^ 2 / (a ^ 2 * M * w)
    rw [show t = 2 * v * u / a by dsimp [u]; field_simp,
      show lam = 2 * (1 - w) / (a * M) by dsimp [w]; field_simp; ring]
    field_simp
    linear_combination -2 * w ^ 2 * Real.sq_sqrt hu1
  have hnonneg : 0 ≤ 2 * v * (r * w - 1) ^ 2 / (a ^ 2 * M * w) := by positivity
  linarith

/-- Exact supremum value in the lower-tail variational problem of Theorem 7 for `a * t < v`. -/
theorem sSup_optimisation_lower {a M v t : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hv : 0 < v) (ht : 0 < t) (hat : a * t < v) :
    sSup {y : ℝ | ∃ lam < 0,
        y = -t * lam - (v * M * lam ^ 2) / (2 * (1 - a * M * lam / 2))} =
      (4 * v / (a ^ 2 * M)) * subGammaRate (-a * t / (2 * v)) := by
  set S : Set ℝ := {y : ℝ | ∃ lam < 0,
    y = -t * lam - (v * M * lam ^ 2) / (2 * (1 - a * M * lam / 2))}
  have hmem : (4 * v / (a ^ 2 * M)) * subGammaRate (-a * t / (2 * v)) ∈ S :=
    ⟨lamStarLower M a v t, lamStarLower_neg hM ha.le hv ht hat,
      (optimisation_lower_eq ha hM hv ht.le hat).symm⟩
  have hbdd : BddAbove S := by
    refine ⟨(4 * v / (a ^ 2 * M)) * subGammaRate (-a * t / (2 * v)), ?_⟩
    rintro y ⟨lam, hlam, rfl⟩
    exact optimisation_lower_le ha hM hv ht.le hat.le hlam.le
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup hbdd hmem)
  rintro y ⟨lam, hlam, rfl⟩
  exact optimisation_lower_le ha hM hv ht.le hat.le hlam.le

end OptimisationSymmetry

/-! ### 3. Massart's Rational Sub-Gamma Rate Bounds and Chernoff Exponents -/

section SubGammaChernoffBounds

/-- Massart's rational lower bound $x^2 / (1 + x) \leq 2\,s(x)$ for $x \geq 0$. -/
theorem div_le_two_mul_subGammaRate {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (1 + x) ≤ 2 * subGammaRate x := by
  have h := div_le_subGammaRate hx
  have heq : x ^ 2 / (1 + x) = 2 * (x ^ 2 / (2 * (1 + x))) := by field_simp
  linarith

/-- Massart's rational lower bound $x^2 / (1 + x) \leq 2\,s(-x)$ for $0 \leq x \leq 1 / 2$. -/
theorem div_le_two_mul_subGammaRate_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ^ 2 / (1 + x) ≤ 2 * subGammaRate (-x) := by
  have h1x : 0 < 1 + x := by linarith
  have h12x : 0 ≤ 1 - 2 * x := by linarith
  have hrhs : 0 ≤ 1 - x - x ^ 2 / (2 * (1 + x)) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have hsq : √(1 - 2 * x) ≤ 1 - x - x ^ 2 / (2 * (1 + x)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs, ?_⟩
    have hpoly : 4 * (1 + x) ^ 2 * (1 - 2 * x) ≤
        (2 * (1 + x) * (1 - x) - x ^ 2) ^ 2 := by
      have hid : (2 * (1 + x) * (1 - x) - x ^ 2) ^ 2 - 4 * (1 + x) ^ 2 * (1 - 2 * x) =
          x ^ 3 * (8 + 9 * x) := by ring
      have hpos : 0 ≤ x ^ 3 * (8 + 9 * x) := by positivity
      linarith
    have hdiv : 1 - 2 * x ≤ ((2 * (1 + x) * (1 - x) - x ^ 2) / (2 * (1 + x))) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      linarith
    convert hdiv using 2
    field_simp
  have hhalf : x ^ 2 / (1 + x) = 2 * (x ^ 2 / (2 * (1 + x))) := by field_simp
  rw [subGammaRate_def, show 1 + -x - √(1 + 2 * -x) = 1 - x - √(1 - 2 * x) by ring]
  linarith

private lemma chernoff_rational_scale {M gamma v t : ℝ}
    (hM : 0 < M) (hga : 0 < gamma) (hv : 0 < v) (ht : 0 ≤ t) :
    t ^ 2 / (M * (2 * v + gamma * t)) =
      (2 * v / (gamma ^ 2 * M)) * ((gamma * t / (2 * v)) ^ 2 / (1 + gamma * t / (2 * v))) := by
  have hden1 : (0 : ℝ) < M * (2 * v + gamma * t) := by positivity
  have hden2 : (0 : ℝ) < 1 + gamma * t / (2 * v) := by positivity
  field_simp [hga.ne', hM.ne', hv.ne', hden1.ne', hden2.ne']

/-- Unified Chernoff exponent lower bound at the optimal upper tilt `lamStarUpper` for any
$\gamma \geq 0$. -/
theorem t_mul_lamStarUpper_sub_cgf_ge {M gamma v t : ℝ}
    (hM : 0 < M) (hga : 0 ≤ gamma) (hv : 0 < v) (ht : 0 < t) :
    t ^ 2 / (M * (2 * v + gamma * t)) ≤
      t * lamStarUpper M gamma v t -
        v * (M * lamStarUpper M gamma v t ^ 2 /
          (2 * (1 - gamma * lamStarUpper M gamma v t * M / 2))) := by
  rcases hga.eq_or_lt with rfl | hga_pos
  · simp only [lamStarUpper_zero_gamma, zero_mul, add_zero]
    field_simp [hM.ne', hv.ne']
    norm_num
  · have hopt := optimisation_upper_eq hga_pos hM hv ht.le
    have hrate := div_le_two_mul_subGammaRate (by positivity : 0 ≤ gamma * t / (2 * v))
    have hcomm :
        v * (M * lamStarUpper M gamma v t ^ 2 /
          (2 * (1 - gamma * lamStarUpper M gamma v t * M / 2))) =
        (v * M * lamStarUpper M gamma v t ^ 2) /
          (2 * (1 - gamma * M * lamStarUpper M gamma v t / 2)) := by ring
    rw [chernoff_rational_scale hM hga_pos hv ht.le, hcomm, hopt,
      show (4 * v / (gamma ^ 2 * M)) * subGammaRate (gamma * t / (2 * v)) =
        (2 * v / (gamma ^ 2 * M)) * (2 * subGammaRate (gamma * t / (2 * v))) by ring]
    exact mul_le_mul_of_nonneg_left hrate (by positivity)

/-- Unified Chernoff exponent lower bound at the optimal lower tilt `lamStarLower` for any
$\gamma \geq 0$ with $\gamma t < v$. -/
theorem neg_t_mul_lamStarLower_sub_cgf_ge {M gamma v t : ℝ}
    (hM : 0 < M) (hga : 0 ≤ gamma) (hv : 0 < v) (ht : 0 < t) (hgt : gamma * t < v) :
    t ^ 2 / (M * (2 * v + gamma * t)) ≤
      -t * lamStarLower M gamma v t -
        v * (M * lamStarLower M gamma v t ^ 2 /
          (2 * (1 - gamma * lamStarLower M gamma v t * M / 2))) := by
  rcases hga.eq_or_lt with rfl | hga_pos
  · simp only [lamStarLower_zero_gamma, zero_mul, add_zero]
    field_simp [hM.ne', hv.ne']
    norm_num
  · have hx0 : 0 ≤ gamma * t / (2 * v) := by positivity
    have hx1 : gamma * t / (2 * v) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    have hopt := optimisation_lower_eq hga_pos hM hv ht.le hgt
    have hrate := div_le_two_mul_subGammaRate_neg hx0 hx1
    rw [show -(gamma * t / (2 * v)) = -gamma * t / (2 * v) by ring] at hrate
    have hcomm :
        v * (M * lamStarLower M gamma v t ^ 2 /
          (2 * (1 - gamma * lamStarLower M gamma v t * M / 2))) =
        (v * M * lamStarLower M gamma v t ^ 2) /
          (2 * (1 - gamma * M * lamStarLower M gamma v t / 2)) := by ring
    rw [chernoff_rational_scale hM hga_pos hv ht.le, hcomm, hopt,
      show (4 * v / (gamma ^ 2 * M)) * subGammaRate (-gamma * t / (2 * v)) =
        (2 * v / (gamma ^ 2 * M)) * (2 * subGammaRate (-gamma * t / (2 * v))) by ring]
    exact mul_le_mul_of_nonneg_left hrate (by positivity)

end SubGammaChernoffBounds

end Papers.arxiv_2509_22375
