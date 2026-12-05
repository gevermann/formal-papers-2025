module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, Shun Sato, Takayasu
   Matsuo, "Essential Convergence Rates of Continuous-Time Models for Optimization Methods",
   arXiv:2512.23317, https://arxiv.org/abs/2512.23317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23317.Defs
public import Papers.arxiv_2512_23317.ShiftedNesterovExample
public import Papers.arxiv_2512_23317.ShiftedNesterovRate

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4.3 Case 1 Counterexample (`\eqref{eq:rate:NAGS}`, L186 & L873)

Explicit Case 1 counterexample (`nags_finite_t_counterexample`) showing that on
$\mathcal{S}_{0, L}$, the finite-time gradient-norm inequality
$\min_{0 \le s \le t} \|\nabla f(x(s) + b \dot{x}(s))\|^2 \le
\frac{18 \|x_0 - x^\star\|^2}{7 b t^3}$
from `\eqref{eq:rate:NAGS}` (L186) and L873 fails at `t = 2` for `E = ℝ`, `L = 20`, `b = 1`,
`α = id`, `x₀ = 1`, `xStar = 0`, and a globally convex $20$-smooth objective `ceF` built by
integrating a monotone $20$-Lipschitz derivative `cePhi` matched to an explicit piecewise rational
solution `(ceX, ceV)` (`‖∇f‖² = 9 / 25 > 9 / 28` throughout `[0, 2]`).

This complements the asymptotic repair `nags_rate_convex_asymptotic` in
`Papers.arxiv_2512_23317.ShiftedNesterovRate` and notes the missing `^2` exponent typo in L873.

## Source correspondence

* `arxiv.tex` Section 1 (`\eqref{eq:rate:NAGS}`, L186) & Section 4.3 (L873):
  `ceG`, `ceY`, `ceX`, `ceV`, `ceZ`, `exists_ceZ_eq_clamp`, `cePhi`, `ceF`,
  `ceF_smoothStronglyConvex`, `ceF_isMinOn`, `isOdeSolution_ce`, `nags_finite_t_counterexample`.

## Formalization Notes

* `arxiv.tex` L873 prints `‖x₀ - xStar‖` missing `^2` (contrast L186), and even with `^2`, the
  finite-time bound `∀ t > 0` fails at `t = 2` for `ceF ∈ \mathcal{S}_{0, 20}`
  (`nags_finite_t_counterexample`), repaired asymptotically by `nags_rate_convex_asymptotic`.
-/

public section

open Filter Set Topology
open scoped Interval

namespace Papers.arxiv_2512_23317

/-! ### 1. Explicit piecewise polynomial trajectory and gradient profile -/

section CounterexampleConstruction

private theorem hasDerivAt_piecewise {h h₁ h₂ : ℝ → ℝ} {a d : ℝ}
    (hleft : ∀ᶠ s in 𝓝[≤] a, h s = h₁ s) (hright : ∀ᶠ s in 𝓝[≥] a, h s = h₂ s)
    (hd₁ : HasDerivAt h₁ d a) (hd₂ : HasDerivAt h₂ d a) : HasDerivAt h d a := by
  have hL : HasDerivWithinAt h d (Set.Iic a) a :=
    hd₁.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hleft (Set.mem_Iic.2 le_rfl)
  have hR : HasDerivWithinAt h d (Set.Ici a) a :=
    hd₂.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hright (Set.mem_Ici.2 le_rfl)
  have hu := hL.union hR
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu

/-- Piecewise gradient profile $g(s)$ along the trajectory on $[0, \infty)$. -/
noncomputable def ceG (s : ℝ) : ℝ :=
  if s ≤ 2 then 3 / 5
  else if s ≤ 7 / 2 then (7 - 2 * s) ^ 2 / 15
  else 0

/-- Definitional unfolding of `ceG`. -/
theorem ceG_def : ceG = fun s ↦
    if s ≤ 2 then 3 / 5
    else if s ≤ 7 / 2 then (7 - 2 * s) ^ 2 / 15
    else 0 := by rfl

/-- Pointwise evaluation of `ceG`. -/
@[simp, grind =]
theorem ceG_apply (s : ℝ) : ceG s =
    if s ≤ 2 then 3 / 5
    else if s ≤ 7 / 2 then (7 - 2 * s) ^ 2 / 15
    else 0 := by rfl

/-- Velocity component $y(t) = \dot{x}(t)$ for the Section 4.3 counterexample. -/
noncomputable def ceY (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 2 then -(3 / 20) * t
  else if t ≤ 7 / 2 then
    352 / (225 * t ^ 3) - 49 / 60 * t + 28 / 75 * t ^ 2 - 2 / 45 * t ^ 3
  else -10569 / (1600 * t ^ 3)

/-- Definitional unfolding of `ceY`. -/
theorem ceY_def : ceY = fun t ↦
    if t ≤ 0 then 0
    else if t ≤ 2 then -(3 / 20) * t
    else if t ≤ 7 / 2 then
      352 / (225 * t ^ 3) - 49 / 60 * t + 28 / 75 * t ^ 2 - 2 / 45 * t ^ 3
    else -10569 / (1600 * t ^ 3) := by rfl

/-- Pointwise evaluation of `ceY`. -/
@[simp, grind =]
theorem ceY_apply (t : ℝ) : ceY t =
    if t ≤ 0 then 0
    else if t ≤ 2 then -(3 / 20) * t
    else if t ≤ 7 / 2 then
      352 / (225 * t ^ 3) - 49 / 60 * t + 28 / 75 * t ^ 2 - 2 / 45 * t ^ 3
    else -10569 / (1600 * t ^ 3) := by rfl

/-- Position trajectory $x(t)$ for the Section 4.3 counterexample. -/
noncomputable def ceX (t : ℝ) : ℝ :=
  if t ≤ 0 then 1
  else if t ≤ 2 then 1 - 3 / 40 * t ^ 2
  else if t ≤ 7 / 2 then
    77 / 45 - 176 / (225 * t ^ 2) - 49 / 120 * t ^ 2 + 28 / 225 * t ^ 3 - 1 / 90 * t ^ 4
  else 7 / 160 + 10569 / (3200 * t ^ 2)

/-- Definitional unfolding of `ceX`. -/
theorem ceX_def : ceX = fun t ↦
    if t ≤ 0 then 1
    else if t ≤ 2 then 1 - 3 / 40 * t ^ 2
    else if t ≤ 7 / 2 then
      77 / 45 - 176 / (225 * t ^ 2) - 49 / 120 * t ^ 2 + 28 / 225 * t ^ 3 - 1 / 90 * t ^ 4
    else 7 / 160 + 10569 / (3200 * t ^ 2) := by rfl

/-- Pointwise evaluation of `ceX`. -/
@[simp, grind =]
theorem ceX_apply (t : ℝ) : ceX t =
    if t ≤ 0 then 1
    else if t ≤ 2 then 1 - 3 / 40 * t ^ 2
    else if t ≤ 7 / 2 then
      77 / 45 - 176 / (225 * t ^ 2) - 49 / 120 * t ^ 2 + 28 / 225 * t ^ 3 - 1 / 90 * t ^ 4
    else 7 / 160 + 10569 / (3200 * t ^ 2) := by rfl

/-- Momentum state $v(t) = x(t) + \frac{t}{2} y(t)$ ($v(0) = 1$). -/
noncomputable def ceV (t : ℝ) : ℝ :=
  if t = 0 then 1 else ceX t + (t / 2) * ceY t

/-- Definitional unfolding of `ceV`. -/
theorem ceV_def : ceV = fun t ↦ if t = 0 then 1 else ceX t + (t / 2) * ceY t := by rfl

/-- Pointwise evaluation of `ceV`. -/
@[simp, grind =]
theorem ceV_apply (t : ℝ) : ceV t = if t = 0 then 1 else ceX t + (t / 2) * ceY t := by rfl

/-- Shifted coordinate $z(t) = x(t) + y(t)$ along `(ceX, ceV)`. -/
noncomputable def ceZ (t : ℝ) : ℝ := ceX t + ceY t

/-- Definitional unfolding of `ceZ`. -/
theorem ceZ_def : ceZ = fun t ↦ ceX t + ceY t := by rfl

/-- Pointwise evaluation of `ceZ`. -/
@[simp, grind =]
theorem ceZ_apply (t : ℝ) : ceZ t = ceX t + ceY t := by rfl

private noncomputable def ceY1 (t : ℝ) : ℝ := -(3 / 20) * t
private noncomputable def ceY2 (t : ℝ) : ℝ :=
  352 / (225 * t ^ 3) - 49 / 60 * t + 28 / 75 * t ^ 2 - 2 / 45 * t ^ 3
private noncomputable def ceY3 (t : ℝ) : ℝ := -10569 / (1600 * t ^ 3)

private noncomputable def ceX1 (t : ℝ) : ℝ := 1 - 3 / 40 * t ^ 2
private noncomputable def ceX2 (t : ℝ) : ℝ :=
  77 / 45 - 176 / (225 * t ^ 2) - 49 / 120 * t ^ 2 + 28 / 225 * t ^ 3 - 1 / 90 * t ^ 4
private noncomputable def ceX3 (t : ℝ) : ℝ := 7 / 160 + 10569 / (3200 * t ^ 2)

private theorem ceY1_two : ceY1 2 = -(3 / 10) := by norm_num [ceY1]
private theorem ceY2_two : ceY2 2 = -(3 / 10) := by norm_num [ceY2]
private theorem ceY2_72 : ceY2 (7 / 2) = ceY3 (7 / 2) := by norm_num [ceY2, ceY3]
private theorem ceX1_two : ceX1 2 = 7 / 10 := by norm_num [ceX1]
private theorem ceX2_two : ceX2 2 = 7 / 10 := by norm_num [ceX2]
private theorem ceX2_72 : ceX2 (7 / 2) = ceX3 (7 / 2) := by norm_num [ceX2, ceX3]

private theorem ceY_eq_on_Icc02 {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : ceY t = ceY1 t := by
  rw [ceY_apply]
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [ceY1]
  · simp [not_le.2 ht_pos, ht2, ceY1]

private theorem ceY_eq_on_Icc27 {t : ℝ} (ht2 : 2 ≤ t) (ht7 : t ≤ 7 / 2) : ceY t = ceY2 t := by
  rw [ceY_apply]
  rcases ht2.eq_or_lt with rfl | hgt
  · simp [ceY2_two]; norm_num [ceY2]
  · simp [show ¬ t ≤ 0 by linarith, show ¬ t ≤ 2 by linarith, ht7, ceY2]

private theorem ceY_eq_on_Ici7 {t : ℝ} (ht7 : 7 / 2 ≤ t) : ceY t = ceY3 t := by
  rw [ceY_apply]
  rcases ht7.eq_or_lt with rfl | hgt
  · simp; norm_num [ceY3]
  · simp [show ¬ t ≤ 0 by linarith, show ¬ t ≤ 2 by linarith, not_le.2 hgt, ceY3]

private theorem ceX_eq_on_Icc02 {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : ceX t = ceX1 t := by
  rw [ceX_apply]
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [ceX1]
  · simp [not_le.2 ht_pos, ht2, ceX1]

private theorem ceX_eq_on_Icc27 {t : ℝ} (ht2 : 2 ≤ t) (ht7 : t ≤ 7 / 2) : ceX t = ceX2 t := by
  rw [ceX_apply]
  rcases ht2.eq_or_lt with rfl | hgt
  · simp [ceX2_two]; norm_num [ceX2]
  · simp [show ¬ t ≤ 0 by linarith, show ¬ t ≤ 2 by linarith, ht7, ceX2]

private theorem ceX_eq_on_Ici7 {t : ℝ} (ht7 : 7 / 2 ≤ t) : ceX t = ceX3 t := by
  rw [ceX_apply]
  rcases ht7.eq_or_lt with rfl | hgt
  · simp; norm_num [ceX3]
  · simp [show ¬ t ≤ 0 by linarith, show ¬ t ≤ 2 by linarith, not_le.2 hgt, ceX3]

private theorem hasDerivAt_ceY1 (t : ℝ) : HasDerivAt ceY1 (-(3 / 20)) t := by
  have h : ceY1 = fun s ↦ -(3 / 20) * s := rfl
  rw [h]
  simpa using (hasDerivAt_id t).const_mul (-(3 / 20 : ℝ))

private noncomputable def ceG2 (s : ℝ) : ℝ := (7 - 2 * s) ^ 2 / 15

private theorem ceG_eq_on_Icc02 {t : ℝ} (ht2 : t ≤ 2) : ceG t = 3 / 5 := by
  simp [ceG_apply, ht2]

private theorem ceG_eq_on_Icc27 {t : ℝ} (ht2 : 2 ≤ t) (ht7 : t ≤ 7 / 2) :
    ceG t = ceG2 t := by
  rw [ceG_apply]
  rcases ht2.eq_or_lt with rfl | hgt
  · norm_num [ceG2]
  · simp [not_le.2 hgt, ht7, ceG2]

private theorem ceG_eq_on_Ici7 {t : ℝ} (ht7 : 7 / 2 ≤ t) : ceG t = 0 := by
  rw [ceG_apply]
  rcases ht7.eq_or_lt with rfl | hgt
  · norm_num
  · simp [show ¬ t ≤ 2 by linarith, not_le.2 hgt]

private theorem ceG_nonneg (t : ℝ) : 0 ≤ ceG t := by
  rw [ceG_apply]
  split_ifs <;> positivity

private theorem ceG_antitoneOn : AntitoneOn ceG (Set.Icc 2 (7 / 2)) := by
  intro t₁ ht₁ t₂ ht₂ h12
  rw [ceG_eq_on_Icc27 ht₁.1 ht₁.2, ceG_eq_on_Icc27 ht₂.1 ht₂.2, ceG2, ceG2]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact pow_le_pow_left₀ (by linarith [ht₂.2]) (by linarith) 2

private theorem hasDerivAt_ceY2 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt ceY2 (-ceG2 t - 3 * ceY2 t / t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 352 / (225 * s ^ 3))
      ((352 / 225 : ℝ) * (-(3 * t ^ 2) / (t ^ 3) ^ 2)) t := by
    have hinv := ((hasDerivAt_pow 3 t).inv (pow_ne_zero 3 ht)).const_mul (352 / 225 : ℝ)
    convert hinv using 1
    ext s; simp [Pi.inv_apply]; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (49 / 60 : ℝ) * s) (49 / 60) t := by
    simpa using (hasDerivAt_id t).const_mul (49 / 60 : ℝ)
  have h3 : HasDerivAt (fun s : ℝ ↦ (28 / 75 : ℝ) * s ^ 2) ((28 / 75 : ℝ) * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (28 / 75 : ℝ)
  have h4 : HasDerivAt (fun s : ℝ ↦ (2 / 45 : ℝ) * s ^ 3) ((2 / 45 : ℝ) * (3 * t ^ 2)) t := by
    simpa using (hasDerivAt_pow 3 t).const_mul (2 / 45 : ℝ)
  convert ((h1.sub h2).add h3).sub h4 using 1
  · ext s; simp [ceY2]
  · dsimp only [ceY2, ceG2]
    field_simp [ht]
    ring

private theorem hasDerivAt_ceY3 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt ceY3 (-3 * ceY3 t / t) t := by
  have hinv := ((hasDerivAt_pow 3 t).inv (pow_ne_zero 3 ht)).const_mul (-10569 / 1600 : ℝ)
  convert hinv using 1
  · ext s; simp [ceY3, Pi.inv_apply]; ring
  · dsimp only [ceY3]
    field_simp [ht]
    ring

private theorem hasDerivAt_ceX1 (t : ℝ) : HasDerivAt ceX1 (ceY1 t) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (3 / 40 : ℝ))
  convert h using 1
  · ext s; simp [ceX1]
  · simp [ceY1]; ring

private theorem hasDerivAt_ceX2 {t : ℝ} (ht : t ≠ 0) : HasDerivAt ceX2 (ceY2 t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 176 / (225 * s ^ 2))
      ((176 / 225 : ℝ) * (-(2 * t) / (t ^ 2) ^ 2)) t := by
    have hinv := ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul (176 / 225 : ℝ)
    convert hinv using 1
    · ext s; simp [Pi.inv_apply]; ring
    · simp
  have h2 : HasDerivAt (fun s : ℝ ↦ (49 / 120 : ℝ) * s ^ 2) ((49 / 120 : ℝ) * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (49 / 120 : ℝ)
  have h3 : HasDerivAt (fun s : ℝ ↦ (28 / 225 : ℝ) * s ^ 3) ((28 / 225 : ℝ) * (3 * t ^ 2)) t := by
    simpa using (hasDerivAt_pow 3 t).const_mul (28 / 225 : ℝ)
  have h4 : HasDerivAt (fun s : ℝ ↦ (1 / 90 : ℝ) * s ^ 4) ((1 / 90 : ℝ) * (4 * t ^ 3)) t := by
    simpa using (hasDerivAt_pow 4 t).const_mul (1 / 90 : ℝ)
  have h0 := ((((hasDerivAt_const t (77 / 45 : ℝ)).sub h1).sub h2).add h3).sub h4
  convert h0 using 1
  · ext s; simp [ceX2]
  · dsimp only [ceY2]
    field_simp [ht]
    ring

private theorem hasDerivAt_ceX3 {t : ℝ} (ht : t ≠ 0) : HasDerivAt ceX3 (ceY3 t) t := by
  have hinv := ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul (10569 / 3200 : ℝ)
  have h0 := (hasDerivAt_const t (7 / 160 : ℝ)).add hinv
  convert h0 using 1
  · ext s; simp [ceX3, Pi.inv_apply]; ring
  · dsimp only [ceY3]
    field_simp [ht]
    ring

private theorem hasDerivAt_ceX_zero : HasDerivAt ceX 0 0 := by
  refine hasDerivAt_piecewise (h₁ := fun _ ↦ (1 : ℝ)) (h₂ := ceX1) ?_ ?_
    (hasDerivAt_const 0 (1 : ℝ)) (by simpa [ceY1] using hasDerivAt_ceX1 0)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp [ceX_apply, show s ≤ 0 from hs]
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 2))] with s hs0 hs2
    exact ceX_eq_on_Icc02 hs0 hs2

private theorem hasDerivAt_ceX {t : ℝ} (ht : 0 < t) : HasDerivAt ceX (ceY t) t := by
  rcases lt_trichotomy t 2 with ht2 | rfl | ht2
  · rw [ceY_eq_on_Icc02 ht.le ht2.le]
    refine (hasDerivAt_ceX1 t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht ht2] with s hs
    exact ceX_eq_on_Icc02 hs.1.le hs.2.le
  · refine hasDerivAt_piecewise (h₁ := ceX1) (h₂ := ceX2) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by norm_num : (0 : ℝ) < 2))] with s hs2 hs0
      exact ceX_eq_on_Icc02 hs0 hs2
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (2 : ℝ) < 7 / 2))] with s hs2 hs7
      exact ceX_eq_on_Icc27 hs2 hs7
    · convert hasDerivAt_ceX1 2 using 1
      norm_num [ceY_apply, ceY1]
    · convert hasDerivAt_ceX2 (t := 2) (by norm_num) using 1
      norm_num [ceY_apply, ceY2]
  · rcases lt_trichotomy t (7 / 2) with ht7 | rfl | ht7
    · rw [ceY_eq_on_Icc27 ht2.le ht7.le]
      refine (hasDerivAt_ceX2 ht.ne').congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht2 ht7] with s hs
      exact ceX_eq_on_Icc27 hs.1.le hs.2.le
    · refine hasDerivAt_piecewise (h₁ := ceX2) (h₂ := ceX3) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by norm_num : (2 : ℝ) < 7 / 2))] with s hs7 hs2
        exact ceX_eq_on_Icc27 hs2 hs7
      · filter_upwards [self_mem_nhdsWithin] with s hs7
        exact ceX_eq_on_Ici7 hs7
      · convert hasDerivAt_ceX2 (t := 7 / 2) (by norm_num) using 1
        norm_num [ceY_apply, ceY2]
      · convert hasDerivAt_ceX3 (t := 7 / 2) (by norm_num) using 1
        norm_num [ceY_apply, ceY3]
    · rw [ceY_eq_on_Ici7 ht7.le]
      refine (hasDerivAt_ceX3 ht.ne').congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht7] with s hs
      exact ceX_eq_on_Ici7 hs.le

private theorem hasDerivAt_ceY {t : ℝ} (ht : 0 < t) :
    HasDerivAt ceY (-ceG t - 3 * ceY t / t) t := by
  rcases lt_trichotomy t 2 with ht2 | rfl | ht2
  · have hd_eq : -ceG t - 3 * ceY t / t = -(3 / 20) := by
      rw [ceG_eq_on_Icc02 ht2.le, ceY_eq_on_Icc02 ht.le ht2.le]
      simp only [ceY1]
      field_simp [ht.ne']
      ring
    rw [hd_eq]
    refine (hasDerivAt_ceY1 t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht ht2] with s hs
    exact ceY_eq_on_Icc02 hs.1.le hs.2.le
  · have hd_eq : -ceG 2 - 3 * ceY 2 / 2 = -(3 / 20) := by
      norm_num [ceG_apply, ceY_apply]
    rw [hd_eq]
    refine hasDerivAt_piecewise (h₁ := ceY1) (h₂ := ceY2) ?_ ?_ (hasDerivAt_ceY1 2) ?_
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by norm_num : (0 : ℝ) < 2))] with s hs2 hs0
      exact ceY_eq_on_Icc02 hs0 hs2
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (2 : ℝ) < 7 / 2))] with s hs2 hs7
      exact ceY_eq_on_Icc27 hs2 hs7
    · convert hasDerivAt_ceY2 (by norm_num : (2 : ℝ) ≠ 0) using 1
      norm_num [ceG2, ceY2]
  · rcases lt_trichotomy t (7 / 2) with ht7 | rfl | ht7
    · rw [ceG_eq_on_Icc27 ht2.le ht7.le, ceY_eq_on_Icc27 ht2.le ht7.le]
      refine (hasDerivAt_ceY2 ht.ne').congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht2 ht7] with s hs
      exact ceY_eq_on_Icc27 hs.1.le hs.2.le
    · have hd_eq : -ceG (7 / 2) - 3 * ceY (7 / 2) / (7 / 2) =
          -3 * ceY3 (7 / 2) / (7 / 2) := by
        rw [ceG_eq_on_Ici7 le_rfl, ceY_eq_on_Ici7 le_rfl]
        ring
      rw [hd_eq]
      refine hasDerivAt_piecewise (h₁ := ceY2) (h₂ := ceY3) ?_ ?_ ?_ (hasDerivAt_ceY3 (by norm_num))
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by norm_num : (2 : ℝ) < 7 / 2))] with s hs7 hs2
        exact ceY_eq_on_Icc27 hs2 hs7
      · filter_upwards [self_mem_nhdsWithin] with s hs7
        exact ceY_eq_on_Ici7 hs7
      · convert hasDerivAt_ceY2 (by norm_num : (7 / 2 : ℝ) ≠ 0) using 1
        norm_num [ceG2, ceY2, ceY3]
    · rw [ceG_eq_on_Ici7 ht7.le, ceY_eq_on_Ici7 ht7.le]
      convert (hasDerivAt_ceY3 ht.ne').congr_of_eventuallyEq ?_ using 1
      · ring
      · filter_upwards [Ioi_mem_nhds ht7] with s hs
        exact ceY_eq_on_Ici7 hs.le

private theorem hasDerivAt_ceV {t : ℝ} (ht : 0 < t) :
    HasDerivAt ceV (-(t / 2) * ceG t) t := by
  have hev : ceV =ᶠ[𝓝 t] fun s ↦ ceX s + (s / 2) * ceY s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [ceV_apply, (hs : 0 < s).ne']
  have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have hsum := (hasDerivAt_ceX ht).add (h1.mul (hasDerivAt_ceY ht))
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [ht.ne']
  ring

private noncomputable def ceZ1 (t : ℝ) : ℝ := ceX1 t + ceY1 t
private noncomputable def ceZ2 (t : ℝ) : ℝ := ceX2 t + ceY2 t
private noncomputable def ceZ3 (t : ℝ) : ℝ := ceX3 t + ceY3 t

private theorem ceZ_eq_on_Icc02 {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : ceZ t = ceZ1 t := by
  rw [ceZ_apply, ceX_eq_on_Icc02 ht0 ht2, ceY_eq_on_Icc02 ht0 ht2]; rfl

private theorem ceZ_eq_on_Icc27 {t : ℝ} (ht2 : 2 ≤ t) (ht7 : t ≤ 7 / 2) : ceZ t = ceZ2 t := by
  rw [ceZ_apply, ceX_eq_on_Icc27 ht2 ht7, ceY_eq_on_Icc27 ht2 ht7]; rfl

private theorem ceZ_eq_on_Ici7 {t : ℝ} (ht7 : 7 / 2 ≤ t) : ceZ t = ceZ3 t := by
  rw [ceZ_apply, ceX_eq_on_Ici7 ht7, ceY_eq_on_Ici7 ht7]; rfl

private theorem ceZ_two : ceZ 2 = 2 / 5 := by
  norm_num [ceZ_apply, ceX_apply, ceY_apply]

private theorem ceZ_72_val : ceZ (7 / 2) = 1366 / 8575 := by
  norm_num [ceZ_apply, ceX_apply, ceY_apply]

private theorem ceZ_72_pos : 0 < ceZ (7 / 2) := by
  rw [ceZ_72_val]; norm_num

private theorem ceZ_72_lt : ceZ (7 / 2) < 2 / 5 := by
  rw [ceZ_72_val]; norm_num

private theorem hasDerivAt_ceZ2 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt ceZ2 (ceY2 t - ceG2 t - 3 * ceY2 t / t) t := by
  convert (hasDerivAt_ceX2 ht).add (hasDerivAt_ceY2 ht) using 1
  · ext s; simp [ceZ2]
  · ring

private theorem ceZ_strictAntiOn_Icc02 : StrictAntiOn ceZ (Set.Icc 0 2) := by
  have hd : ∀ t : ℝ, HasDerivAt ceZ1 (ceY1 t - 3 / 20) t := fun t ↦
    (hasDerivAt_ceX1 t).add (hasDerivAt_ceY1 t)
  have hanti : StrictAntiOn ceZ1 (Set.Icc 0 2) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 2) ?_ ?_
    · exact fun t _ ↦ (hd t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      dsimp only [ceY1]
      linarith [ht.1]
  intro t₁ ht₁ t₂ ht₂ h12
  rw [ceZ_eq_on_Icc02 ht₁.1 ht₁.2, ceZ_eq_on_Icc02 ht₂.1 ht₂.2]
  exact hanti ht₁ ht₂ h12

private theorem ceZ_continuousOn_Icc27 : ContinuousOn ceZ (Set.Icc 2 (7 / 2)) := by
  have hcont : ContinuousOn ceZ2 (Set.Icc 2 (7 / 2)) := fun s hs ↦
    (hasDerivAt_ceZ2 (by linarith [hs.1])).continuousAt.continuousWithinAt
  exact hcont.congr fun s hs ↦ ceZ_eq_on_Icc27 hs.1 hs.2

private theorem ceZ_strictAntiOn_Icc27 : StrictAntiOn ceZ (Set.Icc 2 (7 / 2)) := by
  have hanti : StrictAntiOn ceZ2 (Set.Icc 2 (7 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 2 (7 / 2)) ?_ ?_
    · exact fun s hs ↦ (hasDerivAt_ceZ2 (by linarith [hs.1])).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs_pos : 0 < s := by linarith [hs.1]
      rw [(hasDerivAt_ceZ2 hs_pos.ne').deriv]
      let u : ℝ := 7 / 2 - s
      let q : ℝ := (12 * u - 7 / 8) ^ 2 + 1519 / 64 + 40 * (3 / 2 - u) * u ^ 2
      have hid : 900 * s ^ 4 * (-(ceY2 s - ceG2 s - 3 * ceY2 s / s)) =
          4224 - 1408 * s + s ^ 4 * q := by
        dsimp only [ceY2, ceG2, q, u]
        field_simp [hs_pos.ne']
        ring
      have hq_ge : 1519 / 64 ≤ q := by
        have h32u : 0 ≤ 3 / 2 - u := by dsimp only [u]; linarith [hs.1]
        have hnn : 0 ≤ (12 * u - 7 / 8) ^ 2 + 40 * (3 / 2 - u) * u ^ 2 := by positivity
        dsimp only [q]
        linarith
      have hpos : 0 < 4224 - 1408 * s + s ^ 4 * q := by
        rcases le_or_gt s 3 with hs3 | hs3
        · have h1 : 0 ≤ 4224 - 1408 * s := by linarith
          have h2 : 0 < s ^ 4 * q := mul_pos (pow_pos hs_pos 4) (by linarith)
          linarith
        · have hs4 : (3 : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs3.le 4
          have hq_pos : 0 < q := by linarith
          have hprod : 81 * (1519 / 64) ≤ s ^ 4 * q := by nlinarith
          linarith [hs.2]
      have hmul_pos : 0 < 900 * s ^ 4 := by positivity
      have hneg_pos : 0 < -(ceY2 s - ceG2 s - 3 * ceY2 s / s) :=
        pos_of_mul_pos_right (hid.symm ▸ hpos) hmul_pos.le
      linarith
  intro t₁ ht₁ t₂ ht₂ h12
  rw [ceZ_eq_on_Icc27 ht₁.1 ht₁.2, ceZ_eq_on_Icc27 ht₂.1 ht₂.2]
  exact hanti ht₁ ht₂ h12

private theorem ceZ_strictAntiOn_Ici7 : StrictAntiOn ceZ (Set.Ici (7 / 2)) := by
  have hd : ∀ t : ℝ, t ≠ 0 → HasDerivAt ceZ3 (-10569 * (t - 3) / (1600 * t ^ 4)) t := by
    intro t ht
    convert (hasDerivAt_ceX3 ht).add (hasDerivAt_ceY3 ht) using 1
    · ext s; simp [ceZ3]
    · simp only [ceY3]; field_simp [ht]; ring
  have hanti : StrictAntiOn ceZ3 (Set.Ici (7 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (7 / 2)) ?_ ?_
    · exact fun s hs ↦ (hd s (by linarith [Set.mem_Ici.1 hs])).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs_pos : 0 < s := by linarith [Set.mem_Ioi.1 hs]
      rw [(hd s hs_pos.ne').deriv]
      have hsub : 0 < s - 3 := by linarith [Set.mem_Ioi.1 hs]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hsub) (by positivity)
  intro t₁ ht₁ t₂ ht₂ h12
  rw [ceZ_eq_on_Ici7 ht₁, ceZ_eq_on_Ici7 ht₂]
  exact hanti ht₁ ht₂ h12

private theorem ceG_sub_20_ceZ_monotoneOn :
    MonotoneOn (fun t ↦ ceG t - 20 * ceZ t) (Set.Icc 2 (7 / 2)) := by
  have hdG2 : ∀ t : ℝ, HasDerivAt ceG2 (-(4 * (7 - 2 * t) / 15)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 7 - 2 * s) (-2) t := by
      simpa using (hasDerivAt_const t (7 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 2)
    have h1 : HasDerivAt (fun s : ℝ ↦ (7 - 2 * s) ^ 2) (2 * (7 - 2 * t) ^ 1 * (-2)) t :=
      hlin.pow 2
    convert h1.div_const 15 using 1
    · ext s; simp [ceG2]
    · ring
  have hd : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt (fun s ↦ ceG2 s - 20 * ceZ2 s)
        (-(4 * (7 - 2 * t) / 15) - 20 * (ceY2 t - ceG2 t - 3 * ceY2 t / t)) t := fun t ht ↦
    (hdG2 t).sub ((hasDerivAt_ceZ2 ht).const_mul 20)
  have hmono : MonotoneOn (fun t ↦ ceG2 t - 20 * ceZ2 t) (Set.Icc 2 (7 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 2 (7 / 2)) ?_ ?_ ?_
    · exact fun s hs ↦ (hd s (by linarith [hs.1])).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hd s (by linarith [hs.1])).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs_pos : 0 < s := by linarith [hs.1]
      rw [(hd s hs_pos.ne').deriv]
      let u : ℝ := 7 / 2 - s
      let q : ℝ := 2880 * (u - 5 / 32) ^ 2 + 6715 / 16 + 800 * (3 / 2 - u) * u ^ 2
      have hid : 900 * s ^ 4 *
          (-(4 * (7 - 2 * s) / 15) - 20 * (ceY2 s - ceG2 s - 3 * ceY2 s / s)) =
          84480 - 28160 * s + s ^ 4 * q := by
        dsimp only [ceY2, ceG2, q, u]
        field_simp [hs_pos.ne']
        ring
      have hq_ge : 6715 / 16 ≤ q := by
        have h32u : 0 ≤ 3 / 2 - u := by dsimp only [u]; linarith [hs.1]
        have hnn : 0 ≤ 2880 * (u - 5 / 32) ^ 2 + 800 * (3 / 2 - u) * u ^ 2 := by positivity
        dsimp only [q]
        linarith
      have hnn : 0 ≤ 84480 - 28160 * s + s ^ 4 * q := by
        rcases le_or_gt s 3 with hs3 | hs3
        · have h1 : 0 ≤ 84480 - 28160 * s := by linarith
          have h2 : 0 ≤ s ^ 4 * q := mul_nonneg (pow_nonneg hs_pos.le 4) (by linarith)
          linarith
        · have hs4 : (3 : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs3.le 4
          have hq_pos : 0 ≤ q := by linarith
          have hprod : 81 * (6715 / 16) ≤ s ^ 4 * q := by nlinarith
          linarith [hs.2]
      have hmul_pos : 0 < 900 * s ^ 4 := by positivity
      exact nonneg_of_mul_nonneg_right (hid.symm ▸ hnn) hmul_pos
  intro t₁ ht₁ t₂ ht₂ h12
  dsimp only
  rw [ceG_eq_on_Icc27 ht₁.1 ht₁.2, ceZ_eq_on_Icc27 ht₁.1 ht₁.2,
    ceG_eq_on_Icc27 ht₂.1 ht₂.2, ceZ_eq_on_Icc27 ht₂.1 ht₂.2]
  exact hmono ht₁ ht₂ h12

private theorem ceClamp_mem (u : ℝ) :
    min (max u (ceZ (7 / 2))) (2 / 5) ∈ Set.Icc (ceZ (7 / 2)) (2 / 5) :=
  ⟨le_min (le_max_right _ _) ceZ_72_lt.le, min_le_right _ _⟩

/-- Existence of a time parameter $t \in [2, 7/2]$ realizing the clamped shift value
$\min(\max(u, \mathrm{ceZ}(7/2)), 2/5)$ under `ceZ`. -/
theorem exists_ceZ_eq_clamp (u : ℝ) :
    ∃ t ∈ Set.Icc (2 : ℝ) (7 / 2), ceZ t = min (max u (ceZ (7 / 2))) (2 / 5) :=
  intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 7 / 2) ceZ_continuousOn_Icc27
    (by rw [ceZ_two]; exact ceClamp_mem u)

private noncomputable def ceInv (u : ℝ) : ℝ :=
  (exists_ceZ_eq_clamp u).choose

private theorem ceInv_mem (u : ℝ) : ceInv u ∈ Set.Icc (2 : ℝ) (7 / 2) :=
  (exists_ceZ_eq_clamp u).choose_spec.1

private theorem ceZ_ceInv (u : ℝ) : ceZ (ceInv u) = min (max u (ceZ (7 / 2))) (2 / 5) :=
  (exists_ceZ_eq_clamp u).choose_spec.2

private theorem ceInv_ceZ {t : ℝ} (ht2 : 2 ≤ t) (ht7 : t ≤ 7 / 2) :
    ceInv (ceZ t) = t := by
  have hz_low : ceZ (7 / 2) ≤ ceZ t :=
    ceZ_strictAntiOn_Icc27.antitoneOn ⟨ht2, ht7⟩ ⟨by norm_num, le_rfl⟩ ht7
  have hz_high : ceZ t ≤ 2 / 5 := by
    rw [← ceZ_two]
    exact ceZ_strictAntiOn_Icc27.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨ht2, ht7⟩ ht2
  have hclamp : min (max (ceZ t) (ceZ (7 / 2))) (2 / 5) = ceZ t := by
    rw [max_eq_left hz_low, min_eq_left hz_high]
  exact ceZ_strictAntiOn_Icc27.injOn (ceInv_mem (ceZ t)) ⟨ht2, ht7⟩
    ((ceZ_ceInv (ceZ t)).trans hclamp)

private theorem ceInv_antitone : Antitone ceInv := by
  intro u₁ u₂ h12
  by_contra hnot
  have hlt : ceInv u₁ < ceInv u₂ := lt_of_not_ge hnot
  have hz : ceZ (ceInv u₂) < ceZ (ceInv u₁) :=
    ceZ_strictAntiOn_Icc27 (ceInv_mem u₁) (ceInv_mem u₂) hlt
  have hclamp : min (max u₁ (ceZ (7 / 2))) (2 / 5) ≤ min (max u₂ (ceZ (7 / 2))) (2 / 5) :=
    min_le_min_right _ (max_le_max_right _ h12)
  rw [ceZ_ceInv u₁, ceZ_ceInv u₂] at hz
  linarith

/-- Monotone $20$-Lipschitz gradient map $\varphi : \mathbb{R} \to \mathbb{R}$ satisfying
$\varphi(\mathrm{ceZ}(t)) = \mathrm{ceG}(t)$ for all $t \ge 0$ and $\varphi(0) = 0$. -/
noncomputable def cePhi (u : ℝ) : ℝ :=
  ceG (exists_ceZ_eq_clamp u).choose

/-- Definitional unfolding of `cePhi`. -/
theorem cePhi_def (u : ℝ) :
    cePhi u = ceG (exists_ceZ_eq_clamp u).choose := by
  rfl

private theorem cePhi_eq_ceG_ceInv (u : ℝ) : cePhi u = ceG (ceInv u) := by rfl

private theorem cePhi_nonneg (u : ℝ) : 0 ≤ cePhi u := by
  rw [cePhi_eq_ceG_ceInv]
  exact ceG_nonneg _

private theorem cePhi_eq_zero_of_le {u : ℝ} (hu : u ≤ ceZ (7 / 2)) : cePhi u = 0 := by
  have hz_eq : ceZ (ceInv u) = ceZ (7 / 2) := by
    rw [ceZ_ceInv u, max_eq_right hu, min_eq_left ceZ_72_lt.le]
  have hinv_eq : ceInv u = 7 / 2 :=
    ceZ_strictAntiOn_Icc27.injOn (ceInv_mem u) ⟨by norm_num, le_rfl⟩ hz_eq
  rw [cePhi_eq_ceG_ceInv, hinv_eq, ceG_eq_on_Ici7 le_rfl]

private theorem cePhi_ceZ {t : ℝ} (ht : 0 ≤ t) : cePhi (ceZ t) = ceG t := by
  rcases le_total t 2 with ht2 | ht2
  · have hz : 2 / 5 ≤ ceZ t := by
      rw [← ceZ_two]
      exact ceZ_strictAntiOn_Icc02.antitoneOn ⟨ht, ht2⟩ ⟨by norm_num, le_rfl⟩ ht2
    have hz_eq : ceZ (ceInv (ceZ t)) = ceZ 2 := by
      rw [ceZ_ceInv (ceZ t), max_eq_left (ceZ_72_lt.le.trans hz), min_eq_right hz, ceZ_two]
    have hinv_eq : ceInv (ceZ t) = 2 :=
      ceZ_strictAntiOn_Icc27.injOn (ceInv_mem (ceZ t)) ⟨le_rfl, by norm_num⟩ hz_eq
    rw [cePhi_eq_ceG_ceInv, hinv_eq, ceG_eq_on_Icc02 ht2, ceG_eq_on_Icc02 le_rfl]
  · rcases le_total t (7 / 2) with ht7 | ht7
    · rw [cePhi_eq_ceG_ceInv, ceInv_ceZ ht2 ht7]
    · have hz : ceZ t ≤ ceZ (7 / 2) :=
        ceZ_strictAntiOn_Ici7.antitoneOn le_rfl ht7 ht7
      rw [cePhi_eq_zero_of_le hz, ceG_eq_on_Ici7 ht7]

private theorem cePhi_monotone : Monotone cePhi := fun u₁ u₂ h12 ↦ by
  rw [cePhi_eq_ceG_ceInv, cePhi_eq_ceG_ceInv]
  exact ceG_antitoneOn (ceInv_mem u₂) (ceInv_mem u₁) (ceInv_antitone h12)

private theorem cePhi_lipschitz (u₁ u₂ : ℝ) : |cePhi u₁ - cePhi u₂| ≤ 20 * |u₁ - u₂| := by
  wlog h12 : u₁ ≤ u₂
  · rw [abs_sub_comm u₁ u₂, abs_sub_comm (cePhi u₁) (cePhi u₂)]
    exact this u₂ u₁ (le_of_not_ge h12)
  let c₁ := min (max u₁ (ceZ (7 / 2))) (2 / 5)
  let c₂ := min (max u₂ (ceZ (7 / 2))) (2 / 5)
  have hc_sub : c₂ - c₁ ≤ u₂ - u₁ := by
    dsimp only [c₁, c₂]
    rcases le_total u₁ (ceZ (7 / 2)) with ha | ha <;>
      rcases le_total u₂ (2 / 5) with hb | hb <;>
      rcases le_total u₂ (ceZ (7 / 2)) with hc | hc <;>
      rcases le_total u₁ (2 / 5) with hd | hd <;>
      simp only [min_def, max_def] <;> split_ifs <;> linarith [ceZ_72_lt]
  have hmono_diff := ceG_sub_20_ceZ_monotoneOn (ceInv_mem u₂) (ceInv_mem u₁) (ceInv_antitone h12)
  dsimp only at hmono_diff
  rw [ceZ_ceInv u₁, ceZ_ceInv u₂] at hmono_diff
  have hphi12 : cePhi u₁ ≤ cePhi u₂ := cePhi_monotone h12
  rw [abs_sub_comm (cePhi u₁), abs_of_nonneg (sub_nonneg.2 hphi12),
    abs_sub_comm u₁, abs_of_nonneg (sub_nonneg.2 h12)]
  have hphi_diff : cePhi u₂ - cePhi u₁ ≤ 20 * (c₂ - c₁) := by
    rw [cePhi_eq_ceG_ceInv, cePhi_eq_ceG_ceInv]
    dsimp only [c₁, c₂]
    linarith
  linarith

private theorem cePhi_continuous : Continuous cePhi :=
  Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε / 20, by positivity, fun y hy ↦ by
    have hlip := cePhi_lipschitz y x
    rw [Real.dist_eq] at hy ⊢
    linarith⟩

/-- Convex $20$-smooth objective $f(u) = \int_0^u \varphi(s)\,ds$ on $\mathbb{R}$ belonging to
$\mathcal{S}_{0, 20}$ with global minimum at `0`. -/
noncomputable def ceF (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, cePhi s

/-- Definitional unfolding of `ceF`. -/
theorem ceF_def (u : ℝ) : ceF u = ∫ s in (0 : ℝ)..u, cePhi s := by rfl

private theorem hasDerivAt_ceF (u : ℝ) : HasDerivAt ceF (cePhi u) u :=
  intervalIntegral.integral_hasDerivAt_right
    (cePhi_continuous.intervalIntegrable 0 u)
    (cePhi_continuous.stronglyMeasurableAtFilter _ _)
    cePhi_continuous.continuousAt

private theorem gradient_ceF (u : ℝ) : gradient ceF u = cePhi u := by
  have hg : HasGradientAt ceF (cePhi u) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasDerivAt_ceF u).hasFDerivAt using 1
    ext
    simp [InnerProductSpace.toDual_apply_apply]
  exact hg.gradient

/-- `ceF` belongs to $\mathcal{S}_{0, 20}$ (convex and `20`-smooth on `ℝ`). -/
theorem ceF_smoothStronglyConvex : SmoothStronglyConvex 0 20 ceF := by
  rw [smoothStronglyConvex_iff, strongConvexOn_zero, TauCeti.hasLipschitzGrad_iff]
  have hconv : ConvexOn ℝ Set.univ ceF := by
    refine Monotone.convexOn_univ_of_deriv
      (fun x ↦ (hasDerivAt_ceF x).differentiableAt) ?_
    rw [show deriv ceF = cePhi from funext fun x ↦ (hasDerivAt_ceF x).deriv]
    exact cePhi_monotone
  refine ⟨hconv, by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_ceF]
    convert (hasDerivAt_ceF x).hasFDerivAt using 1
    ext
    simp
  · rw [gradient_ceF, gradient_ceF, Real.norm_eq_abs, Real.norm_eq_abs]
    exact cePhi_lipschitz x y

/-- `0` is a global minimizer of `ceF` on `ℝ`. -/
theorem ceF_isMinOn : IsMinOn ceF Set.univ 0 := by
  intro u _
  change ceF 0 ≤ ceF u
  have hf0 : ceF 0 = 0 := by simp [ceF_def]
  rw [hf0, ceF_def]
  rcases le_total 0 u with hu | hu
  · exact intervalIntegral.integral_nonneg hu fun s _ ↦ cePhi_nonneg s
  · have hzero : ∫ s in (0 : ℝ)..u, cePhi s = ∫ _ in (0 : ℝ)..u, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_ge hu] at hs
      exact cePhi_eq_zero_of_le (hs.2.trans ceZ_72_pos.le)
    rw [hzero, intervalIntegral.integral_zero]

/-- `(ceX, ceV)` solves the unrescaled shifted-gradient AGM ODE `nagsVec 1 id ceF` starting from
`(1, 1)`. -/
theorem isOdeSolution_ce :
    IsOdeSolution (nagsVec 1 id ceF) (1, 1) (fun t ↦ (ceX t, ceV t)) := by
  rw [isOdeSolution_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [ceX_apply, ceV_apply]
  · have hx_cont : ContinuousWithinAt ceX (Set.Ici 0) 0 := by
      have hx1 : ContinuousWithinAt ceX1 (Set.Ici 0) 0 :=
        (hasDerivAt_ceX1 0).continuousAt.continuousWithinAt
      refine hx1.congr_of_eventuallyEq ?_ (by simp [ceX_apply, ceX1])
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 2))] with s hs0 hs2
      exact ceX_eq_on_Icc02 hs0 hs2
    have hv_cont : ContinuousWithinAt ceV (Set.Ici 0) 0 := by
      have hv1 : ContinuousWithinAt (fun s ↦ ceX1 s + (s / 2) * ceY1 s) (Set.Ici 0) 0 :=
        ((hasDerivAt_ceX1 0).continuousAt.add
          ((continuous_id.div_const 2).continuousAt.mul
            (hasDerivAt_ceY1 0).continuousAt)).continuousWithinAt
      refine hv1.congr_of_eventuallyEq ?_ (by simp [ceV_apply, ceX1, ceY1])
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 2))] with s hs0 hs2
      by_cases h0 : s = 0
      · subst h0; simp [ceV_apply, ceX1, ceY1]
      · simp only [ceV_apply, h0, ↓reduceIte, ceX_eq_on_Icc02 hs0 hs2, ceY_eq_on_Icc02 hs0 hs2]
    exact hx_cont.prodMk hv_cont
  · intro t ht
    have ht_pos : 0 < t := ht
    have hshift : nagsShiftCoord 1 t (ceX t, ceV t) = ceZ t := by
      rw [nagsShiftCoord_eq_add_smul_sub, ceV_apply]
      simp only [ht_pos.ne', ↓reduceIte, ceZ_apply, smul_eq_mul]
      field_simp [ht_pos.ne']
      ring
    have hgrad : gradient ceF (nagsShiftCoord 1 t (ceX t, ceV t)) = ceG t := by
      rw [hshift, gradient_ceF, cePhi_ceZ ht_pos.le]
    have hpair : HasDerivAt (fun s ↦ (ceX s, ceV s))
        (nagsVec 1 id ceF (ceX t, ceV t) t) t := by
      convert ((hasDerivAt_ceX ht_pos).hasFDerivAt.prodMk
        (hasDerivAt_ceV ht_pos).hasFDerivAt).hasDerivAt using 1
      ext
      · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
          nagsVec_apply, id_eq, deriv_id, smul_eq_mul, ceV_apply, ht_pos.ne', ↓reduceIte]
        field_simp [ht_pos.ne']
        ring
      · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
          nagsVec_apply, id_eq, deriv_id, mul_one, smul_eq_mul, hgrad]
        ring
    exact hpair.hasDerivWithinAt

/-- **Case 1 Erratum counterexample (`\eqref{eq:rate:NAGS}`, L186 & L873)**: for `E = ℝ`, `L = 20`,
`b = 1`, `α = id`, `x₀ = 1`, `xStar = 0`, and `f = ceF ∈ \mathcal{S}_{0, 20}`, the trajectory
`(ceX, ceV)` solves `nagsVec 1 id ceF` from `(1, 1)`, yet at `t = 2` the minimum of
$\|\nabla f(x(s) + \dot{x}(s))\|^2$ over both $s \in [0, 2]$ and $s \in (0, 2]$ equals `9 / 25`,
strictly exceeding the claimed finite-time upper bound `18 * ‖x₀ - xStar‖ ^ 2 / (7 * b * t ^ 3) =
9 / 28`. (L873 also omits `^2` on `‖x₀ - xStar‖`, which equals `9 / 28` here as well.) -/
theorem nags_finite_t_counterexample :
    SmoothStronglyConvex 0 20 ceF ∧
    IsMinOn ceF Set.univ 0 ∧
    IsOdeSolution (nagsVec 1 id ceF) (1, 1) (fun t ↦ (ceX t, ceV t)) ∧
    sInf ((fun s ↦ ‖gradient ceF (ceX s + (1 / deriv id s) • deriv ceX s)‖ ^ 2) ''
        Set.Icc 0 2) = 9 / 25 ∧
    sInf ((fun s ↦ ‖gradient ceF (ceX s + (1 / deriv id s) • deriv ceX s)‖ ^ 2) ''
        Set.Ioc 0 2) = 9 / 25 ∧
    18 * ‖(1 : ℝ) - 0‖ ^ 2 / (7 * 1 * (id (2 : ℝ)) ^ 3) = 9 / 28 ∧
    18 * ‖(1 : ℝ) - 0‖ ^ 2 / (7 * 1 * (id (2 : ℝ)) ^ 3) <
      sInf ((fun s ↦ ‖gradient ceF (ceX s + (1 / deriv id s) • deriv ceX s)‖ ^ 2) ''
        Set.Icc 0 2) ∧
    18 * ‖(1 : ℝ) - 0‖ ^ 2 / (7 * 1 * (id (2 : ℝ)) ^ 3) <
      sInf ((fun s ↦ ‖gradient ceF (ceX s + (1 / deriv id s) • deriv ceX s)‖ ^ 2) ''
        Set.Ioc 0 2) := by
  have hval : ∀ s ∈ Set.Icc (0 : ℝ) 2,
      ‖gradient ceF (ceX s + (1 / deriv id s) • deriv ceX s)‖ ^ 2 = 9 / 25 := by
    intro s hs
    have hderiv_s : deriv ceX s = ceY s := by
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · simpa [ceY_apply] using hasDerivAt_ceX_zero.deriv
      · exact (hasDerivAt_ceX hs_pos).deriv
    rw [deriv_id, div_one, one_smul, hderiv_s, ← ceZ_apply, gradient_ceF,
      cePhi_ceZ hs.1, ceG_eq_on_Icc02 hs.2]
    norm_num
  have himg_Icc : (fun s ↦ ‖gradient ceF (ceX s + (1 / deriv id s) • deriv ceX s)‖ ^ 2) ''
      Set.Icc 0 2 = {(9 / 25 : ℝ)} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact hval s hs
    · rintro rfl
      exact ⟨1, ⟨by norm_num, by norm_num⟩, (hval 1 ⟨by norm_num, by norm_num⟩)⟩
  have himg_Ioc : (fun s ↦ ‖gradient ceF (ceX s + (1 / deriv id s) • deriv ceX s)‖ ^ 2) ''
      Set.Ioc 0 2 = {(9 / 25 : ℝ)} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact hval s ⟨hs.1.le, hs.2⟩
    · rintro rfl
      exact ⟨1, ⟨by norm_num, by norm_num⟩, (hval 1 ⟨by norm_num, by norm_num⟩)⟩
  have hrhs : 18 * ‖(1 : ℝ) - 0‖ ^ 2 / (7 * 1 * (id (2 : ℝ)) ^ 3) = 9 / 28 := by
    norm_num
  refine ⟨ceF_smoothStronglyConvex, ceF_isMinOn, isOdeSolution_ce, ?_, ?_, hrhs, ?_, ?_⟩
  · rw [himg_Icc, csInf_singleton]
  · rw [himg_Ioc, csInf_singleton]
  · rw [himg_Icc, csInf_singleton, hrhs]; norm_num
  · rw [himg_Ioc, csInf_singleton, hrhs]; norm_num

end CounterexampleConstruction

end Papers.arxiv_2512_23317
