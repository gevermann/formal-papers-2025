module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Marcel T. Dje, Eyram A. K. Schwinger, and Benoit F.
Sehba, "Some inequalities for the beta function and its ratios", arXiv:2508.02327,
https://arxiv.org/abs/2508.02327. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_02327/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bound Comparisons for Beta-Ratio Estimates

Elementary calculus proofs comparing the upper and lower beta-ratio bounds obtained in
Dje–Schwinger–Sehba (*Some inequalities for the beta function and its ratios*,
`arXiv:2508.02327`, `1_Revision_2_bis_final.tex`), without
requiring integration of the beta function itself.

## Main declarations

- **Comparisons for the first main estimate**:
  - `Papers.arxiv_2508_02327.compare1_lower_lt`, `Papers.arxiv_2508_02327.compare1_upper_lt`,
    `Papers.arxiv_2508_02327.pow_lt_from_upper`,
    `Papers.arxiv_2508_02327.compare1_upper_of_lt_one`,
    `Papers.arxiv_2508_02327.compare1_main1_upper_lt_from_of_le_two`,
    `Papers.arxiv_2508_02327.compare1_main1_upper_lt_from_of_two_lt`,
    `Papers.arxiv_2508_02327.compare1_two_lt_deriv_pos`,
    `Papers.arxiv_2508_02327.compare1_two_lt_nonempty`,
    `Papers.arxiv_2508_02327.compare1_from_le_pow_of_one_lt_lt_two`,
    `Papers.arxiv_2508_02327.main1_upper_le_twoside1_upper`.
- **Comparisons for the third main estimate (`y ≥ 1`)**:
  - `Papers.arxiv_2508_02327.compare2_upper_le_twoside1`,
    `Papers.arxiv_2508_02327.compare2_from_le_lower`,
    `Papers.arxiv_2508_02327.compare2_upper_le_from`,
    `Papers.arxiv_2508_02327.compare2_pow_le_lower`,
    `Papers.arxiv_2508_02327.compare2_upper_le_main1`.
- **Comparisons for the reciprocal-exponent estimate**:
  - `Papers.arxiv_2508_02327.compare3_le_pow`,
    `Papers.arxiv_2508_02327.compare3_ge_main3_lower`.
- **Diagonal symmetric-beta bound comparisons**:
  - `Papers.arxiv_2508_02327.sub_one_div_lt_div`,
    `Papers.arxiv_2508_02327.diag_upper_improved_lt`,
    `Papers.arxiv_2508_02327.diag_upper_bound_improved_lt`.

## Source correspondence

Coverage of `1_Revision_2_bis_final.tex`:
- `\label{lem:compare1}` (lines 365–415):
  - `\label{eq:compare11}`: `Papers.arxiv_2508_02327.compare1_lower_lt`,
    `Papers.arxiv_2508_02327.compare1_upper_lt`, and auxiliary power bound
    `Papers.arxiv_2508_02327.pow_lt_from_upper`.
  - `\label{eq:compare13}`: `Papers.arxiv_2508_02327.compare1_upper_of_lt_one`.
  - `\label{eq:compare14}` (repaired):
    `Papers.arxiv_2508_02327.compare1_main1_upper_lt_from_of_le_two`,
    `Papers.arxiv_2508_02327.compare1_main1_upper_lt_from_of_two_lt`, together with non-vacuity
    witnesses `Papers.arxiv_2508_02327.compare1_two_lt_deriv_pos` and
    `Papers.arxiv_2508_02327.compare1_two_lt_nonempty`.
  - `\label{eq:compare15}`: `Papers.arxiv_2508_02327.compare1_from_le_pow_of_one_lt_lt_two`.
- `\label{rem:main1}`, final bullet (line 394):
  `Papers.arxiv_2508_02327.main1_upper_le_twoside1_upper`.
- `\label{lem:compare2}` (lines 507–524):
  - `\label{eq:main3vsfromUG1}`: `Papers.arxiv_2508_02327.compare2_upper_le_twoside1`.
  - `\label{eq:main3vsfromUG2}`: `Papers.arxiv_2508_02327.compare2_from_le_lower`.
  - `\label{eq:main3vsfromUG3}`: `Papers.arxiv_2508_02327.compare2_upper_le_from`.
  - `\label{eq:main3vsfromUG4}`: `Papers.arxiv_2508_02327.compare2_pow_le_lower`.
  - `\label{eq:main3vsfromUG5}`: `Papers.arxiv_2508_02327.compare2_upper_le_main1`.
- `\label{lem:compare3}` (lines 558–590):
  - `\label{eq:main4vsfromUG2}`: `Papers.arxiv_2508_02327.compare3_le_pow`.
  - `\label{eq:main4vsfromUG3}`: `Papers.arxiv_2508_02327.compare3_ge_main3_lower`.
- Remark after `\label{thm:main22}` (lines 727–733):
  `Papers.arxiv_2508_02327.sub_one_div_lt_div`,
  `Papers.arxiv_2508_02327.diag_upper_improved_lt`,
  `Papers.arxiv_2508_02327.diag_upper_bound_improved_lt`.

## Formalization Notes

- In `\label{lem:compare1}` item (c) (lines 376–377 and proof lines 402–406), the published
  condition `0 < a < b < y / (y - 2)` for `y ≥ 2` divides by zero at `y = 2` and fails for
  `y > 2` with `b` near `y / (y - 2)`, because the derivative `f'(x)` of
  `(x + 1) * Real.log (x / (x + y))` satisfies `f'(y / (y - 2)) = 2 - 4 / y - Real.log (y - 1) < 0`
  for all `y > 2`. The formalization splits `y ≤ 2` (`compare1_main1_upper_lt_from_of_le_two`, valid
  for all `0 < a < b` and `0 < y ≤ 2`) from `2 < y` (`compare1_main1_upper_lt_from_of_two_lt`, under
  the sharp condition `0 ≤ Real.log (b / (b + y)) + 1 / b + (y - 1) / (b + y)`, witnessed to be
  non-vacuous for every `2 < y` by `compare1_two_lt_deriv_pos` and `compare1_two_lt_nonempty`).
- In the remark after `\label{thm:main22}` (lines 727–733), line 731 correctly proves
  `((2 * b + 1) / (2 * a + 1)) ^ (1 / 2) * (a / b) < (a / b) ^ (1 / 2)`, which after multiplying
  by `Real.exp (a - b) > 0` shows that the upper bound of `\label{eq:main221}` is strictly
  smaller—hence tighter—than that of `\label{eq:main22}`. The concluding prose on line 732
  inadvertently reverses the two labels
  by stating that the upper bound in `\label{eq:main22}` is better than the one in
  `\label{eq:main221}`.
-/

public section

namespace Papers.arxiv_2508_02327

open Filter
open scoped Topology

/-! ### Private Calculus and Monotonicity Helpers -/

private lemma strictMonoOn_of_hasDerivAt_pos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 < f' x) :
    StrictMonoOn f D :=
  strictMonoOn_of_hasDerivWithinAt_pos hD
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt) hf'

private lemma strictAntiOn_of_hasDerivAt_neg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, f' x < 0) :
    StrictAntiOn f D :=
  strictAntiOn_of_hasDerivWithinAt_neg hD
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt) hf'

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt) hf'

private lemma antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, f' x ≤ 0) :
    AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt) hf'

private lemma pos_on_Ioi_of_strictAntiOn_tendsto_zero {c : ℝ} {g : ℝ → ℝ}
    (hg : StrictAntiOn g (Set.Ioi c)) (ht : Tendsto g atTop (𝓝 0))
    {x : ℝ} (hx : x ∈ Set.Ioi c) : 0 < g x := by
  have hy : x + 1 ∈ Set.Ioi c := lt_trans hx (lt_add_one x)
  have h0 : 0 ≤ g (x + 1) := le_of_tendsto ht <|
    (eventually_ge_atTop (x + 1)).mono fun _ hz ↦ hg.antitoneOn hy (lt_of_lt_of_le hy hz) hz
  exact lt_of_le_of_lt h0 (hg hx hy (lt_add_one x))

private lemma neg_on_Ici_of_strictMonoOn_tendsto_zero {c : ℝ} {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Ici c)) (ht : Tendsto g atTop (𝓝 0))
    {x : ℝ} (hx : x ∈ Set.Ici c) : g x < 0 := by
  have hy : x + 1 ∈ Set.Ici c := le_trans hx (le_of_lt (lt_add_one x))
  have h0 : g (x + 1) ≤ 0 := ge_of_tendsto ht <|
    (eventually_ge_atTop (x + 1)).mono fun _ hz ↦ hg.monotoneOn hy (le_trans hy hz) hz
  exact lt_of_lt_of_le (hg hx hy (lt_add_one x)) h0

private lemma neg_on_Ioi_of_strictMonoOn_tendsto_zero {c : ℝ} {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Ioi c)) (ht : Tendsto g atTop (𝓝 0))
    {x : ℝ} (hx : x ∈ Set.Ioi c) : g x < 0 := by
  have hy : x + 1 ∈ Set.Ioi c := lt_trans hx (lt_add_one x)
  have h0 : g (x + 1) ≤ 0 := ge_of_tendsto ht <|
    (eventually_ge_atTop (x + 1)).mono fun _ hz ↦ hg.monotoneOn hy (lt_of_lt_of_le hy hz) hz
  exact lt_of_lt_of_le (hg hx hy (lt_add_one x)) h0

private lemma nonpos_on_Ioi_of_monotoneOn_tendsto_zero {c : ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g (Set.Ioi c)) (ht : Tendsto g atTop (𝓝 0))
    {x : ℝ} (hx : x ∈ Set.Ioi c) : g x ≤ 0 :=
  ge_of_tendsto ht <|
    (eventually_ge_atTop x).mono fun _ hz ↦ hg hx (lt_of_lt_of_le hx hz) hz

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ t, g t = f t) (hfg' : f' = g') :
    HasDerivAt g g' x := by
  rw [show g = f from funext hfg, ← hfg']
  exact h

private lemma hasDerivAt_log_add {c x : ℝ} (hx : x + c ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (t + c)) (1 / (x + c)) x := by
  have hd := ((hasDerivAt_id' x).add_const c).log hx
  exact hasDerivAt_congr hd (fun _ ↦ rfl) (by ring)

private lemma hasDerivAt_inv_add {c x : ℝ} (hx : x + c ≠ 0) :
    HasDerivAt (fun t ↦ 1 / (t + c)) (-(1 / (x + c) ^ 2)) x := by
  have hd := ((hasDerivAt_id' x).add_const c).fun_inv hx
  exact hasDerivAt_congr hd (fun _ ↦ by rw [one_div]) (by rw [one_div]; ring)

private lemma hasDerivAt_const_div_add {k c x : ℝ} (hx : x + c ≠ 0) :
    HasDerivAt (fun t ↦ k / (t + c)) (-(k / (x + c) ^ 2)) x := by
  have hd := (hasDerivAt_inv_add hx).const_mul k
  exact hasDerivAt_congr hd (fun _ ↦ by rw [div_eq_mul_inv, one_div]) (by ring)

private lemma hasDerivAt_linear_log {c d x : ℝ} (hx : 0 < x + d) :
    HasDerivAt (fun t ↦ (t + c) * Real.log (t + d)) (Real.log (x + d) + (x + c) / (x + d)) x := by
  have hd := ((hasDerivAt_id' x).add_const c).fun_mul (hasDerivAt_log_add hx.ne')
  exact hasDerivAt_congr hd (fun _ ↦ rfl) (by ring)

private lemma hasDerivAt_linear_log_sub {c d₁ d₂ x : ℝ} (h₁ : 0 < x + d₁) (h₂ : 0 < x + d₂) :
    HasDerivAt (fun t ↦ (t + c) * (Real.log (t + d₁) - Real.log (t + d₂)))
      (Real.log ((x + d₁) / (x + d₂)) + (x + c) * (1 / (x + d₁) - 1 / (x + d₂))) x := by
  have hd := ((hasDerivAt_id' x).add_const c).fun_mul
    ((hasDerivAt_log_add h₁.ne').fun_sub (hasDerivAt_log_add h₂.ne'))
  exact hasDerivAt_congr hd (fun _ ↦ rfl) (by rw [Real.log_div h₁.ne' h₂.ne']; ring)

private lemma hasDerivAt_add_div_add {a b x : ℝ} (hx : x + b ≠ 0) :
    HasDerivAt (fun t ↦ (t + a) / (t + b)) ((b - a) / (x + b) ^ 2) x := by
  have hd := ((hasDerivAt_id' x).add_const a).fun_div ((hasDerivAt_id' x).add_const b) hx
  exact hasDerivAt_congr hd (fun _ ↦ rfl) (by ring)

private lemma hasDerivAt_log_add_div_add {a b x : ℝ} (ha : 0 < x + a) (hb : 0 < x + b) :
    HasDerivAt (fun t ↦ Real.log ((t + a) / (t + b))) ((b - a) / ((x + a) * (x + b))) x := by
  have hd := (hasDerivAt_add_div_add (a := a) (b := b) (x := x) hb.ne').log (div_pos ha hb).ne'
  exact hasDerivAt_congr hd (fun _ ↦ rfl) (by field_simp)

private lemma tendsto_log_add_div_add (c₁ c₂ : ℝ) :
    Tendsto (fun x ↦ Real.log ((x + c₁) / (x + c₂))) atTop (𝓝 0) := by
  have ht : Tendsto
      (fun x ↦ (Real.log (x + c₁) - Real.log x) - (Real.log (x + c₂) - Real.log x))
      atTop (𝓝 (0 - 0)) :=
    (Real.tendsto_log_comp_add_sub_log c₁).sub (Real.tendsto_log_comp_add_sub_log c₂)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (-c₁), eventually_gt_atTop (-c₂)] with x h₁ h₂
  rw [Real.log_div (by linarith) (by linarith)]
  ring

private lemma tendsto_const_div_add (k c : ℝ) :
    Tendsto (fun x ↦ k / (x + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)

/-! ### Section 1: First Beta-Ratio Comparison Lemma and Corollary -/

/-- Left-hand comparison between the two lower bounds for beta ratios: for `0 < a < b` and
`0 < y`, `(a / b) ^ (1 + y) * ((b + y) / (a + y))` is strictly smaller than
`b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1))`. -/
theorem compare1_lower_lt {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    (a / b) ^ (1 + y) * ((b + y) / (a + y)) <
      b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1)) := by
  let f : ℝ → ℝ := fun x ↦ (x + y) * (Real.log x - Real.log (x + y))
  let f' : ℝ → ℝ := fun x ↦ Real.log (x / (x + y)) + y / x
  have hf : ∀ x ∈ Set.Ioi 0, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx₀ : 0 < x := Set.mem_Ioi.mp hx
    have hxy : x + y ≠ 0 := by linarith
    exact hasDerivAt_congr
      (hasDerivAt_linear_log_sub (c := y) (d₁ := 0) (d₂ := y) (x := x)
        (by linarith) (by linarith))
      (fun t ↦ by simp [f])
      (by simp only [f', add_zero]; field_simp; ring)
  have hf' : ∀ x ∈ interior (Set.Ioi 0), 0 < f' x := fun x hx ↦ by
    have hx₀ : 0 < x := by simpa using hx
    have hlog := Real.log_lt_sub_one_of_pos (div_pos (by linarith : 0 < x + y) hx₀)
      (ne_of_gt <| by rw [lt_div_iff₀ hx₀]; linarith)
    have hinv : Real.log (x / (x + y)) = -Real.log ((x + y) / x) := by
      rw [← Real.log_inv, inv_div]
    have hfrac : (x + y) / x - 1 = y / x := by field_simp; ring
    dsimp [f']
    linarith
  have hmono : StrictMonoOn f (Set.Ioi 0) := strictMonoOn_of_hasDerivAt_pos (convex_Ioi 0) hf hf'
  have hfab : f a < f b := hmono ha (lt_trans ha hab) hab
  have hb : 0 < b := lt_trans ha hab
  have hLHS : 0 < (a / b) ^ (1 + y) * ((b + y) / (a + y)) := by positivity
  have hRHS :
      0 < b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1)) := by
    positivity
  refine (Real.log_lt_log_iff hLHS hRHS).mp ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_div ha.ne' hb.ne', Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hb, Real.log_rpow (by positivity),
    Real.log_rpow ha, Real.log_rpow (by positivity)]
  dsimp [f] at hfab
  linarith

/-- Right-hand comparison between the upper bounds for beta ratios: for `0 < a < b` and `0 < y`,
`b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1))` is strictly
smaller than `((b + y) / (a + y)) ^ (1 - y) * (a / b)`. -/
theorem compare1_upper_lt {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1)) <
      ((b + y) / (a + y)) ^ (1 - y) * (a / b) := by
  let f : ℝ → ℝ := fun x ↦ x * (Real.log (x + y) - Real.log x)
  let f' : ℝ → ℝ := fun x ↦ Real.log ((x + y) / x) - y / (x + y)
  have hf : ∀ x ∈ Set.Ioi 0, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx₀ : 0 < x := Set.mem_Ioi.mp hx
    have hxy : x + y ≠ 0 := by linarith
    exact hasDerivAt_congr
      (hasDerivAt_linear_log_sub (c := 0) (d₁ := y) (d₂ := 0) (x := x)
        (by linarith) (by linarith))
      (fun t ↦ by simp [f])
      (by simp only [f', add_zero]; field_simp; ring)
  have hf' : ∀ x ∈ interior (Set.Ioi 0), 0 < f' x := fun x hx ↦ by
    have hx₀ : 0 < x := by simpa using hx
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hx₀ (by linarith : 0 < x + y))
      (ne_of_lt <| by rw [div_lt_one (by linarith)]; linarith)
    have hinv : Real.log ((x + y) / x) = -Real.log (x / (x + y)) := by
      rw [← Real.log_inv, inv_div]
    have hfrac : x / (x + y) - 1 = -(y / (x + y)) := by field_simp; ring
    dsimp [f']
    linarith
  have hmono : StrictMonoOn f (Set.Ioi 0) := strictMonoOn_of_hasDerivAt_pos (convex_Ioi 0) hf hf'
  have hfab : f a < f b := hmono ha (lt_trans ha hab) hab
  have hb : 0 < b := lt_trans ha hab
  have hLHS :
      0 < b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1)) := by
    positivity
  have hRHS : 0 < ((b + y) / (a + y)) ^ (1 - y) * (a / b) := by positivity
  refine (Real.log_lt_log_iff hLHS hRHS).mp ?_
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hb, Real.log_rpow (by positivity),
    Real.log_rpow ha, Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div ha.ne' hb.ne']
  dsimp [f] at hfab
  linarith

/-- Strict power-ratio comparison for `0 < a < b` and `0 < y`:
`(a / b) ^ y < b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))`. -/
theorem pow_lt_from_upper {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    (a / b) ^ y < b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y)) := by
  have hlt := compare1_lower_lt ha hab hy
  have hb : 0 < b := lt_trans ha hab
  have hfactor : 0 < (a / b) * ((b + y) / (a + y)) := by positivity
  have hlhs : (a / b) ^ (1 + y) * ((b + y) / (a + y)) =
      ((a / b) * ((b + y) / (a + y))) * (a / b) ^ y := by
    rw [Real.rpow_add (div_pos ha hb), Real.rpow_one]
    ring
  have hrhs : b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1)) =
      ((a / b) * ((b + y) / (a + y))) *
        (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) := by
    rw [Real.rpow_sub_one hb.ne', Real.rpow_sub_one (by positivity : a + y ≠ 0),
      Real.rpow_sub_one ha.ne', Real.rpow_sub_one (by positivity : b + y ≠ 0)]
    field_simp
  rw [hlhs, hrhs] at hlt
  exact lt_of_mul_lt_mul_left hlt hfactor.le

/-- Comparison between `(a / b) ^ y` and
`(b + y) / (a + y) * (a / b) * ((a + y + 1) / (b + y + 1)) ^ y` when `0 < y < 1` and
`1 / y - y < a < b`. -/
theorem compare1_upper_of_lt_one {a b y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (ha : 1 / y - y < a) (hab : a < b) :
    (a / b) ^ y ≤ (b + y) / (a + y) * (a / b) * ((a + y + 1) / (b + y + 1)) ^ y := by
  have hc_pos : 0 < 1 / y - y := by
    rw [sub_pos, lt_div_iff₀ hy0]
    nlinarith
  have ha0 : 0 < a := lt_trans hc_pos ha
  have hb0 : 0 < b := lt_trans ha0 hab
  let f : ℝ → ℝ := fun x ↦ Real.log (x + y) - y * Real.log (x + y + 1) + (y - 1) * Real.log x
  let f' : ℝ → ℝ := fun x ↦ y ^ 2 * (x - (1 / y - y)) / (x * (x + y) * (x + y + 1))
  have hf : ∀ x ∈ Set.Ioi (1 / y - y), HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx₀ : 0 < x := lt_trans hc_pos (Set.mem_Ioi.mp hx)
    have hxy : x + y ≠ 0 := by linarith
    have hxy1 : x + (y + 1) ≠ 0 := by linarith
    have h₁ := hasDerivAt_log_add (c := y) (x := x) hxy
    have h₂ := (hasDerivAt_log_add (c := y + 1) (x := x) hxy1).const_mul y
    have h₃ := (Real.hasDerivAt_log hx₀.ne').const_mul (y - 1)
    exact hasDerivAt_congr ((h₁.fun_sub h₂).fun_add h₃)
      (fun t ↦ by simp only [f, add_assoc])
      (by dsimp [f']; field_simp; ring)
  have hf' : ∀ x ∈ interior (Set.Ioi (1 / y - y)), 0 < f' x := fun x hx ↦ by
    have hx_gt : 1 / y - y < x := by simpa using hx
    have hx₀ : 0 < x := lt_trans hc_pos hx_gt
    dsimp [f']
    positivity
  have hmono : StrictMonoOn f (Set.Ioi (1 / y - y)) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Ioi (1 / y - y)) hf hf'
  have hfab : f a < f b := hmono ha (lt_trans ha hab) hab
  have hLHS : 0 < (a / b) ^ y := by positivity
  have hRHS : 0 < (b + y) / (a + y) * (a / b) * ((a + y + 1) / (b + y + 1)) ^ y := by positivity
  refine le_of_lt ((Real.log_lt_log_iff hLHS hRHS).mp ?_)
  rw [Real.log_rpow (div_pos ha0 hb0), Real.log_div ha0.ne' hb0.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div ha0.ne' hb0.ne',
    Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity)]
  dsimp [f] at hfab
  linarith

private noncomputable def fCompare1c (y x : ℝ) : ℝ :=
  (x + 1) * (Real.log x - Real.log (x + y))

private noncomputable def dfCompare1c (y x : ℝ) : ℝ :=
  Real.log (x / (x + y)) + 1 / x + (y - 1) / (x + y)

private lemma hasDerivAt_fCompare1c {y x : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fCompare1c y) (dfCompare1c y x) x :=
  have hxy : x + y ≠ 0 := by linarith
  hasDerivAt_congr
    (hasDerivAt_linear_log_sub (c := 1) (d₁ := 0) (d₂ := y) (x := x)
      (by linarith) (by linarith))
    (fun t ↦ by simp [fCompare1c])
    (by simp only [dfCompare1c, add_zero]; field_simp; ring)

private lemma hasDerivAt_dfCompare1c {y x : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (dfCompare1c y) (y * (x * y - 2 * x - y) / (x ^ 2 * (x + y) ^ 2)) x := by
  have hxy : x + y ≠ 0 := by linarith
  have hlog := hasDerivAt_log_add_div_add (a := 0) (b := y) (x := x)
    (by linarith) (by linarith)
  have hd1 := hasDerivAt_inv_add (c := 0) (x := x) (by linarith)
  have hd2 := hasDerivAt_const_div_add (k := y - 1) (c := y) (x := x) hxy
  exact hasDerivAt_congr ((hlog.fun_add hd1).fun_add hd2)
    (fun _ ↦ by simp only [dfCompare1c, add_zero])
    (by simp only [add_zero]; field_simp; ring)

private lemma tendsto_dfCompare1c (y : ℝ) :
    Tendsto (dfCompare1c y) atTop (𝓝 0) := by
  have ht := ((tendsto_log_add_div_add 0 y).add (tendsto_const_div_add 1 0)).add
    (tendsto_const_div_add (y - 1) y)
  rw [add_zero, add_zero] at ht
  exact ht.congr fun x ↦ by simp [dfCompare1c]

private lemma compare1_main1_upper_lt_from_of_deriv_pos {a b y : ℝ}
    (ha : 0 < a) (hab : a < b) (hy : 0 < y) (hdf : ∀ x ∈ Set.Ioo a b, 0 < dfCompare1c y x) :
    ((b + y) / (a + y)) ^ (1 - y) * (a / b) <
      b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y)) := by
  have hmono : StrictMonoOn (fCompare1c y) (Set.Icc a b) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Icc a b)
      (fun x hx ↦ hasDerivAt_fCompare1c (lt_of_lt_of_le ha hx.1) hy)
      (fun x hx ↦ hdf x (by simpa [interior_Icc] using hx))
  have hfab : fCompare1c y a < fCompare1c y b :=
    hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  have hb : 0 < b := lt_trans ha hab
  have hLHS : 0 < ((b + y) / (a + y)) ^ (1 - y) * (a / b) := by positivity
  have hRHS : 0 < b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y)) := by positivity
  refine (Real.log_lt_log_iff hLHS hRHS).mp ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div ha.ne' hb.ne',
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hb, Real.log_rpow (by positivity),
    Real.log_rpow ha, Real.log_rpow (by positivity)]
  dsimp [fCompare1c] at hfab
  linarith

/-- Comparison between the upper bounds for beta ratios when `0 < y ≤ 2`: for all
`0 < a < b`, `((b + y) / (a + y)) ^ (1 - y) * (a / b)` is strictly smaller than
`b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))`. -/
theorem compare1_main1_upper_lt_from_of_le_two {a b y : ℝ}
    (ha : 0 < a) (hab : a < b) (hy0 : 0 < y) (hy2 : y ≤ 2) :
    ((b + y) / (a + y)) ^ (1 - y) * (a / b) <
      b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y)) := by
  have hanti : StrictAntiOn (dfCompare1c y) (Set.Ioi 0) :=
    strictAntiOn_of_hasDerivAt_neg (convex_Ioi 0)
      (fun x hx ↦ hasDerivAt_dfCompare1c (Set.mem_Ioi.mp hx) hy0)
      (fun x hx ↦ by
        have hx₀ : 0 < x := by simpa using hx
        have hnum : x * y - 2 * x - y < 0 := by nlinarith
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy0 hnum) (by positivity))
  exact compare1_main1_upper_lt_from_of_deriv_pos ha hab hy0 fun x hx ↦
    pos_on_Ioi_of_strictAntiOn_tendsto_zero hanti (tendsto_dfCompare1c y) (lt_trans ha hx.1)

/-- Sharp comparison between the upper bounds for beta ratios when `2 < y`: for `0 < a < b`
satisfying `0 ≤ Real.log (b / (b + y)) + 1 / b + (y - 1) / (b + y)`,
`((b + y) / (a + y)) ^ (1 - y) * (a / b)` is strictly smaller than
`b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))`. -/
theorem compare1_main1_upper_lt_from_of_two_lt {a b y : ℝ}
    (ha : 0 < a) (hab : a < b) (hy : 2 < y)
    (hb : 0 ≤ Real.log (b / (b + y)) + 1 / b + (y - 1) / (b + y)) :
    ((b + y) / (a + y)) ^ (1 - y) * (a / b) <
      b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y)) := by
  have hy0 : 0 < y := lt_trans zero_lt_two hy
  let x₀ : ℝ := y / (y - 2)
  have hx₀ : 0 < x₀ := div_pos hy0 (sub_pos.mpr hy)
  have hmono_right : StrictMonoOn (dfCompare1c y) (Set.Ici x₀) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Ici x₀)
      (fun x hx ↦ hasDerivAt_dfCompare1c (lt_of_lt_of_le hx₀ (Set.mem_Ici.mp hx)) hy0)
      (fun x hx ↦ by
        have hx_gt : x₀ < x := by simpa [interior_Ici] using hx
        have hxpos : 0 < x := lt_trans hx₀ hx_gt
        have h1 : y < x * (y - 2) := (div_lt_iff₀ (sub_pos.mpr hy)).mp hx_gt
        exact div_pos (mul_pos hy0 (by linarith)) (by positivity))
  have hb_lt_x₀ : b < x₀ := by
    by_contra hge
    have hneg := neg_on_Ici_of_strictMonoOn_tendsto_zero hmono_right (tendsto_dfCompare1c y)
      (Set.mem_Ici.mpr (not_lt.mp hge))
    exact hneg.not_ge hb
  have hanti_left : StrictAntiOn (dfCompare1c y) (Set.Ioc 0 x₀) :=
    strictAntiOn_of_hasDerivAt_neg (convex_Ioc 0 x₀)
      (fun x hx ↦ hasDerivAt_dfCompare1c (Set.mem_Ioc.mp hx).1 hy0)
      (fun x hx ↦ by
        have hx_mem : x ∈ Set.Ioo 0 x₀ := by simpa [interior_Ioc] using hx
        have hxpos : 0 < x := hx_mem.1
        have h1 : x * (y - 2) < y := (lt_div_iff₀ (sub_pos.mpr hy)).mp hx_mem.2
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy0 (by linarith)) (by positivity))
  refine compare1_main1_upper_lt_from_of_deriv_pos ha hab hy0 fun x hx ↦ ?_
  have hx_mem : x ∈ Set.Ioc 0 x₀ := ⟨lt_trans ha hx.1, (lt_trans hx.2 hb_lt_x₀).le⟩
  have hb_mem : b ∈ Set.Ioc 0 x₀ := ⟨lt_trans ha hab, hb_lt_x₀.le⟩
  exact lt_of_le_of_lt hb (hanti_left hx_mem hb_mem hx.2)

/-- Non-vacuity of the sharp derivative condition in `compare1_main1_upper_lt_from_of_two_lt`:
for every `2 < y`, setting `b = 1 / (y + 1)` makes
`Real.log (b / (b + y)) + 1 / b + (y - 1) / (b + y)` strictly positive. -/
theorem compare1_two_lt_deriv_pos {y : ℝ} (hy : 2 < y) :
    let b := 1 / (y + 1)
    0 < Real.log (b / (b + y)) + 1 / b + (y - 1) / (b + y) := by
  intro b
  have hb : 0 < b := one_div_pos.mpr (by linarith)
  have hinv_b : 1 / b = y + 1 := by simp [b]
  have hratio_eq : (b + y) / b = 1 + y * (y + 1) := by
    dsimp [b]
    field_simp
  have hratio : (b + y) / b < (y + 1) ^ 2 := by
    rw [hratio_eq]
    nlinarith
  have hlog1 : Real.log ((b + y) / b) < 2 * Real.log (y + 1) := by
    have h := Real.log_lt_log (by positivity) hratio
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])
  have hlog_split : Real.log (y + 1) = Real.log ((y + 1) / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  have hlog_le : Real.log ((y + 1) / 2) ≤ (y + 1) / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_lt : 2 * Real.log (y + 1) < y + 1 := by linarith
  have hinv_log : Real.log (b / (b + y)) = -Real.log ((b + y) / b) := by
    rw [← Real.log_inv, inv_div]
  have hterm3 : 0 < (y - 1) / (b + y) := div_pos (by linarith) (by positivity)
  linarith

/-- Non-vacuity of `compare1_main1_upper_lt_from_of_two_lt`: for every `2 < y`, there exist
`0 < a < b` satisfying `0 ≤ Real.log (b / (b + y)) + 1 / b + (y - 1) / (b + y)`. -/
theorem compare1_two_lt_nonempty {y : ℝ} (hy : 2 < y) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ 0 ≤ Real.log (b / (b + y)) + 1 / b + (y - 1) / (b + y) :=
  ⟨1 / (2 * (y + 1)), 1 / (y + 1), by positivity,
    one_div_lt_one_div_of_lt (by positivity) (by linarith),
    (compare1_two_lt_deriv_pos hy).le⟩

/-- Lower-bound comparison for `1 < y < 2` and `(y ^ 2 - y) / (2 - y) < a < b`:
`b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1)) ≤ (a / b) ^ y`. -/
theorem compare1_from_le_pow_of_one_lt_lt_two {a b y : ℝ}
    (hy1 : 1 < y) (hy2 : y < 2) (ha : (y ^ 2 - y) / (2 - y) < a) (hab : a < b) :
    b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1)) ≤ (a / b) ^ y := by
  let x₀ : ℝ := (y ^ 2 - y) / (2 - y)
  have hx₀ : 0 < x₀ := div_pos (by nlinarith) (sub_pos.mpr hy2)
  have ha0 : 0 < a := lt_trans hx₀ ha
  have hb0 : 0 < b := lt_trans ha0 hab
  have hy0 : 0 < y := lt_trans zero_lt_one hy1
  let f : ℝ → ℝ := fun x ↦ (x + y - 1) * (Real.log x - Real.log (x + y))
  let f' : ℝ → ℝ := fun x ↦ Real.log (x / (x + y)) + (y - 1) / x + 1 / (x + y)
  have hf : ∀ x ∈ Set.Ioi x₀, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hxpos : 0 < x := lt_trans hx₀ (Set.mem_Ioi.mp hx)
    have hxy : x + y ≠ 0 := by linarith
    exact hasDerivAt_congr
      (hasDerivAt_linear_log_sub (c := y - 1) (d₁ := 0) (d₂ := y) (x := x)
        (by linarith) (by linarith))
      (fun t ↦ by simp [f, add_sub_assoc])
      (by simp only [f', add_zero]; field_simp; ring)
  have hf' : ∀ x ∈ Set.Ioi x₀, HasDerivAt f'
      (y * (y - y * x - y ^ 2 + 2 * x) / (x ^ 2 * (x + y) ^ 2)) x := fun x hx ↦ by
    have hxpos : 0 < x := lt_trans hx₀ (Set.mem_Ioi.mp hx)
    have hxy : x + y ≠ 0 := by linarith
    have hlog := hasDerivAt_log_add_div_add (a := 0) (b := y) (x := x)
      (by linarith) (by linarith)
    have hd1 := hasDerivAt_const_div_add (k := y - 1) (c := 0) (x := x) (by linarith)
    have hd2 := hasDerivAt_inv_add (c := y) (x := x) hxy
    exact hasDerivAt_congr ((hlog.fun_add hd1).fun_add hd2)
      (fun _ ↦ by simp only [f', add_zero])
      (by simp only [add_zero]; field_simp; ring)
  have hf'_mono : StrictMonoOn f' (Set.Ioi x₀) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Ioi x₀) hf' fun x hx ↦ by
      have hx_gt : x₀ < x := by simpa using hx
      have hxpos : 0 < x := lt_trans hx₀ hx_gt
      have h1 : y ^ 2 - y < x * (2 - y) := (div_lt_iff₀ (sub_pos.mpr hy2)).mp hx_gt
      exact div_pos (mul_pos hy0 (by linarith)) (by positivity)
  have hf'_tend : Tendsto f' atTop (𝓝 0) := by
    have ht := ((tendsto_log_add_div_add 0 y).add (tendsto_const_div_add (y - 1) 0)).add
      (tendsto_const_div_add 1 y)
    rw [add_zero, add_zero] at ht
    exact ht.congr fun x ↦ by simp [f']
  have hf_anti : StrictAntiOn f (Set.Ioi x₀) :=
    strictAntiOn_of_hasDerivAt_neg (convex_Ioi x₀) hf fun x hx ↦
      neg_on_Ioi_of_strictMonoOn_tendsto_zero hf'_mono hf'_tend (by simpa using hx)
  have hfab : f b < f a := hf_anti ha (lt_trans ha hab) hab
  have hLHS :
      0 < b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1)) := by
    positivity
  have hRHS : 0 < (a / b) ^ y := by positivity
  refine le_of_lt ((Real.log_lt_log_iff hLHS hRHS).mp ?_)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hb0, Real.log_rpow (by positivity),
    Real.log_rpow ha0, Real.log_rpow (by positivity), Real.log_rpow (div_pos ha0 hb0),
    Real.log_div ha0.ne' hb0.ne']
  dsimp [f] at hfab
  linarith

/-- Comparison between the first-main upper bound and the two-sided upper bound: for `0 < a < b`
and `0 < y`, `((b + y) / (a + y)) ^ (1 - y) * (a / b)` is at most
`(b + y) / (a + y) * (a / b) * ((a + y + 1) / (b + y + 1)) ^ y`. -/
theorem main1_upper_le_twoside1_upper {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    ((b + y) / (a + y)) ^ (1 - y) * (a / b) ≤
      (b + y) / (a + y) * (a / b) * ((a + y + 1) / (b + y + 1)) ^ y := by
  have hb : 0 < b := lt_trans ha hab
  have hbase_pos : 0 < (b + y) / (a + y) := by positivity
  have hpow : ((b + y) / (a + y)) ^ (1 - y) =
      ((b + y) / (a + y)) * ((a + y) / (b + y)) ^ y := by
    rw [sub_eq_add_neg, Real.rpow_add hbase_pos, Real.rpow_one, Real.rpow_neg_eq_inv_rpow, inv_div]
  rw [hpow, mul_assoc, mul_comm (((a + y) / (b + y)) ^ y) (a / b), ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.rpow_le_rpow (by positivity) ?_ hy.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### Section 2: Third Beta-Ratio Comparison Lemma (`y ≥ 1`) -/

/-- Upper bound comparison for `0 < a < b` and `1 ≤ y`:
`a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) / (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y))` is at
most `a * (b + y) / (b * (a + y)) * ((a + y + 1) / (b + y + 1)) ^ y`. -/
theorem compare2_upper_le_twoside1 {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 1 ≤ y) :
    a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) /
        (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y)) ≤
      a * (b + y) / (b * (a + y)) * ((a + y + 1) / (b + y + 1)) ^ y := by
  let f : ℝ → ℝ := fun x ↦
    (x + 1) * Real.log (x + 1) - (x + y + 1) * Real.log (x + y) + y * Real.log (x + y + 1)
  let f' : ℝ → ℝ := fun x ↦ Real.log ((x + 1) / (x + y)) - 1 / (x + y) + y / (x + y + 1)
  have hf : ∀ x ∈ Set.Ioi 0, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx₀ : 0 < x := Set.mem_Ioi.mp hx
    have h₁ := hasDerivAt_linear_log (c := 1) (d := 1) (x := x) (by linarith)
    have h₂ := hasDerivAt_linear_log (c := y + 1) (d := y) (x := x) (by linarith)
    have h₃ := (hasDerivAt_log_add (c := y + 1) (x := x) (by linarith)).const_mul y
    have hx1 : x + 1 ≠ 0 := by linarith
    have hxy : x + y ≠ 0 := by linarith
    have hxy1 : x + y + 1 ≠ 0 := by linarith
    exact hasDerivAt_congr ((h₁.fun_sub h₂).fun_add h₃)
      (fun t ↦ by simp only [f]; ring_nf)
      (by dsimp [f']; rw [Real.log_div hx1 hxy]; field_simp; ring)
  have hf' : ∀ x ∈ Set.Ioi 0, HasDerivAt f'
      (((x + 1) * y * (2 * (x + y) + 1) + (y - 1) ^ 2 * (x + y + 1) ^ 2) /
        ((x + 1) * (x + y) ^ 2 * (x + y + 1) ^ 2)) x := fun x hx ↦ by
    have hx₀ : 0 < x := Set.mem_Ioi.mp hx
    have hx1 : x + 1 ≠ 0 := by linarith
    have hxy : x + y ≠ 0 := by linarith
    have hxy1 : x + (y + 1) ≠ 0 := by linarith
    have hlog := hasDerivAt_log_add_div_add (a := 1) (b := y) (x := x)
      (by linarith) (by linarith)
    have hd1 := hasDerivAt_inv_add (c := y) (x := x) hxy
    have hd2 := hasDerivAt_const_div_add (k := y) (c := y + 1) (x := x) hxy1
    exact hasDerivAt_congr ((hlog.fun_sub hd1).fun_add hd2)
      (fun _ ↦ by simp only [f', add_assoc])
      (by rw [← add_assoc]; field_simp; ring)
  have hf'_mono : StrictMonoOn f' (Set.Ioi 0) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Ioi 0) hf' fun x hx ↦ by
      have hx₀ : 0 < x := by simpa using hx
      have hnum : 0 < (x + 1) * y * (2 * (x + y) + 1) + (y - 1) ^ 2 * (x + y + 1) ^ 2 := by
        positivity
      exact div_pos hnum (by positivity)
  have hf'_tend : Tendsto f' atTop (𝓝 0) := by
    have ht := ((tendsto_log_add_div_add 1 y).sub (tendsto_const_div_add 1 y)).add
      (tendsto_const_div_add y (y + 1))
    rw [sub_zero, add_zero] at ht
    exact ht.congr fun x ↦ by simp [f', add_assoc]
  have hf_anti : StrictAntiOn f (Set.Ioi 0) :=
    strictAntiOn_of_hasDerivAt_neg (convex_Ioi 0) hf fun x hx ↦
      neg_on_Ioi_of_strictMonoOn_tendsto_zero hf'_mono hf'_tend (by simpa using hx)
  have hfab : f b < f a := hf_anti ha (lt_trans ha hab) hab
  have hb : 0 < b := lt_trans ha hab
  have hLHS :
      0 < a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) /
        (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y)) := by
    positivity
  have hRHS : 0 < a * (b + y) / (b * (a + y)) * ((a + y + 1) / (b + y + 1)) ^ y := by positivity
  refine le_of_lt ((Real.log_lt_log_iff hLHS hRHS).mp ?_)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul ha.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hb.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul ha.ne' (by positivity), Real.log_mul hb.ne' (by positivity),
    Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity)]
  dsimp [f] at hfab
  linarith

/-- Lower-bound comparison for `0 < a < b` and `1 ≤ y`:
`b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1))` is at most
`b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) / (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1))`. -/
theorem compare2_from_le_lower {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 1 ≤ y) :
    b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1)) ≤
      b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) / (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1)) := by
  let f : ℝ → ℝ := fun x ↦ (x + y - 1) * (Real.log (x + y - 1) - Real.log (x + y))
  let f' : ℝ → ℝ := fun x ↦ Real.log ((x + y - 1) / (x + y)) + 1 / (x + y)
  have hf : ∀ x ∈ Set.Ioi 0, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx₀ : 0 < x := Set.mem_Ioi.mp hx
    have hxy : x + y ≠ 0 := by linarith
    have hxy1 : x + (y - 1) ≠ 0 := by linarith
    exact hasDerivAt_congr
      (hasDerivAt_linear_log_sub (c := y - 1) (d₁ := y - 1) (d₂ := y) (x := x)
        (by linarith) (by linarith))
      (fun t ↦ by simp [f, add_sub_assoc])
      (by simp only [f', add_sub_assoc]; field_simp; ring)
  have hf' : ∀ x ∈ interior (Set.Ioi 0), f' x < 0 := fun x hx ↦ by
    have hx₀ : 0 < x := by simpa using hx
    have hnum : 0 < x + y - 1 := by linarith
    have hden : 0 < x + y := by linarith
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hnum hden)
      (ne_of_lt <| by rw [div_lt_one hden]; linarith)
    have hfrac : (x + y - 1) / (x + y) - 1 = -(1 / (x + y)) := by field_simp; ring
    dsimp [f']
    linarith
  have hanti : StrictAntiOn f (Set.Ioi 0) :=
    strictAntiOn_of_hasDerivAt_neg (convex_Ioi 0) hf hf'
  have hfab : f b < f a := hanti ha (lt_trans ha hab) hab
  have hb : 0 < b := lt_trans ha hab
  have hay1 : 0 < a + y - 1 := by linarith
  have hby1 : 0 < b + y - 1 := by linarith
  have hLHS :
      0 < b ^ (b - 1) * (a + y) ^ (a + y - 1) / (a ^ (a - 1) * (b + y) ^ (b + y - 1)) := by
    positivity
  have hRHS :
      0 < b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) /
        (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1)) := by
    positivity
  refine le_of_lt ((Real.log_lt_log_iff hLHS hRHS).mp ?_)
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hb, Real.log_rpow (by positivity), Real.log_rpow ha,
    Real.log_rpow (by positivity), Real.log_rpow hay1, Real.log_rpow hby1]
  dsimp [f] at hfab
  linarith

/-- Upper-bound comparison for `0 < a < b` and `1 ≤ y`:
`a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) / (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y))` is at
most `b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))`. -/
theorem compare2_upper_le_from {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 1 ≤ y) :
    a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) /
        (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y)) ≤
      b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y)) := by
  have hb : 0 < b := lt_trans ha hab
  have hay : 0 < a + y := by linarith
  have hby : 0 < b + y := by linarith
  have h1 := pow_lt_from_upper ha hab zero_lt_one
  rw [Real.rpow_one, lt_div_iff₀ (by positivity)] at h1
  have hmul := mul_lt_mul_of_pos_right h1
    (by positivity : 0 < b * (a + y) ^ (a + y) * (b + y) ^ (b + y))
  have e1 : a / b * (a ^ a * (b + 1) ^ (b + 1)) * (b * (a + y) ^ (a + y) * (b + y) ^ (b + y)) =
      a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) * (a ^ a * (b + y) ^ (b + y)) := by
    field_simp
  have e2 : b ^ b * (a + 1) ^ (a + 1) * (b * (a + y) ^ (a + y) * (b + y) ^ (b + y)) =
      b ^ b * (a + y) ^ (a + y) * (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y)) := by
    ring
  rw [e1, e2] at hmul
  exact le_of_lt ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr hmul)

/-- Lower-bound comparison against `(a / b) ^ y` for `0 < a < b` and `1 ≤ y`:
`(a / b) ^ y ≤ b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) / (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1))`.
-/
theorem compare2_pow_le_lower {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 1 ≤ y) :
    (a / b) ^ y ≤
      b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) / (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1)) := by
  let f : ℝ → ℝ := fun x ↦ (x + y - 1) * (Real.log (x + y - 1) - Real.log x)
  let f' : ℝ → ℝ := fun x ↦ Real.log ((x + y - 1) / x) - (y - 1) / x
  have hf : ∀ x ∈ Set.Ioi 0, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx₀ : 0 < x := Set.mem_Ioi.mp hx
    have hxy1 : x + (y - 1) ≠ 0 := by linarith
    exact hasDerivAt_congr
      (hasDerivAt_linear_log_sub (c := y - 1) (d₁ := y - 1) (d₂ := 0) (x := x)
        (by linarith) (by linarith))
      (fun t ↦ by simp [f, add_sub_assoc])
      (by simp only [f', add_sub_assoc, add_zero]; field_simp; ring)
  have hf' : ∀ x ∈ interior (Set.Ioi 0), f' x ≤ 0 := fun x hx ↦ by
    have hx₀ : 0 < x := by simpa using hx
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + y - 1) hx₀)
    have hfrac : (x + y - 1) / x - 1 = (y - 1) / x := by field_simp; ring
    dsimp [f']
    linarith
  have hanti : AntitoneOn f (Set.Ioi 0) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ioi 0) hf hf'
  have hfab : f b ≤ f a := hanti ha (lt_trans ha hab) hab.le
  have hb : 0 < b := lt_trans ha hab
  have hay1 : 0 < a + y - 1 := by linarith
  have hby1 : 0 < b + y - 1 := by linarith
  have hLHS : 0 < (a / b) ^ y := by positivity
  have hRHS :
      0 < b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) /
        (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1)) := by
    positivity
  refine (Real.log_le_log_iff hLHS hRHS).mp ?_
  rw [Real.log_rpow (div_pos ha hb), Real.log_div ha.ne' hb.ne',
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hb, Real.log_rpow hay1,
    Real.log_rpow ha, Real.log_rpow hby1]
  dsimp [f] at hfab
  linarith

/-- Upper-bound comparison for `0 < a < b` and `1 ≤ y`:
`a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) / (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y))` is at
most `((b + y) / (a + y)) ^ (1 - y) * (a / b)`. -/
theorem compare2_upper_le_main1 {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 1 ≤ y) :
    a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) /
        (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y)) ≤
      ((b + y) / (a + y)) ^ (1 - y) * (a / b) := by
  let f : ℝ → ℝ := fun x ↦ (x + 1) * (Real.log (x + 1) - Real.log (x + y))
  let f' : ℝ → ℝ := fun x ↦ Real.log ((x + 1) / (x + y)) + (y - 1) / (x + y)
  have hf : ∀ x ∈ Set.Ioi 0, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx₀ : 0 < x := Set.mem_Ioi.mp hx
    have hx1 : x + 1 ≠ 0 := by linarith
    have hxy : x + y ≠ 0 := by linarith
    exact hasDerivAt_congr
      (hasDerivAt_linear_log_sub (c := 1) (d₁ := 1) (d₂ := y) (x := x)
        (by linarith) (by linarith))
      (fun t ↦ by simp [f])
      (by dsimp [f']; field_simp; ring)
  have hf' : ∀ x ∈ interior (Set.Ioi 0), f' x ≤ 0 := fun x hx ↦ by
    have hx₀ : 0 < x := by simpa using hx
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (by linarith : 0 < x + 1) (by linarith : 0 < x + y))
    have hfrac : (x + 1) / (x + y) - 1 = -((y - 1) / (x + y)) := by field_simp; ring
    dsimp [f']
    linarith
  have hanti : AntitoneOn f (Set.Ioi 0) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ioi 0) hf hf'
  have hfab : f b ≤ f a := hanti ha (lt_trans ha hab) hab.le
  have hb : 0 < b := lt_trans ha hab
  have hLHS :
      0 < a * (b + 1) ^ (b + 1) * (a + y) ^ (a + y) /
        (b * (a + 1) ^ (a + 1) * (b + y) ^ (b + y)) := by
    positivity
  have hRHS : 0 < ((b + y) / (a + y)) ^ (1 - y) * (a / b) := by positivity
  refine (Real.log_le_log_iff hLHS hRHS).mp ?_
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul ha.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hb.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div ha.ne' hb.ne']
  dsimp [f] at hfab
  linarith

/-! ### Section 3: Reciprocal-Exponent Comparison Lemma -/

/-- Upper-bound comparison for `0 < a < b` and `0 < y < 1`:
`(a / b) * (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) ^ (1 - 1 / y) ≤ (a / b) ^ y`.
-/
theorem compare3_le_pow {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy0 : 0 < y) (hy1 : y < 1) :
    (a / b) * (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) ^ (1 - 1 / y) ≤
      (a / b) ^ y := by
  have hb : 0 < b := lt_trans ha hab
  have hexp_neg : 1 - 1 / y < 0 := by
    rw [sub_neg, one_lt_div hy0]
    exact hy1
  have hbase_lt := pow_lt_from_upper ha hab hy0
  have hpow_lt : (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) ^ (1 - 1 / y) <
      ((a / b) ^ y) ^ (1 - 1 / y) :=
    Real.rpow_lt_rpow_of_neg (by positivity) hbase_lt hexp_neg
  have hmul : (a / b) * ((a / b) ^ y) ^ (1 - 1 / y) = (a / b) ^ y := by
    rw [← Real.rpow_mul (div_pos ha hb).le,
      show y * (1 - 1 / y) = y - 1 by field_simp]
    nth_rw 1 [← Real.rpow_one (a / b)]
    rw [← Real.rpow_add (div_pos ha hb)]
    ring_nf
  exact le_of_lt <| hmul ▸ mul_lt_mul_of_pos_left hpow_lt (div_pos ha hb)

/-- Lower-bound comparison for `0 < a < b` and `1 ≤ y`:
`b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) / (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1))` is at most
`(a / b) * (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) ^ (1 - 1 / y)`. -/
theorem compare3_ge_main3_lower {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 1 ≤ y) :
    b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) / (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1)) ≤
      (a / b) * (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) ^ (1 - 1 / y) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  let f : ℝ → ℝ := fun x ↦
    (x / y) * Real.log x + (1 - 1 / y) * (x + y) * Real.log (x + y) -
      (x + y - 1) * Real.log (x + y - 1)
  let f' : ℝ → ℝ := fun x ↦
    (1 / y) * Real.log (x / (x + y)) + Real.log ((x + y) / (x + y - 1))
  have hf : ∀ x ∈ Set.Ioi 0, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx₀ : 0 < x := Set.mem_Ioi.mp hx
    have hxy : x + y ≠ 0 := by linarith
    have hxy1 : x + y - 1 ≠ 0 := by linarith
    have hxy1' : x + (y - 1) ≠ 0 := by linarith
    have h₁ : HasDerivAt (fun t ↦ (t / y) * Real.log t) ((1 / y) * Real.log x + 1 / y) x := by
      have hd := ((hasDerivAt_id' x).div_const y).fun_mul (Real.hasDerivAt_log hx₀.ne')
      exact hasDerivAt_congr hd (fun _ ↦ rfl) (by field_simp)
    have h₂ : HasDerivAt (fun t ↦ (1 - 1 / y) * ((t + y) * Real.log (t + y)))
        ((1 - 1 / y) * (Real.log (x + y) + (x + y) / (x + y))) x :=
      (hasDerivAt_linear_log (c := y) (d := y) (x := x) (by linarith)).const_mul (1 - 1 / y)
    have h₃ := hasDerivAt_linear_log (c := y - 1) (d := y - 1) (x := x)
      (by linarith : 0 < x + (y - 1))
    exact hasDerivAt_congr ((h₁.fun_add h₂).fun_sub h₃)
      (fun _ ↦ by simp only [f, add_sub_assoc, mul_assoc])
      (by
        dsimp [f']
        rw [Real.log_div hx₀.ne' hxy, Real.log_div hxy hxy1, ← add_sub_assoc x y 1]
        field_simp [hxy1']
        ring)
  have hf' : ∀ x ∈ Set.Ioi 0, HasDerivAt f'
      ((y - 1) / (x * (x + y) * (x + y - 1))) x := fun x hx ↦ by
    have hx₀ : 0 < x := Set.mem_Ioi.mp hx
    have hxy : x + y ≠ 0 := by linarith
    have hxy1 : x + (y - 1) ≠ 0 := by linarith
    have hxy1' : x + y - 1 ≠ 0 := by linarith
    have h₁ := (hasDerivAt_log_add_div_add (a := 0) (b := y) (x := x)
      (by linarith) (by linarith)).const_mul (1 / y)
    have h₂ := hasDerivAt_log_add_div_add (a := y) (b := y - 1) (x := x)
      (by linarith) (by linarith)
    exact hasDerivAt_congr (h₁.fun_add h₂)
      (fun _ ↦ by simp only [f', add_zero, add_sub_assoc])
      (by simp only [add_zero]; field_simp [hxy, hxy1, hxy1']; ring)
  have hf'_mono : MonotoneOn f' (Set.Ioi 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioi 0) hf' fun x hx ↦ by
      have hx₀ : 0 < x := by simpa using hx
      have hden : 0 < x * (x + y) * (x + y - 1) := by
        refine mul_pos (mul_pos hx₀ (by linarith)) (by linarith)
      exact div_nonneg (sub_nonneg.mpr hy) hden.le
  have hf'_tend : Tendsto f' atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x ↦ (1 / y) * Real.log ((x + 0) / (x + y))) atTop (𝓝 ((1 / y) * 0)) :=
      (tendsto_log_add_div_add 0 y).const_mul (1 / y)
    have ht2 : Tendsto (fun x ↦ Real.log ((x + y) / (x + (y - 1)))) atTop (𝓝 0) :=
      tendsto_log_add_div_add y (y - 1)
    have ht := ht1.add ht2
    rw [mul_zero, zero_add] at ht
    exact ht.congr fun x ↦ by simp [f', add_sub_assoc]
  have hf_anti : AntitoneOn f (Set.Ioi 0) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ioi 0) hf fun x hx ↦
      nonpos_on_Ioi_of_monotoneOn_tendsto_zero hf'_mono hf'_tend (by simpa using hx)
  have hfab : f b ≤ f a := hf_anti ha (lt_trans ha hab) hab.le
  have hb : 0 < b := lt_trans ha hab
  have hay1 : 0 < a + y - 1 := by linarith
  have hby1 : 0 < b + y - 1 := by linarith
  have hLHS :
      0 < b ^ (b - 1) * (a + y - 1) ^ (a + y - 1) /
        (a ^ (a - 1) * (b + y - 1) ^ (b + y - 1)) := by
    positivity
  have hRHS :
      0 < (a / b) * (b ^ b * (a + y) ^ (a + y) / (a ^ a * (b + y) ^ (b + y))) ^ (1 - 1 / y) := by
    positivity
  refine (Real.log_le_log_iff hLHS hRHS).mp ?_
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hb, Real.log_rpow hay1,
    Real.log_rpow ha, Real.log_rpow hby1, Real.log_mul (by positivity) (by positivity),
    Real.log_div ha.ne' hb.ne', Real.log_rpow (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hb, Real.log_rpow (by positivity),
    Real.log_rpow ha, Real.log_rpow (by positivity), ← sub_nonpos]
  have hdiff :
      ((b - 1) * Real.log b + (a + y - 1) * Real.log (a + y - 1) -
        ((a - 1) * Real.log a + (b + y - 1) * Real.log (b + y - 1))) -
      (Real.log a - Real.log b + (1 - 1 / y) *
        (b * Real.log b + (a + y) * Real.log (a + y) -
          (a * Real.log a + (b + y) * Real.log (b + y)))) = f b - f a := by
    dsimp [f]
    ring
  linarith

/-! ### Section 4: Diagonal Symmetric-Beta Bound Comparisons -/

/-- Elementary rational inequality `(a - 1) / (b - 1) < a / b` for `1 < a < b`. -/
theorem sub_one_div_lt_div {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    (a - 1) / (b - 1) < a / b := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Diagonal upper-bound comparison for `0 < a < b`:
`(a / b) * ((2 * b + 1) / (2 * a + 1)) ^ (1 / 2 : ℝ) < (a / b) ^ (1 / 2 : ℝ)`. -/
theorem diag_upper_improved_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (a / b) * ((2 * b + 1) / (2 * a + 1)) ^ (1 / 2 : ℝ) < (a / b) ^ (1 / 2 : ℝ) := by
  have hb : 0 < b := lt_trans ha hab
  have hsplit : a / b = (a / b) ^ (1 / 2 : ℝ) * (a / b) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (div_pos ha hb), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hmul : (a / b) ^ (1 / 2 : ℝ) * ((2 * b + 1) / (2 * a + 1)) ^ (1 / 2 : ℝ) =
      ((a / b) * ((2 * b + 1) / (2 * a + 1))) ^ (1 / 2 : ℝ) :=
    (Real.mul_rpow (div_pos ha hb).le (by positivity)).symm
  have hlt1 : (a / b) * ((2 * b + 1) / (2 * a + 1)) < 1 := by
    rw [div_mul_div_comm, div_lt_one (by positivity)]
    linarith
  have hpow_lt1 : ((a / b) * ((2 * b + 1) / (2 * a + 1))) ^ (1 / 2 : ℝ) < 1 := by
    have h := Real.rpow_lt_rpow (by positivity) hlt1 (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [Real.one_rpow] at h
  have hfinal := mul_lt_mul_of_pos_left hpow_lt1 (Real.rpow_pos_of_pos (div_pos ha hb) (1 / 2 : ℝ))
  rw [mul_one] at hfinal
  nth_rw 1 [hsplit]
  rw [mul_assoc, hmul]
  exact hfinal

/-- For `0 < a < b`, the full upper bound of Theorem `\label{thm:main22}`
is strictly tighter than the upper bound of Theorem `\label{thm:main2}`. -/
theorem diag_upper_bound_improved_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.exp (a - b) * (a / b) * ((2 * b + 1) / (2 * a + 1)) ^ (1 / 2 : ℝ) <
      Real.exp (a - b) * (a / b) ^ (1 / 2 : ℝ) := by
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left (diag_upper_improved_lt ha hab) (Real.exp_pos (a - b))

end Papers.arxiv_2508_02327
