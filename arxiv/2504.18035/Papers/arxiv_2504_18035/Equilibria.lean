module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_18035.Model
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nullclines, Boundary Equilibria, and Interior Equilibria

Formalization of Section 4 (`sec:3iscdequil`) of D Bhanu Prakash and D K K Vamsi, *Dynamics and
Control of Additional Food Provided Prey-Predator Systems exhibiting Holling Type-III Functional
Response and Intra-specific Competition among Predators* (`arXiv:2504.18035v1`):

- Exact characterization of the nontrivial prey nullcline (`preyNullcline`), its slope and
  discriminant `preyNullclineDisc`
  `\triangle = \frac{4}{\gamma^2}(1+\alpha\xi)(\gamma^2 - 27(1+\alpha\xi))`,
  and strict monotonicity for `\triangle < 0` vs two turning points for `\triangle > 0`;
- Exact characterization of the nontrivial predator nullcline (`predatorNullcline`), its
  intercepts on the positive `y`-axis and positive `x`-axis;
- Boundary equilibria `E₀ = (0, 0)`, `E₁ = (γ, 0)`,
  `E₂ = (0, (δξ - m(1 + αξ)) / (ε(1 + αξ)))`;
- Interior equilibrium quintic polynomial `interiorPoly` (`\eqref{3iscdxstar}`), proof that every
  interior equilibrium has `x^*` as a root of `interiorPoly` (hence at most 5 distinct positive
  interior equilibria), and Lemma `\ref{3iscdintcond}`: existence of an interior equilibrium
  `E^* = (x^*, y^*)` with `0 < x^* < γ` and `0 < y^*` under
  `\delta \xi - m(1 + \alpha\xi) > -\gamma^2(\delta - m)` together with the repaired lower bound
  `x^* > ε / (δ - m + ε/γ)` when `α ≥ 1` (and the general lower bound
  `\frac{\epsilon}{\delta \max(1, \alpha^{-1}) - m + \epsilon/\gamma} < x^* < \gamma` for all
  `\alpha > 0` (and `\frac{\epsilon}{\delta(1+\xi) - m + \epsilon/\gamma} < x^* < \gamma` for
  `\alpha = 0`), packaged together in `lemma_3iscdintcond_repaired`.

## Main declarations

- `Papers.arxiv_2504_18035.preyNullcline`, `Papers.arxiv_2504_18035.predatorNullcline`,
  `Papers.arxiv_2504_18035.preyNullclineSlopeNum`,
  `Papers.arxiv_2504_18035.preyNullclineDisc`: nullclines, slope numerator, and discriminant.
- `Papers.arxiv_2504_18035.eqZero`, `Papers.arxiv_2504_18035.eqOne`,
  `Papers.arxiv_2504_18035.eqTwo`, `Papers.arxiv_2504_18035.interiorPoly`: boundary equilibria
  and the degree-5 interior-equilibrium polynomial.
- `Papers.arxiv_2504_18035.interiorEquilibrium_iff`,
  `Papers.arxiv_2504_18035.interiorEquilibrium_ncard_le_five`: characterization and at-most-5
  bound.
- `Papers.arxiv_2504_18035.exists_interiorEquilibrium`,
  `Papers.arxiv_2504_18035.interiorEquilibrium_fst_gt_of_one_le_alpha`,
  `Papers.arxiv_2504_18035.interiorEquilibrium_fst_gt_general`,
  `Papers.arxiv_2504_18035.interiorEquilibrium_fst_gt_of_alpha_zero`,
  `Papers.arxiv_2504_18035.lemma_3iscdintcond_repaired`: Lemma `\ref{3iscdintcond}` existence
  and repaired lower bounds.

## Source correspondence (`arXiv:2504.18035v1`)

- Section 4 (`sec:3iscdequil`): `\eqref{3iscdpredator}` (`predatorNullcline`),
  `\eqref{3iscdprey}` (`preyNullcline`), `\eqref{3iscdcond1}`, discriminant `\triangle`
  (`preyNullclineDisc`, `preyNullcline_strictAntiOn_of_disc_neg`,
  `preyNullclineSlopeNum_pos_at_third_of_disc_pos`),
  boundary equilibria `eqZero`, `eqOne`, `eqTwo`, `\eqref{3iscdystar}` & `\eqref{3iscdxstar}`
  (`interiorPoly`, `interiorEquilibrium_iff`, `interiorEquilibrium_ncard_le_five`),
  and Lemma `\ref{3iscdintcond}` (`exists_interiorEquilibrium`,
  `interiorEquilibrium_fst_gt_of_one_le_alpha`, `interiorEquilibrium_fst_gt_general`,
  `interiorEquilibrium_fst_gt_of_alpha_zero`, `lemma_3iscdintcond_repaired`).

## Formalization Notes

Lemma `\ref{3iscdintcond}` in `arXiv:2504.18035v1` states the lower bound
`\frac{\epsilon}{1 + \epsilon/\gamma} < x^*`, omitting the factor `(\delta - m)`. At
`\gamma = 1, \alpha = 1, \xi = 1, \delta = 20, m = 1, \epsilon = 1`,
`x^* < 1/2 = \frac{\epsilon}{1 + \epsilon/\gamma}` (see `Errata.lean`). Here we prove the sharp
repaired bound `\frac{\epsilon}{\delta - m + \epsilon/\gamma} < x^* < \gamma` (when `\alpha \ge 1`)
and the general bound
`\frac{\epsilon}{\delta \max(1, \alpha^{-1}) - m + \epsilon/\gamma} < x^* < \gamma`
for all `\alpha > 0` (with `1 + \xi` replacing `\max(1, \alpha^{-1})` at `\alpha = 0`).
-/

@[expose] public section

open Filter Polynomial Set
open scoped Topology

namespace Papers.arxiv_2504_18035

/-! ### 1. Nullclines, Slope, and Discriminant -/

section Nullclines

/-- Nontrivial prey nullcline `y = (1 - x / γ) * (1 + x^2 + α * ξ) / x`. -/
noncomputable def preyNullcline (γ α ξ x : ℝ) : ℝ :=
  (1 - x / γ) * (1 + x ^ 2 + α * ξ) / x

theorem preyNullcline_def (γ α ξ x : ℝ) :
    preyNullcline γ α ξ x = (1 - x / γ) * (1 + x ^ 2 + α * ξ) / x := rfl

/-- Nontrivial predator nullcline
`y = ((δ - m) * x^2 + δ * ξ - m * (1 + α * ξ)) / (ε * (1 + x^2 + α * ξ))`. -/
noncomputable def predatorNullcline (δ m ε α ξ x : ℝ) : ℝ :=
  ((δ - m) * x ^ 2 + δ * ξ - m * (1 + α * ξ)) / (ε * (1 + x ^ 2 + α * ξ))

theorem predatorNullcline_def (δ m ε α ξ x : ℝ) :
    predatorNullcline δ m ε α ξ x =
      ((δ - m) * x ^ 2 + δ * ξ - m * (1 + α * ξ)) / (ε * (1 + x ^ 2 + α * ξ)) := rfl

/-- Positivity characterization for the nontrivial prey nullcline: for `x > 0`, `γ > 0`,
`0 ≤ α, 0 ≤ ξ`, `preyNullcline γ α ξ x > 0 ↔ x < γ`. -/
theorem preyNullcline_pos_iff {γ α ξ x : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hx : 0 < x) :
    0 < preyNullcline γ α ξ x ↔ x < γ := by
  have hden : 0 < 1 + x ^ 2 + α * ξ := by nlinarith [sq_nonneg x, mul_nonneg hα hξ]
  rw [preyNullcline, div_pos_iff_of_pos_right hx, mul_pos_iff_of_pos_right hden, sub_pos,
    div_lt_one hγ]

/-- Numerator of the derivative `dy/dx` of the nontrivial prey nullcline:
`-2 * x^3 / γ + x^2 - (1 + α * ξ)`. -/
noncomputable def preyNullclineSlopeNum (γ α ξ x : ℝ) : ℝ :=
  -(2 * x ^ 3 / γ) + x ^ 2 - (1 + α * ξ)

theorem preyNullclineSlopeNum_def (γ α ξ x : ℝ) :
    preyNullclineSlopeNum γ α ξ x = -(2 * x ^ 3 / γ) + x ^ 2 - (1 + α * ξ) := rfl

/-- Discriminant `Δ = (4 / γ^2) * (1 + α * ξ) * (γ^2 - 27 * (1 + α * ξ))` governing whether the
prey nullcline is monotonically decreasing (`Δ ≤ 0`) or has a trough and crest (`Δ > 0`). -/
noncomputable def preyNullclineDisc (γ α ξ : ℝ) : ℝ :=
  4 / γ ^ 2 * (1 + α * ξ) * (γ ^ 2 - 27 * (1 + α * ξ))

theorem preyNullclineDisc_def (γ α ξ : ℝ) :
    preyNullclineDisc γ α ξ = 4 / γ ^ 2 * (1 + α * ξ) * (γ ^ 2 - 27 * (1 + α * ξ)) := rfl

theorem preyNullclineDisc_pos_iff {γ α ξ : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    0 < preyNullclineDisc γ α ξ ↔ 3 * Real.sqrt (3 * (1 + α * ξ)) < γ := by
  have hc : 0 < 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
  have hpos : 0 < 4 / γ ^ 2 * (1 + α * ξ) := by positivity
  rw [preyNullclineDisc, mul_pos_iff_of_pos_left hpos, sub_pos]
  constructor
  · intro h
    have hsq : (3 * Real.sqrt (3 * (1 + α * ξ))) ^ 2 < γ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    nlinarith [Real.sqrt_nonneg (3 * (1 + α * ξ))]
  · intro h
    have hnn : 0 ≤ 3 * Real.sqrt (3 * (1 + α * ξ)) := by positivity
    have hsq : (3 * Real.sqrt (3 * (1 + α * ξ))) ^ 2 < γ ^ 2 :=
      pow_lt_pow_left₀ h hnn (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    linarith

/-- Derivative of the nontrivial prey nullcline for `x ≠ 0`:
`HasDerivAt (preyNullcline γ α ξ) (preyNullclineSlopeNum γ α ξ x / x^2) x`. -/
theorem hasDerivAt_preyNullcline {γ α ξ x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (preyNullcline γ α ξ) (preyNullclineSlopeNum γ α ξ x / x ^ 2) x := by
  have heq : preyNullcline γ α ξ =
      fun u ↦ ((1 - u / γ) * (1 + u ^ 2 + α * ξ)) / u := rfl
  rw [heq]
  have hd_num : HasDerivAt (fun u : ℝ ↦ (1 - u / γ) * (1 + u ^ 2 + α * ξ))
      (-(1 / γ) * (1 + x ^ 2 + α * ξ) + (1 - x / γ) * (2 * x)) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u / γ) (-(1 / γ)) x := by
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / γ) (1 / γ) x := (hasDerivAt_id x).div_const γ
      simpa using (hasDerivAt_const x 1).fun_sub hdiv
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2 + α * ξ) (2 * x) x := by
      simpa using ((hasDerivAt_const x 1).fun_add (hasDerivAt_pow 2 x)).fun_add
        (hasDerivAt_const x (α * ξ))
    exact h1.fun_mul h2
  refine (hd_num.fun_div (hasDerivAt_id x) hx).congr_deriv ?_
  dsimp [preyNullclineSlopeNum]
  field_simp [hx]
  ring

/-- When `preyNullclineDisc γ α ξ ≤ 0` (i.e. `γ^2 ≤ 27 * (1 + α * ξ)`), the slope numerator
`preyNullclineSlopeNum γ α ξ x ≤ 0` for all `x ≥ 0`. -/
theorem preyNullclineSlopeNum_nonpos_of_disc_nonpos {γ α ξ x : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hΔ : preyNullclineDisc γ α ξ ≤ 0) (hx : 0 ≤ x) :
    preyNullclineSlopeNum γ α ξ x ≤ 0 := by
  have hc : 0 < 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
  have hpos : 0 < 4 / γ ^ 2 * (1 + α * ξ) := by positivity
  have hle : γ ^ 2 ≤ 27 * (1 + α * ξ) := by
    have hmul : 4 / γ ^ 2 * (1 + α * ξ) * (γ ^ 2 - 27 * (1 + α * ξ)) ≤ 0 := hΔ
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul hpos)
  have hmax : -(2 * x ^ 3 / γ) + x ^ 2 ≤ γ ^ 2 / 27 := by
    have hexp : γ ^ 2 / 27 - (-(2 * x ^ 3 / γ) + x ^ 2) =
        (6 * x + γ) * (3 * x - γ) ^ 2 / (27 * γ) := by
      field_simp [hγ.ne']
      ring
    have hnn : 0 ≤ (6 * x + γ) * (3 * x - γ) ^ 2 / (27 * γ) := by positivity
    linarith
  dsimp [preyNullclineSlopeNum]
  linarith

/-- If `preyNullclineDisc γ α ξ < 0`, `preyNullcline` is strictly antitone on `(0, ∞)`. -/
theorem preyNullcline_strictAntiOn_of_disc_neg {γ α ξ : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hΔ : preyNullclineDisc γ α ξ < 0) :
    StrictAntiOn (preyNullcline γ α ξ) (Ioi 0) := by
  have hc : 0 < 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
  have hpos : 0 < 4 / γ ^ 2 * (1 + α * ξ) := by positivity
  have hlt : γ ^ 2 < 27 * (1 + α * ξ) := by
    have hmul : 4 / γ ^ 2 * (1 + α * ξ) * (γ ^ 2 - 27 * (1 + α * ξ)) < 0 := hΔ
    exact sub_neg.mp (neg_of_mul_neg_right hmul hpos.le)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun x hx ↦ ?_
  · refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦ hx.ne'
    exact (continuousOn_const.sub (continuousOn_id.div_const γ)).mul
      ((continuousOn_const.add (continuousOn_id.pow 2)).add continuousOn_const)
  · have hx0 : 0 < x := by simpa [interior_Ioi] using hx
    rw [(hasDerivAt_preyNullcline hx0.ne').deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hx0)
    have hmax : -(2 * x ^ 3 / γ) + x ^ 2 ≤ γ ^ 2 / 27 := by
      have hexp : γ ^ 2 / 27 - (-(2 * x ^ 3 / γ) + x ^ 2) =
          (6 * x + γ) * (3 * x - γ) ^ 2 / (27 * γ) := by
        field_simp [hγ.ne']
        ring
      have hnn : 0 ≤ (6 * x + γ) * (3 * x - γ) ^ 2 / (27 * γ) := by positivity
      linarith
    dsimp [preyNullclineSlopeNum]
    linarith

/-- When `preyNullclineDisc γ α ξ > 0`, the derivative numerator is strictly positive at `x = γ / 3`
(specifically `(γ^2 - 27(1+αξ))/27 > 0`) while negative near `0⁺` and `γ`, yielding both a trough
and a crest in `(0, γ)`. -/
theorem preyNullclineSlopeNum_pos_at_third_of_disc_pos {γ α ξ : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hΔ : 0 < preyNullclineDisc γ α ξ) :
    preyNullclineSlopeNum γ α ξ 0 < 0 ∧
    0 < preyNullclineSlopeNum γ α ξ (γ / 3) ∧
    preyNullclineSlopeNum γ α ξ γ < 0 := by
  have hc : 0 < 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
  have hpos : 0 < 4 / γ ^ 2 * (1 + α * ξ) := by positivity
  have hgt : 27 * (1 + α * ξ) < γ ^ 2 := by
    have hmul : 0 < 4 / γ ^ 2 * (1 + α * ξ) * (γ ^ 2 - 27 * (1 + α * ξ)) := hΔ
    exact sub_pos.mp (pos_of_mul_pos_right hmul hpos.le)
  refine ⟨?_, ?_, ?_⟩
  · simp [preyNullclineSlopeNum]; linarith
  · dsimp [preyNullclineSlopeNum]
    have hexp : -(2 * (γ / 3) ^ 3 / γ) + (γ / 3) ^ 2 - (1 + α * ξ) =
        (γ ^ 2 - 27 * (1 + α * ξ)) / 27 := by
      field_simp [hγ.ne']
      ring
    rw [hexp]
    linarith
  · dsimp [preyNullclineSlopeNum]
    have hexp : -(2 * γ ^ 3 / γ) + γ ^ 2 - (1 + α * ξ) = -(γ ^ 2 + (1 + α * ξ)) := by
      field_simp [hγ.ne']
      ring
    rw [hexp]
    nlinarith [sq_pos_of_pos hγ]

end Nullclines

/-! ### 2. Boundary Equilibria and Interior Equilibrium Quintic (Section 4) -/

section Equilibria

/-- Trivial equilibrium `E₀ = (0, 0)`. -/
def eqZero : ℝ × ℝ := (0, 0)

theorem eqZero_def : eqZero = (0, 0) := rfl

@[simp, grind =] theorem eqZero_fst : eqZero.1 = 0 := rfl
@[simp, grind =] theorem eqZero_snd : eqZero.2 = 0 := rfl

/-- Predator-free axial equilibrium `E₁ = (γ, 0)`. -/
def eqOne (γ : ℝ) : ℝ × ℝ := (γ, 0)

theorem eqOne_def (γ : ℝ) : eqOne γ = (γ, 0) := rfl

@[simp, grind =] theorem eqOne_fst (γ : ℝ) : (eqOne γ).1 = γ := rfl
@[simp, grind =] theorem eqOne_snd (γ : ℝ) : (eqOne γ).2 = 0 := rfl

/-- Prey-free axial equilibrium `E₂ = (0, (δ * ξ - m * (1 + α * ξ)) / (ε * (1 + α * ξ)))`. -/
noncomputable def eqTwo (δ m ε α ξ : ℝ) : ℝ × ℝ :=
  (0, (δ * ξ - m * (1 + α * ξ)) / (ε * (1 + α * ξ)))

theorem eqTwo_def (δ m ε α ξ : ℝ) :
    eqTwo δ m ε α ξ = (0, (δ * ξ - m * (1 + α * ξ)) / (ε * (1 + α * ξ))) := rfl

@[simp, grind =] theorem eqTwo_fst (δ m ε α ξ : ℝ) : (eqTwo δ m ε α ξ).1 = 0 := rfl

@[simp, grind =] theorem eqTwo_snd (δ m ε α ξ : ℝ) :
    (eqTwo δ m ε α ξ).2 = (δ * ξ - m * (1 + α * ξ)) / (ε * (1 + α * ξ)) := rfl

/-- `E₀` is always an equilibrium of `rescaledField`. -/
@[simp]
theorem rescaledField_eqZero (γ δ m ε α ξ : ℝ) :
    rescaledField γ δ m ε α ξ eqZero = 0 := by
  rw [eqZero_def, rescaledField_apply]
  simp

/-- `E₁ = (γ, 0)` is an equilibrium whenever `γ ≠ 0`. -/
theorem rescaledField_eqOne {γ : ℝ} (hγ : γ ≠ 0) (δ m ε α ξ : ℝ) :
    rescaledField γ δ m ε α ξ (eqOne γ) = 0 := by
  rw [eqOne_def, rescaledField_apply, rescaledFst_def]
  simp [div_self hγ]

/-- `E₂` is an equilibrium whenever `ε ≠ 0` and `1 + α * ξ ≠ 0`. -/
theorem rescaledField_eqTwo {δ m ε α ξ : ℝ} (hε : ε ≠ 0) (hden : 1 + α * ξ ≠ 0) (γ : ℝ) :
    rescaledField γ δ m ε α ξ (eqTwo δ m ε α ξ) = 0 := by
  rw [rescaledField_apply, eqTwo]
  ext
  · simp
  · rw [rescaledSnd_def, Prod.snd_zero, zero_pow two_ne_zero, zero_add, add_zero]
    have hεd : ε * (1 + α * ξ) ≠ 0 := mul_ne_zero hε hden
    field_simp [hden, hεd]
    ring

/-- Second coordinate of `E₂` is strictly positive iff `δ * ξ - m * (1 + α * ξ) > 0`
(under `0 < ε`, `0 ≤ α`, `0 ≤ ξ`). -/
theorem eqTwo_snd_pos_iff {δ m ε α ξ : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    0 < (eqTwo δ m ε α ξ).2 ↔ 0 < δ * ξ - m * (1 + α * ξ) := by
  have hden : 0 < ε * (1 + α * ξ) := mul_pos hε (by nlinarith [mul_nonneg hα hξ])
  simp [eqTwo, div_pos_iff_of_pos_right hden]

/-- Nonnegative `x`-intercept of the nontrivial predator nullcline when
`δ * ξ - m * (1 + α * ξ) ≤ 0` and `m < δ`:
`predatorNullcline δ m ε α ξ x = 0 ↔ x = √((m * (1 + α * ξ) - δ * ξ) / (δ - m))`. -/
theorem predatorNullcline_eq_zero_iff {δ m ε α ξ x : ℝ}
    (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hδm : m < δ)
    (hnonpos : δ * ξ - m * (1 + α * ξ) ≤ 0) (hx : 0 ≤ x) :
    predatorNullcline δ m ε α ξ x = 0 ↔
      x = Real.sqrt ((m * (1 + α * ξ) - δ * ξ) / (δ - m)) := by
  have hden : 0 < ε * (1 + x ^ 2 + α * ξ) :=
    mul_pos hε (by nlinarith [sq_nonneg x, mul_nonneg hα hξ])
  have hdm : 0 < δ - m := sub_pos.mpr hδm
  have hrad : 0 ≤ (m * (1 + α * ξ) - δ * ξ) / (δ - m) :=
    div_nonneg (by linarith) hdm.le
  rw [predatorNullcline, div_eq_zero_iff, or_iff_left hden.ne']
  constructor
  · intro h
    have hsq : x ^ 2 = (m * (1 + α * ξ) - δ * ξ) / (δ - m) := by
      rw [eq_div_iff hdm.ne']; linarith
    rw [← hsq, Real.sqrt_sq hx]
  · intro h
    have hsq : x ^ 2 = (m * (1 + α * ξ) - δ * ξ) / (δ - m) := by
      rw [h, Real.sq_sqrt hrad]
    have hmul : x ^ 2 * (δ - m) = m * (1 + α * ξ) - δ * ξ := (eq_div_iff hdm.ne').mp hsq
    linarith

/-- Degree-5 polynomial (`\eqref{3iscdxstar}`) whose positive roots `x^* < γ` determine the
interior equilibria `E^* = (x^*, y^*)`:
`P(x) = (ε/γ) x^5 - ε x^4 + (δ - m + 2ε(1+αξ)/γ) x^3 - 2ε(1+αξ) x^2`
`+ ((ε/γ)(1+αξ)^2 + δξ - m(1+αξ)) x - ε(1+αξ)^2`. -/
noncomputable def interiorPoly (γ δ m ε α ξ : ℝ) : ℝ[X] :=
  C (ε / γ) * X ^ 5 - C ε * X ^ 4 +
    C (δ - m + 2 * ε / γ * (1 + α * ξ)) * X ^ 3 -
    C (2 * ε * (1 + α * ξ)) * X ^ 2 +
    C (ε / γ * (1 + α * ξ) ^ 2 + δ * ξ - m * (1 + α * ξ)) * X -
    C (ε * (1 + α * ξ) ^ 2)

theorem interiorPoly_eval (γ δ m ε α ξ x : ℝ) :
    (interiorPoly γ δ m ε α ξ).eval x =
      (ε / γ) * x ^ 5 - ε * x ^ 4 +
      (δ - m + 2 * ε / γ * (1 + α * ξ)) * x ^ 3 -
      2 * ε * (1 + α * ξ) * x ^ 2 +
      (ε / γ * (1 + α * ξ) ^ 2 + δ * ξ - m * (1 + α * ξ)) * x -
      ε * (1 + α * ξ) ^ 2 := by
  simp only [interiorPoly, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]

/-- Factorization of `interiorPoly` as
`((δ - m) * x^2 + δ * ξ - m * (1 + α * ξ)) * x - ε * (1 - x / γ) * (1 + x^2 + α * ξ)^2`. -/
theorem interiorPoly_eval_eq_nullcline_diff (γ δ m ε α ξ x : ℝ) :
    (interiorPoly γ δ m ε α ξ).eval x =
      ((δ - m) * x ^ 2 + δ * ξ - m * (1 + α * ξ)) * x -
        ε * (1 - x / γ) * (1 + x ^ 2 + α * ξ) ^ 2 := by
  rw [interiorPoly_eval]
  ring

/-- `interiorPoly` is nonzero whenever `ε ≠ 0` and `0 ≤ α, 0 ≤ ξ` (since its constant term
`-ε * (1 + α * ξ)^2 ≠ 0`). -/
theorem interiorPoly_ne_zero {γ δ m ε α ξ : ℝ} (hε : ε ≠ 0) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    interiorPoly γ δ m ε α ξ ≠ 0 := by
  intro h0
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0
  simp only [interiorPoly_eval, eval_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, add_zero, zero_sub] at hev
  have h1 : 1 + α * ξ ≠ 0 := by nlinarith [mul_nonneg hα hξ]
  exact mul_ne_zero hε (pow_ne_zero 2 h1) (neg_eq_zero.mp hev)

/-- Degree bound `natDegree (interiorPoly γ δ m ε α ξ) ≤ 5`. -/
theorem interiorPoly_natDegree_le (γ δ m ε α ξ : ℝ) :
    (interiorPoly γ δ m ε α ξ).natDegree ≤ 5 := by
  unfold interiorPoly
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
        ((natDegree_C_mul_le _ _).trans (by simp))))
      ((natDegree_C_mul_le _ _).trans (by simp))))
    ((natDegree_C_mul_le _ _).trans (by simp))))
    ((natDegree_C_mul_le _ _).trans (by simp)))) (natDegree_C _ |>.le.trans (by norm_num)))

/-- Exact algebraic characterization of interior equilibria `(x, y) ∈ posQuad`:
`rescaledField γ δ m ε α ξ (x, y) = 0` iff `y = preyNullcline γ α ξ x`,
`y = predatorNullcline δ m ε α ξ x`, and `(interiorPoly γ δ m ε α ξ).eval x = 0`. -/
theorem interiorEquilibrium_iff {γ δ m ε α ξ x y : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hx : 0 < x) (hy : 0 < y) :
    rescaledField γ δ m ε α ξ (x, y) = 0 ↔
      y = preyNullcline γ α ξ x ∧
      y = predatorNullcline δ m ε α ξ x ∧
      (interiorPoly γ δ m ε α ξ).eval x = 0 := by
  have hden : 0 < 1 + x ^ 2 + α * ξ := by nlinarith [sq_nonneg x, mul_nonneg hα hξ]
  have h1 : rescaledFst γ α ξ x y = 0 ↔ y = preyNullcline γ α ξ x := by
    rw [rescaledFst_def, preyNullcline_def]
    constructor
    · intro h
      have h' : x * (1 - x / γ) = x ^ 2 * y / (1 + x ^ 2 + α * ξ) := sub_eq_zero.mp h
      rw [eq_div_iff hden.ne'] at h'
      have hmul : x * ((1 - x / γ) * (1 + x ^ 2 + α * ξ) - x * y) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hx0 | hlin
      · exact absurd hx0 hx.ne'
      · rw [eq_div_iff hx.ne']; linarith
    · intro h
      rw [h]
      field_simp [hx.ne', hden.ne']
      ring
  have h2 : rescaledSnd δ m ε α ξ x y = 0 ↔ y = predatorNullcline δ m ε α ξ x := by
    rw [rescaledSnd_def, predatorNullcline_def]
    have hεd : 0 < ε * (1 + x ^ 2 + α * ξ) := mul_pos hε hden
    constructor
    · intro h
      have h' : δ * (x ^ 2 + ξ) * y / (1 + x ^ 2 + α * ξ) - m * y - ε * y ^ 2 = 0 := h
      rw [eq_div_iff hεd.ne']
      have hmul : y * (ε * (1 + x ^ 2 + α * ξ) * y -
          ((δ - m) * x ^ 2 + δ * ξ - m * (1 + α * ξ))) = 0 := by
        field_simp [hden.ne'] at h'
        linarith
      rcases mul_eq_zero.mp hmul with hy0 | hlin
      · exact absurd hy0 hy.ne'
      · linarith
    · intro h
      rw [h]
      field_simp [hε.ne', hden.ne']
      ring
  have h3 : y = preyNullcline γ α ξ x → y = predatorNullcline δ m ε α ξ x →
      (interiorPoly γ δ m ε α ξ).eval x = 0 := by
    intro hpy hpr
    have heq : preyNullcline γ α ξ x = predatorNullcline δ m ε α ξ x := hpy.symm.trans hpr
    simp only [preyNullcline, predatorNullcline] at heq
    have hεd : ε * (1 + x ^ 2 + α * ξ) ≠ 0 := (mul_pos hε hden).ne'
    rw [div_eq_div_iff hx.ne' hεd] at heq
    rw [interiorPoly_eval_eq_nullcline_diff]
    linarith
  have hiff : rescaledField γ δ m ε α ξ (x, y) = 0 ↔
      y = preyNullcline γ α ξ x ∧ y = predatorNullcline δ m ε α ξ x := by
    rw [rescaledField_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, h1, h2]
  exact ⟨fun h ↦ let ⟨ha, hb⟩ := hiff.mp h; ⟨ha, hb, h3 ha hb⟩,
    fun ⟨ha, hb, _⟩ ↦ hiff.mpr ⟨ha, hb⟩⟩

/-- Every interior equilibrium `(x, y) ∈ posQuad` satisfies `x < γ` (`\eqref{3iscdcond1}`). -/
theorem interiorEquilibrium_fst_lt_gamma {γ δ m ε α ξ x y : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hx : 0 < x) (hy : 0 < y)
    (heq : rescaledField γ δ m ε α ξ (x, y) = 0) :
    x < γ := by
  obtain ⟨hpy, -, -⟩ := (interiorEquilibrium_iff hγ hε hα hξ hx hy).mp heq
  exact (preyNullcline_pos_iff hγ hα hξ hx).mp (hpy ▸ hy)

/-- The set of interior equilibria in `posQuad` is finite of cardinality at most `5`. -/
theorem interiorEquilibrium_ncard_le_five {γ δ m ε α ξ : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    let S : Set (ℝ × ℝ) := {p ∈ posQuad | rescaledField γ δ m ε α ξ p = 0}
    S.Finite ∧ S.ncard ≤ 5 := by
  intro S
  let P := interiorPoly γ δ m ε α ξ
  have hP0 : P ≠ 0 := interiorPoly_ne_zero hε.ne' hα hξ
  let g : ℝ → ℝ × ℝ := fun x ↦ (x, preyNullcline γ α ξ x)
  have hsub : S ⊆ g '' (P.roots.toFinset : Set ℝ) := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, heq⟩
    obtain ⟨hpy, -, hroot⟩ := (interiorEquilibrium_iff hγ hε hα hξ hx hy).mp heq
    refine ⟨x, ?_, Prod.ext rfl hpy.symm⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0]
    exact hroot
  have hfin_im : (g '' (P.roots.toFinset : Set ℝ)).Finite :=
    (P.roots.toFinset.finite_toSet).image g
  have hfin : S.Finite := hfin_im.subset hsub
  have hcard : S.ncard ≤ 5 := by
    calc S.ncard ≤ (g '' (P.roots.toFinset : Set ℝ)).ncard := ncard_le_ncard hsub hfin_im
      _ ≤ (P.roots.toFinset : Set ℝ).ncard := ncard_image_le (P.roots.toFinset.finite_toSet)
      _ = P.roots.toFinset.card := ncard_coe_finset _
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
      _ ≤ 5 := interiorPoly_natDegree_le γ δ m ε α ξ
  exact ⟨hfin, hcard⟩

/-- **Existence of an interior equilibrium (Lemma `\ref{3iscdintcond}` part 1)**:
Under `0 < γ, ε`, `0 ≤ α, ξ`, if `δ * ξ - m * (1 + α * ξ) > -γ^2 * (δ - m)`,
there exists `(x^*, y^*) ∈ posQuad` with `0 < x^* < γ`, `0 < y^*`,
`rescaledField γ δ m ε α ξ (x^*, y^*) = 0`, `y^* = predatorNullcline δ m ε α ξ x^*`,
`y^* = preyNullcline γ α ξ x^*`, and `(interiorPoly γ δ m ε α ξ).eval x^* = 0`. -/
theorem exists_interiorEquilibrium {γ δ m ε α ξ : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hcond : -(γ ^ 2 * (δ - m)) < δ * ξ - m * (1 + α * ξ)) :
    ∃ xstar ystar : ℝ,
      0 < xstar ∧ xstar < γ ∧ 0 < ystar ∧
      ystar = predatorNullcline δ m ε α ξ xstar ∧
      ystar = preyNullcline γ α ξ xstar ∧
      (interiorPoly γ δ m ε α ξ).eval xstar = 0 ∧
      rescaledField γ δ m ε α ξ (xstar, ystar) = 0 := by
  let F : ℝ → ℝ := fun x ↦ (interiorPoly γ δ m ε α ξ).eval x
  have hF_cont : ContinuousOn F (Icc 0 γ) := by
    have heq : F = fun x ↦ ((δ - m) * x ^ 2 + δ * ξ - m * (1 + α * ξ)) * x -
        ε * (1 - x / γ) * (1 + x ^ 2 + α * ξ) ^ 2 :=
      funext (interiorPoly_eval_eq_nullcline_diff γ δ m ε α ξ)
    rw [heq]
    fun_prop
  have hF0 : F 0 < 0 := by
    dsimp [F]
    rw [interiorPoly_eval_eq_nullcline_diff]
    have hc : 0 < 1 + α * ξ := by nlinarith [mul_nonneg hα hξ]
    have hval : ((δ - m) * (0 : ℝ) ^ 2 + δ * ξ - m * (1 + α * ξ)) * 0 -
        ε * (1 - 0 / γ) * (1 + 0 ^ 2 + α * ξ) ^ 2 = -ε * (1 + α * ξ) ^ 2 := by ring
    rw [hval]
    nlinarith [sq_pos_of_pos hc]
  have hFγ : 0 < F γ := by
    dsimp [F]
    rw [interiorPoly_eval_eq_nullcline_diff]
    simp only [div_self hγ.ne', sub_self, mul_zero, zero_mul, sub_zero]
    exact mul_pos (by nlinarith) hγ
  obtain ⟨xstar, hx_Icc, hx_root⟩ :=
    intermediate_value_Icc hγ.le hF_cont ⟨hF0.le, hFγ.le⟩
  have hx_pos : 0 < xstar := lt_of_le_of_ne hx_Icc.1 fun h ↦ by
    rw [← h] at hx_root
    linarith [hF0]
  have hx_lt : xstar < γ := lt_of_le_of_ne hx_Icc.2 fun h ↦ by
    rw [h] at hx_root
    linarith [hFγ]
  let ystar := preyNullcline γ α ξ xstar
  have hy_pos : 0 < ystar := (preyNullcline_pos_iff hγ hα hξ hx_pos).mpr hx_lt
  have hden : 0 < 1 + xstar ^ 2 + α * ξ := by nlinarith [sq_nonneg xstar, mul_nonneg hα hξ]
  have hpred : ystar = predatorNullcline δ m ε α ξ xstar := by
    dsimp [ystar, preyNullcline, predatorNullcline]
    have hdiff := hx_root
    dsimp [F] at hdiff
    rw [interiorPoly_eval_eq_nullcline_diff] at hdiff
    have heq' : ((δ - m) * xstar ^ 2 + δ * ξ - m * (1 + α * ξ)) * xstar =
        ε * (1 - xstar / γ) * (1 + xstar ^ 2 + α * ξ) ^ 2 := sub_eq_zero.mp hdiff
    have hmul : ((δ - m) * xstar ^ 2 + δ * ξ - m * (1 + α * ξ)) * xstar * γ =
        ε * (γ - xstar) * (1 + xstar ^ 2 + α * ξ) ^ 2 := by
      have h1 := congrArg (· * γ) heq'
      have hdiv : (1 - xstar / γ) * γ = γ - xstar := by field_simp [hγ.ne']
      rw [show ε * (1 - xstar / γ) * (1 + xstar ^ 2 + α * ξ) ^ 2 * γ =
          ε * ((1 - xstar / γ) * γ) * (1 + xstar ^ 2 + α * ξ) ^ 2 by ring, hdiv] at h1
      exact h1
    field_simp [hx_pos.ne', hε.ne', hden.ne', hγ.ne']
    linarith
  have heq : rescaledField γ δ m ε α ξ (xstar, ystar) = 0 :=
    (interiorEquilibrium_iff hγ hε hα hξ hx_pos hy_pos).mpr ⟨rfl, hpred, hx_root⟩
  exact ⟨xstar, ystar, hx_pos, hx_lt, hy_pos, hpred, rfl, hx_root, heq⟩

/-- **Repaired sharp lower bound for Lemma `\ref{3iscdintcond}` (`α ≥ 1` case)**:
Every interior equilibrium `(x^*, y^*) ∈ posQuad` with `0 < γ, δ, ε`, `m < δ`, `1 ≤ α`, `0 ≤ ξ`
satisfies `ε / (δ - m + ε / γ) < x^* < γ`. -/
theorem interiorEquilibrium_fst_gt_of_one_le_alpha {γ δ m ε α ξ x y : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hα : 1 ≤ α) (hξ : 0 ≤ ξ) (hδm : m < δ)
    (hx : 0 < x) (hy : 0 < y) (heq : rescaledField γ δ m ε α ξ (x, y) = 0) :
    ε / (δ - m + ε / γ) < x ∧ x < γ := by
  obtain ⟨hpy, hpr, -⟩ := (interiorEquilibrium_iff hγ hε (by linarith) hξ hx hy).mp heq
  have hx_lt : x < γ := (preyNullcline_pos_iff hγ (by linarith) hξ hx).mp (hpy ▸ hy)
  have hden : 0 < 1 + x ^ 2 + α * ξ := by nlinarith [sq_nonneg x, hξ]
  have hy_upper : y ≤ (δ - m) / ε := by
    rw [hpr, predatorNullcline, div_le_div_iff₀ (mul_pos hε hden) hε]
    have hdm : 0 < δ - m := sub_pos.mpr hδm
    have hle : (δ - m) * x ^ 2 + δ * ξ - m * (1 + α * ξ) ≤ (δ - m) * (1 + x ^ 2 + α * ξ) := by
      have hdiff : (δ - m) * (1 + x ^ 2 + α * ξ) -
          ((δ - m) * x ^ 2 + δ * ξ - m * (1 + α * ξ)) = δ * (1 + (α - 1) * ξ) := by ring
      have hpos : 0 < δ * (1 + (α - 1) * ξ) :=
        mul_pos hδ (by nlinarith [mul_nonneg (sub_nonneg.mpr hα) hξ])
      linarith
    nlinarith
  have hy_lower : (1 - x / γ) / x < y := by
    rw [hpy, preyNullcline]
    have hgt1 : 1 < 1 + x ^ 2 + α * ξ := by nlinarith [sq_pos_of_pos hx, hξ]
    have hnum_pos : 0 < 1 - x / γ := sub_pos.mpr ((div_lt_one hγ).mpr hx_lt)
    exact div_lt_div_of_pos_right (lt_mul_of_one_lt_right hnum_pos hgt1) hx
  have hcomb : (1 - x / γ) / x < (δ - m) / ε := hy_lower.trans_le hy_upper
  have hden_pos : 0 < δ - m + ε / γ := by linarith [div_pos hε hγ]
  rw [div_lt_div_iff₀ hx hε] at hcomb
  refine ⟨(div_lt_iff₀ hden_pos).mpr ?_, hx_lt⟩
  nlinarith [div_mul_cancel₀ ε hγ.ne', show (1 - x / γ) * ε = ε - x * (ε / γ) by ring]

/-- **General repaired lower bound for Lemma `\ref{3iscdintcond}` (`0 < α`)**:
When `0 < α`, `(x^2 + ξ) / (1 + x^2 + α * ξ) ≤ max 1 α⁻¹`, so
`ε / (δ * max 1 α⁻¹ - m + ε / γ) < x^* < γ`. -/
theorem interiorEquilibrium_fst_gt_general {γ δ m ε α ξ x y : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hα : 0 < α) (hξ : 0 ≤ ξ) (hδm : m < δ)
    (hx : 0 < x) (hy : 0 < y) (heq : rescaledField γ δ m ε α ξ (x, y) = 0) :
    ε / (δ * max 1 α⁻¹ - m + ε / γ) < x ∧ x < γ := by
  obtain ⟨hpy, -, -⟩ := (interiorEquilibrium_iff hγ hε hα.le hξ hx hy).mp heq
  have hx_lt : x < γ := (preyNullcline_pos_iff hγ hα.le hξ hx).mp (hpy ▸ hy)
  have hden : 0 < 1 + x ^ 2 + α * ξ := by nlinarith [sq_nonneg x, mul_nonneg hα.le hξ]
  have hratio : (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) ≤ max 1 α⁻¹ := by
    rw [div_le_iff₀ hden]
    have h1 : 1 ≤ max 1 α⁻¹ := le_max_left _ _
    have h2 : α⁻¹ ≤ max 1 α⁻¹ := le_max_right _ _
    have hx_le : x ^ 2 ≤ max 1 α⁻¹ * (1 + x ^ 2) := by
      nlinarith [sq_nonneg x]
    have hxi_le : ξ ≤ max 1 α⁻¹ * (α * ξ) := by
      calc ξ = α⁻¹ * (α * ξ) := by field_simp [hα.ne']
        _ ≤ max 1 α⁻¹ * (α * ξ) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hα.le hξ)
    nlinarith
  have hy_upper : y ≤ (δ * max 1 α⁻¹ - m) / ε := by
    have hsnd : δ * (x ^ 2 + ξ) * y / (1 + x ^ 2 + α * ξ) - m * y - ε * y ^ 2 = 0 := by
      simpa [rescaledField_apply, rescaledSnd_def] using congrArg Prod.snd heq
    have hy_eq : ε * y = δ * ((x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ)) - m := by
      have hmul : y * (ε * y - (δ * ((x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ)) - m)) = 0 := by
        field_simp [hden.ne'] at hsnd ⊢
        linarith
      rcases mul_eq_zero.mp hmul with hy0 | hlin
      · exact absurd hy0 hy.ne'
      · linarith
    rw [le_div_iff₀' hε, hy_eq]
    nlinarith
  have hy_lower : (1 - x / γ) / x < y := by
    rw [hpy, preyNullcline]
    have hgt1 : 1 < 1 + x ^ 2 + α * ξ := by nlinarith [sq_pos_of_pos hx, mul_nonneg hα.le hξ]
    have hnum_pos : 0 < 1 - x / γ := sub_pos.mpr ((div_lt_one hγ).mpr hx_lt)
    exact div_lt_div_of_pos_right (lt_mul_of_one_lt_right hnum_pos hgt1) hx
  have hcomb : (1 - x / γ) / x < (δ * max 1 α⁻¹ - m) / ε := hy_lower.trans_le hy_upper
  have hden_pos : 0 < δ * max 1 α⁻¹ - m + ε / γ := by
    have h1 : δ ≤ δ * max 1 α⁻¹ := le_mul_of_one_le_right hδ.le (le_max_left _ _)
    linarith [div_pos hε hγ]
  rw [div_lt_div_iff₀ hx hε] at hcomb
  refine ⟨(div_lt_iff₀ hden_pos).mpr ?_, hx_lt⟩
  nlinarith [div_mul_cancel₀ ε hγ.ne', show (1 - x / γ) * ε = ε - x * (ε / γ) by ring]

/-- **Repaired lower bound for Lemma `\ref{3iscdintcond}` at `α = 0`**:
when `0 < γ, δ, ε`, `0 ≤ ξ`, `m < δ`, and `α = 0`, `(x ^ 2 + ξ) / (1 + x ^ 2) ≤ 1 + ξ`, so every
interior equilibrium `(x, y) ∈ posQuad` satisfies `ε / (δ * (1 + ξ) - m + ε / γ) < x < γ`. -/
theorem interiorEquilibrium_fst_gt_of_alpha_zero {γ δ m ε ξ x y : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hξ : 0 ≤ ξ) (hδm : m < δ)
    (hx : 0 < x) (hy : 0 < y) (heq : rescaledField γ δ m ε 0 ξ (x, y) = 0) :
    ε / (δ * (1 + ξ) - m + ε / γ) < x ∧ x < γ := by
  obtain ⟨hpy, -, -⟩ := (interiorEquilibrium_iff hγ hε le_rfl hξ hx hy).mp heq
  have hx_lt : x < γ := (preyNullcline_pos_iff hγ le_rfl hξ hx).mp (hpy ▸ hy)
  have hden : 0 < 1 + x ^ 2 := by positivity
  have hratio : (x ^ 2 + ξ) / (1 + x ^ 2) ≤ 1 + ξ := by
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg x, hξ]
  have hy_upper : y ≤ (δ * (1 + ξ) - m) / ε := by
    have hsnd : δ * (x ^ 2 + ξ) * y / (1 + x ^ 2 + 0 * ξ) - m * y - ε * y ^ 2 = 0 := by
      simpa [rescaledField_apply, rescaledSnd_def] using congrArg Prod.snd heq
    have hsnd' : δ * (x ^ 2 + ξ) * y / (1 + x ^ 2) - m * y - ε * y ^ 2 = 0 := by
      simpa only [zero_mul, add_zero] using hsnd
    have hy_eq : ε * y = δ * ((x ^ 2 + ξ) / (1 + x ^ 2)) - m := by
      have hmul : y * (ε * y - (δ * ((x ^ 2 + ξ) / (1 + x ^ 2)) - m)) = 0 := by
        field_simp [hden.ne'] at hsnd' ⊢
        linarith
      rcases mul_eq_zero.mp hmul with hy0 | hlin
      · exact absurd hy0 hy.ne'
      · linarith
    rw [le_div_iff₀' hε, hy_eq]
    nlinarith
  have hy_lower : (1 - x / γ) / x < y := by
    rw [hpy, preyNullcline]
    have hgt1 : 1 < 1 + x ^ 2 + 0 * ξ := by nlinarith [sq_pos_of_pos hx]
    have hnum_pos : 0 < 1 - x / γ := sub_pos.mpr ((div_lt_one hγ).mpr hx_lt)
    exact div_lt_div_of_pos_right (lt_mul_of_one_lt_right hnum_pos hgt1) hx
  have hcomb : (1 - x / γ) / x < (δ * (1 + ξ) - m) / ε := hy_lower.trans_le hy_upper
  have hden_pos : 0 < δ * (1 + ξ) - m + ε / γ := by
    have h1 : δ ≤ δ * (1 + ξ) := le_mul_of_one_le_right hδ.le (by linarith)
    linarith [div_pos hε hγ]
  rw [div_lt_div_iff₀ hx hε] at hcomb
  refine ⟨(div_lt_iff₀ hden_pos).mpr ?_, hx_lt⟩
  nlinarith [div_mul_cancel₀ ε hγ.ne', show (1 - x / γ) * ε = ε - x * (ε / γ) by ring]

/-- **Packaged repaired Lemma `\ref{3iscdintcond}`**: for all `0 < γ, δ, ε`, `m < δ`, `0 ≤ α, ξ`,
and `-(γ ^ 2 * (δ - m)) < δ * ξ - m * (1 + α * ξ)`, there exists an interior equilibrium
`(xstar, ystar) ∈ posQuad` with `xstar < γ`, `(interiorPoly γ δ m ε α ξ).eval xstar = 0`,
`rescaledField γ δ m ε α ξ (xstar, ystar) = 0`, the uniform repaired lower bound
`ε / (δ * (if α = 0 then 1 + ξ else max 1 α⁻¹) - m + ε / γ) < xstar`, and the sharp bound
`ε / (δ - m + ε / γ) < xstar` whenever `1 ≤ α`. -/
theorem lemma_3iscdintcond_repaired {γ δ m ε α ξ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hδm : m < δ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hcond : -(γ ^ 2 * (δ - m)) < δ * ξ - m * (1 + α * ξ)) :
    ∃ xstar ystar : ℝ,
      (xstar, ystar) ∈ posQuad ∧
      xstar < γ ∧
      (interiorPoly γ δ m ε α ξ).eval xstar = 0 ∧
      rescaledField γ δ m ε α ξ (xstar, ystar) = 0 ∧
      ε / (δ * (if α = 0 then 1 + ξ else max 1 α⁻¹) - m + ε / γ) < xstar ∧
      (1 ≤ α → ε / (δ - m + ε / γ) < xstar) := by
  obtain ⟨xstar, ystar, hx_pos, hx_lt, hy_pos, -, -, hx_root, heq⟩ :=
    exists_interiorEquilibrium hγ hε hα hξ hcond
  refine ⟨xstar, ystar, ⟨hx_pos, hy_pos⟩, hx_lt, hx_root, heq, ?_, ?_⟩
  · rcases eq_or_lt_of_le hα with rfl | hα_pos
    · rw [ite_eq_left rfl]
      exact (interiorEquilibrium_fst_gt_of_alpha_zero hγ hδ hε hξ hδm hx_pos hy_pos heq).1
    · rw [ite_eq_right hα_pos.ne']
      exact (interiorEquilibrium_fst_gt_general hγ hδ hε hα_pos hξ hδm hx_pos hy_pos heq).1
  · exact fun hα1 ↦
      (interiorEquilibrium_fst_gt_of_one_le_alpha hγ hδ hε hα1 hξ hδm hx_pos hy_pos heq).1

end Equilibria

end Papers.arxiv_2504_18035

end
