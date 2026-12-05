/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Boubacar Bangoura, Saverio
   Bolognani, Nicolas Lanzetti, Florian Dörfler, "Hedging against Black Swans in Day-Ahead
   Energy Markets", arXiv:2510.14328 (v1), https://arxiv.org/abs/2510.14328, DOI:
   https://doi.org/10.1016/j.epsr.2026.113788. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.WassersteinDRO.Basic
public import PaperLib.Optimization.WassersteinDRO.DualNorm
public import PaperLib.Optimization.WassersteinDRO.Duality
public import PaperLib.Optimization.WassersteinDRO.Polyhedral

/-!
# Market Outcomes, Profit Function, and 6D Linear Lifting

Core domain definitions for the day-ahead energy market nomination problem (`arXiv:2510.14328v1`,
Sections 2 and 4.4) inside `namespace Papers.arxiv_2510_14328`:

1. **Market outcome carrier**: `MarketOutcome` storing realized wind generation `g`, day-ahead spot
   price `s`, down-regulation price `rMinus`, and up-regulation price `rPlus`, together with
   bundled equivalences `marketOutcomeEquivFin4` to `Fin 4 → ℝ` and `marketOutcomeEquivLp` to
   `PiLp p (fun _ : Fin 4 ↦ ℝ)`.
2. **Hourly day-ahead profit**: `dayAheadProfit` encoding
   `\pi(n, (g, s, r^-, r^+)) = n s + (g - n)_+ r^- - (n - g)_+ r^+`, and ensemble forecast mean
   `meanForecast`.
3. **Six-dimensional convexification lifting**: `marketLiftVec`
   `\Phi(g, s, r^-, r^+) = (g, s, r^-, r^+, g r^-, g r^+)`, affine loss vectors
   `nominationLossVec₁ n = (0, -n, 0, n, 0, -1)` and `nominationLossVec₂ n = (0, -n, n, 0, -1, 0)`,
   loss envelope `liftedLoss`, and lifted piecewise-linear profit `liftedProfit`.

## Main declarations

- `Papers.arxiv_2510_14328.MarketOutcome`, `Papers.arxiv_2510_14328.marketOutcomeEquivFin4`,
  `Papers.arxiv_2510_14328.marketOutcomeEquivLp`.
- `Papers.arxiv_2510_14328.dayAheadProfit`, `Papers.arxiv_2510_14328.meanForecast`.
- `Papers.arxiv_2510_14328.marketLiftVec`, `Papers.arxiv_2510_14328.marketLiftLp`,
  `Papers.arxiv_2510_14328.nominationLossVec₁`,
  `Papers.arxiv_2510_14328.nominationLossVec₁_def`,
  `Papers.arxiv_2510_14328.nominationLossVec₂`,
  `Papers.arxiv_2510_14328.nominationLossVec₂_def`,
  `Papers.arxiv_2510_14328.nominationLossFamily`,
  `Papers.arxiv_2510_14328.nominationLossFamily_def`,
  `Papers.arxiv_2510_14328.liftedLoss`, `Papers.arxiv_2510_14328.liftedProfit`.

## Source correspondence

Source: `arXiv:2510.14328v1` (*Hedging against Black Swans in Day-Ahead Energy Markets*):

- `\label{eq:profit}` (`main.tex:120`): `dayAheadProfit`.
- Mean-forecast policy (`main.tex:140`): `meanForecast`.
- 6D lifted uncertainty vector (`main.tex:331, 336`): `marketLiftVec`, `marketLiftLp`.
- Piecewise-linear lifted profit (`main.tex:362-365`): `nominationLossVec₁`, `nominationLossVec₂`,
  `liftedLoss`, `liftedProfit`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_14328

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Market outcome carrier and coordinate equivalences -/

/-- A single-hour day-ahead electricity market outcome `(g, s, r^-, r^+)` consisting of realized
generation `g`, day-ahead spot price `s`, down-regulation price `rMinus`, and up-regulation price
`rPlus`. -/
@[ext]
structure MarketOutcome where
  /-- Realized wind generation `g`. -/
  g : ℝ
  /-- Day-ahead spot (market clearing) price `s`. -/
  s : ℝ
  /-- Ex-post down-regulation imbalance price `r^-`. -/
  rMinus : ℝ
  /-- Ex-post up-regulation imbalance price `r^+`. -/
  rPlus : ℝ

/-- Embed `MarketOutcome` into `Fin 4 → ℝ` via `![x.g, x.s, x.rMinus, x.rPlus]`. -/
def MarketOutcome.toFin4 (x : MarketOutcome) : Fin 4 → ℝ :=
  ![x.g, x.s, x.rMinus, x.rPlus]

/-- Definitional unfolding of `MarketOutcome.toFin4`. -/
theorem MarketOutcome.toFin4_def (x : MarketOutcome) :
    x.toFin4 = ![x.g, x.s, x.rMinus, x.rPlus] :=
  rfl

@[simp, grind =] theorem MarketOutcome.toFin4_zero (x : MarketOutcome) : x.toFin4 0 = x.g := rfl
@[simp, grind =] theorem MarketOutcome.toFin4_one (x : MarketOutcome) : x.toFin4 1 = x.s := rfl
@[simp, grind =] theorem MarketOutcome.toFin4_two (x : MarketOutcome) : x.toFin4 2 = x.rMinus := rfl
@[simp, grind =] theorem MarketOutcome.toFin4_three (x : MarketOutcome) : x.toFin4 3 = x.rPlus :=
  rfl

/-- Construct a `MarketOutcome` from a 4-vector `v : Fin 4 → ℝ`. -/
def MarketOutcome.ofFin4 (v : Fin 4 → ℝ) : MarketOutcome :=
  ⟨v 0, v 1, v 2, v 3⟩

/-- Definitional unfolding of `MarketOutcome.ofFin4`. -/
theorem MarketOutcome.ofFin4_def (v : Fin 4 → ℝ) :
    MarketOutcome.ofFin4 v = ⟨v 0, v 1, v 2, v 3⟩ :=
  rfl

@[simp, grind =] theorem MarketOutcome.ofFin4_g (v : Fin 4 →
  ℝ) : (MarketOutcome.ofFin4 v).g = v 0 := rfl
@[simp, grind =] theorem MarketOutcome.ofFin4_s (v : Fin 4 →
  ℝ) : (MarketOutcome.ofFin4 v).s = v 1 := rfl
@[simp, grind =] theorem MarketOutcome.ofFin4_rMinus (v : Fin 4 → ℝ) :
    (MarketOutcome.ofFin4 v).rMinus = v 2 := rfl
@[simp, grind =] theorem MarketOutcome.ofFin4_rPlus (v : Fin 4 → ℝ) :
    (MarketOutcome.ofFin4 v).rPlus = v 3 := rfl

@[simp]
theorem MarketOutcome.ofFin4_toFin4 (x : MarketOutcome) : MarketOutcome.ofFin4 x.toFin4 = x := by
  ext <;> rfl

@[simp]
theorem MarketOutcome.toFin4_ofFin4 (v : Fin 4 → ℝ) : (MarketOutcome.ofFin4 v).toFin4 = v := by
  ext k; fin_cases k <;> rfl

/-- Equivalence between `MarketOutcome` and `Fin 4 → ℝ`. -/
def marketOutcomeEquivFin4 : MarketOutcome ≃ (Fin 4 → ℝ) where
  toFun := MarketOutcome.toFin4
  invFun := MarketOutcome.ofFin4
  left_inv := MarketOutcome.ofFin4_toFin4
  right_inv := MarketOutcome.toFin4_ofFin4

@[simp] theorem marketOutcomeEquivFin4_apply (x : MarketOutcome) :
    marketOutcomeEquivFin4 x = x.toFin4 := rfl
@[simp] theorem marketOutcomeEquivFin4_symm_apply (v : Fin 4 → ℝ) :
    marketOutcomeEquivFin4.symm v = MarketOutcome.ofFin4 v := rfl

/-- Embed `MarketOutcome` into `PiLp p (fun _ : Fin 4 ↦ ℝ)`. -/
def MarketOutcome.toLp (p : ℝ≥0∞) (x : MarketOutcome) : PiLp p (fun _ : Fin 4 ↦ ℝ) :=
  WithLp.toLp p x.toFin4

/-- Reconstruct a `MarketOutcome` from `PiLp p (fun _ : Fin 4 ↦ ℝ)`. -/
def MarketOutcome.ofLp (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 4 ↦ ℝ)) : MarketOutcome :=
  MarketOutcome.ofFin4 (WithLp.ofLp v)

theorem MarketOutcome.toLp_def (p : ℝ≥0∞) (x : MarketOutcome) :
    x.toLp p = WithLp.toLp p x.toFin4 := rfl
theorem MarketOutcome.ofLp_def (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 4 ↦ ℝ)) :
    MarketOutcome.ofLp p v = MarketOutcome.ofFin4 (WithLp.ofLp v) := rfl

@[simp, grind =] theorem MarketOutcome.ofLp_toLp_coord (p : ℝ≥0∞) (x : MarketOutcome) :
    WithLp.ofLp (x.toLp p) = x.toFin4 := rfl
@[simp, grind =] theorem MarketOutcome.ofLp_g (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 4 ↦ ℝ)) :
    (MarketOutcome.ofLp p v).g = WithLp.ofLp v 0 := rfl
@[simp, grind =] theorem MarketOutcome.ofLp_s (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 4 ↦ ℝ)) :
    (MarketOutcome.ofLp p v).s = WithLp.ofLp v 1 := rfl
@[simp, grind =] theorem MarketOutcome.ofLp_rMinus (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 4 ↦ ℝ)) :
    (MarketOutcome.ofLp p v).rMinus = WithLp.ofLp v 2 := rfl
@[simp, grind =] theorem MarketOutcome.ofLp_rPlus (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 4 ↦ ℝ)) :
    (MarketOutcome.ofLp p v).rPlus = WithLp.ofLp v 3 := rfl
@[simp, grind =] theorem MarketOutcome.toFin4_ofLp (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 4 ↦ ℝ)) :
    (MarketOutcome.ofLp p v).toFin4 = WithLp.ofLp v := by simp [MarketOutcome.ofLp_def]
@[simp] theorem MarketOutcome.ofLp_toLp (p : ℝ≥0∞) (x : MarketOutcome) :
    MarketOutcome.ofLp p (x.toLp p) = x := by simp [MarketOutcome.ofLp, MarketOutcome.toLp]
@[simp] theorem MarketOutcome.toLp_ofLp (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 4 ↦ ℝ)) :
    (MarketOutcome.ofLp p v).toLp p = v := by
  apply (WithLp.equiv p (Fin 4 → ℝ)).injective; simp [MarketOutcome.ofLp, MarketOutcome.toLp]

/-- Equivalence between `MarketOutcome` and `PiLp p (fun _ : Fin 4 ↦ ℝ)`. -/
def marketOutcomeEquivLp (p : ℝ≥0∞) : MarketOutcome ≃ PiLp p (fun _ : Fin 4 ↦ ℝ) where
  toFun := MarketOutcome.toLp p
  invFun := MarketOutcome.ofLp p
  left_inv := MarketOutcome.ofLp_toLp p
  right_inv := MarketOutcome.toLp_ofLp p

@[simp] theorem marketOutcomeEquivLp_apply (p : ℝ≥0∞) (x : MarketOutcome) :
    marketOutcomeEquivLp p x = x.toLp p := rfl
@[simp] theorem marketOutcomeEquivLp_symm_apply (p : ℝ≥0∞) (v : PiLp p (fun _ : Fin 4 ↦ ℝ)) :
    (marketOutcomeEquivLp p).symm v = MarketOutcome.ofLp p v := rfl

/-! ### 2. Hourly day-ahead profit and mean-forecast policy -/

/-- Hourly day-ahead producer profit `\pi(n, (g, s, r^-, r^+)) = n s + (g - n)_+ r^- -
(n - g)_+ r^+` (`main.tex:120`). -/
def dayAheadProfit (n : ℝ) (x : MarketOutcome) : ℝ :=
  n * x.s + max (x.g - n) 0 * x.rMinus - max (n - x.g) 0 * x.rPlus

theorem dayAheadProfit_def (n : ℝ) (x : MarketOutcome) :
    dayAheadProfit n x = n * x.s + max (x.g - n) 0 * x.rMinus - max (n - x.g) 0 * x.rPlus := rfl

@[simp, grind =] theorem dayAheadProfit_apply (n : ℝ) (x : MarketOutcome) :
    dayAheadProfit n x = n * x.s + max (x.g - n) 0 * x.rMinus - max (n - x.g) 0 * x.rPlus := rfl

/-- Mean-forecast baseline nomination `(Fintype.card M)⁻¹ * ∑ j, f j` (`main.tex:140`). -/
def meanForecast {M : Type*} [Fintype M] (f : M → ℝ) : ℝ :=
  (Fintype.card M : ℝ)⁻¹ * ∑ j, f j

theorem meanForecast_def {M : Type*} [Fintype M] (f : M → ℝ) :
    meanForecast f = (Fintype.card M : ℝ)⁻¹ * ∑ j, f j := rfl

@[simp, grind =] theorem meanForecast_apply {M : Type*} [Fintype M] (f : M → ℝ) :
    meanForecast f = (Fintype.card M : ℝ)⁻¹ * ∑ j, f j := rfl

/-! ### 3. Six-dimensional lifting and piecewise-linear lifted profit -/

/-- Deterministic 6D lifting map `\Phi(g, s, r^-, r^+) = (g, s, r^-, r^+, g r^-, g r^+)`. -/
def marketLiftVec (x : MarketOutcome) : Fin 6 → ℝ :=
  ![x.g, x.s, x.rMinus, x.rPlus, x.g * x.rMinus, x.g * x.rPlus]

theorem marketLiftVec_def (x : MarketOutcome) :
    marketLiftVec x = ![x.g, x.s, x.rMinus, x.rPlus, x.g * x.rMinus, x.g * x.rPlus] := rfl

@[simp, grind =] theorem marketLiftVec_zero (x : MarketOutcome) : marketLiftVec x 0 = x.g := rfl
@[simp, grind =] theorem marketLiftVec_one (x : MarketOutcome) : marketLiftVec x 1 = x.s := rfl
@[simp, grind =] theorem marketLiftVec_two (x : MarketOutcome) : marketLiftVec x 2 = x.rMinus := rfl
@[simp, grind =] theorem marketLiftVec_three (x : MarketOutcome) : marketLiftVec x 3 = x.rPlus :=
  rfl
@[simp, grind =] theorem marketLiftVec_four (x : MarketOutcome) :
    marketLiftVec x 4 = x.g * x.rMinus := rfl
@[simp, grind =] theorem marketLiftVec_five (x : MarketOutcome) :
    marketLiftVec x 5 = x.g * x.rPlus := rfl

/-- Embed `MarketOutcome` via `marketLiftVec` into `PiLp p (fun _ : Fin 6 ↦ ℝ)`. -/
def marketLiftLp (p : ℝ≥0∞) (x : MarketOutcome) : PiLp p (fun _ : Fin 6 ↦ ℝ) :=
  WithLp.toLp p (marketLiftVec x)

theorem marketLiftLp_def (p : ℝ≥0∞) (x : MarketOutcome) :
    marketLiftLp p x = WithLp.toLp p (marketLiftVec x) := rfl

@[simp, grind =] theorem ofLp_marketLiftLp (p : ℝ≥0∞) (x : MarketOutcome) :
    WithLp.ofLp (marketLiftLp p x) = marketLiftVec x := rfl

/-- First affine piece coefficient vector `a_1(n) = (0, -n, 0, n, 0, -1)` in 6D coordinates. -/
def nominationLossVec₁ (n : ℝ) : Fin 6 → ℝ := ![0, -n, 0, n, 0, -1]

/-- Second affine piece coefficient vector `a_2(n) = (0, -n, n, 0, -1, 0)` in 6D coordinates. -/
def nominationLossVec₂ (n : ℝ) : Fin 6 → ℝ := ![0, -n, n, 0, -1, 0]

/-- Indexed two-piece loss coefficient family `j ↦ a_{j+1}(n)` on `Fin 2`. -/
def nominationLossFamily (n : ℝ) (j : Fin 2) : Fin 6 → ℝ :=
  if j = 0 then nominationLossVec₁ n else nominationLossVec₂ n

theorem nominationLossVec₁_def (n : ℝ) : nominationLossVec₁ n = ![0, -n, 0, n, 0, -1] := rfl
theorem nominationLossVec₂_def (n : ℝ) : nominationLossVec₂ n = ![0, -n, n, 0, -1, 0] := rfl
theorem nominationLossFamily_def (n : ℝ) (j : Fin 2) :
    nominationLossFamily n j = if j = 0 then nominationLossVec₁ n else nominationLossVec₂ n := rfl

@[simp, grind =] theorem nominationLossVec₁_zero (n : ℝ) : nominationLossVec₁ n 0 = 0 := rfl
@[simp, grind =] theorem nominationLossVec₁_one (n : ℝ) : nominationLossVec₁ n 1 = -n := rfl
@[simp, grind =] theorem nominationLossVec₁_two (n : ℝ) : nominationLossVec₁ n 2 = 0 := rfl
@[simp, grind =] theorem nominationLossVec₁_three (n : ℝ) : nominationLossVec₁ n 3 = n := rfl
@[simp, grind =] theorem nominationLossVec₁_four (n : ℝ) : nominationLossVec₁ n 4 = 0 := rfl
@[simp, grind =] theorem nominationLossVec₁_five (n : ℝ) : nominationLossVec₁ n 5 = -1 := rfl
@[simp, grind =] theorem nominationLossVec₂_zero (n : ℝ) : nominationLossVec₂ n 0 = 0 := rfl
@[simp, grind =] theorem nominationLossVec₂_one (n : ℝ) : nominationLossVec₂ n 1 = -n := rfl
@[simp, grind =] theorem nominationLossVec₂_two (n : ℝ) : nominationLossVec₂ n 2 = n := rfl
@[simp, grind =] theorem nominationLossVec₂_three (n : ℝ) : nominationLossVec₂ n 3 = 0 := rfl
@[simp, grind =] theorem nominationLossVec₂_four (n : ℝ) : nominationLossVec₂ n 4 = -1 := rfl
@[simp, grind =] theorem nominationLossVec₂_five (n : ℝ) : nominationLossVec₂ n 5 = 0 := rfl
@[simp, grind =] theorem nominationLossFamily_zero (n : ℝ) :
    nominationLossFamily n 0 = nominationLossVec₁ n := rfl
@[simp, grind =] theorem nominationLossFamily_one (n : ℝ) :
    nominationLossFamily n 1 = nominationLossVec₂ n := rfl

/-- Two-piece convex loss in 6D lifted coordinates: `max (a_1(n) ⬝ᵥ ξ) (a_2(n) ⬝ᵥ ξ)`. -/
def liftedLoss (n : ℝ) (ξ : Fin 6 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ nominationLossFamily n j ⬝ᵥ ξ

theorem liftedLoss_def (n : ℝ) (ξ : Fin 6 → ℝ) :
    liftedLoss n ξ = Finset.univ.sup' Finset.univ_nonempty fun j ↦ nominationLossFamily n j ⬝ᵥ ξ :=
  rfl

@[simp, grind =]
theorem liftedLoss_eq_max (n : ℝ) (ξ : Fin 6 → ℝ) :
    liftedLoss n ξ = max (nominationLossVec₁ n ⬝ᵥ ξ) (nominationLossVec₂ n ⬝ᵥ ξ) := by
  rw [liftedLoss_def]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases j <;> simp
  · exact Finset.le_sup' (fun j ↦ nominationLossFamily n j ⬝ᵥ ξ) (Finset.mem_univ 0)
  · exact Finset.le_sup' (fun j ↦ nominationLossFamily n j ⬝ᵥ ξ) (Finset.mem_univ 1)

/-- Piecewise-linear profit in 6D lifted coordinates: `-\max(a_1(n) ⬝ᵥ ξ, a_2(n) ⬝ᵥ ξ)`. -/
def liftedProfit (n : ℝ) (ξ : Fin 6 → ℝ) : ℝ :=
  -liftedLoss n ξ

theorem liftedProfit_def (n : ℝ) (ξ : Fin 6 → ℝ) : liftedProfit n ξ = -liftedLoss n ξ := rfl

@[simp, grind =]
theorem liftedProfit_eq_neg_max (n : ℝ) (ξ : Fin 6 → ℝ) :
    liftedProfit n ξ = -max (nominationLossVec₁ n ⬝ᵥ ξ) (nominationLossVec₂ n ⬝ᵥ ξ) := by
  rw [liftedProfit_def, liftedLoss_eq_max]

end Papers.arxiv_2510_14328
