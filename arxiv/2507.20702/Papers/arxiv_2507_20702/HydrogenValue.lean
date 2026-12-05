module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Gloppen Johnsen, Lesia Mitridati,
   Jalal Kazempour, Line Roald, "Electrolyzers Bidding in Electricity Markets under Green
   Hydrogen Regulations and Uncertainty", arXiv:2507.20702, https://arxiv.org/abs/2507.20702.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hydrogen Value Function and Scenario Setup

Core parameters, ordered discrete renewable-production scenarios, and the piecewise-linear
concave hydrogen value function for a grid-connected electrolyzer under hourly temporal matching.

## Main declarations

- `Papers.arxiv_2507_20702.Electrolyzer`, `Electrolyzer.IsPositive`,
  `Electrolyzer.grayValue`, `Electrolyzer.greenValue`, `Electrolyzer.greenSlope`.
- `Papers.arxiv_2507_20702.GreenScenarios`, `GreenScenarios.IsOrderedDist`.
- `Papers.arxiv_2507_20702.greenPiece`, `grayPiece`, `hydrogenValue`, `expectedHydrogenValue`.
- `hydrogenValue_eq_min`, `concaveOn_hydrogenValue`, `concaveOn_expectedHydrogenValue`,
  `strictMono_hydrogenValue`, `strictMono_expectedHydrogenValue`,
  `expectedHydrogenValue_eq_gray_add_sum_min`, `hydrogenValue_saturate_eq`.

## Source correspondence

Formalizes the setup and Appendix B.1 (`Expected value of hydrogen`) of `arXiv:2507.20702`:
- `03_Results.tex` (Section 2.1, eqs. (1)–(2)):
  `grayValue`, `greenValue`.
- `02_Methodology.tex` (Appendix B, line 6 and footnote 1):
  `Electrolyzer`, `GreenScenarios`, `GreenScenarios.IsOrderedDist`, `hydrogenValue_saturate_eq`.
- `02_Methodology.tex` (Appendix B.1, eqs. (7)–(13),
  `fig:concave_hull_h2_value`, `hydrogen_value_two_s`, lines 77–183):
  `greenPiece`, `grayPiece`, `hydrogenValue`, `hydrogenValue_eq_min`, `concaveOn_hydrogenValue`,
  `expectedHydrogenValue`, `concaveOn_expectedHydrogenValue`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2507_20702

/-! ### 1. Electrolyzer Parameters and Marginal Values -/

/-- Physical and price parameters of a grid-connected electrolyzer: capacity `P^h` (`capacity`),
constant conversion efficiency `η` (`efficiency`), market gray-hydrogen price `π^gray`
(`grayPrice`), and green-hydrogen compliance subsidy `π^green` (`greenBonus`). -/
@[ext]
structure Electrolyzer where
  /-- Maximum electrical load `P^h` [MW]. -/
  capacity : ℝ
  /-- Conversion efficiency `η` [kg_H2 / MWh_el]. -/
  efficiency : ℝ
  /-- Market rate gray-hydrogen price `π^gray` [EUR / kg_H2]. -/
  grayPrice : ℝ
  /-- Green-hydrogen compliance subsidy `π^green` [EUR / kg_H2]. -/
  greenBonus : ℝ

namespace Electrolyzer

/-- Strictly positive parameter condition: `P^h > 0`, `η > 0`, `π^gray > 0`, and
`π^green > 0`. -/
def IsPositive (E : Electrolyzer) : Prop :=
  0 < E.capacity ∧ 0 < E.efficiency ∧ 0 < E.grayPrice ∧ 0 < E.greenBonus

/-- Definitional unfolding of `Electrolyzer.IsPositive`. -/
theorem isPositive_def (E : Electrolyzer) :
    E.IsPositive = (0 < E.capacity ∧ 0 < E.efficiency ∧ 0 < E.grayPrice ∧ 0 < E.greenBonus) :=
  rfl

@[simp, grind =]
theorem isPositive_iff (E : Electrolyzer) :
    E.IsPositive ↔ 0 < E.capacity ∧ 0 < E.efficiency ∧ 0 < E.grayPrice ∧ 0 < E.greenBonus :=
  Iff.rfl

/-- Positivity of electrolyzer capacity `P^h`. -/
theorem IsPositive.capacity_pos {E : Electrolyzer} (hE : E.IsPositive) : 0 < E.capacity := hE.1

/-- Positivity of conversion efficiency `η`. -/
theorem IsPositive.efficiency_pos {E : Electrolyzer} (hE : E.IsPositive) : 0 < E.efficiency :=
  hE.2.1

/-- Positivity of gray hydrogen price `π^gray`. -/
theorem IsPositive.grayPrice_pos {E : Electrolyzer} (hE : E.IsPositive) : 0 < E.grayPrice :=
  hE.2.2.1

/-- Positivity of green hydrogen bonus `π^green`. -/
theorem IsPositive.greenBonus_pos {E : Electrolyzer} (hE : E.IsPositive) : 0 < E.greenBonus :=
  hE.2.2.2

/-- Gray hydrogen utility per MWh_el: `λ^gray = η * π^gray`. -/
def grayValue (E : Electrolyzer) : ℝ := E.efficiency * E.grayPrice

/-- Definitional unfolding of `Electrolyzer.grayValue`. -/
theorem grayValue_def (E : Electrolyzer) :
    E.grayValue = E.efficiency * E.grayPrice := rfl

/-- Green hydrogen utility per MWh_el: `λ^green = η * (π^gray + π^green)`. -/
def greenValue (E : Electrolyzer) : ℝ := E.efficiency * (E.grayPrice + E.greenBonus)

/-- Definitional unfolding of `Electrolyzer.greenValue`. -/
theorem greenValue_def (E : Electrolyzer) :
    E.greenValue = E.efficiency * (E.grayPrice + E.greenBonus) := rfl

/-- Marginal green-premium value per MWh_el: `η * π^green`. -/
def greenSlope (E : Electrolyzer) : ℝ := E.efficiency * E.greenBonus

/-- Definitional unfolding of `Electrolyzer.greenSlope`. -/
theorem greenSlope_def (E : Electrolyzer) :
    E.greenSlope = E.efficiency * E.greenBonus := rfl

/-- Decomposition `λ^green = λ^gray + η * π^green`. -/
theorem greenValue_eq_grayValue_add (E : Electrolyzer) :
    E.greenValue = E.grayValue + E.greenSlope := by
  rw [greenValue_def, grayValue_def, greenSlope_def]; ring

/-- Difference `λ^green - λ^gray = η * π^green`. -/
theorem greenValue_sub_grayValue (E : Electrolyzer) :
    E.greenValue - E.grayValue = E.greenSlope := by
  rw [greenValue_eq_grayValue_add]; ring

/-- Strict positivity of `λ^gray` under positive parameters. -/
theorem grayValue_pos {E : Electrolyzer} (hE : E.IsPositive) : 0 < E.grayValue := by
  rw [grayValue_def]; exact mul_pos hE.efficiency_pos hE.grayPrice_pos

/-- Strict positivity of `η * π^green` under positive parameters. -/
theorem greenSlope_pos {E : Electrolyzer} (hE : E.IsPositive) : 0 < E.greenSlope := by
  rw [greenSlope_def]; exact mul_pos hE.efficiency_pos hE.greenBonus_pos

/-- Strict positivity of `λ^green` under positive parameters. -/
theorem greenValue_pos {E : Electrolyzer} (hE : E.IsPositive) : 0 < E.greenValue := by
  rw [greenValue_eq_grayValue_add]; exact add_pos (grayValue_pos hE) (greenSlope_pos hE)

/-- Strict inequality `λ^gray < λ^green` under positive parameters. -/
theorem grayValue_lt_greenValue {E : Electrolyzer} (hE : E.IsPositive) :
    E.grayValue < E.greenValue := by
  rw [greenValue_eq_grayValue_add]; linarith [greenSlope_pos hE]

end Electrolyzer

/-! ### 2. Ordered Discrete Green-Signal Scenarios -/

/-- Discrete green-signal distribution with `S` scenarios: output levels `P^RES_s` (`level`)
and scenario probabilities `ρ_s` (`prob`). -/
@[ext]
structure GreenScenarios (S : ℕ) where
  /-- Green-signal realization `P^RES_s` in scenario `s`. -/
  level : Fin S → ℝ
  /-- Scenario probability `ρ_s`. -/
  prob : Fin S → ℝ

namespace GreenScenarios

/-- Admissibility condition for ordered discrete green-signal scenarios: nonempty finite
scenario set `0 < S`, strictly increasing levels `0 ≤ P_1 < ... < P_S ≤ cap`, strictly positive
weights `0 < ρ_s`, and `∑ s, ρ_s = 1`. -/
def IsOrderedDist {S : ℕ} (G : GreenScenarios S) (cap : ℝ) : Prop :=
  0 < S ∧ StrictMono G.level ∧ (∀ s, 0 ≤ G.level s ∧ G.level s ≤ cap) ∧
    (∀ s, 0 < G.prob s) ∧ ∑ s, G.prob s = 1

/-- Definitional unfolding of `GreenScenarios.IsOrderedDist`. -/
theorem isOrderedDist_def {S : ℕ} (G : GreenScenarios S) (cap : ℝ) :
    G.IsOrderedDist cap = (0 < S ∧ StrictMono G.level ∧
      (∀ s, 0 ≤ G.level s ∧ G.level s ≤ cap) ∧ (∀ s, 0 < G.prob s) ∧ ∑ s, G.prob s = 1) :=
  rfl

@[simp, grind =]
theorem isOrderedDist_iff {S : ℕ} (G : GreenScenarios S) (cap : ℝ) :
    G.IsOrderedDist cap ↔ 0 < S ∧ StrictMono G.level ∧
      (∀ s, 0 ≤ G.level s ∧ G.level s ≤ cap) ∧ (∀ s, 0 < G.prob s) ∧ ∑ s, G.prob s = 1 :=
  Iff.rfl

/-- Strict positivity of scenario count `S`. -/
theorem IsOrderedDist.card_pos {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) : 0 < S :=
  hG.1

/-- Nonemptiness of `Fin S` under `IsOrderedDist`. -/
theorem IsOrderedDist.nonempty_fin {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) : Nonempty (Fin S) :=
  ⟨⟨0, hG.1⟩⟩

/-- Strict monotonicity of scenario levels `P^RES_s`. -/
theorem IsOrderedDist.strictMono_level {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) : StrictMono G.level := hG.2.1

/-- Nonnegativity of every scenario level `P^RES_s`. -/
theorem IsOrderedDist.level_nonneg {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (s : Fin S) : 0 ≤ G.level s :=
  (hG.2.2.1 s).1

/-- Upper capacity bound `P^RES_s ≤ cap` for every scenario `s`. -/
theorem IsOrderedDist.level_le {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (s : Fin S) : G.level s ≤ cap :=
  (hG.2.2.1 s).2

/-- Strict positivity of every scenario weight `ρ_s`. -/
theorem IsOrderedDist.prob_pos {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (s : Fin S) : 0 < G.prob s :=
  hG.2.2.2.1 s

/-- Nonnegativity of every scenario weight `ρ_s`. -/
theorem IsOrderedDist.prob_nonneg {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (s : Fin S) : 0 ≤ G.prob s :=
  (hG.prob_pos s).le

/-- Probability normalization `∑ s, ρ_s = 1`. -/
theorem IsOrderedDist.sum_prob {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) : ∑ s, G.prob s = 1 :=
  hG.2.2.2.2

/-- Upper bound `ρ_s ≤ 1` for every scenario weight. -/
theorem IsOrderedDist.prob_le_one {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (s : Fin S) : G.prob s ≤ 1 := by
  have hle : G.prob s ≤ ∑ i : Fin S, G.prob i :=
    Finset.single_le_sum (fun i _ ↦ hG.prob_nonneg i) (Finset.mem_univ s)
  linarith [hG.sum_prob]

/-- First scenario index `⟨0, hG.card_pos⟩`. -/
def IsOrderedDist.firstIdx {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) : Fin S :=
  ⟨0, hG.card_pos⟩

/-- Last scenario index `⟨S - 1, _⟩`. -/
def IsOrderedDist.lastIdx {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) : Fin S :=
  ⟨S - 1, Nat.sub_lt hG.card_pos Nat.one_pos⟩

/-- Every scenario lies at or above `G.level (hG.firstIdx)`. -/
theorem IsOrderedDist.firstIdx_level_le {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (s : Fin S) : G.level hG.firstIdx ≤ G.level s :=
  hG.strictMono_level.monotone (Nat.zero_le s.1)

/-- Every scenario lies at or below `G.level (hG.lastIdx)`. -/
theorem IsOrderedDist.level_le_lastIdx {S : ℕ} {G : GreenScenarios S} {cap : ℝ}
    (hG : G.IsOrderedDist cap) (s : Fin S) : G.level s ≤ G.level hG.lastIdx :=
  hG.strictMono_level.monotone (Nat.le_sub_one_of_lt s.isLt)

end GreenScenarios

/-! ### 3. Piecewise-Linear Hydrogen Value and Expected Value -/

/-- Green-segment linear value `g(x) = η (π^gray + π^green) x`. -/
def greenPiece (E : Electrolyzer) (x : ℝ) : ℝ := E.greenValue * x

/-- Definitional unfolding of `greenPiece`. -/
theorem greenPiece_def (E : Electrolyzer) (x : ℝ) :
    greenPiece E x = E.greenValue * x := rfl

/-- Gray-segment affine value `f(x) = η π^gray x + η π^green P^RES`. -/
def grayPiece (E : Electrolyzer) (pRES x : ℝ) : ℝ :=
  E.grayValue * x + E.greenSlope * pRES

/-- Definitional unfolding of `grayPiece`. -/
theorem grayPiece_def (E : Electrolyzer) (pRES x : ℝ) :
    grayPiece E pRES x = E.grayValue * x + E.greenSlope * pRES := rfl

/-- Agreement of `grayPiece` and `greenPiece` at the breakpoint `x = pRES`. -/
@[simp]
theorem grayPiece_self (E : Electrolyzer) (pRES : ℝ) :
    grayPiece E pRES pRES = greenPiece E pRES := by
  rw [grayPiece_def, greenPiece_def, Electrolyzer.greenValue_eq_grayValue_add]; ring

/-- Scenario hydrogen value function `γ_s(x)` defined piecewise across `x ≤ pRES` and
`pRES < x`. -/
noncomputable def hydrogenValue (E : Electrolyzer) (pRES x : ℝ) : ℝ :=
  if x ≤ pRES then greenPiece E x else grayPiece E pRES x

/-- Definitional unfolding of `hydrogenValue`. -/
theorem hydrogenValue_def (E : Electrolyzer) (pRES x : ℝ) :
    hydrogenValue E pRES x = if x ≤ pRES then greenPiece E x else grayPiece E pRES x := rfl

/-- Evaluation of `hydrogenValue` on the green branch `x ≤ pRES`. -/
theorem hydrogenValue_of_le {E : Electrolyzer} {pRES x : ℝ} (hx : x ≤ pRES) :
    hydrogenValue E pRES x = greenPiece E x := by
  rw [hydrogenValue_def]; simp [hx]

/-- Evaluation of `hydrogenValue` on the gray branch `pRES < x`. -/
theorem hydrogenValue_of_lt {E : Electrolyzer} {pRES x : ℝ} (hx : pRES < x) :
    hydrogenValue E pRES x = grayPiece E pRES x := by
  rw [hydrogenValue_def]; simp [not_le_of_gt hx]

/-- Value of `hydrogenValue` at `x = 0` when `0 ≤ pRES`. -/
@[simp]
theorem hydrogenValue_zero {E : Electrolyzer} {pRES : ℝ} (hp : 0 ≤ pRES) :
    hydrogenValue E pRES 0 = 0 := by
  rw [hydrogenValue_of_le hp, greenPiece_def, mul_zero]

/-- Concave-hull identity `γ(x) = min(g(x), f(x))` for all `x : ℝ` when `0 ≤ η * π^green`. -/
theorem hydrogenValue_eq_min {E : Electrolyzer} (hSlope : 0 ≤ E.greenSlope) (pRES x : ℝ) :
    hydrogenValue E pRES x = min (greenPiece E x) (grayPiece E pRES x) := by
  rw [hydrogenValue_def, greenPiece_def, grayPiece_def, Electrolyzer.greenValue_eq_grayValue_add]
  by_cases hx : x ≤ pRES
  · simp only [hx, ↓reduceIte]
    have hle : (E.grayValue + E.greenSlope) * x ≤ E.grayValue * x + E.greenSlope * pRES := by
      have hmul : E.greenSlope * x ≤ E.greenSlope * pRES := mul_le_mul_of_nonneg_left hx hSlope
      linarith
    exact (min_eq_left hle).symm
  · simp only [hx, ↓reduceIte]
    have hgt : pRES < x := lt_of_not_ge hx
    have hle : E.grayValue * x + E.greenSlope * pRES ≤ (E.grayValue + E.greenSlope) * x := by
      have hmul : E.greenSlope * pRES ≤ E.greenSlope * x := mul_le_mul_of_nonneg_left hgt.le hSlope
      linarith
    exact (min_eq_right hle).symm

/-- Decomposition `γ(x) = λ^gray * x + η * π^green * min x pRES` when `0 ≤ η * π^green`. -/
theorem hydrogenValue_eq_gray_add_min {E : Electrolyzer} (hSlope : 0 ≤ E.greenSlope)
    (pRES x : ℝ) :
    hydrogenValue E pRES x = E.grayValue * x + E.greenSlope * min x pRES := by
  rw [hydrogenValue_eq_min hSlope, greenPiece_def, grayPiece_def,
    Electrolyzer.greenValue_eq_grayValue_add]
  rcases le_total x pRES with h | h
  · have hmin : (E.grayValue + E.greenSlope) * x ≤ E.grayValue * x + E.greenSlope * pRES := by
      nlinarith
    rw [min_eq_left hmin, min_eq_left h]; ring
  · have hmin : E.grayValue * x + E.greenSlope * pRES ≤ (E.grayValue + E.greenSlope) * x := by
      nlinarith
    rw [min_eq_right hmin, min_eq_right h]

/-- Saturating a raw renewable signal at capacity `cap` leaves `hydrogenValue` unchanged on
`x ≤ cap`. -/
theorem hydrogenValue_saturate_eq {E : Electrolyzer} (hSlope : 0 ≤ E.greenSlope)
    {pRES cap x : ℝ} (hx : x ≤ cap) :
    hydrogenValue E (min pRES cap) x = hydrogenValue E pRES x := by
  rw [hydrogenValue_eq_gray_add_min hSlope, hydrogenValue_eq_gray_add_min hSlope,
    min_left_comm, min_eq_left hx, min_comm]

/-- Nonnegativity of `hydrogenValue` for `0 ≤ pRES` and `0 ≤ x` under positive parameters. -/
theorem hydrogenValue_nonneg {E : Electrolyzer} (hE : E.IsPositive) {pRES x : ℝ}
    (hp : 0 ≤ pRES) (hx : 0 ≤ x) : 0 ≤ hydrogenValue E pRES x := by
  rw [hydrogenValue_eq_gray_add_min (Electrolyzer.greenSlope_pos hE).le]
  exact add_nonneg (mul_nonneg (Electrolyzer.grayValue_pos hE).le hx)
    (mul_nonneg (Electrolyzer.greenSlope_pos hE).le (le_min hx hp))

/-- Continuity of `hydrogenValue E pRES` on `ℝ`. -/
theorem continuous_hydrogenValue (E : Electrolyzer) (hSlope : 0 ≤ E.greenSlope) (pRES : ℝ) :
    Continuous (hydrogenValue E pRES) := by
  have hfun : hydrogenValue E pRES =
      fun x ↦ min (greenPiece E x) (grayPiece E pRES x) :=
    funext (hydrogenValue_eq_min hSlope pRES)
  rw [hfun]
  exact (continuous_const.mul continuous_id).min
    ((continuous_const.mul continuous_id).add continuous_const)

/-- Concavity of `hydrogenValue E pRES` on `Set.univ`. -/
theorem concaveOn_hydrogenValue (E : Electrolyzer) (hSlope : 0 ≤ E.greenSlope) (pRES : ℝ) :
    ConcaveOn ℝ Set.univ (hydrogenValue E pRES) := by
  have hfun : hydrogenValue E pRES =
      fun x ↦ min (greenPiece E x) (grayPiece E pRES x) :=
    funext (hydrogenValue_eq_min hSlope pRES)
  rw [hfun]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [greenPiece_def, grayPiece_def, smul_eq_mul]
  have h1 : a * min (E.greenValue * x) (E.grayValue * x + E.greenSlope * pRES) +
      b * min (E.greenValue * y) (E.grayValue * y + E.greenSlope * pRES) ≤
      E.greenValue * (a * x + b * y) := by
    have hx := mul_le_mul_of_nonneg_left (min_le_left (E.greenValue * x)
      (E.grayValue * x + E.greenSlope * pRES)) ha
    have hy := mul_le_mul_of_nonneg_left (min_le_left (E.greenValue * y)
      (E.grayValue * y + E.greenSlope * pRES)) hb
    linarith
  have h2 : a * min (E.greenValue * x) (E.grayValue * x + E.greenSlope * pRES) +
      b * min (E.greenValue * y) (E.grayValue * y + E.greenSlope * pRES) ≤
      E.grayValue * (a * x + b * y) + E.greenSlope * pRES := by
    have hx := mul_le_mul_of_nonneg_left (min_le_right (E.greenValue * x)
      (E.grayValue * x + E.greenSlope * pRES)) ha
    have hy := mul_le_mul_of_nonneg_left (min_le_right (E.greenValue * y)
      (E.grayValue * y + E.greenSlope * pRES)) hb
    have hconst : (a + b) * (E.greenSlope * pRES) = E.greenSlope * pRES := by rw [hab, one_mul]
    linarith
  exact le_min h1 h2

/-- Strict monotonicity of `hydrogenValue E pRES` when `E.IsPositive`. -/
theorem strictMono_hydrogenValue {E : Electrolyzer} (hE : E.IsPositive) (pRES : ℝ) :
    StrictMono (hydrogenValue E pRES) := by
  intro x y hxy
  have hSlope := (Electrolyzer.greenSlope_pos hE).le
  rw [hydrogenValue_eq_min hSlope, hydrogenValue_eq_min hSlope]
  refine lt_min ?_ ?_
  · rw [greenPiece_def]
    exact lt_of_le_of_lt (min_le_left _ _)
      (mul_lt_mul_of_pos_left hxy (Electrolyzer.greenValue_pos hE))
  · rw [grayPiece_def]
    have hlt : E.grayValue * x + E.greenSlope * pRES <
        E.grayValue * y + E.greenSlope * pRES := by
      linarith [mul_lt_mul_of_pos_left hxy (Electrolyzer.grayValue_pos hE)]
    exact lt_of_le_of_lt (min_le_right _ _) hlt

/-- Expected hydrogen value `𝔼[γ(x)] = ∑ s, ρ_s * γ_s(x)` across discrete scenarios. -/
noncomputable def expectedHydrogenValue {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S)
    (x : ℝ) : ℝ :=
  ∑ s, G.prob s * hydrogenValue E (G.level s) x

/-- Definitional unfolding of `expectedHydrogenValue`. -/
theorem expectedHydrogenValue_def {S : ℕ} (E : Electrolyzer) (G : GreenScenarios S) (x : ℝ) :
    expectedHydrogenValue E G x = ∑ s, G.prob s * hydrogenValue E (G.level s) x := rfl

/-- Value of `expectedHydrogenValue` at `x = 0` for nonnegative scenarios. -/
@[simp]
theorem expectedHydrogenValue_zero {S : ℕ} (E : Electrolyzer) {G : GreenScenarios S}
    (hp : ∀ s, 0 ≤ G.level s) :
    expectedHydrogenValue E G 0 = 0 := by
  rw [expectedHydrogenValue_def]
  exact Finset.sum_eq_zero fun s _ ↦ by rw [hydrogenValue_zero (hp s), mul_zero]

/-- Algebraic decomposition `𝔼[γ(x)] = λ^gray * x + η * π^green * ∑ s, ρ_s * min x P^RES_s`
when `0 ≤ η * π^green` and `∑ s, ρ_s = 1`. -/
theorem expectedHydrogenValue_eq_gray_add_sum_min {S : ℕ} {E : Electrolyzer}
    (hSlope : 0 ≤ E.greenSlope) {G : GreenScenarios S} (hsum : ∑ s, G.prob s = 1) (x : ℝ) :
    expectedHydrogenValue E G x =
      E.grayValue * x + E.greenSlope * ∑ s, G.prob s * min x (G.level s) := by
  rw [expectedHydrogenValue_def]
  have h1 : ∀ s : Fin S, G.prob s * hydrogenValue E (G.level s) x =
      G.prob s * (E.grayValue * x) + E.greenSlope * (G.prob s * min x (G.level s)) := by
    intro s
    rw [hydrogenValue_eq_gray_add_min hSlope]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, ← Finset.mul_sum]

/-- Closed-form piecewise formula for `expectedHydrogenValue` across scenario breakpoints:
`𝔼[γ(x)] = (λ^gray + η π^green ∑_{x < P_s} ρ_s) * x + η π^green ∑_{P_s ≤ x} ρ_s P_s`. -/
theorem expectedHydrogenValue_eq_piecewise {S : ℕ} {E : Electrolyzer}
    (hSlope : 0 ≤ E.greenSlope) {G : GreenScenarios S} (hsum : ∑ s, G.prob s = 1) (x : ℝ) :
    expectedHydrogenValue E G x =
      (E.grayValue + E.greenSlope * ∑ s ∈ Finset.univ.filter (fun s ↦ x < G.level s), G.prob s) *
        x +
      E.greenSlope * ∑ s ∈ Finset.univ.filter (fun s ↦ G.level s ≤ x), G.prob s * G.level s := by
  rw [expectedHydrogenValue_eq_gray_add_sum_min hSlope hsum]
  have hsplit : ∑ s : Fin S, G.prob s * min x (G.level s) =
      (∑ s ∈ Finset.univ.filter (fun s ↦ x < G.level s), G.prob s * x) +
        ∑ s ∈ Finset.univ.filter (fun s ↦ G.level s ≤ x), G.prob s * G.level s := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin S ↦ x < G.level s)]
    congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [min_eq_left (Finset.mem_filter.mp hs).2.le]
    · have hfilt : Finset.univ.filter (fun s : Fin S ↦ ¬ x < G.level s) =
          Finset.univ.filter (fun s : Fin S ↦ G.level s ≤ x) := by
        ext s; simp [not_lt]
      rw [hfilt]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [min_eq_right (Finset.mem_filter.mp hs).2]
  rw [hsplit, ← Finset.sum_mul]
  ring

/-- Continuity of `expectedHydrogenValue E G` on `ℝ`. -/
theorem continuous_expectedHydrogenValue {S : ℕ} (E : Electrolyzer) (hSlope : 0 ≤ E.greenSlope)
    (G : GreenScenarios S) : Continuous (expectedHydrogenValue E G) := by
  have hfun : expectedHydrogenValue E G =
      fun x ↦ ∑ s : Fin S, G.prob s * hydrogenValue E (G.level s) x := rfl
  rw [hfun]
  classical
  have hsum : ∀ t : Finset (Fin S),
      Continuous (fun x ↦ ∑ s ∈ t, G.prob s * hydrogenValue E (G.level s) x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_hydrogenValue E hSlope _)).add ih
  exact hsum Finset.univ

/-- Concavity of `expectedHydrogenValue E G` on `Set.univ` under nonnegative weights. -/
theorem concaveOn_expectedHydrogenValue {S : ℕ} (E : Electrolyzer) (hSlope : 0 ≤ E.greenSlope)
    {G : GreenScenarios S} (hw : ∀ s, 0 ≤ G.prob s) :
    ConcaveOn ℝ Set.univ (expectedHydrogenValue E G) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [expectedHydrogenValue_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hc := (concaveOn_hydrogenValue E hSlope (G.level s)).2 (Set.mem_univ x) (Set.mem_univ y)
    ha hb hab
  simp only [smul_eq_mul] at hc
  have hmul := mul_le_mul_of_nonneg_left hc (hw s)
  linarith

/-- Strict monotonicity of `expectedHydrogenValue E G` under positive parameters and ordered
scenario distribution. -/
theorem strictMono_expectedHydrogenValue {S : ℕ} {E : Electrolyzer} (hE : E.IsPositive)
    {G : GreenScenarios S} {cap : ℝ} (hG : G.IsOrderedDist cap) :
    StrictMono (expectedHydrogenValue E G) := by
  intro x y hxy
  simp only [expectedHydrogenValue_def]
  have : Nonempty (Fin S) := hG.nonempty_fin
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦
    mul_lt_mul_of_pos_left (strictMono_hydrogenValue hE (G.level s) hxy) (hG.prob_pos s)

end Papers.arxiv_2507_20702
