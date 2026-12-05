module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Greyson-Gaito, Sabrina H.
   Streipert, Gail S. K. Wolkowicz, "Adding a fecundity-survival trade-off to a discrete
   population model with maturation delay", arXiv:2507.18765 (v2),
   https://arxiv.org/abs/2507.18765, DOI: https://doi.org/10.1016/j.mbs.2026.109767. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Model Definitions, Survival Functions, Delay Operators, and Equilibria

This module formalizes the core mathematical definitions, parameter hypotheses, survival functions,
delay difference operators, stage-structured Ricker–Ricker map, and explicit equilibrium
formulas from Greyson-Gaito, Streipert, and Wolkowicz, *Adding a fecundity-survival trade-off to
a discrete population model with maturation delay* (`arXiv:2507.18765v2`), proved under standard
Lean axioms.

## Main declarations

- State spaces on `Fin (τ + 1) → ℝ`: `Papers.«arxiv-2507.18765».nonnegOrthant`,
  `Papers.«arxiv-2507.18765».nontrivialNonneg`, `Papers.«arxiv-2507.18765».posOrthant`, with
  membership and inclusion lemmas.
- Delay-dependent fecundity growth rate and mature survival regularity hypothesis `(H)`:
  `Papers.«arxiv-2507.18765».growthRate`, `Papers.«arxiv-2507.18765».IsMatureSurvival`, together
  with positivity, strict monotonicity, asymptotic limits, and boundary monotonicity on `[0, ∞)`.
- Mature and immature survival functions: `Papers.«arxiv-2507.18765».bevHoltSurv`,
  `Papers.«arxiv-2507.18765».rickerSurv`, `Papers.«arxiv-2507.18765».constImmatureSurv`,
  `Papers.«arxiv-2507.18765».constImmatureSurvNat`, `Papers.«arxiv-2507.18765».mConstReal`,
  `Papers.«arxiv-2507.18765».mConst`, `Papers.«arxiv-2507.18765».bhImmSurv`,
  `Papers.«arxiv-2507.18765».bhImmRate`, and `Papers.«arxiv-2507.18765».rickerCohortStep`.
- Autonomous delay operators and canonical orbits: `Papers.«arxiv-2507.18765».delayStep`,
  `Papers.«arxiv-2507.18765».delayOrbitOf`, `Papers.«arxiv-2507.18765».constDelayStep`,
  `Papers.«arxiv-2507.18765».bhConstStep`, `Papers.«arxiv-2507.18765».rickerConstStep`,
  `Papers.«arxiv-2507.18765».bhBHStep`, and the stage-structured
  `Papers.«arxiv-2507.18765».rickerRickerMap` with its delay-recurrence reduction
  `Papers.«arxiv-2507.18765».rickerRickerMap_iterate_zero`.
- Closed-form positive equilibria and fixed-point characterizations:
  `Papers.«arxiv-2507.18765».bhConstEquil`, `Papers.«arxiv-2507.18765».bhConstEquilReal`,
  `Papers.«arxiv-2507.18765».rickerConstEquil`, `Papers.«arxiv-2507.18765».bhBHA0`,
  `Papers.«arxiv-2507.18765».bhBHA1`, `Papers.«arxiv-2507.18765».bhBHA2`,
  `Papers.«arxiv-2507.18765».bhBHEquil`.

## Source correspondence

Corresponds to `arXiv:2507.18765v2`, Sections 2–4:
- `\eqref{delay2star}`: `delayStep`, `delayOrbitOf`, `nonnegOrthant`.
- `\eqref{eq:H}`: `IsMatureSurvival`.
- `\eqref{eq:growth}`: `growthRate`.
- `\eqref{EqmainT1}` and `\eqref{eq:mtaugen}`: `delayStep`, `delayOrbitOf`, `mConst`, `bhImmRate`.
- `\eqref{eqn:BHmatsurvival}`: `bevHoltSurv`.
- `\eqref{eqn:Rmatsurvival}`: `rickerSurv`.
- `\eqref{eqn:constantimmature}`: `constImmatureSurv`, `constImmatureSurvNat`.
- `\eqref{eq:BHimmsurvival}`: `bhImmSurv`.
- `\eqref{eqn:RickerRicker}`: `rickerCohortStep`, `rickerRickerMap`, `rickerRickerMap_iterate_zero`.
- `\eqref{eq:A}`: `nontrivialNonneg`, `mConst_pos`.
- `\eqref{EqT1C1}` and `\eqref{eq:mtau}`: `constDelayStep`, `mConst`, `mConstReal`.
- `\eqref{EqT1BH}` and `\eqref{T1C1Nstar}`: `bhConstStep`, `bhConstEquil`, `bhConstEquilReal`.
- `\eqref{EqT1R}` and `\eqref{eq:q}`: `rickerConstStep`, `rickerConstEquil`.
- `\eqref{EqT2BH}`, `\eqref{eq:mtaudenBH}`, `\eqref{IniC2}`, and `\eqref{eq:NstarDBH}`:
  `bhBHStep`, `bhImmRate`, `nontrivialNonneg`, `bhBHA0`, `bhBHA1`, `bhBHA2`, `bhBHEquil`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2507_18765

/-! ### 1. State spaces on `Fin (τ + 1) → ℝ` -/

section StateSpaces

/-- Nonnegative orthant in the delay history space `Fin (τ + 1) → ℝ`. -/
def nonnegOrthant (τ : ℕ) : Set (Fin (τ + 1) → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional characterization of `nonnegOrthant`. -/
theorem nonnegOrthant_def (τ : ℕ) :
    nonnegOrthant τ = {x : Fin (τ + 1) → ℝ | ∀ i, 0 ≤ x i} := rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {τ : ℕ} {x : Fin (τ + 1) → ℝ} :
    x ∈ nonnegOrthant τ ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- Zero vector belongs to `nonnegOrthant τ`. -/
theorem zero_mem_nonnegOrthant (τ : ℕ) : (0 : Fin (τ + 1) → ℝ) ∈ nonnegOrthant τ :=
  fun _ ↦ le_rfl

/-- Product-interval representation of `nonnegOrthant τ` on `[0, ∞)`. -/
theorem nonnegOrthant_eq_pi (τ : ℕ) :
    nonnegOrthant τ = Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ici (0 : ℝ) := by
  ext x
  simp only [mem_nonnegOrthant_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left]

/-- Nontrivial nonnegative orthant in `Fin (τ + 1) → ℝ`: all coordinates are nonnegative and at
least one coordinate is strictly positive. -/
def nontrivialNonneg (τ : ℕ) : Set (Fin (τ + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∃ i, 0 < x i}

/-- Definitional characterization of `nontrivialNonneg`. -/
theorem nontrivialNonneg_def (τ : ℕ) :
    nontrivialNonneg τ = {x : Fin (τ + 1) → ℝ | (∀ i, 0 ≤ x i) ∧ ∃ i, 0 < x i} := rfl

@[simp, grind =]
theorem mem_nontrivialNonneg_iff {τ : ℕ} {x : Fin (τ + 1) → ℝ} :
    x ∈ nontrivialNonneg τ ↔ (∀ i, 0 ≤ x i) ∧ ∃ i, 0 < x i := Iff.rfl

/-- Strictly positive orthant in the delay history space `Fin (τ + 1) → ℝ`. -/
def posOrthant (τ : ℕ) : Set (Fin (τ + 1) → ℝ) :=
  {x | ∀ i, 0 < x i}

/-- Definitional characterization of `posOrthant`. -/
theorem posOrthant_def (τ : ℕ) :
    posOrthant τ = {x : Fin (τ + 1) → ℝ | ∀ i, 0 < x i} := rfl

@[simp, grind =]
theorem mem_posOrthant_iff {τ : ℕ} {x : Fin (τ + 1) → ℝ} :
    x ∈ posOrthant τ ↔ ∀ i, 0 < x i := Iff.rfl

/-- Product-interval representation of `posOrthant τ` on `(0, ∞)`. -/
theorem posOrthant_eq_pi (τ : ℕ) :
    posOrthant τ = Set.pi Set.univ fun _ : Fin (τ + 1) ↦ Set.Ioi (0 : ℝ) := by
  ext x
  simp only [mem_posOrthant_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left]

/-- Every strictly positive history vector is nontrivial nonnegative. -/
theorem posOrthant_subset_nontrivialNonneg (τ : ℕ) :
    posOrthant τ ⊆ nontrivialNonneg τ := by
  intro x hx
  exact ⟨fun i ↦ (hx i).le, ⟨0, hx 0⟩⟩

/-- Every nontrivial nonnegative history vector lies in the nonnegative orthant. -/
theorem nontrivialNonneg_subset_nonnegOrthant (τ : ℕ) :
    nontrivialNonneg τ ⊆ nonnegOrthant τ := by
  intro x hx
  exact hx.1

/-- Every strictly positive history vector lies in the nonnegative orthant. -/
theorem posOrthant_subset_nonnegOrthant (τ : ℕ) :
    posOrthant τ ⊆ nonnegOrthant τ :=
  (posOrthant_subset_nontrivialNonneg τ).trans (nontrivialNonneg_subset_nonnegOrthant τ)

end StateSpaces

/-! ### 2. Growth rate and mature survival hypothesis `(H)` -/

section GrowthAndMatureHypothesis

/-- Delay-dependent fecundity growth rate $g(\tau) = a - b e^{-K(\tau + 1)}$. -/
noncomputable def growthRate (a b K : ℝ) (τ : ℝ) : ℝ :=
  a - b * Real.exp (-K * (τ + 1))

/-- Definitional characterization of `growthRate`. -/
theorem growthRate_def (a b K τ : ℝ) :
    growthRate a b K τ = a - b * Real.exp (-K * (τ + 1)) := rfl

@[simp, grind =]
theorem growthRate_apply (a b K τ : ℝ) :
    growthRate a b K τ = a - b * Real.exp (-K * (τ + 1)) := rfl

/-- Positivity of `growthRate a b K τ` for `τ ≥ 0` when `0 ≤ b`, `0 < K`, and
`b * Real.exp (-K) < a`. -/
theorem growthRate_pos_of_nonneg {a b K : ℝ} (hb : 0 ≤ b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < growthRate a b K τ := by
  have hexp : Real.exp (-K * (τ + 1)) ≤ Real.exp (-K) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmul : b * Real.exp (-K * (τ + 1)) ≤ b * Real.exp (-K) :=
    mul_le_mul_of_nonneg_left hexp hb
  rw [growthRate_apply]
  linarith

/-- Positivity of `growthRate a b K τ` for `τ ≥ 0` when `0 < b`, `0 < K`, and
`b * Real.exp (-K) < a`. -/
theorem growthRate_pos {a b K : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < growthRate a b K τ :=
  growthRate_pos_of_nonneg hb.le hK hab hτ

/-- Positivity of `growthRate a b K τ` at natural delays `τ : ℕ`. -/
theorem growthRate_pos_nat {a b K : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) (τ : ℕ) :
    0 < growthRate a b K τ :=
  growthRate_pos hb hK hab (Nat.cast_nonneg τ)

/-- Strict monotonicity of `growthRate a b K` on `ℝ` when `0 < b` and `0 < K`. -/
theorem growthRate_strictMono {a b K : ℝ} (hb : 0 < b) (hK : 0 < K) :
    StrictMono (growthRate a b K) := by
  intro τ₁ τ₂ hτ
  have hexp : Real.exp (-K * (τ₂ + 1)) < Real.exp (-K * (τ₁ + 1)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hmul : b * Real.exp (-K * (τ₂ + 1)) < b * Real.exp (-K * (τ₁ + 1)) :=
    mul_lt_mul_of_pos_left hexp hb
  simp only [growthRate_apply]
  linarith

/-- Strict monotonicity of `growthRate a b K` on `[0, ∞)` when `0 < b` and `0 < K`. -/
theorem growthRate_strictMonoOn {a b K : ℝ} (hb : 0 < b) (hK : 0 < K) :
    StrictMonoOn (growthRate a b K) (Set.Ici 0) :=
  (growthRate_strictMono hb hK).strictMonoOn (Set.Ici 0)

/-- Upper bound `growthRate a b K τ < a` when `0 < b`. -/
theorem growthRate_lt_self {a b K : ℝ} (hb : 0 < b) (τ : ℝ) :
    growthRate a b K τ < a := by
  rw [growthRate_apply]
  linarith [mul_pos hb (Real.exp_pos (-K * (τ + 1)))]

/-- Asymptotic limit `growthRate a b K τ → a` as `τ → ∞` when `0 < K`. -/
theorem tendsto_growthRate_atTop (a b : ℝ) {K : ℝ} (hK : 0 < K) :
    Tendsto (growthRate a b K) atTop (𝓝 a) := by
  have hlin : Tendsto (fun τ : ℝ ↦ -K * (τ + 1)) atTop atBot := by
    refine tendsto_atBot.mpr fun M ↦ ?_
    refine Filter.eventually_atTop.mpr ⟨(-M) / K, fun τ hτ ↦ ?_⟩
    have hKτ : -M ≤ K * τ := (div_le_iff₀' hK).mp hτ
    linarith
  have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-K * (τ + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  change Tendsto (fun τ : ℝ ↦ a - b * Real.exp (-K * (τ + 1))) atTop (𝓝 a)
  simpa only [mul_zero, sub_zero] using
    (tendsto_const_nhds (x := a)).sub (hexp.const_mul b)

/-- Derivative of `growthRate a b K` at any `τ : ℝ`. -/
theorem hasDerivAt_growthRate (a b K τ : ℝ) :
    HasDerivAt (growthRate a b K) (b * K * Real.exp (-K * (τ + 1))) τ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 τ := (hasDerivAt_id τ).add_const 1
  have hlin : HasDerivAt (fun t : ℝ ↦ -K * (t + 1)) (-K) τ := by
    simpa using h1.const_mul (-K)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-K * (t + 1)))
      (Real.exp (-K * (τ + 1)) * (-K)) τ :=
    (Real.hasDerivAt_exp _).comp τ hlin
  have hsub : HasDerivAt (fun t : ℝ ↦ a - b * Real.exp (-K * (t + 1)))
      (-(b * (Real.exp (-K * (τ + 1)) * (-K)))) τ :=
    (hexp.const_mul b).const_sub a
  exact hsub.congr_deriv (by ring)

/-- Regularity and monotonicity hypothesis `(H)` for the mature survival function $p$:
$p \in C^1([0, \infty), [0, 1])$, $p$ is strictly decreasing on $(0, \infty)$, and
$\lim_{x \to \infty} p(x) = 0$. -/
def IsMatureSurvival (p : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 p (Set.Ici 0) ∧
    (∀ x ≥ 0, 0 ≤ p x ∧ p x ≤ 1) ∧
    StrictAntiOn p (Set.Ioi 0) ∧
    Tendsto p atTop (𝓝 0)

/-- Definitional characterization of `IsMatureSurvival`. -/
theorem isMatureSurvival_def (p : ℝ → ℝ) :
    IsMatureSurvival p =
      (ContDiffOn ℝ 1 p (Set.Ici 0) ∧
        (∀ x ≥ 0, 0 ≤ p x ∧ p x ≤ 1) ∧
        StrictAntiOn p (Set.Ioi 0) ∧
        Tendsto p atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isMatureSurvival_iff {p : ℝ → ℝ} :
    IsMatureSurvival p ↔
      ContDiffOn ℝ 1 p (Set.Ici 0) ∧
        (∀ x ≥ 0, 0 ≤ p x ∧ p x ≤ 1) ∧
        StrictAntiOn p (Set.Ioi 0) ∧
        Tendsto p atTop (𝓝 0) := Iff.rfl

/-- Extract $C^1$ regularity on `[0, ∞)` from `IsMatureSurvival`. -/
theorem IsMatureSurvival.contDiffOn {p : ℝ → ℝ} (hp : IsMatureSurvival p) :
    ContDiffOn ℝ 1 p (Set.Ici 0) := hp.1

/-- Continuity of `p` on `[0, ∞)` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.continuousOn {p : ℝ → ℝ} (hp : IsMatureSurvival p) :
    ContinuousOn p (Set.Ici 0) := hp.1.continuousOn

/-- Nonnegativity of `p x` for `x ≥ 0` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.nonneg {p : ℝ → ℝ} (hp : IsMatureSurvival p) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ p x := (hp.2.1 x hx).1

/-- Upper bound `p x ≤ 1` for `x ≥ 0` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.le_one {p : ℝ → ℝ} (hp : IsMatureSurvival p) {x : ℝ} (hx : 0 ≤ x) :
    p x ≤ 1 := (hp.2.1 x hx).2

/-- Strict antitonicity of `p` on `(0, ∞)` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.strictAntiOn_Ioi {p : ℝ → ℝ} (hp : IsMatureSurvival p) :
    StrictAntiOn p (Set.Ioi 0) := hp.2.2.1

/-- Asymptotic limit `p x → 0` as `x → ∞` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.tendsto_atTop {p : ℝ → ℝ} (hp : IsMatureSurvival p) :
    Tendsto p atTop (𝓝 0) := hp.2.2.2

/-- Strict antitonicity extends from `(0, ∞)` to `[0, ∞)` by continuity at `0`. -/
theorem IsMatureSurvival.strictAntiOn_Ici {p : ℝ → ℝ} (hp : IsMatureSurvival p) :
    StrictAntiOn p (Set.Ici 0) := by
  intro x hx y _ hxy
  rcases lt_or_eq_of_le hx with hx_pos | rfl
  · exact hp.2.2.1 hx_pos (hx_pos.trans hxy) hxy
  · have hy_pos : (0 : ℝ) < y := hxy
    have hz_pos : 0 < y / 2 := half_pos hy_pos
    have hz_lt : y / 2 < y := half_lt_self hy_pos
    have hpy_lt : p y < p (y / 2) := hp.2.2.1 hz_pos hy_pos hz_lt
    have hcont0 : ContinuousWithinAt p (Set.Ici 0) 0 :=
      hp.continuousOn 0 (Set.mem_Ici.mpr le_rfl)
    have htend : Tendsto p (𝓝[Set.Ioi 0] 0) (𝓝 (p 0)) :=
      hcont0.mono Set.Ioi_subset_Ici_self
    have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hev : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0, p (y / 2) ≤ p t := by
      have hIio : Set.Iio (y / 2) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hz_pos
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIio] with t ht_pos ht_lt
      exact (hp.2.2.1 ht_pos hz_pos ht_lt).le
    exact hpy_lt.trans_le (ge_of_tendsto htend hev)

/-- Nonincreasing property of `p` on `[0, ∞)` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.antitoneOn_Ici {p : ℝ → ℝ} (hp : IsMatureSurvival p) :
    AntitoneOn p (Set.Ici 0) :=
  hp.strictAntiOn_Ici.antitoneOn

/-- Strict positivity `0 < p x` for every `x ≥ 0` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.pos {p : ℝ → ℝ} (hp : IsMatureSurvival p) {x : ℝ} (hx : 0 ≤ x) :
    0 < p x := by
  have hx1 : x + 1 ∈ Set.Ici (0 : ℝ) := by change 0 ≤ x + 1; linarith
  have hlt : p (x + 1) < p x := hp.strictAntiOn_Ici hx hx1 (lt_add_one x)
  exact (hp.nonneg (by linarith)).trans_lt hlt

/-- Value bound `p x ≤ p 0` for all `x ≥ 0` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.le_eval_zero {p : ℝ → ℝ} (hp : IsMatureSurvival p) {x : ℝ} (hx : 0 ≤ x) :
    p x ≤ p 0 :=
  hp.antitoneOn_Ici (Set.mem_Ici.mpr le_rfl) hx hx

/-- Strict inequality `p x < p 0` for all `x > 0` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.lt_eval_zero {p : ℝ → ℝ} (hp : IsMatureSurvival p) {x : ℝ} (hx : 0 < x) :
    p x < p 0 :=
  hp.strictAntiOn_Ici (Set.mem_Ici.mpr le_rfl) hx.le hx

/-- Strict positivity `0 < p 0` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.eval_zero_pos {p : ℝ → ℝ} (hp : IsMatureSurvival p) :
    0 < p 0 :=
  hp.pos le_rfl

/-- Upper bound `p 0 ≤ 1` under `IsMatureSurvival p`. -/
theorem IsMatureSurvival.eval_zero_le_one {p : ℝ → ℝ} (hp : IsMatureSurvival p) :
    p 0 ≤ 1 :=
  hp.le_one le_rfl

end GrowthAndMatureHypothesis

/-! ### 3. Mature and immature survival functions and recruitment rates -/

section SurvivalFunctions

/-- Beverton–Holt mature survival probability $p(x) = \frac{1}{1 + \alpha + \beta x}$. -/
noncomputable def bevHoltSurv (α β x : ℝ) : ℝ :=
  1 / (1 + α + β * x)

/-- Definitional characterization of `bevHoltSurv`. -/
theorem bevHoltSurv_def (α β x : ℝ) :
    bevHoltSurv α β x = 1 / (1 + α + β * x) := rfl

@[simp, grind =]
theorem bevHoltSurv_apply (α β x : ℝ) :
    bevHoltSurv α β x = 1 / (1 + α + β * x) := rfl

/-- Value of the Beverton–Holt mature survival function at zero density. -/
theorem bevHoltSurv_zero (α β : ℝ) :
    bevHoltSurv α β 0 = 1 / (1 + α) := by
  simp

/-- Positivity of `bevHoltSurv α β x` on `[0, ∞)` when `0 < α` and `0 ≤ β`. -/
theorem bevHoltSurv_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {x : ℝ} (hx : 0 ≤ x) :
    0 < bevHoltSurv α β x := by
  rw [bevHoltSurv_apply]
  have hden : 0 < 1 + α + β * x := by nlinarith
  positivity

/-- Strict upper bound `bevHoltSurv α β x < 1` on `[0, ∞)` when `0 < α` and `0 < β`. -/
theorem bevHoltSurv_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) :
    bevHoltSurv α β x < 1 := by
  rw [bevHoltSurv_apply]
  have hden : 1 < 1 + α + β * x := by nlinarith
  exact (div_lt_one (by linarith)).mpr hden

/-- Continuity of `bevHoltSurv α β` at `0` when `0 < α`. -/
theorem continuousAt_bevHoltSurv_zero {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ContinuousAt (bevHoltSurv α β) 0 := by
  have hden : (1 + α + β * (0 : ℝ)) ≠ 0 := by linarith
  have hlin : ContinuousAt (fun x : ℝ ↦ 1 + α + β * x) 0 :=
    (continuousAt_const.add continuousAt_const).add (continuousAt_const.mul continuousAt_id)
  have hfun : bevHoltSurv α β = fun x : ℝ ↦ (1 + α + β * x)⁻¹ :=
    funext fun x ↦ one_div (1 + α + β * x)
  rw [hfun]
  exact hlin.inv₀ hden

/-- Derivative of `bevHoltSurv α β` away from the denominator singularity. -/
theorem hasDerivAt_bevHoltSurv {α β x : ℝ} (hden : 1 + α + β * x ≠ 0) :
    HasDerivAt (bevHoltSurv α β) (-β / (1 + α + β * x) ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ β * t) β x := by simpa using (hasDerivAt_id x).const_mul β
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + α + β * t) β x := by
    simpa using h1.const_add (1 + α)
  have hinv := hlin.fun_inv hden
  have hfun : (fun t : ℝ ↦ (1 + α + β * t)⁻¹) = bevHoltSurv α β :=
    funext fun t ↦ (one_div (1 + α + β * t)).symm
  rw [hfun] at hinv
  exact hinv.congr_deriv (by ring)

/-- Verification that `bevHoltSurv α β` satisfies hypothesis `(H)` when `0 < α` and `0 < β`. -/
theorem isMatureSurvival_bevHoltSurv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMatureSurvival (bevHoltSurv α β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : ContDiffOn ℝ 1 (fun x : ℝ ↦ 1 + α + β * x) (Set.Ici 0) :=
      (contDiffOn_const.add contDiffOn_const).add (contDiffOn_const.mul contDiffOn_id)
    have hne : ∀ x ∈ Set.Ici (0 : ℝ), 1 + α + β * x ≠ 0 := fun x hx ↦ by
      have hx' : 0 ≤ x := hx
      nlinarith
    have hfun : bevHoltSurv α β = fun x : ℝ ↦ (1 + α + β * x)⁻¹ :=
      funext fun x ↦ one_div (1 + α + β * x)
    rw [hfun]
    exact hlin.inv hne
  · intro x hx
    exact ⟨(bevHoltSurv_pos hα hβ.le hx).le, (bevHoltSurv_lt_one hα hβ hx).le⟩
  · intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hdenx : 0 < 1 + α + β * x := by nlinarith
    have hdeny : 0 < 1 + α + β * y := by nlinarith
    simp only [bevHoltSurv_apply]
    exact one_div_lt_one_div_of_lt hdenx (by nlinarith)
  · have hlin : Tendsto (fun x : ℝ ↦ 1 + α + β * x) atTop atTop := by
      refine tendsto_atTop.mpr fun M ↦ ?_
      refine Filter.eventually_atTop.mpr ⟨(M - 1 - α) / β, fun x hx ↦ ?_⟩
      have hβx : M - 1 - α ≤ β * x := (div_le_iff₀' hβ).mp hx
      linarith
    have hfun : bevHoltSurv α β = fun x : ℝ ↦ (1 + α + β * x)⁻¹ :=
      funext fun x ↦ one_div (1 + α + β * x)
    rw [hfun]
    exact tendsto_inv_atTop_zero.comp hlin

/-- Strict monotonicity of `x ↦ bevHoltSurv α β x * x` on `[0, ∞)` when `0 < α` and `0 < β`. -/
theorem bevHoltSurv_mul_id_strictMonoOn {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fun x ↦ bevHoltSurv α β x * x) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hdenx : 0 < 1 + α + β * x := by nlinarith
  have hdeny : 0 < 1 + α + β * y := by nlinarith
  simp only [bevHoltSurv_apply, one_div_mul_eq_div]
  rw [div_lt_div_iff₀ hdenx hdeny]
  nlinarith

/-- Ricker mature survival probability $p(x) = e^{-\alpha - \beta x}$. -/
noncomputable def rickerSurv (α β x : ℝ) : ℝ :=
  Real.exp (-α - β * x)

/-- Definitional characterization of `rickerSurv`. -/
theorem rickerSurv_def (α β x : ℝ) :
    rickerSurv α β x = Real.exp (-α - β * x) := rfl

@[simp, grind =]
theorem rickerSurv_apply (α β x : ℝ) :
    rickerSurv α β x = Real.exp (-α - β * x) := rfl

/-- Value of the Ricker mature survival function at zero density. -/
theorem rickerSurv_zero (α β : ℝ) :
    rickerSurv α β 0 = Real.exp (-α) := by
  simp

/-- Strict positivity of `rickerSurv α β x` everywhere. -/
theorem rickerSurv_pos (α β x : ℝ) :
    0 < rickerSurv α β x :=
  Real.exp_pos _

/-- Strict upper bound `rickerSurv α β x < 1` on `[0, ∞)` when `0 < α` and `0 < β`. -/
theorem rickerSurv_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) :
    rickerSurv α β x < 1 := by
  rw [rickerSurv_apply, Real.exp_lt_one_iff]
  nlinarith

/-- Continuity of `rickerSurv α β` at `0`. -/
theorem continuousAt_rickerSurv_zero (α β : ℝ) :
    ContinuousAt (rickerSurv α β) 0 := by
  have hlin : ContinuousAt (fun x : ℝ ↦ -α - β * x) 0 :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  change ContinuousAt (fun x : ℝ ↦ Real.exp (-α - β * x)) 0
  exact Real.continuous_exp.continuousAt.comp hlin

/-- Derivative of `rickerSurv α β` at any `x : ℝ`. -/
theorem hasDerivAt_rickerSurv (α β x : ℝ) :
    HasDerivAt (rickerSurv α β) (-β * Real.exp (-α - β * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ β * t) β x := by simpa using (hasDerivAt_id x).const_mul β
  have hlin : HasDerivAt (fun t : ℝ ↦ -α - β * t) (-β) x := by
    simpa using h1.const_sub (-α)
  have hexp := (Real.hasDerivAt_exp _).comp x hlin
  change HasDerivAt (fun t : ℝ ↦ Real.exp (-α - β * t)) _ x at hexp
  exact hexp.congr_deriv (by ring)

/-- Verification that `rickerSurv α β` satisfies hypothesis `(H)` when `0 < α` and `0 < β`. -/
theorem isMatureSurvival_rickerSurv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMatureSurvival (rickerSurv α β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : ContDiff ℝ 1 (fun x : ℝ ↦ -α - β * x) :=
      contDiff_const.sub (contDiff_const.mul contDiff_id)
    exact (Real.contDiff_exp.comp hlin).contDiffOn
  · intro x hx
    exact ⟨(rickerSurv_pos α β x).le, (rickerSurv_lt_one hα hβ hx).le⟩
  · intro x _ y _ hxy
    simp only [rickerSurv_apply, Real.exp_lt_exp]
    nlinarith
  · have hlin : Tendsto (fun x : ℝ ↦ -α - β * x) atTop atBot := by
      refine tendsto_atBot.mpr fun M ↦ ?_
      refine Filter.eventually_atTop.mpr ⟨(-M - α) / β, fun x hx ↦ ?_⟩
      have hβx : -M - α ≤ β * x := (div_le_iff₀' hβ).mp hx
      linarith
    change Tendsto (fun x : ℝ ↦ Real.exp (-α - β * x)) atTop (𝓝 0)
    exact Real.tendsto_exp_atBot.comp hlin

/-- Uniform upper bound `rickerSurv α β x * x ≤ Real.exp (-α - 1) / β` for `x : ℝ`. -/
theorem rickerSurv_mul_id_le (α : ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    rickerSurv α β x * x ≤ Real.exp (-α - 1) / β := by
  have hexp_bound := Real.add_one_le_exp (β * x - 1)
  have hbx : β * x ≤ Real.exp (β * x - 1) := by linarith
  have hmul : β * (Real.exp (-α - β * x) * x) ≤ Real.exp (-α - 1) := by
    calc β * (Real.exp (-α - β * x) * x)
        = Real.exp (-α - β * x) * (β * x) := by ring
      _ ≤ Real.exp (-α - β * x) * Real.exp (β * x - 1) :=
          mul_le_mul_of_nonneg_left hbx (Real.exp_pos _).le
      _ = Real.exp ((-α - β * x) + (β * x - 1)) := (Real.exp_add _ _).symm
      _ = Real.exp (-α - 1) := by ring_nf
  rw [rickerSurv_apply]
  exact (le_div_iff₀' hβ).mpr hmul

/-- Real-delayed constant immature survival probability $\overline{p}^{\tau + 1}$. -/
noncomputable def constImmatureSurv (pBar : ℝ) (τ : ℝ) : ℝ :=
  pBar ^ (τ + 1)

/-- Definitional characterization of `constImmatureSurv`. -/
theorem constImmatureSurv_def (pBar τ : ℝ) :
    constImmatureSurv pBar τ = pBar ^ (τ + 1) := rfl

@[simp, grind =]
theorem constImmatureSurv_apply (pBar τ : ℝ) :
    constImmatureSurv pBar τ = pBar ^ (τ + 1) := rfl

/-- Positivity of `constImmatureSurv pBar τ` when `0 < pBar`. -/
theorem constImmatureSurv_pos {pBar : ℝ} (hp : 0 < pBar) (τ : ℝ) :
    0 < constImmatureSurv pBar τ :=
  Real.rpow_pos_of_pos hp _

/-- Strict upper bound `constImmatureSurv pBar τ < 1` for `0 < pBar < 1` and `0 ≤ τ`. -/
theorem constImmatureSurv_lt_one {pBar : ℝ} (hp0 : 0 < pBar) (hp1 : pBar < 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    constImmatureSurv pBar τ < 1 :=
  Real.rpow_lt_one hp0.le hp1 (by linarith)

/-- Natural-delayed constant immature survival probability $\overline{p}^{\tau + 1}$. -/
noncomputable def constImmatureSurvNat (pBar : ℝ) (τ : ℕ) : ℝ :=
  pBar ^ (τ + 1)

/-- Definitional characterization of `constImmatureSurvNat`. -/
theorem constImmatureSurvNat_def (pBar : ℝ) (τ : ℕ) :
    constImmatureSurvNat pBar τ = pBar ^ (τ + 1) := rfl

@[simp, grind =]
theorem constImmatureSurvNat_apply (pBar : ℝ) (τ : ℕ) :
    constImmatureSurvNat pBar τ = pBar ^ (τ + 1) := rfl

/-- Compatibility between natural and real powers for `constImmatureSurvNat`. -/
theorem constImmatureSurvNat_eq (pBar : ℝ) (τ : ℕ) :
    constImmatureSurvNat pBar τ = constImmatureSurv pBar τ := by
  rw [constImmatureSurvNat_apply, constImmatureSurv_apply, ← Real.rpow_natCast pBar (τ + 1)]
  congr 1
  push_cast
  ring

/-- Positivity of `constImmatureSurvNat pBar τ` when `0 < pBar`. -/
theorem constImmatureSurvNat_pos {pBar : ℝ} (hp : 0 < pBar) (τ : ℕ) :
    0 < constImmatureSurvNat pBar τ :=
  pow_pos hp (τ + 1)

/-- Strict upper bound `constImmatureSurvNat pBar τ < 1` for `0 < pBar < 1`. -/
theorem constImmatureSurvNat_lt_one {pBar : ℝ} (hp0 : 0 < pBar) (hp1 : pBar < 1) (τ : ℕ) :
    constImmatureSurvNat pBar τ < 1 :=
  pow_lt_one₀ hp0.le hp1 (Nat.succ_ne_zero τ)

/-- Real-delay immature recruitment coefficient
$m(\tau) = g(\tau)\,\overline{p}^{\tau + 1}$ in Scenario (i). -/
noncomputable def mConstReal (a b K pBar : ℝ) (τ : ℝ) : ℝ :=
  growthRate a b K τ * pBar ^ (τ + 1)

/-- Definitional characterization of `mConstReal`. -/
theorem mConstReal_def (a b K pBar τ : ℝ) :
    mConstReal a b K pBar τ = growthRate a b K τ * pBar ^ (τ + 1) := rfl

@[simp, grind =]
theorem mConstReal_apply (a b K pBar τ : ℝ) :
    mConstReal a b K pBar τ = growthRate a b K τ * pBar ^ (τ + 1) := rfl

/-- Positivity of `mConstReal a b K pBar τ` for `τ ≥ 0`. -/
theorem mConstReal_pos {a b K pBar : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) (hp : 0 < pBar) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < mConstReal a b K pBar τ :=
  mul_pos (growthRate_pos hb hK hab hτ) (Real.rpow_pos_of_pos hp _)

/-- Asymptotic extinction limit `mConstReal a b K pBar τ → 0` as `τ → ∞` when `0 < K` and
`0 < pBar < 1`. -/
theorem tendsto_mConstReal_atTop (a b : ℝ) {K pBar : ℝ} (hK : 0 < K)
    (hp0 : 0 < pBar) (hp1 : pBar < 1) :
    Tendsto (mConstReal a b K pBar) atTop (𝓝 0) := by
  have hg := tendsto_growthRate_atTop a b hK
  have hlog : Real.log pBar < 0 := Real.log_neg hp0 hp1
  have hexp_arg : Tendsto (fun τ : ℝ ↦ Real.log pBar * (τ + 1)) atTop atBot := by
    refine tendsto_atBot.mpr fun M ↦ ?_
    refine Filter.eventually_atTop.mpr ⟨M / Real.log pBar, fun τ hτ ↦ ?_⟩
    have hmul : τ * Real.log pBar ≤ M := (div_le_iff_of_neg hlog).mp hτ
    linarith
  have hp_tend : Tendsto (fun τ : ℝ ↦ pBar ^ (τ + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ ↦ Real.exp (Real.log pBar * (τ + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hexp_arg
    refine h1.congr fun τ ↦ ?_
    rw [Real.rpow_def_of_pos hp0]
  change Tendsto (fun τ : ℝ ↦ growthRate a b K τ * pBar ^ (τ + 1)) atTop (𝓝 0)
  simpa only [mul_zero] using hg.mul hp_tend

/-- Natural-delay immature recruitment coefficient
$m(\tau) = g(\tau)\,\overline{p}^{\tau + 1}$ in Scenario (i). -/
noncomputable def mConst (a b K pBar : ℝ) (τ : ℕ) : ℝ :=
  growthRate a b K τ * pBar ^ (τ + 1)

/-- Definitional characterization of `mConst`. -/
theorem mConst_def (a b K pBar : ℝ) (τ : ℕ) :
    mConst a b K pBar τ = growthRate a b K τ * pBar ^ (τ + 1) := rfl

@[simp, grind =]
theorem mConst_apply (a b K pBar : ℝ) (τ : ℕ) :
    mConst a b K pBar τ = growthRate a b K τ * pBar ^ (τ + 1) := rfl

/-- Compatibility between `mConst` and `mConstReal` at natural delays `τ : ℕ`. -/
theorem mConst_eq_mConstReal (a b K : ℝ) {pBar : ℝ} (hp : 0 < pBar) (τ : ℕ) :
    mConst a b K pBar τ = mConstReal a b K pBar τ := by
  have hp0 : 0 ≤ pBar := hp.le
  rw [mConst_apply, mConstReal_apply, ← Real.rpow_natCast pBar (τ + 1)]
  congr 2
  push_cast
  ring

/-- Positivity of `mConst a b K pBar τ`. -/
theorem mConst_pos {a b K pBar : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hab : b * Real.exp (-K) < a) (hp : 0 < pBar) (τ : ℕ) :
    0 < mConst a b K pBar τ :=
  mul_pos (growthRate_pos_nat hb hK hab τ) (pow_pos hp (τ + 1))

/-- Beverton–Holt cohort-density-dependent immature survival fraction $\widetilde{p}(\tau, x)$.
-/
noncomputable def bhImmSurv (a b K D C : ℝ) (τ : ℕ) (x : ℝ) : ℝ :=
  D / (D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x)

/-- Definitional characterization of `bhImmSurv`. -/
theorem bhImmSurv_def (a b K D C : ℝ) (τ : ℕ) (x : ℝ) :
    bhImmSurv a b K D C τ x =
      D / (D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x) :=
  rfl

@[simp, grind =]
theorem bhImmSurv_apply (a b K D C : ℝ) (τ : ℕ) (x : ℝ) :
    bhImmSurv a b K D C τ x =
      D / (D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x) :=
  rfl

/-- Beverton–Holt cohort-density-dependent immature recruitment rate
$m(\tau, x) = \widetilde{p}(\tau, x)\,g(\tau)$. -/
noncomputable def bhImmRate (a b K D C : ℝ) (τ : ℕ) (x : ℝ) : ℝ :=
  bhImmSurv a b K D C τ x * growthRate a b K τ

/-- Definitional characterization of `bhImmRate`. -/
theorem bhImmRate_def (a b K D C : ℝ) (τ : ℕ) (x : ℝ) :
    bhImmRate a b K D C τ x = bhImmSurv a b K D C τ x * growthRate a b K τ := rfl

@[simp, grind =]
theorem bhImmRate_apply (a b K D C : ℝ) (τ : ℕ) (x : ℝ) :
    bhImmRate a b K D C τ x = bhImmSurv a b K D C τ x * growthRate a b K τ := rfl

/-- Positivity of the Beverton–Holt immature denominator on `[0, ∞)`. -/
theorem bhImmDenom_pos {a b K D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (τ : ℕ)
    (hg : 0 ≤ growthRate a b K τ) {x : ℝ} (hx : 0 ≤ x) :
    0 < D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x := by
  have hpow : 1 < (1 + D) ^ (τ + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero τ)
  have hterm1 : 0 < D * (1 + D) ^ (τ + 1) := mul_pos hD (by linarith)
  have hterm2 : 0 ≤ ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hC) hg) hx
  linarith

/-- Value of `bhImmSurv` at `x = 0` when `0 < D`. -/
theorem bhImmSurv_zero (a b K : ℝ) {D : ℝ} (hD : 0 < D) (C : ℝ) (τ : ℕ) :
    bhImmSurv a b K D C τ 0 = 1 / (1 + D) ^ (τ + 1) := by
  have hpow : (1 + D) ^ (τ + 1) ≠ 0 := (pow_pos (by linarith) (τ + 1)).ne'
  rw [bhImmSurv_apply]
  simp only [mul_zero, add_zero]
  field_simp [hD.ne', hpow]

/-- Value of `bhImmRate` at `x = 0` when `0 < D`. -/
theorem bhImmRate_zero (a b K : ℝ) {D : ℝ} (hD : 0 < D) (C : ℝ) (τ : ℕ) :
    bhImmRate a b K D C τ 0 = growthRate a b K τ / (1 + D) ^ (τ + 1) := by
  rw [bhImmRate_apply, bhImmSurv_zero a b K hD C τ, one_div_mul_eq_div]

/-- Strict positivity of `bhImmSurv` on `[0, ∞)`. -/
theorem bhImmSurv_pos {a b K D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (τ : ℕ)
    (hg : 0 ≤ growthRate a b K τ) {x : ℝ} (hx : 0 ≤ x) :
    0 < bhImmSurv a b K D C τ x :=
  div_pos hD (bhImmDenom_pos hD hC τ hg hx)

/-- Strict positivity of `bhImmRate` on `[0, ∞)` when `0 < growthRate a b K τ`. -/
theorem bhImmRate_pos {a b K D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (τ : ℕ)
    (hg : 0 < growthRate a b K τ) {x : ℝ} (hx : 0 ≤ x) :
    0 < bhImmRate a b K D C τ x :=
  mul_pos (bhImmSurv_pos hD hC τ hg.le hx) hg

/-- Upper bound `bhImmSurv ≤ 1 / (1 + D) ^ (τ + 1)` on `[0, ∞)`. -/
theorem bhImmSurv_le_zero {a b K D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (τ : ℕ)
    (hg : 0 ≤ growthRate a b K τ) {x : ℝ} (hx : 0 ≤ x) :
    bhImmSurv a b K D C τ x ≤ 1 / (1 + D) ^ (τ + 1) := by
  have hpow : 1 < (1 + D) ^ (τ + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero τ)
  have hden := bhImmDenom_pos hD hC τ hg hx
  have hterm2 : 0 ≤ ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hC) hg) hx
  rw [bhImmSurv_apply, div_le_div_iff₀ hden (by linarith)]
  nlinarith

/-- Strict upper bound `bhImmSurv < 1` on `[0, ∞)`. -/
theorem bhImmSurv_lt_one {a b K D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (τ : ℕ)
    (hg : 0 ≤ growthRate a b K τ) {x : ℝ} (hx : 0 ≤ x) :
    bhImmSurv a b K D C τ x < 1 := by
  have hpow : 1 < (1 + D) ^ (τ + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero τ)
  have h1 : (1 : ℝ) / (1 + D) ^ (τ + 1) < 1 := (div_lt_one (by linarith)).mpr hpow
  exact (bhImmSurv_le_zero hD hC τ hg hx).trans_lt h1

/-- Strict antitonicity of `bhImmRate` on `[0, ∞)` for positive `D, C, g(τ)`. -/
theorem bhImmRate_strictAntiOn {a b K D C : ℝ} (hD : 0 < D) (hC : 0 < C) (τ : ℕ)
    (hg : 0 < growthRate a b K τ) :
    StrictAntiOn (bhImmRate a b K D C τ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hpow : 1 < (1 + D) ^ (τ + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero τ)
  have hdenx := bhImmDenom_pos hD hC.le τ hg.le hx
  have hcoeff : 0 < ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ :=
    mul_pos (mul_pos (by linarith) hC) hg
  have hlt_den :
      D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x <
        D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * y := by
    nlinarith
  simp only [bhImmRate_apply, bhImmSurv_apply]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hD hdenx hlt_den) hg

/-- Strict monotonicity of `x ↦ bhImmRate a b K D C τ x * x` on `[0, ∞)` for `0 < D`, `0 ≤ C`,
`0 < growthRate a b K τ`. -/
theorem bhImmRate_mul_id_strictMonoOn {a b K D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (τ : ℕ)
    (hg : 0 < growthRate a b K τ) :
    StrictMonoOn (fun x ↦ bhImmRate a b K D C τ x * x) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hdenx := bhImmDenom_pos hD hC τ hg.le hx
  have hdeny := bhImmDenom_pos hD hC τ hg.le hy
  have hpow : 1 < (1 + D) ^ (τ + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero τ)
  simp only [bhImmRate_apply, bhImmSurv_apply]
  have hrew : ∀ z : ℝ,
      D / (D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * z) *
        growthRate a b K τ * z =
      D * growthRate a b K τ * z /
        (D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * z) :=
    fun z ↦ by ring
  rw [hrew x, hrew y, div_lt_div_iff₀ hdenx hdeny]
  have hdiff : 0 < D ^ 2 * (1 + D) ^ (τ + 1) * growthRate a b K τ * (y - x) := by positivity
  nlinarith

/-- One-step Ricker cohort survival map $f(x) = e^{-D - C x}\,x$. -/
noncomputable def rickerCohortStep (D C x : ℝ) : ℝ :=
  Real.exp (-D - C * x) * x

/-- Definitional characterization of `rickerCohortStep`. -/
theorem rickerCohortStep_def (D C x : ℝ) :
    rickerCohortStep D C x = Real.exp (-D - C * x) * x := rfl

@[simp, grind =]
theorem rickerCohortStep_apply (D C x : ℝ) :
    rickerCohortStep D C x = Real.exp (-D - C * x) * x := rfl

/-- Fixed point at zero for `rickerCohortStep`. -/
theorem rickerCohortStep_zero (D C : ℝ) :
    rickerCohortStep D C 0 = 0 := by
  simp

/-- Nonnegativity preservation of `rickerCohortStep` on `[0, ∞)`. -/
theorem rickerCohortStep_nonneg (D C : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ rickerCohortStep D C x :=
  mul_nonneg (Real.exp_pos _).le hx

/-- Strict positivity of `rickerCohortStep` on `(0, ∞)`. -/
theorem rickerCohortStep_pos (D C : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < rickerCohortStep D C x :=
  mul_pos (Real.exp_pos _) hx

/-- Derivative of `rickerCohortStep D C` at `x : ℝ`. -/
theorem hasDerivAt_rickerCohortStep (D C x : ℝ) :
    HasDerivAt (rickerCohortStep D C) ((1 - C * x) * Real.exp (-D - C * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ C * t) C x := by simpa using (hasDerivAt_id x).const_mul C
  have hlin : HasDerivAt (fun t : ℝ ↦ -D - C * t) (-C) x := by
    simpa using h1.const_sub (-D)
  have hexp := (Real.hasDerivAt_exp _).comp x hlin
  have hmul := hexp.mul (hasDerivAt_id x)
  change HasDerivAt (fun t : ℝ ↦ Real.exp (-D - C * t) * t) _ x at hmul
  exact hmul.congr_deriv (by simp; ring)

end SurvivalFunctions

/-! ### 4. Delay operators, canonical orbits, and stage-structured Ricker–Ricker map -/

section DelayOperators

/-- General `τ`-delay scalar update operator on chronological windows `x : Fin (τ + 1) → ℝ`,
where `x 0` corresponds to $N_{t-\tau}$ and `x (Fin.last τ)` corresponds to $N_t$. -/
noncomputable def delayStep (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ)
    (x : Fin (τ + 1) → ℝ) : ℝ :=
  p (x (Fin.last τ)) * x (Fin.last τ) + mFun τ (x 0) * x 0

/-- Definitional characterization of `delayStep`. -/
theorem delayStep_def (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ) (x : Fin (τ + 1) → ℝ) :
    delayStep p mFun τ x =
      p (x (Fin.last τ)) * x (Fin.last τ) + mFun τ (x 0) * x 0 := rfl

@[simp, grind =]
theorem delayStep_apply (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ) (x : Fin (τ + 1) → ℝ) :
    delayStep p mFun τ x =
      p (x (Fin.last τ)) * x (Fin.last τ) + mFun τ (x 0) * x 0 := rfl

/-- Canonical `ℕ → ℝ` orbit generated by `delayStep p mFun τ` from initial history `init`. -/
noncomputable def delayOrbitOf (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ)
    (init : Fin (τ + 1) → ℝ) : ℕ → ℝ :=
  Dynamics.delayOrbit (delayStep p mFun τ) init

/-- Definitional characterization of `delayOrbitOf`. -/
theorem delayOrbitOf_def (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ)
    (init : Fin (τ + 1) → ℝ) :
    delayOrbitOf p mFun τ init = Dynamics.delayOrbit (delayStep p mFun τ) init := rfl

@[simp, grind =]
theorem delayOrbitOf_apply (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ)
    (init : Fin (τ + 1) → ℝ) (n : ℕ) :
    delayOrbitOf p mFun τ init n = Dynamics.delayOrbit (delayStep p mFun τ) init n := rfl

/-- Initial-history evaluation of `delayOrbitOf` for indices `n < τ + 1`. -/
theorem delayOrbitOf_lt (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ)
    (init : Fin (τ + 1) → ℝ) {n : ℕ} (h : n < τ + 1) :
    delayOrbitOf p mFun τ init n = init ⟨n, h⟩ :=
  Dynamics.delayOrbit_lt _ _ h

/-- One-step recurrence identity for `delayOrbitOf` at step `n + (τ + 1)`. -/
theorem delayOrbitOf_add (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ)
    (init : Fin (τ + 1) → ℝ) (n : ℕ) :
    delayOrbitOf p mFun τ init (n + (τ + 1)) =
      p (delayOrbitOf p mFun τ init (n + τ)) * delayOrbitOf p mFun τ init (n + τ) +
        mFun τ (delayOrbitOf p mFun τ init n) * delayOrbitOf p mFun τ init n := by
  simp only [delayOrbitOf_apply, Dynamics.delayOrbit_add, delayStep_apply, Fin.val_last,
    Fin.val_zero, add_zero]

/-- `delayOrbitOf p mFun τ init` is a `Dynamics.IsDelaySolution` of `delayStep p mFun τ`. -/
theorem isDelaySolution_delayOrbitOf (p : ℝ → ℝ) (mFun : ℕ → ℝ → ℝ) (τ : ℕ)
    (init : Fin (τ + 1) → ℝ) :
    Dynamics.IsDelaySolution (delayStep p mFun τ) (delayOrbitOf p mFun τ init) :=
  Dynamics.isDelaySolution_delayOrbit _ _

/-- Delay operator with density-independent immature recruitment rate `m`. -/
noncomputable def constDelayStep (p : ℝ → ℝ) (m : ℝ) (τ : ℕ)
    (x : Fin (τ + 1) → ℝ) : ℝ :=
  delayStep p (fun _ _ ↦ m) τ x

/-- Definitional characterization of `constDelayStep`. -/
theorem constDelayStep_def (p : ℝ → ℝ) (m : ℝ) (τ : ℕ) (x : Fin (τ + 1) → ℝ) :
    constDelayStep p m τ x = delayStep p (fun _ _ ↦ m) τ x := rfl

@[simp, grind =]
theorem constDelayStep_apply (p : ℝ → ℝ) (m : ℝ) (τ : ℕ) (x : Fin (τ + 1) → ℝ) :
    constDelayStep p m τ x = p (x (Fin.last τ)) * x (Fin.last τ) + m * x 0 := rfl

/-- Delay operator for the BH-Constant model. -/
noncomputable def bhConstStep (a b K pBar α β : ℝ) (τ : ℕ)
    (x : Fin (τ + 1) → ℝ) : ℝ :=
  constDelayStep (bevHoltSurv α β) (mConst a b K pBar τ) τ x

/-- Definitional characterization of `bhConstStep`. -/
theorem bhConstStep_def (a b K pBar α β : ℝ) (τ : ℕ) (x : Fin (τ + 1) → ℝ) :
    bhConstStep a b K pBar α β τ x =
      constDelayStep (bevHoltSurv α β) (mConst a b K pBar τ) τ x := rfl

@[simp, grind =]
theorem bhConstStep_apply (a b K pBar α β : ℝ) (τ : ℕ) (x : Fin (τ + 1) → ℝ) :
    bhConstStep a b K pBar α β τ x =
      bevHoltSurv α β (x (Fin.last τ)) * x (Fin.last τ) + mConst a b K pBar τ * x 0 := rfl

/-- Delay operator for the Ricker-Constant model. -/
noncomputable def rickerConstStep (a b K pBar α β : ℝ) (τ : ℕ)
    (x : Fin (τ + 1) → ℝ) : ℝ :=
  constDelayStep (rickerSurv α β) (mConst a b K pBar τ) τ x

/-- Definitional characterization of `rickerConstStep`. -/
theorem rickerConstStep_def (a b K pBar α β : ℝ) (τ : ℕ) (x : Fin (τ + 1) → ℝ) :
    rickerConstStep a b K pBar α β τ x =
      constDelayStep (rickerSurv α β) (mConst a b K pBar τ) τ x := rfl

@[simp, grind =]
theorem rickerConstStep_apply (a b K pBar α β : ℝ) (τ : ℕ) (x : Fin (τ + 1) → ℝ) :
    rickerConstStep a b K pBar α β τ x =
      rickerSurv α β (x (Fin.last τ)) * x (Fin.last τ) + mConst a b K pBar τ * x 0 := rfl

/-- Delay operator for the BH-BH cohort-density-dependent model. -/
noncomputable def bhBHStep (a b K D C α β : ℝ) (τ : ℕ)
    (x : Fin (τ + 1) → ℝ) : ℝ :=
  delayStep (bevHoltSurv α β) (bhImmRate a b K D C) τ x

/-- Definitional characterization of `bhBHStep`. -/
theorem bhBHStep_def (a b K D C α β : ℝ) (τ : ℕ) (x : Fin (τ + 1) → ℝ) :
    bhBHStep a b K D C α β τ x =
      delayStep (bevHoltSurv α β) (bhImmRate a b K D C) τ x := rfl

@[simp, grind =]
theorem bhBHStep_apply (a b K D C α β : ℝ) (τ : ℕ) (x : Fin (τ + 1) → ℝ) :
    bhBHStep a b K D C α β τ x =
      bevHoltSurv α β (x (Fin.last τ)) * x (Fin.last τ) +
        bhImmRate a b K D C τ (x 0) * x 0 := rfl

/-- Stage-structured Ricker–Ricker map on `(N_t, J_t^(1), …, J_t^(τ)) : Fin (τ + 1) → ℝ`.
When `τ = 0`, it reduces to `N_{t+1} = p(N_t) N_t + f(g(0) N_t)`. -/
noncomputable def rickerRickerMap (a b K α β D C : ℝ) (τ : ℕ)
    (x : Fin (τ + 1) → ℝ) : Fin (τ + 1) → ℝ :=
  fun i ↦
    if τ = 0 then
      rickerSurv α β (x 0) * x 0 + rickerCohortStep D C (growthRate a b K 0 * x 0)
    else if i.1 = 0 then
      rickerSurv α β (x 0) * x 0 + rickerCohortStep D C (x (Fin.last τ))
    else if i.1 = 1 then
      rickerCohortStep D C (growthRate a b K τ * x 0)
    else
      rickerCohortStep D C (x ⟨i.1 - 1, by omega⟩)

/-- Definitional characterization of `rickerRickerMap`. -/
theorem rickerRickerMap_def (a b K α β D C : ℝ) (τ : ℕ)
    (x : Fin (τ + 1) → ℝ) :
    rickerRickerMap a b K α β D C τ x =
      fun i ↦
        if τ = 0 then
          rickerSurv α β (x 0) * x 0 + rickerCohortStep D C (growthRate a b K 0 * x 0)
        else if i.1 = 0 then
          rickerSurv α β (x 0) * x 0 + rickerCohortStep D C (x (Fin.last τ))
        else if i.1 = 1 then
          rickerCohortStep D C (growthRate a b K τ * x 0)
        else
          rickerCohortStep D C (x ⟨i.1 - 1, by omega⟩) := rfl

@[simp, grind =]
theorem rickerRickerMap_apply (a b K α β D C : ℝ) (τ : ℕ)
    (x : Fin (τ + 1) → ℝ) (i : Fin (τ + 1)) :
    rickerRickerMap a b K α β D C τ x i =
      if τ = 0 then
        rickerSurv α β (x 0) * x 0 + rickerCohortStep D C (growthRate a b K 0 * x 0)
      else if i.1 = 0 then
        rickerSurv α β (x 0) * x 0 + rickerCohortStep D C (x (Fin.last τ))
      else if i.1 = 1 then
        rickerCohortStep D C (growthRate a b K τ * x 0)
      else
        rickerCohortStep D C (x ⟨i.1 - 1, by omega⟩) := rfl

/-- Zero-delay specialization of `rickerRickerMap`. -/
theorem rickerRickerMap_zero_delay (a b K α β D C : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    rickerRickerMap a b K α β D C 0 x i =
      rickerSurv α β (x 0) * x 0 + rickerCohortStep D C (growthRate a b K 0 * x 0) := by
  simp

/-- Mature-population row (`i = 0`) of `rickerRickerMap` for positive delay `τ + 1`. -/
theorem rickerRickerMap_succ_zero (a b K α β D C : ℝ) (τ : ℕ) (x : Fin (τ + 2) → ℝ) :
    rickerRickerMap a b K α β D C (τ + 1) x 0 =
      rickerSurv α β (x 0) * x 0 + rickerCohortStep D C (x (Fin.last (τ + 1))) := by
  simp

/-- First juvenile-cohort row (`i = 1`) of `rickerRickerMap` for positive delay `τ + 1`. -/
theorem rickerRickerMap_succ_one (a b K α β D C : ℝ) (τ : ℕ) (x : Fin (τ + 2) → ℝ) :
    rickerRickerMap a b K α β D C (τ + 1) x ⟨1, by omega⟩ =
      rickerCohortStep D C (growthRate a b K (τ + 1 : ℕ) * x 0) := by
  simp

/-- Subsequent juvenile-cohort rows (`i = k + 1` with `1 ≤ k`) of `rickerRickerMap` for
positive delay `τ + 1`. -/
theorem rickerRickerMap_succ_of_one_le (a b K α β D C : ℝ) (τ : ℕ) (x : Fin (τ + 2) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 < τ + 2) :
    rickerRickerMap a b K α β D C (τ + 1) x ⟨k + 1, hk⟩ =
      rickerCohortStep D C (x ⟨k, by omega⟩) := by
  rw [rickerRickerMap_apply]
  have h1 : τ + 1 ≠ 0 := Nat.succ_ne_zero τ
  have h2 : (⟨k + 1, hk⟩ : Fin (τ + 2)).1 ≠ 0 := by dsimp; omega
  have h3 : (⟨k + 1, hk⟩ : Fin (τ + 2)).1 ≠ 1 := by dsimp; omega
  simp only [h1, ↓reduceIte, h2, h3]
  congr 2

/-- Zero is a fixed point of `rickerRickerMap` for every delay `τ : ℕ`. -/
theorem rickerRickerMap_zero (a b K α β D C : ℝ) (τ : ℕ) :
    rickerRickerMap a b K α β D C τ 0 = 0 := by
  ext i
  rw [rickerRickerMap_apply]
  split_ifs <;> simp

/-- Nonnegativity invariance of `rickerRickerMap` on `nonnegOrthant τ` whenever
`0 ≤ growthRate a b K τ`. -/
theorem rickerRickerMap_nonneg {a b K : ℝ} (α β D C : ℝ) {τ : ℕ}
    (hg : 0 ≤ growthRate a b K τ) {x : Fin (τ + 1) → ℝ} (hx : x ∈ nonnegOrthant τ) :
    rickerRickerMap a b K α β D C τ x ∈ nonnegOrthant τ := by
  intro i
  rw [rickerRickerMap_apply]
  split_ifs with hτ
  · subst hτ
    have hg0 : 0 ≤ growthRate a b K 0 := by simpa using hg
    exact add_nonneg (mul_nonneg (rickerSurv_pos _ _ _).le (hx 0))
      (rickerCohortStep_nonneg D C (mul_nonneg hg0 (hx 0)))
  · exact add_nonneg (mul_nonneg (rickerSurv_pos _ _ _).le (hx 0))
      (rickerCohortStep_nonneg D C (hx _))
  · exact rickerCohortStep_nonneg D C (mul_nonneg hg (hx 0))
  · exact rickerCohortStep_nonneg D C (hx _)

private lemma rickerRickerMap_iterate_cohort
    (a b K α β D C : ℝ) (τ : ℕ) (x₀ : Fin (τ + 2) → ℝ) :
    ∀ k : ℕ, 1 ≤ k → (hk : k < τ + 2) → ∀ t : ℕ, k ≤ t →
      ((rickerRickerMap a b K α β D C (τ + 1))^[t] x₀) ⟨k, hk⟩ =
        (rickerCohortStep D C)^[k]
          (growthRate a b K (τ + 1 : ℕ) *
            ((rickerRickerMap a b K α β D C (τ + 1))^[t - k] x₀) 0) := by
  intro k
  induction k with
  | zero => intro hk0; omega
  | succ k ih =>
    intro _ hk t ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hsucc : t' + (k + 1) = (t' + k) + 1 := by omega
    rw [hsucc, Function.iterate_succ_apply' (rickerRickerMap a b K α β D C (τ + 1))]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · have h1 : (⟨0 + 1, hk⟩ : Fin (τ + 2)) = ⟨1, by omega⟩ := rfl
      rw [h1, rickerRickerMap_succ_one]
      simp
    · have hk1 : 1 ≤ k := hk_pos
      have hk' : k < τ + 2 := by omega
      rw [rickerRickerMap_succ_of_one_le _ _ _ _ _ _ _ _ _ hk1 hk]
      have hih := ih hk1 hk' (t' + k) (by omega)
      have hsub1 : t' + k - k = t' := by omega
      have hsub2 : t' + k + 1 - (k + 1) = t' := by omega
      rw [hsub1] at hih
      rw [hih, hsub2, ← Function.iterate_succ_apply' (rickerCohortStep D C)]

/-- Reduction of the stage-structured Ricker–Ricker iterates to the delayed Ricker recurrence
$N_{t+1} = e^{-\alpha - \beta N_t} N_t + f^{\tau + 1}(g(\tau) N_{t-\tau})$ for all $t \ge \tau$.
-/
theorem rickerRickerMap_iterate_zero (a b K α β D C : ℝ) (τ : ℕ)
    (x₀ : Fin (τ + 1) → ℝ) {t : ℕ} (ht : τ ≤ t) :
    ((rickerRickerMap a b K α β D C τ)^[t + 1] x₀) 0 =
      rickerSurv α β (((rickerRickerMap a b K α β D C τ)^[t] x₀) 0) *
          ((rickerRickerMap a b K α β D C τ)^[t] x₀) 0 +
        (rickerCohortStep D C)^[τ + 1]
          (growthRate a b K τ * ((rickerRickerMap a b K α β D C τ)^[t - τ] x₀) 0) := by
  cases τ with
  | zero =>
    rw [Function.iterate_succ_apply' (rickerRickerMap a b K α β D C 0),
      rickerRickerMap_zero_delay, Nat.sub_zero, Function.iterate_one]
    simp
  | succ τ' =>
    rw [Function.iterate_succ_apply' (rickerRickerMap a b K α β D C (τ' + 1)),
      rickerRickerMap_succ_zero]
    have hcoh := rickerRickerMap_iterate_cohort a b K α β D C τ' x₀ (τ' + 1)
      (Nat.le_add_left 1 τ') (Nat.lt_succ_self (τ' + 1)) t ht
    have hlast : Fin.last (τ' + 1) = ⟨τ' + 1, Nat.lt_succ_self (τ' + 1)⟩ := rfl
    rw [hlast, hcoh, ← Function.iterate_succ_apply' (rickerCohortStep D C) (τ' + 1)]

end DelayOperators

/-! ### 5. Equilibria formulas and fixed-point characterizations -/

section Equilibria

/-- Explicit positive equilibrium candidate $N^*_+$ of the BH-Constant model:
$((1 + \alpha) m(\tau) - \alpha) / (\beta (1 - m(\tau)))$. -/
noncomputable def bhConstEquil (a b K pBar α β : ℝ) (τ : ℕ) : ℝ :=
  ((1 + α) * mConst a b K pBar τ - α) / (β * (1 - mConst a b K pBar τ))

/-- Definitional characterization of `bhConstEquil`. -/
theorem bhConstEquil_def (a b K pBar α β : ℝ) (τ : ℕ) :
    bhConstEquil a b K pBar α β τ =
      ((1 + α) * mConst a b K pBar τ - α) / (β * (1 - mConst a b K pBar τ)) := rfl

@[simp, grind =]
theorem bhConstEquil_apply (a b K pBar α β : ℝ) (τ : ℕ) :
    bhConstEquil a b K pBar α β τ =
      ((1 + α) * mConst a b K pBar τ - α) / (β * (1 - mConst a b K pBar τ)) := rfl

/-- Real-delay extension $N^*_+(\tau)$ of the BH-Constant positive equilibrium formula. -/
noncomputable def bhConstEquilReal (a b K pBar α β : ℝ) (τ : ℝ) : ℝ :=
  ((1 + α) * mConstReal a b K pBar τ - α) / (β * (1 - mConstReal a b K pBar τ))

/-- Definitional characterization of `bhConstEquilReal`. -/
theorem bhConstEquilReal_def (a b K pBar α β τ : ℝ) :
    bhConstEquilReal a b K pBar α β τ =
      ((1 + α) * mConstReal a b K pBar τ - α) / (β * (1 - mConstReal a b K pBar τ)) := rfl

@[simp, grind =]
theorem bhConstEquilReal_apply (a b K pBar α β τ : ℝ) :
    bhConstEquilReal a b K pBar α β τ =
      ((1 + α) * mConstReal a b K pBar τ - α) / (β * (1 - mConstReal a b K pBar τ)) := rfl

/-- Compatibility between `bhConstEquil` and `bhConstEquilReal` at natural delays `τ : ℕ`. -/
theorem bhConstEquil_eq_bhConstEquilReal (a b K : ℝ) {pBar : ℝ} (hp : 0 < pBar)
    (α β : ℝ) (τ : ℕ) :
    bhConstEquil a b K pBar α β τ = bhConstEquilReal a b K pBar α β τ := by
  simp only [bhConstEquil_apply, bhConstEquilReal_apply, mConst_eq_mConstReal a b K hp τ]

/-- Positivity criterion for `bhConstEquil` when `0 < β` and `mConst a b K pBar τ < 1`. -/
theorem bhConstEquil_pos_iff (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) :
    0 < bhConstEquil a b K pBar α β τ ↔ α < (1 + α) * mConst a b K pBar τ := by
  have hden : 0 < β * (1 - mConst a b K pBar τ) := mul_pos hβ (sub_pos.mpr hm)
  rw [bhConstEquil_apply, div_pos_iff_of_pos_right hden, sub_pos]

/-- Positivity criterion for `bhConstEquilReal` when `0 < β` and `mConstReal a b K pBar τ < 1`. -/
theorem bhConstEquilReal_pos_iff (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℝ)
    (hm : mConstReal a b K pBar τ < 1) :
    0 < bhConstEquilReal a b K pBar α β τ ↔ α < (1 + α) * mConstReal a b K pBar τ := by
  have hden : 0 < β * (1 - mConstReal a b K pBar τ) := mul_pos hβ (sub_pos.mpr hm)
  rw [bhConstEquilReal_apply, div_pos_iff_of_pos_right hden, sub_pos]

/-- Diagonal fixed-point characterization on `[0, ∞)` for the BH-Constant delay step. -/
theorem bhConstStep_diag_eq_iff (a b K pBar : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (τ : ℕ) (hm : mConst a b K pBar τ < 1) {x : ℝ} (hx : 0 ≤ x) :
    bhConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔
      x = 0 ∨ x = bhConstEquil a b K pBar α β τ := by
  have hden : 0 < 1 + α + β * x := by nlinarith
  have h1m : 0 < 1 - mConst a b K pBar τ := sub_pos.mpr hm
  have hden_eq : 0 < β * (1 - mConst a b K pBar τ) := mul_pos hβ h1m
  simp only [bhConstStep_apply, bevHoltSurv_apply, bhConstEquil_apply]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · constructor
    · intro hfix
      right
      have hdiv : 1 / (1 + α + β * x) + mConst a b K pBar τ = 1 := by
        have hmul : (1 / (1 + α + β * x) + mConst a b K pBar τ - 1) * x = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | hx0
        · linarith
        · exact absurd hx0 hx_pos.ne'
      have hinv : 1 / (1 + α + β * x) = 1 - mConst a b K pBar τ := by linarith
      have hcross : 1 = (1 - mConst a b K pBar τ) * (1 + α + β * x) :=
        (div_eq_iff hden.ne').mp hinv
      exact (eq_div_iff hden_eq.ne').mpr (by linarith)
    · rintro (rfl | rfl)
      · exact absurd rfl hx_pos.ne'
      · have h1 : 1 + α + β * (((1 + α) * mConst a b K pBar τ - α) /
            (β * (1 - mConst a b K pBar τ))) = 1 / (1 - mConst a b K pBar τ) := by
          field_simp [hβ.ne', h1m.ne']
          ring
        rw [h1, one_div_one_div]
        ring

/-- Explicit positive equilibrium candidate $N^*_+ = (-\ln(1 - m(\tau)) - \alpha) / \beta$ of
the Ricker-Constant model. -/
noncomputable def rickerConstEquil (a b K pBar α β : ℝ) (τ : ℕ) : ℝ :=
  (-Real.log (1 - mConst a b K pBar τ) - α) / β

/-- Definitional characterization of `rickerConstEquil`. -/
theorem rickerConstEquil_def (a b K pBar α β : ℝ) (τ : ℕ) :
    rickerConstEquil a b K pBar α β τ =
      (-Real.log (1 - mConst a b K pBar τ) - α) / β := rfl

@[simp, grind =]
theorem rickerConstEquil_apply (a b K pBar α β : ℝ) (τ : ℕ) :
    rickerConstEquil a b K pBar α β τ =
      (-Real.log (1 - mConst a b K pBar τ) - α) / β := rfl

/-- Positivity criterion for `rickerConstEquil` under the guard `mConst a b K pBar τ < 1`. -/
theorem rickerConstEquil_pos_iff (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) :
    0 < rickerConstEquil a b K pBar α β τ ↔
      1 - Real.exp (-α) < mConst a b K pBar τ := by
  have h1m : 0 < 1 - mConst a b K pBar τ := sub_pos.mpr hm
  rw [rickerConstEquil_apply, div_pos_iff_of_pos_right hβ, sub_pos, lt_neg,
    Real.log_lt_iff_lt_exp h1m]
  constructor <;> intro h <;> linarith

/-- Diagonal fixed-point characterization for the Ricker-Constant delay step under the guard
`mConst a b K pBar τ < 1`. -/
theorem rickerConstStep_diag_eq_iff (a b K pBar α : ℝ) {β : ℝ} (hβ : 0 < β) (τ : ℕ)
    (hm : mConst a b K pBar τ < 1) (x : ℝ) :
    rickerConstStep a b K pBar α β τ (fun _ ↦ x) = x ↔
      x = 0 ∨ x = rickerConstEquil a b K pBar α β τ := by
  have h1m : 0 < 1 - mConst a b K pBar τ := sub_pos.mpr hm
  simp only [rickerConstStep_apply, rickerSurv_apply, rickerConstEquil_apply]
  rcases eq_or_ne x 0 with rfl | hx_ne
  · simp
  · constructor
    · intro hfix
      right
      have hexp_eq : Real.exp (-α - β * x) = 1 - mConst a b K pBar τ := by
        have hmul : (Real.exp (-α - β * x) + mConst a b K pBar τ - 1) * x = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h0 | hx0
        · linarith
        · exact absurd hx0 hx_ne
      have hlog : -α - β * x = Real.log (1 - mConst a b K pBar τ) := by
        calc -α - β * x = Real.log (Real.exp (-α - β * x)) := (Real.log_exp _).symm
          _ = Real.log (1 - mConst a b K pBar τ) := by rw [hexp_eq]
      exact (eq_div_iff hβ.ne').mpr (by linarith)
    · rintro (rfl | rfl)
      · exact absurd rfl hx_ne
      · have harg : -α - β * ((-Real.log (1 - mConst a b K pBar τ) - α) / β) =
            Real.log (1 - mConst a b K pBar τ) := by
          field_simp [hβ.ne']
          ring
        rw [harg, Real.exp_log h1m]
        ring

/-- Constant term $a_0$ of the quadratic equilibrium equation for the BH-BH model. -/
noncomputable def bhBHA0 (a b K D α : ℝ) (τ : ℕ) : ℝ :=
  D * (α * ((1 + D) ^ (τ + 1) - growthRate a b K τ) - growthRate a b K τ)

/-- Definitional characterization of `bhBHA0`. -/
theorem bhBHA0_def (a b K D α : ℝ) (τ : ℕ) :
    bhBHA0 a b K D α τ =
      D * (α * ((1 + D) ^ (τ + 1) - growthRate a b K τ) - growthRate a b K τ) := rfl

@[simp, grind =]
theorem bhBHA0_apply (a b K D α : ℝ) (τ : ℕ) :
    bhBHA0 a b K D α τ =
      D * (α * ((1 + D) ^ (τ + 1) - growthRate a b K τ) - growthRate a b K τ) := rfl

/-- Linear coefficient $a_1$ of the quadratic equilibrium equation for the BH-BH model. -/
noncomputable def bhBHA1 (a b K D C α β : ℝ) (τ : ℕ) : ℝ :=
  -((α * C + β * D) * growthRate a b K τ) +
    (1 + D) ^ (τ + 1) * (β * D + α * C * growthRate a b K τ)

/-- Definitional characterization of `bhBHA1`. -/
theorem bhBHA1_def (a b K D C α β : ℝ) (τ : ℕ) :
    bhBHA1 a b K D C α β τ =
      -((α * C + β * D) * growthRate a b K τ) +
        (1 + D) ^ (τ + 1) * (β * D + α * C * growthRate a b K τ) := rfl

@[simp, grind =]
theorem bhBHA1_apply (a b K D C α β : ℝ) (τ : ℕ) :
    bhBHA1 a b K D C α β τ =
      -((α * C + β * D) * growthRate a b K τ) +
        (1 + D) ^ (τ + 1) * (β * D + α * C * growthRate a b K τ) := rfl

/-- Quadratic coefficient $a_2$ of the quadratic equilibrium equation for the BH-BH model. -/
noncomputable def bhBHA2 (a b K D C β : ℝ) (τ : ℕ) : ℝ :=
  ((1 + D) ^ (τ + 1) - 1) * β * C * growthRate a b K τ

/-- Definitional characterization of `bhBHA2`. -/
theorem bhBHA2_def (a b K D C β : ℝ) (τ : ℕ) :
    bhBHA2 a b K D C β τ =
      ((1 + D) ^ (τ + 1) - 1) * β * C * growthRate a b K τ := rfl

@[simp, grind =]
theorem bhBHA2_apply (a b K D C β : ℝ) (τ : ℕ) :
    bhBHA2 a b K D C β τ =
      ((1 + D) ^ (τ + 1) - 1) * β * C * growthRate a b K τ := rfl

/-- Explicit positive equilibrium candidate $N^*_+ = (-a_1 + \sqrt{a_1^2 - 4 a_0 a_2}) / (2 a_2)$
of the BH-BH model. -/
noncomputable def bhBHEquil (a b K D C α β : ℝ) (τ : ℕ) : ℝ :=
  (-bhBHA1 a b K D C α β τ +
      Real.sqrt ((bhBHA1 a b K D C α β τ) ^ 2 - 4 * bhBHA0 a b K D α τ * bhBHA2 a b K D C β τ)) /
    (2 * bhBHA2 a b K D C β τ)

/-- Definitional characterization of `bhBHEquil`. -/
theorem bhBHEquil_def (a b K D C α β : ℝ) (τ : ℕ) :
    bhBHEquil a b K D C α β τ =
      (-bhBHA1 a b K D C α β τ +
          Real.sqrt ((bhBHA1 a b K D C α β τ) ^ 2 -
            4 * bhBHA0 a b K D α τ * bhBHA2 a b K D C β τ)) /
        (2 * bhBHA2 a b K D C β τ) := rfl

@[simp, grind =]
theorem bhBHEquil_apply (a b K D C α β : ℝ) (τ : ℕ) :
    bhBHEquil a b K D C α β τ =
      (-bhBHA1 a b K D C α β τ +
          Real.sqrt ((bhBHA1 a b K D C α β τ) ^ 2 -
            4 * bhBHA0 a b K D α τ * bhBHA2 a b K D C β τ)) /
        (2 * bhBHA2 a b K D C β τ) := rfl

/-- Sign characterization of `bhBHA0`: $a_0 < 0$ iff $1 - \frac{1}{1+\alpha} <
\frac{g(\tau)}{(1+D)^{\tau+1}}$. -/
theorem bhBHA0_neg_iff (a b K : ℝ) {D α : ℝ} (hD : 0 < D) (hα : 0 < α) (τ : ℕ) :
    bhBHA0 a b K D α τ < 0 ↔
      1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1) := by
  have hpow : 0 < (1 + D) ^ (τ + 1) := pow_pos (by linarith) (τ + 1)
  have h1α : 0 < 1 + α := by linarith
  rw [bhBHA0_apply]
  have hrew : 1 - 1 / (1 + α) = α / (1 + α) := by field_simp [h1α.ne']; ring
  rw [hrew, div_lt_div_iff₀ h1α hpow]
  constructor <;> intro h
  · have hneg : α * ((1 + D) ^ (τ + 1) - growthRate a b K τ) - growthRate a b K τ < 0 := by
      nlinarith
    linarith
  · nlinarith

/-- Positivity of `bhBHA2` when `0 < D`, `0 < C`, `0 < β`, and `0 < growthRate a b K τ`. -/
theorem bhBHA2_pos {a b K D C β : ℝ} (hD : 0 < D) (hC : 0 < C) (hβ : 0 < β) (τ : ℕ)
    (hg : 0 < growthRate a b K τ) :
    0 < bhBHA2 a b K D C β τ := by
  have hpow : 1 < (1 + D) ^ (τ + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero τ)
  rw [bhBHA2_apply]
  positivity

/-- Positivity of `bhBHEquil` under the existence threshold $1 - \frac{1}{1+\alpha} <
\frac{g(\tau)}{(1+D)^{\tau+1}}$. -/
theorem bhBHEquil_pos {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 < C) (hα : 0 < α)
    (hβ : 0 < β) (τ : ℕ) (hg : 0 < growthRate a b K τ)
    (hcond : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1)) :
    0 < bhBHEquil a b K D C α β τ := by
  have ha0 : bhBHA0 a b K D α τ < 0 := (bhBHA0_neg_iff a b K hD hα τ).mpr hcond
  have ha2 : 0 < bhBHA2 a b K D C β τ := bhBHA2_pos hD hC hβ τ hg
  have hneg_4a0a2 : 0 < -4 * bhBHA0 a b K D α τ * bhBHA2 a b K D C β τ := by nlinarith
  have hdisc : (bhBHA1 a b K D C α β τ) ^ 2 <
      (bhBHA1 a b K D C α β τ) ^ 2 - 4 * bhBHA0 a b K D α τ * bhBHA2 a b K D C β τ := by
    linarith
  have hsqrt : |bhBHA1 a b K D C α β τ| <
      Real.sqrt ((bhBHA1 a b K D C α β τ) ^ 2 -
        4 * bhBHA0 a b K D α τ * bhBHA2 a b K D C β τ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  have hnum : 0 < -bhBHA1 a b K D C α β τ +
      Real.sqrt ((bhBHA1 a b K D C α β τ) ^ 2 -
        4 * bhBHA0 a b K D α τ * bhBHA2 a b K D C β τ) := by
    linarith [le_abs_self (bhBHA1 a b K D C α β τ)]
  rw [bhBHEquil_apply]
  exact div_pos hnum (by linarith)

/-- Exact quadratic characterization of positive fixed points of `bhBHStep`. -/
theorem bhBHStep_diag_eq_iff_quadratic {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 < growthRate a b K τ)
    {x : ℝ} (hx : 0 < x) :
    bhBHStep a b K D C α β τ (fun _ ↦ x) = x ↔
      bhBHA0 a b K D α τ + bhBHA1 a b K D C α β τ * x +
        bhBHA2 a b K D C β τ * x ^ 2 = 0 := by
  set D1 : ℝ := 1 + α + β * x
  set D2 : ℝ := D * (1 + D) ^ (τ + 1) + ((1 + D) ^ (τ + 1) - 1) * C * growthRate a b K τ * x
  have hD1 : 0 < D1 := by dsimp [D1]; nlinarith
  have hD2 : 0 < D2 := bhImmDenom_pos hD hC.le τ hg.le hx.le
  simp only [bhBHStep_apply, bevHoltSurv_apply, bhImmRate_apply, bhImmSurv_apply]
  change (1 / D1 * x + D / D2 * growthRate a b K τ * x = x) ↔ _
  have hstep :
      (1 / D1 * x + D / D2 * growthRate a b K τ * x = x) ↔
        (1 / D1 + D / D2 * growthRate a b K τ = 1) := by
    constructor <;> intro h
    · have hmul : (1 / D1 + D / D2 * growthRate a b K τ - 1) * x = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | hx0
      · linarith
      · exact absurd hx0 hx.ne'
    · nlinarith
  have hsum_eq : 1 / D1 + D / D2 * growthRate a b K τ =
      (D2 + D * growthRate a b K τ * D1) / (D1 * D2) := by
    field_simp [hD1.ne', hD2.ne']
  rw [hstep, hsum_eq, div_eq_one_iff_eq (mul_pos hD1 hD2).ne']
  simp only [D1, D2, bhBHA0_apply, bhBHA1_apply, bhBHA2_apply]
  constructor <;> intro h <;> linarith

/-- Diagonal fixed-point characterization on `[0, ∞)` for the BH-BH step when the positive
equilibrium threshold holds. -/
theorem bhBHStep_diag_eq_iff_of_cond {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 < growthRate a b K τ)
    (hcond : 1 - 1 / (1 + α) < growthRate a b K τ / (1 + D) ^ (τ + 1))
    {x : ℝ} (hx : 0 ≤ x) :
    bhBHStep a b K D C α β τ (fun _ ↦ x) = x ↔
      x = 0 ∨ x = bhBHEquil a b K D C α β τ := by
  have ha0 : bhBHA0 a b K D α τ < 0 := (bhBHA0_neg_iff a b K hD hα τ).mpr hcond
  have ha2 : 0 < bhBHA2 a b K D C β τ := bhBHA2_pos hD hC hβ τ hg
  have hdisc_nn : 0 ≤ (bhBHA1 a b K D C α β τ) ^ 2 -
      4 * bhBHA0 a b K D α τ * bhBHA2 a b K D C β τ := by
    nlinarith
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [bhBHStep_diag_eq_iff_quadratic hD hC hα hβ τ hg hx_pos]
    set A0 := bhBHA0 a b K D α τ
    set A1 := bhBHA1 a b K D C α β τ
    set A2 := bhBHA2 a b K D C β τ
    set R := Real.sqrt (A1 ^ 2 - 4 * A0 * A2)
    have hR2 : R ^ 2 = A1 ^ 2 - 4 * A0 * A2 := Real.sq_sqrt hdisc_nn
    have hpoly : 4 * A2 * (A0 + A1 * x + A2 * x ^ 2) =
        (2 * A2 * x + A1 - R) * (2 * A2 * x + A1 + R) := by
      linear_combination hR2
    have hEq : bhBHEquil a b K D C α β τ = (-A1 + R) / (2 * A2) := rfl
    have hpos_fac : 0 < 2 * A2 * x + A1 + R := by
      have hsq : A1 ^ 2 ≤ R ^ 2 := by rw [hR2]; nlinarith
      have habs : |A1| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      have hnonneg : 0 ≤ A1 + R := by linarith [neg_le_abs A1]
      have h2ax : 0 < 2 * A2 * x := by positivity
      linarith
    constructor
    · intro hq
      right
      have hprod : (2 * A2 * x + A1 - R) * (2 * A2 * x + A1 + R) = 0 := by
        rw [← hpoly, hq, mul_zero]
      rcases mul_eq_zero.mp hprod with hlin | hpos_zero
      · rw [hEq]
        exact (eq_div_iff (by linarith)).mpr (by linarith)
      · linarith
    · rintro (rfl | rfl)
      · exact absurd rfl hx_pos.ne'
      · have hcancel : 2 * A2 * bhBHEquil a b K D C α β τ + A1 - R = 0 := by
          rw [hEq]
          have h2a : (2 * A2 : ℝ) ≠ 0 := by linarith
          calc 2 * A2 * ((-A1 + R) / (2 * A2)) + A1 - R
              = (-A1 + R) + A1 - R := by rw [mul_div_cancel₀ _ h2a]
            _ = 0 := by ring
        have h4q : 4 * A2 * (A0 + A1 * bhBHEquil a b K D C α β τ +
            A2 * bhBHEquil a b K D C α β τ ^ 2) = 0 := by
          rw [hpoly, hcancel, zero_mul]
        rcases mul_eq_zero.mp h4q with h4a | hq
        · linarith
        · exact hq

/-- When the existence threshold fails, `0` is the only nonnegative diagonal fixed point of
`bhBHStep`. -/
theorem bhBHStep_diag_eq_zero_iff_of_not_cond {a b K D C α β : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hα : 0 < α) (hβ : 0 < β) (τ : ℕ) (hg : 0 ≤ growthRate a b K τ)
    (hncond : growthRate a b K τ / (1 + D) ^ (τ + 1) ≤ 1 - 1 / (1 + α))
    {x : ℝ} (hx : 0 ≤ x) :
    bhBHStep a b K D C α β τ (fun _ ↦ x) = x ↔ x = 0 := by
  constructor
  · intro hfix
    by_contra hx0
    have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hbh : bevHoltSurv α β x < 1 / (1 + α) := by
      simp only [bevHoltSurv_apply]
      exact one_div_lt_one_div_of_lt (by linarith) (by nlinarith)
    have himm : bhImmRate a b K D C τ x ≤ growthRate a b K τ / (1 + D) ^ (τ + 1) := by
      rw [bhImmRate_apply, div_eq_mul_one_div, mul_comm (growthRate a b K τ)]
      exact mul_le_mul_of_nonneg_right (bhImmSurv_le_zero hD hC τ hg hx) hg
    have hsum : bevHoltSurv α β x + bhImmRate a b K D C τ x < 1 := by linarith
    have hlt : bhBHStep a b K D C α β τ (fun _ ↦ x) < x := by
      rw [bhBHStep_apply]
      nlinarith
    linarith
  · rintro rfl
    simp

end Equilibria

end Papers.arxiv_2507_18765
