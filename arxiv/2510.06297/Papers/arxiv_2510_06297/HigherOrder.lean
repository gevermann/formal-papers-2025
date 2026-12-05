module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Chen, J. W. Sanders, "Consciousness
   As Entropy Reduction (Short Version)", arXiv:2510.06297 (v1),
   https://arxiv.org/abs/2510.06297. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06297.Feedback
public import Papers.arxiv_2510_06297.GradientDescent

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher-Order CER State Evolution and Single-Step Readout Helpers

Formalizes higher-order Consciousness as Entropy Reduction (CER) state evolution, unintegrated
subconscious invariance, finite-step S2C gradient-descent convergence at every step of the
higher-order loop, and single-step point-mass stabilization and pair-support readout lemmas for
the CER model of Yifeng Chen and J. W. Sanders (`arXiv:2510.06297v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_06297.higherOrderCERStep`,
  `Papers.arxiv_2510_06297.higherOrderCER`,
  `Papers.arxiv_2510_06297.isUnintegrated_higherOrderCER`,
  `Papers.arxiv_2510_06297.channelMarginal_higherOrderCER_succ`,
  `Papers.arxiv_2510_06297.higherOrderCER_s2cTiebreakIter_converges`: symmetry-breaking
  higher-order CER step and trajectory, unintegrated product invariance, channelwise marginal
  recurrence, and finite-step S2C convergence at every time step.
- `Papers.arxiv_2510_06297.higherOrderCERLiteralStep`,
  `Papers.arxiv_2510_06297.higherOrderCERLiteral`,
  `Papers.arxiv_2510_06297.isUnintegrated_higherOrderCERLiteral`,
  `Papers.arxiv_2510_06297.channelMarginal_higherOrderCERLiteral_succ`,
  `Papers.arxiv_2510_06297.higherOrderCERLiteral_s2cIter_converges`: literal S2C higher-order
  CER step and trajectory, unintegrated product invariance, channelwise marginal recurrence, and
  conditional finite-step S2C convergence.
- `Papers.arxiv_2510_06297.s2cTiebreakChoice_of_step_eq_single`,
  `Papers.arxiv_2510_06297.s2cChoice_of_step1_eq_single`,
  `Papers.arxiv_2510_06297.maxStepFraction_eq_of_mem_activeSupport`,
  `Papers.arxiv_2510_06297.modifyDist_of_pair_activeSupport`: single-step point-mass
  stabilization lemmas for `s2cTiebreakChoice` and `s2cChoice`, active-support step-fraction
  characterization, and two-point active-support reduction for `modifyDist`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.06297v1`), Subsection 2.8
(`main.tex:247-254`): higher-order CER state recurrence (`higherOrderCERStep`, `higherOrderCER`,
`higherOrderCERLiteralStep`, `higherOrderCERLiteral`), unintegrated invariance, and S2C convergence
along the feedback loop.

## Formalization notes

In Subsection 2.8 (`main.tex:250-251`), the printed equations
$r[t] = \mathit{SC}_{w, \varepsilon, \rho}(x[t])$ and
$x[t] = \mathit{CS}_\beta(y[t], r[t - 1], r[t])$ are mutually circular. Matching the surrounding
prose (`main.tex:234, 247`), `higherOrderCER` and `higherOrderCERLiteral` extract $r[t]$ from the
pre-feedback tracked distribution $y[t]$ before updating $x[t] = \mathit{CS}_\beta(y[t], r[t - 1],
r[t])$. See `Papers/arxiv_2510_06297/README.md` (Formalization Notes).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_06297

open Convexity

/-! ### 1. Higher-order CER state evolution and Theorem 1 convergence -/

/-- Single step of higher-order CER state evolution updating `(x, r_prev)` under external input
`vCurr` using symmetry-breaking S2C readout `s2cTiebreakChoice` on the tracked pre-feedback
distribution `y = trackDist lam h0 h1 vCurr x`, followed by `c2sFeedback`. -/
noncomputable def higherOrderCERStep {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (state : StdSimplex ℝ (Fin n → P) × (Fin n → P))
    (vCurr : StdSimplex ℝ (Fin n → P)) :
    StdSimplex ℝ (Fin n → P) × (Fin n → P) :=
  let y := trackDist lam h0 h1 vCurr state.1
  let rCurr := s2cTiebreakChoice w ε ρ y
  (c2sFeedback voidPat β hβ0 hβ1 y state.2 rCurr, rCurr)

/-- Defining formula for `higherOrderCERStep`. -/
theorem higherOrderCERStep_def {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (state : StdSimplex ℝ (Fin n → P) × (Fin n → P))
    (vCurr : StdSimplex ℝ (Fin n → P)) :
    higherOrderCERStep voidPat w ε ρ lam h0 h1 β hβ0 hβ1 state vCurr =
      let y := trackDist lam h0 h1 vCurr state.1
      let rCurr := s2cTiebreakChoice w ε ρ y
      (c2sFeedback voidPat β hβ0 hβ1 y state.2 rCurr, rCurr) := by
  rfl

/-- First projection (subconscious distribution update) of `higherOrderCERStep`. -/
@[simp, grind =]
theorem higherOrderCERStep_fst {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (state : StdSimplex ℝ (Fin n → P) × (Fin n → P))
    (vCurr : StdSimplex ℝ (Fin n → P)) :
    (higherOrderCERStep voidPat w ε ρ lam h0 h1 β hβ0 hβ1 state vCurr).1 =
      c2sFeedback voidPat β hβ0 hβ1
        (trackDist lam h0 h1 vCurr state.1) state.2
        (s2cTiebreakChoice w ε ρ (trackDist lam h0 h1 vCurr state.1)) := by
  rfl

/-- Second projection (conscious scenario readout) of `higherOrderCERStep`. -/
@[simp, grind =]
theorem higherOrderCERStep_snd {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (state : StdSimplex ℝ (Fin n → P) × (Fin n → P))
    (vCurr : StdSimplex ℝ (Fin n → P)) :
    (higherOrderCERStep voidPat w ε ρ lam h0 h1 β hβ0 hβ1 state vCurr).2 =
      s2cTiebreakChoice w ε ρ (trackDist lam h0 h1 vCurr state.1) := by
  rfl

/-- Higher-order CER trajectory `(x[t], r[t])` combining subconscious convex tracking,
tie-breaking S2C conscious readout, and multi-channel C2S feedback. -/
noncomputable def higherOrderCER {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) :
    ℕ → StdSimplex ℝ (Fin n → P) × (Fin n → P)
  | 0 => (x₀, r₀)
  | t + 1 =>
    higherOrderCERStep voidPat w ε ρ lam h0 h1 β hβ0 hβ1
      (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t) (v t)

/-- Initial state `(x₀, r₀)` of `higherOrderCER` at time `0`. -/
@[simp, grind =]
theorem higherOrderCER_zero {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) :
    higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v 0 = (x₀, r₀) := by
  rfl

/-- One-step recurrence for `higherOrderCER` in terms of `higherOrderCERStep`. -/
theorem higherOrderCER_succ {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1) =
      higherOrderCERStep voidPat w ε ρ lam h0 h1 β hβ0 hβ1
        (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t) (v t) := by
  rfl

/-- Conscious scenario recurrence $r[t + 1] = \mathit{SC}_{w, \varepsilon, \rho}(y[t + 1])$ for
`higherOrderCER`, where $y[t + 1] = \lambda v[t] + (1 - \lambda) x[t]$. -/
@[simp, grind =]
theorem higherOrderCER_snd_succ {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).2 =
      s2cTiebreakChoice w ε ρ
        (trackDist lam h0 h1 (v t)
          (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1) := by
  rfl

/-- Subconscious feedback recurrence
$x[t + 1] = \mathit{CS}_\beta(y[t + 1], r[t], r[t + 1])$ for `higherOrderCER`. -/
@[simp, grind =]
theorem higherOrderCER_fst_succ {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).1 =
      c2sFeedback voidPat β hβ0 hβ1
        (trackDist lam h0 h1 (v t)
          (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1)
        (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).2
        (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).2 := by
  rfl

/-- Every positive-time subconscious distribution `(higherOrderCER ... (t + 1)).1` is
unintegrated, regardless of `x₀`. -/
theorem isUnintegrated_higherOrderCER_succ {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    IsUnintegrated (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).1 :=
  isUnintegrated_c2sFeedback _ _ _ _ _ _ _

/-- Unintegrated invariance: if the initial subconscious distribution `x₀` is unintegrated, then
every subconscious state `(higherOrderCER ... t).1` along the trajectory is unintegrated. -/
theorem isUnintegrated_higherOrderCER {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {x₀ : StdSimplex ℝ (Fin n → P)} (hx₀ : IsUnintegrated x₀) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    IsUnintegrated (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1 := by
  cases t with
  | zero => exact hx₀
  | succ t => exact isUnintegrated_higherOrderCER_succ voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t

/-- Channelwise subconscious marginal recurrence along `higherOrderCER`. -/
theorem channelMarginal_higherOrderCER_succ {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) (i : Fin n) :
    channelMarginal (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).1 i =
      channelFeedback voidPat β hβ0 hβ1
        (trackDist lam h0 h1 (channelMarginal (v t) i)
          (channelMarginal
            (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1 i))
        ((higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).2 i)
        ((higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).2 i) := by
  rw [higherOrderCER_fst_succ, channelMarginal_c2sFeedback, channelMarginal_trackDist]

/-- Under nonnegative subset weights, injective tie-breaking perturbation `ε`, and negative
descent speed `ρ < 0`, the tie-breaking S2C trajectory on the tracked pre-feedback distribution at
step `t` terminates in finitely many iterations at the point-mass distribution of
`(higherOrderCER ... (t + 1)).2`. -/
theorem higherOrderCER_s2cTiebreakIter_converges {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) {w : Finset (Fin n → P) → ℝ} (hw : ∀ S, 0 ≤ w S)
    {ε : (Fin n → P) → ℝ} (hε : Function.Injective ε) {ρ : ℝ} (hρ : ρ < 0)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K,
      s2cTiebreakIter w ε ρ
        (trackDist lam h0 h1 (v t)
          (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1) k =
        StdSimplex.single
          (higherOrderCER voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).2 := by
  rw [higherOrderCER_snd_succ]
  exact s2cTiebreakIter_eventually_eq_s2cTiebreakChoice hw hε hρ _

/-- Single step of higher-order CER state evolution using the literal discrete S2C simulation
`s2cChoice` on the tracked pre-feedback distribution `y = trackDist lam h0 h1 vCurr state.1`. -/
noncomputable def higherOrderCERLiteralStep {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (state : StdSimplex ℝ (Fin n → P) × (Fin n → P))
    (vCurr : StdSimplex ℝ (Fin n → P)) :
    StdSimplex ℝ (Fin n → P) × (Fin n → P) :=
  let y := trackDist lam h0 h1 vCurr state.1
  let rCurr := s2cChoice w ε ρ y
  (c2sFeedback voidPat β hβ0 hβ1 y state.2 rCurr, rCurr)

/-- Defining formula for `higherOrderCERLiteralStep`. -/
theorem higherOrderCERLiteralStep_def {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (state : StdSimplex ℝ (Fin n → P) × (Fin n → P))
    (vCurr : StdSimplex ℝ (Fin n → P)) :
    higherOrderCERLiteralStep voidPat w ε ρ lam h0 h1 β hβ0 hβ1 state vCurr =
      let y := trackDist lam h0 h1 vCurr state.1
      let rCurr := s2cChoice w ε ρ y
      (c2sFeedback voidPat β hβ0 hβ1 y state.2 rCurr, rCurr) := by
  rfl

/-- First projection (subconscious distribution update) of `higherOrderCERLiteralStep`. -/
@[simp, grind =]
theorem higherOrderCERLiteralStep_fst {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (state : StdSimplex ℝ (Fin n → P) × (Fin n → P))
    (vCurr : StdSimplex ℝ (Fin n → P)) :
    (higherOrderCERLiteralStep voidPat w ε ρ lam h0 h1 β hβ0 hβ1 state vCurr).1 =
      c2sFeedback voidPat β hβ0 hβ1
        (trackDist lam h0 h1 vCurr state.1) state.2
        (s2cChoice w ε ρ (trackDist lam h0 h1 vCurr state.1)) := by
  rfl

/-- Second projection (conscious scenario readout) of `higherOrderCERLiteralStep`. -/
@[simp, grind =]
theorem higherOrderCERLiteralStep_snd {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (state : StdSimplex ℝ (Fin n → P) × (Fin n → P))
    (vCurr : StdSimplex ℝ (Fin n → P)) :
    (higherOrderCERLiteralStep voidPat w ε ρ lam h0 h1 β hβ0 hβ1 state vCurr).2 =
      s2cChoice w ε ρ (trackDist lam h0 h1 vCurr state.1) := by
  rfl

/-- Higher-order CER trajectory using the literal discrete S2C simulation `s2cChoice`. -/
noncomputable def higherOrderCERLiteral {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) :
    ℕ → StdSimplex ℝ (Fin n → P) × (Fin n → P)
  | 0 => (x₀, r₀)
  | t + 1 =>
    higherOrderCERLiteralStep voidPat w ε ρ lam h0 h1 β hβ0 hβ1
      (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t) (v t)

/-- Initial state `(x₀, r₀)` of `higherOrderCERLiteral` at time `0`. -/
@[simp, grind =]
theorem higherOrderCERLiteral_zero {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) :
    higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v 0 = (x₀, r₀) := by
  rfl

/-- One-step recurrence for `higherOrderCERLiteral` in terms of `higherOrderCERLiteralStep`. -/
theorem higherOrderCERLiteral_succ {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1) =
      higherOrderCERLiteralStep voidPat w ε ρ lam h0 h1 β hβ0 hβ1
        (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t) (v t) := by
  rfl

/-- Conscious scenario recurrence for `higherOrderCERLiteral`. -/
@[simp, grind =]
theorem higherOrderCERLiteral_snd_succ {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).2 =
      s2cChoice w ε ρ
        (trackDist lam h0 h1 (v t)
          (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1) := by
  rfl

/-- Subconscious feedback recurrence for `higherOrderCERLiteral`. -/
@[simp, grind =]
theorem higherOrderCERLiteral_fst_succ {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).1 =
      c2sFeedback voidPat β hβ0 hβ1
        (trackDist lam h0 h1 (v t)
          (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1)
        (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).2
        (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).2 := by
  rfl

/-- Every positive-time subconscious distribution `(higherOrderCERLiteral ... (t + 1)).1` is
unintegrated, regardless of `x₀`. -/
theorem isUnintegrated_higherOrderCERLiteral_succ {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    IsUnintegrated (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).1 :=
  isUnintegrated_c2sFeedback _ _ _ _ _ _ _

/-- Unintegrated invariance along `higherOrderCERLiteral` whenever `x₀` is unintegrated. -/
theorem isUnintegrated_higherOrderCERLiteral {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {x₀ : StdSimplex ℝ (Fin n → P)} (hx₀ : IsUnintegrated x₀) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) :
    IsUnintegrated (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1 := by
  cases t with
  | zero => exact hx₀
  | succ t =>
    exact isUnintegrated_higherOrderCERLiteral_succ voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t

/-- Channelwise subconscious marginal recurrence along `higherOrderCERLiteral`. -/
theorem channelMarginal_higherOrderCERLiteral_succ {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) (w : Finset (Fin n → P) → ℝ) (ε : (Fin n → P) → ℝ) (ρ : ℝ)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ) (i : Fin n) :
    channelMarginal
        (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).1 i =
      channelFeedback voidPat β hβ0 hβ1
        (trackDist lam h0 h1 (channelMarginal (v t) i)
          (channelMarginal
            (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1 i))
        ((higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).2 i)
        ((higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).2 i) := by
  rw [higherOrderCERLiteral_fst_succ, channelMarginal_c2sFeedback, channelMarginal_trackDist]

/-- Under nonnegative subset weights, negative descent speed `ρ < 0`, and active-face
nonstationarity of non-determined iterates at step `t`, the literal discrete S2C trajectory on the
tracked pre-feedback distribution terminates in finitely many iterations at the point-mass
distribution of `(higherOrderCERLiteral ... (t + 1)).2`. -/
theorem higherOrderCERLiteral_s2cIter_converges {n : ℕ} {P : Type*} [Fintype P] [Nonempty P]
    (voidPat : P) {w : Finset (Fin n → P) → ℝ} (hw : ∀ S, 0 ≤ w S)
    (ε : (Fin n → P) → ℝ) {ρ : ℝ} (hρ : ρ < 0)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (x₀ : StdSimplex ℝ (Fin n → P)) (r₀ : Fin n → P)
    (v : ℕ → StdSimplex ℝ (Fin n → P)) (t : ℕ)
    (hnonstat : ∀ k,
      ¬ IsDetermined
          (s2cIter w ε ρ
            (trackDist lam h0 h1 (v t)
              (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1) k) →
        normalizeOn
          (s2cGrad w ε
            (s2cIter w ε ρ
              (trackDist lam h0 h1 (v t)
                (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1) k))
          (activeSupport
            (s2cIter w ε ρ
              (trackDist lam h0 h1 (v t)
                (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1) k)) ≠
        0) :
    ∃ K : ℕ, ∀ k ≥ K,
      s2cIter w ε ρ
        (trackDist lam h0 h1 (v t)
          (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v t).1) k =
        StdSimplex.single
          (higherOrderCERLiteral voidPat w ε ρ lam h0 h1 β hβ0 hβ1 x₀ r₀ v (t + 1)).2 := by
  rw [higherOrderCERLiteral_snd_succ]
  exact s2cIter_eventually_eq_s2cChoice hw hρ _ hnonstat

/-! ### 2. Single-step stabilization and pair-support readout helpers -/

/-- If a single tie-breaking S2C step from `x` reaches the point-mass distribution
`StdSimplex.single r₀`, then `s2cTiebreakIter w ε ρ x k` stays at `StdSimplex.single r₀` for all
`k ≥ 1` and `s2cTiebreakChoice w ε ρ x = r₀`. -/
theorem s2cTiebreakChoice_of_step_eq_single {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {w : Finset Ω → ℝ} {ε : Ω → ℝ} {ρ : ℝ} {x : StdSimplex ℝ Ω} {r₀ : Ω}
    (hstep : s2cTiebreakStep w ε ρ x = StdSimplex.single r₀) :
    (∀ k ≥ 1, s2cTiebreakIter w ε ρ x k = StdSimplex.single r₀) ∧
      s2cTiebreakChoice w ε ρ x = r₀ := by
  have hiter : ∀ k ≥ 1, s2cTiebreakIter w ε ρ x k = StdSimplex.single r₀ := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => simpa using hstep
    | succ m ih => rw [Nat.add_succ, s2cTiebreakIter_succ, ih, s2cTiebreakStep_single]
  refine ⟨hiter, ?_⟩
  rw [s2cTiebreakChoice_def]
  exact limitScenario_eq_of_eventually_single ⟨1, hiter⟩

/-- If the first iterate `s2cIter w ε ρ x 1` reaches the point-mass distribution
`StdSimplex.single r₀`, then `s2cIter w ε ρ x k` stays at `StdSimplex.single r₀` for all `k ≥ 1`
and `s2cChoice w ε ρ x = r₀`. -/
theorem s2cChoice_of_step1_eq_single {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {w : Finset Ω → ℝ} {ε : Ω → ℝ} {ρ : ℝ} {x : StdSimplex ℝ Ω} {r₀ : Ω}
    (hstep : s2cIter w ε ρ x 1 = StdSimplex.single r₀) :
    (∀ k ≥ 1, s2cIter w ε ρ x k = StdSimplex.single r₀) ∧
      s2cChoice w ε ρ x = r₀ := by
  have hiter : ∀ k ≥ 1, s2cIter w ε ρ x k = StdSimplex.single r₀ := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => exact hstep
    | succ m ih => rw [Nat.add_succ, s2cIter_succ, ih, modifyDist_single]
  refine ⟨hiter, ?_⟩
  rw [s2cChoice_def]
  exact limitScenario_eq_of_eventually_single ⟨1, hiter⟩

/-- Characterization of `maxStepFraction x y` when a feasible step fraction `a ≤ 1` annihilates
an active coordinate `r₀ ∈ activeSupport x` with strictly negative normalized direction. -/
theorem maxStepFraction_eq_of_mem_activeSupport {Ω : Type*} [Fintype Ω]
    {x : StdSimplex ℝ Ω} {y : Ω → ℝ} {a : ℝ} (r₀ : Ω)
    (ha1 : a ≤ 1) (hr₀ : r₀ ∈ activeSupport x)
    (hneg : normalizeOn y (activeSupport x) r₀ < 0)
    (hann : x.weights r₀ + a * normalizeOn y (activeSupport x) r₀ = 0)
    (hfeas : ∀ r ∈ activeSupport x, 0 ≤ x.weights r + a * normalizeOn y (activeSupport x) r) :
    maxStepFraction x y = a := by
  have hne : normalizeOn y (activeSupport x) ≠ 0 := fun h0 ↦ by simp [h0] at hneg
  have hle : a ≤ maxStepFraction x y := le_maxStepFraction_of_step_nonneg hne ha1 hfeas
  have hge0 : 0 ≤ x.weights r₀ + maxStepFraction x y * normalizeOn y (activeSupport x) r₀ :=
    step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos x y).le, le_rfl⟩ r₀ hr₀
  have hge : maxStepFraction x y ≤ a := by nlinarith
  exact le_antisymm hge hle

/-- Two-point active-support reduction for `modifyDist`: when `activeSupport z = {r₁, r₂}` with
`r₁ ≠ r₂`, `d r₂ < d r₁`, and the full step drives the `r₂` weight below `0`, `modifyDist z d`
collapses to the point mass `StdSimplex.single r₁`. -/
theorem modifyDist_of_pair_activeSupport {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {z : StdSimplex ℝ Ω} {d : Ω → ℝ} {r₁ r₂ : Ω}
    (hne : r₁ ≠ r₂) (hact : activeSupport z = {r₁, r₂})
    (hd : d r₂ < d r₁) (hbig : z.weights r₂ + (d r₂ - d r₁) / 2 < 0) :
    modifyDist z d = StdSimplex.single r₁ := by
  classical
  have hcard : (activeSupport z).card = 2 := by rw [hact]; exact Finset.card_pair hne
  have hsum_d : ∑ s ∈ activeSupport z, d s = d r₁ + d r₂ := by
    rw [hact, Finset.sum_pair hne]
  have hnorm1 : normalizeOn d (activeSupport z) r₁ = (d r₁ - d r₂) / 2 := by
    rw [normalizeOn_of_mem d (by simp [hact]), hsum_d, hcard]
    push_cast
    ring
  have hnorm2 : normalizeOn d (activeSupport z) r₂ = (d r₂ - d r₁) / 2 := by
    rw [normalizeOn_of_mem d (by simp [hact]), hsum_d, hcard]
    push_cast
    ring
  have hn2_neg : normalizeOn d (activeSupport z) r₂ < 0 := by rw [hnorm2]; linarith
  have hn1_pos : 0 < normalizeOn d (activeSupport z) r₁ := by rw [hnorm1]; linarith
  have hden_pos : 0 < -normalizeOn d (activeSupport z) r₂ := neg_pos.mpr hn2_neg
  let a : ℝ := z.weights r₂ / (-normalizeOn d (activeSupport z) r₂)
  have ha0 : 0 ≤ a := div_nonneg (z.weights_nonneg r₂) hden_pos.le
  have ha_lt1 : a < 1 := by
    rw [div_lt_one hden_pos]
    linarith [hnorm2]
  have hann : z.weights r₂ + a * normalizeOn d (activeSupport z) r₂ = 0 := by
    have hmul : a * (-normalizeOn d (activeSupport z) r₂) = z.weights r₂ :=
      div_mul_cancel₀ _ hden_pos.ne'
    linarith
  have hmax : maxStepFraction z d = a := by
    refine maxStepFraction_eq_of_mem_activeSupport r₂ ha_lt1.le (by simp [hact]) hn2_neg hann ?_
    intro u hu
    rw [hact] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu1 | hu2
    · rw [hu1]
      exact add_nonneg (z.weights_nonneg r₁) (mul_nonneg ha0 hn1_pos.le)
    · rw [hu2]
      linarith
  have hsum_z : z.weights r₁ + z.weights r₂ = 1 := by
    have htot := z.total_of_fintype
    rw [← Finset.sum_subset (Finset.subset_univ (activeSupport z))] at htot
    · rwa [hact, Finset.sum_pair hne] at htot
    · intro u _ hu
      rw [mem_activeSupport, not_lt] at hu
      exact le_antisymm hu (z.weights_nonneg u)
  have hstep : stepSimplex z d (maxStepFraction z d) (maxStepFraction_pos z d).le
      (step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos z d).le, le_rfl⟩) =
      StdSimplex.single r₁ := by
    ext u
    rw [stepSimplex_weights_apply, hmax, StdSimplex.weights_single]
    by_cases hu : u ∈ activeSupport z
    · rw [hact] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu1 | hu2
      · rw [hu1, Finsupp.single_eq_same]
        have hrel :
            normalizeOn d (activeSupport z) r₁ = -normalizeOn d (activeSupport z) r₂ := by
          rw [hnorm1, hnorm2]; ring
        rw [hrel, mul_neg]
        linarith
      · rw [hu2, Finsupp.single_eq_of_ne hne.symm, hann]
    · rw [normalizeOn_of_notMem d hu, mul_zero, add_zero]
      have hu1 : u ≠ r₁ := fun h ↦ hu (by simp [hact, h])
      have hz0 : z.weights u = 0 := by
        rw [mem_activeSupport, not_lt] at hu
        exact le_antisymm hu (z.weights_nonneg u)
      rw [hz0, Finsupp.single_eq_of_ne hu1]
  rw [modifyDist_of_maxStepFraction_lt_one (hmax ▸ ha_lt1), hstep, modifyDist_single]

end Papers.arxiv_2510_06297
