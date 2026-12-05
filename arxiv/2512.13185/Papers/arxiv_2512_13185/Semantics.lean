module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler,
   "Probabilistic Programming Meets Automata Theory: Exact Inference using Weighted Automata",
   arXiv:2512.13185, https://arxiv.org/abs/2512.13185. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import Papers.arxiv_2512_13185.GuardProduct

import CslibFrontier.Probability.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# ReDiP Automaton-Transformer Semantics and Markov Chain Soundness

This module formalizes the probabilistic programming language semantics and soundness claims from
Sections 2–4 of Geißler and Winkler (`arXiv:2512.13185`,
`main.tex:584-586, 612-616, 630-636, 678-680, 719`):

- Rectangular Boolean guards `RectGuard V` (`main.tex:719`), their valuation semantics
  `RectGuard.eval`, and compilation `RectGuard.toFinGuardDFA` to commutative finite guard DFAs
  recognizing the exact guard language.
- Bundled finite-state PGAs `FinPGA V` (`main.tex:585`) so every program instruction acts as an
  automaton transformer `progSemantics P : FinPGA V → FinPGA V`.
- Loop-free `ReDiP` probabilistic programs `ReDiPProg V` supporting `skip`, constant assignment
  (`Eq. (2)`), variable-to-variable assignment, Bernoulli and Geometric sampling, probabilistic
  coin-flip choice, conditional branching with rectangular guards, observation (`observe`), and
  sequential composition.
- Small-step operational discrete-time Markov chain semantics `operationalMC` built directly on
  `Cslib.Probability.MarkovChain` (`CslibFrontier.Probability.MarkovChain.Basic`), together with
  the unconditional soundness theorem `pgaTransformer_sound_operationalMC` (`main.tex:616`) and
  normalized posterior corollary `pgaTransformer_normalized_posterior_sound` (`main.tex:679`).
-/

public section

namespace Papers.arxiv_2512_13185

open scoped ENNReal NNReal

universe u

/-! ### Rectangular Boolean Guards and Compilation to Commutative Guard DFAs (`main.tex:719`) -/

/-- Rectangular Boolean guards comparing program variables against constants, closed under
Boolean connectives (`main.tex:688, 692, 719`). -/
inductive RectGuard (V : Type u) : Type u
  /-- Constant truth guard. -/
  | tt : RectGuard V
  /-- Constant falsity guard. -/
  | ff : RectGuard V
  /-- Equality test `x = k`. -/
  | eqConst : V → ℕ → RectGuard V
  /-- Strict upper bound test `x < k`. -/
  | ltConst : V → ℕ → RectGuard V
  /-- Logical negation `¬ g`. -/
  | not : RectGuard V → RectGuard V
  /-- Logical conjunction `g₁ ∧ g₂`. -/
  | and : RectGuard V → RectGuard V → RectGuard V
  /-- Logical disjunction `g₁ ∨ g₂`. -/
  | or : RectGuard V → RectGuard V → RectGuard V

namespace RectGuard

/-- Truth value of a rectangular guard on a variable valuation `σ : V →₀ ℕ`. -/
def eval {V : Type u} : RectGuard V → (V →₀ ℕ) → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .eqConst x k, σ => decide (σ x = k)
  | .ltConst x k, σ => decide (σ x < k)
  | .not g, σ => !(g.eval σ)
  | .and g₁ g₂, σ => g₁.eval σ && g₂.eval σ
  | .or g₁ g₂, σ => g₁.eval σ || g₂.eval σ

/-- Evaluation of `RectGuard.tt`. -/
theorem eval_tt {V : Type u} (σ : V →₀ ℕ) : (RectGuard.tt : RectGuard V).eval σ = true := by
  rw [RectGuard.eval]

/-- Evaluation of `RectGuard.ff`. -/
theorem eval_ff {V : Type u} (σ : V →₀ ℕ) : (RectGuard.ff : RectGuard V).eval σ = false := by
  rw [RectGuard.eval]

/-- Evaluation of `RectGuard.eqConst`. -/
theorem eval_eqConst {V : Type u} (x : V) (k : ℕ) (σ : V →₀ ℕ) :
    (RectGuard.eqConst x k).eval σ = decide (σ x = k) := by
  rw [RectGuard.eval]

/-- Evaluation of `RectGuard.ltConst`. -/
theorem eval_ltConst {V : Type u} (x : V) (k : ℕ) (σ : V →₀ ℕ) :
    (RectGuard.ltConst x k).eval σ = decide (σ x < k) := by
  rw [RectGuard.eval]

/-- Evaluation of `RectGuard.not`. -/
theorem eval_not {V : Type u} (g : RectGuard V) (σ : V →₀ ℕ) :
    (RectGuard.not g).eval σ = !(g.eval σ) := by
  rw [RectGuard.eval]

/-- Evaluation of `RectGuard.and`. -/
theorem eval_and {V : Type u} (g₁ g₂ : RectGuard V) (σ : V →₀ ℕ) :
    (RectGuard.and g₁ g₂).eval σ = (g₁.eval σ && g₂.eval σ) := by
  rw [RectGuard.eval]

/-- Evaluation of `RectGuard.or`. -/
theorem eval_or {V : Type u} (g₁ g₂ : RectGuard V) (σ : V →₀ ℕ) :
    (RectGuard.or g₁ g₂).eval σ = (g₁.eval σ || g₂.eval σ) := by
  rw [RectGuard.eval]

end RectGuard

/-- Bundled finite-state commutative guard DFA with states `Fin numStates` (`0 < numStates`). -/
structure FinGuardDFA (V : Type u) where
  /-- Number of states of the guard automaton. -/
  numStates : ℕ
  /-- State space is nonempty. -/
  hpos : 0 < numStates
  /-- Underlying commutative `GuardDFA`. -/
  dfa : GuardDFA V (Fin numStates)

namespace GuardDFA

/-- Reindex a commutative `GuardDFA` along an equivalence `e : B ≃ B'`. -/
def reindex {V : Type u} {B B' : Type*} (e : B ≃ B') (G : GuardDFA V B) : GuardDFA V B' where
  start := e G.start
  step b' x := e (G.step (e.symm b') x)
  accept b' := G.accept (e.symm b')
  step_comm b' x y := by
    simp only [Equiv.symm_apply_apply]
    exact congr_arg e (G.step_comm (e.symm b') x y)

private lemma reindex_stepEnd_pow {V : Type u} {B B' : Type*} (e : B ≃ B')
    (G : GuardDFA V B) (x : V) (m : ℕ) (b : B) :
    (((G.reindex e).stepEnd x) ^ m) (e b) = e (((G.stepEnd x) ^ m) b) := by
  induction m generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change (G.reindex e).stepEnd x ((((G.reindex e).stepEnd x) ^ k) (e b)) =
      e (G.stepEnd x (((G.stepEnd x) ^ k) b))
    rw [ih b, GuardDFA.stepEnd_apply, GuardDFA.stepEnd_apply]
    simp only [reindex, Equiv.symm_apply_apply]

/-- Reindexing commutes with `GuardDFA.run`. -/
theorem reindex_run {V : Type u} {B B' : Type*} (e : B ≃ B')
    (G : GuardDFA V B) (b : B) (σ : V →₀ ℕ) :
    (G.reindex e).run (e b) σ = e (G.run b σ) := by
  classical
  induction σ using Finsupp.induction generalizing b with
  | zero => simp only [GuardDFA.run_zero]
  | single_add x n σ hx hn ih =>
    rw [← GuardDFA.run_add, ← GuardDFA.run_add, GuardDFA.run_single, GuardDFA.run_single,
      reindex_stepEnd_pow, ih]

/-- Reindexing preserves `GuardDFA.accepts`. -/
theorem reindex_accepts {V : Type u} {B B' : Type*} (e : B ≃ B')
    (G : GuardDFA V B) (σ : V →₀ ℕ) :
    (G.reindex e).accepts σ = G.accepts σ := by
  rw [GuardDFA.accepts_eq, GuardDFA.accepts_eq]
  change G.accept (e.symm ((G.reindex e).run (e G.start) σ)) = G.accept (G.run G.start σ)
  rw [reindex_run, Equiv.symm_apply_apply]

/-- Product of two commutative guard DFAs with Boolean combiner `op`. -/
def prod {V : Type u} {B₁ B₂ : Type*} (op : Bool → Bool → Bool)
    (G₁ : GuardDFA V B₁) (G₂ : GuardDFA V B₂) : GuardDFA V (B₁ × B₂) where
  start := (G₁.start, G₂.start)
  step p x := (G₁.step p.1 x, G₂.step p.2 x)
  accept p := op (G₁.accept p.1) (G₂.accept p.2)
  step_comm p x y := Prod.ext (G₁.step_comm p.1 x y) (G₂.step_comm p.2 x y)

/-- Running a product `GuardDFA` runs both components in parallel. -/
theorem prod_run {V : Type u} {B₁ B₂ : Type*} (op : Bool → Bool → Bool)
    (G₁ : GuardDFA V B₁) (G₂ : GuardDFA V B₂) (b₁ : B₁) (b₂ : B₂) (σ : V →₀ ℕ) :
    (G₁.prod op G₂).run (b₁, b₂) σ = (G₁.run b₁ σ, G₂.run b₂ σ) := by
  classical
  induction σ using Finsupp.induction generalizing b₁ b₂ with
  | zero => simp only [GuardDFA.run_zero]
  | single_add x n σ hx hn ih =>
    rw [← GuardDFA.run_add, ← GuardDFA.run_add, ← GuardDFA.run_add]
    have hsingle : ∀ m : ℕ, ∀ c₁ c₂,
        (G₁.prod op G₂).run (c₁, c₂) (Finsupp.single x m) =
          (G₁.run c₁ (Finsupp.single x m), G₂.run c₂ (Finsupp.single x m)) := by
      intro m c₁ c₂
      induction m with
      | zero => simp only [Finsupp.single_zero, GuardDFA.run_zero]
      | succ k ihk =>
        have hsplit : Finsupp.single x (k + 1) = Finsupp.single x k + Finsupp.single x 1 :=
          Finsupp.single_add x k 1
        rw [hsplit, ← GuardDFA.run_add, ← GuardDFA.run_add, ← GuardDFA.run_add, ihk,
          GuardDFA.run_single_one, GuardDFA.run_single_one, GuardDFA.run_single_one]
        rfl
    rw [hsingle n b₁ b₂, ih]

/-- Acceptance of a product `GuardDFA` applies `op` to component acceptances. -/
theorem prod_accepts {V : Type u} {B₁ B₂ : Type*} (op : Bool → Bool → Bool)
    (G₁ : GuardDFA V B₁) (G₂ : GuardDFA V B₂) (σ : V →₀ ℕ) :
    (G₁.prod op G₂).accepts σ = op (G₁.accepts σ) (G₂.accepts σ) := by
  rw [GuardDFA.accepts_eq, GuardDFA.accepts_eq, GuardDFA.accepts_eq]
  change op (G₁.accept ((G₁.prod op G₂).run (G₁.start, G₂.start) σ).1)
      (G₂.accept ((G₁.prod op G₂).run (G₁.start, G₂.start) σ).2) = _
  rw [prod_run]

end GuardDFA

namespace FinGuardDFA

/-- Constant 1-state `FinGuardDFA` accepting `b` on all valuations. -/
def const {V : Type u} (b : Bool) : FinGuardDFA V where
  numStates := 1
  hpos := Nat.zero_lt_one
  dfa :=
    { start := 0
      step := fun s _ ↦ s
      accept := fun _ ↦ b
      step_comm := fun _ _ _ ↦ rfl }

/-- Acceptance of `FinGuardDFA.const`. -/
@[simp]
theorem const_accepts {V : Type u} (b : Bool) (σ : V →₀ ℕ) :
    (const (V := V) b).dfa.accepts σ = b := by
  rw [GuardDFA.accepts_eq, const]

/-- Underlying bounded-counter `GuardDFA` tracking `min (σ x) cap`. -/
def counterDFA {V : Type u} [DecidableEq V] (x : V) (cap : ℕ) (acc : Fin (cap + 1) → Bool) :
    GuardDFA V (Fin (cap + 1)) where
  start := 0
  step i y := if y = x then ⟨min (i.val + 1) cap, by omega⟩ else i
  accept := acc
  step_comm i y₁ y₂ := by
    by_cases h1 : y₁ = x <;> by_cases h2 : y₂ = x <;> simp only [h1, h2, ↓reduceIte]

/-- Bounded-counter `FinGuardDFA` tracking `min (σ x) cap` with acceptance predicate `acc`. -/
def counter {V : Type u} [DecidableEq V] (x : V) (cap : ℕ) (acc : Fin (cap + 1) → Bool) :
    FinGuardDFA V where
  numStates := cap + 1
  hpos := Nat.succ_pos cap
  dfa := counterDFA x cap acc

private lemma counterDFA_run_val {V : Type u} [DecidableEq V] (x : V) (cap : ℕ)
    (acc : Fin (cap + 1) → Bool) (i : Fin (cap + 1)) (σ : V →₀ ℕ) :
    ((counterDFA x cap acc).run i σ).val = min (i.val + σ x) cap := by
  classical
  induction σ using Finsupp.induction generalizing i with
  | zero =>
    simp only [GuardDFA.run_zero, Finsupp.zero_apply, add_zero]
    omega
  | single_add y n σ hy hn ih =>
    rw [← GuardDFA.run_add, ih]
    have hsingle : ∀ m : ℕ, ∀ j : Fin (cap + 1),
        ((counterDFA x cap acc).run j (Finsupp.single y m)).val =
          if y = x then min (j.val + m) cap else j.val := by
      intro m j
      induction m with
      | zero =>
        simp only [Finsupp.single_zero, GuardDFA.run_zero, add_zero]
        split_ifs <;> omega
      | succ k ihk =>
        have hsplit : Finsupp.single y (k + 1) = Finsupp.single y k + Finsupp.single y 1 :=
          Finsupp.single_add y k 1
        rw [hsplit, ← GuardDFA.run_add, GuardDFA.run_single_one]
        have hstep : ((counterDFA x cap acc).step
            ((counterDFA x cap acc).run j (Finsupp.single y k)) y).val =
            if y = x then min (((counterDFA x cap acc).run j (Finsupp.single y k)).val + 1) cap
            else ((counterDFA x cap acc).run j (Finsupp.single y k)).val := by
          by_cases hyx : y = x <;> simp only [counterDFA, hyx, ↓reduceIte]
        rw [hstep, ihk]
        by_cases hyx : y = x
        · simp only [hyx, ↓reduceIte]
          omega
        · simp only [hyx, ↓reduceIte]
    rw [hsingle n i]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · simp only [hyx, ↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hyx),
        zero_add]

/-- Acceptance of `FinGuardDFA.counter`. -/
theorem counter_accepts {V : Type u} [DecidableEq V] (x : V) (cap : ℕ)
    (acc : Fin (cap + 1) → Bool) (σ : V →₀ ℕ) :
    (counter x cap acc).dfa.accepts σ = acc ⟨min (σ x) cap, by omega⟩ := by
  change (counterDFA x cap acc).accepts σ = _
  rw [GuardDFA.accepts_eq]
  change acc ((counterDFA x cap acc).run 0 σ) = _
  congr 1
  apply Fin.ext
  have hv := counterDFA_run_val x cap acc 0 σ
  simpa only [Fin.val_zero, zero_add] using hv

/-- Complement of a `FinGuardDFA`. -/
def not {V : Type u} (G : FinGuardDFA V) : FinGuardDFA V where
  numStates := G.numStates
  hpos := G.hpos
  dfa :=
    { start := G.dfa.start
      step := G.dfa.step
      accept := fun b ↦ !(G.dfa.accept b)
      step_comm := G.dfa.step_comm }

/-- Acceptance of `FinGuardDFA.not`. -/
theorem not_accepts {V : Type u} (G : FinGuardDFA V) (σ : V →₀ ℕ) :
    G.not.dfa.accepts σ = !(G.dfa.accepts σ) := by
  rw [GuardDFA.accepts_eq, GuardDFA.accepts_eq]
  have hrun : G.not.dfa.run G.not.dfa.start σ = G.dfa.run G.dfa.start σ :=
    GuardDFA.run_congr_step (G₁ := G.not.dfa) (G₂ := G.dfa) rfl G.dfa.start σ
  rw [hrun]
  rfl

/-- Product of two `FinGuardDFA`s with Boolean combiner `op`. -/
def prod {V : Type u} (op : Bool → Bool → Bool) (G₁ G₂ : FinGuardDFA V) : FinGuardDFA V where
  numStates := G₁.numStates * G₂.numStates
  hpos := Nat.mul_pos G₁.hpos G₂.hpos
  dfa := (G₁.dfa.prod op G₂.dfa).reindex finProdFinEquiv

/-- Acceptance of `FinGuardDFA.prod`. -/
theorem prod_accepts {V : Type u} (op : Bool → Bool → Bool)
    (G₁ G₂ : FinGuardDFA V) (σ : V →₀ ℕ) :
    (G₁.prod op G₂).dfa.accepts σ = op (G₁.dfa.accepts σ) (G₂.dfa.accepts σ) := by
  rw [prod, GuardDFA.reindex_accepts, GuardDFA.prod_accepts]

end FinGuardDFA

/-- Compilation of any rectangular Boolean guard `RectGuard V` into a finite commutative
guard DFA (`main.tex:678, 719`). -/
def RectGuard.toFinGuardDFA {V : Type u} [DecidableEq V] : RectGuard V → FinGuardDFA V
  | .tt => FinGuardDFA.const true
  | .ff => FinGuardDFA.const false
  | .eqConst x k => FinGuardDFA.counter x (k + 1) (fun i ↦ decide (i.val = k))
  | .ltConst x k => FinGuardDFA.counter x k (fun i ↦ decide (i.val < k))
  | .not g => g.toFinGuardDFA.not
  | .and g₁ g₂ => g₁.toFinGuardDFA.prod (· && ·) g₂.toFinGuardDFA
  | .or g₁ g₂ => g₁.toFinGuardDFA.prod (· || ·) g₂.toFinGuardDFA

/-- Soundness of rectangular guard compilation: `(g.toFinGuardDFA).dfa.accepts σ = g.eval σ`. -/
theorem RectGuard.toFinGuardDFA_accepts {V : Type u} [DecidableEq V]
    (g : RectGuard V) (σ : V →₀ ℕ) :
    g.toFinGuardDFA.dfa.accepts σ = g.eval σ := by
  induction g with
  | tt => exact FinGuardDFA.const_accepts true σ
  | ff => exact FinGuardDFA.const_accepts false σ
  | eqConst x k =>
    rw [toFinGuardDFA, FinGuardDFA.counter_accepts, eval]
    simp only [decide_eq_decide]
    omega
  | ltConst x k =>
    rw [toFinGuardDFA, FinGuardDFA.counter_accepts, eval]
    simp only [decide_eq_decide]
    omega
  | not g ih =>
    rw [toFinGuardDFA, FinGuardDFA.not_accepts, ih, eval]
  | and g₁ g₂ ih₁ ih₂ =>
    rw [toFinGuardDFA, FinGuardDFA.prod_accepts, ih₁, ih₂, eval]
  | or g₁ g₂ ih₁ ih₂ =>
    rw [toFinGuardDFA, FinGuardDFA.prod_accepts, ih₁, ih₂, eval]

/-! ### Bundled Finite-State PGAs (`FinPGA`) -/

/-- A bundled finite-state probability generating automaton on `Fin numStates` (`0 < numStates`)
with scalar initial and final weights (`main.tex:585, 593`). -/
structure FinPGA (V : Type u) where
  /-- Number of states (`> 0`). -/
  numStates : ℕ
  /-- Nonemptiness of the state space. -/
  hpos : 0 < numStates
  /-- Underlying weighted automaton over `MvPowerSeries V ℝ≥0∞`. -/
  aut : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) (Fin numStates)
  /-- Proof that `aut` is a PGA (admissible labels and total mass `≤ 1`). -/
  isPGA : IsPGA aut
  /-- Initial and final weights are scalar constants `r ∈ ℝ≥0`. -/
  scalarBoundary : HasScalarBoundary aut

namespace FinPGA

/-- Power-series semantics `‖A‖` of a bundled `FinPGA`. -/
noncomputable def semantics {V : Type u} (A : FinPGA V) : MvPowerSeries V ℝ≥0∞ :=
  A.aut.semantics

/-- Convert any finite-state PGA with scalar boundary weights into a `FinPGA` via
`Fintype.equivFin`, preserving exact semantics. -/
noncomputable def ofWeightedAutomaton {V : Type u} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q)
    (hA : IsPGA A) (hB : HasScalarBoundary A) : FinPGA V :=
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  { numStates := Fintype.card Q
    hpos := @Fintype.card_pos Q _ (isPGA_iff.mp hA).1
    aut := A.reindex e
    isPGA := hA.reindex e
    scalarBoundary := hB.reindex e }

/-- `ofWeightedAutomaton` preserves exact semantics. -/
theorem ofWeightedAutomaton_semantics {V : Type u} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton (MvPowerSeries V ℝ≥0∞) Q)
    (hA : IsPGA A) (hB : HasScalarBoundary A) :
    (ofWeightedAutomaton A hA hB).semantics = A.semantics := by
  rw [semantics, ofWeightedAutomaton]
  exact A.reindex_semantics (Fintype.equivFin Q)

/-- The unit `FinPGA` encoding the zero valuation (PGF `1`). -/
noncomputable def one {V : Type u} : FinPGA V :=
  ofWeightedAutomaton (onePGA (V := V)) onePGA_isPGA onePGA_hasScalarBoundary

/-- Semantics of `FinPGA.one` is `1`. -/
@[simp]
theorem one_semantics {V : Type u} : (one (V := V)).semantics = 1 := by
  rw [one, ofWeightedAutomaton_semantics, onePGA_semantics]

/-- Normalization of a `FinPGA` with nonzero total probability mass (`main.tex:679`). -/
noncomputable def normalize {V : Type u} (A : FinPGA V)
    (hpos : totalMass A.semantics ≠ 0) : FinPGA V where
  numStates := A.numStates
  hpos := A.hpos
  aut := normalizePGA A.aut
  isPGA := normalizePGA_isPGA A.isPGA hpos
  scalarBoundary := normalizePGA_hasScalarBoundary A.scalarBoundary

/-- Normalized `FinPGA` has normalized PGF semantics. -/
theorem normalize_isNormalizedPGF {V : Type u} (A : FinPGA V)
    (hpos : totalMass A.semantics ≠ 0) :
    IsNormalizedPGF (A.normalize hpos).semantics :=
  normalizePGA_isNormalizedPGF A.isPGA hpos

/-- Coefficient formula for `FinPGA.normalize`. -/
theorem coeff_normalize {V : Type u} (A : FinPGA V)
    (hpos : totalMass A.semantics ≠ 0) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (A.normalize hpos).semantics =
      MvPowerSeries.coeff σ A.semantics / totalMass A.semantics :=
  coeff_normalizePGA A.isPGA hpos σ

end FinPGA

/-! ### Loop-Free `ReDiP` Programs and Automaton-Transformer Semantics -/

/-- Loop-free `ReDiP` probabilistic program AST covering all instructions from
`main.tex:297-325, 630-636, 678-693`. -/
inductive ReDiPProg (V : Type u) : Type u
  /-- No-op `skip`. -/
  | skip : ReDiPProg V
  /-- Constant assignment `x := n` (`main.tex:630-633`). -/
  | assignConst : V → ℕ → ReDiPProg V
  /-- Variable-to-variable assignment `x := y` (`main.tex:678`). -/
  | assignVar : V → V → ReDiPProg V
  /-- Bernoulli sampling `x := Bern(p)` (`main.tex:687, 691`). -/
  | assignBern : V → (p : ℝ≥0) → p ≤ 1 → ReDiPProg V
  /-- Geometric sampling `x := Geom(p)` (`main.tex:596-608`). -/
  | assignGeom : V → (p : ℝ≥0) → 0 < p → p ≤ 1 → ReDiPProg V
  /-- Probabilistic choice `{P₁} [p] {P₂}` (`main.tex:678`). -/
  | coinFlip : (p : ℝ≥0) → p ≤ 1 → ReDiPProg V → ReDiPProg V → ReDiPProg V
  /-- Conditional branching `if (g) { P₁ } else { P₂ }` (`main.tex:678, 688-692`). -/
  | ite : RectGuard V → ReDiPProg V → ReDiPProg V → ReDiPProg V
  /-- Conditioning `observe(g)` (`main.tex:678, 692`). -/
  | observe : RectGuard V → ReDiPProg V
  /-- Sequential composition `P₁ ; P₂` (`main.tex:687, 692`). -/
  | seq : ReDiPProg V → ReDiPProg V → ReDiPProg V

/-- Restrict a power series to valuations satisfying a rectangular guard `g`. -/
noncomputable def filterSeries {V : Type u} (g : RectGuard V) (f : MvPowerSeries V ℝ≥0∞) :
    MvPowerSeries V ℝ≥0∞ :=
  fun σ ↦ if g.eval σ then MvPowerSeries.coeff σ f else 0

/-- Coefficient formula for `filterSeries`. -/
@[simp]
theorem coeff_filterSeries {V : Type u} (g : RectGuard V) (f : MvPowerSeries V ℝ≥0∞)
    (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (filterSeries g f) =
      if g.eval σ then MvPowerSeries.coeff σ f else 0 := by
  unfold filterSeries; rfl

/-- Partition of total mass across a guard and its negation. -/
theorem totalMass_filterSeries_add_not {V : Type u} (g : RectGuard V)
    (f : MvPowerSeries V ℝ≥0∞) :
    totalMass (filterSeries g f) + totalMass (filterSeries (.not g) f) = totalMass f := by
  rw [totalMass_eq_tsum, totalMass_eq_tsum, totalMass_eq_tsum, ← tsum_add]
  refine tsum_congr fun σ ↦ ?_
  simp only [coeff_filterSeries, RectGuard.eval]
  by_cases h : g.eval σ = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
  · have hf : g.eval σ = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, zero_add]

/-- Total mass of a filtered series is bounded by the original total mass. -/
theorem totalMass_filterSeries_le {V : Type u} (g : RectGuard V) (f : MvPowerSeries V ℝ≥0∞) :
    totalMass (filterSeries g f) ≤ totalMass f := by
  rw [← totalMass_filterSeries_add_not g f]
  exact le_self_add

/-- Denotational PGF transformer `evalSeries P : ℝ₊∞⟨⟨V⟩⟩ → ℝ₊∞⟨⟨V⟩⟩`. -/
noncomputable def evalSeries {V : Type u} :
    ReDiPProg V → MvPowerSeries V ℝ≥0∞ → MvPowerSeries V ℝ≥0∞
  | .skip, f => f
  | .assignConst x n, f => (substOneSeries x).toRingHom f * (MvPowerSeries.X x) ^ n
  | .assignVar x y, f => (mapExpHom (assignVarHom x y)).toRingHom f
  | .assignBern x p _, f =>
      (substOneSeries x).toRingHom f *
        (MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) + MvPowerSeries.C (p : ℝ≥0∞) * MvPowerSeries.X x)
  | .assignGeom x p _ _, f =>
      (substOneSeries x).toRingHom f * (geomPGA x p).semantics
  | .coinFlip p _ P₁ P₂, f =>
      MvPowerSeries.C (p : ℝ≥0∞) * evalSeries P₁ f +
        MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) * evalSeries P₂ f
  | .ite g P₁ P₂, f =>
      evalSeries P₁ (filterSeries g f) + evalSeries P₂ (filterSeries (.not g) f)
  | .observe g, f => filterSeries g f
  | .seq P₁ P₂, f => evalSeries P₂ (evalSeries P₁ f)

/-- Equation lemma for `evalSeries` on `skip`. -/
theorem evalSeries_skip {V : Type u} (f : MvPowerSeries V ℝ≥0∞) :
    evalSeries (.skip : ReDiPProg V) f = f := by
  rw [evalSeries]

/-- Equation lemma for `evalSeries` on `assignConst`. -/
theorem evalSeries_assignConst {V : Type u} (x : V) (n : ℕ) (f : MvPowerSeries V ℝ≥0∞) :
    evalSeries (.assignConst x n) f = (substOneSeries x).toRingHom f * (MvPowerSeries.X x) ^ n := by
  rw [evalSeries]

/-- Equation lemma for `evalSeries` on `assignVar`. -/
theorem evalSeries_assignVar {V : Type u} (x y : V) (f : MvPowerSeries V ℝ≥0∞) :
    evalSeries (.assignVar x y) f = (mapExpHom (assignVarHom x y)).toRingHom f := by
  rw [evalSeries]

/-- Equation lemma for `evalSeries` on `assignBern`. -/
theorem evalSeries_assignBern {V : Type u} (x : V) (p : ℝ≥0) (hp : p ≤ 1)
    (f : MvPowerSeries V ℝ≥0∞) :
    evalSeries (.assignBern x p hp) f =
      (substOneSeries x).toRingHom f *
        (MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) +
          MvPowerSeries.C (p : ℝ≥0∞) * MvPowerSeries.X x) := by
  rw [evalSeries]

/-- Equation lemma for `evalSeries` on `assignGeom`. -/
theorem evalSeries_assignGeom {V : Type u} (x : V) (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (f : MvPowerSeries V ℝ≥0∞) :
    evalSeries (.assignGeom x p hp0 hp1) f =
      (substOneSeries x).toRingHom f * (geomPGA x p).semantics := by
  rw [evalSeries]

/-- Equation lemma for `evalSeries` on `coinFlip`. -/
theorem evalSeries_coinFlip {V : Type u} (p : ℝ≥0) (hp : p ≤ 1) (P₁ P₂ : ReDiPProg V)
    (f : MvPowerSeries V ℝ≥0∞) :
    evalSeries (.coinFlip p hp P₁ P₂) f =
      MvPowerSeries.C (p : ℝ≥0∞) * evalSeries P₁ f +
        MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) * evalSeries P₂ f := by
  rw [evalSeries]

/-- Equation lemma for `evalSeries` on `ite`. -/
theorem evalSeries_ite {V : Type u} (g : RectGuard V) (P₁ P₂ : ReDiPProg V)
    (f : MvPowerSeries V ℝ≥0∞) :
    evalSeries (.ite g P₁ P₂) f =
      evalSeries P₁ (filterSeries g f) + evalSeries P₂ (filterSeries (.not g) f) := by
  rw [evalSeries]

/-- Equation lemma for `evalSeries` on `observe`. -/
theorem evalSeries_observe {V : Type u} (g : RectGuard V) (f : MvPowerSeries V ℝ≥0∞) :
    evalSeries (.observe g) f = filterSeries g f := by
  rw [evalSeries]

/-- Equation lemma for `evalSeries` on `seq`. -/
theorem evalSeries_seq {V : Type u} (P₁ P₂ : ReDiPProg V) (f : MvPowerSeries V ℝ≥0∞) :
    evalSeries (.seq P₁ P₂) f = evalSeries P₂ (evalSeries P₁ f) := by
  rw [evalSeries]

/-- Every `ReDiP` program transformer is probability-mass nonincreasing:
`totalMass (evalSeries P f) ≤ totalMass f`. -/
theorem totalMass_evalSeries_le {V : Type u} (P : ReDiPProg V) (f : MvPowerSeries V ℝ≥0∞) :
    totalMass (evalSeries P f) ≤ totalMass f := by
  induction P generalizing f with
  | skip => exact le_rfl
  | assignConst x n =>
    rw [evalSeries, totalMass_mul, ← diracPGA_semantics x n,
      isNormalizedPGF_iff.mp (diracPGA_isNormalizedPGF x n), mul_one, substOneSeries_apply]
    exact le_of_eq (totalMass_mapExpFun (eraseVarHom x) f)
  | assignVar x y =>
    rw [evalSeries, mapExpHom_apply]
    exact le_of_eq (totalMass_mapExpFun (assignVarHom x y) f)
  | assignBern x p hp =>
    rw [evalSeries, totalMass_mul, ← bernoulliPGA_semantics x p,
      isNormalizedPGF_iff.mp (bernoulliPGA_isNormalizedPGF x hp), mul_one, substOneSeries_apply]
    exact le_of_eq (totalMass_mapExpFun (eraseVarHom x) f)
  | assignGeom x p hp0 hp1 =>
    rw [evalSeries, totalMass_mul, isNormalizedPGF_iff.mp (geomPGA_isNormalizedPGF x hp0 hp1),
      mul_one, substOneSeries_apply]
    exact le_of_eq (totalMass_mapExpFun (eraseVarHom x) f)
  | coinFlip p hp P₁ P₂ ih₁ ih₂ =>
    rw [evalSeries, totalMass_add, totalMass_C_mul, totalMass_C_mul]
    calc
      (p : ℝ≥0∞) * totalMass (evalSeries P₁ f) +
          ((1 - p : ℝ≥0) : ℝ≥0∞) * totalMass (evalSeries P₂ f)
          ≤ (p : ℝ≥0∞) * totalMass f + ((1 - p : ℝ≥0) : ℝ≥0∞) * totalMass f :=
            add_le_add (mul_le_mul' le_rfl (ih₁ f)) (mul_le_mul' le_rfl (ih₂ f))
      _ = (((p + (1 - p) : ℝ≥0) : ℝ≥0∞)) * totalMass f := by
            rw [← add_mul, ENNReal.coe_add]
      _ = totalMass f := by
            rw [add_tsub_cancel_of_le hp, ENNReal.coe_one, one_mul]
  | ite g P₁ P₂ ih₁ ih₂ =>
    rw [evalSeries, totalMass_add]
    calc
      totalMass (evalSeries P₁ (filterSeries g f)) +
          totalMass (evalSeries P₂ (filterSeries (.not g) f))
          ≤ totalMass (filterSeries g f) + totalMass (filterSeries (.not g) f) :=
            add_le_add (ih₁ _) (ih₂ _)
      _ = totalMass f := totalMass_filterSeries_add_not g f
  | observe g => exact totalMass_filterSeries_le g f
  | seq P₁ P₂ ih₁ ih₂ => exact le_trans (ih₂ _) (ih₁ f)

/-- Compositional PGA automaton transformer paired with its exact power-series semantics
(`main.tex:585, 612-615, 630-636, 678`). -/
private noncomputable def progSemanticsAux {V : Type u} [DecidableEq V] :
    (P : ReDiPProg V) → (A : FinPGA V) → { B : FinPGA V // B.semantics = evalSeries P A.semantics }
  | .skip, A => ⟨A, rfl⟩
  | .assignConst x n, A =>
      ⟨FinPGA.ofWeightedAutomaton (assignConstPGA x n A.aut)
          (assignConstPGA_isPGA x n A.isPGA)
          (assignConstPGA_hasScalarBoundary x n A.scalarBoundary),
        by
          rw [FinPGA.ofWeightedAutomaton_semantics, assignConstPGA_semantics]
          rfl⟩
  | .assignVar x y, A =>
      if hxy : x = y then
        ⟨A, by
          subst hxy
          rw [evalSeries]
          have hid : assignVarHom x x = AddMonoidHom.id (V →₀ ℕ) := by
            apply AddMonoidHom.ext
            intro σ
            ext z
            rw [assignVarHom_apply]
            simp only [AddMonoidHom.id_apply, Finsupp.coe_update, Function.update_eq_self]
          rw [hid, mapExpHom_apply]
          ext σ
          rw [coeff_mapExpFun]
          simp only [AddMonoidHom.id_apply]
          convert (tsum_ite_eq σ (fun τ ↦ MvPowerSeries.coeff τ A.semantics)).symm⟩
      else
        ⟨FinPGA.ofWeightedAutomaton (copyVar y x (substOne x A.aut))
            (copyVar_isPGA y x (substOne_isPGA x A.isPGA)
              (substOne_hasScalarBoundary x A.scalarBoundary))
            (copyVar_hasScalarBoundary y x (substOne_hasScalarBoundary x A.scalarBoundary)),
          by
            rw [FinPGA.ofWeightedAutomaton_semantics,
              copyVar_semantics y x (isPGA_iff.mp (substOne_isPGA x A.isPGA)).2.1
                (substOne_hasScalarBoundary x A.scalarBoundary),
              substOne_semantics, evalSeries, assignVarHom_eq_comp hxy,
              mapExpHom_apply, substOneSeries_apply, mapExpHom_apply]
            ext σ
            rw [coeff_mapExpFun, coeff_mapExpFun, FinPGA.semantics]
            simp_rw [coeff_mapExpFun]
            trans ∑' τ : V →₀ ℕ, ∑' ρ : V →₀ ℕ,
                if copyVarHom y x τ = σ ∧ eraseVarHom x ρ = τ then
                  MvPowerSeries.coeff ρ A.aut.semantics else 0
            · refine tsum_congr fun τ ↦ ?_
              split_ifs with hτ
              · refine tsum_congr fun ρ ↦ ?_
                by_cases hρ : eraseVarHom x ρ = τ
                · simp only [hτ, hρ, and_self, ↓reduceIte]
                · simp only [hρ, and_false, ↓reduceIte]
              · symm
                trans ∑' _ : V →₀ ℕ, (0 : ℝ≥0∞)
                · refine tsum_congr fun ρ ↦ ?_
                  simp only [hτ, false_and, ↓reduceIte]
                · exact tsum_zero
            · rw [tsum_comm]
              refine tsum_congr fun ρ ↦ ?_
              trans ∑' τ : V →₀ ℕ, if τ = eraseVarHom x ρ then
                  (if copyVarHom y x (eraseVarHom x ρ) = σ then
                    MvPowerSeries.coeff ρ A.aut.semantics else 0)
                  else 0
              · refine tsum_congr fun τ ↦ ?_
                by_cases hτ : τ = eraseVarHom x ρ
                · subst hτ
                  simp only [and_true, ↓reduceIte]
                · simp only [hτ, Ne.symm hτ, and_false, ↓reduceIte]
              · rw [tsum_ite_eq (eraseVarHom x ρ)
                  (fun _ ↦ if copyVarHom y x (eraseVarHom x ρ) = σ then
                    MvPowerSeries.coeff ρ A.aut.semantics else 0)]
                simp only [AddMonoidHom.comp_apply]⟩
  | .assignBern x p hp, A =>
      ⟨FinPGA.ofWeightedAutomaton (concat (substOne x A.aut) (bernoulliPGA x p))
          (concat_isPGA (substOne_isPGA x A.isPGA) (bernoulliPGA_isPGA x hp))
          (concat_hasScalarBoundary (substOne_hasScalarBoundary x A.scalarBoundary)
            (bernoulliPGA_hasScalarBoundary x p)),
        by
          rw [FinPGA.ofWeightedAutomaton_semantics, concat_semantics, substOne_semantics,
            bernoulliPGA_semantics]
          rfl⟩
  | .assignGeom x p hp0 hp1, A =>
      ⟨FinPGA.ofWeightedAutomaton (concat (substOne x A.aut) (geomPGA x p))
          (concat_isPGA (substOne_isPGA x A.isPGA) (geomPGA_isPGA x hp0 hp1))
          (concat_hasScalarBoundary (substOne_hasScalarBoundary x A.scalarBoundary)
            (geomPGA_hasScalarBoundary x p)),
        by
          rw [FinPGA.ofWeightedAutomaton_semantics, concat_semantics, substOne_semantics]
          rfl⟩
  | .coinFlip p hp P₁ P₂, A =>
      let B₁ := progSemanticsAux P₁ A
      let B₂ := progSemanticsAux P₂ A
      ⟨FinPGA.ofWeightedAutomaton (probChoice p B₁.1.aut B₂.1.aut)
          (probChoice_isPGA hp B₁.1.isPGA B₂.1.isPGA)
          (probChoice_hasScalarBoundary p B₁.1.scalarBoundary B₂.1.scalarBoundary),
        by
          rw [FinPGA.ofWeightedAutomaton_semantics, probChoice_semantics]
          change MvPowerSeries.C (p : ℝ≥0∞) * B₁.1.semantics +
            MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) * B₂.1.semantics = _
          rw [B₁.2, B₂.2]
          rfl⟩
  | .ite g P₁ P₂, A =>
      let G₁ := g.toFinGuardDFA
      let G₂ := (RectGuard.not g).toFinGuardDFA
      let A₁ : FinPGA V :=
        FinPGA.ofWeightedAutomaton (guardProd A.aut G₁.dfa)
          (guardProd_isPGA G₁.dfa A.isPGA A.scalarBoundary)
          (guardProd_hasScalarBoundary G₁.dfa A.scalarBoundary)
      let A₂ : FinPGA V :=
        FinPGA.ofWeightedAutomaton (guardProd A.aut G₂.dfa)
          (guardProd_isPGA G₂.dfa A.isPGA A.scalarBoundary)
          (guardProd_hasScalarBoundary G₂.dfa A.scalarBoundary)
      let B₁ := progSemanticsAux P₁ A₁
      let B₂ := progSemanticsAux P₂ A₂
      have hA₁ : A₁.semantics = filterSeries g A.semantics := by
        ext σ
        rw [FinPGA.ofWeightedAutomaton_semantics,
          guardProd_semantics G₁.dfa (isPGA_iff.mp A.isPGA).2.1 A.scalarBoundary σ,
          RectGuard.toFinGuardDFA_accepts g σ, coeff_filterSeries, FinPGA.semantics]
      have hA₂ : A₂.semantics = filterSeries (.not g) A.semantics := by
        ext σ
        rw [FinPGA.ofWeightedAutomaton_semantics,
          guardProd_semantics G₂.dfa (isPGA_iff.mp A.isPGA).2.1 A.scalarBoundary σ,
          RectGuard.toFinGuardDFA_accepts (.not g) σ, coeff_filterSeries, FinPGA.semantics]
      have hU : IsPGA (disjointUnion B₁.1.aut B₂.1.aut) := by
        refine isPGA_iff.mpr ⟨⟨Sum.inl (isPGA_iff.mp B₁.1.isPGA).1.some⟩,
          disjointUnion_isAdmissible (zero_mem_admissibleLabels V)
            (isPGA_iff.mp B₁.1.isPGA).2.1 (isPGA_iff.mp B₂.1.isPGA).2.1, ?_⟩
        rw [isPGF_iff, disjointUnion_semantics, totalMass_add]
        change totalMass B₁.1.semantics + totalMass B₂.1.semantics ≤ 1
        rw [B₁.2, B₂.2, hA₁, hA₂]
        calc
          totalMass (evalSeries P₁ (filterSeries g A.semantics)) +
              totalMass (evalSeries P₂ (filterSeries (.not g) A.semantics))
              ≤ totalMass (filterSeries g A.semantics) +
                totalMass (filterSeries (.not g) A.semantics) :=
                add_le_add (totalMass_evalSeries_le P₁ _) (totalMass_evalSeries_le P₂ _)
          _ = totalMass A.semantics := totalMass_filterSeries_add_not g A.semantics
          _ ≤ 1 := isPGF_iff.mp (isPGA_iff.mp A.isPGA).2.2
      ⟨FinPGA.ofWeightedAutomaton (disjointUnion B₁.1.aut B₂.1.aut) hU
          (disjointUnion_hasScalarBoundary B₁.1.scalarBoundary B₂.1.scalarBoundary),
        by
          rw [FinPGA.ofWeightedAutomaton_semantics, disjointUnion_semantics]
          change B₁.1.semantics + B₂.1.semantics = _
          rw [B₁.2, B₂.2, hA₁, hA₂]
          rfl⟩
  | .observe g, A =>
      let G := g.toFinGuardDFA
      ⟨FinPGA.ofWeightedAutomaton (guardProd A.aut G.dfa)
          (guardProd_isPGA G.dfa A.isPGA A.scalarBoundary)
          (guardProd_hasScalarBoundary G.dfa A.scalarBoundary),
        by
          ext σ
          rw [FinPGA.ofWeightedAutomaton_semantics,
            guardProd_semantics G.dfa (isPGA_iff.mp A.isPGA).2.1 A.scalarBoundary σ,
            RectGuard.toFinGuardDFA_accepts g σ, evalSeries, coeff_filterSeries,
            FinPGA.semantics]⟩
  | .seq P₁ P₂, A =>
      let B₁ := progSemanticsAux P₁ A
      let B₂ := progSemanticsAux P₂ B₁.1
      ⟨B₂.1, by rw [B₂.2, B₁.2]; rfl⟩

/-- The PGA automaton-transformer semantics `⟦P⟧ : FinPGA V → FinPGA V` (`main.tex:585, 632`). -/
noncomputable def progSemantics {V : Type u} [DecidableEq V] (P : ReDiPProg V)
    (A : FinPGA V) : FinPGA V :=
  (progSemanticsAux P A).1

/-- Exact power-series characterization of `progSemantics P A`. -/
theorem progSemantics_semantics {V : Type u} [DecidableEq V] (P : ReDiPProg V)
    (A : FinPGA V) :
    (progSemantics P A).semantics = evalSeries P A.semantics :=
  (progSemanticsAux P A).2

/-! ### Small-Step Operational Markov Chain Semantics (`main.tex:359-374, 616`) -/

/-- Operational configuration of the discrete-time Markov chain (`main.tex:359-361, 416`):
either executing a remaining program `⟨P, σ⟩`, terminated successfully `⟨↓, σ⟩`, or failed
an observation `⟨⚡⟩`. -/
inductive OpConfig (V : Type u) : Type u
  /-- Active execution configuration `⟨P, σ⟩`. -/
  | running (P : ReDiPProg V) (σ : V →₀ ℕ) : OpConfig V
  /-- Successfully terminated configuration `⟨↓, σ⟩`. -/
  | done (σ : V →₀ ℕ) : OpConfig V
  /-- Failed observation configuration `⟨⚡⟩`. -/
  | failed : OpConfig V

/-- Bernoulli probability mass function on `Bool` with parameter `p ≤ 1`. -/
noncomputable def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞), by
    have hsum : (∑' b : Bool, if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) = 1 := by
      rw [tsum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.coe_add, tsub_add_cancel_of_le hp,
        ENNReal.coe_one]
    rw [← hsum]
    exact CompleteLattice.summable.hasSum⟩

/-- Evaluation of `bernoulliPMF`. -/
@[simp]
theorem bernoulliPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp b = if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  rw [bernoulliPMF]; rfl

/-- Geometric probability mass function on `ℕ` with parameter `0 < p ≤ 1`. -/
noncomputable def geomPMF (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p ≤ 1) : PMF ℕ :=
  ⟨fun n ↦ ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n * (p : ℝ≥0∞), by
    have hsum : (∑' n : ℕ, ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n * (p : ℝ≥0∞)) = 1 := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - ((1 - p : ℝ≥0) : ℝ≥0∞) = (p : ℝ≥0∞) := by
        rw [← ENNReal.coe_one, ← ENNReal.coe_sub, tsub_tsub_cancel_of_le hp1]
      rw [hsub]
      exact ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr (ne_of_gt hp0)) ENNReal.coe_ne_top
    rw [← hsum]
    exact CompleteLattice.summable.hasSum⟩

/-- Evaluation of `geomPMF`. -/
@[simp]
theorem geomPMF_apply (p : ℝ≥0) (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    geomPMF p hp0 hp1 n = ((1 - p : ℝ≥0) : ℝ≥0∞) ^ n * (p : ℝ≥0∞) := by
  rw [geomPMF]; rfl

/-- Continuation lifting one step of `P₁` into `P₁ ; P₂`. -/
def seqCont {V : Type u} (P₂ : ReDiPProg V) : OpConfig V → OpConfig V
  | .running P₁' σ' => .running (.seq P₁' P₂) σ'
  | .done σ' => .running P₂ σ'
  | .failed => .failed

/-- Single-step small-step operational transition kernel `OpConfig V → PMF (OpConfig V)`. -/
noncomputable def opStep {V : Type u} : OpConfig V → PMF (OpConfig V)
  | .done σ => PMF.pure (.done σ)
  | .failed => PMF.pure .failed
  | .running .skip σ => PMF.pure (.done σ)
  | .running (.assignConst x n) σ => PMF.pure (.done (σ.update x n))
  | .running (.assignVar x y) σ => PMF.pure (.done (σ.update x (σ y)))
  | .running (.assignBern x p hp) σ =>
      (bernoulliPMF p hp).map (fun b ↦ .done (σ.update x (if b then 1 else 0)))
  | .running (.assignGeom x p hp0 hp1) σ =>
      (geomPMF p hp0 hp1).map (fun n ↦ .done (σ.update x n))
  | .running (.coinFlip p hp P₁ P₂) σ =>
      (bernoulliPMF p hp).map (fun b ↦ .running (if b then P₁ else P₂) σ)
  | .running (.ite g P₁ P₂) σ =>
      PMF.pure (.running (if g.eval σ then P₁ else P₂) σ)
  | .running (.observe g) σ =>
      PMF.pure (if g.eval σ then .done σ else .failed)
  | .running (.seq P₁ P₂) σ =>
      (opStep (.running P₁ σ)).map (seqCont P₂)

/-- The operational discrete-time Markov chain `M⟦P⟧` constructed directly as a
`Cslib.Probability.MarkovChain` (`main.tex:364, 616`). -/
noncomputable def operationalMC {V : Type u} :
    Cslib.Probability.MarkovChain (OpConfig V) :=
  ⟨opStep⟩

/-- Upper bound on the number of small steps required to terminate a loop-free `ReDiP` program. -/
def ReDiPProg.maxSteps {V : Type u} : ReDiPProg V → ℕ
  | .skip => 1
  | .assignConst _ _ => 1
  | .assignVar _ _ => 1
  | .assignBern _ _ _ => 1
  | .assignGeom _ _ _ _ => 1
  | .coinFlip _ _ P₁ P₂ => 1 + max P₁.maxSteps P₂.maxSteps
  | .ite _ P₁ P₂ => 1 + max P₁.maxSteps P₂.maxSteps
  | .observe _ => 1
  | .seq P₁ P₂ => P₁.maxSteps + P₂.maxSteps

/-- Exact point-mass big-step distribution of `P` on input valuation `τ`. -/
noncomputable def bigStepPMF {V : Type u} :
    ReDiPProg V → (V →₀ ℕ) → PMF (Option (V →₀ ℕ))
  | .skip, τ => PMF.pure (some τ)
  | .assignConst x n, τ => PMF.pure (some (τ.update x n))
  | .assignVar x y, τ => PMF.pure (some (τ.update x (τ y)))
  | .assignBern x p hp, τ =>
      (bernoulliPMF p hp).map (fun b ↦ some (τ.update x (if b then 1 else 0)))
  | .assignGeom x p hp0 hp1, τ =>
      (geomPMF p hp0 hp1).map (fun n ↦ some (τ.update x n))
  | .coinFlip p hp P₁ P₂, τ =>
      (bernoulliPMF p hp).bind (fun b ↦ match b with
        | true => bigStepPMF P₁ τ
        | false => bigStepPMF P₂ τ)
  | .ite g P₁ P₂, τ =>
      if g.eval τ then bigStepPMF P₁ τ else bigStepPMF P₂ τ
  | .observe g, τ =>
      PMF.pure (if g.eval τ then some τ else none)
  | .seq P₁ P₂, τ =>
      (bigStepPMF P₁ τ).bind (fun o ↦
        match o with
        | some σ => bigStepPMF P₂ σ
        | none => PMF.pure none)

/-- Embed `Option (V →₀ ℕ)` into absorbing operational configurations (`some σ ↦ done σ`,
`none ↦ failed`). -/
def optToConfig {V : Type u} : Option (V →₀ ℕ) → OpConfig V
  | some σ => .done σ
  | none => .failed

private lemma operationalMC_pow_done {V : Type u} (t : ℕ) (σ : V →₀ ℕ) :
    (operationalMC (V := V) ^ t) (.done σ) = PMF.pure (.done σ) := by
  induction t with
  | zero => exact Cslib.Probability.MarkovChain.one_apply _
  | succ k ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply', operationalMC]
    change (opStep (.done σ)).bind (operationalMC ^ k) = _
    rw [opStep, PMF.pure_bind, ih]

private lemma operationalMC_pow_failed {V : Type u} (t : ℕ) :
    (operationalMC (V := V) ^ t) (.failed : OpConfig V) = PMF.pure .failed := by
  induction t with
  | zero => exact Cslib.Probability.MarkovChain.one_apply _
  | succ k ih =>
    rw [Cslib.Probability.MarkovChain.pow_succ_apply', operationalMC]
    change (opStep .failed).bind (operationalMC ^ k) = _
    rw [opStep, PMF.pure_bind, ih]

private lemma operationalMC_pow_seq_add {V : Type u}
    (P₂ : ReDiPProg V)
    (ih₂ : ∀ k, P₂.maxSteps ≤ k → ∀ σ,
      (operationalMC ^ k) (.running P₂ σ) = (bigStepPMF P₂ σ).map optToConfig)
    (t₂ : ℕ) (ht₂ : P₂.maxSteps ≤ t₂) :
    ∀ (s : ℕ) (P₁ : ReDiPProg V) (τ : V →₀ ℕ),
      (operationalMC ^ (s + t₂)) (.running (.seq P₁ P₂) τ) =
        ((operationalMC ^ s) (.running P₁ τ)).bind (fun c ↦
          match c with
          | .running Q ρ => (operationalMC ^ t₂) (.running (.seq Q P₂) ρ)
          | .done σ => (bigStepPMF P₂ σ).map optToConfig
          | .failed => PMF.pure .failed) := by
  intro s
  induction s with
  | zero =>
    intro P₁ τ
    rw [zero_add, pow_zero, Cslib.Probability.MarkovChain.one_apply, PMF.pure_bind]
  | succ k ih =>
    intro P₁ τ
    rw [Nat.succ_add, Cslib.Probability.MarkovChain.pow_succ_apply',
      Cslib.Probability.MarkovChain.pow_succ_apply']
    have hstep : operationalMC (.running (.seq P₁ P₂) τ) =
        (operationalMC (.running P₁ τ)).map (seqCont P₂) := by
      change opStep (.running (.seq P₁ P₂) τ) = (opStep (.running P₁ τ)).map (seqCont P₂)
      rw [opStep]
    rw [hstep, PMF.bind_map, PMF.bind_bind]
    congr 1
    funext c
    cases c with
    | running P₁' σ' =>
      simpa only [Function.comp_apply, seqCont] using ih P₁' σ'
    | done σ' =>
      simp only [Function.comp_apply, seqCont, operationalMC_pow_done, PMF.pure_bind]
      exact ih₂ (k + t₂) (le_trans ht₂ (Nat.le_add_left t₂ k)) σ'
    | failed =>
      simp only [Function.comp_apply, seqCont, operationalMC_pow_failed, PMF.pure_bind]

/-- Small-step to big-step equivalence for `operationalMC`: for every program `P` and every
horizon `t ≥ P.maxSteps`, `operationalMC ^ t` from `⟨P, τ⟩` equals
`(bigStepPMF P τ).map optToConfig`. -/
theorem operationalMC_pow_eq_bigStep {V : Type u}
    (P : ReDiPProg V) :
    ∀ (t : ℕ), P.maxSteps ≤ t → ∀ (τ : V →₀ ℕ),
      (operationalMC ^ t) (.running P τ) = (bigStepPMF P τ).map optToConfig := by
  induction P with
  | skip =>
    intro t ht τ
    simp only [ReDiPProg.maxSteps] at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Cslib.Probability.MarkovChain.pow_succ_apply']
    change (opStep (.running .skip τ)).bind (operationalMC ^ k) = _
    rw [opStep, PMF.pure_bind, operationalMC_pow_done, bigStepPMF, PMF.pure_map]
    rfl
  | assignConst x n =>
    intro t ht τ
    simp only [ReDiPProg.maxSteps] at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Cslib.Probability.MarkovChain.pow_succ_apply']
    change (opStep (.running (.assignConst x n) τ)).bind (operationalMC ^ k) = _
    rw [opStep, PMF.pure_bind, operationalMC_pow_done, bigStepPMF, PMF.pure_map]
    rfl
  | assignVar x y =>
    intro t ht τ
    simp only [ReDiPProg.maxSteps] at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Cslib.Probability.MarkovChain.pow_succ_apply']
    change (opStep (.running (.assignVar x y) τ)).bind (operationalMC ^ k) = _
    rw [opStep, PMF.pure_bind, operationalMC_pow_done, bigStepPMF, PMF.pure_map]
    rfl
  | assignBern x p hp =>
    intro t ht τ
    simp only [ReDiPProg.maxSteps] at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Cslib.Probability.MarkovChain.pow_succ_apply']
    change (opStep (.running (.assignBern x p hp) τ)).bind (operationalMC ^ k) = _
    rw [opStep, PMF.bind_map, bigStepPMF, PMF.map_comp, ← PMF.bind_pure_comp]
    congr 1
    funext b
    exact operationalMC_pow_done k _
  | assignGeom x p hp0 hp1 =>
    intro t ht τ
    simp only [ReDiPProg.maxSteps] at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Cslib.Probability.MarkovChain.pow_succ_apply']
    change (opStep (.running (.assignGeom x p hp0 hp1) τ)).bind (operationalMC ^ k) = _
    rw [opStep, PMF.bind_map, bigStepPMF, PMF.map_comp, ← PMF.bind_pure_comp]
    congr 1
    funext n
    exact operationalMC_pow_done k _
  | coinFlip p hp P₁ P₂ ih₁ ih₂ =>
    intro t ht τ
    have h1 : 1 ≤ t := le_trans (Nat.le_add_right 1 _) ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have hk₁ : P₁.maxSteps ≤ k := by
      simp only [ReDiPProg.maxSteps] at ht
      omega
    have hk₂ : P₂.maxSteps ≤ k := by
      simp only [ReDiPProg.maxSteps] at ht
      omega
    rw [Cslib.Probability.MarkovChain.pow_succ_apply']
    change (opStep (.running (.coinFlip p hp P₁ P₂) τ)).bind (operationalMC ^ k) = _
    rw [opStep, PMF.bind_map, bigStepPMF, PMF.map_bind]
    congr 1
    funext b
    cases b with
    | true => exact ih₁ k hk₁ τ
    | false => exact ih₂ k hk₂ τ
  | ite g P₁ P₂ ih₁ ih₂ =>
    intro t ht τ
    have h1 : 1 ≤ t := le_trans (Nat.le_add_right 1 _) ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have hk₁ : P₁.maxSteps ≤ k := by
      simp only [ReDiPProg.maxSteps] at ht
      omega
    have hk₂ : P₂.maxSteps ≤ k := by
      simp only [ReDiPProg.maxSteps] at ht
      omega
    rw [Cslib.Probability.MarkovChain.pow_succ_apply']
    change (opStep (.running (.ite g P₁ P₂) τ)).bind (operationalMC ^ k) = _
    rw [opStep, PMF.pure_bind, bigStepPMF]
    cases g.eval τ with
    | true => exact ih₁ k hk₁ τ
    | false => exact ih₂ k hk₂ τ
  | observe g =>
    intro t ht τ
    simp only [ReDiPProg.maxSteps] at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Cslib.Probability.MarkovChain.pow_succ_apply']
    change (opStep (.running (.observe g) τ)).bind (operationalMC ^ k) = _
    rw [opStep, PMF.pure_bind, bigStepPMF, PMF.pure_map]
    cases g.eval τ with
    | true => exact operationalMC_pow_done k τ
    | false => exact operationalMC_pow_failed k
  | seq P₁ P₂ ih₁ ih₂ =>
    intro t ht τ
    have hle : P₁.maxSteps ≤ t := le_trans (Nat.le_add_right _ _) ht
    obtain ⟨t₂, rfl⟩ := Nat.exists_eq_add_of_le hle
    have ht₂ : P₂.maxSteps ≤ t₂ := by
      simp only [ReDiPProg.maxSteps] at ht
      omega
    rw [operationalMC_pow_seq_add P₂ ih₂ t₂ ht₂ P₁.maxSteps P₁ τ, ih₁ P₁.maxSteps le_rfl τ,
      PMF.bind_map, bigStepPMF, PMF.map_bind]
    congr 1
    funext o
    cases o with
    | some σ => rfl
    | none => simp only [Function.comp_apply, optToConfig, PMF.pure_map]

private lemma operationalMC_pow_done_mono {V : Type u}
    (c : OpConfig V) (σ : V →₀ ℕ) :
    Monotone (fun t : ℕ ↦ ((operationalMC ^ t) c) (.done σ)) := by
  intro t₁ t₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ih ?_
    dsimp only
    rw [Nat.succ_eq_add_one, Cslib.Probability.MarkovChain.pow_succ_apply, PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (OpConfig.done σ))
    change ((operationalMC ^ k) c) (.done σ) ≤
      ((operationalMC ^ k) c) (.done σ) * (opStep (.done σ)) (.done σ)
    simp only [opStep, PMF.pure_apply_self, mul_one, le_refl]

private lemma update_eq_iff_erase_and_apply {V : Type u}
    (x : V) (n : ℕ) (τ σ : V →₀ ℕ) :
    τ.update x n = σ ↔ σ x = n ∧ τ.erase x = σ.erase x := by
  classical
  constructor
  · rintro rfl
    refine ⟨by simp only [Finsupp.coe_update, Function.update_self], ?_⟩
    ext z
    by_cases hz : z = x
    · subst hz
      simp only [Finsupp.erase_same]
    · simp only [Finsupp.erase_ne hz, Finsupp.coe_update, Function.update_of_ne hz]
  · rintro ⟨hx, her⟩
    ext z
    by_cases hz : z = x
    · subst hz
      simp only [Finsupp.coe_update, Function.update_self, hx]
    · have hv := congr_arg (fun g : V →₀ ℕ ↦ g z) her
      simp only [Finsupp.erase_ne hz] at hv
      simp only [Finsupp.coe_update, Function.update_of_ne hz, hv]

private lemma coeff_substOne_mul_univariate {V : Type u} [DecidableEq V]
    (x : V) (f : MvPowerSeries V ℝ≥0∞) (w : ℕ → ℝ≥0∞)
    (g : MvPowerSeries V ℝ≥0∞)
    (hg : ∀ σ : V →₀ ℕ, MvPowerSeries.coeff σ g = if σ = Finsupp.single x (σ x) then w (σ x) else 0)
    (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ ((substOneSeries x).toRingHom f * g) =
      ∑' τ : V →₀ ℕ, MvPowerSeries.coeff τ f *
        (∑' n : ℕ, if τ.update x n = σ then w n else 0) := by
  rw [MvPowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.antidiagonal σ,
      MvPowerSeries.coeff p.1 ((substOneSeries x).toRingHom f) * MvPowerSeries.coeff p.2 g =
        if p = (σ.erase x, Finsupp.single x (σ x)) then
          MvPowerSeries.coeff (σ.erase x) ((substOneSeries x).toRingHom f) * w (σ x)
        else 0 := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [hg p.2]
    by_cases hpEq : p = (σ.erase x, Finsupp.single x (σ x))
    · subst hpEq
      simp only [Finsupp.single_eq_same, ↓reduceIte]
    · simp only [hpEq, ↓reduceIte]
      split_ifs with h2
      · rw [coeff_substOneSeries]
        by_cases h1 : p.1 x = 0
        · exfalso
          apply hpEq
          have hp2x : p.2 x = σ x := by
            have h := congr_arg (fun m : V →₀ ℕ ↦ m x) hp
            simp only [Finsupp.add_apply, h1, zero_add] at h
            exact h
          have hp2 : p.2 = Finsupp.single x (σ x) := by rw [← hp2x]; exact h2
          have hp1 : p.1 = σ.erase x := by
            ext z
            have h := congr_arg (fun m : V →₀ ℕ ↦ m z) hp
            simp only [Finsupp.add_apply, hp2] at h
            by_cases hz : z = x
            · subst hz
              simp only [h1, Finsupp.erase_same]
            · simp only [Finsupp.single_eq_of_ne hz, add_zero] at h
              simp only [Finsupp.erase_ne hz, h]
          exact Prod.ext hp1 hp2
        · simp only [h1, ↓reduceIte, zero_mul]
      · exact mul_zero _
  rw [Finset.sum_congr rfl hterm]
  have hmem : (σ.erase x, Finsupp.single x (σ x)) ∈ Finset.antidiagonal σ := by
    rw [Finset.mem_antidiagonal]
    exact Finsupp.erase_add_single x σ
  rw [Finset.sum_ite_eq' (Finset.antidiagonal σ) (σ.erase x, Finsupp.single x (σ x))]
  simp only [hmem, ↓reduceIte]
  rw [substOneSeries_apply, coeff_mapExpFun, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ ↦ ?_
  rw [eraseVarHom_apply]
  split_ifs with her
  · have hinner : (∑' n : ℕ, if τ.update x n = σ then w n else 0) = w (σ x) := by
      trans ∑' n : ℕ, if n = σ x then w n else 0
      · refine tsum_congr fun n ↦ ?_
        have hiff : τ.update x n = σ ↔ n = σ x := by
          rw [update_eq_iff_erase_and_apply, her]
          exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, rfl⟩⟩
        simp only [hiff]
      · exact tsum_ite_eq (σ x) w
    rw [hinner]
  · rw [zero_mul]
    symm
    have hinner : (∑' n : ℕ, if τ.update x n = σ then w n else 0) = 0 := by
      trans ∑' _ : ℕ, (0 : ℝ≥0∞)
      · refine tsum_congr fun n ↦ ?_
        simp only [update_eq_iff_erase_and_apply, her, and_false, ↓reduceIte]
      · exact tsum_zero
    rw [hinner, mul_zero]

/-- Exact linearity bridge between denotational power-series semantics `evalSeries` and
operational big-step distribution `bigStepPMF`. -/
theorem coeff_evalSeries_eq_tsum_bigStep {V : Type u}
    (P : ReDiPProg V) (f : MvPowerSeries V ℝ≥0∞) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (evalSeries P f) =
      ∑' τ : V →₀ ℕ, MvPowerSeries.coeff τ f * bigStepPMF P τ (some σ) := by
  classical
  induction P generalizing f σ with
  | skip =>
    rw [evalSeries]
    trans ∑' τ : V →₀ ℕ, if τ = σ then MvPowerSeries.coeff τ f else 0
    · exact (tsum_ite_eq σ (fun τ ↦ MvPowerSeries.coeff τ f)).symm
    · refine tsum_congr fun τ ↦ ?_
      simp only [bigStepPMF, PMF.pure_apply, Option.some.injEq]
      by_cases h : τ = σ
      · subst h; simp only [↓reduceIte, mul_one]
      · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
  | assignConst x n =>
    rw [evalSeries]
    have hg : ∀ m : V →₀ ℕ,
        MvPowerSeries.coeff m ((MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) ^ n) =
          if m = Finsupp.single x (m x) then (if m x = n then 1 else 0) else 0 := by
      intro m
      rw [← diracPGA_semantics x n]
      have hXn : (diracPGA x n).semantics = MvPowerSeries.monomial (Finsupp.single x n) 1 := by
        rw [diracPGA_semantics]
        induction n with
        | zero => simp only [pow_zero, Finsupp.single_zero, MvPowerSeries.monomial_zero_one]
        | succ k ih =>
          rw [pow_succ, ih]
          have h1 : (MvPowerSeries.X x : MvPowerSeries V ℝ≥0∞) =
              MvPowerSeries.monomial (Finsupp.single x 1) 1 := by
            simpa only [map_one, one_mul] using mvPowerSeries_C_mul_X_eq_monomial (V := V) 1 x
          rw [h1, mvPowerSeries_monomial_mul_monomial, ← Finsupp.single_add, mul_one]
      rw [hXn, MvPowerSeries.coeff_monomial]
      by_cases h1 : m = Finsupp.single x n
      · subst h1
        simp only [Finsupp.single_eq_same, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        split_ifs with h2 h3
        · exfalso
          apply h1
          rw [← h3]
          exact h2
        · rfl
        · rfl
    rw [coeff_substOne_mul_univariate x f (fun k ↦ if k = n then 1 else 0) _ hg σ]
    refine tsum_congr fun τ ↦ ?_
    congr 1
    simp only [bigStepPMF, PMF.pure_apply, Option.some.injEq]
    trans ∑' k : ℕ, if k = n then (if τ.update x n = σ then (1 : ℝ≥0∞) else 0) else 0
    · refine tsum_congr fun k ↦ ?_
      by_cases hk : k = n
      · subst hk; simp only [↓reduceIte]
      · simp only [hk, ↓reduceIte, ite_self]
    · rw [tsum_ite_eq n (fun _ ↦ if τ.update x n = σ then (1 : ℝ≥0∞) else 0)]
      by_cases h : τ.update x n = σ
      · simp only [h, ↓reduceIte]
      · simp only [h, Ne.symm h, ↓reduceIte]
  | assignVar x y =>
    rw [evalSeries, mapExpHom_apply, coeff_mapExpFun]
    refine tsum_congr fun τ ↦ ?_
    rw [assignVarHom_apply, bigStepPMF, PMF.pure_apply]
    simp only [Option.some.injEq]
    by_cases h : τ.update x (τ y) = σ
    · simp only [h, ↓reduceIte, mul_one]
    · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
  | assignBern x p hp =>
    rw [evalSeries, ← bernoulliPGA_semantics x p]
    let w : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then ((1 - p : ℝ≥0) : ℝ≥0∞) else if k = 1 then p else 0
    have hg : ∀ m : V →₀ ℕ,
        MvPowerSeries.coeff m (bernoulliPGA x p).semantics =
          if m = Finsupp.single x (m x) then w (m x) else 0 := by
      intro m
      rw [bernoulliPGA_semantics, map_add, mvPowerSeries_C_eq_monomial,
        mvPowerSeries_C_mul_X_eq_monomial, MvPowerSeries.coeff_monomial,
        MvPowerSeries.coeff_monomial]
      have hne01 : (0 : V →₀ ℕ) ≠ Finsupp.single x 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      by_cases h0 : m = 0
      · subst h0
        simp only [hne01, ↓reduceIte, add_zero, Finsupp.zero_apply, Finsupp.single_zero, w]
      · by_cases h1 : m = Finsupp.single x 1
        · subst h1
          simp only [h0, ↓reduceIte, zero_add, Finsupp.single_eq_same, one_ne_zero, w]
        · simp only [h0, h1, ↓reduceIte, add_zero]
          split_ifs with h2
          · simp only [w]
            by_cases hx0 : m x = 0
            · exfalso; apply h0; rw [h2, hx0, Finsupp.single_zero]
            · by_cases hx1 : m x = 1
              · exfalso; apply h1; rw [h2, hx1]
              · simp only [hx0, hx1, ↓reduceIte]
          · rfl
    rw [coeff_substOne_mul_univariate x f w _ hg σ]
    refine tsum_congr fun τ ↦ ?_
    congr 1
    rw [bigStepPMF, PMF.map_apply]
    trans (if τ.update x 0 = σ then ((1 - p : ℝ≥0) : ℝ≥0∞) else 0) +
        (if τ.update x 1 = σ then (p : ℝ≥0∞) else 0)
    · rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
      · rw [Finset.sum_pair (Nat.zero_ne_one)]
        simp only [w, ↓reduceIte, Nat.one_ne_zero]
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp only [w, hk.1, hk.2, ↓reduceIte, ite_self]
    · rw [tsum_bool]
      simp only [bernoulliPMF_apply, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · by_cases h : τ.update x 0 = σ
        · simp only [h, ↓reduceIte]
        · simp only [h, Ne.symm h, ↓reduceIte]
      · by_cases h : τ.update x 1 = σ
        · simp only [h, ↓reduceIte]
        · simp only [h, Ne.symm h, ↓reduceIte]
  | assignGeom x p hp0 hp1 =>
    rw [evalSeries]
    rw [coeff_substOne_mul_univariate x f (fun k ↦ ((1 - p : ℝ≥0) : ℝ≥0∞) ^ k * (p : ℝ≥0∞))
      (geomPGA x p).semantics (fun m ↦ by convert coeff_geomPGA x p m) σ]
    refine tsum_congr fun τ ↦ ?_
    congr 1
    rw [bigStepPMF, PMF.map_apply]
    refine tsum_congr fun n ↦ ?_
    simp only [geomPMF_apply, Option.some.injEq]
    by_cases h : τ.update x n = σ
    · simp only [h, ↓reduceIte]
    · simp only [h, Ne.symm h, ↓reduceIte]
  | coinFlip p hp P₁ P₂ ih₁ ih₂ =>
    rw [evalSeries, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, ih₁, ih₂,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun τ ↦ ?_
    rw [bigStepPMF, PMF.bind_apply, tsum_bool]
    simp only [bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true]
    ring
  | ite g P₁ P₂ ih₁ ih₂ =>
    rw [evalSeries, map_add, ih₁, ih₂, ← tsum_add]
    refine tsum_congr fun τ ↦ ?_
    simp only [coeff_filterSeries, RectGuard.eval, bigStepPMF]
    by_cases hg : g.eval τ = true
    · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
    · have hgf : g.eval τ = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
  | observe g =>
    rw [evalSeries, coeff_filterSeries]
    by_cases hg : g.eval σ = true
    · simp only [hg, ↓reduceIte]
      trans ∑' τ : V →₀ ℕ, if τ = σ then MvPowerSeries.coeff τ f else 0
      · exact (tsum_ite_eq σ (fun τ ↦ MvPowerSeries.coeff τ f)).symm
      · refine tsum_congr fun τ ↦ ?_
        rw [bigStepPMF, PMF.pure_apply]
        by_cases hτ : τ = σ
        · subst hτ
          simp only [hg, ↓reduceIte, mul_one]
        · by_cases hgτ : g.eval τ = true
          · simp only [hgτ, ↓reduceIte, Option.some.injEq, hτ, Ne.symm hτ, mul_zero]
          · simp only [hgτ, ↓reduceIte, reduceCtorEq, mul_zero, hτ]
    · have hgf : g.eval σ = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      symm
      trans ∑' _ : V →₀ ℕ, (0 : ℝ≥0∞)
      · refine tsum_congr fun τ ↦ ?_
        rw [bigStepPMF, PMF.pure_apply]
        by_cases hgτ : g.eval τ = true
        · have hne : σ ≠ τ := fun h ↦ hg (h ▸ hgτ)
          simp only [hgτ, ↓reduceIte, Option.some.injEq, hne, mul_zero]
        · simp only [hgτ, ↓reduceIte, reduceCtorEq, mul_zero]
      · exact tsum_zero
  | seq P₁ P₂ ih₁ ih₂ =>
    rw [evalSeries, ih₂]
    simp_rw [ih₁]
    trans ∑' σ₁ : V →₀ ℕ, ∑' τ : V →₀ ℕ,
        MvPowerSeries.coeff τ f * (bigStepPMF P₁ τ (some σ₁) * bigStepPMF P₂ σ₁ (some σ))
    · refine tsum_congr fun σ₁ ↦ ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun τ ↦ mul_assoc _ _ _
    · rw [tsum_comm]
      refine tsum_congr fun τ ↦ ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      rw [bigStepPMF, PMF.bind_apply, Cslib.Probability.tsum_option_eq]
      simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]

/-- Operational reachability probability of terminating successfully in valuation `σ` when
executing `P` from initial subdistribution `f` in the discrete-time Markov chain `operationalMC`
(`main.tex:372, 616`). -/
noncomputable def operationalReachProb {V : Type u}
    (P : ReDiPProg V) (f : MvPowerSeries V ℝ≥0∞) (σ : V →₀ ℕ) : ℝ≥0∞ :=
  ⨆ t : ℕ, ∑' τ : V →₀ ℕ,
    MvPowerSeries.coeff τ f * ((operationalMC ^ t) (.running P τ)) (.done σ)

/-- Exact operational reachability formula via `bigStepPMF`. -/
theorem operationalReachProb_eq_tsum_bigStep {V : Type u}
    (P : ReDiPProg V) (f : MvPowerSeries V ℝ≥0∞) (σ : V →₀ ℕ) :
    operationalReachProb P f σ =
      ∑' τ : V →₀ ℕ, MvPowerSeries.coeff τ f * bigStepPMF P τ (some σ) := by
  classical
  have hdone : ∀ (τ : V →₀ ℕ),
      ((bigStepPMF P τ).map optToConfig) (.done σ) = bigStepPMF P τ (some σ) := by
    intro τ
    rw [PMF.map_apply, Cslib.Probability.tsum_option_eq]
    simp only [optToConfig, reduceCtorEq, ↓reduceIte, zero_add, OpConfig.done.injEq]
    trans ∑' ρ : V →₀ ℕ, if ρ = σ then bigStepPMF P τ (some ρ) else 0
    · refine tsum_congr fun ρ ↦ ?_
      by_cases h : ρ = σ
      · simp only [h, ↓reduceIte]
      · simp only [h, Ne.symm h, ↓reduceIte]
    · exact tsum_ite_eq σ (fun ρ ↦ bigStepPMF P τ (some ρ))
  apply le_antisymm
  · refine iSup_le fun t ↦ ?_
    refine tsum_le_tsum fun τ ↦ ?_
    refine mul_le_mul' le_rfl ?_
    have hle : t ≤ max t P.maxSteps := le_max_left t P.maxSteps
    calc
      ((operationalMC ^ t) (.running P τ)) (.done σ)
          ≤ ((operationalMC ^ (max t P.maxSteps)) (.running P τ)) (.done σ) :=
            operationalMC_pow_done_mono (.running P τ) σ hle
      _ = ((bigStepPMF P τ).map optToConfig) (.done σ) := by
            rw [operationalMC_pow_eq_bigStep P (max t P.maxSteps) (le_max_right t P.maxSteps) τ]
      _ = bigStepPMF P τ (some σ) := hdone τ
  · refine le_iSup_of_le P.maxSteps ?_
    refine le_of_eq ?_
    refine tsum_congr fun τ ↦ ?_
    rw [operationalMC_pow_eq_bigStep P P.maxSteps le_rfl τ, hdone τ]

/-- Main Soundness Theorem (`main.tex:616`): the PGA automaton-transformer semantics
`progSemantics P A` is sound with respect to the small-step discrete-time Markov chain
operational semantics `operationalMC`. -/
theorem pgaTransformer_sound_operationalMC {V : Type u} [DecidableEq V]
    (P : ReDiPProg V) (A : FinPGA V) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (progSemantics P A).semantics =
      operationalReachProb P A.semantics σ := by
  rw [progSemantics_semantics, coeff_evalSeries_eq_tsum_bigStep,
    operationalReachProb_eq_tsum_bigStep]

/-- Normalized Posterior Soundness Corollary (`main.tex:616, 679`): reweighing initial states
via `FinPGA.normalize` computes the exact conditional posterior distribution of `operationalMC`
given successful termination (all `observe` statements satisfied). -/
theorem pgaTransformer_normalized_posterior_sound {V : Type u} [DecidableEq V]
    (P : ReDiPProg V) (A : FinPGA V)
    (hpos : totalMass (progSemantics P A).semantics ≠ 0) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ ((progSemantics P A).normalize hpos).semantics =
      operationalReachProb P A.semantics σ /
        ∑' σ' : V →₀ ℕ, operationalReachProb P A.semantics σ' := by
  rw [FinPGA.coeff_normalize, pgaTransformer_sound_operationalMC]
  congr 1
  rw [totalMass_eq_tsum]
  exact tsum_congr fun σ' ↦ pgaTransformer_sound_operationalMC P A σ'

end Papers.arxiv_2512_13185
