module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Ignacij Jereb, Alex Simpson, "Safety,
   Relative Tightness and the Probabilistic Frame Rule", arXiv:2506.01626,
   https://arxiv.org/abs/2506.01626, DOI: https://doi.org/10.46298/entics.16743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01626.Language
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import Mathlib.Order.WellFounded
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Execution Paths, Termination, Divergence, Equation (11), and Masking

Formalization of terminal paths, infinite paths, termination and divergence probabilities,
Equation (11) (`terminate-inequality`), Lemma 3 (`lemma:masking`), and the masking pushforward
identity Equation (18) (`pushforward-property`) of Jereb & Simpson, *Safety, Relative Tightness
and the Probabilistic Frame Rule* (`arXiv:2506.01626`).

## Main definitions

* `TerminalPath`, `termProb`, `Terminating`, `termPathPMF`, `termDist`: terminal execution
  paths, termination probability, almost sure termination, and terminal state distribution
  (Eqs. 7–8).
* `FaultPath`, `faultProb`: faulting execution paths and fault probability.
* `NontermPath`, `InfinitePath`, `infPrefixMass`, `divProb`: infinite execution paths, `n`-step
  prefix mass, and divergence probability (Eqs. 9–10).

## Main results

* `termProb_add_divProb_le_one`: Equation (11) (`terminate-inequality`).
* `termProb_add_divProb_eq_one_iff_faultFree`: equality in Eq. (11) characterizes fault-freeness.
* `Terminating.faultFree`: terminating configurations are fault-free.
* `tendsto_infPrefixMass_divProb`: `infPrefixMass c σ n → divProb c σ`.
* `TerminalPath.mask`, `InfinitePath.mask`: Lemma 3 (`lemma:masking`).
* `divProb_le_mask`, `terminalPath_mask_bijective`, `termDist_mask_eq_map`: masking monotonicity
  of divergence and Equation (18) (`pushforward-property`).
-/

public section

namespace Papers.arxiv_2506_01626

open scoped ENNReal

universe u

/-! ### Terminal paths, faulting paths, nonterminal prefixes, and infinite paths -/

/-- A terminal execution path `π ∈ TP_{C, σ}` from `C, σ` to a terminal state (Eq. 7 /
`eqn:terminal-path`). -/
inductive TerminalPath {Var : Type u} {L : ExprSignature Var} : Cmd L → State Var → Type u where
  /-- Single transition terminating directly at `τ`. -/
  | single {c : Cmd L} {σ τ : State Var} {l : StepLabel}
      (h : Step (.running c σ) l (.terminal τ)) : TerminalPath c σ
  /-- Nonterminal transition followed by a terminal path. -/
  | cons {c c' : Cmd L} {σ σ' : State Var} {l : StepLabel}
      (h : Step (.running c σ) l (.running c' σ'))
      (rest : TerminalPath c' σ') : TerminalPath c σ

namespace TerminalPath

variable {Var : Type u} {L : ExprSignature Var}

/-- Path probability `Pr(π)` (Eq. 7 / `prob-pi`). -/
noncomputable def prob : ∀ {c : Cmd L} {σ : State Var}, TerminalPath c σ → ℝ≥0∞
  | _, _, .single (l := l) _ => l.weight
  | _, _, .cons (l := l) _ rest => l.weight * rest.prob

@[simp]
theorem prob_single {c : Cmd L} {σ τ : State Var} {l : StepLabel}
    (h : Step (.running c σ) l (.terminal τ)) :
    (TerminalPath.single h).prob = l.weight := by
  rfl

@[simp]
theorem prob_cons {c c' : Cmd L} {σ σ' : State Var} {l : StepLabel}
    (h : Step (.running c σ) l (.running c' σ')) (rest : TerminalPath c' σ') :
    (TerminalPath.cons h rest).prob = l.weight * rest.prob := by
  rfl

/-- Final state `final(π)` of a terminal path. -/
def final : ∀ {c : Cmd L} {σ : State Var}, TerminalPath c σ → State Var
  | _, _, .single (τ := τ) _ => τ
  | _, _, .cons _ rest => rest.final

@[simp]
theorem final_single {c : Cmd L} {σ τ : State Var} {l : StepLabel}
    (h : Step (.running c σ) l (.terminal τ)) :
    (TerminalPath.single h).final = τ := by
  rfl

@[simp]
theorem final_cons {c c' : Cmd L} {σ σ' : State Var} {l : StepLabel}
    (h : Step (.running c σ) l (.running c' σ')) (rest : TerminalPath c' σ') :
    (TerminalPath.cons h rest).final = rest.final := by
  rfl

/-- Number of transitions in a terminal path (always `≥ 1`). -/
def length : ∀ {c : Cmd L} {σ : State Var}, TerminalPath c σ → ℕ
  | _, _, .single _ => 1
  | _, _, .cons _ rest => rest.length + 1

/-- First transition label along a terminal path. -/
private def firstLabel : ∀ {c : Cmd L} {σ : State Var}, TerminalPath c σ → StepLabel
  | _, _, .single (l := l) _ => l
  | _, _, .cons (l := l) _ _ => l

/-- Every terminal path has strictly positive probability. -/
theorem prob_ne_zero : ∀ {c : Cmd L} {σ : State Var} (π : TerminalPath c σ), π.prob ≠ 0
  | _, _, .single h => Step.weight_ne_zero h
  | _, _, .cons h rest => mul_ne_zero (Step.weight_ne_zero h) rest.prob_ne_zero

/-- Every terminal path witnesses reachability `C, σ →* final(π)`. -/
theorem toReflTransGen : ∀ {c : Cmd L} {σ : State Var} (π : TerminalPath c σ),
    Relation.ReflTransGen StepAny (.running c σ) (.terminal π.final)
  | _, _, .single h => Relation.ReflTransGen.single (stepAny_iff.mpr ⟨_, h⟩)
  | _, _, .cons h rest => Relation.ReflTransGen.head (stepAny_iff.mpr ⟨_, h⟩) rest.toReflTransGen

/-- Lemma 3 (`lemma:masking`, terminal paths): masking a terminal path `π ∈ TP_{C₀, σ₀}` by `σ`
yields a terminal path `⟨σ⟩ π ∈ TP_{C₀, ⟨σ⟩ σ₀}`. -/
def mask (σ : State Var) : ∀ {c : Cmd L} {σ₀ : State Var},
    TerminalPath c σ₀ → TerminalPath c (σ.mask σ₀)
  | _, _, .single h => .single (Step.mask_terminal σ h)
  | _, _, .cons h rest => .cons (Step.mask_running σ h) (rest.mask σ)

/-- Masking preserves terminal path probabilities. -/
@[simp]
theorem prob_mask (σ : State Var) : ∀ {c : Cmd L} {σ₀ : State Var} (π : TerminalPath c σ₀),
    (π.mask σ).prob = π.prob
  | _, _, .single _ => rfl
  | _, _, .cons _ rest => by simp [mask, prob, prob_mask σ rest]

/-- Masking a terminal path masks its final state. -/
@[simp]
theorem final_mask (σ : State Var) : ∀ {c : Cmd L} {σ₀ : State Var} (π : TerminalPath c σ₀),
    (π.mask σ).final = σ.mask π.final
  | _, _, .single _ => rfl
  | _, _, .cons _ rest => final_mask σ rest

private theorem firstLabel_mask (σ : State Var) :
    ∀ {c : Cmd L} {σ₀ : State Var} (π : TerminalPath c σ₀), (π.mask σ).firstLabel = π.firstLabel
  | _, _, .single _ => rfl
  | _, _, .cons _ _ => rfl

private theorem cons_tail_eq {c c' : Cmd L} {σ σ' : State Var} {l : StepLabel}
    {h₁ h₂ : Step (.running c σ) l (.running c' σ')}
    {rest₁ rest₂ : TerminalPath c' σ'}
    (heq : TerminalPath.cons h₁ rest₁ = TerminalPath.cons h₂ rest₂) :
    rest₁ = rest₂ := by
  injection heq

/-- `TerminalPath.mask σ` is injective on `TerminalPath c σ₀`. -/
theorem mask_injective (σ : State Var) {c : Cmd L} {σ₀ : State Var} :
    Function.Injective (TerminalPath.mask (L := L) σ (c := c) (σ₀ := σ₀)) := by
  intro π₁
  induction π₁ with
  | @single c σ₀ τ₁ l₁ h₁ =>
    intro π₂ heq
    have hl : (TerminalPath.single h₁).firstLabel = π₂.firstLabel := by
      rw [← firstLabel_mask σ (TerminalPath.single h₁), ← firstLabel_mask σ π₂]
      exact congr_arg firstLabel heq
    cases π₂ with
    | @single _ _ τ₂ l₂ h₂ =>
      dsimp only [firstLabel] at hl
      subst hl
      have hτ := Step.label_det h₁ h₂
      cases hτ
      rfl
    | cons _ _ => cases heq
  | @cons c c₁' σ₀ σ₁' l₁ h₁ rest₁ ih =>
    intro π₂ heq
    have hl : (TerminalPath.cons h₁ rest₁).firstLabel = π₂.firstLabel := by
      rw [← firstLabel_mask σ (TerminalPath.cons h₁ rest₁), ← firstLabel_mask σ π₂]
      exact congr_arg firstLabel heq
    cases π₂ with
    | single _ => cases heq
    | @cons _ c₂' _ σ₂' l₂ h₂ rest₂ =>
      dsimp only [firstLabel] at hl
      subst hl
      have hmid := Step.label_det h₁ h₂
      cases hmid
      have hrest : rest₁.mask σ = rest₂.mask σ := cons_tail_eq heq
      rw [ih hrest]

end TerminalPath

/-- A faulting execution path from `C, σ` to `fault`. -/
inductive FaultPath {Var : Type u} {L : ExprSignature Var} : Cmd L → State Var → Type u where
  /-- Direct fault transition. -/
  | single {c : Cmd L} {σ : State Var} (h : Step (.running c σ) .det .fault) : FaultPath c σ
  /-- Nonterminal transition followed by a faulting path. -/
  | cons {c c' : Cmd L} {σ σ' : State Var} {l : StepLabel}
      (h : Step (.running c σ) l (.running c' σ'))
      (rest : FaultPath c' σ') : FaultPath c σ

namespace FaultPath

variable {Var : Type u} {L : ExprSignature Var}

/-- Probability weight of a faulting path. -/
noncomputable def prob : ∀ {c : Cmd L} {σ : State Var}, FaultPath c σ → ℝ≥0∞
  | _, _, .single _ => 1
  | _, _, .cons (l := l) _ rest => l.weight * rest.prob

/-- Length of a faulting path (always `≥ 1`). -/
def length : ∀ {c : Cmd L} {σ : State Var}, FaultPath c σ → ℕ
  | _, _, .single _ => 1
  | _, _, .cons _ rest => rest.length + 1

/-- Every faulting path has strictly positive probability. -/
theorem prob_ne_zero : ∀ {c : Cmd L} {σ : State Var} (φ : FaultPath c σ), φ.prob ≠ 0
  | _, _, .single _ => one_ne_zero
  | _, _, .cons h rest => mul_ne_zero (Step.weight_ne_zero h) rest.prob_ne_zero

/-- Every faulting path witnesses reachability `C, σ →* fault`. -/
theorem toReflTransGen : ∀ {c : Cmd L} {σ : State Var} (_ : FaultPath c σ),
    Relation.ReflTransGen StepAny (.running c σ) .fault
  | _, _, .single h => Relation.ReflTransGen.single (stepAny_iff.mpr ⟨.det, h⟩)
  | _, _, .cons h rest => Relation.ReflTransGen.head (stepAny_iff.mpr ⟨_, h⟩) rest.toReflTransGen

end FaultPath

private theorem faultPath_of_reflTransGen_aux {Var : Type u} {L : ExprSignature Var}
    {u v : Config L} (h : Relation.ReflTransGen StepAny u v) :
    ∀ {c : Cmd L} {σ : State Var}, u = .running c σ → v = .fault → Nonempty (FaultPath c σ) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro c σ hu hv
    rw [hu] at hv
    cases hv
  | @head a mid hstep hrest ih =>
    intro c σ hu hv
    subst hu
    obtain ⟨l, hl⟩ := stepAny_iff.mp hstep
    cases mid with
    | running c' σ' =>
      obtain ⟨rest⟩ := ih rfl hv
      exact ⟨.cons hl rest⟩
    | terminal _ =>
      cases hrest using Relation.ReflTransGen.head_induction_on with
      | refl => cases hv
      | head hs _ =>
        obtain ⟨_, hstep'⟩ := stepAny_iff.mp hs
        exact absurd hstep' Step.not_from_terminal
    | fault =>
      have hdet := Step.label_eq_det_of_fault hl
      subst hdet
      exact ⟨.single hl⟩

/-- Fault-freeness is equivalent to having no faulting paths. -/
theorem faultFree_iff_isEmpty_faultPath {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    FaultFree c σ ↔ IsEmpty (FaultPath c σ) := by
  rw [faultFree_iff]
  constructor
  · intro hff
    exact ⟨fun φ ↦ hff φ.toReflTransGen⟩
  · intro hemp hreach
    obtain ⟨φ⟩ := faultPath_of_reflTransGen_aux hreach rfl rfl
    exact hemp.false φ

/-- An `n`-step nonterminal execution path from `C₀, σ₀`. -/
inductive NontermPath {Var : Type u} {L : ExprSignature Var} :
    ℕ → Cmd L → State Var → Type u where
  /-- Zero-step path remaining at `C, σ`. -/
  | nil {c : Cmd L} {σ : State Var} : NontermPath 0 c σ
  /-- One nonterminal transition followed by an `n`-step nonterminal path. -/
  | cons {n : ℕ} {c c' : Cmd L} {σ σ' : State Var} {l : StepLabel}
      (h : Step (.running c σ) l (.running c' σ'))
      (rest : NontermPath n c' σ') : NontermPath (n + 1) c σ

namespace NontermPath

variable {Var : Type u} {L : ExprSignature Var}

/-- Probability weight of an `n`-step nonterminal path. -/
noncomputable def prob : ∀ {n : ℕ} {c : Cmd L} {σ : State Var}, NontermPath n c σ → ℝ≥0∞
  | _, _, _, .nil => 1
  | _, _, _, .cons (l := l) _ rest => l.weight * rest.prob

/-- Ending command of a nonterminal path. -/
def endCmd : ∀ {n : ℕ} {c : Cmd L} {σ : State Var}, NontermPath n c σ → Cmd L
  | _, c, _, .nil => c
  | _, _, _, .cons _ rest => rest.endCmd

/-- Ending state of a nonterminal path. -/
def endState : ∀ {n : ℕ} {c : Cmd L} {σ : State Var}, NontermPath n c σ → State Var
  | _, _, σ, .nil => σ
  | _, _, _, .cons _ rest => rest.endState

private def firstLabel : ∀ {n : ℕ} {c : Cmd L} {σ : State Var},
    NontermPath (n + 1) c σ → StepLabel
  | _, _, _, .cons (l := l) _ _ => l

/-- Masking an `n`-step nonterminal path by `σ`. -/
def mask (σ : State Var) : ∀ {n : ℕ} {c : Cmd L} {σ₀ : State Var},
    NontermPath n c σ₀ → NontermPath n c (σ.mask σ₀)
  | _, _, _, .nil => .nil
  | _, _, _, .cons h rest => .cons (Step.mask_running σ h) (rest.mask σ)

@[simp]
theorem prob_mask (σ : State Var) :
    ∀ {n : ℕ} {c : Cmd L} {σ₀ : State Var} (γ : NontermPath n c σ₀),
    (γ.mask σ).prob = γ.prob
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ rest => by simp [mask, prob, prob_mask σ rest]

@[simp]
theorem endCmd_mask (σ : State Var) :
    ∀ {n : ℕ} {c : Cmd L} {σ₀ : State Var} (γ : NontermPath n c σ₀),
    (γ.mask σ).endCmd = γ.endCmd
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ rest => endCmd_mask σ rest

@[simp]
theorem endState_mask (σ : State Var) :
    ∀ {n : ℕ} {c : Cmd L} {σ₀ : State Var} (γ : NontermPath n c σ₀),
    (γ.mask σ).endState = σ.mask γ.endState
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ rest => endState_mask σ rest

private theorem firstLabel_mask (σ : State Var) :
    ∀ {n : ℕ} {c : Cmd L} {σ₀ : State Var} (γ : NontermPath (n + 1) c σ₀),
    (γ.mask σ).firstLabel = γ.firstLabel
  | _, _, _, .cons _ _ => rfl

private theorem cons_tail_eq {n : ℕ} {c c' : Cmd L} {σ σ' : State Var} {l : StepLabel}
    {h₁ h₂ : Step (.running c σ) l (.running c' σ')}
    {rest₁ rest₂ : NontermPath n c' σ'}
    (heq : NontermPath.cons h₁ rest₁ = NontermPath.cons h₂ rest₂) :
    rest₁ = rest₂ := by
  injection heq

/-- `NontermPath.mask σ` is injective. -/
theorem mask_injective (σ : State Var) {n : ℕ} {c : Cmd L} {σ₀ : State Var} :
    Function.Injective (NontermPath.mask (L := L) σ (n := n) (c := c) (σ₀ := σ₀)) := by
  intro γ₁
  induction γ₁ with
  | nil =>
    intro γ₂ _
    cases γ₂
    rfl
  | @cons n c c₁' σ₀ σ₁' l₁ h₁ rest₁ ih =>
    intro γ₂ heq
    have hl : (NontermPath.cons h₁ rest₁).firstLabel = γ₂.firstLabel := by
      rw [← firstLabel_mask σ (NontermPath.cons h₁ rest₁), ← firstLabel_mask σ γ₂]
      exact congr_arg firstLabel heq
    cases γ₂ with
    | @cons _ _ c₂' _ σ₂' l₂ h₂ rest₂ =>
      dsimp only [firstLabel] at hl
      subst hl
      have hmid := Step.label_det h₁ h₂
      cases hmid
      have hrest : rest₁.mask σ = rest₂.mask σ := cons_tail_eq heq
      rw [ih hrest]
      rfl

end NontermPath

/-- An infinite execution path `ζ ∈ IP_{C₀, σ₀}` of nonterminal configurations (Eq. 9 /
`eqn:infinite-path`). -/
structure InfinitePath {Var : Type u} {L : ExprSignature Var}
    (c₀ : Cmd L) (σ₀ : State Var) : Type u where
  /-- Sequence of commands along the infinite execution. -/
  cmd : ℕ → Cmd L
  /-- Sequence of states along the infinite execution. -/
  state : ℕ → State Var
  /-- Sequence of transition labels along the infinite execution. -/
  label : ℕ → StepLabel
  /-- Initial command equals `c₀`. -/
  cmd_zero : cmd 0 = c₀
  /-- Initial state equals `σ₀`. -/
  state_zero : state 0 = σ₀
  /-- Each transition is a valid operational step. -/
  step : ∀ n : ℕ,
    Step (.running (cmd n) (state n)) (label n) (.running (cmd (n + 1)) (state (n + 1)))

namespace InfinitePath

variable {Var : Type u} {L : ExprSignature Var}

/-- Tail of an infinite path obtained by dropping the first step. -/
def tail {c₀ : Cmd L} {σ₀ : State Var} (ζ : InfinitePath c₀ σ₀) :
    InfinitePath (ζ.cmd 1) (ζ.state 1) where
  cmd k := ζ.cmd (k + 1)
  state k := ζ.state (k + 1)
  label k := ζ.label (k + 1)
  cmd_zero := rfl
  state_zero := rfl
  step k := ζ.step (k + 1)

/-- Prepend a nonterminal step to an infinite path. -/
def cons {c c' : Cmd L} {σ σ' : State Var} {l : StepLabel}
    (h : Step (.running c σ) l (.running c' σ')) (ζ : InfinitePath c' σ') :
    InfinitePath c σ where
  cmd
    | 0 => c
    | k + 1 => ζ.cmd k
  state
    | 0 => σ
    | k + 1 => ζ.state k
  label
    | 0 => l
    | k + 1 => ζ.label k
  cmd_zero := rfl
  state_zero := rfl
  step
    | 0 => by simpa [ζ.cmd_zero, ζ.state_zero] using h
    | k + 1 => ζ.step k

/-- Lemma 3 (`lemma:masking`, infinite paths): masking an infinite path `ζ ∈ IP_{C₀, σ₀}` by `σ`
yields an infinite path `⟨σ⟩ ζ ∈ IP_{C₀, ⟨σ⟩ σ₀}`. -/
def mask (σ : State Var) {c₀ : Cmd L} {σ₀ : State Var} (ζ : InfinitePath c₀ σ₀) :
    InfinitePath c₀ (σ.mask σ₀) where
  cmd := ζ.cmd
  state k := σ.mask (ζ.state k)
  label := ζ.label
  cmd_zero := ζ.cmd_zero
  state_zero := congr_arg σ.mask ζ.state_zero
  step k := Step.mask_running σ (ζ.step k)

/-- The `n`-step prefix of an infinite path as a `NontermPath`. -/
def take : ∀ (n : ℕ) {c₀ : Cmd L} {σ₀ : State Var}, InfinitePath c₀ σ₀ → NontermPath n c₀ σ₀
  | 0, _, _, _ => .nil
  | n + 1, _, _, ζ =>
    .cons (by simpa [ζ.cmd_zero, ζ.state_zero] using ζ.step 0) (take n ζ.tail)

/-- Prepending a `NontermPath` to an `InfinitePath` from its end configuration yields an
`InfinitePath`. -/
def append : ∀ {n : ℕ} {c₀ : Cmd L} {σ₀ : State Var} (γ : NontermPath n c₀ σ₀),
    InfinitePath γ.endCmd γ.endState → InfinitePath c₀ σ₀
  | _, _, _, .nil, ζ => ζ
  | _, _, _, .cons h rest, ζ => .cons h (append rest ζ)

private theorem take_cons {n : ℕ} {c c' : Cmd L} {σ σ' : State Var} {l : StepLabel}
    (h : Step (.running c σ) l (.running c' σ')) (ζ : InfinitePath c' σ') :
    (cons h ζ).take (n + 1) = .cons h (ζ.take n) := by
  rcases ζ with ⟨cmd, state, label, rfl, rfl, hstep⟩
  rfl

/-- `take n (append γ ζ) = γ`. -/
theorem take_append : ∀ {n : ℕ} {c₀ : Cmd L} {σ₀ : State Var} (γ : NontermPath n c₀ σ₀)
    (ζ : InfinitePath γ.endCmd γ.endState), (append γ ζ).take n = γ
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h rest, ζ => by
    rw [append, take_cons, take_append rest ζ]

/-- An `n`-step nonterminal path `γ` lies in `IP_{C₀, σ₀}|_n` iff its end configuration admits an
infinite path. -/
theorem mem_range_take_iff {n : ℕ} {c₀ : Cmd L} {σ₀ : State Var} (γ : NontermPath n c₀ σ₀) :
    (∃ ζ : InfinitePath c₀ σ₀, ζ.take n = γ) ↔ Nonempty (InfinitePath γ.endCmd γ.endState) := by
  constructor
  · rintro ⟨ζ, rfl⟩
    induction n generalizing c₀ σ₀ with
    | zero => exact ⟨ζ⟩
    | succ n ih => exact ih ζ.tail
  · rintro ⟨ζ⟩
    exact ⟨append γ ζ, take_append γ ζ⟩

end InfinitePath

/-! ### Termination probability, divergence probability, and Equation (11) -/

/-- Termination probability `Pr[C, σ terminates] := ∑_{π ∈ TP_{C, σ}} Pr(π)` (Section 3). -/
noncomputable def termProb {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) : ℝ≥0∞ :=
  ∑' π : TerminalPath c σ, π.prob

/-- Almost sure termination: `Pr[C, σ terminates] = 1` (Section 3). -/
def Terminating {Var : Type u} {L : ExprSignature Var} (c : Cmd L) (σ : State Var) : Prop :=
  termProb c σ = 1

/-- Characterization of `Terminating` via `termProb`. -/
theorem terminating_iff {Var : Type u} {L : ExprSignature Var} (c : Cmd L) (σ : State Var) :
    Terminating c σ ↔ termProb c σ = 1 :=
  Iff.rfl

/-- Characterization of `Terminating` as `∑' π, π.prob = 1`. -/
theorem terminating_iff_tsum_prob {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    Terminating c σ ↔ ∑' π : TerminalPath c σ, π.prob = 1 :=
  Iff.rfl

/-- Fault probability `∑_{φ ∈ FP_{C, σ}} Pr(φ)`. -/
noncomputable def faultProb {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) : ℝ≥0∞ :=
  ∑' φ : FaultPath c σ, φ.prob

/-- Total probability mass of all `n`-step prefixes of infinite paths in `IP_{C, σ}|_n`. -/
noncomputable def infPrefixMass {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (n : ℕ) : ℝ≥0∞ :=
  ∑' γ : NontermPath n c σ, by
    classical exact if Nonempty (InfinitePath γ.endCmd γ.endState) then γ.prob else 0

/-- Divergence probability `Pr[C, σ diverges] := lim_{n → ∞} ∑_{γ ∈ IP_{C, σ}|_n} Pr(γ)`
(Eq. 10 / `eqn:divergence-prob`). -/
noncomputable def divProb {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) : ℝ≥0∞ :=
  ⨅ n : ℕ, infPrefixMass c σ n

/-- Total probability mass of terminal paths of length `≤ n`. -/
private noncomputable def termMassLe {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (n : ℕ) : ℝ≥0∞ :=
  ∑' π : TerminalPath c σ, if π.length ≤ n then π.prob else 0

/-- Total probability mass of faulting paths of length `≤ n`. -/
private noncomputable def faultMassLe {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (n : ℕ) : ℝ≥0∞ :=
  ∑' φ : FaultPath c σ, if φ.length ≤ n then φ.prob else 0

/-- Total probability mass of all `n`-step nonterminal paths. -/
private noncomputable def nontermMass {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (n : ℕ) : ℝ≥0∞ :=
  ∑' γ : NontermPath n c σ, γ.prob

private def terminalPathSplitEquiv {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    TerminalPath c σ ≃
      Σ p : {p : StepLabel × Config L // Step (.running c σ) p.1 p.2},
        match p.1.2 with
        | .terminal _ => PUnit.{u + 1}
        | .running c' σ' => TerminalPath c' σ'
        | .fault => PEmpty.{u + 1} where
  toFun
    | .single h => ⟨⟨(_, .terminal _), h⟩, PUnit.unit⟩
    | .cons h rest => ⟨⟨(_, .running _ _), h⟩, rest⟩
  invFun
    | ⟨⟨(_, .terminal _), h⟩, PUnit.unit⟩ => .single h
    | ⟨⟨(_, .running _ _), h⟩, rest⟩ => .cons h rest
    | ⟨⟨(_, .fault), _⟩, e⟩ => PEmpty.elim e
  left_inv π := by cases π <;> rfl
  right_inv x := by
    rcases x with ⟨⟨⟨l, cfg⟩, h⟩, y⟩
    cases cfg with
    | terminal _ => cases y; rfl
    | running _ _ => rfl
    | fault => exact PEmpty.elim y

private def faultPathSplitEquiv {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    FaultPath c σ ≃
      Σ p : {p : StepLabel × Config L // Step (.running c σ) p.1 p.2},
        match p.1.2 with
        | .terminal _ => PEmpty.{u + 1}
        | .running c' σ' => FaultPath c' σ'
        | .fault => PUnit.{u + 1} where
  toFun
    | .single h => ⟨⟨(.det, .fault), h⟩, PUnit.unit⟩
    | .cons h rest => ⟨⟨(_, .running _ _), h⟩, rest⟩
  invFun
    | ⟨⟨(_, .terminal _), _⟩, e⟩ => PEmpty.elim e
    | ⟨⟨(_, .running _ _), h⟩, rest⟩ => .cons h rest
    | ⟨⟨(_, .fault), h⟩, PUnit.unit⟩ => .single (Step.label_eq_det_of_fault h ▸ h)
  left_inv φ := by cases φ <;> rfl
  right_inv x := by
    rcases x with ⟨⟨⟨l, cfg⟩, h⟩, y⟩
    cases cfg with
    | terminal _ => exact PEmpty.elim y
    | running _ _ => rfl
    | fault =>
      cases y
      have hl := Step.label_eq_det_of_fault h
      subst hl
      rfl

private def nontermPathSplitEquiv {Var : Type u} {L : ExprSignature Var}
    (n : ℕ) (c : Cmd L) (σ : State Var) :
    NontermPath (n + 1) c σ ≃
      Σ p : {p : StepLabel × Config L // Step (.running c σ) p.1 p.2},
        match p.1.2 with
        | .terminal _ => PEmpty.{u + 1}
        | .running c' σ' => NontermPath n c' σ'
        | .fault => PEmpty.{u + 1} where
  toFun
    | .cons h rest => ⟨⟨(_, .running _ _), h⟩, rest⟩
  invFun
    | ⟨⟨(_, .terminal _), _⟩, e⟩ => PEmpty.elim e
    | ⟨⟨(_, .running _ _), h⟩, rest⟩ => .cons h rest
    | ⟨⟨(_, .fault), _⟩, e⟩ => PEmpty.elim e
  left_inv γ := by cases γ; rfl
  right_inv x := by
    rcases x with ⟨⟨⟨l, cfg⟩, h⟩, y⟩
    cases cfg with
    | terminal _ => exact PEmpty.elim y
    | running _ _ => rfl
    | fault => exact PEmpty.elim y

private theorem termProb_eq_tsum_stepDist {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    termProb c σ = ∑' p : StepLabel × Config L, stepDist c σ p *
      match p.2 with
      | .terminal _ => 1
      | .running c' σ' => termProb c' σ'
      | .fault => 0 := by
  rw [termProb, ← (terminalPathSplitEquiv c σ).symm.tsum_eq, tsum_sigma',
    ← tsum_stepOut_eq_tsum_stepDist]
  congr 1
  ext ⟨⟨l, cfg⟩, h⟩
  cases cfg with
  | terminal τ => simp [terminalPathSplitEquiv]
  | running c' σ' =>
    simp only [terminalPathSplitEquiv, Equiv.coe_fn_symm_mk, TerminalPath.prob,
      ENNReal.tsum_mul_left, termProb]
  | fault => simp

private theorem faultProb_eq_tsum_stepDist {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    faultProb c σ = ∑' p : StepLabel × Config L, stepDist c σ p *
      match p.2 with
      | .terminal _ => 0
      | .running c' σ' => faultProb c' σ'
      | .fault => 1 := by
  rw [faultProb, ← (faultPathSplitEquiv c σ).symm.tsum_eq, tsum_sigma',
    ← tsum_stepOut_eq_tsum_stepDist]
  congr 1
  ext ⟨⟨l, cfg⟩, h⟩
  cases cfg with
  | terminal τ => simp
  | running c' σ' =>
    simp only [faultPathSplitEquiv, Equiv.coe_fn_symm_mk, FaultPath.prob,
      ENNReal.tsum_mul_left, faultProb]
  | fault =>
    have hl := Step.label_eq_det_of_fault h
    subst hl
    simp [faultPathSplitEquiv, FaultPath.prob]

private theorem termMassLe_succ_eq_tsum_stepDist {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (n : ℕ) :
    termMassLe c σ (n + 1) = ∑' p : StepLabel × Config L, stepDist c σ p *
      match p.2 with
      | .terminal _ => 1
      | .running c' σ' => termMassLe c' σ' n
      | .fault => 0 := by
  rw [termMassLe, ← (terminalPathSplitEquiv c σ).symm.tsum_eq, tsum_sigma',
    ← tsum_stepOut_eq_tsum_stepDist]
  congr 1
  ext ⟨⟨l, cfg⟩, h⟩
  cases cfg with
  | terminal τ => simp [terminalPathSplitEquiv, TerminalPath.length]
  | running c' σ' =>
    simp only [terminalPathSplitEquiv, Equiv.coe_fn_symm_mk, TerminalPath.prob,
      TerminalPath.length, Nat.add_le_add_iff_right, termMassLe, ← ENNReal.tsum_mul_left]
    congr 1
    ext rest
    split_ifs <;> simp
  | fault => simp

private theorem faultMassLe_succ_eq_tsum_stepDist {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (n : ℕ) :
    faultMassLe c σ (n + 1) = ∑' p : StepLabel × Config L, stepDist c σ p *
      match p.2 with
      | .terminal _ => 0
      | .running c' σ' => faultMassLe c' σ' n
      | .fault => 1 := by
  rw [faultMassLe, ← (faultPathSplitEquiv c σ).symm.tsum_eq, tsum_sigma',
    ← tsum_stepOut_eq_tsum_stepDist]
  congr 1
  ext ⟨⟨l, cfg⟩, h⟩
  cases cfg with
  | terminal τ => simp
  | running c' σ' =>
    simp only [faultPathSplitEquiv, Equiv.coe_fn_symm_mk, FaultPath.prob,
      FaultPath.length, Nat.add_le_add_iff_right, faultMassLe, ← ENNReal.tsum_mul_left]
    congr 1
    ext rest
    split_ifs <;> simp
  | fault =>
    have hl := Step.label_eq_det_of_fault h
    subst hl
    simp [faultPathSplitEquiv, FaultPath.prob, FaultPath.length]

private theorem nontermMass_succ_eq_tsum_stepDist {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (n : ℕ) :
    nontermMass c σ (n + 1) = ∑' p : StepLabel × Config L, stepDist c σ p *
      match p.2 with
      | .terminal _ => 0
      | .running c' σ' => nontermMass c' σ' n
      | .fault => 0 := by
  rw [nontermMass, ← (nontermPathSplitEquiv n c σ).symm.tsum_eq, tsum_sigma',
    ← tsum_stepOut_eq_tsum_stepDist]
  congr 1
  ext ⟨⟨l, cfg⟩, h⟩
  cases cfg with
  | terminal _ => simp
  | running c' σ' =>
    simp only [nontermPathSplitEquiv, Equiv.coe_fn_symm_mk, NontermPath.prob,
      ENNReal.tsum_mul_left, nontermMass]
  | fault => simp

private theorem infPrefixMass_succ_eq_tsum_stepDist {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (n : ℕ) :
    infPrefixMass c σ (n + 1) = ∑' p : StepLabel × Config L, stepDist c σ p *
      match p.2 with
      | .terminal _ => 0
      | .running c' σ' => infPrefixMass c' σ' n
      | .fault => 0 := by
  classical
  rw [infPrefixMass, ← (nontermPathSplitEquiv n c σ).symm.tsum_eq, tsum_sigma',
    ← tsum_stepOut_eq_tsum_stepDist]
  congr 1
  ext ⟨⟨l, cfg⟩, h⟩
  cases cfg with
  | terminal _ => simp
  | running c' σ' =>
    simp only [nontermPathSplitEquiv, Equiv.coe_fn_symm_mk, NontermPath.prob,
      NontermPath.endCmd, NontermPath.endState, infPrefixMass, ← ENNReal.tsum_mul_left]
    congr 1
    ext rest
    split_ifs <;> simp
  | fault => simp

private theorem tsum_nontermPath_zero {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (f : NontermPath 0 c σ → ℝ≥0∞) :
    (∑' γ : NontermPath 0 c σ, f γ) = f .nil :=
  tsum_eq_single NontermPath.nil fun γ h ↦ absurd (by cases γ; rfl) h

private theorem termMassLe_zero {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) : termMassLe c σ 0 = 0 := by
  rw [termMassLe]
  apply tsum_eq_zero_iff.mpr
  intro π
  cases π <;> simp [TerminalPath.length]

private theorem faultMassLe_zero {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) : faultMassLe c σ 0 = 0 := by
  rw [faultMassLe]
  apply tsum_eq_zero_iff.mpr
  intro φ
  cases φ <;> simp [FaultPath.length]

private theorem nontermMass_zero {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) : nontermMass c σ 0 = 1 := by
  rw [nontermMass, tsum_nontermPath_zero]
  rfl

private theorem mass_conservation_step {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (n : ℕ) :
    termMassLe c σ n + faultMassLe c σ n + nontermMass c σ n = 1 := by
  induction n generalizing c σ with
  | zero =>
    rw [termMassLe_zero, faultMassLe_zero, nontermMass_zero]
    simp
  | succ n ih =>
    rw [termMassLe_succ_eq_tsum_stepDist, faultMassLe_succ_eq_tsum_stepDist,
      nontermMass_succ_eq_tsum_stepDist, ← tsum_add, ← tsum_add]
    have hterm : ∀ p : StepLabel × Config L,
        stepDist c σ p *
            (match p.2 with
              | .terminal _ => 1
              | .running c' σ' => termMassLe c' σ' n
              | .fault => 0) +
          stepDist c σ p *
            (match p.2 with
              | .terminal _ => 0
              | .running c' σ' => faultMassLe c' σ' n
              | .fault => 1) +
          stepDist c σ p *
            (match p.2 with
              | .terminal _ => 0
              | .running c' σ' => nontermMass c' σ' n
              | .fault => 0) =
        stepDist c σ p := by
      rintro ⟨l, cfg⟩
      cases cfg with
      | terminal _ => simp
      | fault => simp
      | running c' σ' =>
        rw [← mul_add, ← mul_add, ih c' σ', mul_one]
    simp_rw [hterm]
    exact (stepDist c σ).tsum_coe

/-- Well-founded induction: if `(C, σ)` has no infinite execution path, then its termination and
fault probabilities sum to `1`. -/
private theorem termProb_add_faultProb_eq_one_of_isEmpty_infinitePath
    {Var : Type u} {L : ExprSignature Var} (c : Cmd L) (σ : State Var)
    (hemp : IsEmpty (InfinitePath c σ)) :
    termProb c σ + faultProb c σ = 1 := by
  let S := {v : Cmd L × State Var // IsEmpty (InfinitePath v.1 v.2)}
  let rel : S → S → Prop :=
    fun w v ↦ ∃ l : StepLabel, Step (.running v.1.1 v.1.2) l (.running w.1.1 w.1.2)
  have hwf : WellFounded rel := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
    choose lbl hlbl using hf
    have hinf : InfinitePath (f 0).1.1 (f 0).1.2 :=
      { cmd := fun n ↦ (f n).1.1
        state := fun n ↦ (f n).1.2
        label := lbl
        cmd_zero := rfl
        state_zero := rfl
        step := hlbl }
    exact (f 0).2.false hinf
  have hmain : ∀ v : S, termProb v.1.1 v.1.2 + faultProb v.1.1 v.1.2 = 1 := by
    intro v
    refine hwf.induction (C := fun v ↦ termProb v.1.1 v.1.2 + faultProb v.1.1 v.1.2 = 1) v ?_
    intro ⟨⟨c₀, σ₀⟩, hv⟩ ih
    rw [termProb_eq_tsum_stepDist, faultProb_eq_tsum_stepDist, ← tsum_add]
    have hterm : ∀ p : StepLabel × Config L,
        stepDist c₀ σ₀ p *
            (match p.2 with
              | .terminal _ => 1
              | .running c' σ' => termProb c' σ'
              | .fault => 0) +
          stepDist c₀ σ₀ p *
            (match p.2 with
              | .terminal _ => 0
              | .running c' σ' => faultProb c' σ'
              | .fault => 1) =
        stepDist c₀ σ₀ p := by
      rintro ⟨l, cfg⟩
      cases cfg with
      | terminal _ => simp
      | fault => simp
      | running c' σ' =>
        by_cases hstep : Step (.running c₀ σ₀) l (.running c' σ')
        · have hemp' : IsEmpty (InfinitePath c' σ') :=
            ⟨fun ζ ↦ hv.false (InfinitePath.cons hstep ζ)⟩
          have hih := ih ⟨(c', σ'), hemp'⟩ ⟨l, hstep⟩
          rw [← mul_add, hih, mul_one]
        · have hzero : stepDist c₀ σ₀ (l, .running c' σ') = 0 := by
            classical
            rw [stepDist_apply]
            simp [hstep]
          simp [hzero]
    simp_rw [hterm]
    exact (stepDist c₀ σ₀).tsum_coe
  exact hmain ⟨(c, σ), hemp⟩

private theorem termProb_add_faultProb_eq_prefix_add_nonterm
    {Var : Type u} {L : ExprSignature Var} (c : Cmd L) (σ : State Var) (n : ℕ) :
    termProb c σ + faultProb c σ =
      termMassLe c σ n + faultMassLe c σ n +
        ∑' γ : NontermPath n c σ,
          γ.prob * (termProb γ.endCmd γ.endState + faultProb γ.endCmd γ.endState) := by
  induction n generalizing c σ with
  | zero =>
    rw [termMassLe_zero, faultMassLe_zero, zero_add, zero_add, tsum_nontermPath_zero]
    simp [NontermPath.prob, NontermPath.endCmd, NontermPath.endState]
  | succ n ih =>
    rw [termProb_eq_tsum_stepDist, faultProb_eq_tsum_stepDist, ← tsum_add,
      termMassLe_succ_eq_tsum_stepDist, faultMassLe_succ_eq_tsum_stepDist, ← tsum_add]
    have hsplitNonterm :
        (∑' γ : NontermPath (n + 1) c σ,
          γ.prob * (termProb γ.endCmd γ.endState + faultProb γ.endCmd γ.endState)) =
        ∑' p : StepLabel × Config L, stepDist c σ p *
          match p.2 with
          | .terminal _ => 0
          | .running c' σ' =>
            ∑' rest : NontermPath n c' σ',
              rest.prob * (termProb rest.endCmd rest.endState + faultProb rest.endCmd rest.endState)
          | .fault => 0 := by
      rw [← (nontermPathSplitEquiv n c σ).symm.tsum_eq, tsum_sigma',
        ← tsum_stepOut_eq_tsum_stepDist]
      congr 1
      ext ⟨⟨l, cfg⟩, h⟩
      cases cfg with
      | terminal _ => simp
      | fault => simp
      | running c' σ' =>
        simp only [nontermPathSplitEquiv, Equiv.coe_fn_symm_mk, NontermPath.prob,
          NontermPath.endCmd, NontermPath.endState, ← ENNReal.tsum_mul_left, mul_assoc]
    rw [hsplitNonterm, ← tsum_add]
    congr 1
    ext ⟨l, cfg⟩
    cases cfg with
    | terminal _ => simp
    | fault => simp
    | running c' σ' =>
      rw [← mul_add, ← mul_add, ← mul_add, ih c' σ']

private theorem one_le_termProb_add_faultProb_add_infPrefixMass
    {Var : Type u} {L : ExprSignature Var} (c : Cmd L) (σ : State Var) (n : ℕ) :
    1 ≤ termProb c σ + faultProb c σ + infPrefixMass c σ n := by
  classical
  rw [← mass_conservation_step c σ n, termProb_add_faultProb_eq_prefix_add_nonterm c σ n,
    add_assoc (termMassLe c σ n + faultMassLe c σ n)]
  gcongr
  unfold nontermMass infPrefixMass
  rw [← tsum_add]
  refine tsum_le_tsum fun γ ↦ ?_
  by_cases hinf : Nonempty (InfinitePath γ.endCmd γ.endState)
  · simp [hinf]
  · have hemp : IsEmpty (InfinitePath γ.endCmd γ.endState) := not_nonempty_iff.mp hinf
    rw [termProb_add_faultProb_eq_one_of_isEmpty_infinitePath γ.endCmd γ.endState hemp]
    simp [hinf]

private theorem infPrefixMass_le_nontermMass {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (n : ℕ) :
    infPrefixMass c σ n ≤ nontermMass c σ n := by
  classical
  refine tsum_le_tsum fun γ ↦ ?_
  split_ifs <;> simp

private theorem infPrefixMass_antitone {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) : Antitone (infPrefixMass c σ) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n generalizing c σ with
  | zero =>
    classical
    rw [infPrefixMass_succ_eq_tsum_stepDist, infPrefixMass, tsum_nontermPath_zero]
    simp only [NontermPath.endCmd, NontermPath.endState, NontermPath.prob]
    by_cases hinf : Nonempty (InfinitePath c σ)
    · simp only [hinf, ite_true]
      calc
        (∑' p : StepLabel × Config L, stepDist c σ p *
            match p.2 with
            | .terminal _ => 0
            | .running c' σ' => infPrefixMass c' σ' 0
            | .fault => 0)
            ≤ ∑' p : StepLabel × Config L, stepDist c σ p * 1 := by
              refine tsum_le_tsum fun ⟨l, cfg⟩ ↦ ?_
              cases cfg with
              | terminal _ => simp
              | fault => simp
              | running c' σ' =>
                gcongr
                exact (infPrefixMass_le_nontermMass c' σ' 0).trans
                  (le_of_eq (nontermMass_zero c' σ'))
        _ = 1 := by simp [(stepDist c σ).tsum_coe]
    · simp only [hinf, ite_false]
      have hemp : IsEmpty (InfinitePath c σ) := not_nonempty_iff.mp hinf
      rw [le_zero_iff, tsum_eq_zero_iff]
      rintro ⟨l, cfg⟩
      cases cfg with
      | terminal _ => simp
      | fault => simp
      | running c' σ' =>
        by_cases hstep : Step (.running c σ) l (.running c' σ')
        · have hno : ¬ Nonempty (InfinitePath c' σ') :=
            fun ⟨ζ⟩ ↦ hemp.false (InfinitePath.cons hstep ζ)
          have hz : infPrefixMass c' σ' 0 = 0 := by
            rw [infPrefixMass, tsum_nontermPath_zero]
            simp [NontermPath.endCmd, NontermPath.endState, hno]
          simp [hz]
        · have hz : stepDist c σ (l, .running c' σ') = 0 := by
            rw [stepDist_apply]
            simp [hstep]
          simp [hz]
  | succ n ih =>
    rw [infPrefixMass_succ_eq_tsum_stepDist, infPrefixMass_succ_eq_tsum_stepDist]
    refine tsum_le_tsum fun ⟨l, cfg⟩ ↦ ?_
    cases cfg with
    | terminal _ => simp
    | fault => simp
    | running c' σ' =>
      gcongr
      exact ih c' σ'

/-- `infPrefixMass c σ n` converges to `divProb c σ` as `n → ∞` (Eq. 10 / `eqn:divergence-prob`). -/
theorem tendsto_infPrefixMass_divProb {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    Filter.Tendsto (infPrefixMass c σ) Filter.atTop (nhds (divProb c σ)) :=
  tendsto_atTop_iInf (infPrefixMass_antitone c σ)

private theorem iSup_termMassLe {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    ⨆ n : ℕ, termMassLe c σ n = termProb c σ := by
  have hmono : ∀ π : TerminalPath c σ, Monotone fun n ↦ if π.length ≤ n then π.prob else 0 := by
    intro π n m hnm
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hnm) h2
    · exact zero_le
    · exact le_rfl
  change (⨆ n : ℕ, ∑' π : TerminalPath c σ, if π.length ≤ n then π.prob else 0) =
    ∑' π : TerminalPath c σ, π.prob
  rw [← ENNReal.tsum_iSup_of_monotone hmono]
  congr 1
  ext π
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    split_ifs <;> simp
  · exact le_iSup_of_le π.length (by simp)

private theorem iSup_faultMassLe {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    ⨆ n : ℕ, faultMassLe c σ n = faultProb c σ := by
  have hmono : ∀ φ : FaultPath c σ, Monotone fun n ↦ if φ.length ≤ n then φ.prob else 0 := by
    intro φ n m hnm
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hnm) h2
    · exact zero_le
    · exact le_rfl
  change (⨆ n : ℕ, ∑' φ : FaultPath c σ, if φ.length ≤ n then φ.prob else 0) =
    ∑' φ : FaultPath c σ, φ.prob
  rw [← ENNReal.tsum_iSup_of_monotone hmono]
  congr 1
  ext φ
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    split_ifs <;> simp
  · exact le_iSup_of_le φ.length (by simp)

/-- Full probability conservation: termination, fault, and divergence probabilities sum to `1`. -/
theorem termProb_add_faultProb_add_divProb {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    termProb c σ + faultProb c σ + divProb c σ = 1 := by
  refine le_antisymm ?_ ?_
  · have hmonoT : Monotone (termMassLe c σ) := fun n m hnm ↦
      tsum_le_tsum fun π ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1.trans hnm) h2
        · exact zero_le
        · exact le_rfl
    have hmonoF : Monotone (faultMassLe c σ) := fun n m hnm ↦
      tsum_le_tsum fun φ ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1.trans hnm) h2
        · exact zero_le
        · exact le_rfl
    rw [← iSup_termMassLe, ← iSup_faultMassLe,
      ENNReal.iSup_add_iSup_of_monotone hmonoT hmonoF, ENNReal.iSup_add]
    refine iSup_le fun n ↦ ?_
    calc
      termMassLe c σ n + faultMassLe c σ n + divProb c σ
          ≤ termMassLe c σ n + faultMassLe c σ n + infPrefixMass c σ n := by
            gcongr
            exact iInf_le _ n
      _ ≤ termMassLe c σ n + faultMassLe c σ n + nontermMass c σ n := by
            gcongr
            exact infPrefixMass_le_nontermMass c σ n
      _ = 1 := mass_conservation_step c σ n
  · rw [divProb, ENNReal.add_iInf]
    exact le_iInf fun n ↦ one_le_termProb_add_faultProb_add_infPrefixMass c σ n

/-- Equation (11) (`terminate-inequality`): `Pr[C, σ terminates] + Pr[C, σ diverges] ≤ 1`. -/
theorem termProb_add_divProb_le_one {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    termProb c σ + divProb c σ ≤ 1 := by
  calc
    termProb c σ + divProb c σ
        ≤ termProb c σ + faultProb c σ + divProb c σ := by
          rw [add_right_comm]
          exact le_self_add
    _ = 1 := termProb_add_faultProb_add_divProb c σ

/-- Termination probability is at most `1`. -/
theorem termProb_le_one {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) : termProb c σ ≤ 1 :=
  le_self_add.trans (termProb_add_divProb_le_one c σ)

/-- Equality holds in Equation (11) iff `(C, σ)` is fault-free (Section 3). -/
theorem termProb_add_divProb_eq_one_iff_faultFree {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) :
    termProb c σ + divProb c σ = 1 ↔ FaultFree c σ := by
  have hre : termProb c σ + divProb c σ + faultProb c σ = 1 := by
    rw [add_right_comm]
    exact termProb_add_faultProb_add_divProb c σ
  rw [faultFree_iff_isEmpty_faultPath]
  constructor
  · intro heq
    rw [heq] at hre
    have hzero : faultProb c σ = 0 := by
      have h1 : (1 : ℝ≥0∞) + faultProb c σ = 1 + 0 := by simpa using hre
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1
    rw [faultProb, tsum_eq_zero_iff] at hzero
    exact ⟨fun φ ↦ φ.prob_ne_zero (hzero φ)⟩
  · intro hemp
    have hzero : faultProb c σ = 0 := by
      rw [faultProb, tsum_eq_zero_iff]
      intro φ
      exact (hemp.false φ).elim
    simpa [hzero] using hre

/-- Every terminating configuration has zero divergence probability. -/
theorem Terminating.divProb_eq_zero {Var : Type u} {L : ExprSignature Var}
    {c : Cmd L} {σ : State Var} (h : Terminating c σ) :
    divProb c σ = 0 := by
  have hle := termProb_add_divProb_le_one c σ
  rw [Terminating] at h
  rw [h] at hle
  have hle' : (1 : ℝ≥0∞) + divProb c σ ≤ 1 + 0 := by simpa using hle
  have hzero : divProb c σ ≤ 0 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hle'
  exact le_antisymm hzero zero_le

/-- Every terminating configuration is fault-free (Section 3). -/
theorem Terminating.faultFree {Var : Type u} {L : ExprSignature Var}
    {c : Cmd L} {σ : State Var} (h : Terminating c σ) :
    FaultFree c σ := by
  rw [← termProb_add_divProb_eq_one_iff_faultFree, h, h.divProb_eq_zero, add_zero]

/-! ### Terminal state distribution and masking consequences -/

/-- The `PMF` over terminal paths of a terminating configuration. -/
noncomputable def termPathPMF {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (h : Terminating c σ) : PMF (TerminalPath c σ) :=
  ⟨TerminalPath.prob, CompleteLattice.summable.hasSum_iff.mpr h⟩

/-- The induced probability distribution `p_{C, σ}` on terminal states of a terminating
configuration (Eq. 8 / `terminal-dist`). -/
noncomputable def termDist {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (h : Terminating c σ) : PMF (State Var) :=
  (termPathPMF c σ h).map TerminalPath.final

/-- Evaluation formula for `termDist` (Eq. 8 / `terminal-dist`). -/
theorem termDist_apply {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (h : Terminating c σ) (τ : State Var) :
    termDist c σ h τ =
      ∑' π : TerminalPath c σ, by classical exact if τ = π.final then π.prob else 0 := by
  classical
  exact PMF.map_apply TerminalPath.final (termPathPMF c σ h) τ

/-- Support characterization for `termDist`. -/
theorem mem_support_termDist_iff {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ : State Var) (h : Terminating c σ) (τ : State Var) :
    τ ∈ (termDist c σ h).support ↔ ∃ π : TerminalPath c σ, π.final = τ := by
  rw [termDist, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨π, _, hfin⟩
    exact ⟨π, hfin⟩
  · rintro ⟨π, hfin⟩
    exact ⟨π, (PMF.mem_support_iff _ _).mpr π.prob_ne_zero, hfin⟩

/-- Congruence of `termDist` under equality of states. -/
theorem termDist_congr_state {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) {σ₁ σ₂ : State Var} (heq : σ₁ = σ₂)
    (h₁ : Terminating c σ₁) (h₂ : Terminating c σ₂) :
    termDist c σ₁ h₁ = termDist c σ₂ h₂ := by
  subst heq
  rfl

/-- Masking monotonically increases `infPrefixMass`. -/
theorem infPrefixMass_le_mask {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ σ₀ : State Var) (n : ℕ) :
    infPrefixMass c σ₀ n ≤ infPrefixMass c (σ.mask σ₀) n := by
  classical
  let f : NontermPath n c σ₀ → NontermPath n c (σ.mask σ₀) := NontermPath.mask σ
  have hcomp : ∀ γ : NontermPath n c σ₀,
      (if Nonempty (InfinitePath γ.endCmd γ.endState) then γ.prob else 0) ≤
      (if Nonempty (InfinitePath (f γ).endCmd (f γ).endState) then (f γ).prob else 0) := by
    intro γ
    by_cases h : Nonempty (InfinitePath γ.endCmd γ.endState)
    · obtain ⟨ζ⟩ := h
      have h' : Nonempty (InfinitePath (f γ).endCmd (f γ).endState) := by
        refine ⟨?_⟩
        simpa [f, NontermPath.endCmd_mask, NontermPath.endState_mask] using ζ.mask σ
      have h1 : Nonempty (InfinitePath γ.endCmd γ.endState) := ⟨ζ⟩
      simp only [h1, h', ite_true]
      exact le_of_eq (NontermPath.prob_mask σ γ).symm
    · simp only [h, ite_false]
      exact zero_le
  let g : NontermPath n c (σ.mask σ₀) → ℝ≥0∞ :=
    fun γ ↦ if Nonempty (InfinitePath γ.endCmd γ.endState) then γ.prob else 0
  calc
    infPrefixMass c σ₀ n
        ≤ ∑' γ : NontermPath n c σ₀, g (f γ) := tsum_le_tsum hcomp
    _ = ∑' x : Set.range f, g x.1 :=
          (Equiv.ofInjective f (NontermPath.mask_injective σ)).tsum_eq (fun x ↦ g x.1)
    _ = ∑' y : NontermPath n c (σ.mask σ₀), (Set.range f).indicator g y :=
          tsum_subtype (Set.range f) g
    _ ≤ infPrefixMass c (σ.mask σ₀) n :=
          tsum_le_tsum fun y ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) y

/-- Masking monotonically increases divergence probability:
`Pr[C, σ₀ diverges] ≤ Pr[C, ⟨σ⟩ σ₀ diverges]` (used in proof of Theorem 1). -/
theorem divProb_le_mask {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ σ₀ : State Var) :
    divProb c σ₀ ≤ divProb c (σ.mask σ₀) :=
  le_iInf fun n ↦ (iInf_le _ n).trans (infPrefixMass_le_mask c σ σ₀ n)

/-- If `(C, σ₀)` is terminating, then `TerminalPath.mask σ` is a bijection
`TP_{C, σ₀} ≃ TP_{C, ⟨σ⟩ σ₀}` (used to derive Eq. 18 / `pushforward-property`). -/
theorem terminalPath_mask_bijective {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ σ₀ : State Var) (h₀ : Terminating c σ₀) :
    Function.Bijective (TerminalPath.mask (L := L) σ (c := c) (σ₀ := σ₀)) := by
  classical
  have hinj := TerminalPath.mask_injective (L := L) σ (c := c) (σ₀ := σ₀)
  refine ⟨hinj, fun π' ↦ ?_⟩
  by_contra hnot
  have hnotmem : π' ∉ Set.range (TerminalPath.mask σ (c := c) (σ₀ := σ₀)) := hnot
  have hrange : (∑' x : Set.range (TerminalPath.mask σ (c := c) (σ₀ := σ₀)), x.1.prob) = 1 := by
    have hEq := (Equiv.ofInjective _ hinj).tsum_eq (fun x ↦ x.1.prob)
    rw [← hEq]
    rw [Terminating, termProb] at h₀
    simpa [Equiv.ofInjective_apply] using h₀
  have hsum_le : (∑' x : Set.range (TerminalPath.mask σ (c := c) (σ₀ := σ₀)), x.1.prob) +
      π'.prob ≤ termProb c (σ.mask σ₀) := by
    let s : Set (TerminalPath c (σ.mask σ₀)) :=
      Set.range (TerminalPath.mask σ (c := c) (σ₀ := σ₀))
    have hsub1 : (∑' x : s, x.1.prob) =
        ∑' y : TerminalPath c (σ.mask σ₀), s.indicator TerminalPath.prob y :=
      tsum_subtype s TerminalPath.prob
    have hsub2 : π'.prob = ∑' y : TerminalPath c (σ.mask σ₀),
        ({π'} : Set (TerminalPath c (σ.mask σ₀))).indicator TerminalPath.prob y := by
      rw [tsum_eq_single π']
      · simp
      · intro y hy
        simp [Set.indicator, hy]
    rw [hsub1, hsub2, ← tsum_add, termProb]
    refine tsum_le_tsum fun y ↦ ?_
    by_cases hy : y = π'
    · subst hy
      simp [Set.indicator, s, hnotmem]
    · by_cases hys : y ∈ s <;> simp [Set.indicator, hy, hys]
  rw [hrange] at hsum_le
  have hle1 : (1 : ℝ≥0∞) + π'.prob ≤ 1 + 0 := by
    simpa using hsum_le.trans (termProb_le_one c (σ.mask σ₀))
  have hzero : π'.prob = 0 :=
    le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hle1) zero_le
  exact π'.prob_ne_zero hzero

/-- Equation (18) (`pushforward-property`): if `(C, σ₀)` and `(C, ⟨σ⟩ σ₀)` are terminating, then
`p_{C, ⟨σ⟩ σ₀} = (τ ↦ ⟨σ⟩ τ)_!(p_{C, σ₀})`. -/
theorem termDist_mask_eq_map {Var : Type u} {L : ExprSignature Var}
    (c : Cmd L) (σ σ₀ : State Var)
    (h₀ : Terminating c σ₀) (h₁ : Terminating c (σ.mask σ₀)) :
    termDist c (σ.mask σ₀) h₁ = (termDist c σ₀ h₀).map σ.mask := by
  classical
  have hbij := terminalPath_mask_bijective c σ σ₀ h₀
  let e : TerminalPath c σ₀ ≃ TerminalPath c (σ.mask σ₀) := Equiv.ofBijective _ hbij
  have hpath : termPathPMF c (σ.mask σ₀) h₁ = (termPathPMF c σ₀ h₀).map e := by
    ext π'
    rw [PMF.map_apply]
    have hsingle : ∀ π : TerminalPath c σ₀,
        (if π' = e π then termPathPMF c σ₀ h₀ π else 0) =
        if π = e.symm π' then π'.prob else 0 := by
      intro π
      by_cases h : π = e.symm π'
      · subst h
        have heq : e (e.symm π') = π' := e.apply_symm_apply π'
        have hprob : (e.symm π').prob = π'.prob := by
          have hm := TerminalPath.prob_mask σ (e.symm π')
          have he : TerminalPath.mask σ (e.symm π') = π' := heq
          rw [he] at hm
          exact hm.symm
        simp only [heq, ite_true]
        exact hprob
      · have hne : π' ≠ e π := fun heq ↦ h (e.symm_apply_eq.mpr heq).symm
        simp [h, hne]
    simp_rw [hsingle]
    rw [tsum_ite_eq]
    rfl
  rw [termDist, hpath, PMF.map_comp, termDist, PMF.map_comp]
  congr 1
  funext π
  exact TerminalPath.final_mask σ π

end Papers.arxiv_2506_01626
