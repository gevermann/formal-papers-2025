module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import CslibFrontier.Computability.PCP.TwoProverGame.CHSH
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import Papers.arxiv_2509_20350.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonlocal Game Definitions for Noisy CHSH and Magic Square (`arXiv:2509.20350`)

This module defines mixed-state strategies, winning probabilities, observables, trace-error
parameters, and canonical measurement tables for the CHSH game, the constraint–variable Magic
Square game, and their 2-out-of-`n` parallel protocols from Fu, Qin, Xu, and Yao
(`arXiv:2509.20350`).
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum Cslib.PCP
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-- A mixed-state quantum strategy for a two-prover nonlocal game: a shared bipartite density
matrix `state` on `ℂ^ι ⊗ ℂ^κ` together with POVMs for Alice and Bob. -/
structure MixedQuantumStrategy (X Y A B ι κ : Type*)
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  /-- The shared bipartite quantum state. -/
  state : Matrix (ι × κ) (ι × κ) ℂ
  /-- The shared state is a valid density matrix. -/
  isDensity : IsDensityMatrix state
  /-- Alice's POVM for each question `x ∈ X`. -/
  alice : X → POVM A ι
  /-- Bob's POVM for each question `y ∈ Y`. -/
  bob : Y → POVM B κ

/-- Outcome probability `Re(Tr((A^x_a ⊗ B^y_b) φ))` of a mixed-state strategy. -/
noncomputable def MixedQuantumStrategy.prob {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : MixedQuantumStrategy X Y A B ι κ) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) * S.state).trace.re

/-- The quantum value `val*(G, S)` of a mixed-state strategy for a nonlocal game `G`. -/
noncomputable def mixedQuantumWinProb {X Y A B ι κ : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : TwoProverGame X Y A B) [∀ x y a b, Decidable (G.accepts x y a b)]
    (S : MixedQuantumStrategy X Y A B ι κ) : ℝ :=
  ∑ x, ∑ y, (G.questions (x, y)).toReal *
    ∑ a, ∑ b, if G.accepts x y a b then S.prob x y a b else 0

theorem MixedQuantumStrategy.prob_eq {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : MixedQuantumStrategy X Y A B ι κ) (x : X) (y : Y) (a : A) (b : B) :
    S.prob x y a b = (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) * S.state).trace.re := by rfl

theorem mixedQuantumWinProb_eq {X Y A B ι κ : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G : TwoProverGame X Y A B) [∀ x y a b, Decidable (G.accepts x y a b)]
    (S : MixedQuantumStrategy X Y A B ι κ) :
    mixedQuantumWinProb G S =
      ∑ x, ∑ y, (G.questions (x, y)).toReal *
        ∑ a, ∑ b, if G.accepts x y a b then S.prob x y a b else 0 := by rfl

/-- The CHSH nonlocal game (`def-chsh`), recalled 1:1 from `CslibFrontier`. -/
noncomputable abbrev chshGame : TwoProverGame Bool Bool Bool Bool :=
  TwoProverGame.chsh

/-- The CHSH violation `Tr((P₀ ⊗ (Q₀ + Q₁) + P₁ ⊗ (Q₀ - Q₁)) φ)` of observables `P, Q` on `φ`. -/
noncomputable def chshViolation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : Matrix (ι × κ) (ι × κ) ℂ)
    (P : Bool → Matrix ι ι ℂ) (Q : Bool → Matrix κ κ ℂ) : ℝ :=
  (((P false ⊗ₖ (Q false + Q true) + P true ⊗ₖ (Q false - Q true)) * φ).trace).re

/-- The maximum normalized-trace error `ε_tr` of Alice's and Bob's CHSH observables
(`def-chsh-max-trace`). -/
noncomputable def chshTraceError {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Bool → Matrix ι ι ℂ) (Q : Bool → Matrix κ κ ℂ) : ℝ :=
  max (max |(normTrace (P false)).re| |(normTrace (P true)).re|)
      (max |(normTrace (Q false)).re| |(normTrace (Q true)).re|)

theorem chshViolation_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : Matrix (ι × κ) (ι × κ) ℂ) (P : Bool → Matrix ι ι ℂ) (Q : Bool → Matrix κ κ ℂ) :
    chshViolation φ P Q =
      (((P false ⊗ₖ (Q false + Q true) + P true ⊗ₖ (Q false - Q true)) * φ).trace).re := by rfl

theorem chshTraceError_le_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Bool → Matrix ι ι ℂ) (Q : Bool → Matrix κ κ ℂ) (ε : ℝ) :
    chshTraceError P Q ≤ ε ↔
      (|(normTrace (P false)).re| ≤ ε ∧ |(normTrace (P true)).re| ≤ ε) ∧
      (|(normTrace (Q false)).re| ≤ ε ∧ |(normTrace (Q true)).re| ≤ ε) := by
  simp only [chshTraceError, max_le_iff]

theorem chshTraceError_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Bool → Matrix ι ι ℂ) (Q : Bool → Matrix κ κ ℂ) :
    0 ≤ chshTraceError P Q :=
  le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- For a mixed-state CHSH strategy, the winning probability equals `1/2 + v/8`. -/
theorem chsh_winProb_eq_half_add_violation_div_eight {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : MixedQuantumStrategy Bool Bool Bool Bool ι κ) :
    mixedQuantumWinProb chshGame S =
      1 / 2 + chshViolation S.state (fun x => (S.alice x).observable)
        (fun y => (S.bob y).observable) / 8 := by
  have hcell (x y : Bool) :
      (∑ a : Bool, ∑ b : Bool,
        if chshGame.accepts x y a b then S.prob x y a b else 0) =
      1 / 2 + (if x && y then -1 else 1) / 2 *
        ((((S.alice x).observable ⊗ₖ (S.bob y).observable) * S.state).trace).re := by
    set E₀ := (S.alice x).effect false
    set E₁ := (S.alice x).effect true
    set F₀ := (S.bob y).effect false
    set F₁ := (S.bob y).effect true
    have hE : E₀ + E₁ = 1 := by
      simpa [E₀, E₁, Fintype.sum_bool, add_comm] using (S.alice x).sum_effect
    have hF : F₀ + F₁ = 1 := by
      simpa [F₀, F₁, Fintype.sum_bool, add_comm] using (S.bob y).sum_effect
    have h1 : (((E₀ + E₁) ⊗ₖ (F₀ + F₁)) * S.state).trace.re = 1 := by
      rw [hE, hF, one_kronecker_one, Matrix.one_mul, S.isDensity.trace_eq_one, Complex.one_re]
    have hexp1 : (E₀ + E₁) ⊗ₖ (F₀ + F₁) =
        E₀ ⊗ₖ F₀ + E₀ ⊗ₖ F₁ + E₁ ⊗ₖ F₀ + E₁ ⊗ₖ F₁ := by
      ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring
    have hexp2 : (E₀ - E₁) ⊗ₖ (F₀ - F₁) =
        E₀ ⊗ₖ F₀ - E₀ ⊗ₖ F₁ - E₁ ⊗ₖ F₀ + E₁ ⊗ₖ F₁ := by
      ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring
    rw [hexp1, add_mul, add_mul, add_mul, trace_add, trace_add, trace_add,
      Complex.add_re, Complex.add_re, Complex.add_re] at h1
    have hobs : (((S.alice x).observable ⊗ₖ (S.bob y).observable) * S.state).trace.re =
        ((E₀ ⊗ₖ F₀) * S.state).trace.re - ((E₀ ⊗ₖ F₁) * S.state).trace.re -
        ((E₁ ⊗ₖ F₀) * S.state).trace.re + ((E₁ ⊗ₖ F₁) * S.state).trace.re := by
      change (((E₀ - E₁) ⊗ₖ (F₀ - F₁)) * S.state).trace.re = _
      rw [hexp2, add_mul, sub_mul, sub_mul, trace_add, trace_sub, trace_sub,
        Complex.add_re, Complex.sub_re, Complex.sub_re]
    simp only [Fintype.sum_bool, MixedQuantumStrategy.prob, chshGame, TwoProverGame.chsh, hobs]
    cases x <;> cases y <;> simp only [Bool.and_false, Bool.and_true, Bool.xor_false,
      Bool.xor_true, Bool.not_true, Bool.not_false, ite_true, ite_false,
      Bool.false_eq_true, Bool.true_eq_false] <;>
      linarith
  simp only [mixedQuantumWinProb, hcell]
  simp only [chshGame, TwoProverGame.chsh_questions_apply, Fintype.sum_bool,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_true, ite_false, chshViolation]
  have hlin : ((S.alice false).observable ⊗ₖ ((S.bob false).observable + (S.bob true).observable) +
      (S.alice true).observable ⊗ₖ ((S.bob false).observable - (S.bob true).observable)) =
      (S.alice false).observable ⊗ₖ (S.bob false).observable +
      (S.alice false).observable ⊗ₖ (S.bob true).observable +
      (S.alice true).observable ⊗ₖ (S.bob false).observable -
      (S.alice true).observable ⊗ₖ (S.bob true).observable := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]; ring
  rw [hlin, sub_mul, add_mul, add_mul, trace_sub, trace_add, trace_add,
    Complex.sub_re, Complex.add_re, Complex.add_re]
  ring

/-- A line question in the constraint–variable Magic Square game (`def-mgs-game`):
`Sum.inl i` is row `i`, `Sum.inr j` is column `j`. -/
abbrev MSLine : Type := Fin 3 ⊕ Fin 3

/-- A cell `(i, j)` in the `3 × 3` Magic Square grid. -/
abbrev MSCell : Type := Fin 3 × Fin 3

/-- The cell at position `pos` along line `x`. -/
def msLineCell (x : MSLine) (pos : Fin 3) : MSCell :=
  match x with
  | Sum.inl i => (i, pos)
  | Sum.inr j => (pos, j)

/-- The required XOR parity for line `x`: even (`false`, product `+1`) for all lines except
column 3 (`Sum.inr 2`), which requires odd parity (`true`, product `-1`). -/
def msParityTarget (x : MSLine) : Bool :=
  match x with
  | Sum.inr 2 => true
  | _ => false

/-- The XOR parity of a 3-bit assignment `a : Fin 3 → Bool`. -/
def msTripleXor (a : Fin 3 → Bool) : Bool :=
  (a 0 ^^ a 1) ^^ a 2

/-- The sign `±1` corresponding to a Boolean bit (`false ↦ +1`, `true ↦ -1`). -/
def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp] theorem boolSign_false : boolSign false = 1 := by rfl
@[simp] theorem boolSign_true : boolSign true = -1 := by rfl
@[simp] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> norm_num
@[simp] theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by cases b <;> norm_num
@[simp] theorem msLineCell_inl (i pos : Fin 3) : msLineCell (Sum.inl i) pos = (i, pos) := by rfl
@[simp] theorem msLineCell_inr (j pos : Fin 3) : msLineCell (Sum.inr j) pos = (pos, j) := by rfl
@[simp] theorem msParityTarget_inl (i : Fin 3) : msParityTarget (Sum.inl i) = false := by rfl
@[simp] theorem msParityTarget_inr_zero : msParityTarget (Sum.inr 0) = false := by rfl
@[simp] theorem msParityTarget_inr_one : msParityTarget (Sum.inr 1) = false := by rfl
@[simp] theorem msParityTarget_inr_two : msParityTarget (Sum.inr 2) = true := by rfl
theorem msTripleXor_eq (a : Fin 3 → Bool) : msTripleXor a = ((a 0 ^^ a 1) ^^ a 2) := by rfl

/-- Alice's row marginal observable `P^{row}_{i,j}` for cell `(i, j)` in the Magic Square game. -/
noncomputable def msRowObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (i j : Fin 3) : Matrix ι ι ℂ :=
  ∑ a : Fin 3 → Bool, (boolSign (a j) : ℂ) • (alice (Sum.inl i)).effect a

/-- Alice's column marginal observable `P^{column}_{i,j}` for cell `(i, j)`. -/
noncomputable def msColObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (i j : Fin 3) : Matrix ι ι ℂ :=
  ∑ a : Fin 3 → Bool, (boolSign (a i) : ℂ) • (alice (Sum.inr j)).effect a

/-- The maximum normalized-trace error `ε_tr` of a Magic Square strategy (`eqn:traceerror`). -/
noncomputable def msTraceError {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (bob : MSCell → POVM Bool κ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin 3 × Fin 3 =>
    max (max |(normTrace (msRowObs alice p.1 p.2)).re|
             |(normTrace (msColObs alice p.1 p.2)).re|)
        |(normTrace (bob p).observable).re|

/-- Probability of passing the Magic Square parity test for a strategy on state `φ`. -/
noncomputable def msParityPassProb {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (φ : Matrix (ι × κ) (ι × κ) ℂ) (alice : MSLine → POVM (Fin 3 → Bool) ι) : ℝ :=
  (1 / 6 : ℝ) * ∑ x : MSLine, ∑ a : Fin 3 → Bool,
    if msTripleXor a = msParityTarget x then
      (((alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ)) * φ).trace.re
    else 0

/-- Probability of passing the Magic Square consistency test for a strategy on state `φ`. -/
noncomputable def msConsistencyPassProb {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (φ : Matrix (ι × κ) (ι × κ) ℂ)
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (bob : MSCell → POVM Bool κ) : ℝ :=
  (1 / 18 : ℝ) * ∑ x : MSLine, ∑ pos : Fin 3, ∑ a : Fin 3 → Bool, ∑ b : Bool,
    if a pos = b then
      (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re
    else 0

/-- Overall winning probability of the constraint–variable Magic Square game (`def-mgs-game`):
uniform `x ∈ MSLine`, uniform `pos ∈ Fin 3`, winning iff both parity and consistency hold. -/
noncomputable def msWinProb {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (φ : Matrix (ι × κ) (ι × κ) ℂ)
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (bob : MSCell → POVM Bool κ) : ℝ :=
  (1 / 18 : ℝ) * ∑ x : MSLine, ∑ pos : Fin 3, ∑ a : Fin 3 → Bool, ∑ b : Bool,
    if msTripleXor a = msParityTarget x ∧ a pos = b then
      (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re
    else 0

/-- The canonical optimal measurement table `P⋆_{i,j}` for the Magic Square game
(`tab:mgs-OptimalMeasurementTable`). Note that every entry is real and symmetric, so
`Q⋆_{i,j} = (P⋆_{i,j})ᵀ = P⋆_{i,j}`. -/
noncomputable def msCanonicalTable : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0, 0 => pauliX₂ ⊗ₖ 1
  | 0, 1 => 1 ⊗ₖ pauliX₂
  | 0, 2 => pauliX₂ ⊗ₖ pauliX₂
  | 1, 0 => 1 ⊗ₖ pauliZ₂
  | 1, 1 => pauliZ₂ ⊗ₖ 1
  | 1, 2 => pauliZ₂ ⊗ₖ pauliZ₂
  | 2, 0 => pauliX₂ ⊗ₖ pauliZ₂
  | 2, 1 => pauliZ₂ ⊗ₖ pauliX₂
  | 2, 2 => pauliY₂ ⊗ₖ pauliY₂

@[simp] theorem msCanonicalTable_00 : msCanonicalTable 0 0 = pauliX₂ ⊗ₖ 1 := by rfl
@[simp] theorem msCanonicalTable_01 : msCanonicalTable 0 1 = 1 ⊗ₖ pauliX₂ := by rfl
@[simp] theorem msCanonicalTable_02 : msCanonicalTable 0 2 = pauliX₂ ⊗ₖ pauliX₂ := by rfl
@[simp] theorem msCanonicalTable_10 : msCanonicalTable 1 0 = 1 ⊗ₖ pauliZ₂ := by rfl
@[simp] theorem msCanonicalTable_11 : msCanonicalTable 1 1 = pauliZ₂ ⊗ₖ 1 := by rfl
@[simp] theorem msCanonicalTable_12 : msCanonicalTable 1 2 = pauliZ₂ ⊗ₖ pauliZ₂ := by rfl
@[simp] theorem msCanonicalTable_20 : msCanonicalTable 2 0 = pauliX₂ ⊗ₖ pauliZ₂ := by rfl
@[simp] theorem msCanonicalTable_21 : msCanonicalTable 2 1 = pauliZ₂ ⊗ₖ pauliX₂ := by rfl
@[simp] theorem msCanonicalTable_22 : msCanonicalTable 2 2 = pauliY₂ ⊗ₖ pauliY₂ := by rfl

/-- A strategy for the 2-out-of-`n` CHSH protocol (`multiple-single-test`) on `n'` shared copies
of a two-qubit state. Pair measurements depend symmetrically on the unordered pair
`{(i, y), (j, z)}`. -/
structure TwoOfNChshStrategy (n n' : ℕ) where
  /-- Alice's single-index POVM on `{(i, x)}`. -/
  aliceSingle : Fin n → Bool → POVM Bool (Fin n' → Fin 2)
  /-- Bob's single-index POVM on `{(i, y)}`. -/
  bobSingle : Fin n → Bool → POVM Bool (Fin n' → Fin 2)
  /-- Alice's pair POVM on `{(i, y), (j, z)}` (`i ≠ j`), returning `(a, b)`. -/
  alicePair : (i j : Fin n) → i ≠ j → Bool → Bool → POVM (Bool × Bool) (Fin n' → Fin 2)
  /-- Bob's pair POVM on `{(i, y), (j, z)}` (`i ≠ j`), returning `(a, b)`. -/
  bobPair : (i j : Fin n) → i ≠ j → Bool → Bool → POVM (Bool × Bool) (Fin n' → Fin 2)
  /-- Symmetry of Alice's pair POVM under swapping the unordered pair `{(i, y), (j, z)}`. -/
  alicePair_symm : ∀ (i j : Fin n) (hij : i ≠ j) (y z a b : Bool),
    (alicePair j i hij.symm z y).effect (b, a) = (alicePair i j hij y z).effect (a, b)
  /-- Symmetry of Bob's pair POVM under swapping the unordered pair `{(i, y), (j, z)}`. -/
  bobPair_symm : ∀ (i j : Fin n) (hij : i ≠ j) (y z a b : Bool),
    (bobPair j i hij.symm z y).effect (b, a) = (bobPair i j hij y z).effect (a, b)

/-- First-index marginal observable of a pair POVM with outcomes in `Bool × Bool`. -/
noncomputable def pairFirstObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM (Bool × Bool) ι) : Matrix ι ι ℂ :=
  M.effect (false, false) + M.effect (false, true) -
    M.effect (true, false) - M.effect (true, true)

/-- Second-index marginal observable of a pair POVM with outcomes in `Bool × Bool`. -/
noncomputable def pairSecondObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM (Bool × Bool) ι) : Matrix ι ι ℂ :=
  M.effect (false, false) + M.effect (true, false) -
    M.effect (false, true) - M.effect (true, true)

/-- Bob's marginal observable `R^{iy | (iy, jz)}` on the first queried index. -/
noncomputable def TwoOfNChshStrategy.bobMargObs {n n' : ℕ} (S : TwoOfNChshStrategy n n')
    (i j : Fin n) (hij : i ≠ j) (y z : Bool) : Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ :=
  pairFirstObs (S.bobPair i j hij y z)

/-- Alice's marginal observable `T^{iy | (iy, jz)}` on the first queried index. -/
noncomputable def TwoOfNChshStrategy.aliceMargObs {n n' : ℕ} (S : TwoOfNChshStrategy n n')
    (i j : Fin n) (hij : i ≠ j) (y z : Bool) : Matrix (Fin n' → Fin 2) (Fin n' → Fin 2) ℂ :=
  pairFirstObs (S.alicePair i j hij y z)

/-- Overall winning probability of the 2-out-of-`n` CHSH protocol (`multiple-single-test`) on
`Ψ^{⊗ n'}`. Requires `2 ≤ n` so distinct index pairs `(i, j)` exist. -/
noncomputable def TwoOfNChshStrategy.winProb {n n' : ℕ} (S : TwoOfNChshStrategy n n')
    (Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  let φ := bipartiteTensorPower n' Ψ
  let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
  (1 / (4 * (pairs.card : ℝ))) * ∑ p ∈ pairs, ∑ z : Bool,
    (if h : p.1 ≠ p.2 then
      (1 / 2 + chshViolation φ (fun x => (S.aliceSingle p.1 x).observable)
        (fun y => S.bobMargObs p.1 p.2 h y z) / 8) +
      (1 / 2 + chshViolation φ (fun x => S.aliceMargObs p.1 p.2 h x z)
        (fun y => (S.bobSingle p.1 y).observable) / 8)
    else 0)

/-- Trace error bound `ε_tr` for a 2-out-of-`n` CHSH strategy (`2-out-of-n-def-max-trace`). -/
structure TwoOfNChshStrategy.HasTraceBound {n n' : ℕ}
    (S : TwoOfNChshStrategy n n') (ε_tr : ℝ) : Prop where
  /-- Nonnegativity of `ε_tr`. -/
  nonneg : 0 ≤ ε_tr
  /-- Trace bound on Alice's single observables. -/
  aliceSingle_le : ∀ i x, |(normTrace (S.aliceSingle i x).observable).re| ≤ ε_tr
  /-- Trace bound on Bob's single observables. -/
  bobSingle_le : ∀ i y, |(normTrace (S.bobSingle i y).observable).re| ≤ ε_tr
  /-- Trace bound on Bob's pair-marginal observables. -/
  bobMarg_le : ∀ i j (hij : i ≠ j) y z, |(normTrace (S.bobMargObs i j hij y z)).re| ≤ ε_tr
  /-- Trace bound on Alice's pair-marginal observables. -/
  aliceMarg_le : ∀ i j (hij : i ≠ j) y z, |(normTrace (S.aliceMargObs i j hij y z)).re| ≤ ε_tr

/-- A strategy for the 2-out-of-`n` Magic Square protocol (`2-of-n-mgs-single`) on `n'` copies
of a two-EPR-pair register (`Fin 2 × Fin 2`). -/
structure TwoOfNMagicSquareStrategy (n n' : ℕ) where
  /-- Alice's single-cell POVM on `{(i, z)}` (when Bob receives a pair). -/
  aliceSingle : Fin n → MSCell → POVM Bool (Fin n' → Fin 2 × Fin 2)
  /-- Bob's single-cell POVM on `{(i, z)}` (when Alice receives a pair). -/
  bobSingle : Fin n → MSCell → POVM Bool (Fin n' → Fin 2 × Fin 2)
  /-- Alice's pair POVM on `{(i, x), (j, y)}` (`i ≠ j`). -/
  alicePair : (i j : Fin n) → i ≠ j → MSLine → MSLine →
    POVM ((Fin 3 → Bool) × (Fin 3 → Bool)) (Fin n' → Fin 2 × Fin 2)
  /-- Bob's pair POVM on `{(i, x), (j, y)}` (`i ≠ j`). -/
  bobPair : (i j : Fin n) → i ≠ j → MSLine → MSLine →
    POVM ((Fin 3 → Bool) × (Fin 3 → Bool)) (Fin n' → Fin 2 × Fin 2)
  /-- Symmetry of Alice's pair POVM under swapping the unordered pair `{(i, x), (j, y)}`. -/
  alicePair_symm : ∀ (i j : Fin n) (hij : i ≠ j) (x y : MSLine) (a b : Fin 3 → Bool),
    (alicePair j i hij.symm y x).effect (b, a) = (alicePair i j hij x y).effect (a, b)
  /-- Symmetry of Bob's pair POVM under swapping the unordered pair `{(i, x), (j, y)}`. -/
  bobPair_symm : ∀ (i j : Fin n) (hij : i ≠ j) (x y : MSLine) (a b : Fin 3 → Bool),
    (bobPair j i hij.symm y x).effect (b, a) = (bobPair i j hij x y).effect (a, b)

/-- Marginal POVM on the first assignment of a pair-line Magic Square POVM. -/
noncomputable def msPairFirstPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM ((Fin 3 → Bool) × (Fin 3 → Bool)) ι) : POVM (Fin 3 → Bool) ι where
  effect a := ∑ b : Fin 3 → Bool, M.effect (a, b)
  posSemidef a := posSemidef_sum Finset.univ fun b _ => M.posSemidef (a, b)
  sum_effect := by
    rw [← Fintype.sum_prod_type]
    exact M.sum_effect

/-- Effects of `msPairFirstPOVM` are obtained by summing out the second component. -/
theorem msPairFirstPOVM_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM ((Fin 3 → Bool) × (Fin 3 → Bool)) ι) (a : Fin 3 → Bool) :
    (msPairFirstPOVM M).effect a = ∑ b : Fin 3 → Bool, M.effect (a, b) := by
  rfl

/-- Marginal observable `P_{i, pos | (ix, jy)}` of a pair-line Magic Square POVM on the first
index at position `pos`. -/
noncomputable def msPairFirstObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM ((Fin 3 → Bool) × (Fin 3 → Bool)) ι) (pos : Fin 3) : Matrix ι ι ℂ :=
  ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, (boolSign (a pos) : ℂ) • M.effect (a, b)

/-- Marginal observable `P_{j, pos | (ix, jy)}` of a pair-line Magic Square POVM on the second
index at position `pos`. -/
noncomputable def msPairSecondObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM ((Fin 3 → Bool) × (Fin 3 → Bool)) ι) (pos : Fin 3) : Matrix ι ι ℂ :=
  ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, (boolSign (b pos) : ℂ) • M.effect (a, b)

/-- Winning probability of the 2-out-of-`n` Magic Square protocol (`2-of-n-mgs-single`) on
`φ = (Δ_ρ(Φ^{⊗ 2}))^{⊗ n'}`. -/
noncomputable def TwoOfNMagicSquareStrategy.winProb {n n' : ℕ}
    (S : TwoOfNMagicSquareStrategy n n')
    (φ : Matrix ((Fin n' → Fin 2 × Fin 2) × (Fin n' → Fin 2 × Fin 2))
      ((Fin n' → Fin 2 × Fin 2) × (Fin n' → Fin 2 × Fin 2)) ℂ) : ℝ :=
  let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
  (1 / (2 * (pairs.card : ℝ) * 6 * 6 * 3)) * ∑ p ∈ pairs, ∑ x : MSLine, ∑ y : MSLine,
    ∑ pos : Fin 3,
      if h : p.1 ≠ p.2 then
        (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
          if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c then
            (((S.alicePair p.1 p.2 h x y).effect (a, b) ⊗ₖ
              (S.bobSingle p.1 (msLineCell x pos)).effect c) * φ).trace.re
          else 0) +
        (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
          if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c then
            (((S.aliceSingle p.1 (msLineCell x pos)).effect c ⊗ₖ
              (S.bobPair p.1 p.2 h x y).effect (a, b)) * φ).trace.re
          else 0)
      else 0

/-- Trace error bound `ε_tr` for a 2-out-of-`n` Magic Square strategy (`eq:2n-ms-trace-bound`). -/
structure TwoOfNMagicSquareStrategy.HasTraceBound {n n' : ℕ}
    (S : TwoOfNMagicSquareStrategy n n') (ε_tr : ℝ) : Prop where
  /-- Nonnegativity of `ε_tr`. -/
  nonneg : 0 ≤ ε_tr
  /-- Trace bound on Bob's single-cell observables. -/
  bobSingle_le : ∀ i z, |(normTrace (S.bobSingle i z).observable).re| ≤ ε_tr
  /-- Trace bound on Alice's single-cell observables. -/
  aliceSingle_le : ∀ i z, |(normTrace (S.aliceSingle i z).observable).re| ≤ ε_tr
  /-- Trace bound on Alice's first pair-marginal observables. -/
  aliceFirst_le : ∀ i j (hij : i ≠ j) x y pos,
    |(normTrace (msPairFirstObs (S.alicePair i j hij x y) pos)).re| ≤ ε_tr
  /-- Trace bound on Alice's second pair-marginal observables. -/
  aliceSecond_le : ∀ i j (hij : i ≠ j) x y pos,
    |(normTrace (msPairSecondObs (S.alicePair i j hij x y) pos)).re| ≤ ε_tr
  /-- Trace bound on Bob's first pair-marginal observables. -/
  bobFirst_le : ∀ i j (hij : i ≠ j) x y pos,
    |(normTrace (msPairFirstObs (S.bobPair i j hij x y) pos)).re| ≤ ε_tr
  /-- Trace bound on Bob's second pair-marginal observables. -/
  bobSecond_le : ∀ i j (hij : i ≠ j) x y pos,
    |(normTrace (msPairSecondObs (S.bobPair i j hij x y) pos)).re| ≤ ε_tr

theorem msRowObs_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (i j : Fin 3) :
    msRowObs alice i j =
      ∑ a : Fin 3 → Bool, (boolSign (a j) : ℂ) • (alice (Sum.inl i)).effect a := by rfl

theorem msColObs_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (i j : Fin 3) :
    msColObs alice i j =
      ∑ a : Fin 3 → Bool, (boolSign (a i) : ℂ) • (alice (Sum.inr j)).effect a := by rfl

theorem msTraceError_le_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (bob : MSCell → POVM Bool κ) (ε : ℝ) :
    msTraceError alice bob ≤ ε ↔
      ∀ i j : Fin 3,
        (|(normTrace (msRowObs alice i j)).re| ≤ ε ∧
         |(normTrace (msColObs alice i j)).re| ≤ ε) ∧
        |(normTrace (bob (i, j)).observable).re| ≤ ε := by
  simp only [msTraceError, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left, max_le_iff,
    Prod.forall]

theorem msParityPassProb_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (φ : Matrix (ι × κ) (ι × κ) ℂ) (alice : MSLine → POVM (Fin 3 → Bool) ι) :
    msParityPassProb φ alice =
      (1 / 6 : ℝ) * ∑ x : MSLine, ∑ a : Fin 3 → Bool,
        if msTripleXor a = msParityTarget x then
          (((alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ)) * φ).trace.re else 0 := by rfl

theorem msConsistencyPassProb_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (φ : Matrix (ι × κ) (ι × κ) ℂ)
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (bob : MSCell → POVM Bool κ) :
    msConsistencyPassProb φ alice bob =
      (1 / 18 : ℝ) * ∑ x : MSLine, ∑ pos : Fin 3, ∑ a : Fin 3 → Bool, ∑ b : Bool,
        if a pos = b then
          (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re
        else 0 := by rfl

theorem msWinProb_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (φ : Matrix (ι × κ) (ι × κ) ℂ)
    (alice : MSLine → POVM (Fin 3 → Bool) ι) (bob : MSCell → POVM Bool κ) :
    msWinProb φ alice bob =
      (1 / 18 : ℝ) * ∑ x : MSLine, ∑ pos : Fin 3, ∑ a : Fin 3 → Bool, ∑ b : Bool,
        if msTripleXor a = msParityTarget x ∧ a pos = b then
          (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) * φ).trace.re
        else 0 := by rfl

theorem pairFirstObs_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : POVM (Bool × Bool) ι) :
    pairFirstObs M = M.effect (false, false) + M.effect (false, true) -
      M.effect (true, false) - M.effect (true, true) := by rfl

theorem pairSecondObs_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : POVM (Bool × Bool) ι) :
    pairSecondObs M = M.effect (false, false) + M.effect (true, false) -
      M.effect (false, true) - M.effect (true, true) := by rfl

theorem msPairFirstObs_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM ((Fin 3 → Bool) × (Fin 3 → Bool)) ι) (pos : Fin 3) :
    msPairFirstObs M pos =
      ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, (boolSign (a pos) : ℂ) • M.effect (a, b) := by rfl

theorem msPairSecondObs_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM ((Fin 3 → Bool) × (Fin 3 → Bool)) ι) (pos : Fin 3) :
    msPairSecondObs M pos =
      ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, (boolSign (b pos) : ℂ) • M.effect (a, b) := by rfl

theorem TwoOfNChshStrategy.bobMargObs_eq {n n' : ℕ} (S : TwoOfNChshStrategy n n')
    (i j : Fin n) (hij : i ≠ j) (y z : Bool) :
    S.bobMargObs i j hij y z = pairFirstObs (S.bobPair i j hij y z) := by rfl

theorem TwoOfNChshStrategy.aliceMargObs_eq {n n' : ℕ} (S : TwoOfNChshStrategy n n')
    (i j : Fin n) (hij : i ≠ j) (y z : Bool) :
    S.aliceMargObs i j hij y z = pairFirstObs (S.alicePair i j hij y z) := by rfl

theorem TwoOfNChshStrategy.winProb_eq {n n' : ℕ} (S : TwoOfNChshStrategy n n')
    (Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    S.winProb Ψ =
      let φ := bipartiteTensorPower n' Ψ
      let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
      (1 / (4 * (pairs.card : ℝ))) * ∑ p ∈ pairs, ∑ z : Bool,
        (if h : p.1 ≠ p.2 then
          (1 / 2 + chshViolation φ (fun x => (S.aliceSingle p.1 x).observable)
            (fun y => S.bobMargObs p.1 p.2 h y z) / 8) +
          (1 / 2 + chshViolation φ (fun x => S.aliceMargObs p.1 p.2 h x z)
            (fun y => (S.bobSingle p.1 y).observable) / 8)
        else 0) := by rfl

theorem TwoOfNMagicSquareStrategy.winProb_eq {n n' : ℕ}
    (S : TwoOfNMagicSquareStrategy n n')
    (φ : Matrix ((Fin n' → Fin 2 × Fin 2) × (Fin n' → Fin 2 × Fin 2))
      ((Fin n' → Fin 2 × Fin 2) × (Fin n' → Fin 2 × Fin 2)) ℂ) :
    S.winProb φ =
      let pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
      (1 / (2 * (pairs.card : ℝ) * 6 * 6 * 3)) * ∑ p ∈ pairs, ∑ x : MSLine, ∑ y : MSLine,
        ∑ pos : Fin 3,
          if h : p.1 ≠ p.2 then
            (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
              if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
              then (((S.alicePair p.1 p.2 h x y).effect (a, b) ⊗ₖ
                (S.bobSingle p.1 (msLineCell x pos)).effect c) * φ).trace.re else 0) +
            (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
              if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
              then (((S.aliceSingle p.1 (msLineCell x pos)).effect c ⊗ₖ
                (S.bobPair p.1 p.2 h x y).effect (a, b)) * φ).trace.re else 0)
          else 0 := by rfl

end Papers.arxiv_2509_20350
