module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Fedoriaka, "Quantum Circuits for
   Elementary Cellular Automata", arXiv:2501.06648, https://arxiv.org/abs/2501.06648. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Quantum Circuits of Elementary Cellular Automata

Formalizes the foundational definitions of Section 2 and Section 4 of Dmytro Fedoriaka,
*Quantum Circuits for Elementary Cellular Automata* (`arXiv:2501.06648`, `main.tex:69-86`,
`main.tex:114-127`, `main.tex:215-229`).

## Main definitions

* `Papers.arxiv_2501_06648.BoundaryCondition`: periodic or fixed boundary conditions.
* `Papers.arxiv_2501_06648.ruleBit`: the 3-variable Boolean rule function of Wolfram code
  `r : Fin 256`.
* `Papers.arxiv_2501_06648.ecaStep`: one-step transition function `F : (Fin N → Bool) →
  (Fin N → Bool)` of an Elementary Cellular Automaton.
* `Papers.arxiv_2501_06648.IsReversible`: injectivity of `ecaStep r bc N`.
* `Papers.arxiv_2501_06648.UnitaryImplements`, `Papers.arxiv_2501_06648.CircuitImplements`:
  exact implementation of a classical transition function on computational basis states
  `Cslib.Quantum.ket a` by a unitary matrix or `Cslib.Quantum.Circuit`.
* `Papers.arxiv_2501_06648.swapGate`, `Papers.arxiv_2501_06648.negCtrlMultiCnotGate`:
  `SWAP` and multi-controlled `C̄C…CNOT` gates on `Cslib.Quantum.Gate`.
* `Papers.arxiv_2501_06648.placeX`, `placeCnot`, `placeSwap`, `placeNegCtrlMultiCnot`,
  `allXCircuit`, `revCircuit`: placed-gate constructors, `X^{⊗ N}`, and wire reversal `Rev`.
* `Papers.arxiv_2501_06648.complementRule`, `mirrorRule`, `conjRule`: the output-negation,
  left-right reflection, and bit-conjugation symmetries of ECA rules.

## Main results

* `Papers.arxiv_2501_06648.wolframCode_eq`: the binary-sum Wolfram code expansion
  (`main.tex:74`).
* `Papers.arxiv_2501_06648.circuitImplements_append`, `circuitImplements_allXCircuit`,
  `circuitImplements_revCircuit`: compositional semantics for circuit constructions.
* `Papers.arxiv_2501_06648.ecaStep_complementRule`, `ecaStep_mirrorRule`,
  `ecaStep_conjRule_periodic`: exact commutation laws for rule symmetries.
-/

public section

namespace Papers.arxiv_2501_06648

open Cslib.Quantum

/-! ### Elementary Cellular Automata (Section 2) -/

/-- Boundary condition for a finite `N`-cell Elementary Cellular Automaton (`main.tex:77-78`). -/
inductive BoundaryCondition : Type
  /-- Periodic (cyclic) boundary conditions: cells `0` and `N - 1` are neighbors. -/
  | periodic
  /-- Fixed boundary conditions: virtual `0` (`false`) cells flank cells `0` and `N - 1`. -/
  | fixed
  deriving DecidableEq, Repr

/-- The 3-variable Boolean function `f_r(l, c, r')` determined by Wolfram code `r : Fin 256`
(`main.tex:73-75`). Bit `4·l + 2·c + r'` of `r` gives `f_r(l, c, r')`. -/
@[expose] def ruleBit (r : Fin 256) (left center right : Bool) : Bool :=
  Nat.testBit r.val (4 * left.toNat + 2 * center.toNat + right.toNat)

private lemma testBit_toNat_eq_div_mod (n k : ℕ) :
    (Nat.testBit n k).toNat = (n / 2 ^ k) % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : (n / 2 ^ k) % 2 = 1
  · simp [h]
  · have h0 : (n / 2 ^ k) % 2 = 0 := by omega
    simp [h0]

/-- Wolfram code binary expansion (`main.tex:74`):
`r = f(0,0,0) + 2 f(0,0,1) + 4 f(0,1,0) + 8 f(0,1,1) + 16 f(1,0,0) + 32 f(1,0,1) + 64 f(1,1,0)
+ 128 f(1,1,1)`. -/
theorem wolframCode_eq (r : Fin 256) :
    r.val =
      (ruleBit r false false false).toNat +
      2 * (ruleBit r false false true).toNat +
      2 ^ 2 * (ruleBit r false true false).toNat +
      2 ^ 3 * (ruleBit r false true true).toNat +
      2 ^ 4 * (ruleBit r true false false).toNat +
      2 ^ 5 * (ruleBit r true false true).toNat +
      2 ^ 6 * (ruleBit r true true false).toNat +
      2 ^ 7 * (ruleBit r true true true).toNat := by
  have hlt := r.isLt
  simp only [ruleBit, Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero, zero_add]
  rw [testBit_toNat_eq_div_mod, testBit_toNat_eq_div_mod, testBit_toNat_eq_div_mod,
    testBit_toNat_eq_div_mod, testBit_toNat_eq_div_mod, testBit_toNat_eq_div_mod,
    testBit_toNat_eq_div_mod, testBit_toNat_eq_div_mod]
  omega

/-- Two rules with identical 3-variable truth tables are equal. -/
theorem rule_ext {r₁ r₂ : Fin 256}
    (h : ∀ l c ri, ruleBit r₁ l c ri = ruleBit r₂ l c ri) : r₁ = r₂ := by
  apply Fin.ext
  rw [wolframCode_eq r₁, wolframCode_eq r₂]
  simp only [h]

/-- Left neighbor of cell `i` under boundary condition `bc` (`main.tex:77-78`). -/
@[expose] def leftNeighbor (bc : BoundaryCondition) {N : ℕ} (a : Fin N → Bool) (i : Fin N) :
    Bool :=
  match bc with
  | .periodic => a ⟨(i.val + N - 1) % N, Nat.mod_lt _ i.pos⟩
  | .fixed => if h : i.val = 0 then false else a ⟨i.val - 1, by omega⟩

/-- Left neighbor under periodic boundary conditions wraps around modulo `N`. -/
theorem leftNeighbor_periodic {N : ℕ} (a : Fin N → Bool) (i : Fin N) :
    leftNeighbor .periodic a i = a ⟨(i.val + N - 1) % N, Nat.mod_lt _ i.pos⟩ := rfl

/-- Left neighbor under fixed boundary conditions is `false` at cell `0` and `a (i - 1)`
otherwise. -/
theorem leftNeighbor_fixed {N : ℕ} (a : Fin N → Bool) (i : Fin N) :
    leftNeighbor .fixed a i = if _ : i.val = 0 then false else a ⟨i.val - 1, by omega⟩ := rfl

/-- Right neighbor of cell `i` under boundary condition `bc` (`main.tex:77-78`). -/
@[expose] def rightNeighbor (bc : BoundaryCondition) {N : ℕ} (a : Fin N → Bool) (i : Fin N) :
    Bool :=
  match bc with
  | .periodic => a ⟨(i.val + 1) % N, Nat.mod_lt _ i.pos⟩
  | .fixed => if h : i.val + 1 < N then a ⟨i.val + 1, h⟩ else false

/-- Right neighbor under periodic boundary conditions wraps around modulo `N`. -/
theorem rightNeighbor_periodic {N : ℕ} (a : Fin N → Bool) (i : Fin N) :
    rightNeighbor .periodic a i = a ⟨(i.val + 1) % N, Nat.mod_lt _ i.pos⟩ := rfl

/-- Right neighbor under fixed boundary conditions is `a (i + 1)` when `i + 1 < N` and `false` at
cell `N - 1`. -/
theorem rightNeighbor_fixed {N : ℕ} (a : Fin N → Bool) (i : Fin N) :
    rightNeighbor .fixed a i = if h : i.val + 1 < N then a ⟨i.val + 1, h⟩ else false := rfl

/-- One-step transition function `F : {0,1}^N → {0,1}^N` of an Elementary Cellular Automaton
with Wolfram code `r`, boundary condition `bc`, and `N` cells (`main.tex:71-80`). -/
@[expose] def ecaStep (r : Fin 256) (bc : BoundaryCondition) (N : ℕ)
    (a : Fin N → Bool) : Fin N → Bool :=
  fun i ↦ ruleBit r (leftNeighbor bc a i) (a i) (rightNeighbor bc a i)

/-- Pointwise evaluation of `ecaStep` at cell `i`. -/
theorem ecaStep_apply (r : Fin 256) (bc : BoundaryCondition) (N : ℕ)
    (a : Fin N → Bool) (i : Fin N) :
    ecaStep r bc N a i = ruleBit r (leftNeighbor bc a i) (a i) (rightNeighbor bc a i) := rfl

/-- An ECA `(r, bc, N)` is *reversible* if its transition function is injective (`main.tex:96`). -/
@[expose] def IsReversible (r : Fin 256) (bc : BoundaryCondition) (N : ℕ) : Prop :=
  Function.Injective (ecaStep r bc N)

/-! ### Rule symmetries (Section 4.6) -/

/-- Output-complement rule `255 - r`, corresponding to `a*_i ↦ a*_i ⊕ 1` (`main.tex:219`). -/
@[expose] def complementRule (r : Fin 256) : Fin 256 :=
  ⟨255 - r.val, by omega⟩

/-- Underlying numeric code of `complementRule r` is `255 - r.val`. -/
theorem complementRule_val (r : Fin 256) : (complementRule r).val = 255 - r.val := rfl

/-- `complementRule` is an involution on `Fin 256`. -/
theorem complementRule_involutive (r : Fin 256) : complementRule (complementRule r) = r := by
  apply Fin.ext
  rw [complementRule_val, complementRule_val]
  omega

private lemma testBit_sub_255 {m k : ℕ} (hm : m < 256) (hk : k < 8) :
    Nat.testBit (255 - m) k = !Nat.testBit m k := by
  have hdiv : ((255 - m) / 2 ^ k) % 2 = 1 - (m / 2 ^ k) % 2 := by
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  by_cases h : (m / 2 ^ k) % 2 = 1
  · simp [h]
  · have h0 : (m / 2 ^ k) % 2 = 0 := by omega
    simp [h0]

/-- Rule bit of `complementRule r` is the negation of `ruleBit r`. -/
theorem ruleBit_complementRule (r : Fin 256) (l c ri : Bool) :
    ruleBit (complementRule r) l c ri = !ruleBit r l c ri := by
  refine testBit_sub_255 r.isLt ?_
  cases l <;> cases c <;> cases ri <;> decide

private lemma testBit_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 l c ri : Bool) :
    Nat.testBit
      (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
        16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat)
      (4 * l.toNat + 2 * c.toNat + ri.toNat) =
    match l, c, ri with
    | false, false, false => b0
    | false, false, true => b1
    | false, true, false => b2
    | false, true, true => b3
    | true, false, false => b4
    | true, false, true => b5
    | true, true, false => b6
    | true, true, true => b7 := by
  have hb : ∀ b : Bool, b.toNat ≤ 1 := fun b ↦ by cases b <;> decide
  have h0 := hb b0; have h1 := hb b1; have h2 := hb b2; have h3 := hb b3
  have h4 := hb b4; have h5 := hb b5; have h6 := hb b6; have h7 := hb b7
  have hto : ∀ b : Bool, decide (b.toNat = 1) = b := fun b ↦ by cases b <;> rfl
  cases l <;> cases c <;> cases ri <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.testBit_eq_decide_div_mod_eq]
  · rw [show (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
      16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat) /
      2 ^ (4 * 0 + 2 * 0 + 0) % 2 = b0.toNat by omega]; exact hto b0
  · rw [show (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
      16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat) /
      2 ^ (4 * 0 + 2 * 0 + 1) % 2 = b1.toNat by omega]; exact hto b1
  · rw [show (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
      16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat) /
      2 ^ (4 * 0 + 2 * 1 + 0) % 2 = b2.toNat by omega]; exact hto b2
  · rw [show (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
      16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat) /
      2 ^ (4 * 0 + 2 * 1 + 1) % 2 = b3.toNat by omega]; exact hto b3
  · rw [show (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
      16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat) /
      2 ^ (4 * 1 + 2 * 0 + 0) % 2 = b4.toNat by omega]; exact hto b4
  · rw [show (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
      16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat) /
      2 ^ (4 * 1 + 2 * 0 + 1) % 2 = b5.toNat by omega]; exact hto b5
  · rw [show (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
      16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat) /
      2 ^ (4 * 1 + 2 * 1 + 0) % 2 = b6.toNat by omega]; exact hto b6
  · rw [show (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
      16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat) /
      2 ^ (4 * 1 + 2 * 1 + 1) % 2 = b7.toNat by omega]; exact hto b7

/-- Mirror (left-right reflection) of rule `r`, swapping `a_{i-1}` and `a_{i+1}`
(`main.tex:221`). -/
@[expose] def mirrorRule (r : Fin 256) : Fin 256 :=
  ⟨(ruleBit r false false false).toNat +
    2 * (ruleBit r true false false).toNat +
    4 * (ruleBit r false true false).toNat +
    8 * (ruleBit r true true false).toNat +
    16 * (ruleBit r false false true).toNat +
    32 * (ruleBit r true false true).toNat +
    64 * (ruleBit r false true true).toNat +
    128 * (ruleBit r true true true).toNat, by
    have h : ∀ b : Bool, b.toNat ≤ 1 := fun b ↦ by cases b <;> decide
    have := h (ruleBit r false false false); have := h (ruleBit r true false false)
    have := h (ruleBit r false true false); have := h (ruleBit r true true false)
    have := h (ruleBit r false false true); have := h (ruleBit r true false true)
    have := h (ruleBit r false true true); have := h (ruleBit r true true true)
    omega⟩

/-- Rule bit of `mirrorRule r` swaps the left and right arguments. -/
theorem ruleBit_mirrorRule (r : Fin 256) (l c ri : Bool) :
    ruleBit (mirrorRule r) l c ri = ruleBit r ri c l := by
  have h := testBit_pack8
    (ruleBit r false false false) (ruleBit r true false false)
    (ruleBit r false true false) (ruleBit r true true false)
    (ruleBit r false false true) (ruleBit r true false true)
    (ruleBit r false true true) (ruleBit r true true true) l c ri
  cases l <;> cases c <;> cases ri <;> exact h

/-- Bit-conjugation of rule `r`, implementing `X^{⊗ N} ∘ F_r ∘ X^{⊗ N}` (`main.tex:223-225`). -/
@[expose] def conjRule (r : Fin 256) : Fin 256 :=
  ⟨(!ruleBit r true true true).toNat +
    2 * (!ruleBit r true true false).toNat +
    4 * (!ruleBit r true false true).toNat +
    8 * (!ruleBit r true false false).toNat +
    16 * (!ruleBit r false true true).toNat +
    32 * (!ruleBit r false true false).toNat +
    64 * (!ruleBit r false false true).toNat +
    128 * (!ruleBit r false false false).toNat, by
    have h : ∀ b : Bool, b.toNat ≤ 1 := fun b ↦ by cases b <;> decide
    have := h (!ruleBit r true true true); have := h (!ruleBit r true true false)
    have := h (!ruleBit r true false true); have := h (!ruleBit r true false false)
    have := h (!ruleBit r false true true); have := h (!ruleBit r false true false)
    have := h (!ruleBit r false false true); have := h (!ruleBit r false false false)
    omega⟩

/-- Rule bit of `conjRule r` negates all three inputs and the output. -/
theorem ruleBit_conjRule (r : Fin 256) (l c ri : Bool) :
    ruleBit (conjRule r) l c ri = !ruleBit r (!l) (!c) (!ri) := by
  have h := testBit_pack8
    (!ruleBit r true true true) (!ruleBit r true true false)
    (!ruleBit r true false true) (!ruleBit r true false false)
    (!ruleBit r false true true) (!ruleBit r false true false)
    (!ruleBit r false false true) (!ruleBit r false false false) l c ri
  cases l <;> cases c <;> cases ri <;> exact h

/-- Bitwise negation of an `N`-cell configuration. -/
@[expose] def flipConfig {N : ℕ} (a : Fin N → Bool) : Fin N → Bool :=
  fun i ↦ !a i

/-- Spatial reversal of an `N`-cell configuration. -/
@[expose] def revConfig {N : ℕ} (a : Fin N → Bool) : Fin N → Bool :=
  a ∘ Fin.rev

/-- `complementRule` commutes with `ecaStep` by post-composing `flipConfig`. -/
theorem ecaStep_complementRule (r : Fin 256) (bc : BoundaryCondition) (N : ℕ)
    (a : Fin N → Bool) :
    ecaStep (complementRule r) bc N a = flipConfig (ecaStep r bc N a) := by
  funext i
  simp [ecaStep, flipConfig, ruleBit_complementRule]

/-- `leftNeighbor` under spatial reversal becomes `rightNeighbor`. -/
theorem leftNeighbor_revConfig (bc : BoundaryCondition) {N : ℕ} (a : Fin N → Bool) (i : Fin N) :
    leftNeighbor bc (revConfig a) i = rightNeighbor bc a i.rev := by
  cases bc with
  | periodic =>
    simp only [leftNeighbor, rightNeighbor, revConfig, Function.comp_apply]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    have hiN : 0 < N := i.pos
    by_cases hi : i.val = 0
    · have h1 : (0 + N - 1) % N = N - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (N - (0 + 1) + 1) % N = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [hi, h1, h2]
      omega
    · have h1 : (i.val + N - 1) % N = i.val - 1 := by
        have : i.val + N - 1 = (i.val - 1) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (N - (i.val + 1) + 1) % N = N - i.val := by
        have : N - (i.val + 1) + 1 = N - i.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
      omega
  | fixed =>
    simp only [leftNeighbor, rightNeighbor, revConfig, Function.comp_apply, Fin.val_rev]
    split_ifs with h1 h2 h3
    · omega
    · rfl
    · congr 1; apply Fin.ext; simp only [Fin.val_rev]; omega
    · omega

/-- `rightNeighbor` under spatial reversal becomes `leftNeighbor`. -/
theorem rightNeighbor_revConfig (bc : BoundaryCondition) {N : ℕ} (a : Fin N → Bool) (i : Fin N) :
    rightNeighbor bc (revConfig a) i = leftNeighbor bc a i.rev := by
  have h := leftNeighbor_revConfig bc (revConfig a) i.rev
  have hrr : revConfig (revConfig a) = a := by
    funext j; simp [revConfig]
  rw [hrr, Fin.rev_rev] at h
  exact h.symm

/-- `mirrorRule` commutes with `ecaStep` by conjugating with spatial reversal `revConfig`. -/
theorem ecaStep_mirrorRule (r : Fin 256) (bc : BoundaryCondition) (N : ℕ) (a : Fin N → Bool) :
    ecaStep (mirrorRule r) bc N a = revConfig (ecaStep r bc N (revConfig a)) := by
  funext i
  change ruleBit (mirrorRule r) (leftNeighbor bc a i) (a i) (rightNeighbor bc a i) =
    ruleBit r (leftNeighbor bc (revConfig a) i.rev) (revConfig a i.rev)
      (rightNeighbor bc (revConfig a) i.rev)
  rw [ruleBit_mirrorRule, leftNeighbor_revConfig, rightNeighbor_revConfig, Fin.rev_rev]
  simp [revConfig]

/-- On periodic boundary conditions, `conjRule` conjugates `ecaStep` by `flipConfig`. -/
theorem ecaStep_conjRule_periodic (r : Fin 256) (N : ℕ) (a : Fin N → Bool) :
    ecaStep (conjRule r) .periodic N a = flipConfig (ecaStep r .periodic N (flipConfig a)) := by
  funext i
  simp [ecaStep, flipConfig, leftNeighbor, rightNeighbor, ruleBit_conjRule]

/-- `IsReversible` is invariant under `complementRule`. -/
theorem isReversible_complementRule_iff (r : Fin 256) (bc : BoundaryCondition) (N : ℕ) :
    IsReversible (complementRule r) bc N ↔ IsReversible r bc N := by
  constructor <;> intro h a b hab
  · apply h
    rw [ecaStep_complementRule, ecaStep_complementRule, hab]
  · rw [ecaStep_complementRule, ecaStep_complementRule] at hab
    apply h
    funext i
    have hi := congrFun hab i
    simpa [flipConfig] using hi

/-- `IsReversible` is invariant under `mirrorRule`. -/
theorem isReversible_mirrorRule_iff (r : Fin 256) (bc : BoundaryCondition) (N : ℕ) :
    IsReversible (mirrorRule r) bc N ↔ IsReversible r bc N := by
  have hrev_inj : Function.Injective (revConfig (N := N)) := by
    intro a b hab
    funext i
    simpa [revConfig] using congrFun hab i.rev
  constructor <;> intro h a b hab
  · have hstep : ecaStep (mirrorRule r) bc N (revConfig a) =
        ecaStep (mirrorRule r) bc N (revConfig b) := by
      rw [ecaStep_mirrorRule, ecaStep_mirrorRule]
      have hrr : ∀ x : Fin N → Bool, revConfig (revConfig x) = x := by
        intro x; funext i; simp [revConfig]
      rw [hrr, hrr, hab]
    exact hrev_inj (h hstep)
  · rw [ecaStep_mirrorRule, ecaStep_mirrorRule] at hab
    exact hrev_inj (h (hrev_inj hab))

/-- On periodic boundary conditions, `IsReversible` is invariant under `conjRule`. -/
theorem isReversible_conjRule_periodic_iff (r : Fin 256) (N : ℕ) :
    IsReversible (conjRule r) .periodic N ↔ IsReversible r .periodic N := by
  have hflip_inj : Function.Injective (flipConfig (N := N)) := by
    intro a b hab
    funext i
    simpa [flipConfig] using congrFun hab i
  constructor <;> intro h a b hab
  · have hstep : ecaStep (conjRule r) .periodic N (flipConfig a) =
        ecaStep (conjRule r) .periodic N (flipConfig b) := by
      rw [ecaStep_conjRule_periodic, ecaStep_conjRule_periodic]
      have hff : ∀ x : Fin N → Bool, flipConfig (flipConfig x) = x := by
        intro x; funext i; simp [flipConfig]
      rw [hff, hff, hab]
    exact hflip_inj (h hstep)
  · rw [ecaStep_conjRule_periodic, ecaStep_conjRule_periodic] at hab
    exact hflip_inj (h (hflip_inj hab))

/-! ### Quantum implementation and elementary gates (Sections 2 & 4) -/

/-- A unitary matrix `U` on `N` qubits *implements* classical map `F` iff `U |a⟩ = |F a⟩` for
every basis string `a ∈ {0,1}^N` (`main.tex:82-83`). -/
def UnitaryImplements {N : ℕ} (U : Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (F : (Fin N → Bool) → (Fin N → Bool)) : Prop :=
  ∀ a : Fin N → Bool, unitaryEquiv U (ket a) = ket (F a)

/-- Characterization of `UnitaryImplements`. -/
theorem unitaryImplements_iff {N : ℕ} (U : Matrix.unitaryGroup (Fin N → Bool) ℂ)
    (F : (Fin N → Bool) → (Fin N → Bool)) :
    UnitaryImplements U F ↔ ∀ a : Fin N → Bool, unitaryEquiv U (ket a) = ket (F a) :=
  Iff.rfl

/-- Applying a unitary implementing `F` to `|a⟩` yields `|F a⟩`. -/
theorem UnitaryImplements.eval_ket {N : ℕ} {U : Matrix.unitaryGroup (Fin N → Bool) ℂ}
    {F : (Fin N → Bool) → (Fin N → Bool)} (hU : UnitaryImplements U F) (a : Fin N → Bool) :
    unitaryEquiv U (ket a) = ket (F a) :=
  hU a

/-- A quantum circuit `C` on `N` qubits *implements* classical map `F` iff `C.eval |a⟩ = |F a⟩`
for every basis string `a ∈ {0,1}^N` (`main.tex:82-83`). -/
def CircuitImplements {N : ℕ} (C : Circuit N)
    (F : (Fin N → Bool) → (Fin N → Bool)) : Prop :=
  ∀ a : Fin N → Bool, C.eval (ket a) = ket (F a)

/-- Characterization of `CircuitImplements`. -/
theorem circuitImplements_iff {N : ℕ} (C : Circuit N)
    (F : (Fin N → Bool) → (Fin N → Bool)) :
    CircuitImplements C F ↔ ∀ a : Fin N → Bool, C.eval (ket a) = ket (F a) :=
  Iff.rfl

/-- Applying a circuit implementing `F` to `|a⟩` yields `|F a⟩`. -/
theorem CircuitImplements.eval_ket {N : ℕ} {C : Circuit N}
    {F : (Fin N → Bool) → (Fin N → Bool)} (hC : CircuitImplements C F) (a : Fin N → Bool) :
    C.eval (ket a) = ket (F a) :=
  hC a

/-- `CircuitImplements C F` is equivalent to `UnitaryImplements C.matrix F`. -/
theorem circuitImplements_iff_unitaryImplements {N : ℕ} (C : Circuit N)
    (F : (Fin N → Bool) → (Fin N → Bool)) :
    CircuitImplements C F ↔ UnitaryImplements C.matrix F :=
  Iff.rfl

/-- Congruence of `CircuitImplements` under pointwise equal classical maps. -/
theorem CircuitImplements.congr {N : ℕ} {C : Circuit N}
    {F₁ F₂ : (Fin N → Bool) → (Fin N → Bool)}
    (hC : CircuitImplements C F₁) (h : ∀ a, F₁ a = F₂ a) :
    CircuitImplements C F₂ :=
  fun a ↦ (hC a).trans (congrArg ket (h a))

/-- The empty circuit implements the identity map. -/
theorem circuitImplements_nil {N : ℕ} : CircuitImplements ([] : Circuit N) id := by
  intro a
  simp [Circuit.eval_nil]

/-- Prepending a placed gate composes its action before the rest of the circuit. -/
theorem circuitImplements_cons {N : ℕ} {g : PlacedGate N} {C : Circuit N}
    {F₁ F₂ : (Fin N → Bool) → (Fin N → Bool)}
    (hg : ∀ a, g.eval (ket a) = ket (F₁ a)) (hC : CircuitImplements C F₂) :
    CircuitImplements (g :: C) (F₂ ∘ F₁) := by
  intro a
  rw [Circuit.eval_cons, hg, hC]
  rfl

/-- Concatenating two circuits composes their classical actions (`C` first, then `D`). -/
theorem circuitImplements_append {N : ℕ} {C D : Circuit N}
    {F₁ F₂ : (Fin N → Bool) → (Fin N → Bool)}
    (hC : CircuitImplements C F₁) (hD : CircuitImplements D F₂) :
    CircuitImplements (C ++ D) (F₂ ∘ F₁) := by
  intro a
  rw [Circuit.eval_append, hC, hD]
  rfl

/-- The 2-qubit `SWAP` gate `|a, b⟩ ↦ |b, a⟩` (`main.tex:126`). -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i ↦ x (Equiv.swap (0 : Fin 2) 1 i)) fun x ↦ by
    funext i
    simp

private def negCtrlMultiCnotFun (k : ℕ) (x : Fin (k + 2) → Bool) : Fin (k + 2) → Bool :=
  Function.update x (Fin.last (k + 1))
    (xor (x (Fin.last (k + 1)))
      ((!x ⟨0, by omega⟩) &&
        (List.finRange k).all fun j ↦ x ⟨j.val + 1, by omega⟩))

private lemma negCtrlMultiCnotFun_involutive (k : ℕ) :
    Function.Involutive (negCtrlMultiCnotFun k) := by
  intro x
  funext i
  by_cases hi : i = Fin.last (k + 1)
  · subst hi
    have h0 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro h; have := congrArg Fin.val h; simp at this
    have hj : ∀ j : Fin k, (⟨j.val + 1, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      intro j h; have := congrArg Fin.val h; simp at this; omega
    have hall : ((List.finRange k).all fun j ↦ negCtrlMultiCnotFun k x ⟨j.val + 1, by omega⟩) =
        ((List.finRange k).all fun j ↦ x ⟨j.val + 1, by omega⟩) := by
      congr 1
      funext j
      simp [negCtrlMultiCnotFun, Function.update_of_ne (hj j)]
    have h0' : negCtrlMultiCnotFun k x ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
      simp [negCtrlMultiCnotFun]
    unfold negCtrlMultiCnotFun
    rw [Function.update_self, Function.update_self]
    change xor (xor (x (Fin.last (k + 1))) ((!x ⟨0, by omega⟩) &&
      (List.finRange k).all fun j ↦ x ⟨j.val + 1, by omega⟩))
      ((!negCtrlMultiCnotFun k x ⟨0, by omega⟩) &&
        (List.finRange k).all fun j ↦ negCtrlMultiCnotFun k x ⟨j.val + 1, by omega⟩) = _
    rw [h0', hall, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp [negCtrlMultiCnotFun, Function.update_of_ne hi]

/-- The `(k + 2)`-qubit multi-controlled gate `C̄C…CNOT` (`main.tex:126`): wire `0` is a
0-control, wires `1, …, k` are 1-controls, and wire `k + 1` is the NOT target. -/
noncomputable def negCtrlMultiCnotGate (k : ℕ) : Gate (k + 2) :=
  Gate.ofInvolutive (negCtrlMultiCnotFun k) (negCtrlMultiCnotFun_involutive k)

private def wire1 {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩

private lemma wire1_apply {N : ℕ} (q : Fin N) (i : Fin 1) : wire1 q i = q := rfl

private def wire2 {N : ℕ} (p q : Fin N) (hne : p ≠ q) : Fin 2 ↪ Fin N :=
  ⟨fun i ↦ if i = 0 then p else q, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hne.symm]⟩

private lemma wire2_zero {N : ℕ} (p q : Fin N) (hne : p ≠ q) : wire2 p q hne 0 = p := rfl

private lemma wire2_one {N : ℕ} (p q : Fin N) (hne : p ≠ q) : wire2 p q hne 1 = q := rfl

/-- Place a single-qubit `X` (`NOT`) gate on qubit `q`. -/
noncomputable def placeX {N : ℕ} (q : Fin N) : PlacedGate N where
  arity := 1
  gate := Gate.not
  wires := wire1 q

/-- `placeX q` has arity `1`. -/
@[simp] theorem arity_placeX {N : ℕ} (q : Fin N) : (placeX q).arity = 1 := by rfl

/-- Action of `placeX q` on a computational basis state `|a⟩`. -/
theorem eval_placeX_ket {N : ℕ} (q : Fin N) (a : Fin N → Bool) :
    (placeX q).eval (ket a) = ket (Function.update a q (!a q)) := by
  let f : (Fin 1 → Bool) → (Fin 1 → Bool) := fun x _ ↦ !x 0
  have hf : Function.Involutive f := fun x ↦ by funext i; fin_cases i; simp [f]
  have h := PlacedGate.eval_ofPerm_ket (hf.toPerm f) (wire1 q) a
  change (PlacedGate.mk 1 (Gate.ofPerm (hf.toPerm f)) (wire1 q)).eval (ket a) = _
  rw [h]
  congr 1
  funext j
  rcases eq_or_ne j q with rfl | hj
  · have h0 := splitEquiv_symm_apply_wire (wire1 j)
      (hf.toPerm f (a ∘ wire1 j)) (splitEquiv (wire1 j) a).2 0
    rw [wire1_apply] at h0
    simpa [f, wire1_apply] using h0
  · have hnot : ¬∃ i : Fin 1, wire1 q i = j := by rintro ⟨_, rfl⟩; exact hj rfl
    rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd, Function.update_of_ne hj]

/-- Place a 2-qubit `CNOT` gate with control `c` and target `t` (`c ≠ t`). -/
noncomputable def placeCnot {N : ℕ} (c t : Fin N) (hne : c ≠ t) : PlacedGate N where
  arity := 2
  gate := Gate.cnot
  wires := wire2 c t hne

/-- `placeCnot c t hne` has arity `2`. -/
@[simp] theorem arity_placeCnot {N : ℕ} (c t : Fin N) (hne : c ≠ t) :
    (placeCnot c t hne).arity = 2 := by rfl

/-- `placeCnot c t hne` carries the `Cslib.Quantum.Gate.cnot` unitary. -/
theorem gate_placeCnot {N : ℕ} (c t : Fin N) (hne : c ≠ t) :
    ∃ h : (placeCnot c t hne).arity = 2, h ▸ (placeCnot c t hne).gate = Gate.cnot := by
  exact ⟨rfl, rfl⟩

/-- Action of `placeCnot c t hne` on a computational basis state `|a⟩`. -/
theorem eval_placeCnot_ket {N : ℕ} (c t : Fin N) (hne : c ≠ t) (a : Fin N → Bool) :
    (placeCnot c t hne).eval (ket a) = ket (Function.update a t (xor (a t) (a c))) := by
  let f : (Fin 2 → Bool) → (Fin 2 → Bool) := fun x ↦ Function.update x 1 (xor (x 1) (x 0))
  have hf : Function.Involutive f := fun x ↦ by funext i; fin_cases i <;> simp [f, Function.update]
  have h := PlacedGate.eval_ofPerm_ket (hf.toPerm f) (wire2 c t hne) a
  change (PlacedGate.mk 2 (Gate.ofPerm (hf.toPerm f)) (wire2 c t hne)).eval (ket a) = _
  rw [h]
  congr 1
  funext j
  rcases eq_or_ne j t with rfl | hjt
  · have h1 := splitEquiv_symm_apply_wire (wire2 c j hne)
      (hf.toPerm f (a ∘ wire2 c j hne)) (splitEquiv (wire2 c j hne) a).2 1
    rw [wire2_one] at h1
    simpa [f, wire2_zero, wire2_one] using h1
  · rcases eq_or_ne j c with rfl | hjc
    · have h0 := splitEquiv_symm_apply_wire (wire2 j t hne)
        (hf.toPerm f (a ∘ wire2 j t hne)) (splitEquiv (wire2 j t hne) a).2 0
      rw [wire2_zero] at h0
      simpa [f, wire2_zero, Function.update_of_ne hne] using h0
    · have hnot : ¬∃ i : Fin 2, wire2 c t hne i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjc (wire2_zero c t hne ▸ hi).symm
        · exact hjt (wire2_one c t hne ▸ hi).symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
        Function.update_of_ne hjt]

/-- Place a 2-qubit `SWAP` gate on distinct qubits `p` and `q`. -/
noncomputable def placeSwap {N : ℕ} (p q : Fin N) (hne : p ≠ q) : PlacedGate N where
  arity := 2
  gate := swapGate
  wires := wire2 p q hne

/-- `placeSwap p q hne` has arity `2`. -/
@[simp] theorem arity_placeSwap {N : ℕ} (p q : Fin N) (hne : p ≠ q) :
    (placeSwap p q hne).arity = 2 := by rfl

/-- Action of `placeSwap p q hne` on a computational basis state `|a⟩`. -/
theorem eval_placeSwap_ket {N : ℕ} (p q : Fin N) (hne : p ≠ q) (a : Fin N → Bool) :
    (placeSwap p q hne).eval (ket a) = ket (a ∘ Equiv.swap p q) := by
  let f : (Fin 2 → Bool) → (Fin 2 → Bool) := fun x i ↦ x (Equiv.swap (0 : Fin 2) 1 i)
  have hf : Function.Involutive f := fun x ↦ by funext i; simp [f]
  have h := PlacedGate.eval_ofPerm_ket (hf.toPerm f) (wire2 p q hne) a
  change (PlacedGate.mk 2 (Gate.ofPerm (hf.toPerm f)) (wire2 p q hne)).eval (ket a) = _
  rw [h]
  congr 1
  funext j
  rcases eq_or_ne j p with rfl | hjp
  · have h0 := splitEquiv_symm_apply_wire (wire2 j q hne)
      (hf.toPerm f (a ∘ wire2 j q hne)) (splitEquiv (wire2 j q hne) a).2 0
    rw [wire2_zero] at h0
    simpa [f, wire2_one] using h0
  · rcases eq_or_ne j q with rfl | hjq
    · have h1 := splitEquiv_symm_apply_wire (wire2 p j hne)
        (hf.toPerm f (a ∘ wire2 p j hne)) (splitEquiv (wire2 p j hne) a).2 1
      rw [wire2_one] at h1
      simpa [f, wire2_zero] using h1
    · have hnot : ¬∃ i : Fin 2, wire2 p q hne i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjp (wire2_zero p q hne ▸ hi).symm
        · exact hjq (wire2_one p q hne ▸ hi).symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
        Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hjp hjq]

/-- Place a `C̄C…CNOT` gate on an embedding `wires : Fin (k + 2) ↪ Fin N`, where wire `0` is the
0-control, wires `1..k` are the 1-controls, and wire `k + 1` is the target. -/
noncomputable def placeNegCtrlMultiCnot {N k : ℕ} (wires : Fin (k + 2) ↪ Fin N) : PlacedGate N where
  arity := k + 2
  gate := negCtrlMultiCnotGate k
  wires := wires

/-- `placeNegCtrlMultiCnot wires` has arity `k + 2`. -/
@[simp] theorem arity_placeNegCtrlMultiCnot {N k : ℕ} (wires : Fin (k + 2) ↪ Fin N) :
    (placeNegCtrlMultiCnot wires).arity = k + 2 := by rfl

/-- Action of `placeNegCtrlMultiCnot wires` on a computational basis state `|a⟩`. -/
theorem eval_placeNegCtrlMultiCnot_ket {N k : ℕ} (wires : Fin (k + 2) ↪ Fin N)
    (a : Fin N → Bool) :
    (placeNegCtrlMultiCnot wires).eval (ket a) =
      ket (Function.update a (wires (Fin.last (k + 1)))
        (xor (a (wires (Fin.last (k + 1))))
          ((!a (wires ⟨0, by omega⟩)) &&
            (List.finRange k).all fun j ↦ a (wires ⟨j.val + 1, by omega⟩)))) := by
  have h := PlacedGate.eval_ofPerm_ket
    ((negCtrlMultiCnotFun_involutive k).toPerm (negCtrlMultiCnotFun k)) wires a
  change (PlacedGate.mk (k + 2)
    (Gate.ofPerm ((negCtrlMultiCnotFun_involutive k).toPerm (negCtrlMultiCnotFun k))) wires).eval
    (ket a) = _
  rw [h]
  congr 1
  funext j
  by_cases hj : ∃ i : Fin (k + 2), wires i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    change negCtrlMultiCnotFun k (a ∘ wires) i = _
    by_cases hi : i = Fin.last (k + 1)
    · subst hi
      simp [negCtrlMultiCnotFun, Function.update_self]
    · have hne : wires i ≠ wires (Fin.last (k + 1)) := fun h' ↦ hi (wires.injective h')
      simp [negCtrlMultiCnotFun, Function.update_of_ne hi, Function.update_of_ne hne]
  · rw [splitEquiv_symm_apply_of_not _ _ _ j hj, splitEquiv_apply_snd]
    have hne : j ≠ wires (Fin.last (k + 1)) := fun h' ↦ hj ⟨Fin.last (k + 1), h'.symm⟩
    rw [Function.update_of_ne hne]

/-! ### Circuit combinators `X^{⊗ N}` and `Rev` (Section 4.6) -/

/-- The `N`-gate circuit applying Pauli `X` to every qubit (`X^{⊗ N}`, `main.tex:219`). -/
noncomputable def allXCircuit (N : ℕ) : Circuit N :=
  (List.finRange N).map placeX

/-- Gate count of `allXCircuit N` is `N`. -/
@[simp] theorem length_allXCircuit (N : ℕ) : (allXCircuit N).length = N := by
  simp [allXCircuit]

/-- Every gate in `allXCircuit N` acts on 1 qubit. -/
theorem arity_mem_allXCircuit {N : ℕ} {g : PlacedGate N} (hg : g ∈ allXCircuit N) :
    g.arity = 1 := by
  simp only [allXCircuit, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  rfl

/-- `allXCircuit N` implements `flipConfig` on computational basis states. -/
theorem circuitImplements_allXCircuit (N : ℕ) :
    CircuitImplements (allXCircuit N) (flipConfig (N := N)) := by
  have hgen : ∀ (l : List (Fin N)), l.Nodup → ∀ (a : Fin N → Bool),
      Circuit.eval (l.map placeX) (ket a) =
        ket (fun i ↦ if i ∈ l then !a i else a i) := by
    intro l
    induction l with
    | nil =>
      intro _ a
      simp [Circuit.eval_nil]
    | cons q l ih =>
      intro hnd a
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, Circuit.eval_cons, eval_placeX_ket, ih hnd.2]
      congr 1
      funext i
      rcases eq_or_ne i q with rfl | hi
      · simp [hnd.1]
      · simp [hi]
  intro a
  rw [allXCircuit, hgen (List.finRange N) (List.nodup_finRange N) a]
  congr 1
  funext i
  simp [flipConfig]

/-- Vertical reflection `Rev(C)` of an `N`-qubit circuit, reversing all qubit indices
(`main.tex:221`). -/
noncomputable def revCircuit {N : ℕ} (C : Circuit N) : Circuit N :=
  Circuit.mapWires Fin.revPerm.toEmbedding C

/-- `revCircuit` preserves gate count. -/
@[simp] theorem length_revCircuit {N : ℕ} (C : Circuit N) : (revCircuit C).length = C.length := by
  simp [revCircuit, Circuit.mapWires]

/-- Every gate in `revCircuit C` has the same arity as the corresponding gate in `C`. -/
theorem exists_arity_eq_of_mem_revCircuit {N : ℕ} {C : Circuit N} {g : PlacedGate N}
    (hg : g ∈ revCircuit C) : ∃ g' ∈ C, g.arity = g'.arity := by
  simp only [revCircuit, Circuit.mapWires, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact ⟨g', hg', rfl⟩

/-- `revCircuit C` conjugates the implemented classical transition function by `revConfig`. -/
theorem circuitImplements_revCircuit {N : ℕ} {C : Circuit N}
    {F : (Fin N → Bool) → (Fin N → Bool)} (hC : CircuitImplements C F) :
    CircuitImplements (revCircuit C) (fun a ↦ revConfig (F (revConfig a))) := by
  intro a
  ext y
  rw [Circuit.eval_ket_apply, revCircuit, Circuit.matrix_mapWires]
  have hagree : AgreeOff Fin.revPerm.toEmbedding y a := by
    intro j hj
    exfalso
    exact hj j.rev (by simp)
  rw [ite_eq_left hagree, ← Circuit.eval_ket_apply]
  have hrev_a : a ∘ Fin.revPerm.toEmbedding = revConfig a := rfl
  rw [hrev_a, hC (revConfig a), ket_apply, ket_apply]
  have hiff : (y ∘ Fin.revPerm.toEmbedding = F (revConfig a)) ↔
      (y = revConfig (F (revConfig a))) := by
    constructor <;> intro h
    · funext i
      simpa [revConfig] using congrFun h i.rev
    · funext i
      simpa [revConfig] using congrFun h i.rev
  exact if_congr hiff rfl rfl

/-- Every gate of `C` acts on at most `k` qubits. -/
def AllGatesArityLe {N : ℕ} (k : ℕ) (C : Circuit N) : Prop :=
  ∀ g ∈ C, g.arity ≤ k

/-- Characterization of `AllGatesArityLe`. -/
theorem allGatesArityLe_iff {N : ℕ} (k : ℕ) (C : Circuit N) :
    AllGatesArityLe k C ↔ ∀ g ∈ C, g.arity ≤ k :=
  Iff.rfl

/-- The empty circuit satisfies every arity bound. -/
theorem allGatesArityLe_nil {N k : ℕ} : AllGatesArityLe k ([] : Circuit N) := by
  intro _ hg; simp at hg

/-- Prepending a gate of arity `≤ k` preserves `AllGatesArityLe k`. -/
theorem allGatesArityLe_cons {N k : ℕ} {g : PlacedGate N} {C : Circuit N}
    (hg : g.arity ≤ k) (hC : AllGatesArityLe k C) : AllGatesArityLe k (g :: C) := by
  intro g' hg'
  rcases List.mem_cons.mp hg' with rfl | hmem
  · exact hg
  · exact hC g' hmem

/-- A single-gate circuit satisfies `AllGatesArityLe k` iff its gate has arity `≤ k`. -/
theorem allGatesArityLe_singleton {N k : ℕ} {g : PlacedGate N} (hg : g.arity ≤ k) :
    AllGatesArityLe k [g] :=
  allGatesArityLe_cons hg allGatesArityLe_nil

/-- `AllGatesArityLe` is preserved by circuit concatenation. -/
theorem allGatesArityLe_append {N k : ℕ} {C D : Circuit N}
    (hC : AllGatesArityLe k C) (hD : AllGatesArityLe k D) :
    AllGatesArityLe k (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

/-- `AllGatesArityLe` is preserved by `revCircuit`. -/
theorem allGatesArityLe_revCircuit {N k : ℕ} {C : Circuit N} (hC : AllGatesArityLe k C) :
    AllGatesArityLe k (revCircuit C) := by
  intro g hg
  obtain ⟨g', hg', har⟩ := exists_arity_eq_of_mem_revCircuit hg
  rw [har]
  exact hC g' hg'

/-- Monotonicity of `AllGatesArityLe` in the arity bound. -/
theorem allGatesArityLe_mono {N k₁ k₂ : ℕ} {C : Circuit N} (hk : k₁ ≤ k₂)
    (hC : AllGatesArityLe k₁ C) : AllGatesArityLe k₂ C :=
  fun g hg ↦ le_trans (hC g hg) hk

end Papers.arxiv_2501_06648
