module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A generalization of
   Deterministic Finite Automata related to discharging", arXiv:2506.14072 (v1),
   https://arxiv.org/abs/2506.14072v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Computability.DFA
public import TauCeti.Computability.DFAO

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Digits

/-!
# Discharging Deterministic Finite Automata and Binary Expansion Words

This module formalizes the core automaton structures and introductory Thue–Morse example of John M.
Campbell, *"A generalization of Deterministic Finite Automata related to discharging"*
(`arXiv:2506.14072v1`), built on `DFA` (`Mathlib.Computability.DFA`), `TauCeti.DFAO`
(`TauCeti.Computability.DFAO`), and `TauCeti.thueMorse`
(`PaperLib.Computability.AutomaticSequence.ThueMorse`):

- `binaryExpansionWord`: the nonempty most-significant-bit-first binary word of `n : ℕ` (`[0]` at
  `0` and the reversed `Fin 2` base-`2` digits for `n ≥ 1`).
- `thueMorseDFA` and `thueMorseSeq`: the two-state DFA of the introduction and its equivalence with
  parity of binary `1`-digits and `TauCeti.thueMorse`.
- `DDFA` and `DDFAO`: Discharging Deterministic Finite Automata (without and with output), carrying
  nonnegative rational weights `nCurrent` and `nNotCurrent` subject to the unit total-charge axiom,
  together with the explicit rule-set representation `DDFA.ruleSet`.

## Main declarations

- `Papers.arxiv_2506_14072.binaryExpansionWord`, `Papers.arxiv_2506_14072.thueMorseDFA`,
  `Papers.arxiv_2506_14072.thueMorseSeq`
- `Papers.arxiv_2506_14072.DDFA`, `Papers.arxiv_2506_14072.DDFA.ruleSet`,
  `Papers.arxiv_2506_14072.DDFAO`, `Papers.arxiv_2506_14072.DDFAO.toDDFA`,
  `Papers.arxiv_2506_14072.DDFA.toDDFAO`

## Source correspondence

- `DischargingDFAv193.tex` (`arXiv:2506.14072v1`):
  - `\label{definitionDFA}` (lines 82–87): upstream `DFA α σ` with `[Finite σ] [Fintype α]
    [Nonempty α]` (`Nonempty σ` witnessed by `DFA.start`)
  - `\label{exTM}`, `\label{TMsequence}` (lines 98–134): `thueMorseDFA`, `thueMorseSeq`,
    `thueMorseSeq_eq_digits_sum_mod_two`, `thueMorseSeq_eq_thueMorse`, `thueMorseSeq_prefix`
  - `\label{definitionDDFA}`, `\label{totalaxiom}` (lines 156–174): `DDFA`, `DDFA.ruleSet`
  - `\label{definitionDFAO}` (lines 395–401) and DDFAO definition (lines 414–421): upstream
    `TauCeti.DFAO α σ Δ` and `DDFAO`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_14072

open TauCeti

universe u v w

/-! ### Nonempty MSB-first binary expansion words and the Thue–Morse DFA -/

/-- The nonempty most-significant-bit-first base-`2` expansion of `n : ℕ` as a word over `Fin 2`:
`[0]` for `n = 0`, and the reversed list of base-`2` digits `((Nat.digits 2 n).map (Fin.ofNat 2))`
for `n ≥ 1`. -/
def binaryExpansionWord (n : ℕ) : List (Fin 2) :=
  if n = 0 then [0] else ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse

/-- Definitional unfolding of `binaryExpansionWord`. -/
theorem binaryExpansionWord_def (n : ℕ) :
    binaryExpansionWord n =
      if n = 0 then [0] else ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse := by
  rfl

@[simp]
theorem binaryExpansionWord_zero : binaryExpansionWord 0 = [0] := by
  rfl

@[simp]
theorem binaryExpansionWord_one : binaryExpansionWord 1 = [1] := by
  decide

/-- For positive `n`, `binaryExpansionWord n` is the reversed `Fin 2` digit list of `n`. -/
theorem binaryExpansionWord_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    binaryExpansionWord n = ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse := by
  simp [binaryExpansionWord_def, hn]

/-- Appending `0` to `binaryExpansionWord n` for `n ≠ 0` gives `binaryExpansionWord (2 * n)`. -/
theorem binaryExpansionWord_two_mul {n : ℕ} (hn : n ≠ 0) :
    binaryExpansionWord (2 * n) = binaryExpansionWord n ++ [0] := by
  have h2n : 2 * n ≠ 0 := Nat.mul_ne_zero (by decide) hn
  rw [binaryExpansionWord_of_ne_zero h2n, binaryExpansionWord_of_ne_zero hn]
  have hdig : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
    rw [Nat.digits_def' (by decide : 2 ≤ 2) (Nat.pos_of_ne_zero h2n)]
    simp
  rw [hdig, List.map_cons, List.reverse_cons]
  rfl

/-- Appending `1` to `binaryExpansionWord n` for `n ≠ 0` gives `binaryExpansionWord (2 * n + 1)`. -/
theorem binaryExpansionWord_two_mul_add_one {n : ℕ} (hn : n ≠ 0) :
    binaryExpansionWord (2 * n + 1) = binaryExpansionWord n ++ [1] := by
  have h2n1 : 2 * n + 1 ≠ 0 := Nat.succ_ne_zero _
  rw [binaryExpansionWord_of_ne_zero h2n1, binaryExpansionWord_of_ne_zero hn]
  have hdig : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
    rw [Nat.digits_def' (by decide : 2 ≤ 2) (Nat.succ_pos _)]
    have hdiv : (2 * n + 1) / 2 = n := by omega
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    rw [hmod, hdiv]
  rw [hdig, List.map_cons, List.reverse_cons]
  rfl

/-- For every `l : ℕ`, the binary expansion word of `2 ^ l` is `1` followed by `l` zeros. -/
theorem binaryExpansionWord_two_pow (l : ℕ) :
    binaryExpansionWord (2 ^ l) = 1 :: List.replicate l 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hne : 2 ^ l ≠ 0 := by positivity
    rw [Nat.pow_succ', binaryExpansionWord_two_mul hne, ih, List.replicate_succ',
      List.cons_append]

/-- Every `n : ℕ` has a nonempty binary expansion word. -/
theorem binaryExpansionWord_ne_nil (n : ℕ) : binaryExpansionWord n ≠ [] := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [binaryExpansionWord_of_ne_zero hn]
    simp [Nat.digits_ne_nil_iff_ne_zero.mpr hn]

/-- The binary expansion word of `10` is `[1, 0, 1, 0]`. -/
theorem binaryExpansionWord_ten : binaryExpansionWord 10 = [1, 0, 1, 0] := by
  decide

/-- The two-state Deterministic Finite Automaton over `Fin 2` whose final state on the binary
expansion of `n` records the parity of `1`-digits (the Thue–Morse sequence), with initial and sole
accepting state `0`. -/
def thueMorseDFA : DFA (Fin 2) (Fin 2) where
  step q a := q + a
  start := 0
  accept := {0}

/-- Definitional unfolding of `thueMorseDFA`. -/
theorem thueMorseDFA_def :
    thueMorseDFA = { step := fun q a ↦ q + a, start := 0, accept := {0} } := by
  rfl

@[simp]
theorem thueMorseDFA_step (q a : Fin 2) : thueMorseDFA.step q a = q + a := by
  rfl

@[simp]
theorem thueMorseDFA_start : thueMorseDFA.start = 0 := by
  rfl

@[simp]
theorem thueMorseDFA_accept : thueMorseDFA.accept = {0} := by
  rfl

private lemma thueMorseDFA_evalFrom_eq (q : Fin 2) (w : List (Fin 2)) :
    (thueMorseDFA.evalFrom q w).val = (q.val + (w.map Fin.val).sum) % 2 := by
  induction w generalizing q with
  | nil =>
    simp [Nat.mod_eq_of_lt q.isLt]
  | cons a w ih =>
    simp only [DFA.evalFrom_cons, thueMorseDFA_step, List.map_cons, List.sum_cons]
    rw [ih]
    have hval : (q + a).val = (q.val + a.val) % 2 := Fin.val_add q a
    omega

/-- The integer-valued sequence `t(n) ∈ {0, 1}` produced as the final state label of `thueMorseDFA`
on `binaryExpansionWord n`. -/
def thueMorseSeq (n : ℕ) : ℕ :=
  (thueMorseDFA.eval (binaryExpansionWord n)).val

/-- Definitional unfolding of `thueMorseSeq`. -/
theorem thueMorseSeq_def (n : ℕ) :
    thueMorseSeq n = (thueMorseDFA.eval (binaryExpansionWord n)).val := by
  rfl

/-- Evaluating `thueMorseDFA` on `binaryExpansionWord n` computes the number of `1`-digits of `n`
in base `2`, modulo `2`. -/
theorem thueMorseSeq_eq_digits_sum_mod_two (n : ℕ) :
    thueMorseSeq n = (Nat.digits 2 n).sum % 2 := by
  rw [thueMorseSeq_def, DFA.eval, thueMorseDFA_start, thueMorseDFA_evalFrom_eq]
  by_cases hn : n = 0
  · subst hn
    decide
  · rw [binaryExpansionWord_of_ne_zero hn, List.map_reverse, List.sum_reverse,
      Nat.map_val_map_ofNat_digits (by decide : 2 ≤ 2) n]
    simp

/-- Agreement of `thueMorseSeq` with the canonical `TauCeti.thueMorse` sequence. -/
theorem thueMorseSeq_eq_thueMorse (n : ℕ) :
    thueMorseSeq n = if thueMorse n then 1 else 0 := by
  rw [thueMorseSeq_eq_digits_sum_mod_two, thueMorse_def]
  have hmod : (Nat.digits 2 n).sum % 2 = 0 ∨ (Nat.digits 2 n).sum % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

/-- A binary expansion word is accepted by `thueMorseDFA` iff `TauCeti.thueMorse n = false`. -/
theorem binaryExpansionWord_mem_accepts_thueMorseDFA (n : ℕ) :
    binaryExpansionWord n ∈ thueMorseDFA.accepts ↔ thueMorse n = false := by
  rw [DFA.mem_accepts, thueMorseDFA_accept, Set.mem_singleton_iff, Fin.ext_iff]
  change thueMorseSeq n = 0 ↔ thueMorse n = false
  rw [thueMorseSeq_eq_thueMorse]
  cases thueMorse n <;> simp

/-- Explicit verification of the initial 22 entries of `thueMorseSeq`. -/
theorem thueMorseSeq_prefix :
    List.map thueMorseSeq (List.range 22) =
      [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1] := by
  decide

/-! ### Discharging DFAs and Discharging DFAOs -/

/-- A Discharging Deterministic Finite Automaton (DDFA) over an alphabet `α` and state type `σ`:
a `DFA α σ` equipped with nonnegative rational weights `nCurrent q s` and `nNotCurrent q s`
satisfying the unit total-charge identity `nCurrent q s + ∑_{t ≠ s} nNotCurrent q t = 1` for every
`q : σ` and `s : α`. -/
@[ext]
structure DDFA (α : Type u) (σ : Type v) extends DFA α σ where
  /-- Fraction of charge sent along the transition for the currently read character `s`. -/
  nCurrent : σ → α → ℚ
  /-- Fraction of charge sent along a non-current character transition `t ≠ s`. -/
  nNotCurrent : σ → α → ℚ
  /-- Nonnegativity of current-character discharging weights. -/
  nCurrent_nonneg : ∀ q s, 0 ≤ nCurrent q s
  /-- Nonnegativity of non-current-character discharging weights. -/
  nNotCurrent_nonneg : ∀ q s, 0 ≤ nNotCurrent q s
  /-- Unit total-charge axiom: for each `q` and `s`, the current weight plus all non-current
  weights over `t ≠ s` equals `1`. -/
  total_charge : ∀ q s, nCurrent q s + ∑ᶠ t ∈ ({s}ᶜ : Set α), nNotCurrent q t = 1

/-- A Discharging Deterministic Finite Automaton with Output (DDFAO) over an alphabet `α`, state
type `σ`, and output alphabet `Δ`: a `TauCeti.DFAO α σ Δ` equipped with nonnegative rational
discharging weights `nCurrent` and `nNotCurrent` satisfying the unit total-charge identity. -/
@[ext]
structure DDFAO (α : Type u) (σ : Type v) (Δ : Type w) extends DFAO α σ Δ where
  /-- Fraction of charge sent along the transition for the currently read character `s`. -/
  nCurrent : σ → α → ℚ
  /-- Fraction of charge sent along a non-current character transition `t ≠ s`. -/
  nNotCurrent : σ → α → ℚ
  /-- Nonnegativity of current-character discharging weights. -/
  nCurrent_nonneg : ∀ q s, 0 ≤ nCurrent q s
  /-- Nonnegativity of non-current-character discharging weights. -/
  nNotCurrent_nonneg : ∀ q s, 0 ≤ nNotCurrent q s
  /-- Unit total-charge axiom: for each `q` and `s`, the current weight plus all non-current
  weights over `t ≠ s` equals `1`. -/
  total_charge : ∀ q s, nCurrent q s + ∑ᶠ t ∈ ({s}ᶜ : Set α), nNotCurrent q t = 1

section RulesAPI

variable {α : Type u} {σ : Type v} {Δ : Type w}

private lemma finsum_compl_singleton_eq_sum_erase [Fintype α] [DecidableEq α] (s : α)
    (f : α → ℚ) :
    (∑ᶠ t ∈ ({s}ᶜ : Set α), f t) = ∑ t ∈ Finset.univ.erase s, f t := by
  have hset : ({s}ᶜ : Set α) = ↑(Finset.univ.erase s) := by
    ext t
    simp [eq_comm]
  rw [hset, finsum_mem_coe_finset]

/-- Unit total-charge identity for `DDFA` expressed with `Finset.univ.erase s`. -/
theorem DDFA.total_charge_erase [Fintype α] [DecidableEq α] (M : DDFA α σ) (q : σ) (s : α) :
    M.nCurrent q s + ∑ t ∈ Finset.univ.erase s, M.nNotCurrent q t = 1 := by
  rw [← finsum_compl_singleton_eq_sum_erase]
  exact M.total_charge q s

/-- Unit total-charge identity for `DDFAO` expressed with `Finset.univ.erase s`. -/
theorem DDFAO.total_charge_erase [Fintype α] [DecidableEq α] (M : DDFAO α σ Δ) (q : σ) (s : α) :
    M.nCurrent q s + ∑ t ∈ Finset.univ.erase s, M.nNotCurrent q t = 1 := by
  rw [← finsum_compl_singleton_eq_sum_erase]
  exact M.total_charge q s

/-- Construct a `DDFA` from `Finset.univ.erase` total-charge equations. -/
def DDFA.ofErase [Fintype α] [DecidableEq α] (base : DFA α σ) (nCur nNot : σ → α → ℚ)
    (hCur : ∀ q s, 0 ≤ nCur q s) (hNot : ∀ q s, 0 ≤ nNot q s)
    (hTot : ∀ q s, nCur q s + ∑ t ∈ Finset.univ.erase s, nNot q t = 1) : DDFA α σ where
  toDFA := base
  nCurrent := nCur
  nNotCurrent := nNot
  nCurrent_nonneg := hCur
  nNotCurrent_nonneg := hNot
  total_charge q s := by
    rw [finsum_compl_singleton_eq_sum_erase]
    exact hTot q s

@[simp]
theorem DDFA.ofErase_toDFA [Fintype α] [DecidableEq α] (base : DFA α σ) (nCur nNot : σ → α → ℚ)
    (hCur : ∀ q s, 0 ≤ nCur q s) (hNot : ∀ q s, 0 ≤ nNot q s)
    (hTot : ∀ q s, nCur q s + ∑ t ∈ Finset.univ.erase s, nNot q t = 1) :
    (DDFA.ofErase base nCur nNot hCur hNot hTot).toDFA = base := by
  rfl

@[simp]
theorem DDFA.ofErase_nCurrent [Fintype α] [DecidableEq α] (base : DFA α σ) (nCur nNot : σ → α → ℚ)
    (hCur : ∀ q s, 0 ≤ nCur q s) (hNot : ∀ q s, 0 ≤ nNot q s)
    (hTot : ∀ q s, nCur q s + ∑ t ∈ Finset.univ.erase s, nNot q t = 1) :
    (DDFA.ofErase base nCur nNot hCur hNot hTot).nCurrent = nCur := by
  rfl

@[simp]
theorem DDFA.ofErase_nNotCurrent [Fintype α] [DecidableEq α] (base : DFA α σ)
    (nCur nNot : σ → α → ℚ) (hCur : ∀ q s, 0 ≤ nCur q s) (hNot : ∀ q s, 0 ≤ nNot q s)
    (hTot : ∀ q s, nCur q s + ∑ t ∈ Finset.univ.erase s, nNot q t = 1) :
    (DDFA.ofErase base nCur nNot hCur hNot hTot).nNotCurrent = nNot := by
  rfl

/-- Construct a `DDFAO` from `Finset.univ.erase` total-charge equations. -/
def DDFAO.ofErase [Fintype α] [DecidableEq α] (base : DFAO α σ Δ) (nCur nNot : σ → α → ℚ)
    (hCur : ∀ q s, 0 ≤ nCur q s) (hNot : ∀ q s, 0 ≤ nNot q s)
    (hTot : ∀ q s, nCur q s + ∑ t ∈ Finset.univ.erase s, nNot q t = 1) : DDFAO α σ Δ where
  toDFAO := base
  nCurrent := nCur
  nNotCurrent := nNot
  nCurrent_nonneg := hCur
  nNotCurrent_nonneg := hNot
  total_charge q s := by
    rw [finsum_compl_singleton_eq_sum_erase]
    exact hTot q s

@[simp]
theorem DDFAO.ofErase_toDFAO [Fintype α] [DecidableEq α] (base : DFAO α σ Δ)
    (nCur nNot : σ → α → ℚ) (hCur : ∀ q s, 0 ≤ nCur q s) (hNot : ∀ q s, 0 ≤ nNot q s)
    (hTot : ∀ q s, nCur q s + ∑ t ∈ Finset.univ.erase s, nNot q t = 1) :
    (DDFAO.ofErase base nCur nNot hCur hNot hTot).toDFAO = base := by
  rfl

@[simp]
theorem DDFAO.ofErase_nCurrent [Fintype α] [DecidableEq α] (base : DFAO α σ Δ)
    (nCur nNot : σ → α → ℚ) (hCur : ∀ q s, 0 ≤ nCur q s) (hNot : ∀ q s, 0 ≤ nNot q s)
    (hTot : ∀ q s, nCur q s + ∑ t ∈ Finset.univ.erase s, nNot q t = 1) :
    (DDFAO.ofErase base nCur nNot hCur hNot hTot).nCurrent = nCur := by
  rfl

@[simp]
theorem DDFAO.ofErase_nNotCurrent [Fintype α] [DecidableEq α] (base : DFAO α σ Δ)
    (nCur nNot : σ → α → ℚ) (hCur : ∀ q s, 0 ≤ nCur q s) (hNot : ∀ q s, 0 ≤ nNot q s)
    (hTot : ∀ q s, nCur q s + ∑ t ∈ Finset.univ.erase s, nNot q t = 1) :
    (DDFAO.ofErase base nCur nNot hCur hNot hTot).nNotCurrent = nNot := by
  rfl

/-- The explicit set-of-sets rule family
`P = {{(q, s, t, nCurrent q s, nNotCurrent q t) | t ∈ α \ {s}} | q : σ, s : α}` of a `DDFA`. -/
def DDFA.ruleSet (M : DDFA α σ) : Set (Set (σ × α × α × ℚ × ℚ)) :=
  {S | ∃ q s, S = {x | ∃ t ≠ s, x = (q, s, t, M.nCurrent q s, M.nNotCurrent q t)}}

/-- Definitional unfolding of `DDFA.ruleSet`. -/
theorem DDFA.ruleSet_def (M : DDFA α σ) :
    M.ruleSet =
      {S | ∃ q s, S = {x | ∃ t ≠ s, x = (q, s, t, M.nCurrent q s, M.nNotCurrent q t)}} := by
  rfl

@[simp]
theorem DDFA.mem_ruleSet_iff (M : DDFA α σ) {S : Set (σ × α × α × ℚ × ℚ)} :
    S ∈ M.ruleSet ↔
      ∃ q s, S = {x | ∃ t ≠ s, x = (q, s, t, M.nCurrent q s, M.nNotCurrent q t)} := by
  rfl

/-- Underlying `DDFA` of a `DDFAO` obtained by specifying an accepting set `S : Set Δ` of outputs
(via `TauCeti.DFAO.toDFA`). -/
def DDFAO.toDDFA (M : DDFAO α σ Δ) (S : Set Δ) : DDFA α σ where
  toDFA := M.toDFAO.toDFA S
  nCurrent := M.nCurrent
  nNotCurrent := M.nNotCurrent
  nCurrent_nonneg := M.nCurrent_nonneg
  nNotCurrent_nonneg := M.nNotCurrent_nonneg
  total_charge := M.total_charge

@[simp]
theorem DDFAO.toDDFA_step (M : DDFAO α σ Δ) (S : Set Δ) :
    (M.toDDFA S).step = M.step :=
  M.toDFAO.toDFA_step S

@[simp]
theorem DDFAO.toDDFA_start (M : DDFAO α σ Δ) (S : Set Δ) :
    (M.toDDFA S).start = M.start :=
  M.toDFAO.toDFA_start S

@[simp]
theorem DDFAO.toDDFA_nCurrent (M : DDFAO α σ Δ) (S : Set Δ) :
    (M.toDDFA S).nCurrent = M.nCurrent := by
  rfl

@[simp]
theorem DDFAO.toDDFA_nNotCurrent (M : DDFAO α σ Δ) (S : Set Δ) :
    (M.toDDFA S).nNotCurrent = M.nNotCurrent := by
  rfl

@[simp]
theorem DDFAO.evalFrom_toDDFA (M : DDFAO α σ Δ) (S : Set Δ) (q : σ) (w : List α) :
    (M.toDDFA S).evalFrom q w = M.evalFrom q w :=
  M.toDFAO.evalFrom_toDFA S q w

@[simp]
theorem DDFAO.eval_toDDFA (M : DDFAO α σ Δ) (S : Set Δ) (w : List α) :
    (M.toDDFA S).eval w = M.eval w :=
  M.toDFAO.eval_toDFA S w

/-- Equip a `DDFA` with an output map `output : σ → Δ` to form a `DDFAO`. -/
def DDFA.toDDFAO (M : DDFA α σ) (output : σ → Δ) : DDFAO α σ Δ where
  step := M.step
  start := M.start
  output := output
  nCurrent := M.nCurrent
  nNotCurrent := M.nNotCurrent
  nCurrent_nonneg := M.nCurrent_nonneg
  nNotCurrent_nonneg := M.nNotCurrent_nonneg
  total_charge := M.total_charge

@[simp]
theorem DDFA.toDDFAO_step (M : DDFA α σ) (output : σ → Δ) :
    (M.toDDFAO output).step = M.step := by
  rfl

@[simp]
theorem DDFA.toDDFAO_start (M : DDFA α σ) (output : σ → Δ) :
    (M.toDDFAO output).start = M.start := by
  rfl

@[simp]
theorem DDFA.toDDFAO_output (M : DDFA α σ) (output : σ → Δ) :
    (M.toDDFAO output).output = output := by
  rfl

@[simp]
theorem DDFA.toDDFAO_nCurrent (M : DDFA α σ) (output : σ → Δ) :
    (M.toDDFAO output).nCurrent = M.nCurrent := by
  rfl

@[simp]
theorem DDFA.toDDFAO_nNotCurrent (M : DDFA α σ) (output : σ → Δ) :
    (M.toDDFAO output).nNotCurrent = M.nNotCurrent := by
  rfl

end RulesAPI

end Papers.arxiv_2506_14072
