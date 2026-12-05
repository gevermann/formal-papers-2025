module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.RenormExamples

/-!
# Fibonacci Substitution Fixed Points and Admissibility (`ex3`)

This module constructs binary substitution composition `compSubst`, the Fibonacci substitution
`fibSubst` ($\psi(0) = 010$, $\psi(1) = 10$), its iterates `fibSubstIter`, and its unique fixed
points `fibSeqA` and `fibSeqB`, proving `(fibSeqA, fibSeqB) ∈ admissiblePairs` for
in Lu, Steiner, and Zou (`arXiv:2509.04227`).

## Main declarations

* `compSubst`, `compSubst_w0`, `compSubst_w1`, `compSubst_evalSeq`.
* `fibSubst`, `fibSubst_def`, `fibSubstIter`, `fibSubstIter_evalSeq`.
* `fibSeqA`, `fibSeqB`, `fibSeq_fixedPoint`, `fibSeq_fixedPoint_unique`,
  `fibSeq_mem_admissiblePairs`.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  -  (lines 918--921): `fibSubst`, `fibSubstIter`, `fibSeqA`, `fibSeqB`,
    `fibSeq_fixedPoint`, `fibSeq_fixedPoint_unique`, `fibSeq_mem_admissiblePairs`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function PiNat Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2509_04227

/-! ### 3. Fibonacci Substitution Fixed Points (`fibSubst`, `fibSeqA`, `fibSeqB`) -/

/-- Composition $\varphi \circ \psi$ of two binary order-preserving substitutions. -/
def compSubst (φ ψ : BinSubst) : BinSubst where
  w0 := φ.evalWord ψ.w0
  w1 := φ.evalWord ψ.w1
  hw0 := by
    obtain ⟨t, ht⟩ := ψ.hw0
    obtain ⟨s, hs⟩ := φ.hw0
    exact ⟨s ++ φ.evalWord t, by rw [ht, BinSubst.evalWord_cons, BinSubst.word_zero, hs]; rfl⟩
  hw1 := by
    obtain ⟨t, ht⟩ := ψ.hw1
    obtain ⟨s, hs⟩ := φ.hw1
    exact ⟨s ++ φ.evalWord t, by rw [ht, BinSubst.evalWord_cons, BinSubst.word_one, hs]; rfl⟩

theorem compSubst_w0 (φ ψ : BinSubst) : (compSubst φ ψ).w0 = φ.evalWord ψ.w0 := rfl

theorem compSubst_w1 (φ ψ : BinSubst) : (compSubst φ ψ).w1 = φ.evalWord ψ.w1 := rfl

private theorem compSubst_evalWord (φ ψ : BinSubst) (u : List (Fin 2)) :
    (compSubst φ ψ).evalWord u = φ.evalWord (ψ.evalWord u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    fin_cases a
    · simp [BinSubst.evalWord_cons, BinSubst.evalWord_append, compSubst_w0, ih]
    · simp [BinSubst.evalWord_cons, BinSubst.evalWord_append, compSubst_w1, ih]

/-- Action of `compSubst φ ψ` on binary sequences equals `φ.evalSeq ∘ ψ.evalSeq`. -/
theorem compSubst_evalSeq (φ ψ : BinSubst) (x : ℕ → Fin 2) :
    (compSubst φ ψ).evalSeq x = φ.evalSeq (ψ.evalSeq x) := by
  funext n; have hn := (compSubst φ ψ).lt_length_evalWord_prefixList_succ x n
  have hn' : n < (φ.evalWord (prefixList (ψ.evalSeq x)
      (ψ.evalWord (prefixList x (n + 1))).length)).length := by
    simpa [compSubst_evalWord, ψ.prefixList_evalSeq_length_evalWord] using hn
  rw [(compSubst φ ψ).evalSeq_eq_getElem_evalWord x hn,
    φ.evalSeq_eq_getElem_evalWord (ψ.evalSeq x) hn']
  simp [compSubst_evalWord, ψ.prefixList_evalSeq_length_evalWord]

private theorem binSubst_id_w0 : BinSubst.id.w0 = [0] := rfl
private theorem binSubst_id_w1 : BinSubst.id.w1 = [1] := rfl

/-- Fibonacci binary order-preserving substitution $\psi(0) = 010$, $\psi(1) = 10$. -/
def fibSubst : BinSubst where
  w0 := [0, 1, 0]; w1 := [1, 0]; hw0 := ⟨[1, 0], rfl⟩; hw1 := ⟨[0], rfl⟩

theorem fibSubst_def : fibSubst = ⟨[0, 1, 0], [1, 0], ⟨[1, 0], rfl⟩, ⟨[0], rfl⟩⟩ := rfl

/-- Image word `fibSubst.w0 = [0, 1, 0]`. -/
theorem fibSubst_w0 : fibSubst.w0 = [0, 1, 0] := rfl
/-- Image word `fibSubst.w1 = [1, 0]`. -/
theorem fibSubst_w1 : fibSubst.w1 = [1, 0] := rfl

private theorem fibSubst_evalSeq_split (x : ℕ → Fin 2) :
    fibSubst.evalSeq x = prependWord (fibSubst.word (x 0)) (fibSubst.evalSeq (shift 1 x)) := by
  conv_lhs => rw [← prependWord_prefixList_shift x 1]
  have hp : prefixList x 1 = [x 0] := List.ext_getElem (by simp) fun s hs1 _ ↦ by
    obtain rfl : s = 0 := by simp at hs1; omega
    simp
  rw [hp, fibSubst.evalSeq_prependWord, fibSubst.evalWord_singleton]

/-- Iterates $\psi^k$ of `fibSubst` as binary substitutions (`fibSubstIter 0 = BinSubst.id`). -/
def fibSubstIter : ℕ → BinSubst
  | 0 => BinSubst.id
  | k + 1 => compSubst (fibSubstIter k) fibSubst

theorem fibSubstIter_zero : fibSubstIter 0 = BinSubst.id := rfl

theorem fibSubstIter_succ (k : ℕ) : fibSubstIter (k + 1) = compSubst (fibSubstIter k) fibSubst :=
  rfl

/-- Inductive word concatenation formulas for `(fibSubstIter (k + 1)).w0` and `.w1`. -/
theorem fibSubstIter_words_succ (k : ℕ) :
    (fibSubstIter (k + 1)).w1 = (fibSubstIter k).w1 ++ (fibSubstIter k).w0 ∧
      (fibSubstIter (k + 1)).w0 = (fibSubstIter k).w0 ++ (fibSubstIter (k + 1)).w1 := by
  rw [fibSubstIter_succ, compSubst_w1, compSubst_w0, fibSubst_w1, fibSubst_w0]
  have h1 : (fibSubstIter k).evalWord [1, 0] = (fibSubstIter k).w1 ++ (fibSubstIter k).w0 := by
    simp [BinSubst.evalWord_cons]
  have h0 : (fibSubstIter k).evalWord [0, 1, 0] =
      (fibSubstIter k).w0 ++ ((fibSubstIter k).w1 ++ (fibSubstIter k).w0) := by
    simp [BinSubst.evalWord_cons]
  exact ⟨h1, h0.trans (by rw [h1])⟩

private theorem fibSubst_evalWord_fibSubstIter (k : ℕ) :
    fibSubst.evalWord (fibSubstIter k).w0 = (fibSubstIter (k + 1)).w0 ∧
      fibSubst.evalWord (fibSubstIter k).w1 = (fibSubstIter (k + 1)).w1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hw1, hw0⟩ := fibSubstIter_words_succ k
    obtain ⟨hw1', hw0'⟩ := fibSubstIter_words_succ (k + 1)
    have h1 : fibSubst.evalWord (fibSubstIter (k + 1)).w1 = (fibSubstIter (k + 2)).w1 := by
      rw [hw1, BinSubst.evalWord_append, ih.2, ih.1, hw1']
    exact ⟨by rw [hw0, BinSubst.evalWord_append, ih.1, h1, hw0'], h1⟩

/-- Lower length bounds `k + 1 ≤ (fibSubstIter k).w0.length` and `k + 2 ≤ ...`. -/
theorem fibSubstIter_length_bounds (k : ℕ) :
    k + 1 ≤ (fibSubstIter k).w0.length ∧ k + 2 ≤ (fibSubstIter (k + 1)).w1.length := by
  induction k with
  | zero =>
    have h0 : (fibSubstIter 0).w0 = [0] := rfl
    have h1 : (fibSubstIter 1).w1 = [1, 0] := rfl
    simp [h0, h1]
  | succ k ih =>
    obtain ⟨hw1, hw0⟩ := fibSubstIter_words_succ k
    obtain ⟨hw1', _⟩ := fibSubstIter_words_succ (k + 1)
    have h0' : (fibSubstIter (k + 1)).w0.length =
        (fibSubstIter k).w0.length + (fibSubstIter (k + 1)).w1.length := by
      rw [hw0, List.length_append]
    have h1' : (fibSubstIter (k + 1 + 1)).w1.length =
        (fibSubstIter (k + 1)).w1.length + (fibSubstIter (k + 1)).w0.length := by
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, hw1', List.length_append]
    omega

/-- Strict monotonicity of word lengths `(fibSubstIter j).w0` and `.w1`. -/
theorem fibSubstIter_strictMono_length {j k : ℕ} (hjk : j < k) :
    (fibSubstIter j).w0.length < (fibSubstIter k).w0.length ∧
      (fibSubstIter j).w1.length < (fibSubstIter k).w1.length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero =>
    obtain ⟨hw1, hw0⟩ := fibSubstIter_words_succ j
    have hb0 := (fibSubstIter_length_bounds j).1; have hb1 := (fibSubstIter_length_bounds j).2
    have h0 : (fibSubstIter (j + 1)).w0.length =
        (fibSubstIter j).w0.length + (fibSubstIter (j + 1)).w1.length := by
      rw [hw0, List.length_append]
    have h1 : (fibSubstIter (j + 1)).w1.length =
        (fibSubstIter j).w1.length + (fibSubstIter j).w0.length := by
      rw [hw1, List.length_append]
    rw [show j + 1 + 0 = j + 1 by omega]; exact ⟨by omega, by omega⟩
  | succ d ih =>
    have ih' := ih (by omega); set m := j + 1 + d
    obtain ⟨hw1, hw0⟩ := fibSubstIter_words_succ m
    have hb0 := (fibSubstIter_length_bounds m).1; have hb1 := (fibSubstIter_length_bounds m).2
    have h0 : (fibSubstIter (m + 1)).w0.length =
        (fibSubstIter m).w0.length + (fibSubstIter (m + 1)).w1.length := by
      rw [hw0, List.length_append]
    have h1 : (fibSubstIter (m + 1)).w1.length =
        (fibSubstIter m).w1.length + (fibSubstIter m).w0.length := by
      rw [hw1, List.length_append]
    rw [show j + 1 + (d + 1) = m + 1 by omega]; exact ⟨by omega, by omega⟩

/-- Prefix inclusion `(fibSubstIter j).w0 <+: (fibSubstIter k).w0` and `.w1` for `j ≤ k`. -/
theorem fibSubstIter_isPrefix {j k : ℕ} (hjk : j ≤ k) :
    (fibSubstIter j).w0 <+: (fibSubstIter k).w0 ∧ (fibSubstIter j).w1 <+: (fibSubstIter k).w1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨ih0, ih1⟩ := ih (by omega); obtain ⟨hw1, hw0⟩ := fibSubstIter_words_succ (j + d)
    rw [show j + (d + 1) = (j + d) + 1 by omega, hw0, hw1]
    exact ⟨ih0.trans (List.prefix_append _ _), ih1.trans (List.prefix_append _ _)⟩

/-- `(fibSubstIter k).evalSeq` coincides with the $k$-fold iterate `fibSubst.evalSeq^[k]`. -/
theorem fibSubstIter_evalSeq (k : ℕ) (x : ℕ → Fin 2) :
    (fibSubstIter k).evalSeq x = (fibSubst.evalSeq^[k]) x := by
  induction k generalizing x with
  | zero =>
    funext n; have hn := BinSubst.id.lt_length_evalWord_prefixList_succ x n
    have hid : ∀ u : List (Fin 2), BinSubst.id.evalWord u = u := fun u ↦ by
      induction u with
      | nil => rfl
      | cons a u ih =>
        fin_cases a <;> simp [BinSubst.evalWord_cons, binSubst_id_w0, binSubst_id_w1, ih]
    rw [fibSubstIter_zero, BinSubst.id.evalSeq_eq_getElem_evalWord x hn]
    simp [hid, getElem_prefixList]
  | succ k ih => rw [fibSubstIter_succ, compSubst_evalSeq, ih, Function.iterate_succ_apply]

/-- Unique fixed point $\mathbf{a} = 01010010\cdots$ of `fibSubst` starting with $0$. -/
def fibSeqA (n : ℕ) : Fin 2 := (fibSubstIter (n + 1)).evalSeq zeroSeq n

theorem fibSeqA_def (n : ℕ) : fibSeqA n = (fibSubstIter (n + 1)).evalSeq zeroSeq n := rfl

/-- Unique fixed point $\mathbf{b} = 1001010\cdots$ of `fibSubst` starting with $1$. -/
def fibSeqB (n : ℕ) : Fin 2 := (fibSubstIter (n + 1)).evalSeq oneSeq n

theorem fibSeqB_def (n : ℕ) : fibSeqB n = (fibSubstIter (n + 1)).evalSeq oneSeq n := rfl

/-- Initial prefixes of `fibSeqA` and `fibSeqB` match `(fibSubstIter k).w0` and `.w1`. -/
theorem prefixList_fibSeq (k : ℕ) :
    prefixList fibSeqA (fibSubstIter k).w0.length = (fibSubstIter k).w0 ∧
      prefixList fibSeqB (fibSubstIter k).w1.length = (fibSubstIter k).w1 := by
  refine ⟨List.ext_getElem (by simp) fun s _ hs ↦ ?_, List.ext_getElem (by simp) fun s _ hs ↦ ?_⟩
  · rw [getElem_prefixList, fibSeqA_def, BinSubst.evalSeq_zeroSeq,
      periodicWord_apply_of_lt (by have := (fibSubstIter_length_bounds (s + 1)).1; omega)]
    rcases le_total k (s + 1) with hle | hle
    · exact ((fibSubstIter_isPrefix hle).1.getElem hs).symm
    · exact (fibSubstIter_isPrefix hle).1.getElem _
  · rw [getElem_prefixList, fibSeqB_def, BinSubst.evalSeq_oneSeq,
      periodicWord_apply_of_lt (by have := (fibSubstIter_length_bounds s).2; omega)]
    rcases le_total k (s + 1) with hle | hle
    · exact ((fibSubstIter_isPrefix hle).2.getElem hs).symm
    · exact (fibSubstIter_isPrefix hle).2.getElem _

/-- Explicit initial coordinates of `fibSeqA` and `fibSeqB`. -/
theorem fibSeq_init :
    fibSeqA 0 = 0 ∧ fibSeqA 1 = 1 ∧ fibSeqA 2 = 0 ∧ fibSeqA 3 = 1 ∧
      fibSeqA 4 = 0 ∧ fibSeqA 5 = 0 ∧
      fibSeqB 0 = 1 ∧ fibSeqB 1 = 0 ∧ fibSeqB 2 = 0 ∧ fibSeqB 3 = 1 ∧
      fibSeqB 4 = 0 ∧ fibSeqB 5 = 0 ∧ fibSeqB 6 = 1 ∧ fibSeqB 7 = 0 ∧ fibSeqB 8 = 1 := by
  have hw2_0 : (fibSubstIter 2).w0 = [0, 1, 0, 1, 0, 0, 1, 0] := by
    rw [(fibSubstIter_words_succ 1).2, (fibSubstIter_words_succ 1).1,
      (fibSubstIter_words_succ 0).2, (fibSubstIter_words_succ 0).1]
    rfl
  have hw3_1 : (fibSubstIter 3).w1 = [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0] := by
    rw [(fibSubstIter_words_succ 2).1, (fibSubstIter_words_succ 1).1,
      (fibSubstIter_words_succ 1).2, (fibSubstIter_words_succ 0).1,
      (fibSubstIter_words_succ 0).2]
    rfl
  have gA : ∀ s (hs : s < 8), fibSeqA s = ([0, 1, 0, 1, 0, 0, 1, 0] : List (Fin 2))[s]'(by
      simp; omega) := fun s hs ↦
    eq_getElem_of_prefixList_eq ((prefixList_fibSeq 2).1.trans hw2_0) (by simp; omega)
  have gB : ∀ s (hs : s < 13),
      fibSeqB s = ([1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0] : List (Fin 2))[s]'(by
        simp; omega) := fun s hs ↦
    eq_getElem_of_prefixList_eq ((prefixList_fibSeq 3).2.trans hw3_1) (by simp; omega)
  exact ⟨gA 0 (by omega), gA 1 (by omega), gA 2 (by omega), gA 3 (by omega), gA 4 (by omega),
    gA 5 (by omega), gB 0 (by omega), gB 1 (by omega), gB 2 (by omega), gB 3 (by omega),
    gB 4 (by omega), gB 5 (by omega), gB 6 (by omega), gB 7 (by omega), gB 8 (by omega)⟩

/-- `fibSeqA` and `fibSeqB` are fixed points of `fibSubst` with initial digits $0$ and $1$. -/
theorem fibSeq_fixedPoint :
    fibSubst.evalSeq fibSeqA = fibSeqA ∧ fibSeqA 0 = 0 ∧
      fibSubst.evalSeq fibSeqB = fibSeqB ∧ fibSeqB 0 = 1 := by
  refine ⟨funext fun n ↦ ?_, fibSeq_init.1, funext fun n ↦ ?_, fibSeq_init.2.2.2.2.2.2.1⟩
  · have hp1 := (prefixList_fibSeq n).1; have hp2 := (prefixList_fibSeq (n + 1)).1
    have hn : n < (fibSubstIter (n + 1)).w0.length := by
      have := (fibSubstIter_length_bounds (n + 1)).1; omega
    conv_lhs => rw [← prependWord_prefixList_shift fibSeqA (fibSubstIter n).w0.length]
    rw [hp1, fibSubst.evalSeq_prependWord, (fibSubst_evalWord_fibSubstIter n).1,
      prependWord_apply_of_lt hn]
    exact (eq_getElem_of_prefixList_eq hp2 hn).symm
  · have hp1 := (prefixList_fibSeq n).2; have hp2 := (prefixList_fibSeq (n + 1)).2
    have hn : n < (fibSubstIter (n + 1)).w1.length := by
      have := (fibSubstIter_length_bounds n).2; omega
    conv_lhs => rw [← prependWord_prefixList_shift fibSeqB (fibSubstIter n).w1.length]
    rw [hp1, fibSubst.evalSeq_prependWord, (fibSubst_evalWord_fibSubstIter n).2,
      prependWord_apply_of_lt hn]
    exact (eq_getElem_of_prefixList_eq hp2 hn).symm

/-- Uniqueness of `fibSeqA` and `fibSeqB` as fixed points of `fibSubst` starting with $0$
and $1$. -/
theorem fibSeq_fixedPoint_unique (x : ℕ → Fin 2) (hfix : fibSubst.evalSeq x = x) :
    (x 0 = 0 → x = fibSeqA) ∧ (x 0 = 1 → x = fibSeqB) := by
  refine ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_⟩
  · have hpre : ∀ k, prefixList x (fibSubstIter k).w0.length = (fibSubstIter k).w0 := fun k ↦ by
      induction k with
      | zero =>
        refine List.ext_getElem (by simp [fibSubstIter_zero, binSubst_id_w0]) fun s hs1 _ ↦ ?_
        obtain rfl : s = 0 := by simp [fibSubstIter_zero, binSubst_id_w0] at hs1; omega
        simpa [fibSubstIter_zero, binSubst_id_w0] using hx0
      | succ k ih =>
        have hx_eq : x = prependWord (fibSubstIter (k + 1)).w0
            (fibSubst.evalSeq (shift (fibSubstIter k).w0.length x)) := by
          conv_lhs => rw [← hfix, ← prependWord_prefixList_shift x (fibSubstIter k).w0.length]
          rw [ih, fibSubst.evalSeq_prependWord, (fibSubst_evalWord_fibSubstIter k).1]
        conv_lhs => rw [hx_eq]; exact prefixList_prependWord_length _ _
    funext n; have hn : n < (fibSubstIter (n + 1)).w0.length := by
      have := (fibSubstIter_length_bounds (n + 1)).1; omega
    exact (eq_getElem_of_prefixList_eq (hpre (n + 1)) hn).trans
      (eq_getElem_of_prefixList_eq (prefixList_fibSeq (n + 1)).1 hn).symm
  · have hpre : ∀ k, prefixList x (fibSubstIter k).w1.length = (fibSubstIter k).w1 := fun k ↦ by
      induction k with
      | zero =>
        refine List.ext_getElem (by simp [fibSubstIter_zero, binSubst_id_w1]) fun s hs1 _ ↦ ?_
        obtain rfl : s = 0 := by simp [fibSubstIter_zero, binSubst_id_w1] at hs1; omega
        simpa [fibSubstIter_zero, binSubst_id_w1] using hx1
      | succ k ih =>
        have hx_eq : x = prependWord (fibSubstIter (k + 1)).w1
            (fibSubst.evalSeq (shift (fibSubstIter k).w1.length x)) := by
          conv_lhs => rw [← hfix, ← prependWord_prefixList_shift x (fibSubstIter k).w1.length]
          rw [ih, fibSubst.evalSeq_prependWord, (fibSubst_evalWord_fibSubstIter k).2]
        conv_lhs => rw [hx_eq]; exact prefixList_prependWord_length _ _
    funext n; have hn : n < (fibSubstIter (n + 1)).w1.length := by
      have := (fibSubstIter_length_bounds n).2; omega
    exact (eq_getElem_of_prefixList_eq (hpre (n + 1)) hn).trans
      (eq_getElem_of_prefixList_eq (prefixList_fibSeq (n + 1)).2 hn).symm

/-- Palindromic shift coincidence `shift 2 fibSeqA = shift 2 fibSeqB`. -/
theorem shift_two_fibSeqA_eq : shift 2 fibSeqA = shift 2 fibSeqB := by
  have hpal : ∀ k, ∃ p : List (Fin 2), (fibSubstIter k).w0 ++ (fibSubstIter k).w1 = [0, 1] ++ p ∧
      (fibSubstIter k).w1 ++ (fibSubstIter k).w0 = [1, 0] ++ p := fun k ↦ by
    induction k with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ k ih =>
      obtain ⟨p, hp0, hp1⟩ := ih; obtain ⟨hw1, hw0⟩ := fibSubstIter_words_succ k
      refine ⟨p ++ (fibSubstIter k).w0 ++ (fibSubstIter (k + 1)).w1, ?_, ?_⟩
      · calc (fibSubstIter (k + 1)).w0 ++ (fibSubstIter (k + 1)).w1
            = ((fibSubstIter k).w0 ++ (fibSubstIter k).w1) ++
                ((fibSubstIter k).w0 ++ (fibSubstIter (k + 1)).w1) := by
              have hL : (fibSubstIter (k + 1)).w0 =
                  (fibSubstIter k).w0 ++ ((fibSubstIter k).w1 ++ (fibSubstIter k).w0) := by
                rw [hw0, hw1]
              conv_lhs => rw [hL]
              simp only [List.append_assoc]
          _ = [0, 1] ++ (p ++ (fibSubstIter k).w0 ++ (fibSubstIter (k + 1)).w1) := by
              rw [hp0]; simp [List.append_assoc]
      · calc (fibSubstIter (k + 1)).w1 ++ (fibSubstIter (k + 1)).w0
            = ((fibSubstIter k).w1 ++ (fibSubstIter k).w0) ++
                ((fibSubstIter k).w0 ++ (fibSubstIter (k + 1)).w1) := by
              conv_lhs => rw [hw1, hw0]
          _ = [1, 0] ++ (p ++ (fibSubstIter k).w0 ++ (fibSubstIter (k + 1)).w1) := by
              rw [hp1]; simp [List.append_assoc]
  funext r; obtain ⟨p, hp0, hp1⟩ := hpal (r + 1)
  obtain ⟨hw1_2, hw0_2⟩ := fibSubstIter_words_succ (r + 1)
  have hlen : 2 + r < ((fibSubstIter (r + 1)).w1 ++ (fibSubstIter (r + 1)).w0).length := by
    have hb := (fibSubstIter_length_bounds r).2; have hb1 := (fibSubstIter_length_bounds (r + 1)).1
    rw [List.length_append]; omega
  have hp_len : r < p.length := by
    have hl := congrArg List.length hp1
    simp only [List.length_append, List.length_cons, List.length_nil] at hl hlen; omega
  have ha : fibSeqA (2 + r) = p[r] := by
    have hlt : 2 + r < (fibSubstIter (r + 2)).w0.length := by
      have hl : (fibSubstIter (r + 2)).w0.length =
          (fibSubstIter (r + 1)).w0.length +
            ((fibSubstIter (r + 1)).w1 ++ (fibSubstIter (r + 1)).w0).length := by
        rw [hw0_2, hw1_2, List.length_append]
      omega
    have hA_eq : prefixList fibSeqA (fibSubstIter (r + 2)).w0.length =
        [0, 1] ++ p ++ (fibSubstIter (r + 1)).w0 := by
      rw [(prefixList_fibSeq (r + 2)).1, hw0_2, hw1_2, ← List.append_assoc, hp0]
    have hlenA : 2 + r < ([0, 1] ++ p ++ (fibSubstIter (r + 1)).w0).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hpreA : 2 + r < ([0, 1] ++ p).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [eq_getElem_of_prefixList_eq hA_eq hlenA, List.getElem_append_left hpreA,
      List.getElem_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
  have hb : fibSeqB (2 + r) = p[r] := by
    have hB_eq : prefixList fibSeqB (fibSubstIter (r + 2)).w1.length = [1, 0] ++ p := by
      rw [(prefixList_fibSeq (r + 2)).2, hw1_2, hp1]
    have hlenB : 2 + r < ([1, 0] ++ p).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [eq_getElem_of_prefixList_eq hB_eq hlenB, List.getElem_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
  simp only [shift_apply, ha, hb]

private def lexLeAt (k : ℕ) (x y : ℕ → Fin 2) : Prop :=
  ∀ j < k, (∀ i < j, x i = y i) → x j ≤ y j

private theorem toLex_le_iff_forall_lexLeAt {x y : ℕ → Fin 2} :
    toLex x ≤ toLex y ↔ ∀ k, lexLeAt k x y := by
  refine ⟨fun h k _ _ hpre ↦ Pi.apply_le_of_toLex h hpre, fun h ↦ ?_⟩
  by_contra hnot; rcases lt_of_not_ge hnot with ⟨j, hpre, hlt⟩
  exact hlt.not_ge (h (j + 1) j (Nat.lt_succ_self j) fun i hi ↦ (hpre i hi).symm)

private theorem lexLeAt_prependWord (w : List (Fin 2)) {k : ℕ} {x y : ℕ → Fin 2}
    (h : lexLeAt k x y) : lexLeAt (w.length + k) (prependWord w x) (prependWord w y) := by
  intro j hj hpre; rcases lt_or_ge j w.length with hjw | hjw
  · rw [prependWord_apply_of_lt hjw, prependWord_apply_of_lt hjw]
  · rw [prependWord_apply_of_le hjw, prependWord_apply_of_le hjw]
    refine h (j - w.length) (by omega) fun i hi ↦ ?_
    have hiw := hpre (w.length + i) (by omega)
    rwa [prependWord_apply_of_le (by omega), prependWord_apply_of_le (by omega),
      Nat.add_sub_cancel_left] at hiw

private theorem lexLeAt_evalSeq_fibSubst {k : ℕ} {u v : ℕ → Fin 2} (h : lexLeAt k u v) :
    lexLeAt (2 * k) (fibSubst.evalSeq u) (fibSubst.evalSeq v) := by
  induction k generalizing u v with
  | zero => intro _ hj; omega
  | succ k ih =>
    by_cases h0 : u 0 = v 0
    · have hsh : lexLeAt k (shift 1 u) (shift 1 v) := fun s hs hpre ↦ by
        rw [shift_apply, shift_apply, Nat.add_comm 1 s]
        exact h (s + 1) (by omega) fun r hr ↦ by
          rcases r with _ | r
          · exact h0
          · simpa [shift_apply, Nat.add_comm] using hpre r (by omega)
      have hu := fibSubst_evalSeq_split u; have hv := fibSubst_evalSeq_split v
      rw [hu, hv, ← h0]
      have hlen : 2 ≤ (fibSubst.word (u 0)).length := by
        rcases fin2_eq_zero_or_one (u 0) with h' | h' <;> simp [h', fibSubst_w0, fibSubst_w1]
      exact fun j hj hpre ↦ lexLeAt_prependWord (fibSubst.word (u 0)) (ih hsh) j (by omega) hpre
    · have hle0 := h 0 (by omega) (fun _ hi ↦ (Nat.not_lt_zero _ hi).elim)
      have huv : u 0 = 0 ∧ v 0 = 1 := by
        rcases fin2_eq_zero_or_one (u 0) with hu0 | hu1 <;>
          rcases fin2_eq_zero_or_one (v 0) with hv0 | hv1
        · exact absurd (hu0.trans hv0.symm) h0
        · exact ⟨hu0, hv1⟩
        · rw [hu1, hv0] at hle0; exact absurd hle0 (by decide)
        · exact absurd (hu1.trans hv1.symm) h0
      exact fun j hj hpre ↦
        Pi.apply_le_of_toLex (toLex_lt_of_zero_one (by simp [huv.1]) (by simp [huv.2])).le hpre

private theorem exists_shift_evalSeq_fibSubst (x : ℕ → Fin 2) (n : ℕ) :
    ∃ s, shift n (fibSubst.evalSeq x) = fibSubst.evalSeq (shift s x) ∨
      shift n (fibSubst.evalSeq x) = prependWord [1, 0] (fibSubst.evalSeq (shift s x)) ∨
      shift n (fibSubst.evalSeq x) = prependWord [0] (fibSubst.evalSeq (shift s x)) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have hexp := fibSubst_evalSeq_split x
    rcases fin2_eq_zero_or_one (x 0) with hx0 | hx1
    · rcases n with _ | _ | _ | m
      · exact ⟨0, .inl (by simp)⟩
      · exact ⟨1, .inr (.inl (by rw [hexp, hx0, BinSubst.word_zero]; exact
          shift_prependWord_of_lt (w := [0, 1, 0]) (k := 1) (by simp) _))⟩
      · exact ⟨1, .inr (.inr (by rw [hexp, hx0, BinSubst.word_zero]; exact
          shift_prependWord_of_lt (w := [0, 1, 0]) (k := 2) (by simp) _))⟩
      · have hsh : shift (m + 3) (fibSubst.evalSeq x) = shift m (fibSubst.evalSeq (shift 1 x)) := by
          rw [hexp, hx0, BinSubst.word_zero, Nat.add_comm m 3, shift_add]
          change shift m (shift 3 (prependWord [0, 1, 0] (fibSubst.evalSeq (shift 1 x)))) = _
          rw [show (3 : ℕ) = ([0, 1, 0] : List (Fin 2)).length from rfl,
            shift_length_prependWord]
        obtain ⟨s, hs⟩ := ih m (by omega) (shift 1 x)
        refine ⟨1 + s, ?_⟩; simpa only [hsh, shift_add] using hs
    · rcases n with _ | _ | m
      · exact ⟨0, .inl (by simp)⟩
      · exact ⟨1, .inr (.inr (by rw [hexp, hx1, BinSubst.word_one]; exact
          shift_prependWord_of_lt (w := [1, 0]) (k := 1) (by simp) _))⟩
      · have hsh : shift (m + 2) (fibSubst.evalSeq x) = shift m (fibSubst.evalSeq (shift 1 x)) := by
          rw [hexp, hx1, BinSubst.word_one, Nat.add_comm m 2, shift_add]
          change shift m (shift ([1, 0] : List (Fin 2)).length
            (prependWord [1, 0] (fibSubst.evalSeq (shift 1 x)))) = _
          rw [shift_length_prependWord]
        obtain ⟨s, hs⟩ := ih m (by omega) (shift 1 x)
        refine ⟨1 + s, ?_⟩; simpa only [hsh, shift_add] using hs

/-- The Fibonacci fixed-point pair `(fibSeqA, fibSeqB)` belongs to `admissiblePairs`. -/
theorem fibSeq_mem_admissiblePairs : (fibSeqA, fibSeqB) ∈ admissiblePairs := by
  obtain ⟨hfixA, ha0, hfixB, hb0⟩ := fibSeq_fixedPoint
  set mSeq := shift 1 fibSeqB; set MSeq := shift 1 fibSeqA
  have ha_exp : fibSeqA = prependWord [0, 1, 0] (fibSubst.evalSeq MSeq) := by
    conv_lhs =>
      rw [← hfixA, fibSubst_evalSeq_split fibSeqA, ha0, BinSubst.word_zero, fibSubst_w0]
  have hb_exp : fibSeqB = prependWord [1, 0] (fibSubst.evalSeq mSeq) := by
    conv_lhs =>
      rw [← hfixB, fibSubst_evalSeq_split fibSeqB, hb0, BinSubst.word_one, fibSubst_w1]
  have hm_exp : mSeq = prependWord [0] (fibSubst.evalSeq mSeq) := by
    dsimp [mSeq]
    conv_lhs => rw [hb_exp]
    exact (shift_prependWord_of_lt (w := [1, 0]) (k := 1) (by simp) _).trans rfl
  have hM_exp : MSeq = prependWord [1, 0] (fibSubst.evalSeq MSeq) := by
    dsimp [MSeq]
    conv_lhs => rw [ha_exp]
    exact (shift_prependWord_of_lt (w := [0, 1, 0]) (k := 1) (by simp) _).trans rfl
  have ha_M : fibSeqA = prependWord [0] MSeq := by rw [hM_exp, ← prependWord_append]; exact ha_exp
  have hm0 : mSeq 0 = 0 := fibSeq_init.2.2.2.2.2.2.2.1
  have hm1 : mSeq 1 = 0 := fibSeq_init.2.2.2.2.2.2.2.2.1
  have hM0 : MSeq 0 = 1 := fibSeq_init.2.1
  have hm_lt_eval : ∀ y, toLex mSeq < toLex (fibSubst.evalSeq y) := fun y ↦ by
    rcases fin2_eq_zero_or_one (y 0) with hy0 | hy1
    · refine toLex_lt_of_prefix_eq (k := 1) (fun s hs ↦ ?_) ?_
      · obtain rfl : s = 0 := by omega
        simp [hm0, hy0]
      · have hy_exp :
            fibSubst.evalSeq y = prependWord [0, 1, 0] (fibSubst.evalSeq (shift 1 y)) := by
          rw [fibSubst_evalSeq_split y, hy0, BinSubst.word_zero]; rfl
        rw [hm1, hy_exp, prependWord_apply_of_lt (by simp)]; decide
    · exact toLex_lt_of_zero_one hm0 (by simp [hy1])
  have hind : ∀ k ≥ 1, ∀ x : ℕ → Fin 2, (x = fibSeqA ∨ x = fibSeqB) → ∀ n : ℕ,
      lexLeAt k mSeq (shift n x) ∧ lexLeAt k (shift n x) MSeq ∧
        (lexLeAt k (shift n x) fibSeqA ∨ lexLeAt k fibSeqB (shift n x)) := by
    intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero =>
      intro x _ n
      have h1 : ∀ u v : ℕ → Fin 2, u 0 ≤ v 0 → lexLeAt 1 u v := fun u v huv j hj _ ↦ by
        obtain rfl : j = 0 := by omega
        exact huv
      refine ⟨h1 _ _ (by rw [hm0]; exact Fin.zero_le _),
        h1 _ _ (by rw [hM0]; exact Fin.le_last _), ?_⟩
      rcases fin2_eq_zero_or_one (shift n x 0) with h0 | h1'
      · exact .inl (h1 _ _ (by rw [h0, ha0]))
      · exact .inr (h1 _ _ (by rw [hb0, h1']))
    | succ d ih =>
      set k' := 1 + d; have ih' := ih (by omega : 1 ≤ k')
      have heval_le_M : ∀ x, (x = fibSeqA ∨ x = fibSeqB) → ∀ s,
          lexLeAt (k' + 1) (fibSubst.evalSeq (shift s x)) MSeq := fun x hx s ↦ by
        rcases fin2_eq_zero_or_one (shift s x 0) with hs0 | hs1
        · exact toLex_le_iff_forall_lexLeAt.mp
            (toLex_lt_of_zero_one (by simpa [shift_apply] using hs0) hM0).le (k' + 1)
        · have hy_exp : fibSubst.evalSeq (shift s x) =
              prependWord [1, 0] (fibSubst.evalSeq (shift (s + 1) x)) := by
            rw [fibSubst_evalSeq_split (shift s x), hs1, BinSubst.word_one, fibSubst_w1,
              ← shift_add]
          rw [hy_exp, hM_exp]
          exact fun j hj hp ↦ lexLeAt_prependWord [1, 0]
            (lexLeAt_evalSeq_fibSubst (ih' x hx (s + 1)).2.1) j (by simp; omega) hp
      intro x hx n
      have hfix_x : fibSubst.evalSeq x = x := by rcases hx with rfl | rfl <;> assumption
      obtain ⟨s, hform⟩ := exists_shift_evalSeq_fibSubst x n; rw [hfix_x] at hform
      obtain ⟨ih_m, ih_M, ih_AB⟩ := ih' x hx s
      rcases hform with hw1 | hw2 | hw3
      · refine ⟨?_, ?_, ?_⟩
        · rw [hw1]; exact toLex_le_iff_forall_lexLeAt.mp (hm_lt_eval _).le _
        · rw [hw1]; exact heval_le_M x hx s
        · rw [hw1]; rcases ih_AB with hA | hB
          · left; rw [← hfixA]; exact fun j hj hp ↦ lexLeAt_evalSeq_fibSubst hA j (by omega) hp
          · right; rw [← hfixB]; exact fun j hj hp ↦ lexLeAt_evalSeq_fibSubst hB j (by omega) hp
      · refine ⟨?_, ?_, ?_⟩
        · rw [hw2]; exact toLex_le_iff_forall_lexLeAt.mp
            (toLex_lt_of_zero_one hm0 (by rw [prependWord_apply_of_lt (by simp)]; rfl)).le _
        · rw [hw2, hM_exp]; exact fun j hj hp ↦
            lexLeAt_prependWord [1, 0] (lexLeAt_evalSeq_fibSubst ih_M) j (by simp; omega) hp
        · right; rw [hw2, hb_exp]; exact fun j hj hp ↦
            lexLeAt_prependWord [1, 0] (lexLeAt_evalSeq_fibSubst ih_m) j (by simp; omega) hp
      · refine ⟨?_, ?_, ?_⟩
        · rw [hw3, hm_exp]; exact fun j hj hp ↦
            lexLeAt_prependWord [0] (lexLeAt_evalSeq_fibSubst ih_m) j (by simp; omega) hp
        · rw [hw3]; exact toLex_le_iff_forall_lexLeAt.mp
            (toLex_lt_of_zero_one (by rw [prependWord_apply_of_lt (by simp)]; rfl) hM0).le _
        · left; rw [hw3, ha_M]
          exact fun j hj hp ↦ lexLeAt_prependWord [0]
            (fun j' hj' hp' ↦ heval_le_M x hx s j' (by omega) hp') j (by simp; omega) hp
  have hmem : ∀ x, (x = fibSeqA ∨ x = fibSeqB) → x ∈ holeShift fibSeqA fibSeqB := fun x hx ↦ by
    rw [mem_holeShift_iff_of_zero_one ha0 hb0]
    refine ⟨fun n hn0 ↦ toLex_le_iff_forall_lexLeAt.mpr fun k ↦ ?_,
      fun n hn1 ↦ toLex_le_iff_forall_lexLeAt.mpr fun k ↦ ?_⟩
    · rcases eq_or_ne k 0 with rfl | hk0
      · intro _ hj; omega
      · rcases (hind k (by omega) x hx n).2.2 with hA | hB
        · exact hA
        · have hle := hB 0 (by omega) fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
          rw [hb0, shift_apply, add_zero, hn0] at hle; exact absurd hle (by decide)
    · rcases eq_or_ne k 0 with rfl | hk0
      · intro _ hj; omega
      · rcases (hind k (by omega) x hx n).2.2 with hA | hB
        · have hle := hA 0 (by omega) fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
          rw [ha0, shift_apply, add_zero, hn1] at hle; exact absurd hle (by decide)
        · exact hB
  exact ⟨ha0, hb0, hmem _ (.inl rfl), hmem _ (.inr rfl)⟩


end Papers.arxiv_2509_04227
