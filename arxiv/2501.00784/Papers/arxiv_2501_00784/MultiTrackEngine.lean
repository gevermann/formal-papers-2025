module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00784.GeneralPaperfoldingRuns

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Digits

/-!
# Section 7 Multi-Track Automaton Engine (`HasMultiTrackDFA`)

This module provides the shared multi-track finite-automaton infrastructure for the Section 7
(`cloitre.tex:599-605`) universal automata over all finite `{-1, 1}` unfolding instruction lists
in Jeffrey Shallit, *Cloitre's Self-Generating Sequence* (`arXiv:2501.00784v1`), under standard
Lean axioms:

1. **Finite-prefix extension (`ofFoldBits`) and sequence congruence**:
   extends a finite bit list `fBits : List Bool` to a `{-1, 1}` unfolding sequence and certifies
   that every Table 1 analogue (`genQ` through `genWSeq`) on `n` (with `4 * n + 16 < 2 ^ k`)
   depends only on the length-`k` unfolding prefix.
2. **Multi-track zipping (`zipMulti`) and first-order regular closure (`HasMultiTrackDFA`)**:
   simultaneous least-significant-digit-first word encoding over `Bool × (Fin m → Fin 2)`, closure
   under Boolean connectives, coordinate reindexing, bounded `< 2 ^ fBits.length` quantifiers,
   linear arithmetic (`linCombo3`, `le`), unfolding-bit predicates (`foldBit_eq_one`), `genQ`, and
   the `7`-state shift DFA `dfaQShift3Succ` for `genEps`.
3. **Universal DFAO and synchronized DFA extraction**:
   extracts a single finite `TauCeti.DFAO (Bool × Fin 2) (Fin N) α` from finite-range predicates
   (`hasMultiTrackDFA_to_dfao`) and a single finite `DFA (Bool × Fin 2 × Fin 2) (Fin N)` from
   `2`-track graph predicates (`hasMultiTrackDFA_to_paired_dfa`).

## Main declarations

- `Papers.arxiv_2501_00784.ofFoldBits`, `ofFoldBits_mem`, `zipMulti`, `HasMultiTrackDFA`.
- `Papers.arxiv_2501_00784.HasMultiTrackDFA.linCombo3`, `HasMultiTrackDFA.le`,
  `HasMultiTrackDFA.exists_lt`, `HasMultiTrackDFA.forall_lt`,
  `Papers.arxiv_2501_00784.hasMultiTrackDFA_foldBit_eq_one`,
  `Papers.arxiv_2501_00784.hasMultiTrackDFA_genQ_eq_one`,
  `Papers.arxiv_2501_00784.hasMultiTrackDFA_genEps_eq_one`.
- `Papers.arxiv_2501_00784.hasMultiTrackDFA_to_dfao`,
  `Papers.arxiv_2501_00784.hasMultiTrackDFA_to_paired_dfa`.

## Source correspondence

- Supports the Section 7 universal multi-track automaton existence theorem (`cloitre.tex`,
  lines 594–605) in `UniversalAutomata.lean`.

## Formalization Notes

None in this multi-track verification engine.
-/

public section

namespace Papers.arxiv_2501_00784

/-! ### 1. Finite Folding Extension `ofFoldBits` and Prefix Agreement -/

/-- Extends a finite Boolean unfolding word `fBits : List Bool` to a `{-1, 1}` sequence `ℕ → ℤ`,
mapping `true ↦ 1`, `false ↦ -1`, and padding indices `j ≥ fBits.length` with `1`. -/
def ofFoldBits (fBits : List Bool) (j : ℕ) : ℤ :=
  if h : j < fBits.length then (if fBits[j] then 1 else -1) else 1

/-- Definitional unfolding of `ofFoldBits`. -/
theorem ofFoldBits_def (fBits : List Bool) (j : ℕ) :
    ofFoldBits fBits j = if h : j < fBits.length then (if fBits[j] then 1 else -1) else 1 := (rfl)

/-- Every value of `ofFoldBits fBits` lies in `{-1, 1}`. -/
theorem ofFoldBits_mem (fBits : List Bool) (j : ℕ) :
    ofFoldBits fBits j = 1 ∨ ofFoldBits fBits j = -1 := by
  rw [ofFoldBits_def]
  split_ifs <;> simp

/-- Characterization `ofFoldBits fBits j = 1`. -/
theorem ofFoldBits_eq_one_iff (fBits : List Bool) (j : ℕ) :
    ofFoldBits fBits j = 1 ↔ (if h : j < fBits.length then fBits[j] else true) = true := by
  rw [ofFoldBits_def]
  split_ifs with h hb <;> simp_all

/-- Dropping `1` symbol from `fBits` shifts `ofFoldBits` by `1`. -/
theorem ofFoldBits_cons (b : Bool) (bs : List Bool) (j : ℕ) :
    ofFoldBits (b :: bs) (j + 1) = ofFoldBits bs j := by
  simp [ofFoldBits_def]

/-- For a finite `{-1, 1}` word `f : List ℤ`, `ofFoldBits (f.map fun x ↦ decide (x = 1))` agrees
with `f` on all valid indices `j < f.length`. -/
theorem ofFoldBits_map_eq {f : List ℤ} (hf : ∀ x ∈ f, x = 1 ∨ x = -1)
    {j : ℕ} (hj : j < f.length) :
    ofFoldBits (f.map fun x ↦ decide (x = 1)) j = f[j] := by
  have hj' : j < (f.map fun x ↦ decide (x = 1)).length := by simpa using hj
  simp only [ofFoldBits_def, hj', ↓reduceDIte, List.getElem_map]
  rcases hf f[j] (List.getElem_mem hj) with h | h <;> simp [h]

/-- For `f : ℕ → ℤ`, `ofFoldBits (List.ofFn fun j : Fin k ↦ decide (f j = 1))` agrees with `f`
on `j < k` whenever `∀ i, f i = 1 ∨ f i = -1`. -/
theorem ofFoldBits_ofFn_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (k : ℕ)
    {j : ℕ} (hj : j < k) :
    ofFoldBits (List.ofFn fun i : Fin k ↦ decide (f i = 1)) j = f j := by
  have hj' : j < (List.ofFn fun i : Fin k ↦ decide (f i = 1)).length := by simpa using hj
  simp only [ofFoldBits_def, hj', ↓reduceDIte, List.getElem_ofFn]
  rcases hf j with h | h <;> simp [h]

private lemma factorization_two_lt_of_lt {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k) :
    i.factorization 2 < k := by
  have hle : 2 ^ (i.factorization 2) ≤ i := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd i 2)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hle hi2)

/-- `infPaperfolding` at `1 ≤ i < 2 ^ k` depends only on `f 0, ..., f (k - 1)`. -/
theorem infPaperfolding_congr_lt {f g : ℕ → ℤ} {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    infPaperfolding f i = infPaperfolding g i := by
  have hv := factorization_two_lt_of_lt hi1 hi2
  have hi0 : i ≠ 0 := by omega
  rw [infPaperfolding_def, infPaperfolding_def]
  simp only [hi0, ↓reduceIte, hfg _ hv]

/-- `genQ` at `i < 2 ^ k` depends only on `f 0, ..., f (k - 1)`. -/
theorem genQ_congr_lt {f g : ℕ → ℤ} {k i : ℕ} (hi : i < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genQ f i = genQ g i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · simp only [genQ_def, hi0, ↓reduceIte,
      infPaperfolding_congr_lt (Nat.pos_of_ne_zero hi0) hi hfg]

/-- `genD` at `i < 2 ^ k` depends only on `f 0, ..., f (k - 1)`. -/
theorem genD_congr_lt {f g : ℕ → ℤ} {k i : ℕ} (hi : i < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genD f i = genD g i := by
  rcases lt_trichotomy i 1 with h0 | rfl | h2
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp h0
    simp
  · simp
  · rw [genD_eq_sub f h2, genD_eq_sub g h2,
      genQ_congr_lt hi hfg, genQ_congr_lt (by omega) hfg]

/-- `genDPrime` at `i < 2 ^ k` depends only on `f 0, ..., f (k - 1)`. -/
theorem genDPrime_congr_lt {f g : ℕ → ℤ} {k i : ℕ} (hi : i < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genDPrime f i = genDPrime g i := by
  rw [genDPrime_def, genDPrime_def, genD_congr_lt hi hfg]

/-- `genEps` at `q` depends only on `f 0, ..., f (k - 1)` when `4 * (q + 1) < 2 ^ k`. -/
theorem genEps_congr_lt {f g : ℕ → ℤ} {k q : ℕ} (hq : 4 * (q + 1) < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genEps f q = genEps g q := by
  rw [genEps_def, genEps_def,
    genDPrime_congr_lt hq hfg, genDPrime_congr_lt (by omega) hfg]

private lemma prefix_window_k_ge_four {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k) : 4 < k := by
  by_contra hk
  have hk4 : k ≤ 4 := by omega
  have hpow : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hk4
  omega

/-- `genEPrime` at `n` depends only on `f 0, ..., f (k - 1)` when `4 * n + 16 < 2 ^ k`. -/
theorem genEPrime_congr_lt {f g : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genEPrime f n = genEPrime g n := by
  have hk4 : 4 < k := prefix_window_k_ge_four hn
  have h01 : f 0 = g 0 ∧ f 1 = g 1 := ⟨hfg 0 (by omega), hfg 1 (by omega)⟩
  by_cases hfeq : f 0 = f 1
  · have hgeq : g 0 = g 1 := by rw [← h01.1, ← h01.2, hfeq]
    rcases lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
      simp
    · rw [genEPrime_one_of_eq hf hfeq, genEPrime_one_of_eq hg hgeq]
    · set q := (n - 2) / 3
      have hdiv := Nat.div_add_mod (n - 2) 3
      have hmod : (n - 2) % 3 = 0 ∨ (n - 2) % 3 = 1 ∨ (n - 2) % 3 = 2 := by omega
      have hqn : 3 * q ≤ n := by omega
      rcases hmod with hm | hm | hm
      · have hn_eq : n = 3 * q + 2 := by omega
        rw [hn_eq, genEPrime_three_mul_add_two_of_eq hf hfeq,
          genEPrime_three_mul_add_two_of_eq hg hgeq]
      · have hn_eq : n = 3 * q + 3 := by omega
        rw [hn_eq, genEPrime_three_mul_add_three_of_eq hf hfeq,
          genEPrime_three_mul_add_three_of_eq hg hgeq, genEps_congr_lt (by omega) hfg]
      · have hn_eq : n = 3 * q + 4 := by omega
        rw [hn_eq, genEPrime_three_mul_add_four_of_eq hf hfeq,
          genEPrime_three_mul_add_four_of_eq hg hgeq, genEps_congr_lt (by omega) hfg]
  · have hgne : g 0 ≠ g 1 := by rw [← h01.1, ← h01.2]; exact hfeq
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · set q := (n - 1) / 3
      have hdiv := Nat.div_add_mod (n - 1) 3
      have hmod : (n - 1) % 3 = 0 ∨ (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
      have hqn : 3 * q ≤ n := by omega
      rcases hmod with hm | hm | hm
      · have hn_eq : n = 3 * q + 1 := by omega
        rw [hn_eq, genEPrime_three_mul_add_one_of_ne hf hfeq,
          genEPrime_three_mul_add_one_of_ne hg hgne]
      · have hn_eq : n = 3 * q + 2 := by omega
        rw [hn_eq, genEPrime_three_mul_add_two_of_ne hf hfeq,
          genEPrime_three_mul_add_two_of_ne hg hgne, genEps_congr_lt (by omega) hfg]
      · have hn_eq : n = 3 * q + 3 := by omega
        rw [hn_eq, genEPrime_three_mul_add_three_of_ne hf hfeq,
          genEPrime_three_mul_add_three_of_ne hg hgne, genEps_congr_lt (by omega) hfg]

/-- `genSPrime` at `n` depends only on `f 0, ..., f (k - 1)` when `4 * n + 16 < 2 ^ k`. -/
theorem genSPrime_congr_lt {f g : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genSPrime f n = genSPrime g n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [genSPrime_succ, genSPrime_succ, genEPrime_congr_lt hf hg (by omega) hfg]

/-- `genBSeq` at `n` depends only on `f 0, ..., f (k - 1)` when `4 * n + 16 < 2 ^ k`. -/
theorem genBSeq_congr_lt {f g : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genBSeq f n = genBSeq g n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [genBSeq_succ, genBSeq_succ, genEPrime_congr_lt hf hg hn hfg,
      genEPrime_congr_lt hf hg (by omega) hfg]

/-- `genGSeq` at `n` depends only on `f 0, ..., f (k - 1)` when `4 * n + 16 < 2 ^ k`. -/
theorem genGSeq_congr_lt {f g : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genGSeq f n = genGSeq g n := by
  simp only [genGSeq_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hi, hb⟩
    exact ⟨hi, by rw [← genBSeq_congr_lt hf hg (by omega) hfg, hb]⟩
  · rintro ⟨hi, hb⟩
    exact ⟨hi, by rw [genBSeq_congr_lt hf hg (by omega) hfg, hb]⟩

/-- `genHSeq` at `n` depends only on `f 0, ..., f (k - 1)` when `4 * n + 16 < 2 ^ k`. -/
theorem genHSeq_congr_lt {f g : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genHSeq f n = genHSeq g n := by
  rw [genHSeq_def, genHSeq_def, genGSeq_congr_lt hf hg hn hfg]

/-- For every `f : ℕ → {-1, 1}` and `n : ℕ`, `n ≤ genEPrime f n`. -/
theorem self_le_genEPrime {f : ℕ → ℤ} (_hf : ∀ i, f i = 1 ∨ f i = -1) (n : ℕ) :
    n ≤ genEPrime f n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hlt : genEPrime f m < genEPrime f (m + 1) := by
      rw [genEPrime_def, genEPrime_def]
      exact InfiniteWord.runEnd_strictMono (genDPrime f) (Nat.lt_add_one m)
    omega

/-- For every `f : ℕ → {-1, 1}` and `n : ℕ`, `genWSeq f n ≤ n`. -/
theorem genWSeq_le_self {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (n : ℕ) :
    genWSeq f n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [genWSeq_eq_sInf f (Nat.pos_of_ne_zero hn0)]
    exact Nat.sInf_le ⟨Nat.pos_of_ne_zero hn0, self_le_genEPrime hf n⟩

/-- For every `f : ℕ → {-1, 1}` and `1 ≤ n`, `n ≤ genEPrime f (genWSeq f n)`. -/
theorem le_genEPrime_genWSeq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    {n : ℕ} (hn : 1 ≤ n) :
    n ≤ genEPrime f (genWSeq f n) := by
  rw [genWSeq_eq_sInf f hn]
  have hmem : n ∈ {t : ℕ | 1 ≤ t ∧ n ≤ genEPrime f t} := ⟨hn, self_le_genEPrime hf n⟩
  exact (Nat.sInf_mem ⟨n, hmem⟩).2

/-- `genWSeq` at `n` depends only on `f 0, ..., f (k - 1)` when `4 * n + 16 < 2 ^ k`. -/
theorem genWSeq_congr_lt {f g : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genWSeq f n = genWSeq g n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hwg_le : genWSeq g n ≤ genWSeq f n := by
      rw [genWSeq_eq_sInf g hn1]
      refine Nat.sInf_le ⟨genWSeq_pos f hn1, ?_⟩
      have hwf := genWSeq_le_self hf n
      rw [← genEPrime_congr_lt hf hg (by omega) hfg]
      exact le_genEPrime_genWSeq hf hn1
    have hwf_le : genWSeq f n ≤ genWSeq g n := by
      rw [genWSeq_eq_sInf f hn1]
      refine Nat.sInf_le ⟨genWSeq_pos g hn1, ?_⟩
      have hwg := genWSeq_le_self hg n
      rw [genEPrime_congr_lt hf hg (by omega) hfg]
      exact le_genEPrime_genWSeq hg hn1
    omega

/-- `genESeq` at `n` depends only on `f 0, ..., f (k - 1)` when `4 * n + 16 < 2 ^ k`. -/
theorem genESeq_congr_lt {f g : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genESeq f n = genESeq g n := by
  cases n with
  | zero => simp
  | succ m' =>
    have hk4 : 4 < k := prefix_window_k_ge_four hn
    have h0 : f 0 = g 0 := hfg 0 (by omega)
    have h1 : f 1 = g 1 := hfg 1 (by omega)
    have h2 : f 2 = g 2 := hfg 2 (by omega)
    rw [genESeq_eq_block hf (by omega), genESeq_eq_block hg (by omega), h0, h1, h2]
    by_cases hcond : g 0 = g 2 ∧ m' + 1 = 1
    · simp only [hcond, and_self, ↓reduceIte]
    · simp only [hcond, ↓reduceIte]
      set c0 : ℕ := if g 0 = g 2 then 1 else 0
      set m : ℕ := m' + 1 - 1 - c0
      set r : ℕ := m / 3
      have hr3 : 3 * r ≤ m' := by omega
      have heu : genEps f (2 * r) = genEps g (2 * r) :=
        genEps_congr_lt (by omega) hfg
      have hev : genEps f (2 * r + 1) = genEps g (2 * r + 1) :=
        genEps_congr_lt (by omega) hfg
      rw [heu, hev]

/-- `genSSeq` at `n` depends only on `f 0, ..., f (k - 1)` when `4 * n + 16 < 2 ^ k`. -/
theorem genSSeq_congr_lt {f g : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genSSeq f n = genSSeq g n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [genSSeq_succ, genSSeq_succ, genESeq_congr_lt hf hg (by omega) hfg]

/-- `genRSeq` at `n` depends only on `f 0, ..., f (k - 1)` when `4 * n + 16 < 2 ^ k`. -/
theorem genRSeq_congr_lt {f g : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genRSeq f n = genRSeq g n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [genRSeq_succ, genRSeq_succ, genESeq_congr_lt hf hg hn hfg,
      genESeq_congr_lt hf hg (by omega) hfg]

/-- `genSigmaSeq` at `n` depends only on `f 0, ..., f (k - 1)` when `4 * n + 16 < 2 ^ k`. -/
theorem genSigmaSeq_congr_lt {f g : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hg : ∀ i, g i = 1 ∨ g i = -1) {k n : ℕ} (hn : 4 * n + 16 < 2 ^ k)
    (hfg : ∀ j < k, f j = g j) :
    genSigmaSeq f n = genSigmaSeq g n := by
  have hk4 : 4 < k := prefix_window_k_ge_four hn
  have h01 : f 0 = g 0 ∧ f 1 = g 1 := ⟨hfg 0 (by omega), hfg 1 (by omega)⟩
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · by_cases hfeq : f 0 = f 1
    · have hgeq : g 0 = g 1 := by rw [← h01.1, ← h01.2, hfeq]
      rw [genSigmaSeq_even_of_eq f hf hfeq t, genSigmaSeq_even_of_eq g hg hgeq t,
        genRSeq_congr_lt hf hg hn hfg]
    · have hgne : g 0 ≠ g 1 := by rw [← h01.1, ← h01.2]; exact hfeq
      rw [genSigmaSeq_even_of_ne f hf hfeq t, genSigmaSeq_even_of_ne g hg hgne t,
        genRSeq_congr_lt hf hg hn hfg]
  · by_cases hfeq : f 0 = f 1
    · have hgeq : g 0 = g 1 := by rw [← h01.1, ← h01.2, hfeq]
      rw [genSigmaSeq_odd_of_eq f hf hfeq t, genSigmaSeq_odd_of_eq g hg hgeq t,
        genRSeq_congr_lt hf hg hn hfg]
    · have hgne : g 0 ≠ g 1 := by rw [← h01.1, ← h01.2]; exact hfeq
      rw [genSigmaSeq_odd_of_ne f hf hfeq t, genSigmaSeq_odd_of_ne g hg hgne t,
        genRSeq_congr_lt hf hg hn hfg]

/-! ### 2. Multi-Track Encoding `zipMulti` and `HasMultiTrackDFA` -/

/-- Zips a finite unfolding word `fBits : List Bool` with the least-significant-digit-first
length-`fBits.length` binary expansions of `m` natural number tracks `x : Fin m → ℕ`. -/
def zipMulti : List Bool → {m : ℕ} → (Fin m → ℕ) → List (Bool × (Fin m → Fin 2))
  | [], _, _ => []
  | b :: bs, _, x =>
    (b, fun i ↦ Fin.ofNat 2 (x i % 2)) :: zipMulti bs (fun i ↦ x i / 2)

/-- Empty-word case of `zipMulti`. -/
@[simp]
theorem zipMulti_nil {m : ℕ} (x : Fin m → ℕ) : zipMulti [] x = [] := (rfl)

/-- Step case of `zipMulti`. -/
@[simp]
theorem zipMulti_cons (b : Bool) (bs : List Bool) {m : ℕ} (x : Fin m → ℕ) :
    zipMulti (b :: bs) x =
      (b, fun i ↦ Fin.ofNat 2 (x i % 2)) :: zipMulti bs (fun i ↦ x i / 2) := (rfl)

/-- `zipMulti fBits x` has length `fBits.length`. -/
@[simp]
theorem length_zipMulti (fBits : List Bool) {m : ℕ} (x : Fin m → ℕ) :
    (zipMulti fBits x).length = fBits.length := by
  induction fBits generalizing x with
  | nil => rfl
  | cons b bs ih => simp [ih]

private lemma zipMulti_comap {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂) (fBits : List Bool)
    (x : Fin m₂ → ℕ) :
    zipMulti fBits (x ∘ g) = (zipMulti fBits x).map (fun p ↦ (p.1, p.2 ∘ g)) := by
  induction fBits generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [zipMulti_cons, zipMulti_cons, List.map_cons]
    exact congrArg₂ List.cons rfl (ih (fun i ↦ x i / 2))

/-- Bridge from `zipMulti` on `m = 1` to `fBits.zip (Computability.paddedDigits 2 n k)`. -/
theorem zipMulti_one_eq_zip_paddedDigits (fBits : List Bool) (x : Fin 1 → ℕ)
    (hx : x 0 < 2 ^ fBits.length) :
    (zipMulti fBits x).map (fun p ↦ (p.1, p.2 0)) =
      fBits.zip (Computability.paddedDigits 2 (x 0) fBits.length) := by
  induction fBits generalizing x with
  | nil => simp
  | cons b bs ih =>
    have hdig : (Nat.digits 2 (x 0)).length ≤ bs.length + 1 :=
      (Nat.digits_length_le_iff (by decide) _).mpr (by simpa using hx)
    have hdiv : 2 * (x 0 / 2) + x 0 % 2 = x 0 := Nat.div_add_mod (x 0) 2
    have hpad : Computability.paddedDigits 2 (x 0) (bs.length + 1) =
        Fin.ofNat 2 (x 0 % 2) :: Computability.paddedDigits 2 (x 0 / 2) bs.length := by
      simpa [hdiv] using Computability.paddedDigits_mul_add (k := 2) (m := x 0 / 2)
        (r := x 0 % 2) (len := bs.length) (by decide) (Nat.mod_lt _ (by decide))
        (by simpa [hdiv] using hdig)
    have hx' : (x 0 / 2) < 2 ^ bs.length := by
      rw [List.length_cons, pow_succ'] at hx
      omega
    rw [List.length_cons, hpad, zipMulti_cons, List.map_cons, List.zip_cons_cons,
      ih (fun i ↦ x i / 2) hx']

/-- Bridge from `zipMulti` on `m = 2` to `fBits.zip (Computability.pairedDigits 2 n y k)`. -/
theorem zipMulti_two_eq_zip_pairedDigits (fBits : List Bool) (x : Fin 2 → ℕ)
    (hx0 : x 0 < 2 ^ fBits.length) (hx1 : x 1 < 2 ^ fBits.length) :
    (zipMulti fBits x).map (fun p ↦ (p.1, (p.2 0, p.2 1))) =
      fBits.zip (Computability.pairedDigits 2 (x 0) (x 1) fBits.length) := by
  induction fBits generalizing x with
  | nil => simp
  | cons b bs ih =>
    have h0dig : (Nat.digits 2 (x 0)).length ≤ bs.length + 1 :=
      (Nat.digits_length_le_iff (by decide) _).mpr (by simpa using hx0)
    have h1dig : (Nat.digits 2 (x 1)).length ≤ bs.length + 1 :=
      (Nat.digits_length_le_iff (by decide) _).mpr (by simpa using hx1)
    have h0div : 2 * (x 0 / 2) + x 0 % 2 = x 0 := Nat.div_add_mod (x 0) 2
    have h1div : 2 * (x 1 / 2) + x 1 % 2 = x 1 := Nat.div_add_mod (x 1) 2
    have hpad : Computability.pairedDigits 2 (x 0) (x 1) (bs.length + 1) =
        (Fin.ofNat 2 (x 0 % 2), Fin.ofNat 2 (x 1 % 2)) ::
          Computability.pairedDigits 2 (x 0 / 2) (x 1 / 2) bs.length := by
      simpa [h0div, h1div] using Computability.pairedDigits_mul_add (k := 2) (n := x 0 / 2)
        (m := x 1 / 2) (r₁ := x 0 % 2) (r₂ := x 1 % 2) (len := bs.length) (by decide)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (max_le (by simpa [h0div] using h0dig) (by simpa [h1div] using h1dig))
    have hx0' : x 0 / 2 < 2 ^ bs.length := by
      rw [List.length_cons, pow_succ'] at hx0; omega
    have hx1' : x 1 / 2 < 2 ^ bs.length := by
      rw [List.length_cons, pow_succ'] at hx1; omega
    rw [List.length_cons, hpad, zipMulti_cons, List.map_cons, List.zip_cons_cons,
      ih (fun i ↦ x i / 2) hx0' hx1']

/-- A relation `R : List Bool → (Fin m → ℕ) → Prop` is **multi-track finite-automaton
recognizable** (`HasMultiTrackDFA m R`) if a single `DFA (Bool × (Fin m → Fin 2)) (Fin N)` accepts
`zipMulti fBits x` if and only if `R fBits x` whenever all numeric tracks satisfy
`x i < 2 ^ fBits.length`. -/
def HasMultiTrackDFA (m : ℕ) (R : List Bool → (Fin m → ℕ) → Prop) : Prop :=
  ∃ (N : ℕ) (M : DFA (Bool × (Fin m → Fin 2)) (Fin N)),
    ∀ (fBits : List Bool) (x : Fin m → ℕ),
      (∀ i, x i < 2 ^ fBits.length) →
      (zipMulti fBits x ∈ M.accepts ↔ R fBits x)

private lemma mem_accepts_comap {α β σ : Type*} (f : α → β) (M : DFA β σ) (w : List α) :
    w ∈ (M.comap f).accepts ↔ w.map f ∈ M.accepts := by
  have hev : ∀ (s : σ) (u : List α),
      (M.comap f).evalFrom s u = M.evalFrom s (u.map f) := by
    intro s u
    induction u generalizing s with
    | nil => simp [DFA.evalFrom_nil]
    | cons a u ih =>
      rw [DFA.evalFrom_cons]
      exact ih (M.step s (f a))
  have hstart : (M.comap f).start = M.start := rfl
  rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval, hstart, hev M.start w]
  rfl

/-- Reindexing a finite-state `DFA` witness produces a `HasMultiTrackDFA` certificate. -/
theorem HasMultiTrackDFA.of_dfa {m : ℕ} {σ : Type*} [Finite σ]
    (M : DFA (Bool × (Fin m → Fin 2)) σ) (R : List Bool → (Fin m → ℕ) → Prop)
    (hM : ∀ (fBits : List Bool) (x : Fin m → ℕ),
      (∀ i, x i < 2 ^ fBits.length) → (zipMulti fBits x ∈ M.accepts ↔ R fBits x)) :
    HasMultiTrackDFA m R := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  refine ⟨N, M.reindex e, fun fBits x hx ↦ ?_⟩
  rw [DFA.accepts_reindex, hM fBits x hx]

/-- Extensional congruence on bounded inputs preserves `HasMultiTrackDFA`. -/
theorem HasMultiTrackDFA.congr {m : ℕ} {R₁ R₂ : List Bool → (Fin m → ℕ) → Prop}
    (h : ∀ fBits (x : Fin m → ℕ), (∀ i, x i < 2 ^ fBits.length) → (R₁ fBits x ↔ R₂ fBits x))
    (h₁ : HasMultiTrackDFA m R₁) :
    HasMultiTrackDFA m R₂ := by
  obtain ⟨N, M, hM⟩ := h₁
  exact ⟨N, M, fun fBits x hx ↦ (hM fBits x hx).trans (h fBits x hx)⟩

/-- Coordinate reindexing along `g : Fin m₁ → Fin m₂` preserves `HasMultiTrackDFA`. -/
theorem HasMultiTrackDFA.comap {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
    {R : List Bool → (Fin m₁ → ℕ) → Prop} (h : HasMultiTrackDFA m₁ R) :
    HasMultiTrackDFA m₂ (fun fBits x ↦ R fBits (x ∘ g)) := by
  obtain ⟨N, M, hM⟩ := h
  refine HasMultiTrackDFA.of_dfa (M.comap fun p ↦ (p.1, p.2 ∘ g)) _ fun fBits x hx ↦ ?_
  rw [mem_accepts_comap, ← zipMulti_comap g fBits x]
  exact hM fBits (x ∘ g) fun i ↦ hx (g i)

/-- Constant true relation is multi-track DFA recognizable. -/
theorem HasMultiTrackDFA.true (m : ℕ) : HasMultiTrackDFA m (fun _ _ ↦ True) := by
  refine HasMultiTrackDFA.of_dfa
    ({ step := fun s _ ↦ s, start := (), accept := Set.univ } :
      DFA (Bool × (Fin m → Fin 2)) Unit)
    _ fun _ _ _ ↦ ?_
  simp [DFA.mem_accepts]

/-- Negation preserves `HasMultiTrackDFA`. -/
theorem HasMultiTrackDFA.not {m : ℕ} {R : List Bool → (Fin m → ℕ) → Prop}
    (h : HasMultiTrackDFA m R) :
    HasMultiTrackDFA m (fun fBits x ↦ ¬ R fBits x) := by
  obtain ⟨N, M, hM⟩ := h
  refine ⟨N, { step := M.step, start := M.start, accept := M.acceptᶜ }, fun fBits x hx ↦ ?_⟩
  have heval : ∀ w : List (Bool × (Fin m → Fin 2)),
      ({ step := M.step, start := M.start, accept := M.acceptᶜ } :
        DFA (Bool × (Fin m → Fin 2)) (Fin N)).eval w = M.eval w := by
    intro w; rfl
  rw [DFA.mem_accepts, heval, Set.mem_compl_iff, ← DFA.mem_accepts, hM fBits x hx]

/-- Conjunction preserves `HasMultiTrackDFA`. -/
theorem HasMultiTrackDFA.and {m : ℕ} {R₁ R₂ : List Bool → (Fin m → ℕ) → Prop}
    (h₁ : HasMultiTrackDFA m R₁) (h₂ : HasMultiTrackDFA m R₂) :
    HasMultiTrackDFA m (fun fBits x ↦ R₁ fBits x ∧ R₂ fBits x) := by
  obtain ⟨N₁, M₁, hM₁⟩ := h₁
  obtain ⟨N₂, M₂, hM₂⟩ := h₂
  let P : DFA (Bool × (Fin m → Fin 2)) (Fin N₁ × Fin N₂) :=
    { step := fun s p ↦ (M₁.step s.1 p, M₂.step s.2 p)
      start := (M₁.start, M₂.start)
      accept := {s | s.1 ∈ M₁.accept ∧ s.2 ∈ M₂.accept} }
  have heval : ∀ (w : List (Bool × (Fin m → Fin 2))) (s : Fin N₁ × Fin N₂),
      P.evalFrom s w = (M₁.evalFrom s.1 w, M₂.evalFrom s.2 w) := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons p w ih => intro s; simp [P, DFA.evalFrom_cons, ih]
  refine HasMultiTrackDFA.of_dfa P _ fun fBits x hx ↦ ?_
  rw [DFA.mem_accepts, DFA.eval, heval]
  dsimp only [P]
  simp only [Set.mem_ofPred_eq]
  change zipMulti fBits x ∈ M₁.accepts ∧ zipMulti fBits x ∈ M₂.accepts ↔ _
  rw [hM₁ fBits x hx, hM₂ fBits x hx]

/-- Disjunction preserves `HasMultiTrackDFA`. -/
theorem HasMultiTrackDFA.or {m : ℕ} {R₁ R₂ : List Bool → (Fin m → ℕ) → Prop}
    (h₁ : HasMultiTrackDFA m R₁) (h₂ : HasMultiTrackDFA m R₂) :
    HasMultiTrackDFA m (fun fBits x ↦ R₁ fBits x ∨ R₂ fBits x) := by
  refine ((h₁.not).and (h₂.not)).not.congr fun fBits x _ ↦ ?_
  tauto

/-- Implication preserves `HasMultiTrackDFA`. -/
theorem HasMultiTrackDFA.imp {m : ℕ} {R₁ R₂ : List Bool → (Fin m → ℕ) → Prop}
    (h₁ : HasMultiTrackDFA m R₁) (h₂ : HasMultiTrackDFA m R₂) :
    HasMultiTrackDFA m (fun fBits x ↦ R₁ fBits x → R₂ fBits x) :=
  ((h₁.not).or h₂).congr fun _ _ _ ↦ imp_iff_not_or.symm

/-- Logical equivalence preserves `HasMultiTrackDFA`. -/
theorem HasMultiTrackDFA.iff {m : ℕ} {R₁ R₂ : List Bool → (Fin m → ℕ) → Prop}
    (h₁ : HasMultiTrackDFA m R₁) (h₂ : HasMultiTrackDFA m R₂) :
    HasMultiTrackDFA m (fun fBits x ↦ R₁ fBits x ↔ R₂ fBits x) :=
  ((h₁.imp h₂).and (h₂.imp h₁)).congr fun _ _ _ ↦ iff_iff_implies_and_implies.symm

private def zipCons : List (Fin 2) → {m : ℕ} →
    List (Bool × (Fin m → Fin 2)) → List (Bool × (Fin (m + 1) → Fin 2))
  | [], _, _ => []
  | _, _, [] => []
  | d :: ds, _, (b, x) :: ws => (b, Fin.cons d x) :: zipCons ds ws

private lemma ofDigits_fin2_lt_pow (zs : List (Fin 2)) :
    Nat.ofDigits 2 (zs.map Fin.val) < 2 ^ zs.length := by
  induction zs with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ']
    have hd : d.1 < 2 := d.isLt
    omega

private lemma paddedDigits_ofDigits_fin2 (zs : List (Fin 2)) :
    Computability.paddedDigits 2 (Nat.ofDigits 2 (zs.map Fin.val)) zs.length = zs := by
  induction zs with
  | nil => simp [Computability.paddedDigits_zero]
  | cons d ds ih =>
    set z' := Nat.ofDigits 2 (ds.map Fin.val)
    have hlt : 2 * z' + d.1 < 2 ^ (ds.length + 1) := by
      have hz' := ofDigits_fin2_lt_pow ds
      have hd : d.1 < 2 := d.isLt
      rw [pow_succ']
      omega
    have hdig : (Nat.digits 2 (2 * z' + d.1)).length ≤ ds.length + 1 :=
      (Nat.digits_length_le_iff (by decide) _).mpr hlt
    have hof : Nat.ofDigits 2 ((d :: ds).map Fin.val) = 2 * z' + d.1 := by
      simp [Nat.ofDigits_cons, z', add_comm]
    rw [hof, List.length_cons,
      Computability.paddedDigits_mul_add (k := 2) (m := z') (r := d.1) (len := ds.length)
        (by decide) d.isLt hdig,
      ih, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]

private lemma zipCons_paddedDigits (fBits : List Bool) {m : ℕ} (z : ℕ) (x : Fin m → ℕ)
    (hz : z < 2 ^ fBits.length) :
    zipCons (Computability.paddedDigits 2 z fBits.length) (zipMulti fBits x) =
      zipMulti fBits (Fin.cons z x) := by
  induction fBits generalizing z x with
  | nil =>
    have hz0 : z = 0 := by simpa using hz
    subst hz0
    rw [List.length_nil, Computability.paddedDigits_zero, List.replicate_zero, zipMulti_nil,
      zipMulti_nil, zipCons]
  | cons b bs ih =>
    have hdig : (Nat.digits 2 z).length ≤ bs.length + 1 :=
      (Nat.digits_length_le_iff (by decide) _).mpr (by simpa using hz)
    have hdiv : 2 * (z / 2) + z % 2 = z := Nat.div_add_mod z 2
    have hpad : Computability.paddedDigits 2 z (bs.length + 1) =
        Fin.ofNat 2 (z % 2) :: Computability.paddedDigits 2 (z / 2) bs.length := by
      simpa [hdiv] using Computability.paddedDigits_mul_add (k := 2) (m := z / 2) (r := z % 2)
        (len := bs.length) (by decide) (Nat.mod_lt _ (by decide)) (by simpa [hdiv] using hdig)
    have hz' : z / 2 < 2 ^ bs.length := by
      rw [List.length_cons, pow_succ'] at hz
      omega
    rw [List.length_cons, hpad, zipMulti_cons, zipCons, zipMulti_cons,
      ih (z / 2) (fun i ↦ x i / 2) hz']
    congr 1
    · congr 1
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    · congr 1
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- Bounded existential projection `∃ z < 2 ^ fBits.length, R fBits (Fin.cons z x)` preserves
`HasMultiTrackDFA`. -/
theorem HasMultiTrackDFA.exists_lt {m : ℕ} {R : List Bool → (Fin (m + 1) → ℕ) → Prop}
    (h : HasMultiTrackDFA (m + 1) R) :
    HasMultiTrackDFA m (fun fBits x ↦ ∃ z : ℕ, z < 2 ^ fBits.length ∧ R fBits (Fin.cons z x)) := by
  classical
  obtain ⟨N, M, hM⟩ := h
  let M' : DFA (Bool × (Fin m → Fin 2)) (Set (Fin N)) :=
    { step := fun S p ↦ {q' | ∃ q ∈ S, ∃ d : Fin 2, q' = M.step q (p.1, Fin.cons d p.2)}
      start := {M.start}
      accept := {S | ∃ q ∈ S, q ∈ M.accept} }
  have heval : ∀ (w : List (Bool × (Fin m → Fin 2))) (S : Set (Fin N)) (q' : Fin N),
      q' ∈ M'.evalFrom S w ↔
        ∃ q ∈ S, ∃ zs : List (Fin 2), zs.length = w.length ∧ M.evalFrom q (zipCons zs w) = q' := by
    intro w
    induction w with
    | nil =>
      intro S q'
      constructor
      · intro hq'
        exact ⟨q', hq', [], rfl, rfl⟩
      · rintro ⟨q, hq, zs, hlen, hev⟩
        obtain rfl : zs = [] := List.length_eq_zero_iff.mp hlen
        simpa [zipCons] using hev ▸ hq
    | cons p ws ih =>
      intro S q'
      rw [DFA.evalFrom_cons, ih (M'.step S p) q']
      constructor
      · rintro ⟨q₁, hq₁, zs, hlen, hev⟩
        obtain ⟨q, hqS, d, rfl⟩ := hq₁
        exact ⟨q, hqS, d :: zs, by simp [hlen], by simpa [zipCons] using hev⟩
      · rintro ⟨q, hqS, zs', hlen', hev'⟩
        cases zs' with
        | nil => simp at hlen'
        | cons d zs =>
          refine ⟨M.step q (p.1, Fin.cons d p.2), ⟨q, hqS, d, rfl⟩, zs, by simpa using hlen', ?_⟩
          simpa [zipCons] using hev'
  have : Finite (Set (Fin N)) :=
    Finite.of_injective (fun S : Set (Fin N) ↦ fun q : Fin N ↦ decide (q ∈ S))
      (fun S₁ S₂ h ↦ Set.ext fun q ↦ by simpa using congr_fun h q)
  refine HasMultiTrackDFA.of_dfa M' _ fun fBits x hx ↦ ?_
  rw [DFA.mem_accepts, DFA.eval]
  change (∃ q ∈ M'.evalFrom {M.start} (zipMulti fBits x), q ∈ M.accept) ↔ _
  constructor
  · rintro ⟨q', hq', hacc⟩
    obtain ⟨q, hq, zs, hlen, hev⟩ := (heval (zipMulti fBits x) {M.start} q').mp hq'
    obtain rfl : q = M.start := hq
    have hzs_len : zs.length = fBits.length := by simpa using hlen
    set z := Nat.ofDigits 2 (zs.map Fin.val)
    have hz : z < 2 ^ fBits.length := by
      rw [← hzs_len]
      exact ofDigits_fin2_lt_pow zs
    have hzip : zipCons zs (zipMulti fBits x) = zipMulti fBits (Fin.cons z x) := by
      have hpad := paddedDigits_ofDigits_fin2 zs
      rw [hzs_len] at hpad
      rw [← hpad, zipCons_paddedDigits fBits z x hz]
    have hmem : zipMulti fBits (Fin.cons z x) ∈ M.accepts := by
      rw [DFA.mem_accepts, DFA.eval, ← hzip, hev]
      exact hacc
    refine ⟨z, hz, (hM fBits (Fin.cons z x) ?_).mp hmem⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hz
    | succ j => exact hx j
  · rintro ⟨z, hz, hR⟩
    have hmem : zipMulti fBits (Fin.cons z x) ∈ M.accepts := by
      refine (hM fBits (Fin.cons z x) ?_).mpr hR
      intro i
      cases i using Fin.cases with
      | zero => exact hz
      | succ j => exact hx j
    set q' := M.eval (zipMulti fBits (Fin.cons z x))
    have hacc : q' ∈ M.accept := hmem
    have hq' : q' ∈ M'.evalFrom {M.start} (zipMulti fBits x) := by
      refine (heval (zipMulti fBits x) {M.start} q').mpr ⟨M.start, rfl,
        Computability.paddedDigits 2 z fBits.length, ?_, ?_⟩
      · rw [length_zipMulti, Computability.length_paddedDigits_of_le]
        exact (Nat.digits_length_le_iff (by decide) z).mpr hz
      · rw [zipCons_paddedDigits fBits z x hz]
        rfl
    exact ⟨q', hq', hacc⟩

/-- Bounded universal quantification `∀ z < 2 ^ fBits.length, R fBits (Fin.cons z x)` preserves
`HasMultiTrackDFA`. -/
theorem HasMultiTrackDFA.forall_lt {m : ℕ} {R : List Bool → (Fin (m + 1) → ℕ) → Prop}
    (h : HasMultiTrackDFA (m + 1) R) :
    HasMultiTrackDFA m (fun fBits x ↦ ∀ z : ℕ, z < 2 ^ fBits.length → R fBits (Fin.cons z x)) := by
  refine ((h.not).exists_lt.not).congr fun fBits x _ ↦ ?_
  push Not
  rfl

/-! ### 3. Linear Arithmetic, Inequality, and Bit-Prefix Primitives -/

private lemma int_mul_fin2_bounds (a : ℕ) (d : Fin 2) :
    (0 : ℤ) ≤ (a : ℤ) * d.1 ∧ (a : ℤ) * d.1 ≤ a := by
  have hd : (d.1 : ℤ) ≤ 1 := by have := d.isLt; omega
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity) hd⟩

/-- Every three-variable linear equation `a₀ * x 0 + a₁ * x 1 + b₀ = a₂ * x 2 + b₁` is
multi-track DFA recognizable. -/
theorem HasMultiTrackDFA.linCombo3 (a₀ a₁ a₂ b₀ b₁ : ℕ) :
    HasMultiTrackDFA 3 (fun _ x ↦ a₀ * x 0 + a₁ * x 1 + b₀ = a₂ * x 2 + b₁) := by
  let B : ℤ := (a₀ : ℤ) + a₁ + a₂ + |(b₀ : ℤ) - b₁|
  let Q := Option { s : ℤ // -B ≤ s ∧ s ≤ B }
  let stepQ : Q → Bool × (Fin 3 → Fin 2) → Q
    | none, _ => none
    | some s, (_, d) =>
      let num : ℤ := (a₀ : ℤ) * (d 0).1 + (a₁ : ℤ) * (d 1).1 - (a₂ : ℤ) * (d 2).1 + s.1
      if h : num % 2 = 0 then
        some ⟨num / 2, by
          have hs := s.2
          have hb0 := int_mul_fin2_bounds a₀ (d 0)
          have hb1 := int_mul_fin2_bounds a₁ (d 1)
          have hb2 := int_mul_fin2_bounds a₂ (d 2)
          have hB : 0 ≤ |(b₀ : ℤ) - b₁| := abs_nonneg _
          have hdm : 2 * (num / 2) + num % 2 = num := Int.mul_ediv_add_emod num 2
          dsimp only [B, num] at hs hB hdm ⊢
          omega⟩
      else none
  let s0 : Q := some ⟨(b₀ : ℤ) - b₁, by
    have ha : (0 : ℤ) ≤ a₀ + a₁ + a₂ := by positivity
    have hab := abs_le.mp (le_rfl : |(b₀ : ℤ) - b₁| ≤ _)
    dsimp only [B]; omega⟩
  let M : DFA (Bool × (Fin 3 → Fin 2)) Q :=
    { step := stepQ
      start := s0
      accept := {q | ∃ hs, q = some ⟨0, hs⟩} }
  have hnone : ∀ (w : List (Bool × (Fin 3 → Fin 2))), M.evalFrom none w = none := by
    intro w
    induction w with
    | nil => rfl
    | cons p w ih => simpa [DFA.evalFrom_cons, M, stepQ] using ih
  have heval : ∀ (fBits : List Bool) (x : Fin 3 → ℕ) (s : { s : ℤ // -B ≤ s ∧ s ≤ B }),
      (∀ i, x i < 2 ^ fBits.length) →
      (M.evalFrom (some s) (zipMulti fBits x) ∈ M.accept ↔
        (a₀ : ℤ) * (x 0 : ℤ) + (a₁ : ℤ) * (x 1 : ℤ) - (a₂ : ℤ) * (x 2 : ℤ) + s.1 = 0) := by
    intro fBits
    induction fBits with
    | nil =>
      intro x s hx
      have hx0 : x 0 = 0 := by have := hx 0; simp at this; omega
      have hx1 : x 1 = 0 := by have := hx 1; simp at this; omega
      have hx2 : x 2 = 0 := by have := hx 2; simp at this; omega
      rw [zipMulti_nil, DFA.evalFrom_nil]
      simp only [hx0, hx1, hx2, Nat.cast_zero, mul_zero, add_zero, sub_zero, zero_add]
      change (∃ hs : -B ≤ 0 ∧ 0 ≤ B, some s = some ⟨0, hs⟩) ↔ s.1 = 0
      constructor
      · rintro ⟨_, h⟩; cases h; rfl
      · intro h
        refine ⟨by rw [← h]; exact s.2, ?_⟩
        congr 1; ext; exact h
    | cons b bs ih =>
      intro x s hx
      rw [zipMulti_cons, DFA.evalFrom_cons]
      have hx' : ∀ i : Fin 3, x i / 2 < 2 ^ bs.length := by
        intro i; have hi := hx i; rw [List.length_cons, pow_succ'] at hi; omega
      change M.evalFrom (stepQ (some s) (b, fun i ↦ Fin.ofNat 2 (x i % 2)))
          (zipMulti bs (fun i ↦ x i / 2)) ∈ M.accept ↔ _
      set num : ℤ := (a₀ : ℤ) * ((Fin.ofNat 2 (x 0 % 2) : Fin 2).1 : ℤ) +
        (a₁ : ℤ) * ((Fin.ofNat 2 (x 1 % 2) : Fin 2).1 : ℤ) -
        (a₂ : ℤ) * ((Fin.ofNat 2 (x 2 % 2) : Fin 2).1 : ℤ) + s.1
      have hdecomp :
          (a₀ : ℤ) * (x 0 : ℤ) + (a₁ : ℤ) * (x 1 : ℤ) - (a₂ : ℤ) * (x 2 : ℤ) + s.1 =
          2 * ((a₀ : ℤ) * ((x 0 / 2 : ℕ) : ℤ) + (a₁ : ℤ) * ((x 1 / 2 : ℕ) : ℤ) -
            (a₂ : ℤ) * ((x 2 / 2 : ℕ) : ℤ)) + num := by
        have h0 : (x 0 : ℤ) = 2 * ((x 0 / 2 : ℕ) : ℤ) + ((x 0 % 2 : ℕ) : ℤ) := by omega
        have h1 : (x 1 : ℤ) = 2 * ((x 1 / 2 : ℕ) : ℤ) + ((x 1 % 2 : ℕ) : ℤ) := by omega
        have h2 : (x 2 : ℤ) = 2 * ((x 2 / 2 : ℕ) : ℤ) + ((x 2 % 2 : ℕ) : ℤ) := by omega
        have hf0 : ((Fin.ofNat 2 (x 0 % 2) : Fin 2).1 : ℤ) = ((x 0 % 2 : ℕ) : ℤ) := by simp
        have hf1 : ((Fin.ofNat 2 (x 1 % 2) : Fin 2).1 : ℤ) = ((x 1 % 2 : ℕ) : ℤ) := by simp
        have hf2 : ((Fin.ofNat 2 (x 2 % 2) : Fin 2).1 : ℤ) = ((x 2 % 2 : ℕ) : ℤ) := by simp
        dsimp only [num]
        rw [hf0, hf1, hf2, h0, h1, h2]
        ring
      by_cases hmod : num % 2 = 0
      · have hdm : 2 * (num / 2) + num % 2 = num := Int.mul_ediv_add_emod num 2
        have hstep : stepQ (some s) (b, fun i ↦ Fin.ofNat 2 (x i % 2)) =
            some ⟨num / 2, by
              have hs := s.2
              have hb0 := int_mul_fin2_bounds a₀ (Fin.ofNat 2 (x 0 % 2))
              have hb1 := int_mul_fin2_bounds a₁ (Fin.ofNat 2 (x 1 % 2))
              have hb2 := int_mul_fin2_bounds a₂ (Fin.ofNat 2 (x 2 % 2))
              have hB : 0 ≤ |(b₀ : ℤ) - b₁| := abs_nonneg _
              dsimp only [B, num] at hs hB hdm ⊢
              omega⟩ := by
          simp only [stepQ, num, hmod, ↓reduceDIte]
        rw [hstep, ih (fun i ↦ x i / 2) _ hx', hdecomp]
        change (a₀ : ℤ) * ((x 0 / 2 : ℕ) : ℤ) + (a₁ : ℤ) * ((x 1 / 2 : ℕ) : ℤ) -
            (a₂ : ℤ) * ((x 2 / 2 : ℕ) : ℤ) + num / 2 = 0 ↔ _
        omega
      · have hstep : stepQ (some s) (b, fun i ↦ Fin.ofNat 2 (x i % 2)) = none := by
          simp only [stepQ, num, hmod, ↓reduceDIte]
        rw [hstep, hnone, hdecomp]
        constructor
        · rintro ⟨_, hcon⟩; cases hcon
        · intro heq; omega
  have : Finite { s : ℤ // -B ≤ s ∧ s ≤ B } := by
    refine Finite.of_injective
      (fun s : { s : ℤ // -B ≤ s ∧ s ≤ B } ↦ (⟨(s.1 + B).toNat, by
        have := s.2; omega⟩ : Fin (2 * B.toNat + 1))) ?_
    intro s₁ s₂ h
    ext
    have h1 := s₁.2; have h2 := s₂.2
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  refine HasMultiTrackDFA.of_dfa M _ fun fBits x hx ↦ ?_
  rw [DFA.mem_accepts, DFA.eval]
  change M.evalFrom s0 (zipMulti fBits x) ∈ M.accept ↔ _
  rw [heval fBits x _ hx]
  dsimp only [s0]
  omega

/-- Two-variable linear equation `a * x 0 + b = c * x 1 + d` is multi-track DFA recognizable. -/
theorem HasMultiTrackDFA.linearEq (a b c d : ℕ) :
    HasMultiTrackDFA 2 (fun _ x ↦ a * x 0 + b = c * x 1 + d) :=
  (HasMultiTrackDFA.linCombo3 a 0 c b d).comap ![0, 0, 1] |>.congr fun _ _ _ ↦ by simp

/-- Ordering `x 0 ≤ x 1` on two tracks is multi-track DFA recognizable. -/
theorem HasMultiTrackDFA.le : HasMultiTrackDFA 2 (fun _ x ↦ x 0 ≤ x 1) := by
  let M : DFA (Bool × (Fin 2 → Fin 2)) Bool :=
    { step := fun strict (_, d) ↦
        if strict then decide ((d 0).1 ≥ (d 1).1) else decide ((d 0).1 > (d 1).1)
      start := false
      accept := {false} }
  have heval : ∀ (fBits : List Bool) (x : Fin 2 → ℕ) (strict : Bool),
      (∀ i, x i < 2 ^ fBits.length) →
      (M.evalFrom strict (zipMulti fBits x) ∈ M.accept ↔
        (if strict then x 0 < x 1 else x 0 ≤ x 1)) := by
    intro fBits
    induction fBits with
    | nil =>
      intro x strict hx
      have hx0 : x 0 = 0 := by have := hx 0; simp at this; omega
      have hx1 : x 1 = 0 := by have := hx 1; simp at this; omega
      rw [zipMulti_nil, DFA.evalFrom_nil]
      cases strict <;> simp [M, hx0, hx1]
    | cons b bs ih =>
      intro x strict hx
      have hx' : ∀ i : Fin 2, x i / 2 < 2 ^ bs.length := by
        intro i; have hi := hx i; rw [List.length_cons, pow_succ'] at hi; omega
      rw [zipMulti_cons, DFA.evalFrom_cons, ih (fun i ↦ x i / 2) _ hx']
      have h0 : x 0 = 2 * (x 0 / 2) + x 0 % 2 := (Nat.div_add_mod (x 0) 2).symm
      have h1 : x 1 = 2 * (x 1 / 2) + x 1 % 2 := (Nat.div_add_mod (x 1) 2).symm
      have hf0 : (Fin.ofNat 2 (x 0 % 2) : Fin 2).1 = x 0 % 2 := by simp
      have hf1 : (Fin.ofNat 2 (x 1 % 2) : Fin 2).1 = x 1 % 2 := by simp
      cases strict <;> simp only [M, hf0, hf1] <;>
        (rcases Nat.mod_two_eq_zero_or_one (x 0) with hm0 | hm0 <;>
          rcases Nat.mod_two_eq_zero_or_one (x 1) with hm1 | hm1 <;>
          simp [hm0, hm1] <;> omega)
  refine HasMultiTrackDFA.of_dfa M _ fun fBits x hx ↦ ?_
  rw [DFA.mem_accepts, DFA.eval]
  simpa using heval fBits x false hx

/-- Two-variable linear inequality `a * x 0 + b ≤ c * x 1 + d` is multi-track DFA
recognizable. -/
theorem HasMultiTrackDFA.linLe (a b c d : ℕ) :
    HasMultiTrackDFA 2 (fun _ x ↦ a * x 0 + b ≤ c * x 1 + d) := by
  let B : ℤ := (a : ℤ) + c + |(b : ℤ) - d| + 2
  let Q := Sum { s : ℤ // -B ≤ s ∧ s ≤ B } { s : ℤ // -B ≤ s ∧ s ≤ B }
  let stepQ : Q → Bool × (Fin 2 → Fin 2) → Q
    | Sum.inl s, (_, d') =>
      let num : ℤ := (a : ℤ) * (d' 0).1 - (c : ℤ) * (d' 1).1 + s.1
      let s' : ℤ := num / 2
      have hbd : -B ≤ s' ∧ s' ≤ B := by
        have hs := s.2
        have hb0 := int_mul_fin2_bounds a (d' 0)
        have hb1 := int_mul_fin2_bounds c (d' 1)
        have hB : 0 ≤ |(b : ℤ) - d| := abs_nonneg _
        have hdm : 2 * (num / 2) + num % 2 = num := Int.mul_ediv_add_emod num 2
        have hrem : 0 ≤ num % 2 ∧ num % 2 < 2 :=
          ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        dsimp only [s', num, B] at hs hB hdm hrem ⊢
        omega
      if num % 2 = 0 then Sum.inl ⟨s', hbd⟩ else Sum.inr ⟨s', hbd⟩
    | Sum.inr s, (_, d') =>
      let num : ℤ := (a : ℤ) * (d' 0).1 - (c : ℤ) * (d' 1).1 + s.1
      let s' : ℤ := num / 2
      have hbd : -B ≤ s' ∧ s' ≤ B := by
        have hs := s.2
        have hb0 := int_mul_fin2_bounds a (d' 0)
        have hb1 := int_mul_fin2_bounds c (d' 1)
        have hB : 0 ≤ |(b : ℤ) - d| := abs_nonneg _
        have hdm : 2 * (num / 2) + num % 2 = num := Int.mul_ediv_add_emod num 2
        have hrem : 0 ≤ num % 2 ∧ num % 2 < 2 :=
          ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        dsimp only [s', num, B] at hs hB hdm hrem ⊢
        omega
      Sum.inr ⟨s', hbd⟩
  let s0 : Q := Sum.inl ⟨(b : ℤ) - d, by
    have ha : (0 : ℤ) ≤ a + c := by positivity
    have hab := abs_le.mp (le_rfl : |(b : ℤ) - d| ≤ _)
    dsimp only [B]; omega⟩
  let M : DFA (Bool × (Fin 2 → Fin 2)) Q :=
    { step := stepQ
      start := s0
      accept := {q | match q with | Sum.inl s => s.1 ≤ 0 | Sum.inr s => s.1 < 0} }
  have heval : ∀ (fBits : List Bool) (x : Fin 2 → ℕ) (q : Q),
      (∀ i, x i < 2 ^ fBits.length) →
      (M.evalFrom q (zipMulti fBits x) ∈ M.accept ↔
        match q with
        | Sum.inl s => (a : ℤ) * (x 0 : ℤ) - (c : ℤ) * (x 1 : ℤ) + s.1 ≤ 0
        | Sum.inr s => (a : ℤ) * (x 0 : ℤ) - (c : ℤ) * (x 1 : ℤ) + s.1 < 0) := by
    intro fBits
    induction fBits with
    | nil =>
      intro x q hx
      have hx0 : x 0 = 0 := by have := hx 0; simp at this; omega
      have hx1 : x 1 = 0 := by have := hx 1; simp at this; omega
      rw [zipMulti_nil, DFA.evalFrom_nil]
      cases q <;> simp [M, hx0, hx1]
    | cons b bs ih =>
      intro x q hx
      have hx' : ∀ i : Fin 2, x i / 2 < 2 ^ bs.length := by
        intro i; have hi := hx i; rw [List.length_cons, pow_succ'] at hi; omega
      rw [zipMulti_cons, DFA.evalFrom_cons, ih (fun i ↦ x i / 2) _ hx']
      have h0 : (x 0 : ℤ) = 2 * ((x 0 / 2 : ℕ) : ℤ) + ((x 0 % 2 : ℕ) : ℤ) := by omega
      have h1 : (x 1 : ℤ) = 2 * ((x 1 / 2 : ℕ) : ℤ) + ((x 1 % 2 : ℕ) : ℤ) := by omega
      have hf0 : ((Fin.ofNat 2 (x 0 % 2) : Fin 2).1 : ℤ) = ((x 0 % 2 : ℕ) : ℤ) := by simp
      have hf1 : ((Fin.ofNat 2 (x 1 % 2) : Fin 2).1 : ℤ) = ((x 1 % 2 : ℕ) : ℤ) := by simp
      have hdecomp (s : { s : ℤ // -B ≤ s ∧ s ≤ B }) :
          (a : ℤ) * (x 0 : ℤ) - (c : ℤ) * (x 1 : ℤ) + s.1 =
            2 * ((a : ℤ) * ((x 0 / 2 : ℕ) : ℤ) - (c : ℤ) * ((x 1 / 2 : ℕ) : ℤ)) +
              ((a : ℤ) * ((Fin.ofNat 2 (x 0 % 2) : Fin 2).1 : ℤ) -
                (c : ℤ) * ((Fin.ofNat 2 (x 1 % 2) : Fin 2).1 : ℤ) + s.1) := by
        rw [hf0, hf1, h0, h1]; ring
      cases q with
      | inl s =>
        dsimp only [M, stepQ]
        set num : ℤ := (a : ℤ) * ((Fin.ofNat 2 (x 0 % 2) : Fin 2).1 : ℤ) -
          (c : ℤ) * ((Fin.ofNat 2 (x 1 % 2) : Fin 2).1 : ℤ) + s.1
        have hdm : 2 * (num / 2) + num % 2 = num := Int.mul_ediv_add_emod num 2
        have hrem : 0 ≤ num % 2 ∧ num % 2 < 2 :=
          ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        have hd := hdecomp s; change _ = _ + num at hd
        split_ifs with hmod <;> dsimp only <;> rw [hd] <;> omega
      | inr s =>
        dsimp only [M, stepQ]
        set num : ℤ := (a : ℤ) * ((Fin.ofNat 2 (x 0 % 2) : Fin 2).1 : ℤ) -
          (c : ℤ) * ((Fin.ofNat 2 (x 1 % 2) : Fin 2).1 : ℤ) + s.1
        have hdm : 2 * (num / 2) + num % 2 = num := Int.mul_ediv_add_emod num 2
        have hrem : 0 ≤ num % 2 ∧ num % 2 < 2 :=
          ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        have hd := hdecomp s; change _ = _ + num at hd; rw [hd]; omega
  have : Finite Q := by
    refine Finite.of_injective (fun q : Q ↦ match q with
      | Sum.inl s => (⟨(s.1 + B).toNat, by have := s.2; omega⟩ : Fin (4 * B.toNat + 2))
      | Sum.inr s => (⟨2 * B.toNat + 1 + (s.1 + B).toNat, by
          have := s.2; omega⟩ : Fin (4 * B.toNat + 2))) ?_
    rintro (s₁ | s₁) (s₂ | s₂) h <;> have hv := congrArg Fin.val h <;> dsimp only at hv
    · exact congrArg Sum.inl (Subtype.ext (by have := s₁.2; have := s₂.2; omega))
    · have := s₁.2; have := s₂.2; omega
    · have := s₁.2; have := s₂.2; omega
    · exact congrArg Sum.inr (Subtype.ext (by have := s₁.2; have := s₂.2; omega))
  refine HasMultiTrackDFA.of_dfa M _ fun fBits x hx ↦ ?_
  rw [DFA.mem_accepts, DFA.eval]
  change M.evalFrom s0 (zipMulti fBits x) ∈ M.accept ↔ _
  rw [heval fBits x s0 hx]
  dsimp only [s0]
  omega

/-- Testing `ofFoldBits fBits i = 1` for a fixed index `i : ℕ` is multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_foldBit_eq_one (m i : ℕ) :
    HasMultiTrackDFA m (fun fBits _ ↦ ofFoldBits fBits i = 1) := by
  let Q := Sum (Fin (i + 1)) Bool
  let M : DFA (Bool × (Fin m → Fin 2)) Q :=
    { step := fun s p ↦
        match s with
        | Sum.inl c =>
          if h : c.1 < i then Sum.inl ⟨c.1 + 1, by omega⟩ else Sum.inr p.1
        | Sum.inr res => Sum.inr res
      start := Sum.inl 0
      accept := {s | match s with | Sum.inl _ => true | Sum.inr res => res = true} }
  have h_inr : ∀ (res : Bool) (w : List (Bool × (Fin m → Fin 2))),
      M.evalFrom (Sum.inr res) w = Sum.inr res := by
    intro res w
    induction w with
    | nil => rfl
    | cons p w ih => simpa [DFA.evalFrom_cons, M] using ih
  have heval : ∀ (bs : List Bool) (x : Fin m → ℕ) (c : Fin (i + 1)),
      (M.evalFrom (Sum.inl c) (zipMulti bs x) ∈ M.accept ↔
        (if h : i - c.1 < bs.length then bs[i - c.1] else true) = true) := by
    intro bs
    induction bs with
    | nil =>
      intro x c
      simp [M]
    | cons b bs ih =>
      intro x c
      rw [zipMulti_cons, DFA.evalFrom_cons]
      by_cases hc : c.1 < i
      · have hstep : M.step (Sum.inl c) (b, fun j ↦ Fin.ofNat 2 (x j % 2)) =
            Sum.inl ⟨c.1 + 1, by omega⟩ := by
          simp [M, hc]
        rw [hstep, ih (fun j ↦ x j / 2) ⟨c.1 + 1, by omega⟩]
        have hidx : i - c.1 = (i - (c.1 + 1)) + 1 := by omega
        by_cases hlt : i - (c.1 + 1) < bs.length
        · have hlt' : i - c.1 < (b :: bs).length := by rw [List.length_cons]; omega
          have hget : (b :: bs)[i - c.1]'hlt' = bs[i - (c.1 + 1)]'hlt := by
            have hget_aux : ∀ (k : ℕ) (hk' : k < (b :: bs).length)
                (hk : k - 1 < bs.length), 1 ≤ k → (b :: bs)[k]'hk' = bs[k - 1]'hk := by
              intro k hk' hk hk1
              cases k with
              | zero => omega
              | succ m => rfl
            exact hget_aux (i - c.1) hlt' hlt (by omega)
          simp only [hlt, hlt', ↓reduceDIte, hget, iff_self]
        · have hlt' : ¬ (i - c.1 < (b :: bs).length) := by rw [List.length_cons]; omega
          simp only [hlt, hlt', ↓reduceDIte, iff_self]
      · have hc_eq : c.1 = i := by omega
        have hstep : M.step (Sum.inl c) (b, fun j ↦ Fin.ofNat 2 (x j % 2)) = Sum.inr b := by
          simp [M, hc]
        rw [hstep, h_inr]
        simp [M, hc_eq]
  refine HasMultiTrackDFA.of_dfa M _ fun fBits x _ ↦ ?_
  rw [DFA.mem_accepts, DFA.eval]
  change M.evalFrom (Sum.inl 0) (zipMulti fBits x) ∈ M.accept ↔ _
  rw [heval fBits x 0, ofFoldBits_eq_one_iff]
  simp

/-- Testing `ofFoldBits fBits i = ofFoldBits fBits j` for fixed indices `i j : ℕ` is multi-track
DFA recognizable. -/
theorem hasMultiTrackDFA_foldBit_eq_foldBit (m i j : ℕ) :
    HasMultiTrackDFA m (fun fBits _ ↦ ofFoldBits fBits i = ofFoldBits fBits j) := by
  refine ((hasMultiTrackDFA_foldBit_eq_one m i).iff
    (hasMultiTrackDFA_foldBit_eq_one m j)).congr fun fBits _ _ ↦ ?_
  rcases ofFoldBits_mem fBits i with hi | hi <;>
    rcases ofFoldBits_mem fBits j with hj | hj <;>
    simp [hi, hj]

/-! ### 4. Universal `genQ` and `genEps` Multi-Track DFAs -/

private lemma genQDFAO_evalFrom_start_zero (w : List (Bool × Fin 2))
    (hw : ∀ p ∈ w, p.2 = 0) :
    genQDFAO.evalFrom genQDFAO.start w = genQDFAO.start := by
  induction w with
  | nil => exact TauCeti.DFAO.evalFrom_nil _ _
  | cons p w ih =>
    rw [TauCeti.DFAO.evalFrom_cons]
    have hp : p.2 = 0 := hw p List.mem_cons_self
    have hstep : genQDFAO.step genQDFAO.start p = genQDFAO.start := by
      rw [genQDFAO_def]
      simp [hp]
    rw [hstep]
    exact ih fun q hq ↦ hw q (List.mem_cons_of_mem p hq)

private lemma paddedDigits_zero_mem {n k : ℕ} (hn : n = 0) :
    ∀ d ∈ Computability.paddedDigits 2 n k, d = 0 := by
  subst hn
  intro d hd
  rw [Computability.paddedDigits_zero] at hd
  exact List.eq_of_mem_replicate hd

/-- `genQ (ofFoldBits fBits) (x 0) = 1` is multi-track DFA recognizable across all `fBits` and
`x 0 < 2 ^ fBits.length`. -/
theorem hasMultiTrackDFA_genQ_eq_one :
    HasMultiTrackDFA 1 (fun fBits x ↦ genQ (ofFoldBits fBits) (x 0) = 1) := by
  let M : DFA (Bool × (Fin 1 → Fin 2)) (Fin 5) :=
    { step := fun s p ↦ genQDFAO.step s (p.1, p.2 0)
      start := genQDFAO.start
      accept := {2, 4} }
  have heval : ∀ (w : List (Bool × (Fin 1 → Fin 2))) (s : Fin 5),
      M.evalFrom s w = genQDFAO.evalFrom s (w.map fun p ↦ (p.1, p.2 0)) := by
    intro w
    induction w with
    | nil => intro s; rw [DFA.evalFrom_nil, List.map_nil, TauCeti.DFAO.evalFrom_nil]
    | cons p w ih =>
      intro s
      rw [DFA.evalFrom_cons, List.map_cons, TauCeti.DFAO.evalFrom_cons, ih]
  refine ⟨5, M, fun fBits x hx ↦ ?_⟩
  dsimp only
  rw [DFA.mem_accepts, DFA.eval]
  rw [heval, zipMulti_one_eq_zip_paddedDigits fBits x (hx 0)]
  change genQDFAO.evalFrom genQDFAO.start
      (fBits.zip (Computability.paddedDigits 2 (x 0) fBits.length)) ∈ ({2, 4} : Set (Fin 5)) ↔ _
  rcases eq_or_ne (x 0) 0 with h0 | hn0
  · have hmem0 : ∀ p ∈ fBits.zip (Computability.paddedDigits 2 (x 0) fBits.length), p.2 = 0 := by
      intro p hp
      exact paddedDigits_zero_mem h0 p.2 (List.of_mem_zip hp).2
    rw [genQDFAO_evalFrom_start_zero _ hmem0, h0, genQ_zero, genQDFAO_def]
    simp
  · have hx1 : 1 ≤ x 0 := Nat.pos_of_ne_zero hn0
    have hmap : List.ofFn (fun j : Fin fBits.length ↦ decide (ofFoldBits fBits j = 1)) =
        fBits := by
      refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
      rw [List.length_ofFn] at hj1
      simp only [List.getElem_ofFn, ofFoldBits_def, hj1, ↓reduceDIte]
      cases fBits[j] <;> simp
    have hq_eval := genQDFAO_infPaperfolding (ofFoldBits_mem fBits) hx1 (hx 0)
    rw [hmap, TauCeti.DFAO.eval_eq_evalFrom] at hq_eval
    have hmem_pm := infPaperfolding_mem_pm_one (ofFoldBits_mem fBits) (x 0)
    rw [← hq_eval] at hmem_pm
    have hq_val : genQ (ofFoldBits fBits) (x 0) =
        if infPaperfolding (ofFoldBits fBits) (x 0) = 1 then 0 else 1 := by
      simp [genQ_def, hn0]
    rw [hq_val, ← hq_eval]
    generalize genQDFAO.evalFrom genQDFAO.start
      (fBits.zip (Computability.paddedDigits 2 (x 0) fBits.length)) = s at hmem_pm ⊢
    fin_cases s <;> simp [genQDFAO_def] at hmem_pm ⊢

/-- `7`-state DFA computing `genQ (fun i ↦ ofFoldBits fBits (i + 3)) (q / 2 + 1) = 1` for odd
`q < 2 ^ fBits.length`. -/
private def dfaQShift3Succ : DFA (Bool × (Fin 1 → Fin 2)) (Fin 7) where
  step s p :=
    match s with
    | 0 => if (p.2 0).1 = 1 then 1 else 6
    | 1 => if (p.2 0).1 = 1 then 1 else 2
    | 2 => if (p.2 0).1 = 0 then 3 else 4
    | 3 => if p.1 then 6 else 5
    | 4 => if p.1 then 5 else 6
    | 5 => 5
    | 6 => 6
  start := 0
  accept := {4, 5}

private lemma dfaQShift3Succ_evalFrom_five (w : List (Bool × (Fin 1 → Fin 2))) :
    dfaQShift3Succ.evalFrom 5 w = 5 := by
  induction w with
  | nil => rfl
  | cons p w ih => simpa [DFA.evalFrom_cons, dfaQShift3Succ] using ih

private lemma dfaQShift3Succ_evalFrom_six (w : List (Bool × (Fin 1 → Fin 2))) :
    dfaQShift3Succ.evalFrom 6 w = 6 := by
  induction w with
  | nil => rfl
  | cons p w ih => simpa [DFA.evalFrom_cons, dfaQShift3Succ] using ih

private lemma dfaQShift3Succ_evalFrom_two (bs : List Bool) (x : Fin 1 → ℕ)
    (hx : x 0 < 2 ^ bs.length) :
    dfaQShift3Succ.evalFrom 2 (zipMulti bs x) ∈ dfaQShift3Succ.accept ↔
      genQ (fun i ↦ ofFoldBits bs (i + 1)) (2 * x 0 + 1) = 1 := by
  rw [genQ_two_mul_add_one]
  cases bs with
  | nil =>
    have hx0 : x 0 = 0 := by have := hx; simp at this; omega
    simp [dfaQShift3Succ, hx0, ofFoldBits_def]
  | cons b₁ bs₁ =>
    rw [zipMulti_cons, DFA.evalFrom_cons]
    rcases Nat.mod_two_eq_zero_or_one (x 0) with hm | hm
    · have hstep : dfaQShift3Succ.step 2 (b₁, fun i ↦ Fin.ofNat 2 (x i % 2)) = 3 := by
        simp [dfaQShift3Succ, hm]
      rw [hstep]
      cases bs₁ with
      | nil => simp [dfaQShift3Succ, hm, ofFoldBits_def]
      | cons b₂ bs₂ =>
        rw [zipMulti_cons, DFA.evalFrom_cons]
        cases b₂
        · have hstep3 : dfaQShift3Succ.step 3 (false, fun i ↦ Fin.ofNat 2 ((x i / 2) % 2)) =
              5 := rfl
          rw [hstep3, dfaQShift3Succ_evalFrom_five]
          simp [dfaQShift3Succ, hm, ofFoldBits_def]
        · have hstep3 : dfaQShift3Succ.step 3 (true, fun i ↦ Fin.ofNat 2 ((x i / 2) % 2)) =
              6 := rfl
          rw [hstep3, dfaQShift3Succ_evalFrom_six]
          simp [dfaQShift3Succ, hm, ofFoldBits_def]
    · have hstep : dfaQShift3Succ.step 2 (b₁, fun i ↦ Fin.ofNat 2 (x i % 2)) = 4 := by
        simp [dfaQShift3Succ, hm]
      rw [hstep]
      cases bs₁ with
      | nil => simp [dfaQShift3Succ, hm, ofFoldBits_def]
      | cons b₂ bs₂ =>
        rw [zipMulti_cons, DFA.evalFrom_cons]
        cases b₂
        · have hstep4 : dfaQShift3Succ.step 4 (false, fun i ↦ Fin.ofNat 2 ((x i / 2) % 2)) =
              6 := rfl
          rw [hstep4, dfaQShift3Succ_evalFrom_six]
          simp [dfaQShift3Succ, hm, ofFoldBits_def]
        · have hstep4 : dfaQShift3Succ.step 4 (true, fun i ↦ Fin.ofNat 2 ((x i / 2) % 2)) =
              5 := rfl
          rw [hstep4, dfaQShift3Succ_evalFrom_five]
          simp [dfaQShift3Succ, hm, ofFoldBits_def]

private lemma dfaQShift3Succ_evalFrom_one (bs : List Bool) (x : Fin 1 → ℕ)
    (hx : x 0 < 2 ^ bs.length) :
    dfaQShift3Succ.evalFrom 1 (zipMulti bs x) ∈ dfaQShift3Succ.accept ↔
      genQ (fun i ↦ ofFoldBits bs (i + 2)) (x 0 + 1) = 1 := by
  induction bs generalizing x with
  | nil =>
    have hx0 : x 0 = 0 := by have := hx; simp at this; omega
    simp [dfaQShift3Succ, hx0, ofFoldBits_def, regQ_four_mul_add_one 0]
  | cons b bs ih =>
    rw [zipMulti_cons, DFA.evalFrom_cons]
    have hx' : x 0 / 2 < 2 ^ bs.length := by rw [List.length_cons, pow_succ'] at hx; omega
    rcases Nat.mod_two_eq_zero_or_one (x 0) with hm | hm
    · have hstep : dfaQShift3Succ.step 1 (b, fun i ↦ Fin.ofNat 2 (x i % 2)) = 2 := by
        simp [dfaQShift3Succ, hm]
      have hx_eq : x 0 + 1 = 2 * (x 0 / 2) + 1 := by omega
      have hshift : (fun i ↦ ofFoldBits (b :: bs) (i + 2)) =
          fun i ↦ ofFoldBits bs (i + 1) := by
        ext i; exact ofFoldBits_cons b bs (i + 1)
      rw [hstep, dfaQShift3Succ_evalFrom_two bs (fun i ↦ x i / 2) hx', hx_eq, hshift]
    · have hstep : dfaQShift3Succ.step 1 (b, fun i ↦ Fin.ofNat 2 (x i % 2)) = 1 := by
        simp [dfaQShift3Succ, hm]
      have hx_eq : x 0 + 1 = 2 * (x 0 / 2 + 1) := by omega
      have hshift : (fun i ↦ ofFoldBits (b :: bs) (i + 2)) =
          fun i ↦ ofFoldBits bs (i + 1) := by
        ext i; exact ofFoldBits_cons b bs (i + 1)
      rw [hstep, ih (fun i ↦ x i / 2) hx', hx_eq, hshift, genQ_two_mul]

private lemma hasMultiTrackDFA_genQ_shift3_succ :
    HasMultiTrackDFA 1
      (fun fBits x ↦ x 0 % 2 = 1 ∧
        genQ (fun i ↦ ofFoldBits fBits (i + 3)) (x 0 / 2 + 1) = 1) := by
  refine HasMultiTrackDFA.of_dfa dfaQShift3Succ _ fun fBits x hx ↦ ?_
  rw [DFA.mem_accepts, DFA.eval]
  cases fBits with
  | nil =>
    have hx0 : x 0 = 0 := by have := hx 0; simp at this; omega
    simp [dfaQShift3Succ, hx0]
  | cons b bs =>
    rw [zipMulti_cons, DFA.evalFrom_cons]
    have hx0' : x 0 / 2 < 2 ^ bs.length := by have := hx 0; simp [pow_succ'] at this; omega
    rcases Nat.mod_two_eq_zero_or_one (x 0) with hm | hm
    · have hstep : dfaQShift3Succ.step 0 (b, fun i ↦ Fin.ofNat 2 (x i % 2)) = 6 := by
        simp [dfaQShift3Succ, hm]
      change dfaQShift3Succ.evalFrom (dfaQShift3Succ.step 0 (b, fun i ↦ Fin.ofNat 2 (x i % 2)))
          (zipMulti bs (fun i ↦ x i / 2)) ∈ dfaQShift3Succ.accept ↔ _
      rw [hstep, dfaQShift3Succ_evalFrom_six]
      simp [dfaQShift3Succ, hm]
    · have hstep : dfaQShift3Succ.step 0 (b, fun i ↦ Fin.ofNat 2 (x i % 2)) = 1 := by
        simp [dfaQShift3Succ, hm]
      change dfaQShift3Succ.evalFrom (dfaQShift3Succ.step 0 (b, fun i ↦ Fin.ofNat 2 (x i % 2)))
          (zipMulti bs (fun i ↦ x i / 2)) ∈ dfaQShift3Succ.accept ↔ _
      rw [hstep, dfaQShift3Succ_evalFrom_one bs (fun i ↦ x i / 2) hx0']
      have hshift : (fun i ↦ ofFoldBits (b :: bs) (i + 3)) =
          fun i ↦ ofFoldBits bs (i + 2) := by
        ext i; exact ofFoldBits_cons b bs (i + 2)
      rw [hshift]
      simp [hm]

private lemma genEps_odd_iff {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (r : ℕ) :
    genEps f (2 * r + 1) = 1 ↔
      ((f 0 = f 1 ∧ (genQ (fun i ↦ f (i + 3)) (r + 1) = 1 ↔ f 0 ≠ 1)) ∨
       (f 0 ≠ f 1 ∧ (genQ (fun i ↦ f (i + 3)) (r + 1) = 1 ↔ f 0 = 1))) := by
  have hd7 : genDPrime f (4 * (2 * r + 1) + 3) = if f 0 = f 1 then 0 else 1 := by
    have h := genDPrime_four_mul_add_three hf (2 * r + 1)
    simpa [show (2 * r + 1) % 2 = 1 by omega] using h
  have hq7 : genQ f (4 * (2 * r + 1) + 3) = if f 0 = -1 then 0 else 1 :=
    genQ_four_mul_add_three f (2 * r + 1)
  have hq8 : genQ f (4 * (2 * r + 2)) = genQ (fun i ↦ f (i + 3)) (r + 1) := by
    rw [show 4 * (2 * r + 2) = 2 * (2 * (2 * (r + 1))) by ring,
      genQ_two_mul, genQ_two_mul, genQ_two_mul]
  have hd8 : genDPrime f (4 * (2 * r + 2)) =
      if genQ (fun i ↦ f (i + 3)) (r + 1) = (if f 0 = -1 then 0 else 1) then 0 else 1 := by
    rw [genDPrime_def, genD_eq_sub f (by omega : 2 ≤ 4 * (2 * r + 2)),
      show 4 * (2 * r + 2) - 1 = 4 * (2 * r + 1) + 3 by omega, hq8, hq7]
    rcases genQ_eq_zero_or_one (fun i ↦ f (i + 3)) (r + 1) with hq | hq <;>
      rcases hf 0 with h0 | h0 <;> simp [hq, h0]
  rw [genEps_def, show 4 * (2 * r + 1 + 1) = 4 * (2 * r + 2) by ring, hd8, hd7]
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;>
    rcases genQ_eq_zero_or_one (fun i ↦ f (i + 3)) (r + 1) with hq | hq <;>
    simp [h0, h1, hq]

/-- `genEps (ofFoldBits fBits) (x 0) = 1` is multi-track DFA recognizable across all `fBits` and
`x 0 < 2 ^ fBits.length`. -/
theorem hasMultiTrackDFA_genEps_eq_one :
    HasMultiTrackDFA 1 (fun fBits x ↦ genEps (ofFoldBits fBits) (x 0) = 1) := by
  let h_r_odd : HasMultiTrackDFA 1
      (fun fBits x ↦ ∃ r : ℕ, r < 2 ^ fBits.length ∧
        (2 * r = x 0 ∧ ∃ s : ℕ, s < 2 ^ fBits.length ∧ 2 * s + 1 = r)) :=
    ((((HasMultiTrackDFA.linearEq 2 0 1 0).comap ![0, 1]).and
      (((HasMultiTrackDFA.linearEq 2 1 1 0).comap ![0, 1]).exists_lt
        |>.comap (fun _ ↦ 0 : Fin 1 → Fin 2)))
      |>.exists_lt).congr fun _ _ _ ↦ by simp
  let h_r_even : HasMultiTrackDFA 1
      (fun fBits x ↦ ∃ r : ℕ, r < 2 ^ fBits.length ∧
        (2 * r = x 0 ∧ ∃ s : ℕ, s < 2 ^ fBits.length ∧ 2 * s = r)) :=
    ((((HasMultiTrackDFA.linearEq 2 0 1 0).comap ![0, 1]).and
      (((HasMultiTrackDFA.linearEq 2 0 1 0).comap ![0, 1]).exists_lt
        |>.comap (fun _ ↦ 0 : Fin 1 → Fin 2)))
      |>.exists_lt).congr fun _ _ _ ↦ by simp
  have h_f12 := hasMultiTrackDFA_foldBit_eq_foldBit 1 1 2
  have h_f01 := hasMultiTrackDFA_foldBit_eq_foldBit 1 0 1
  have h_f0 := hasMultiTrackDFA_foldBit_eq_one 1 0
  have h_shift := hasMultiTrackDFA_genQ_shift3_succ
  have h_even := (h_f12.and h_r_odd).or (h_f12.not.and h_r_even)
  have h_odd :=
    (h_f01.and (h_shift.iff h_f0.not)).or (h_f01.not.and (h_shift.iff h_f0))
  have h_mod0 : HasMultiTrackDFA 1 (fun fBits x ↦ ∃ r < 2 ^ fBits.length, 2 * r = x 0) :=
    (((HasMultiTrackDFA.linearEq 2 0 1 0).comap ![0, 1]).exists_lt).congr fun _ _ _ ↦ by simp
  have h_comb := (h_mod0.and h_even).or (h_mod0.not.and h_odd)
  refine h_comb.congr fun fBits x hx ↦ ?_
  have hx0 := hx 0
  rcases Nat.even_or_odd' (x 0) with ⟨r, hr | hr⟩
  · have hm : ∃ r' < 2 ^ fBits.length, 2 * r' = 2 * r := ⟨r, by omega, rfl⟩
    rw [hr, genEps_two_mul (ofFoldBits_mem fBits) r]
    simp only [hm, true_and, not_true_eq_false, false_and, or_false]
    have h12 : (∃ r' < 2 ^ fBits.length, 2 * r' = 2 * r ∧ ∃ s < 2 ^ fBits.length, 2 * s + 1 = r') ↔
        r % 2 = 1 := by
      constructor
      · rintro ⟨r', _, heq, s, _, hs⟩; omega
      · intro hrm
        refine ⟨r, by omega, rfl, r / 2, by omega, by omega⟩
    have h12' : (∃ r' < 2 ^ fBits.length, 2 * r' = 2 * r ∧ ∃ s < 2 ^ fBits.length, 2 * s = r') ↔
        r % 2 = 0 := by
      constructor
      · rintro ⟨r', _, heq, s, _, hs⟩; omega
      · intro hrm
        refine ⟨r, by omega, rfl, r / 2, by omega, by omega⟩
    rw [h12, h12']
    rcases Nat.mod_two_eq_zero_or_one r with hrm | hrm <;>
      by_cases hf12 : ofFoldBits fBits 1 = ofFoldBits fBits 2 <;>
      simp [hrm, hf12]
  · have hm : ¬ ∃ r' < 2 ^ fBits.length, 2 * r' = 2 * r + 1 := by
      rintro ⟨r', _, heq⟩; omega
    have hq_div : (2 * r + 1) / 2 = r := by omega
    have hx_mod : (2 * r + 1) % 2 = 1 := by omega
    rw [hr, genEps_odd_iff (ofFoldBits_mem fBits) r]
    simp only [hm, false_and, not_false_eq_true, true_and, false_or, hx_mod, hq_div]

/-! ### 5. Universal DFAO and Synchronized DFA Extraction -/

/-- Extracts a single finite `TauCeti.DFAO (Bool × Fin 2) (Fin N) α` from finite-range unary
multi-track DFA recognizers, evaluating `a fBits n` simultaneously over all `fBits` and
`n < 2 ^ fBits.length`. -/
theorem hasMultiTrackDFA_to_dfao {α : Type*} {K : ℕ} [NeZero K]
    (a : List Bool → ℕ → α) (val : Fin K → α)
    (hval : ∀ fBits n, n < 2 ^ fBits.length → ∃ j : Fin K, a fBits n = val j)
    (hdfa : ∀ j : Fin K, HasMultiTrackDFA 1 (fun fBits x ↦ a fBits (x 0) = val j)) :
    ∃ (N : ℕ) (M : TauCeti.DFAO (Bool × Fin 2) (Fin N) α),
      ∀ (fBits : List Bool) (n : ℕ), n < 2 ^ fBits.length →
        M.output (M.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length))) =
          a fBits n := by
  classical
  choose Ns Ms hMs using hdfa
  let Q := (j : Fin K) → Fin (Ns j)
  let M_prod : TauCeti.DFAO (Bool × Fin 2) Q α :=
    { step := fun s p j ↦ (Ms j).step (s j) (p.1, fun _ ↦ p.2)
      start := fun j ↦ (Ms j).start
      output := fun s ↦
        match (List.finRange K).find? (fun j ↦ decide (s j ∈ (Ms j).accept)) with
        | some j => val j
        | none => val 0 }
  have heval : ∀ (w : List (Bool × Fin 2)) (s : Q) (j : Fin K),
      M_prod.evalFrom s w j = (Ms j).evalFrom (s j) (w.map fun p ↦ (p.1, fun _ ↦ p.2)) := by
    intro w
    induction w with
    | nil =>
      intro s j
      rw [TauCeti.DFAO.evalFrom_nil, List.map_nil, DFA.evalFrom_nil]
    | cons p w ih =>
      intro s j
      rw [TauCeti.DFAO.evalFrom_cons, List.map_cons, DFA.evalFrom_cons]
      exact ih (M_prod.step s p) j
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let M : TauCeti.DFAO (Bool × Fin 2) (Fin N) α :=
    { step := fun s p ↦ e (M_prod.step (e.symm s) p)
      start := e M_prod.start
      output := fun s ↦ M_prod.output (e.symm s) }
  have heval_e : ∀ (w : List (Bool × Fin 2)) (s : Q),
      M.evalFrom (e s) w = e (M_prod.evalFrom s w) := by
    intro w
    induction w with
    | nil => intro s; rw [TauCeti.DFAO.evalFrom_nil, TauCeti.DFAO.evalFrom_nil]
    | cons p w ih =>
      intro s
      rw [TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons]
      have hstep : M.step (e s) p = e (M_prod.step s p) := by simp [M]
      rw [hstep, ih]
  refine ⟨N, M, fun fBits n hn ↦ ?_⟩
  have hzip_map : ∀ (bs : List Bool) (x : Fin 1 → ℕ),
      (zipMulti bs x).map (fun p ↦ (p.1, fun _ : Fin 1 ↦ p.2 0)) = zipMulti bs x := by
    intro bs
    induction bs with
    | nil => intro x; rfl
    | cons b bs ih =>
      intro x
      simp only [zipMulti_cons, List.map_cons]
      refine congrArg₂ List.cons ?_ (ih (fun i ↦ x i / 2))
      exact Prod.ext rfl (funext fun i ↦ by fin_cases i; rfl)
  have h1 : (zipMulti fBits ![n]).map (fun p ↦ (p.1, p.2 0)) =
      fBits.zip (Computability.paddedDigits 2 n fBits.length) :=
    zipMulti_one_eq_zip_paddedDigits fBits ![n] hn
  have hzip_prod : ((fBits.zip (Computability.paddedDigits 2 n fBits.length)).map
      fun p ↦ (p.1, fun _ : Fin 1 ↦ p.2)) = zipMulti fBits ![n] := by
    rw [← h1, List.map_map]
    exact hzip_map fBits ![n]
  have heval_w : M.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length)) =
      e (M_prod.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length))) := by
    rw [TauCeti.DFAO.eval_eq_evalFrom, TauCeti.DFAO.eval_eq_evalFrom]
    exact heval_e _ M_prod.start
  rw [heval_w]
  dsimp only [M]
  rw [e.symm_apply_apply]
  have hcoord : ∀ j : Fin K,
      M_prod.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length)) j ∈ (Ms j).accept ↔
        a fBits n = val j := by
    intro j
    rw [TauCeti.DFAO.eval_eq_evalFrom, heval, hzip_prod, ← DFA.eval, ← DFA.mem_accepts]
    exact hMs j fBits ![n] (fun i ↦ by fin_cases i; exact hn)
  dsimp only [M_prod]
  rcases hfind : (List.finRange K).find?
      (fun j ↦ decide (M_prod.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length)) j ∈
        (Ms j).accept)) with _ | j₀
  · obtain ⟨j, hj⟩ := hval fBits n hn
    have hmem : j ∈ List.finRange K := List.mem_finRange j
    have hnone := List.find?_eq_none.mp hfind j hmem
    have hacc : M_prod.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length)) j ∈
        (Ms j).accept := (hcoord j).mpr hj
    simp [hacc] at hnone
  · have hsat : M_prod.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length)) j₀ ∈
        (Ms j₀).accept := by
      have := List.find?_some hfind
      simpa using this
    exact ((hcoord j₀).mp hsat).symm

/-- Extracts a single finite synchronized `DFA (Bool × Fin 2 × Fin 2) (Fin N)` from a `2`-track
graph recognizer, accepting `fBits.zip (pairedDigits 2 n y fBits.length)` if and only if
`y = a fBits n` for all `n, y < 2 ^ fBits.length`. -/
theorem hasMultiTrackDFA_to_paired_dfa (a : List Bool → ℕ → ℕ)
    (h : HasMultiTrackDFA 2 (fun fBits x ↦ x 1 = a fBits (x 0))) :
    ∃ (N : ℕ) (M : DFA (Bool × Fin 2 × Fin 2) (Fin N)),
      ∀ (fBits : List Bool) (n y : ℕ), n < 2 ^ fBits.length → y < 2 ^ fBits.length →
        (fBits.zip (Computability.pairedDigits 2 n y fBits.length) ∈ M.accepts ↔
          y = a fBits n) := by
  obtain ⟨N, M₀, hM₀⟩ := h
  let M : DFA (Bool × Fin 2 × Fin 2) (Fin N) :=
    M₀.comap fun p ↦ (p.1, ![p.2.1, p.2.2])
  refine ⟨N, M, fun fBits n y hn hy ↦ ?_⟩
  rw [mem_accepts_comap]
  have h2 : (zipMulti fBits ![n, y]).map (fun p ↦ (p.1, (p.2 0, p.2 1))) =
      fBits.zip (Computability.pairedDigits 2 n y fBits.length) := by
    simpa using zipMulti_two_eq_zip_pairedDigits fBits ![n, y] hn hy
  have hmap : (fBits.zip (Computability.pairedDigits 2 n y fBits.length)).map
      (fun p ↦ (p.1, ![p.2.1, p.2.2])) = zipMulti fBits ![n, y] := by
    rw [← h2, List.map_map]
    have h_id : ((fun p : Bool × (Fin 2 → Fin 2) ↦ (p.1, ![p.2 0, p.2 1])) :
        Bool × (Fin 2 → Fin 2) → Bool × (Fin 2 → Fin 2)) = id := by
      funext p
      refine Prod.ext rfl (funext fun i ↦ ?_)
      fin_cases i <;> rfl
    change (zipMulti fBits ![n, y]).map
        (fun p ↦ (p.1, ![p.2 0, p.2 1])) = zipMulti fBits ![n, y]
    rw [h_id, List.map_id]
  rw [hmap]
  refine hM₀ fBits ![n, y] fun i ↦ ?_
  fin_cases i <;> assumption

end Papers.arxiv_2501_00784
