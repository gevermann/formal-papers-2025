module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Martínez-Montejano, Héctor Méndez,
   Yajaida N. Velázquez-Inzunza, "The hyperspace {\omega}(f) when f is a transitive dendrite
   mapping", arXiv:2502.02778, https://arxiv.org/abs/2502.02778v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic Rationals in $(0, 1)$, Subsequences, and Sequence $\omega$-Limit Sets

This module formalizes the opening definitions and Remark~4.1 of Section~4 of `arXiv:2502.02778`
(`main.tex:368-387`):

- `Papers.arxiv_2502_02778.seqOmegaLimit`: the $\omega$-limit set $\omega(\{e_n\})$ of a real
  sequence in $[0, 1]$ along strictly increasing index subsequences.
- `Papers.arxiv_2502_02778.dyadicSeq`: the enumeration
  $\Gamma = \{a_n\} = \{1/2, 1/4, 3/4, 1/8, 3/8, 5/8, 7/8, 1/16, \dots\}$ of all dyadic rationals in
  $(0, 1)$, together with its dyadic level `dyadicExp` and odd numerator `dyadicOddNum`.
- `Papers.arxiv_2502_02778.dyadicSubseq`: for each $r \in (0, 1]$, the subsequence
  $\{b_k\} = [0, r] \cap \Gamma$ in increasing index order.
- `Papers.arxiv_2502_02778.seqOmegaLimit_dyadicSeq` and
  `Papers.arxiv_2502_02778.seqOmegaLimit_dyadicSubseq`: Remark~4.1 ($\omega(\{a_n\}) = [0, 1]$
  and $\omega(\{b_k\}) = [0, r]$).

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Sequence $\omega$-limit set (`main.tex:369-372`):
  `Papers.arxiv_2502_02778.seqOmegaLimit`.
- Dyadic sequence $\Gamma = \{a_n\}$ and $[0, r] \cap \Gamma = \{b_k\}$ (`main.tex:374-379`):
  `Papers.arxiv_2502_02778.dyadicExp`, `Papers.arxiv_2502_02778.dyadicIndex`,
  `Papers.arxiv_2502_02778.dyadicOddNum`, `Papers.arxiv_2502_02778.dyadicSeq`,
  `Papers.arxiv_2502_02778.dyadicSubseqIdx`, `Papers.arxiv_2502_02778.dyadicSubseq`.
- Remark 4.1 (`main.tex:381-387`):
  `Papers.arxiv_2502_02778.seqOmegaLimit_dyadicSeq`,
  `Papers.arxiv_2502_02778.seqOmegaLimit_dyadicSubseq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Filter Topology

section SequenceOmegaLimit

/-- The $\omega$-limit set $\omega(\{e_n\}) \subseteq [0, 1]$ of a sequence $e : \mathbb{N} \to
\mathbb{R}$, consisting of all limits of subsequences $e \circ \varphi$ with $\varphi$ strictly
increasing. -/
def seqOmegaLimit (e : ℕ → ℝ) : Set ℝ :=
  {y ∈ Set.Icc (0 : ℝ) 1 |
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (e ∘ φ) atTop (nhds y)}

lemma seqOmegaLimit_def (e : ℕ → ℝ) :
    seqOmegaLimit e =
      {y ∈ Set.Icc (0 : ℝ) 1 |
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (e ∘ φ) atTop (nhds y)} :=
  (rfl)

@[simp, grind =]
lemma mem_seqOmegaLimit_iff {e : ℕ → ℝ} {y : ℝ} :
    y ∈ seqOmegaLimit e ↔
      y ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (e ∘ φ) atTop (nhds y) :=
  Iff.rfl

end SequenceOmegaLimit

section DyadicSequence

/-- Dyadic denominator exponent $l = \lfloor \log_2(n + 1) \rfloor + 1 \ge 1$ of the $n$-th
term ($0$-indexed) of $\Gamma$. -/
def dyadicExp (n : ℕ) : ℕ := Nat.log 2 (n + 1) + 1

lemma dyadicExp_def (n : ℕ) : dyadicExp n = Nat.log 2 (n + 1) + 1 := (rfl)

lemma one_le_dyadicExp (n : ℕ) : 1 ≤ dyadicExp n := Nat.le_add_left 1 _

/-- Offset $j = (n + 1) - 2^{l - 1} \in \{0, \dots, 2^{l-1} - 1\}$ within level $l$. -/
def dyadicIndex (n : ℕ) : ℕ := n + 1 - 2 ^ Nat.log 2 (n + 1)

lemma dyadicIndex_def (n : ℕ) : dyadicIndex n = n + 1 - 2 ^ Nat.log 2 (n + 1) := (rfl)

lemma dyadicIndex_lt (n : ℕ) : dyadicIndex n < 2 ^ (dyadicExp n - 1) := by
  have h1 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hpow : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 h1
  have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  have hpow2 : 2 ^ (Nat.log 2 (n + 1) + 1) = 2 ^ Nat.log 2 (n + 1) + 2 ^ Nat.log 2 (n + 1) := by
    rw [pow_succ, mul_two]
  rw [dyadicIndex_def, dyadicExp_def, Nat.add_sub_cancel]
  omega

lemma two_pow_add_dyadicIndex (n : ℕ) : 2 ^ (dyadicExp n - 1) + dyadicIndex n = n + 1 := by
  have hpow : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  rw [dyadicExp_def, Nat.add_sub_cancel, dyadicIndex_def]
  exact Nat.add_sub_cancel' hpow

/-- Odd numerator $2 j + 1 \in \{1, 3, \dots, 2^l - 1\}$ of the $n$-th dyadic rational. -/
def dyadicOddNum (n : ℕ) : ℕ := 2 * dyadicIndex n + 1

lemma dyadicOddNum_def (n : ℕ) : dyadicOddNum n = 2 * dyadicIndex n + 1 := (rfl)

lemma odd_dyadicOddNum (n : ℕ) : Odd (dyadicOddNum n) :=
  ⟨dyadicIndex n, by rw [dyadicOddNum_def]⟩

lemma one_le_dyadicOddNum (n : ℕ) : 1 ≤ dyadicOddNum n := by
  rw [dyadicOddNum_def]; omega

lemma dyadicOddNum_lt (n : ℕ) : dyadicOddNum n < 2 ^ dyadicExp n := by
  have hlt := dyadicIndex_lt n
  rw [dyadicOddNum_def, dyadicExp_def, pow_succ']
  rw [dyadicExp_def, Nat.add_sub_cancel] at hlt
  omega

/-- The dyadic rational sequence $\Gamma = \{a_n\}_{n \ge 0} = \{1/2, 1/4, 3/4, 1/8, \dots\}$
in $(0, 1)$ ($0$-indexed: $a_{n+1}$ in the paper corresponds to `dyadicSeq n`). -/
noncomputable def dyadicSeq (n : ℕ) : ℝ :=
  (dyadicOddNum n : ℝ) / (2 : ℝ) ^ (dyadicExp n)

lemma dyadicSeq_def (n : ℕ) :
    dyadicSeq n = (dyadicOddNum n : ℝ) / (2 : ℝ) ^ (dyadicExp n) :=
  (rfl)

lemma dyadicSeq_zero : dyadicSeq 0 = 1 / 2 := by
  rw [dyadicSeq_def, dyadicOddNum_def, dyadicIndex_def, dyadicExp_def]
  norm_num

lemma dyadicSeq_one : dyadicSeq 1 = 1 / 4 := by
  rw [dyadicSeq_def, dyadicOddNum_def, dyadicIndex_def, dyadicExp_def]
  have hlog : Nat.log 2 2 = 1 := by decide
  rw [hlog]
  norm_num

lemma dyadicSeq_two : dyadicSeq 2 = 3 / 4 := by
  rw [dyadicSeq_def, dyadicOddNum_def, dyadicIndex_def, dyadicExp_def]
  have hlog : Nat.log 2 3 = 1 := by decide
  rw [hlog]
  norm_num

lemma dyadicSeq_mem_Ioo (n : ℕ) : dyadicSeq n ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [dyadicSeq_def, mem_Ioo]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ dyadicExp n := by positivity
  have hnum_pos : (0 : ℝ) < (dyadicOddNum n : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_ne_zero (by have := one_le_dyadicOddNum n; omega))
  have hnum_lt : (dyadicOddNum n : ℝ) < (2 : ℝ) ^ dyadicExp n := by
    exact_mod_cast dyadicOddNum_lt n
  exact ⟨div_pos hnum_pos hpos, (div_lt_one hpos).mpr hnum_lt⟩

lemma dyadicSeq_pos (n : ℕ) : 0 < dyadicSeq n := (dyadicSeq_mem_Ioo n).1

lemma dyadicSeq_lt_one (n : ℕ) : dyadicSeq n < 1 := (dyadicSeq_mem_Ioo n).2

private lemma odd_mul_pow_eq_odd_mul_pow {k₁ k₂ e₁ e₂ : ℕ} (hk₁ : Odd k₁) (hk₂ : Odd k₂)
    (heq : (k₁ : ℝ) / (2 : ℝ) ^ e₁ = (k₂ : ℝ) / (2 : ℝ) ^ e₂) :
    k₁ = k₂ ∧ e₁ = e₂ := by
  have hp₁ : (0 : ℝ) < (2 : ℝ) ^ e₁ := by positivity
  have hp₂ : (0 : ℝ) < (2 : ℝ) ^ e₂ := by positivity
  have hmulR : (k₁ : ℝ) * (2 : ℝ) ^ e₂ = (k₂ : ℝ) * (2 : ℝ) ^ e₁ := by
    rw [div_eq_div_iff hp₁.ne' hp₂.ne'] at heq
    exact heq
  have hmul : k₁ * 2 ^ e₂ = k₂ * 2 ^ e₁ := by exact_mod_cast hmulR
  have he_eq : e₁ = e₂ := by
    rcases lt_trichotomy e₁ e₂ with hlt | heq' | hgt
    · have hdvd : 2 ∣ k₁ * 2 ^ e₂ :=
        dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k₁
      rw [hmul] at hdvd
      have hdvd' : 2 ∣ k₂ * 2 ^ e₁ := hdvd
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      have hmul2 : k₁ * (2 ^ e₁ * 2 ^ (d + 1)) = k₂ * 2 ^ e₁ := by
        simpa [hd, pow_add, mul_assoc] using hmul
      have hcancel : k₁ * 2 ^ (d + 1) = k₂ := by
        have hpos : 0 < 2 ^ e₁ := Nat.pow_pos (by norm_num)
        exact Nat.eq_of_mul_eq_mul_right hpos (by nlinarith)
      have heven : Even k₂ := by
        rw [← hcancel, pow_succ']
        exact ⟨k₁ * 2 ^ d, by ring⟩
      exact absurd heven (Nat.not_even_iff_odd.mpr hk₂)
    · exact heq'
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
      have hmul2 : k₁ * 2 ^ e₂ = k₂ * (2 ^ e₂ * 2 ^ (d + 1)) := by
        simpa [hd, pow_add, mul_assoc] using hmul
      have hcancel : k₁ = k₂ * 2 ^ (d + 1) := by
        have hpos : 0 < 2 ^ e₂ := Nat.pow_pos (by norm_num)
        exact Nat.eq_of_mul_eq_mul_right hpos (by nlinarith)
      have heven : Even k₁ := by
        rw [hcancel, pow_succ']
        exact ⟨k₂ * 2 ^ d, by ring⟩
      exact absurd heven (Nat.not_even_iff_odd.mpr hk₁)
  subst he_eq
  refine ⟨?_, rfl⟩
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by norm_num)) hmul

/-- Uniqueness of reduced dyadic representation `(2 * j + 1) / 2 ^ l` for terms of `dyadicSeq`. -/
theorem dyadicExp_eq_of_eq_odd_div_pow {n l k : ℕ} (hk : Odd k)
    (heq : dyadicSeq n = (k : ℝ) / (2 : ℝ) ^ l) :
    dyadicOddNum n = k ∧ dyadicExp n = l :=
  odd_mul_pow_eq_odd_mul_pow (odd_dyadicOddNum n) hk (by simpa [dyadicSeq_def] using heq)

/-- Every dyadic rational in `(0, 1)` of the form `(2 * j + 1) / 2 ^ l` (`1 ≤ l`,
`j < 2 ^ (l - 1)`) appears in `dyadicSeq`. -/
theorem exists_dyadicSeq_eq_odd_div_pow {l j : ℕ} (hl : 1 ≤ l) (hj : j < 2 ^ (l - 1)) :
    ∃ n : ℕ, dyadicSeq n = (2 * (j : ℝ) + 1) / (2 : ℝ) ^ l ∧
      dyadicExp n = l ∧ 2 ^ (l - 1) ≤ n + 1 := by
  let n : ℕ := 2 ^ (l - 1) + j - 1
  have hge1 : 1 ≤ 2 ^ (l - 1) := Nat.one_le_pow (l - 1) 2 (by norm_num)
  have hn1 : n + 1 = 2 ^ (l - 1) + j := by omega
  have hlo : 2 ^ (l - 1) ≤ n + 1 := by omega
  have hhi : n + 1 < 2 ^ l := by
    calc n + 1 = 2 ^ (l - 1) + j := hn1
      _ < 2 ^ (l - 1) + 2 ^ (l - 1) := by gcongr
      _ = 2 ^ ((l - 1) + 1) := by rw [pow_succ, mul_two]
      _ = 2 ^ l := by congr 1; omega
  have hlog : Nat.log 2 (n + 1) = l - 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero n) (by
        rw [Nat.succ_eq_add_one, show (l - 1) + 1 = l by omega]
        exact hhi))
    · exact Nat.le_log_of_pow_le (by norm_num) hlo
  have hexp : dyadicExp n = l := by rw [dyadicExp_def, hlog]; omega
  have hidx : dyadicIndex n = j := by
    rw [dyadicIndex_def, hlog, hn1]
    exact Nat.add_sub_cancel_left _ j
  refine ⟨n, ?_, hexp, hlo⟩
  rw [dyadicSeq_def, dyadicOddNum_def, hidx, hexp]
  push_cast
  ring

/-- Every `dyadicSeq` value uniquely determines its index `n`. -/
theorem dyadicSeq_injective : Function.Injective dyadicSeq := by
  intro n₁ n₂ h
  obtain ⟨hodd, hexp⟩ := odd_mul_pow_eq_odd_mul_pow (odd_dyadicOddNum n₁) (odd_dyadicOddNum n₂)
    (by simpa [dyadicSeq_def] using h)
  have hidx : dyadicIndex n₁ = dyadicIndex n₂ := by
    rw [dyadicOddNum_def, dyadicOddNum_def] at hodd
    omega
  have hn := two_pow_add_dyadicIndex n₁
  rw [hexp, hidx, two_pow_add_dyadicIndex n₂] at hn
  omega

end DyadicSequence

section DyadicSubsequenceAndRemark41

/-- Predicate selecting the subsequence $\{b_k\} = [0, r] \cap \Gamma$ of `dyadicSeq`. -/
def dyadicSubseqPred (r : ℝ) (n : ℕ) : Prop := dyadicSeq n ≤ r

lemma dyadicSubseqPred_def (r : ℝ) (n : ℕ) : dyadicSubseqPred r n = (dyadicSeq n ≤ r) := (rfl)

lemma infinite_dyadicSubseqPred {r : ℝ} (hr0 : 0 < r) :
    (Set.ofPred (dyadicSubseqPred r)).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr0 (by norm_num : (1 / 2 : ℝ) < 1)
  let l : ℕ := max (m + 1) (N + 2)
  have hl1 : 1 ≤ l := by omega
  have hm_le : m + 1 ≤ l := le_max_left _ _
  have hN_le : N + 2 ≤ l := le_max_right _ _
  obtain ⟨n, hn_eq, -, hn_lo⟩ :=
    exists_dyadicSeq_eq_odd_div_pow (l := l) (j := 0) hl1 (Nat.pow_pos (by norm_num))
  have hlt_pow : (1 : ℝ) / (2 : ℝ) ^ l < r := by
    have hpow_le : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa [one_div, inv_pow] using hpow_le.trans_lt hm
  have hn_pred : dyadicSubseqPred r n := by
    rw [dyadicSubseqPred_def, hn_eq]
    simpa using hlt_pow.le
  have hN_lt_n : N < n := by
    have hpow_gt : N + 1 < 2 ^ (l - 1) := by
      have : l - 1 ≥ N + 1 := by omega
      exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) this)
    omega
  exact ⟨n, hn_pred, hN_lt_n⟩

/-- Strictly increasing indices `n_k` defining $\{b_k = a_{n_k}\} = [0, r] \cap \Gamma$. -/
noncomputable def dyadicSubseqIdx (r : ℝ) (k : ℕ) : ℕ := Nat.nth (dyadicSubseqPred r) k

/-- The subsequence $\{b_k\} = [0, r] \cap \Gamma$ in increasing index order. -/
noncomputable def dyadicSubseq (r : ℝ) (k : ℕ) : ℝ := dyadicSeq (dyadicSubseqIdx r k)

lemma dyadicSubseqIdx_def (r : ℝ) (k : ℕ) :
    dyadicSubseqIdx r k = Nat.nth (dyadicSubseqPred r) k :=
  (rfl)

lemma dyadicSubseq_def (r : ℝ) (k : ℕ) :
    dyadicSubseq r k = dyadicSeq (dyadicSubseqIdx r k) :=
  (rfl)

lemma strictMono_dyadicSubseqIdx {r : ℝ} (hr0 : 0 < r) : StrictMono (dyadicSubseqIdx r) :=
  Nat.nth_strictMono (infinite_dyadicSubseqPred hr0)

lemma dyadicSubseq_le {r : ℝ} (hr0 : 0 < r) (k : ℕ) : dyadicSubseq r k ≤ r :=
  Nat.nth_mem_of_infinite (infinite_dyadicSubseqPred hr0) k

lemma dyadicSubseq_pos (r : ℝ) (k : ℕ) : 0 < dyadicSubseq r k :=
  dyadicSeq_pos _

lemma dyadicSubseq_lt_one (r : ℝ) (k : ℕ) : dyadicSubseq r k < 1 :=
  dyadicSeq_lt_one _

lemma exists_dyadicSubseqIdx_eq {r : ℝ} {n : ℕ} (hn : dyadicSeq n ≤ r) :
    ∃ k : ℕ, dyadicSubseqIdx r k = n := by
  classical
  exact ⟨Nat.count (dyadicSubseqPred r) n,
    Nat.nth_count (p := dyadicSubseqPred r) hn⟩

lemma dyadicSubseq_injective {r : ℝ} (hr0 : 0 < r) :
    Function.Injective (dyadicSubseq r) :=
  dyadicSeq_injective.comp (strictMono_dyadicSubseqIdx hr0).injective

private lemma exists_dyadicSubseq_close {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hyr : y ≤ r) (M k : ℕ) :
    ∃ i : ℕ, M < i ∧ |dyadicSubseq r i - y| ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr0 (by norm_num : (1 / 2 : ℝ) < 1)
  let l : ℕ := max (max (m + 1) (k + 2)) (dyadicSubseqIdx r M + 2)
  have hl1 : 1 ≤ l := by omega
  have hm_lt : (1 : ℝ) / (2 : ℝ) ^ l < r := by
    have hpow : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa [one_div, inv_pow] using hpow.trans_lt hm
  have hk_le : (1 : ℝ) / (2 : ℝ) ^ (l - 1) ≤ (1 / 2 : ℝ) ^ k := by
    have hpow : (1 / 2 : ℝ) ^ (l - 1) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa [one_div, inv_pow] using hpow
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have hex_n : ∃ n : ℕ, dyadicSeq n ≤ r ∧ 2 ^ (l - 1) ≤ n + 1 ∧
      |dyadicSeq n - y| ≤ (1 : ℝ) / (2 : ℝ) ^ (l - 1) := by
    by_cases hy_small : y < (1 : ℝ) / (2 : ℝ) ^ l
    · obtain ⟨n, hn_eq, -, hn_lo⟩ :=
        exists_dyadicSeq_eq_odd_div_pow (l := l) (j := 0) hl1 (Nat.pow_pos (by norm_num))
      have hn_val : dyadicSeq n = 1 / (2 : ℝ) ^ l := by simpa using hn_eq
      refine ⟨n, hn_val.symm ▸ hm_lt.le, hn_lo, ?_⟩
      rw [hn_val, abs_of_nonneg (by linarith)]
      have h12 : (1 : ℝ) / (2 : ℝ) ^ l ≤ (1 : ℝ) / (2 : ℝ) ^ (l - 1) := by
        have : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ (l - 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le l 1)
        simpa [one_div, inv_pow] using this
      linarith
    · rw [not_lt] at hy_small
      let t : ℝ := (y * (2 : ℝ) ^ l - 1) / 2
      have ht0 : 0 ≤ t := by
        have hmul : 1 ≤ y * (2 : ℝ) ^ l := (div_le_iff₀ h2l_pos).mp (by simpa using hy_small)
        dsimp [t]; linarith
      let j₀ : ℕ := Nat.floor t
      let j : ℕ := min j₀ (2 ^ (l - 1) - 1)
      have hj_lt : j < 2 ^ (l - 1) :=
        lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pow_pos (by norm_num)) zero_lt_one)
      obtain ⟨n, hn_eq, -, hn_lo⟩ := exists_dyadicSeq_eq_odd_div_pow hl1 hj_lt
      have h2j_le_y : dyadicSeq n ≤ y := by
        rw [hn_eq, div_le_iff₀ h2l_pos]
        have hj_le : (j : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast min_le_left j₀ (2 ^ (l - 1) - 1)
        have hj0_le : (j₀ : ℝ) ≤ t := Nat.floor_le ht0
        have hlin : (j : ℝ) ≤ (y * (2 : ℝ) ^ l - 1) / 2 := hj_le.trans hj0_le
        linarith
      have hy_sub_le : y - dyadicSeq n ≤ 1 / (2 : ℝ) ^ (l - 1) := by
        have hl_pow : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
          have hl_eq : l = (l - 1) + 1 := by omega
          conv_lhs => rw [hl_eq, pow_succ']
        by_cases hj_top : j₀ ≤ 2 ^ (l - 1) - 1
        · have hj_eq : j = j₀ := min_eq_left hj_top
          have hlt_j : t < (j : ℝ) + 1 := hj_eq ▸ Nat.lt_floor_add_one t
          have hmul_lt : y * (2 : ℝ) ^ l < 2 * (j : ℝ) + 3 := by
            dsimp [t] at hlt_j; linarith
          rw [hn_eq]
          have hdiv_lt : y - (2 * (j : ℝ) + 1) / (2 : ℝ) ^ l < 2 / (2 : ℝ) ^ l := by
            rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2l_pos]
            linarith
          have hpow_eq : (2 : ℝ) / (2 : ℝ) ^ l = 1 / (2 : ℝ) ^ (l - 1) := by
            rw [hl_pow]; field_simp
          linarith
        · have hj_eq : j = 2 ^ (l - 1) - 1 := min_eq_right (by omega)
          have hge1 : 1 ≤ 2 ^ (l - 1) := Nat.one_le_pow (l - 1) 2 (by norm_num)
          have hj_real : (j : ℝ) = (2 : ℝ) ^ (l - 1) - 1 := by
            rw [hj_eq, Nat.cast_sub hge1]; push_cast; rfl
          have hnum_eq : 2 * (j : ℝ) + 1 = (2 : ℝ) ^ l - 1 := by rw [hj_real, hl_pow]; ring
          rw [hn_eq, hnum_eq]
          have h12 : (1 : ℝ) / (2 : ℝ) ^ l ≤ 1 / (2 : ℝ) ^ (l - 1) := by
            have : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ (l - 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le l 1)
            simpa [one_div, inv_pow] using this
          have hy1 : y ≤ 1 := hyr.trans hr1
          have hsub_le : y - ((2 : ℝ) ^ l - 1) / (2 : ℝ) ^ l ≤ 1 / (2 : ℝ) ^ l := by
            rw [sub_div, div_self h2l_pos.ne']
            linarith
          exact hsub_le.trans h12
      refine ⟨n, h2j_le_y.trans hyr, hn_lo, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr h2j_le_y), neg_sub]
      exact hy_sub_le
  obtain ⟨n, hn_le_r, hn_lo, hn_close⟩ := hex_n
  obtain ⟨i, hi_eq⟩ := exists_dyadicSubseqIdx_eq hn_le_r
  have hM_lt_n : dyadicSubseqIdx r M < n := by
    have hpow_gt : dyadicSubseqIdx r M + 1 < 2 ^ (l - 1) := by
      have : dyadicSubseqIdx r M + 1 ≤ l - 1 := by omega
      exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) this)
    omega
  have hM_lt_i : M < i := by
    rw [← hi_eq] at hM_lt_n
    by_contra hle
    exact (not_lt.mpr ((strictMono_dyadicSubseqIdx hr0).monotone (not_lt.mp hle))) hM_lt_n
  exact ⟨i, hM_lt_i, by rw [dyadicSubseq_def, hi_eq]; exact hn_close.trans hk_le⟩

/-- **Remark 4.1(ii)**: for every $r \in (0, 1]$, $\omega(\{b_k\}) = [0, r]$. -/
theorem seqOmegaLimit_dyadicSubseq {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    seqOmegaLimit (dyadicSubseq r) = Set.Icc (0 : ℝ) r := by
  ext y
  rw [mem_seqOmegaLimit_iff]
  constructor
  · rintro ⟨hyI, φ, -, hlim⟩
    have hy0 : 0 ≤ y := hyI.1
    have hyr : y ≤ r :=
      le_of_tendsto hlim (Eventually.of_forall fun k ↦ dyadicSubseq_le hr0 (φ k))
    exact ⟨hy0, hyr⟩
  · rintro ⟨hy0, hyr⟩
    refine ⟨⟨hy0, hyr.trans hr1⟩, ?_⟩
    let step : ℕ → ℕ → ℕ := fun k prev ↦
      Classical.choose (exists_dyadicSubseq_close hr0 hr1 hy0 hyr prev (k + 1))
    let φ : ℕ → ℕ := Nat.rec (step 0 0) (fun k prev ↦ step (k + 1) prev)
    have hstep_gt : ∀ k prev, prev < step k prev := fun k prev ↦
      (Classical.choose_spec (exists_dyadicSubseq_close hr0 hr1 hy0 hyr prev (k + 1))).1
    have hstep_close : ∀ k prev, |dyadicSubseq r (step k prev) - y| ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      fun k prev ↦
        (Classical.choose_spec (exists_dyadicSubseq_close hr0 hr1 hy0 hyr prev (k + 1))).2
    have hφ_mono : StrictMono φ :=
      strictMono_nat_of_lt_succ fun k ↦ hstep_gt (k + 1) (φ k)
    have hφ_close : ∀ k, dist (dyadicSubseq r (φ k)) y ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      rw [Real.dist_eq]
      cases k with
      | zero => exact hstep_close 0 0
      | succ k => exact hstep_close (k + 1) (φ k)
    refine ⟨φ, hφ_mono, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    have htend0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact squeeze_zero (fun _ ↦ dist_nonneg) hφ_close htend0

/-- **Remark 4.1(i)**: $\omega(\{a_n\}) = [0, 1]$. -/
theorem seqOmegaLimit_dyadicSeq : seqOmegaLimit dyadicSeq = Set.Icc (0 : ℝ) 1 := by
  have h1 : seqOmegaLimit (dyadicSubseq 1) = Set.Icc (0 : ℝ) 1 :=
    seqOmegaLimit_dyadicSubseq zero_lt_one le_rfl
  rw [← h1]
  ext y
  simp only [mem_seqOmegaLimit_iff, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨φ, hφ_mono, hlim⟩
    exact ⟨fun k ↦ (exists_dyadicSubseqIdx_eq (dyadicSeq_lt_one (φ k)).le).choose,
      by
        intro a b hab
        have hlt : φ a < φ b := hφ_mono hab
        have ha_eq :=
          (exists_dyadicSubseqIdx_eq (dyadicSeq_lt_one (φ a)).le).choose_spec
        have hb_eq :=
          (exists_dyadicSubseqIdx_eq (dyadicSeq_lt_one (φ b)).le).choose_spec
        by_contra hle
        exact not_le.mpr hlt (by
          rw [← ha_eq, ← hb_eq]
          exact (strictMono_dyadicSubseqIdx zero_lt_one).monotone (not_lt.mp hle)),
      by
        refine hlim.congr fun k ↦ ?_
        dsimp [Function.comp, dyadicSubseq]
        rw [(exists_dyadicSubseqIdx_eq (dyadicSeq_lt_one (φ k)).le).choose_spec]⟩
  · rintro ⟨ψ, hψ_mono, hlim⟩
    exact ⟨fun k ↦ dyadicSubseqIdx 1 (ψ k),
      (strictMono_dyadicSubseqIdx zero_lt_one).comp hψ_mono,
      hlim⟩

end DyadicSubsequenceAndRemark41

end Papers.arxiv_2502_02778
