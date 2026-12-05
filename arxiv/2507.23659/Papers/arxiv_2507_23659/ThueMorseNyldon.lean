module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaisei Kishi, Kazuki Kai, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Nyldon Factorization of Thue-Morse Words and Fibonacci
   Words", arXiv:2507.23659, https://arxiv.org/abs/2507.23659. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23659.ThueMorseDefs

import Mathlib.Tactic.IntervalCases

/-!
# Nyldon Property of Thue-Morse Factors and Characterization of `NF(TM_n)`

This module formalizes Section 5.3 (`main.tex:473-962`), Theorem 3 (`\ref{thm:NylF_TM}`,
`main.tex:399-406`), and Section 4 (`\ref{nyldon_fac_of_tmk}`, `main.tex:288-359`) of
`arXiv:2507.23659`:
* The twelve word families `tmWord1 .. tmWord12` (`t_1(k), ..., t_{12}(k)`) and `tmSubword`
  (`main.tex:477-507`).
* `obs_lexicographical_order_tmk` (Observation `\ref{obs:lexicographical_order_tmk}`,
  `main.tex:514-516`).
* `tmSubword_lt_succ` (Lemma `\ref{k_prec_k1}`, `main.tex:518-520`).
* Table 1 factorization identities (with formalization-note witnesses
  `tmWord9_ne_tmWord2_append_tmWord6` and `tmWord10_ne_tmWord2_append_tmWord7` for rows 9–10
  of Table `\ref{table_R_k}`, `main.tex:570-571`).
* `isNyldon_tmSubword` (Lemma `\ref{lem:many-Nyldon}`, `main.tex:535-537`).
* `isNyldon_tmFactor` (Lemma `\ref{lem:Nyldon-prop}`, `main.tex:953-955`).
* `infThueMorse_nyldon_factorization` (Theorem 3, `\ref{thm:NylF_TM}`, `main.tex:399-406`).
* `nyldonFactorization_thueMorse_even`, `nyldonFactorization_thueMorse_odd`, and
  `nyldonFactorization_thueMorse` (Theorem 2, `\ref{nyldon_fac_of_tmk}`, `main.tex:292-301`),
  along with the `c_{k-1}` vs `c_k - 1` subscript witness at `k = 2`.
-/

public section

namespace Papers.arxiv_2507_23659

open Cslib Cslib.ωSequence

section TwelveFamilies

/-- `t_1(k) = b · TM_{2k+1}'` (`main.tex:483`). -/
def tmWord1 (k : ℕ) : List Bool := true :: (thueMorse (2 * k + 1)).dropLast

/-- `t_2(k) = b · TM_{2k+1}` (`main.tex:485`). -/
def tmWord2 (k : ℕ) : List Bool := true :: thueMorse (2 * k + 1)

/-- `t_3(k) = b · TM_{2k+1} · \overline{TM_{2k}'}` (`main.tex:487`). -/
def tmWord3 (k : ℕ) : List Bool :=
  true :: (thueMorse (2 * k + 1) ++ flipWord (thueMorse (2 * k)).dropLast)

/-- `t_4(k) = b · TM_{2k}` (`main.tex:489`). -/
def tmWord4 (k : ℕ) : List Bool := true :: thueMorse (2 * k)

/-- `t_5(k) = b · TM_{2k} · TM_{2k-1} · \overline{TM_{2k-2}'}` (`main.tex:491`). -/
def tmWord5 (k : ℕ) : List Bool :=
  true :: (thueMorse (2 * k) ++ thueMorse (2 * k - 1) ++ flipWord (thueMorse (2 * k - 2)).dropLast)

/-- `t_6(k) = b · TM_{2k} · TM_{2k+1}'` (`main.tex:493`). -/
def tmWord6 (k : ℕ) : List Bool :=
  true :: (thueMorse (2 * k) ++ (thueMorse (2 * k + 1)).dropLast)

/-- `t_7(k) = b · TM_{2k} · TM_{2k+1}` (`main.tex:495`). -/
def tmWord7 (k : ℕ) : List Bool :=
  true :: (thueMorse (2 * k) ++ thueMorse (2 * k + 1))

/-- `t_8(k) = b · TM_{2k} · TM_{2k+1} · \overline{TM_{2k}'}` (`main.tex:497`). -/
def tmWord8 (k : ℕ) : List Bool :=
  true :: (thueMorse (2 * k) ++ thueMorse (2 * k + 1) ++ flipWord (thueMorse (2 * k)).dropLast)

/-- `t_9(k) = b · TM_{2k} · \overline{TM_{2k+2}'}` (`main.tex:499`). -/
def tmWord9 (k : ℕ) : List Bool :=
  true :: (thueMorse (2 * k) ++ flipWord (thueMorse (2 * k + 2)).dropLast)

/-- `t_{10}(k) = b · TM_{2k} · \overline{TM_{2k+2}}` (`main.tex:501`). -/
def tmWord10 (k : ℕ) : List Bool :=
  true :: (thueMorse (2 * k) ++ flipWord (thueMorse (2 * k + 2)))

/-- `t_{11}(k) = b · TM_{2k} · TM_{2k+1} · \overline{TM_{2k+2}'}` (`main.tex:503`). -/
def tmWord11 (k : ℕ) : List Bool :=
  true :: (thueMorse (2 * k) ++ thueMorse (2 * k + 1) ++ flipWord (thueMorse (2 * k + 2)).dropLast)

/-- `t_{12}(k) = b · TM_{2k} · \overline{TM_{2k+2}} · \overline{TM_{2k+2}'}` (`main.tex:505`). -/
def tmWord12 (k : ℕ) : List Bool :=
  true :: (thueMorse (2 * k) ++ flipWord (thueMorse (2 * k + 2)) ++
    flipWord (thueMorse (2 * k + 2)).dropLast)

/-- Indexed family `t_\ell(k)` for `\ell \in [1, 12]` (`\Pi_k`, `main.tex:477-507`). -/
def tmSubword (ℓ k : ℕ) : List Bool :=
  match ℓ with
  | 1 => tmWord1 k
  | 2 => tmWord2 k
  | 3 => tmWord3 k
  | 4 => tmWord4 k
  | 5 => tmWord5 k
  | 6 => tmWord6 k
  | 7 => tmWord7 k
  | 8 => tmWord8 k
  | 9 => tmWord9 k
  | 10 => tmWord10 k
  | 11 => tmWord11 k
  | 12 => tmWord12 k
  | _ => []

/-- For every `n ≥ 5`, `w_n = t_{12}(n - 4)` (`main.tex:508`). -/
theorem tmFactor_eq_tmWord12 {n : ℕ} (hn : 5 ≤ n) : tmFactor n = tmWord12 (n - 4) := by
  rw [tmFactor_of_five_le hn]
  have h1 : 2 * (n - 4) = 2 * n - 8 := by omega
  have h2 : 2 * n - 8 + 2 = 2 * n - 6 := by omega
  simp only [tmWord12, h1, h2, List.cons_append, List.append_assoc]

/-! ### Block forms in terms of `A = TM_{2k}`, `B = \overline{TM_{2k}}`, `B'` -/

private theorem tmWord1_blocks (k : ℕ) :
    tmWord1 k = [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast := by
  simp only [tmWord1, thueMorse_odd_dropLast, List.cons_append, List.nil_append]

private theorem tmWord2_blocks (k : ℕ) :
    tmWord2 k = [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) := by
  simp only [tmWord2, thueMorse_succ, List.cons_append, List.nil_append]

private theorem tmWord3_blocks (k : ℕ) :
    tmWord3 k =
      [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
        flipWord (thueMorse (2 * k)).dropLast := by
  simp only [tmWord3, thueMorse_succ, List.cons_append, List.nil_append, List.append_assoc]

private theorem tmWord4_blocks (k : ℕ) :
    tmWord4 k = [true] ++ thueMorse (2 * k) := by
  simp only [tmWord4, List.cons_append, List.nil_append]

private theorem tmWord5_blocks (k : ℕ) :
    tmWord5 k =
      [true] ++ thueMorse (2 * k) ++ thueMorse (2 * k - 1) ++
        flipWord (thueMorse (2 * k - 2)).dropLast := by
  simp only [tmWord5, List.cons_append, List.nil_append, List.append_assoc]

private theorem tmWord6_blocks (k : ℕ) :
    tmWord6 k =
      [true] ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++
        flipWord (thueMorse (2 * k)).dropLast := by
  simp only [tmWord6, thueMorse_odd_dropLast, List.cons_append, List.nil_append, List.append_assoc]

private theorem tmWord7_blocks (k : ℕ) :
    tmWord7 k =
      [true] ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) := by
  simp only [tmWord7, thueMorse_succ, List.cons_append, List.nil_append, List.append_assoc]

private theorem tmWord8_blocks (k : ℕ) :
    tmWord8 k =
      [true] ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
        flipWord (thueMorse (2 * k)).dropLast := by
  simp only [tmWord8, thueMorse_succ, List.cons_append, List.nil_append, List.append_assoc]

private theorem tmWord9_blocks (k : ℕ) :
    tmWord9 k =
      [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++
        thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast := by
  simp only [tmWord9, flipWord_thueMorse_add_two_dropLast_blocks, List.cons_append,
    List.nil_append, List.append_assoc]

private theorem tmWord10_blocks (k : ℕ) :
    tmWord10 k =
      [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++
        thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) := by
  simp only [tmWord10, flipWord_thueMorse_add_two_blocks, List.cons_append, List.nil_append,
    List.append_assoc]

private theorem tmWord11_blocks (k : ℕ) :
    tmWord11 k =
      [true] ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
        flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++
        flipWord (thueMorse (2 * k)).dropLast := by
  rw [tmWord11, flipWord_thueMorse_add_two_dropLast_blocks, thueMorse_succ]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

private theorem tmWord12_blocks (k : ℕ) :
    tmWord12 k =
      [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++
        thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++ flipWord (thueMorse (2 * k)) ++
        thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast := by
  simp only [tmWord12, flipWord_thueMorse_add_two_blocks,
    flipWord_thueMorse_add_two_dropLast_blocks, List.cons_append, List.nil_append,
    List.append_assoc]

private theorem flipWord_dropLast_ne_nil {k : ℕ} (hk : 1 ≤ k) :
    flipWord (thueMorse (2 * k)).dropLast ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [flipWord_length, List.length_dropLast, thueMorse_length, List.length_nil] at hlen
  have h2 : 4 ≤ 2 ^ (2 * k) := by
    have : 2 ^ 2 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

private theorem block_A_lt_Bp {k : ℕ} (hk : 1 ≤ k) (u v : List Bool) :
    thueMorse (2 * k) ++ u < flipWord (thueMorse (2 * k)).dropLast ++ v := by
  obtain ⟨ra, hra⟩ := thueMorse_head_false (2 * k)
  obtain ⟨rb, hrb⟩ := flipWord_thueMorse_dropLast_head_true (k := 2 * k) (by omega)
  rw [hrb, hra, List.cons_append, List.cons_append]
  exact List.Lex.rel Bool.false_lt_true

/-- **Observation (`\ref{obs:lexicographical_order_tmk}`, `main.tex:514-516`)**:
For every `k ≥ 1`,
`t_4(k) < t_5(k) < t_6(k) < t_7(k) < t_8(k) < t_{11}(k) < t_1(k) < t_2(k) < t_9(k) < t_{10}(k)
< t_{12}(k) < t_3(k)`. -/
theorem obs_lexicographical_order_tmk {k : ℕ} (hk : 1 ≤ k) :
    tmWord4 k < tmWord5 k ∧
    tmWord5 k < tmWord6 k ∧
    tmWord6 k < tmWord7 k ∧
    tmWord7 k < tmWord8 k ∧
    tmWord8 k < tmWord11 k ∧
    tmWord11 k < tmWord1 k ∧
    tmWord1 k < tmWord2 k ∧
    tmWord2 k < tmWord9 k ∧
    tmWord9 k < tmWord10 k ∧
    tmWord10 k < tmWord12 k ∧
    tmWord12 k < tmWord3 k := by
  have hBp_ne : flipWord (thueMorse (2 * k)).dropLast ≠ [] := flipWord_dropLast_ne_nil hk
  have hB : flipWord (thueMorse (2 * k)) = flipWord (thueMorse (2 * k)).dropLast ++ [true] :=
    flipWord_thueMorse_even_eq_dropLast_append_true k
  have h45 : tmWord4 k < tmWord5 k := by
    rw [tmWord4_blocks, tmWord5_blocks, List.append_assoc]
    exact lex_lt_append_right _ (List.append_ne_nil_of_left_ne_nil (thueMorse_ne_nil _) _)
  have h56 : tmWord5 k < tmWord6 k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hm2 : 2 * (1 + m) = 2 * m + 2 := by omega
    have hm1 : 2 * (1 + m) - 1 = 2 * m + 1 := by omega
    have hm0 : 2 * (1 + m) - 2 = 2 * m := by omega
    have hsplit : thueMorse (2 * (1 + m)) =
        thueMorse (2 * m + 1) ++ flipWord (thueMorse (2 * m)).dropLast ++
          ([true] ++ thueMorse (2 * m)) := by
      rw [hm2, thueMorse_even_split m]; simp only [List.append_assoc]
    rw [tmWord5_blocks, tmWord6_blocks, hm1, hm0]
    have hrhs :
        [true] ++ thueMorse (2 * (1 + m)) ++ thueMorse (2 * (1 + m)) ++
          flipWord (thueMorse (2 * (1 + m))).dropLast =
        ([true] ++ thueMorse (2 * (1 + m)) ++ thueMorse (2 * m + 1) ++
          flipWord (thueMorse (2 * m)).dropLast) ++
          ([true] ++ thueMorse (2 * m) ++ flipWord (thueMorse (2 * (1 + m))).dropLast) := by
      conv_lhs => arg 1; arg 2; rw [hsplit]
      simp only [List.append_assoc]
    rw [hrhs]
    exact lex_lt_append_right _ (by simp)
  have h67 : tmWord6 k < tmWord7 k := by
    rw [tmWord6_blocks, tmWord7_blocks]
    conv_rhs => rw [hB, ← List.append_assoc]
    exact lex_lt_append_right _ (by simp)
  have h78 : tmWord7 k < tmWord8 k := by
    rw [tmWord7_blocks, tmWord8_blocks]
    exact lex_lt_append_right _ hBp_ne
  have h811 : tmWord8 k < tmWord11 k := by
    rw [tmWord8_blocks, tmWord11_blocks]
    have hrhs :
        [true] ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
          flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++
          flipWord (thueMorse (2 * k)).dropLast =
        ([true] ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
          flipWord (thueMorse (2 * k)).dropLast) ++
          ([true] ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++
            flipWord (thueMorse (2 * k)).dropLast) := by
      conv_lhs =>
        arg 1; arg 1; arg 1; arg 2; rw [hB]
      simp only [List.append_assoc]
    rw [hrhs]
    exact lex_lt_append_right _ (by simp)
  have h111 : tmWord11 k < tmWord1 k := by
    rw [tmWord11_blocks, tmWord1_blocks]
    have hlhs :
        [true] ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
          flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++
          flipWord (thueMorse (2 * k)).dropLast =
        ([true] ++ thueMorse (2 * k)) ++
          (thueMorse (2 * k) ++ (flipWord (thueMorse (2 * k)) ++ flipWord (thueMorse (2 * k)) ++
            thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast)) := by
      simp only [List.append_assoc]
    have hrhs :
        [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast =
        ([true] ++ thueMorse (2 * k)) ++ (flipWord (thueMorse (2 * k)).dropLast ++ []) := by
      simp only [List.append_nil]
    rw [hlhs, hrhs, lex_append_left_lt_iff]
    exact block_A_lt_Bp hk _ []
  have h12 : tmWord1 k < tmWord2 k := by
    rw [tmWord1_blocks, tmWord2_blocks]
    conv_rhs => rw [hB, ← List.append_assoc]
    exact lex_lt_append_right _ (by simp)
  have h29 : tmWord2 k < tmWord9 k := by
    rw [tmWord2_blocks, tmWord9_blocks]
    have hrhs :
        [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++
          thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast =
        ([true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k))) ++
          (thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast) := by
      simp only [List.append_assoc]
    rw [hrhs]
    exact lex_lt_append_right _ (List.append_ne_nil_of_left_ne_nil
      (List.append_ne_nil_of_left_ne_nil (thueMorse_ne_nil _) _) _)
  have h910 : tmWord9 k < tmWord10 k := by
    rw [tmWord9_blocks, tmWord10_blocks]
    conv_rhs => arg 2; rw [hB]
    rw [← List.append_assoc]
    exact lex_lt_append_right _ (by simp)
  have h1012 : tmWord10 k < tmWord12 k := by
    rw [tmWord10_blocks, tmWord12_blocks]
    have hrhs :
        [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++
          thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++ flipWord (thueMorse (2 * k)) ++
          thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast =
        ([true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++
          thueMorse (2 * k) ++ flipWord (thueMorse (2 * k))) ++
          (flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++
            flipWord (thueMorse (2 * k)).dropLast) := by
      simp only [List.append_assoc]
    rw [hrhs]
    exact lex_lt_append_right _ (List.append_ne_nil_of_right_ne_nil _ hBp_ne)
  have h123 : tmWord12 k < tmWord3 k := by
    rw [tmWord12_blocks, tmWord3_blocks]
    have hlhs :
        [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++
          thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++ flipWord (thueMorse (2 * k)) ++
          thueMorse (2 * k) ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)).dropLast =
        ([true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k))) ++
          (thueMorse (2 * k) ++ (thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
            flipWord (thueMorse (2 * k)) ++ thueMorse (2 * k) ++ thueMorse (2 * k) ++
            flipWord (thueMorse (2 * k)).dropLast)) := by
      simp only [List.append_assoc]
    have hrhs :
        [true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
          flipWord (thueMorse (2 * k)).dropLast =
        ([true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k))) ++
          (flipWord (thueMorse (2 * k)).dropLast ++ []) := by
      simp only [List.append_nil]
    rw [hlhs, hrhs, lex_append_left_lt_iff]
    exact block_A_lt_Bp hk _ []
  exact ⟨h45, h56, h67, h78, h811, h111, h12, h29, h910, h1012, h123⟩

/-- `t_4(k)` is the lexicographically smallest word in `\Pi_k`. -/
theorem tmWord4_le_tmSubword {k ℓ : ℕ} (hk : 1 ≤ k) (h1 : 1 ≤ ℓ) (h12 : ℓ ≤ 12) :
    tmWord4 k ≤ tmSubword ℓ k := by
  obtain ⟨h45, h56, h67, h78, h811, h111, h12', h29, h910, h1012, h123⟩ :=
    obs_lexicographical_order_tmk hk
  interval_cases ℓ <;> simp only [tmSubword]
  · exact le_of_lt (lt_trans h45 (lt_trans h56 (lt_trans h67 (lt_trans h78 (lt_trans h811 h111)))))
  · exact le_of_lt (lt_trans h45 (lt_trans h56 (lt_trans h67 (lt_trans h78
      (lt_trans h811 (lt_trans h111 h12'))))))
  · exact le_of_lt (lt_trans h45 (lt_trans h56 (lt_trans h67 (lt_trans h78
      (lt_trans h811 (lt_trans h111 (lt_trans h12' (lt_trans h29 (lt_trans h910
        (lt_trans h1012 h123))))))))))
  · exact le_rfl
  · exact le_of_lt h45
  · exact le_of_lt (lt_trans h45 h56)
  · exact le_of_lt (lt_trans h45 (lt_trans h56 h67))
  · exact le_of_lt (lt_trans h45 (lt_trans h56 (lt_trans h67 h78)))
  · exact le_of_lt (lt_trans h45 (lt_trans h56 (lt_trans h67 (lt_trans h78
      (lt_trans h811 (lt_trans h111 (lt_trans h12' h29)))))))
  · exact le_of_lt (lt_trans h45 (lt_trans h56 (lt_trans h67 (lt_trans h78
      (lt_trans h811 (lt_trans h111 (lt_trans h12' (lt_trans h29 h910))))))))
  · exact le_of_lt (lt_trans h45 (lt_trans h56 (lt_trans h67 (lt_trans h78 h811))))
  · exact le_of_lt (lt_trans h45 (lt_trans h56 (lt_trans h67 (lt_trans h78
      (lt_trans h811 (lt_trans h111 (lt_trans h12' (lt_trans h29 (lt_trans h910 h1012)))))))))

/-- `t_3(k)` is the lexicographically largest word in `\Pi_k`. -/
theorem tmSubword_le_tmWord3 {k ℓ : ℕ} (hk : 1 ≤ k) (h1 : 1 ≤ ℓ) (h12 : ℓ ≤ 12) :
    tmSubword ℓ k ≤ tmWord3 k := by
  obtain ⟨h45, h56, h67, h78, h811, h111, h12', h29, h910, h1012, h123⟩ :=
    obs_lexicographical_order_tmk hk
  interval_cases ℓ <;> simp only [tmSubword]
  · exact le_of_lt (lt_trans h12' (lt_trans h29 (lt_trans h910 (lt_trans h1012 h123))))
  · exact le_of_lt (lt_trans h29 (lt_trans h910 (lt_trans h1012 h123)))
  · exact le_rfl
  · exact le_of_lt (lt_trans h45 (lt_trans h56 (lt_trans h67 (lt_trans h78
      (lt_trans h811 (lt_trans h111 (lt_trans h12' (lt_trans h29 (lt_trans h910
        (lt_trans h1012 h123))))))))))
  · exact le_of_lt (lt_trans h56 (lt_trans h67 (lt_trans h78
      (lt_trans h811 (lt_trans h111 (lt_trans h12' (lt_trans h29 (lt_trans h910
        (lt_trans h1012 h123)))))))))
  · exact le_of_lt (lt_trans h67 (lt_trans h78
      (lt_trans h811 (lt_trans h111 (lt_trans h12' (lt_trans h29 (lt_trans h910
        (lt_trans h1012 h123))))))))
  · exact le_of_lt (lt_trans h78
      (lt_trans h811 (lt_trans h111 (lt_trans h12' (lt_trans h29 (lt_trans h910
        (lt_trans h1012 h123)))))))
  · exact le_of_lt (lt_trans h811 (lt_trans h111 (lt_trans h12' (lt_trans h29 (lt_trans h910
      (lt_trans h1012 h123))))))
  · exact le_of_lt (lt_trans h910 (lt_trans h1012 h123))
  · exact le_of_lt (lt_trans h1012 h123)
  · exact le_of_lt (lt_trans h111 (lt_trans h12' (lt_trans h29 (lt_trans h910
      (lt_trans h1012 h123)))))
  · exact le_of_lt h123

/-- `t_3(k) < t_4(k + 1)` (`main.tex:522-529`). -/
theorem tmWord3_lt_tmWord4_succ (k : ℕ) : tmWord3 k < tmWord4 (k + 1) := by
  have hk2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [tmWord3_blocks, tmWord4_blocks, hk2, thueMorse_even_split k, thueMorse_succ]
  have hrhs :
      [true] ++ (thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
        flipWord (thueMorse (2 * k)).dropLast ++ [true] ++ thueMorse (2 * k)) =
      ([true] ++ thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
        flipWord (thueMorse (2 * k)).dropLast) ++ ([true] ++ thueMorse (2 * k)) := by
    simp only [List.append_assoc]
  rw [hrhs]
  exact lex_lt_append_right _ (by simp)

/-- **Lemma (`\ref{k_prec_k1}`, `main.tex:518-520`)**:
For every `k ≥ 1` and `\ell_1, \ell_2 \in [1, 12]`, `t_{\ell_1}(k) < t_{\ell_2}(k + 1)`. -/
theorem tmSubword_lt_succ {k ℓ₁ ℓ₂ : ℕ} (hk : 1 ≤ k)
    (h1 : 1 ≤ ℓ₁) (h12 : ℓ₁ ≤ 12) (h1' : 1 ≤ ℓ₂) (h12' : ℓ₂ ≤ 12) :
    tmSubword ℓ₁ k < tmSubword ℓ₂ (k + 1) :=
  lt_of_le_of_lt (tmSubword_le_tmWord3 hk h1 h12)
    (lt_of_lt_of_le (tmWord3_lt_tmWord4_succ k) (tmWord4_le_tmSubword (by omega) h1' h12'))

end TwelveFamilies

section TableFactorizations

private theorem thueMorse_two_succ_split (k : ℕ) :
    thueMorse (2 * (k + 1)) =
      thueMorse (2 * k) ++ flipWord (thueMorse (2 * k)) ++
        flipWord (thueMorse (2 * k)).dropLast ++ [true] ++ thueMorse (2 * k) := by
  have hk2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [hk2, thueMorse_even_split k, thueMorse_succ]

/-- Table 1, row 4 (`main.tex:565`): `t_4(k + 1) = t_3(k) · t_4(k)`. -/
theorem tmWord4_succ_eq (k : ℕ) : tmWord4 (k + 1) = tmWord3 k ++ tmWord4 k := by
  rw [tmWord4_blocks, tmWord3_blocks, tmWord4_blocks, thueMorse_two_succ_split k]
  simp only [List.append_assoc]

/-- Table 1, row 1 (`main.tex:562`): `t_1(k + 1) = t_3(k) · t_9(k)`. -/
theorem tmWord1_succ_eq (k : ℕ) : tmWord1 (k + 1) = tmWord3 k ++ tmWord9 k := by
  have hk2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [tmWord1_blocks, tmWord3_blocks, tmWord9, hk2, thueMorse_even_split k, thueMorse_succ]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Table 1, row 2 (`main.tex:563`): `t_2(k + 1) = t_3(k) · t_{10}(k)`. -/
theorem tmWord2_succ_eq (k : ℕ) : tmWord2 (k + 1) = tmWord3 k ++ tmWord10 k := by
  have hk2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [tmWord2_blocks, tmWord3_blocks, tmWord10, hk2, thueMorse_even_split k, thueMorse_succ]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Table 1, row 3 (`main.tex:564`): `t_3(k + 1) = t_3(k) · t_{12}(k)`. -/
theorem tmWord3_succ_eq (k : ℕ) : tmWord3 (k + 1) = tmWord3 k ++ tmWord12 k := by
  have hk2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [tmWord3_blocks, tmWord3_blocks, tmWord12, hk2, thueMorse_even_split k, thueMorse_succ]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Table 1, row 5 (`main.tex:566`): `t_5(k + 1) = t_3(k) · t_8(k)`. -/
theorem tmWord5_succ_eq (k : ℕ) : tmWord5 (k + 1) = tmWord3 k ++ tmWord8 k := by
  have hk1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hk0 : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [tmWord5_blocks, tmWord3_blocks, tmWord8_blocks, thueMorse_two_succ_split k, hk1, hk0,
    thueMorse_succ]
  simp only [List.append_assoc]

/-- Table 1, row 6 (`main.tex:567`): `t_6(k + 1) = t_5(k + 1) · t_9(k)`. -/
theorem tmWord6_succ_eq (k : ℕ) : tmWord6 (k + 1) = tmWord5 (k + 1) ++ tmWord9 k := by
  have hk2 : 2 * (k + 1) = 2 * k + 2 := by omega
  have hk1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hk0 : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [tmWord6_blocks, tmWord5_blocks, tmWord9, hk1, hk0]
  conv_lhs =>
    arg 1; arg 2; rw [thueMorse_two_succ_split k]
  conv_lhs =>
    arg 2; rw [hk2]
  conv_rhs => rw [thueMorse_succ (2 * k)]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Table 1, row 7 (`main.tex:568`): `t_7(k + 1) = t_5(k + 1) · t_{10}(k)`. -/
theorem tmWord7_succ_eq (k : ℕ) : tmWord7 (k + 1) = tmWord5 (k + 1) ++ tmWord10 k := by
  have hk2 : 2 * (k + 1) = 2 * k + 2 := by omega
  have hk1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hk0 : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [tmWord7_blocks, tmWord5_blocks, tmWord10, hk1, hk0]
  conv_lhs =>
    arg 1; arg 2; rw [thueMorse_two_succ_split k]
  conv_lhs =>
    arg 2; rw [hk2]
  conv_rhs => rw [thueMorse_succ (2 * k)]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Table 1, row 8 (`main.tex:569`): `t_8(k + 1) = t_5(k + 1) · t_{12}(k)`. -/
theorem tmWord8_succ_eq (k : ℕ) : tmWord8 (k + 1) = tmWord5 (k + 1) ++ tmWord12 k := by
  have hk2 : 2 * (k + 1) = 2 * k + 2 := by omega
  have hk1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hk0 : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [tmWord8_blocks, tmWord5_blocks, tmWord12, hk1, hk0]
  conv_lhs =>
    arg 1; arg 1; arg 2; rw [thueMorse_two_succ_split k]
  conv_lhs =>
    arg 1; arg 2; rw [hk2]
  conv_lhs =>
    arg 2; rw [hk2]
  conv_rhs => rw [thueMorse_succ (2 * k)]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Table 1, row 9 (corrected prefix `t_1(k)` instead of `t_2(k)`, cf. `main.tex:570`):
`t_9(k) = t_1(k) · t_6(k)`. -/
theorem tmWord9_eq (k : ℕ) : tmWord9 k = tmWord1 k ++ tmWord6 k := by
  rw [tmWord9_blocks, tmWord1_blocks, tmWord6_blocks,
    flipWord_thueMorse_even_eq_dropLast_append_true k]
  simp only [List.append_assoc]

/-- Table 1, row 10 (corrected prefix `t_1(k)` instead of `t_2(k)`, cf. `main.tex:571`):
`t_{10}(k) = t_1(k) · t_7(k)`. -/
theorem tmWord10_eq (k : ℕ) : tmWord10 k = tmWord1 k ++ tmWord7 k := by
  rw [tmWord10_blocks, tmWord1_blocks, tmWord7_blocks,
    flipWord_thueMorse_even_eq_dropLast_append_true k]
  simp only [List.append_assoc]

/-- Table 1, row 11 (`main.tex:572`): `t_{11}(k) = t_8(k) · t_6(k)`. -/
theorem tmWord11_eq (k : ℕ) : tmWord11 k = tmWord8 k ++ tmWord6 k := by
  rw [tmWord11_blocks, tmWord8_blocks, tmWord6_blocks]
  conv_lhs =>
    arg 1; arg 1; arg 1; arg 2; rw [flipWord_thueMorse_even_eq_dropLast_append_true k]
  simp only [List.append_assoc]

/-- Table 1, row 12 (`main.tex:573`): `t_{12}(k) = t_1(k) · t_{11}(k)`. -/
theorem tmWord12_eq (k : ℕ) : tmWord12 k = tmWord1 k ++ tmWord11 k := by
  rw [tmWord12_blocks, tmWord1_blocks, tmWord11_blocks]
  conv_lhs =>
    arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 2
    rw [flipWord_thueMorse_even_eq_dropLast_append_true k]
  simp only [List.append_assoc]

/-- Formalization-note witness for Table 1, row 9 (`main.tex:570`, `main.tex:838-840`):
`t_2(k) · t_6(k)` is strictly longer than `t_9(k)` (by one letter `b`), so
`t_9(k) ≠ t_2(k) · t_6(k)`. The true prefix before `lnps(t_9(k)) = t_6(k)` is `t_1(k)`
(`tmWord9_eq`). -/
theorem tmWord9_ne_tmWord2_append_tmWord6 (k : ℕ) : tmWord9 k ≠ tmWord2 k ++ tmWord6 k := by
  intro heq
  have hlen := congrArg List.length heq
  simp only [tmWord9, tmWord2, tmWord6, List.length_append, List.length_cons,
    flipWord_length, List.length_dropLast, thueMorse_length] at hlen
  have h0 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  have hp1 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (2 * k + 2) = 4 * 2 ^ (2 * k) := by
    rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [hp1, hp2] at hlen
  omega

/-- Formalization-note witness for Table 1, row 10 (`main.tex:571`, `main.tex:867-869`):
`t_2(k) · t_7(k)` is strictly longer than `t_{10}(k)` (by one letter `b`), so
`t_{10}(k) ≠ t_2(k) · t_7(k)`. The true prefix before `lnps(t_{10}(k)) = t_7(k)` is `t_1(k)`
(`tmWord10_eq`). -/
theorem tmWord10_ne_tmWord2_append_tmWord7 (k : ℕ) : tmWord10 k ≠ tmWord2 k ++ tmWord7 k := by
  intro heq
  have hlen := congrArg List.length heq
  simp only [tmWord10, tmWord2, tmWord7, List.length_append, List.length_cons,
    flipWord_length, thueMorse_length] at hlen
  have hp1 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (2 * k + 2) = 4 * 2 ^ (2 * k) := by
    rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [hp1, hp2] at hlen
  omega

end TableFactorizations

section ManyNyldon

/-- Explicit evaluations of `t_1(1) .. t_8(1)` using the semantic API of `ThueMorseDefs`. -/
private theorem tmWords_at_one :
    tmWord1 1 = [true, false, true, true, false, true, false, false] ∧
    tmWord2 1 = [true, false, true, true, false, true, false, false, true] ∧
    tmWord3 1 = [true, false, true, true, false, true, false, false, true, true, false, false] ∧
    tmWord4 1 = [true, false, true, true, false] ∧
    tmWord5 1 = [true, false, true, true, false, false, true] ∧
    tmWord6 1 = [true, false, true, true, false, false, true, true, false, true, false, false] ∧
    tmWord7 1 =
      [true, false, true, true, false, false, true, true, false, true, false, false, true] ∧
    tmWord8 1 =
      [true, false, true, true, false, false, true, true, false, true, false, false,
       true, true, false, false] := by
  simp only [tmWord1, tmWord2, tmWord3, tmWord4, tmWord5, tmWord6, tmWord7, tmWord8,
    Nat.mul_one, Nat.reduceAdd, Nat.reduceSub, thueMorse_zero, thueMorse_one, thueMorse_two,
    thueMorse_three, flipWord_dropLast, flipWord_cons, flipWord_nil]
  decide

/-- Base case `k = 1` for all 12 words in `\Pi_1`, together with `baabbaa` (`w_4`) and the
exact `lnps` of `t_3(1)` (which equals `w_4 < t_4(1)`). -/
private theorem pi_one_nyldon_and_t3_lnps :
    IsNyldon (tmFactor 4) ∧
    (IsNyldon (tmWord1 1) ∧ IsNyldon (tmWord2 1) ∧ IsNyldon (tmWord3 1) ∧
     IsNyldon (tmWord4 1) ∧ IsNyldon (tmWord5 1) ∧ IsNyldon (tmWord6 1) ∧
     IsNyldon (tmWord7 1) ∧ IsNyldon (tmWord8 1) ∧ IsNyldon (tmWord9 1) ∧
     IsNyldon (tmWord10 1) ∧ IsNyldon (tmWord11 1) ∧ IsNyldon (tmWord12 1)) ∧
    IsLongestNyldonProperSuffix (tmWord3 1) (tmFactor 4) := by
  obtain ⟨ht1_eq, ht2_eq, ht3_eq, ht4_eq, ht5_eq, ht6_eq, ht7_eq, ht8_eq⟩ := tmWords_at_one
  have ha : IsNyldon [false] := isNyldon_singleton false
  have hb : IsNyldon [true] := isNyldon_singleton true
  have hba : IsNyldon [true, false] ∧ IsLongestNyldonProperSuffix [true, false] [false] :=
    isNyldon_and_lnps_of_split_singleton ha (by decide)
  have hbaa : IsNyldon [true, false, false] ∧
      IsLongestNyldonProperSuffix [true, false, false] [false] :=
    isNyldon_and_lnps_of_split_of_lnps hba.1 ha hba.2 (by decide) le_rfl
  have hbab : IsNyldon [true, false, true] ∧
      IsLongestNyldonProperSuffix [true, false, true] [true] :=
    isNyldon_and_lnps_of_split_of_lnps hba.1 hb hba.2 (by decide) (by decide)
  have hbaab : IsNyldon [true, false, false, true] ∧
      IsLongestNyldonProperSuffix [true, false, false, true] [true] :=
    isNyldon_and_lnps_of_split_of_lnps hbaa.1 hb hbaa.2 (by decide) (by decide)
  have ht4 : IsNyldon [true, false, true, true, false] ∧
      IsLongestNyldonProperSuffix [true, false, true, true, false] [true, false] :=
    isNyldon_and_lnps_of_split_of_lnps hbab.1 hba.1 hbab.2 (by decide) (by decide)
  have hw4 : IsNyldon [true, false, false, true, true, false, false] ∧
      IsLongestNyldonProperSuffix [true, false, false, true, true, false, false]
        [true, false, false] :=
    isNyldon_and_lnps_of_split_of_lnps hbaab.1 hbaa.1 hbaab.2 (by decide) (by decide)
  have ht5 : IsNyldon [true, false, true, true, false, false, true] ∧
      IsLongestNyldonProperSuffix [true, false, true, true, false, false, true]
        [true, false, false, true] :=
    isNyldon_and_lnps_of_split_of_lnps hbab.1 hbaab.1 hbab.2 (by decide) (by decide)
  have ht1 : IsNyldon [true, false, true, true, false, true, false, false] ∧
      IsLongestNyldonProperSuffix [true, false, true, true, false, true, false, false]
        [true, false, false] :=
    isNyldon_and_lnps_of_split_of_lnps ht4.1 hbaa.1 ht4.2 (by decide) (by decide)
  have ht2 : IsNyldon [true, false, true, true, false, true, false, false, true] ∧
      IsLongestNyldonProperSuffix [true, false, true, true, false, true, false, false, true]
        [true, false, false, true] :=
    isNyldon_and_lnps_of_split_of_lnps ht4.1 hbaab.1 ht4.2 (by decide) (by decide)
  have ht3 :
      IsNyldon [true, false, true, true, false, true, false, false, true, true, false, false] ∧
      IsLongestNyldonProperSuffix
        [true, false, true, true, false, true, false, false, true, true, false, false]
        [true, false, false, true, true, false, false] :=
    isNyldon_and_lnps_of_split_of_lnps ht4.1 hw4.1 ht4.2 (by decide) (by decide)
  have hbaabba : IsNyldon [true, false, false, true, true, false] ∧
      IsLongestNyldonProperSuffix [true, false, false, true, true, false] [true, false] :=
    isNyldon_and_lnps_of_split_of_lnps hbaab.1 hba.1 hbaab.2 (by decide) (by decide)
  have hbaabbabaa : IsNyldon [true, false, false, true, true, false, true, false, false] ∧
      IsLongestNyldonProperSuffix [true, false, false, true, true, false, true, false, false]
        [true, false, false] :=
    isNyldon_and_lnps_of_split_of_lnps hbaabba.1 hbaa.1 hbaabba.2 (by decide) (by decide)
  have ht6 :
      IsNyldon [true, false, true, true, false, false, true, true, false, true, false, false] ∧
      IsLongestNyldonProperSuffix
        [true, false, true, true, false, false, true, true, false, true, false, false]
        [true, false, false, true, true, false, true, false, false] :=
    isNyldon_and_lnps_of_split_of_lnps hbab.1 hbaabbabaa.1 hbab.2 (by decide) (by decide)
  have hbaabbabaab : IsNyldon [true, false, false, true, true, false, true, false, false, true] ∧
      IsLongestNyldonProperSuffix
        [true, false, false, true, true, false, true, false, false, true]
        [true, false, false, true] :=
    isNyldon_and_lnps_of_split_of_lnps hbaabba.1 hbaab.1 hbaabba.2 (by decide) (by decide)
  have ht7 :
      IsNyldon
        [true, false, true, true, false, false, true, true, false, true, false, false, true] ∧
      IsLongestNyldonProperSuffix
        [true, false, true, true, false, false, true, true, false, true, false, false, true]
        [true, false, false, true, true, false, true, false, false, true] :=
    isNyldon_and_lnps_of_split_of_lnps hbab.1 hbaabbabaab.1 hbab.2 (by decide) (by decide)
  have hbabbaabba : IsNyldon [true, false, true, true, false, false, true, true, false] ∧
      IsLongestNyldonProperSuffix [true, false, true, true, false, false, true, true, false]
        [true, false, false, true, true, false] :=
    isNyldon_and_lnps_of_split_of_lnps hbab.1 hbaabba.1 hbab.2 (by decide) (by decide)
  have ht8 :
      IsNyldon
        [true, false, true, true, false, false, true, true, false, true, false, false,
         true, true, false, false] ∧
      IsLongestNyldonProperSuffix
        [true, false, true, true, false, false, true, true, false, true, false, false,
         true, true, false, false]
        [true, false, false, true, true, false, false] :=
    isNyldon_and_lnps_of_split_of_lnps hbabbaabba.1 hw4.1 hbabbaabba.2 (by decide) (by decide)
  rw [← ht1_eq] at ht1
  rw [← ht2_eq] at ht2
  rw [← ht3_eq] at ht3
  rw [← ht4_eq] at ht4
  rw [← ht5_eq] at ht5
  rw [← ht6_eq] at ht6
  rw [← ht7_eq] at ht7
  rw [← ht8_eq] at ht8
  rw [← tmFactor_four] at hw4
  have hord := obs_lexicographical_order_tmk (k := 1) le_rfl
  have hbaa_le_t6 : [true, false, false] ≤ tmWord6 1 := by rw [ht6_eq]; decide
  have hbaa_le_t7 : [true, false, false] ≤ tmWord7 1 := by rw [ht7_eq]; decide
  have hw4_le_t6 : [true, false, false, true, true, false, false] ≤ tmWord6 1 := by
    rw [ht6_eq]; decide
  have ht9 := isNyldon_and_lnps_of_split_of_lnps ht1.1 ht6.1 ht1.2
    (lt_trans hord.2.2.1 (lt_trans hord.2.2.2.1 (lt_trans hord.2.2.2.2.1 hord.2.2.2.2.2.1)))
    hbaa_le_t6
  rw [← tmWord9_eq 1] at ht9
  have ht10 := isNyldon_and_lnps_of_split_of_lnps ht1.1 ht7.1 ht1.2
    (lt_trans hord.2.2.2.1 (lt_trans hord.2.2.2.2.1 hord.2.2.2.2.2.1))
    hbaa_le_t7
  rw [← tmWord10_eq 1] at ht10
  have ht11 := isNyldon_and_lnps_of_split_of_lnps ht8.1 ht6.1 ht8.2
    (lt_trans hord.2.2.1 hord.2.2.2.1) hw4_le_t6
  rw [← tmWord11_eq 1] at ht11
  have hbaa_le_t11 : [true, false, false] ≤ tmWord11 1 :=
    le_trans hbaa_le_t6 (le_of_lt (lt_trans hord.2.2.1 (lt_trans hord.2.2.2.1 hord.2.2.2.2.1)))
  have ht12 := isNyldon_and_lnps_of_split_of_lnps ht1.1 ht11.1 ht1.2
    hord.2.2.2.2.2.1 hbaa_le_t11
  rw [← tmWord12_eq 1] at ht12
  exact ⟨hw4.1, ⟨ht1.1, ht2.1, ht3.1, ht4.1, ht5.1, ht6.1, ht7.1, ht8.1, ht9.1, ht10.1,
    ht11.1, ht12.1⟩, by simpa only [tmFactor_four] using ht3.2⟩

/-- Simultaneous induction proving all 12 words in `\Pi_k` are Nyldon for all `k ≥ 1`, and
establishing all 12 rows of Table 1 (`table_R_k`) for all `k ≥ 2`. -/
private theorem pi_nyldon_and_table_induction :
    ∀ k : ℕ, 1 ≤ k →
      (IsNyldon (tmWord1 k) ∧ IsNyldon (tmWord2 k) ∧ IsNyldon (tmWord3 k) ∧
       IsNyldon (tmWord4 k) ∧ IsNyldon (tmWord5 k) ∧ IsNyldon (tmWord6 k) ∧
       IsNyldon (tmWord7 k) ∧ IsNyldon (tmWord8 k) ∧ IsNyldon (tmWord9 k) ∧
       IsNyldon (tmWord10 k) ∧ IsNyldon (tmWord11 k) ∧ IsNyldon (tmWord12 k)) ∧
      (∃ s₃, IsLongestNyldonProperSuffix (tmWord3 k) s₃ ∧ s₃ < tmWord4 k) ∧
      (2 ≤ k →
        IsLongestNyldonProperSuffix (tmWord1 k) (tmWord9 (k - 1)) ∧
        IsLongestNyldonProperSuffix (tmWord2 k) (tmWord10 (k - 1)) ∧
        IsLongestNyldonProperSuffix (tmWord3 k) (tmWord12 (k - 1)) ∧
        IsLongestNyldonProperSuffix (tmWord4 k) (tmWord4 (k - 1)) ∧
        IsLongestNyldonProperSuffix (tmWord5 k) (tmWord8 (k - 1)) ∧
        IsLongestNyldonProperSuffix (tmWord6 k) (tmWord9 (k - 1)) ∧
        IsLongestNyldonProperSuffix (tmWord7 k) (tmWord10 (k - 1)) ∧
        IsLongestNyldonProperSuffix (tmWord8 k) (tmWord12 (k - 1)) ∧
        IsLongestNyldonProperSuffix (tmWord9 k) (tmWord6 k) ∧
        IsLongestNyldonProperSuffix (tmWord10 k) (tmWord7 k) ∧
        IsLongestNyldonProperSuffix (tmWord11 k) (tmWord6 k) ∧
        IsLongestNyldonProperSuffix (tmWord12 k) (tmWord11 k)) := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero =>
    obtain ⟨_, hny, ht3l⟩ := pi_one_nyldon_and_t3_lnps
    have hw4_lt_t4 : tmFactor 4 < tmWord4 1 := by
      rw [tmFactor_four, tmWords_at_one.2.2.2.1]; decide
    refine ⟨hny, ⟨tmFactor 4, ht3l, hw4_lt_t4⟩, fun h2 => absurd h2 (by omega)⟩
  | succ d ih =>
    let k := 1 + d
    have hk1 : 1 ≤ k := by omega
    have hstep : 1 + (d + 1) = k + 1 := by omega
    rw [hstep]
    obtain ⟨⟨_, _, ht3, ht4, _, _, _, ht8, ht9, ht10, _, ht12⟩, ⟨s₃, hs₃l, hs₃lt⟩, _⟩ := ih
    have hordk := obs_lexicographical_order_tmk hk1
    have hordk1 := obs_lexicographical_order_tmk (k := k + 1) (by omega)
    -- Rows 1–5: `p = t_3(k)`, `s₁ = s₃ < t_4(k) ≤ s₀ < t_3(k)`
    have hr1 := isNyldon_and_lnps_of_split_of_lnps ht3 ht9 hs₃l
      (lt_trans hordk.2.2.2.2.2.2.2.2.1 (lt_trans hordk.2.2.2.2.2.2.2.2.2.1
        hordk.2.2.2.2.2.2.2.2.2.2))
      (le_of_lt (lt_of_lt_of_le hs₃lt (tmWord4_le_tmSubword hk1 (ℓ := 9) (by omega) (by omega))))
    rw [← tmWord1_succ_eq k] at hr1
    have hr2 := isNyldon_and_lnps_of_split_of_lnps ht3 ht10 hs₃l
      (lt_trans hordk.2.2.2.2.2.2.2.2.2.1 hordk.2.2.2.2.2.2.2.2.2.2)
      (le_of_lt (lt_of_lt_of_le hs₃lt (tmWord4_le_tmSubword hk1 (ℓ := 10) (by omega) (by omega))))
    rw [← tmWord2_succ_eq k] at hr2
    have hr3 := isNyldon_and_lnps_of_split_of_lnps ht3 ht12 hs₃l
      hordk.2.2.2.2.2.2.2.2.2.2
      (le_of_lt (lt_of_lt_of_le hs₃lt (tmWord4_le_tmSubword hk1 (ℓ := 12) (by omega) (by omega))))
    rw [← tmWord3_succ_eq k] at hr3
    have hr4 := isNyldon_and_lnps_of_split_of_lnps ht3 ht4 hs₃l
      (lt_trans hordk.1 (lt_trans hordk.2.1 (lt_trans hordk.2.2.1 (lt_trans hordk.2.2.2.1
        (lt_trans hordk.2.2.2.2.1 (lt_trans hordk.2.2.2.2.2.1 (lt_trans hordk.2.2.2.2.2.2.1
          (lt_trans hordk.2.2.2.2.2.2.2.1 (lt_trans hordk.2.2.2.2.2.2.2.2.1
            (lt_trans hordk.2.2.2.2.2.2.2.2.2.1 hordk.2.2.2.2.2.2.2.2.2.2))))))))))
      (le_of_lt hs₃lt)
    rw [← tmWord4_succ_eq k] at hr4
    have hr5 := isNyldon_and_lnps_of_split_of_lnps ht3 ht8 hs₃l
      (lt_trans hordk.2.2.2.2.1 (lt_trans hordk.2.2.2.2.2.1 (lt_trans hordk.2.2.2.2.2.2.1
        (lt_trans hordk.2.2.2.2.2.2.2.1 (lt_trans hordk.2.2.2.2.2.2.2.2.1
          (lt_trans hordk.2.2.2.2.2.2.2.2.2.1 hordk.2.2.2.2.2.2.2.2.2.2))))))
      (le_of_lt (lt_of_lt_of_le hs₃lt (tmWord4_le_tmSubword hk1 (ℓ := 8) (by omega) (by omega))))
    rw [← tmWord5_succ_eq k] at hr5
    -- Rows 6–8: `p = t_5(k+1)`, `s₁ = t_8(k) < s₀ ∈ {t_9(k), t_{10}(k), t_{12}(k)} < t_5(k+1)`
    have h8_lt_9 : tmWord8 k < tmWord9 k :=
      lt_trans hordk.2.2.2.2.1 (lt_trans hordk.2.2.2.2.2.1
        (lt_trans hordk.2.2.2.2.2.2.1 hordk.2.2.2.2.2.2.2.1))
    have hr6 := isNyldon_and_lnps_of_split_of_lnps hr5.1 ht9 hr5.2
      (tmSubword_lt_succ hk1 (ℓ₁ := 9) (ℓ₂ := 5) (by omega) (by omega) (by omega) (by omega))
      (le_of_lt h8_lt_9)
    rw [← tmWord6_succ_eq k] at hr6
    have hr7 := isNyldon_and_lnps_of_split_of_lnps hr5.1 ht10 hr5.2
      (tmSubword_lt_succ hk1 (ℓ₁ := 10) (ℓ₂ := 5) (by omega) (by omega) (by omega) (by omega))
      (le_of_lt (lt_trans h8_lt_9 hordk.2.2.2.2.2.2.2.2.1))
    rw [← tmWord7_succ_eq k] at hr7
    have hr8 := isNyldon_and_lnps_of_split_of_lnps hr5.1 ht12 hr5.2
      (tmSubword_lt_succ hk1 (ℓ₁ := 12) (ℓ₂ := 5) (by omega) (by omega) (by omega) (by omega))
      (le_of_lt (lt_trans h8_lt_9 (lt_trans hordk.2.2.2.2.2.2.2.2.1
        hordk.2.2.2.2.2.2.2.2.2.1)))
    rw [← tmWord8_succ_eq k] at hr8
    -- Rows 9–10: `p = t_1(k+1)`, `s₁ = t_9(k) < s₀ ∈ {t_6(k+1), t_7(k+1)} < t_1(k+1)`
    have hr9 := isNyldon_and_lnps_of_split_of_lnps hr1.1 hr6.1 hr1.2
      (lt_trans hordk1.2.2.1 (lt_trans hordk1.2.2.2.1 (lt_trans hordk1.2.2.2.2.1
        hordk1.2.2.2.2.2.1)))
      (le_of_lt (tmSubword_lt_succ hk1 (ℓ₁ := 9) (ℓ₂ := 6) (by omega) (by omega)
        (by omega) (by omega)))
    rw [← tmWord9_eq (k + 1)] at hr9
    have hr10 := isNyldon_and_lnps_of_split_of_lnps hr1.1 hr7.1 hr1.2
      (lt_trans hordk1.2.2.2.1 (lt_trans hordk1.2.2.2.2.1 hordk1.2.2.2.2.2.1))
      (le_of_lt (tmSubword_lt_succ hk1 (ℓ₁ := 9) (ℓ₂ := 7) (by omega) (by omega)
        (by omega) (by omega)))
    rw [← tmWord10_eq (k + 1)] at hr10
    -- Row 11: `p = t_8(k+1)`, `s₁ = t_{12}(k) < t_6(k+1) < t_8(k+1)`
    have hr11 := isNyldon_and_lnps_of_split_of_lnps hr8.1 hr6.1 hr8.2
      (lt_trans hordk1.2.2.1 hordk1.2.2.2.1)
      (le_of_lt (tmSubword_lt_succ hk1 (ℓ₁ := 12) (ℓ₂ := 6) (by omega) (by omega)
        (by omega) (by omega)))
    rw [← tmWord11_eq (k + 1)] at hr11
    -- Row 12: `p = t_1(k+1)`, `s₁ = t_9(k) < t_{11}(k+1) < t_1(k+1)`
    have hr12 := isNyldon_and_lnps_of_split_of_lnps hr1.1 hr11.1 hr1.2
      hordk1.2.2.2.2.2.1
      (le_of_lt (tmSubword_lt_succ hk1 (ℓ₁ := 9) (ℓ₂ := 11) (by omega) (by omega)
        (by omega) (by omega)))
    rw [← tmWord12_eq (k + 1)] at hr12
    have h12_lt_4 : tmWord12 k < tmWord4 (k + 1) :=
      tmSubword_lt_succ hk1 (ℓ₁ := 12) (ℓ₂ := 4) (by omega) (by omega) (by omega) (by omega)
    refine ⟨⟨hr1.1, hr2.1, hr3.1, hr4.1, hr5.1, hr6.1, hr7.1, hr8.1, hr9.1, hr10.1,
      hr11.1, hr12.1⟩, ⟨tmWord12 k, hr3.2, h12_lt_4⟩, fun _ => ?_⟩
    simp only [Nat.add_sub_cancel]
    exact ⟨hr1.2, hr2.2, hr3.2, hr4.2, hr5.2, hr6.2, hr7.2, hr8.2, hr9.2, hr10.2, hr11.2, hr12.2⟩

/-- **Lemma (`\ref{lem:many-Nyldon}`, `main.tex:535-537`)**:
For every `k ≥ 1` and `\ell \in [1, 12]`, `t_\ell(k) \in \Pi_k` is a Nyldon word. -/
theorem isNyldon_tmSubword {k ℓ : ℕ} (hk : 1 ≤ k) (h1 : 1 ≤ ℓ) (h12 : ℓ ≤ 12) :
    IsNyldon (tmSubword ℓ k) := by
  obtain ⟨⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12'⟩, _, _⟩ :=
    pi_nyldon_and_table_induction k hk
  interval_cases ℓ <;> simpa only [tmSubword]

/-- All 12 `lnps` entries of Table 1 (`table_R_k`, `main.tex:554-576`) hold for every `k ≥ 2`. -/
theorem table_R_k_lnps {k : ℕ} (hk : 2 ≤ k) :
    lnps (tmWord1 k) = tmWord9 (k - 1) ∧
    lnps (tmWord2 k) = tmWord10 (k - 1) ∧
    lnps (tmWord3 k) = tmWord12 (k - 1) ∧
    lnps (tmWord4 k) = tmWord4 (k - 1) ∧
    lnps (tmWord5 k) = tmWord8 (k - 1) ∧
    lnps (tmWord6 k) = tmWord9 (k - 1) ∧
    lnps (tmWord7 k) = tmWord10 (k - 1) ∧
    lnps (tmWord8 k) = tmWord12 (k - 1) ∧
    lnps (tmWord9 k) = tmWord6 k ∧
    lnps (tmWord10 k) = tmWord7 k ∧
    lnps (tmWord11 k) = tmWord6 k ∧
    lnps (tmWord12 k) = tmWord11 k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    (pi_nyldon_and_table_induction k (by omega)).2.2 hk
  exact ⟨(lnps_eq_iff h1.two_le_length).mpr h1, (lnps_eq_iff h2.two_le_length).mpr h2,
    (lnps_eq_iff h3.two_le_length).mpr h3, (lnps_eq_iff h4.two_le_length).mpr h4,
    (lnps_eq_iff h5.two_le_length).mpr h5, (lnps_eq_iff h6.two_le_length).mpr h6,
    (lnps_eq_iff h7.two_le_length).mpr h7, (lnps_eq_iff h8.two_le_length).mpr h8,
    (lnps_eq_iff h9.two_le_length).mpr h9, (lnps_eq_iff h10.two_le_length).mpr h10,
    (lnps_eq_iff h11.two_le_length).mpr h11, (lnps_eq_iff h12.two_le_length).mpr h12⟩

/-- **Lemma (`\ref{lem:Nyldon-prop}`, `main.tex:953-955`)**:
For every `n ≥ 1`, `w_n` is a Nyldon word. -/
theorem isNyldon_tmFactor {n : ℕ} (hn : 1 ≤ n) : IsNyldon (tmFactor n) := by
  match n with
  | 0 => omega
  | 1 => rw [tmFactor_one]; exact isNyldon_singleton false
  | 2 => rw [tmFactor_two]; exact isNyldon_singleton true
  | 3 =>
    rw [tmFactor_three]
    exact (isNyldon_and_lnps_of_split_singleton (isNyldon_singleton false) (by decide)).1
  | 4 => exact pi_one_nyldon_and_t3_lnps.1
  | m + 5 =>
    rw [tmFactor_eq_tmWord12 (by omega)]
    exact isNyldon_tmSubword (k := m + 5 - 4) (ℓ := 12) (by omega) (by omega) (by omega)

/-- **Theorem 3** (`\ref{thm:NylF_TM}`, `main.tex:399-406`):
The sequence `(w_n)_{n \ge 1}` is a lexicographically non-decreasing sequence of Nyldon words
whose infinite concatenation equals the infinite Thue-Morse word `\mathcal{TM}` (both as
`Cslib.ωSequence.flatten` and as a topological limit in `Cslib.ωSequence Bool`). -/
theorem infThueMorse_nyldon_factorization :
    tmFactorSeq.flatten = infThueMorse ∧
    Filter.Tendsto (fun n ↦ (tmFactorSeq.take n).flatten ++ω ωSequence.const false)
      Filter.atTop (nhds infThueMorse) ∧
    (∀ n, 1 ≤ n → tmFactor n ≤ tmFactor (n + 1)) ∧
    (∀ n, 1 ≤ n → IsNyldon (tmFactor n)) :=
  ⟨flatten_tmFactorSeq_eq_infThueMorse, tendsto_tmFactor_prod_infThueMorse,
    fun _ hn => tmFactor_le_succ hn, fun _ hn => isNyldon_tmFactor hn⟩

end ManyNyldon

section FiniteTMFactorization

private theorem isChain_dropLast_aux {R : List Bool → List Bool → Prop} {l : List (List Bool)}
    (h : l.IsChain R) : l.dropLast.IsChain R := by
  induction h with
  | nil => exact .nil
  | singleton _ => exact .nil
  | @cons_cons a b t hab ht ih =>
    cases t with
    | nil => exact .singleton a
    | cons c cs => exact List.IsChain.cons_cons hab ih

/-- Helper: extending the last factor of a Nyldon factorization by a nonempty suffix and appending
a strictly larger Nyldon word preserves the chain property. -/
private theorem isChain_dropLast_append_two {xs : List (List Bool)} {x y : List Bool}
    (hch : xs.IsChain (· ≤ ·)) (hne : xs ≠ []) (hlast_lt : xs.getLast hne < x) (hxy : x < y) :
    (xs.dropLast ++ [x, y]).IsChain (· ≤ ·) := by
  by_cases hdl : xs.dropLast = []
  · rw [hdl, List.nil_append, List.isChain_pair]
    exact le_of_lt hxy
  · have hdl_ch : xs.dropLast.IsChain (· ≤ ·) := isChain_dropLast_aux hch
    have hlink : xs.dropLast.getLast hdl ≤ xs.getLast hne := by
      have h1 : xs = xs.dropLast.dropLast ++ [xs.dropLast.getLast hdl, xs.getLast hne] := by
        calc
          xs = xs.dropLast ++ [xs.getLast hne] := (List.dropLast_append_getLast hne).symm
          _ = (xs.dropLast.dropLast ++ [xs.dropLast.getLast hdl]) ++ [xs.getLast hne] := by
            rw [List.dropLast_append_getLast hdl]
          _ = xs.dropLast.dropLast ++ [xs.dropLast.getLast hdl, xs.getLast hne] := by
            simp only [List.append_assoc, List.singleton_append]
      rw [h1, List.isChain_append_cons_cons] at hch
      exact hch.2.1
    rw [← List.dropLast_append_getLast hdl, List.append_assoc, List.singleton_append,
      List.isChain_append_cons_cons]
    refine ⟨?_, le_trans hlink (le_of_lt hlast_lt), List.isChain_pair.mpr (le_of_lt hxy)⟩
    rw [List.dropLast_append_getLast hdl]
    exact hdl_ch

/-- Concrete Nyldon factorizations of `TM_0, TM_1, TM_2, TM_3` (`main.tex:307`). -/
theorem nyldonFactorization_thueMorse_small :
    nyldonFactorization (thueMorse 0) = [[false]] ∧
    nyldonFactorization (thueMorse 1) = [[false], [true]] ∧
    nyldonFactorization (thueMorse 2) = [[false], [true], [true, false]] ∧
    nyldonFactorization (thueMorse 3) =
      [[false], [true], [true, false], [true, false, false, true]] := by
  have ha : IsNyldon [false] := isNyldon_singleton false
  have hb : IsNyldon [true] := isNyldon_singleton true
  have hba := isNyldon_and_lnps_of_split_singleton ha (by decide : [false] < [true])
  have hbaa := isNyldon_and_lnps_of_split_of_lnps hba.1 ha hba.2 (by decide) le_rfl
  have hbaab := isNyldon_and_lnps_of_split_of_lnps hbaa.1 hb hbaa.2 (by decide) (by decide)
  refine ⟨by rw [thueMorse_zero]; exact nyldonFactorization_of_isNyldon ha, ?_, ?_, ?_⟩
  · rw [nyldonFactorization_eq_iff, thueMorse_one]
    refine IsNyldonFactorization.mk (by decide) ?_ (List.isChain_pair.mpr (by decide))
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> assumption
  · rw [nyldonFactorization_eq_iff, thueMorse_two]
    refine IsNyldonFactorization.mk (by decide) ?_ ?_
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hba.1
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨by decide, by decide⟩
  · rw [nyldonFactorization_eq_iff, thueMorse_three]
    refine IsNyldonFactorization.mk (by decide) ?_ ?_
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hba.1
      · exact hbaab.1
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨by decide, by decide, by decide⟩

/-- Inductive characterization of `NF(TM_{2k})` and `NF(TM_{2k+1})` for every `k ≥ 2`, tracking
the last factor of `NF(TM_{2k-1})` and the exact factor count `k + 2`. -/
private theorem nyldonFactorization_thueMorse_ind :
    ∀ k : ℕ, 2 ≤ k →
      ∃ hne : nyldonFactorization (thueMorse (2 * k - 1)) ≠ [],
        (nyldonFactorization (thueMorse (2 * k - 1))).length = k + 2 ∧
        (3 ≤ k → (nyldonFactorization (thueMorse (2 * k - 1))).getLast hne = tmWord10 (k - 2)) ∧
        nyldonFactorization (thueMorse (2 * k)) =
          (nyldonFactorization (thueMorse (2 * k - 1))).dropLast ++
            [(nyldonFactorization (thueMorse (2 * k - 1))).getLast hne ++
              flipWord (thueMorse (2 * k - 2)).dropLast,
             true :: thueMorse (2 * k - 2)] ∧
        nyldonFactorization (thueMorse (2 * k + 1)) =
          (nyldonFactorization (thueMorse (2 * k - 1))).dropLast ++
            [(nyldonFactorization (thueMorse (2 * k - 1))).getLast hne ++
              flipWord (thueMorse (2 * k - 2)).dropLast,
             true :: (thueMorse (2 * k - 2) ++ flipWord (thueMorse (2 * k)))] := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero =>
    have htm3 := nyldonFactorization_thueMorse_small.2.2.2
    have hne : nyldonFactorization (thueMorse 3) ≠ [] := by rw [htm3]; decide
    have hlast : (nyldonFactorization (thueMorse 3)).getLast hne = [true, false, false, true] := by
      simp only [htm3]; rfl
    have hdrop : (nyldonFactorization (thueMorse 3)).dropLast =
        [[false], [true], [true, false]] := by
      rw [htm3]; rfl
    have hX : [true, false, false, true] ++ flipWord (thueMorse 2).dropLast = tmFactor 4 := by
      rw [thueMorse_two, tmFactor_four, flipWord_dropLast]
      simp only [flipWord_cons, flipWord_nil]
      decide
    have hY : true :: thueMorse 2 = tmWord4 1 := rfl
    have hZ : true :: (thueMorse 2 ++ flipWord (thueMorse 4)) = tmWord10 1 := rfl
    have hba_ny : IsNyldon [true, false] := by
      simpa only [tmFactor_three] using isNyldon_tmFactor (n := 3) (by omega)
    have hX_ny : IsNyldon (tmFactor 4) := isNyldon_tmFactor (n := 4) (by omega)
    have hY_ny : IsNyldon (tmWord4 1) := isNyldon_tmSubword (k := 1) (ℓ := 4) le_rfl (by omega)
      (by omega)
    have hZ_ny : IsNyldon (tmWord10 1) := isNyldon_tmSubword (k := 1) (ℓ := 10) le_rfl (by omega)
      (by omega)
    have hXY : tmFactor 4 < tmWord4 1 := by
      rw [tmFactor_four, tmWords_at_one.2.2.2.1]; decide
    have hYZ : tmWord4 1 < tmWord10 1 := by
      have h := obs_lexicographical_order_tmk (k := 1) le_rfl
      exact lt_trans h.1 (lt_trans h.2.1 (lt_trans h.2.2.1 (lt_trans h.2.2.2.1
        (lt_trans h.2.2.2.2.1 (lt_trans h.2.2.2.2.2.1 (lt_trans h.2.2.2.2.2.2.1
          (lt_trans h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1)))))))
    have hXZ : tmFactor 4 < tmWord10 1 := lt_trans hXY hYZ
    have hnf4 : nyldonFactorization (thueMorse 4) =
        (nyldonFactorization (thueMorse 3)).dropLast ++
          [(nyldonFactorization (thueMorse 3)).getLast hne ++ flipWord (thueMorse 2).dropLast,
           true :: thueMorse 2] := by
      rw [nyldonFactorization_eq_iff, hdrop, hlast, hX, hY]
      refine IsNyldonFactorization.mk ?_ ?_ ?_
      · rw [tmFactor_four, tmWords_at_one.2.2.2.1, thueMorse_four]; decide
      · intro u hu
        simp only [List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact isNyldon_singleton false
        · exact isNyldon_singleton true
        · exact hba_ny
        · exact hX_ny
        · exact hY_ny
      · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
          List.isChain_singleton, and_true]
        refine ⟨by decide, by decide, ?_, le_of_lt hXY⟩
        rw [tmFactor_four]; decide
    have hnf5 : nyldonFactorization (thueMorse 5) =
        (nyldonFactorization (thueMorse 3)).dropLast ++
          [(nyldonFactorization (thueMorse 3)).getLast hne ++ flipWord (thueMorse 2).dropLast,
           true :: (thueMorse 2 ++ flipWord (thueMorse 4))] := by
      rw [nyldonFactorization_eq_iff, hdrop, hlast, hX, hZ]
      refine IsNyldonFactorization.mk ?_ ?_ ?_
      · have h4 := (nyldonFactorization_eq_iff.mp hnf4).flatten_eq
        rw [hdrop, hlast, hX, hY] at h4
        conv_rhs => rw [thueMorse_succ 4]; arg 1; rw [← h4]
        simp only [List.cons_append, List.nil_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, tmWord10, tmWord4, List.append_assoc]
      · intro u hu
        simp only [List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact isNyldon_singleton false
        · exact isNyldon_singleton true
        · exact hba_ny
        · exact hX_ny
        · exact hZ_ny
      · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
          List.isChain_singleton, and_true]
        refine ⟨by decide, by decide, ?_, le_of_lt hXZ⟩
        rw [tmFactor_four]; decide
    refine ⟨hne, by rw [htm3]; rfl, fun h3 => absurd h3 (by omega), hnf4, hnf5⟩
  | succ d ih =>
    let k := 2 + d
    have hstep : 2 + (d + 1) = k + 1 := by omega
    rw [hstep]
    obtain ⟨hne_prev, hlen_prev, _, _, hnf_odd_prev⟩ := ih
    have h2k1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h2k0 : 2 * (k + 1) - 2 = 2 * k := by omega
    set xs := nyldonFactorization (thueMorse (2 * (k + 1) - 1)) with hxs_def
    have hxs_eq : xs = (nyldonFactorization (thueMorse (2 * k - 1))).dropLast ++
        [(nyldonFactorization (thueMorse (2 * k - 1))).getLast hne_prev ++
          flipWord (thueMorse (2 * k - 2)).dropLast,
         true :: (thueMorse (2 * k - 2) ++ flipWord (thueMorse (2 * k)))] := by
      simpa only [hxs_def, h2k1] using hnf_odd_prev
    have hxs_ne : xs ≠ [] := by
      rw [hxs_eq]
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hxs_len : xs.length = (k + 1) + 2 := by
      rw [hxs_eq, List.length_append, List.length_dropLast, hlen_prev]
      simp only [List.length_cons, List.length_nil]
      omega
    have hlast_eq : xs.getLast hxs_ne = tmWord10 (k - 1) := by
      have hget : xs.getLast hxs_ne =
          true :: (thueMorse (2 * k - 2) ++ flipWord (thueMorse (2 * k))) := by
        simp [hxs_eq]
      rw [hget]
      have ha : 2 * (k - 1) = 2 * k - 2 := by omega
      simp only [tmWord10, ha]
      rw [show 2 * k - 2 + 2 = 2 * k by omega]
    have hxs_spec := nyldonFactorization_spec (thueMorse (2 * (k + 1) - 1))
    let X := xs.getLast hxs_ne ++ flipWord (thueMorse (2 * (k + 1) - 2)).dropLast
    let Y := true :: thueMorse (2 * (k + 1) - 2)
    let Z := true :: (thueMorse (2 * (k + 1) - 2) ++ flipWord (thueMorse (2 * (k + 1))))
    have hX_eq : X = tmWord12 (k - 1) := by
      have hb : 2 * (k - 1) + 2 = 2 * k := by omega
      simp only [X, hlast_eq, h2k0, tmWord10, tmWord12, hb, List.cons_append, List.append_assoc]
    have hY_eq : Y = tmWord4 k := by simp only [Y, h2k0, tmWord4]
    have hZ_eq : Z = tmWord10 k := by
      have hc : 2 * (k + 1) = 2 * k + 2 := by omega
      simp only [Z, hc, Nat.add_sub_cancel, tmWord10]
    have hflip_ne : flipWord (thueMorse (2 * (k + 1) - 2)).dropLast ≠ [] := by
      rw [h2k0]
      exact flipWord_dropLast_ne_nil (by omega)
    have hlast_lt_X : xs.getLast hxs_ne < X := lex_lt_append_right _ hflip_ne
    have hXY : X < Y := by
      rw [hX_eq, hY_eq]
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1]
      exact tmSubword_lt_succ (k := k - 1) (ℓ₁ := 12) (ℓ₂ := 4) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    have hYZ : Y < Z := by
      simp only [Y, Z, ← List.cons_append]
      exact lex_lt_append_right _ (by
        intro h
        have := congrArg List.length h
        simp only [flipWord_length, thueMorse_length, List.length_nil] at this
        exact Nat.ne_of_gt (Nat.two_pow_pos _) this)
    have hXZ : X < Z := lt_trans hXY hYZ
    have hX_ny : IsNyldon X :=
      hX_eq ▸ isNyldon_tmSubword (k := k - 1) (ℓ := 12) (by omega) (by omega) (by omega)
    have hY_ny : IsNyldon Y :=
      hY_eq ▸ isNyldon_tmSubword (k := k) (ℓ := 4) (by omega) (by omega) (by omega)
    have hZ_ny : IsNyldon Z :=
      hZ_eq ▸ isNyldon_tmSubword (k := k) (ℓ := 10) (by omega) (by omega) (by omega)
    have hflat_even : (xs.dropLast ++ [X, Y]).flatten = thueMorse (2 * (k + 1)) := by
      have hpre : xs.dropLast.flatten ++ xs.getLast hxs_ne = thueMorse (2 * k + 1) := by
        have h1 : xs.dropLast.flatten ++ xs.getLast hxs_ne = xs.flatten := by
          conv_rhs => rw [← List.dropLast_append_getLast hxs_ne]
          simp only [List.flatten_append, List.flatten_singleton]
        rw [h1, ← h2k1]
        exact hxs_spec.flatten_eq
      have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        X, Y, h2k2, Nat.add_sub_cancel, thueMorse_even_split k]
      rw [← List.append_assoc, ← List.append_assoc, hpre]
      simp only [List.append_assoc, List.singleton_append]
    have hflat_odd : (xs.dropLast ++ [X, Z]).flatten = thueMorse (2 * (k + 1) + 1) := by
      conv_rhs => rw [thueMorse_succ]; arg 1; rw [← hflat_even]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        Y, Z, List.cons_append, List.append_assoc]
    have hnf_even : nyldonFactorization (thueMorse (2 * (k + 1))) = xs.dropLast ++ [X, Y] := by
      rw [nyldonFactorization_eq_iff]
      refine IsNyldonFactorization.mk hflat_even ?_
        (isChain_dropLast_append_two hxs_spec.isChain hxs_ne hlast_lt_X hXY)
      intro u hu
      rcases List.mem_append.mp hu with hm | hm
      · exact hxs_spec.isNyldon_of_mem ((List.dropLast_sublist _).subset hm)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact hX_ny
        · exact hY_ny
    have hnf_odd : nyldonFactorization (thueMorse (2 * (k + 1) + 1)) = xs.dropLast ++ [X, Z] := by
      rw [nyldonFactorization_eq_iff]
      refine IsNyldonFactorization.mk hflat_odd ?_
        (isChain_dropLast_append_two hxs_spec.isChain hxs_ne hlast_lt_X hXZ)
      intro u hu
      rcases List.mem_append.mp hu with hm | hm
      · exact hxs_spec.isNyldon_of_mem ((List.dropLast_sublist _).subset hm)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact hX_ny
        · exact hZ_ny
    refine ⟨hxs_ne, hxs_len, fun _ => ?_, hnf_even, hnf_odd⟩
    have hsub : k + 1 - 2 = k - 1 := by omega
    rw [hsub]
    exact hlast_eq

/-- Number of factors in `NF(TM_{2k-1})` for `k ≥ 2`: `c_k = k + 2`. -/
theorem nyldonFactorization_thueMorse_odd_length {k : ℕ} (hk : 2 ≤ k) :
    (nyldonFactorization (thueMorse (2 * k - 1))).length = k + 2 :=
  (nyldonFactorization_thueMorse_ind k hk).choose_spec.1

/-- **Theorem 2 (even case)** (`\ref{nyldon_fac_of_tmk}`, `main.tex:292-301`):
For every `k ≥ 2`, if `NF(TM_{2k-1}) = x_1, ..., x_{c_k}` (so `init = x_1, ..., x_{c_k - 1}` and
`last = x_{c_k}`), then
`NF(TM_{2k}) = x_1, ..., x_{c_k - 1}, x_{c_k} · \overline{TM_{2k-2}'}, b · TM_{2k-2}`. -/
theorem nyldonFactorization_thueMorse_even {k : ℕ} (hk : 2 ≤ k)
    {init : List (List Bool)} {last : List Bool}
    (hprev : nyldonFactorization (thueMorse (2 * k - 1)) = init ++ [last]) :
    nyldonFactorization (thueMorse (2 * k)) =
      init ++ [last ++ flipWord (thueMorse (2 * k - 2)).dropLast,
        true :: thueMorse (2 * k - 2)] := by
  obtain ⟨hne, _, _, heven, _⟩ := nyldonFactorization_thueMorse_ind k hk
  have hdl : (nyldonFactorization (thueMorse (2 * k - 1))).dropLast = init := by
    rw [hprev, List.dropLast_concat]
  have hgl : (nyldonFactorization (thueMorse (2 * k - 1))).getLast hne = last := by
    simp [hprev]
  rw [heven, hdl, hgl]

/-- **Theorem 2 (odd case)** (`\ref{nyldon_fac_of_tmk}`, `main.tex:292-301`):
For every `k ≥ 2`, if `NF(TM_{2k-1}) = x_1, ..., x_{c_k}`, then
`NF(TM_{2k+1}) = x_1, ..., x_{c_k - 1}, x_{c_k} · \overline{TM_{2k-2}'},
b · TM_{2k-2} · \overline{TM_{2k}}`. -/
theorem nyldonFactorization_thueMorse_odd {k : ℕ} (hk : 2 ≤ k)
    {init : List (List Bool)} {last : List Bool}
    (hprev : nyldonFactorization (thueMorse (2 * k - 1)) = init ++ [last]) :
    nyldonFactorization (thueMorse (2 * k + 1)) =
      init ++ [last ++ flipWord (thueMorse (2 * k - 2)).dropLast,
        true :: (thueMorse (2 * k - 2) ++ flipWord (thueMorse (2 * k)))] := by
  obtain ⟨hne, _, _, _, hodd⟩ := nyldonFactorization_thueMorse_ind k hk
  have hdl : (nyldonFactorization (thueMorse (2 * k - 1))).dropLast = init := by
    rw [hprev, List.dropLast_concat]
  have hgl : (nyldonFactorization (thueMorse (2 * k - 1))).getLast hne = last := by
    simp [hprev]
  rw [hodd, hdl, hgl]

/-- **Theorem 2 (unified statement)** (`\ref{nyldon_fac_of_tmk}`, `main.tex:292-301`):
For every `n ≥ 4`, writing `k = n / 2` (so `n = 2k` or `n = 2k + 1` with `k ≥ 2`),
`NF(TM_{2k-1})` is nonempty and decomposes as `init ++ [last]`, and `NF(TM_n)` is obtained by
extending `last` with `\overline{TM_{2k-2}'}` and appending `b · TM_{2k-2}` (if `n` is even)
or `b · TM_{2k-2} · \overline{TM_{2k}}` (if `n` is odd). -/
theorem nyldonFactorization_thueMorse {n : ℕ} (hn : 4 ≤ n) :
    ∃ (init : List (List Bool)) (last : List Bool),
      nyldonFactorization (thueMorse (2 * (n / 2) - 1)) = init ++ [last] ∧
      nyldonFactorization (thueMorse n) =
        if n % 2 = 0 then
          init ++ [last ++ flipWord (thueMorse (2 * (n / 2) - 2)).dropLast,
            true :: thueMorse (2 * (n / 2) - 2)]
        else
          init ++ [last ++ flipWord (thueMorse (2 * (n / 2) - 2)).dropLast,
            true :: (thueMorse (2 * (n / 2) - 2) ++ flipWord (thueMorse (2 * (n / 2))))] := by
  let k := n / 2
  have hk : 2 ≤ k := by omega
  obtain ⟨hne, _, _, heven, hodd⟩ := nyldonFactorization_thueMorse_ind k hk
  refine ⟨(nyldonFactorization (thueMorse (2 * k - 1))).dropLast,
    (nyldonFactorization (thueMorse (2 * k - 1))).getLast hne,
    (List.dropLast_append_getLast hne).symm, ?_⟩
  by_cases hpar : n % 2 = 0
  · have hnk : n = 2 * k := by omega
    simp only [hpar, ↓reduceIte]
    conv_lhs => rw [hnk]
    exact heven
  · have hnk : n = 2 * k + 1 := by omega
    simp only [hpar, ↓reduceIte]
    conv_lhs => rw [hnk]
    exact hodd

/-- Formalization-note witness for the subscript `x_{c_{k-1}}` vs `x_{c_k - 1}` in Theorem 2
(`main.tex:297-298`): defining `c_k = |NF(TM_{2k-1})|`, at `k = 2` (`n = 4`) we have `c_1 = 2`
while `c_2 - 1 = 3`, so taking only the first `c_1 = 2` factors of `NF(TM_3)` omits `x_3 = ba`
and does not yield `NF(TM_4)`. For all `k ≥ 3`, `c_{k-1} = k + 1 = c_k - 1`. -/
theorem nyldonFactorization_thueMorse_literal_subscript_ne_at_two :
    let c₁ := (nyldonFactorization (thueMorse 1)).length
    let xs := nyldonFactorization (thueMorse 3)
    c₁ = 2 ∧ xs.length - 1 = 3 ∧
      xs.take c₁ ++ [xs.getLast (by simp [xs, nyldonFactorization_thueMorse_small]) ++
          flipWord (thueMorse 2).dropLast, true :: thueMorse 2] ≠
        nyldonFactorization (thueMorse 4) := by
  have h1 := nyldonFactorization_thueMorse_small.2.1
  have h3 := nyldonFactorization_thueMorse_small.2.2.2
  have h4 : nyldonFactorization (thueMorse 4) =
      [[false], [true], [true, false]] ++
        [[true, false, false, true] ++ flipWord (thueMorse 2).dropLast, true :: thueMorse 2] :=
    nyldonFactorization_thueMorse_even (k := 2) le_rfl (init := [[false], [true], [true, false]])
      (last := [true, false, false, true]) h3
  refine ⟨by rw [h1]; rfl, by rw [h3]; rfl, ?_⟩
  intro heq
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_take, List.length_cons, List.length_nil,
    h1, h3, h4] at hlen
  omega

end FiniteTMFactorization

end Papers.arxiv_2507_23659
