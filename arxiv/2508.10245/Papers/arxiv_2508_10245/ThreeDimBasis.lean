module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Manuel Kauers, Doron
   Zeilberger, "The Challenge of Computing Geode Numbers", arXiv:2508.10245,
   https://arxiv.org/abs/2508.10245. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Papers.arxiv_2508_10245.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Geode Numbers: Binomial-Sum Representation and Elementary Shift Identities

This module establishes the explicit single-sum binomial representation and holonomic rank-2
first-order inhomogeneous shift identities for the three-dimensional Geode numbers
$G(m_1, m_2, m_3)$ (`Cgeode.tex:85-98, 139-237`):

1. **Three-dimensional Geode and hyper-Catalan numbers** (`geode3`, `hyperCatalan3`).
2. **Auxiliary binomial sum** `geode3AuxSum`:
   $$S(A, B, C, m_3) := \sum_{r=0}^{m_3} \frac{1}{A + r} \binom{m_3}{r} \binom{B}{C - r}.$$
3. **Four elementary first-order inhomogeneous shift identities** for $S(A, B, C, m_3)$
   (`geode3AuxSum_step_m3`, `geode3AuxSum_step_BC`, `geode3AuxSum_step_B`,
   `geode3AuxSum_step_AC`).
4. **Explicit single-sum formula for $G(m_1, m_2, m_3)$** (`geode3_eq_closed_sum`):
   $$G(m_1, m_2, m_3) =
     \frac{(m_1 + m_2 + m_3)!}{m_1!\, m_2!\, m_3!}
       \sum_{r=0}^{m_3} \frac{1}{2(m_1 + m_2 + m_3) + 3 + r}
         \binom{m_3}{r} \binom{2m_1 + 3m_2 + 3m_3 + 3}{m_1 + m_2 + m_3 + 1 - r},$$
   verified via the uniqueness theorem `geodeNumber_unique_of_step_sum` (`Cgeode.tex:220-237`).
5. **Positivity and concrete benchmark values** (`geode3_pos`, `geode3_one_one_one`,
   `geode3_two_two_two`, `geode3_four_seven_eight`; `Cgeode.tex:91, 187`).
6. **Composite $\Delta = (2, 2, 1, 0)$ shift identity** (`geode3AuxSum_step_2210`).
-/

public section

namespace Papers.arxiv_2508_10245

open scoped BigOperators
open Finset

/-- Three-dimensional hyper-Catalan number $C(m_1, m_2, m_3)$ (`Cgeode.tex:63, 222`). -/
def hyperCatalan3 (m₁ m₂ m₃ : ℕ) : ℚ :=
  hyperCatalan ![m₁, m₂, m₃]

theorem hyperCatalan3_def (m₁ m₂ m₃ : ℕ) :
    hyperCatalan3 m₁ m₂ m₃ = hyperCatalan ![m₁, m₂, m₃] := by rfl

/-- Three-dimensional Geode number $G(m_1, m_2, m_3)$ (`Cgeode.tex:85-86, 139`). -/
noncomputable def geode3 (m₁ m₂ m₃ : ℕ) : ℚ :=
  geodeNumber ![m₁, m₂, m₃]

theorem geode3_def (m₁ m₂ m₃ : ℕ) :
    geode3 m₁ m₂ m₃ = geodeNumber ![m₁, m₂, m₃] := by rfl

theorem indexSum_triple (m₁ m₂ m₃ : ℕ) :
    indexSum ![m₁, m₂, m₃] = m₁ + m₂ + m₃ := by
  simp [indexSum_def, Fin.sum_univ_three, add_assoc]

theorem hyperCatalanDenWeight_triple (m₁ m₂ m₃ : ℕ) :
    hyperCatalanDenWeight ![m₁, m₂, m₃] = m₁ + 2 * m₂ + 3 * m₃ := by
  simp [hyperCatalanDenWeight_def, Fin.sum_univ_three, add_assoc]

theorem hyperCatalanNumWeight_triple (m₁ m₂ m₃ : ℕ) :
    hyperCatalanNumWeight ![m₁, m₂, m₃] = 2 * m₁ + 3 * m₂ + 4 * m₃ := by
  simp [hyperCatalanNumWeight_def, Fin.sum_univ_three, add_assoc]

/-- Explicit factorial formula for the three-dimensional hyper-Catalan numbers:
$$C(m_1, m_2, m_3) =
  \frac{(2m_1 + 3m_2 + 4m_3)!}{(1 + m_1 + 2m_2 + 3m_3)!\, m_1!\, m_2!\, m_3!}.$$ -/
theorem hyperCatalan3_eq (m₁ m₂ m₃ : ℕ) :
    hyperCatalan3 m₁ m₂ m₃ =
      (((2 * m₁ + 3 * m₂ + 4 * m₃).factorial : ℕ) : ℚ) /
        ((((1 + m₁ + 2 * m₂ + 3 * m₃).factorial : ℕ) : ℚ) *
          (m₁.factorial : ℚ) * (m₂.factorial : ℚ) * (m₃.factorial : ℚ)) := by
  rw [hyperCatalan3_def, hyperCatalan_def, hyperCatalanNumWeight_triple,
    hyperCatalanDenWeight_triple, Fin.prod_univ_three]
  have h0 : (![m₁, m₂, m₃] : Fin 3 → ℕ) 0 = m₁ := rfl
  have h1 : (![m₁, m₂, m₃] : Fin 3 → ℕ) 1 = m₂ := rfl
  have h2 : (![m₁, m₂, m₃] : Fin 3 → ℕ) 2 = m₃ := rfl
  rw [h0, h1, h2]
  have hadd : 1 + (m₁ + 2 * m₂ + 3 * m₃) = 1 + m₁ + 2 * m₂ + 3 * m₃ := by omega
  rw [hadd]
  ring_nf

/-- Three-dimensional step-sum recurrence (`Cgeode.tex:220-222`):
$$G(m_1 - 1, m_2, m_3) + G(m_1, m_2 - 1, m_3) + G(m_1, m_2, m_3 - 1) = C(m_1, m_2, m_3)$$
for all $m_1 + m_2 + m_3 \ge 1$ (with out-of-bounds terms zero). -/
theorem geode3_step_sum (m₁ m₂ m₃ : ℕ) (hm : 1 ≤ m₁ + m₂ + m₃) :
    (if 1 ≤ m₁ then geode3 (m₁ - 1) m₂ m₃ else 0) +
      (if 1 ≤ m₂ then geode3 m₁ (m₂ - 1) m₃ else 0) +
      (if 1 ≤ m₃ then geode3 m₁ m₂ (m₃ - 1) else 0) =
      hyperCatalan3 m₁ m₂ m₃ := by
  have h1 := geodeNumber_step_sum ![m₁, m₂, m₃] (by rw [indexSum_triple]; exact hm)
  rw [Fin.sum_univ_three] at h1
  have hs0 : subOneAt ![m₁, m₂, m₃] 0 = ![m₁ - 1, m₂, m₃] := by
    ext i; fin_cases i <;> simp
  have hs1 : subOneAt ![m₁, m₂, m₃] 1 = ![m₁, m₂ - 1, m₃] := by
    ext i; fin_cases i <;> simp
  have hs2 : subOneAt ![m₁, m₂, m₃] 2 = ![m₁, m₂, m₃ - 1] := by
    ext i; fin_cases i <;> simp
  have hv0 : (![m₁, m₂, m₃] : Fin 3 → ℕ) 0 = m₁ := rfl
  have hv1 : (![m₁, m₂, m₃] : Fin 3 → ℕ) 1 = m₂ := rfl
  have hv2 : (![m₁, m₂, m₃] : Fin 3 → ℕ) 2 = m₃ := rfl
  rw [hs0, hs1, hs2, hv0, hv1, hv2] at h1
  simp only [← geode3_def, ← hyperCatalan3_def] at h1
  linarith

/-- Auxiliary binomial sum
$$S(A, B, C, m_3) := \sum_{r=0}^{m_3} \frac{1}{A + r} \binom{m_3}{r} \binom{B}{C - r}.$$ -/
def geode3AuxSum (A B C m₃ : ℕ) : ℚ :=
  ∑ r ∈ range (m₃ + 1),
    (((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ)) / ((A + r : ℕ) : ℚ)

theorem geode3AuxSum_def (A B C m₃ : ℕ) :
    geode3AuxSum A B C m₃ =
      ∑ r ∈ range (m₃ + 1),
        (((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ)) / ((A + r : ℕ) : ℚ) := by
  rfl

/-- Chu-Vandermonde convolution on `range (m₃ + 1)` when $m_3 \le C$:
$$\sum_{r=0}^{m_3} \binom{m_3}{r} \binom{B}{C - r} = \binom{B + m_3}{C}.$$ -/
theorem sum_choose_mul_choose_sub (B C m₃ : ℕ) (hm : m₃ ≤ C) :
    (∑ r ∈ range (m₃ + 1), ((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ)) =
      (((B + m₃).choose C : ℕ) : ℚ) := by
  have hv :
      (m₃ + B).choose C = ∑ r ∈ range (m₃ + 1), m₃.choose r * B.choose (C - r) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    refine sum_subset (range_mono (by omega)) fun r hr hnot => ?_
    rw [mem_range] at hnot
    rw [Nat.choose_eq_zero_of_lt (by omega : m₃ < r), zero_mul]
  rw [add_comm B m₃]
  exact_mod_cast hv.symm

private theorem nat_mul_choose_pred (N k : ℕ) (hN : 1 ≤ N) :
    ((N : ℕ) : ℚ) * (((N - 1).choose k : ℕ) : ℚ) =
      (((N : ℕ) : ℚ) - ((k : ℕ) : ℚ)) * ((N.choose k : ℕ) : ℚ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩
  rw [Nat.succ_sub_one]
  rcases k with _ | k
  · simp
  · have h1Q :
        (((m + 1 : ℕ) : ℚ) * ((m.choose k : ℕ) : ℚ)) =
          ((((m + 1).choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m k
    have h2Q :
        (((m + 1).choose (k + 1) : ℕ) : ℚ) =
          ((m.choose k : ℕ) : ℚ) + ((m.choose (k + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_succ m k
    calc ((m + 1 : ℕ) : ℚ) * ((m.choose (k + 1) : ℕ) : ℚ)
        = ((m + 1 : ℕ) : ℚ) * (((m.choose k : ℕ) : ℚ) + ((m.choose (k + 1) : ℕ) : ℚ)) -
            ((m + 1 : ℕ) : ℚ) * ((m.choose k : ℕ) : ℚ) := by ring
      _ = ((m + 1 : ℕ) : ℚ) * (((m + 1).choose (k + 1) : ℕ) : ℚ) -
            ((((m + 1).choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) := by rw [← h2Q, h1Q]
      _ = (((m + 1 : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ)) * (((m + 1).choose (k + 1) : ℕ) : ℚ) := by
        push_cast; ring

private theorem nat_mul_choose_pred_sub (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((N : ℕ) : ℚ) * (((N - 1).choose (k - 1) : ℕ) : ℚ) =
      ((k : ℕ) : ℚ) * ((N.choose k : ℕ) : ℚ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨j, rfl⟩
  simp only [Nat.succ_sub_one]
  have h := Nat.add_one_mul_choose_eq m j
  have hQ :
      (((m + 1 : ℕ) : ℚ) * ((m.choose j : ℕ) : ℚ)) =
        ((((m + 1).choose (j + 1) : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) := by
    exact_mod_cast h
  linarith

/-- **Elementary Shift Identity 1** (pure $m_3$-shift):
For $A \ge 1$, $m_3 \ge 1$, and $m_3 \le C$,
$$(A + m_3)\, S(A, B, C, m_3) - m_3\, S(A, B, C, m_3 - 1) = \binom{B + m_3}{C}.$$ -/
theorem geode3AuxSum_step_m3 (A B C m₃ : ℕ) (hA : 1 ≤ A) (hm₃ : 1 ≤ m₃) (hmC : m₃ ≤ C) :
    ((A + m₃ : ℕ) : ℚ) * geode3AuxSum A B C m₃ -
      ((m₃ : ℕ) : ℚ) * geode3AuxSum A B C (m₃ - 1) =
      (((B + m₃).choose C : ℕ) : ℚ) := by
  have hsplit :
      geode3AuxSum A B C (m₃ - 1) =
        ∑ r ∈ range (m₃ + 1),
          ((((m₃ - 1).choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ)) / ((A + r : ℕ) : ℚ) := by
    rw [geode3AuxSum_def]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₃ ≠ 0) with ⟨k, rfl⟩
    simp only [Nat.succ_sub_one]
    rw [sum_range_succ (n := k + 1), Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_div,
      add_zero]
  rw [geode3AuxSum_def, hsplit, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_choose_mul_choose_sub B C m₃ hmC]
  refine sum_congr rfl fun r _ => ?_
  have hAr : ((A + r : ℕ) : ℚ) ≠ 0 := by positivity
  have hid := nat_mul_choose_pred m₃ r hm₃
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff hAr]
  calc ((A + m₃ : ℕ) : ℚ) * (((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ)) -
        ((m₃ : ℕ) : ℚ) * ((((m₃ - 1).choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ))
      = (((A + m₃ : ℕ) : ℚ) * ((m₃.choose r : ℕ) : ℚ) -
          ((m₃ : ℕ) : ℚ) * (((m₃ - 1).choose r : ℕ) : ℚ)) *
        ((B.choose (C - r) : ℕ) : ℚ) := by ring
    _ = (((A + m₃ : ℕ) : ℚ) * ((m₃.choose r : ℕ) : ℚ) -
          (((m₃ : ℕ) : ℚ) - ((r : ℕ) : ℚ)) * ((m₃.choose r : ℕ) : ℚ)) *
        ((B.choose (C - r) : ℕ) : ℚ) := by rw [hid]
    _ = ((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ) * ((A + r : ℕ) : ℚ) := by
      push_cast; ring

/-- **Elementary Shift Identity 2** (joint $(B, C) \to (B - 1, C - 1)$ shift):
For $A \ge 1$, $B \ge 1$, and $m_3 + 1 \le C$,
$$(A + C)\, S(A, B, C, m_3) - B\, S(A, B - 1, C - 1, m_3) = \binom{B + m_3}{C}.$$ -/
theorem geode3AuxSum_step_BC (A B C m₃ : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hmC : m₃ + 1 ≤ C) :
    ((A + C : ℕ) : ℚ) * geode3AuxSum A B C m₃ -
      ((B : ℕ) : ℚ) * geode3AuxSum A (B - 1) (C - 1) m₃ =
      (((B + m₃).choose C : ℕ) : ℚ) := by
  rw [geode3AuxSum_def, geode3AuxSum_def, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_choose_mul_choose_sub B C m₃ (by omega)]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  have hAr : ((A + r : ℕ) : ℚ) ≠ 0 := by positivity
  have hCr : 1 ≤ C - r := by omega
  have hsub : C - 1 - r = (C - r) - 1 := by omega
  rw [hsub]
  have hid := nat_mul_choose_pred_sub B (C - r) hB hCr
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff hAr]
  have hCr_cast : (((C - r : ℕ) : ℚ)) = ((C : ℕ) : ℚ) - ((r : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega)]
  calc ((A + C : ℕ) : ℚ) * (((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ)) -
        ((B : ℕ) : ℚ) * (((m₃.choose r : ℕ) : ℚ) * (((B - 1).choose (C - r - 1) : ℕ) : ℚ))
      = ((m₃.choose r : ℕ) : ℚ) *
          (((A + C : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ) -
            ((B : ℕ) : ℚ) * (((B - 1).choose (C - r - 1) : ℕ) : ℚ)) := by ring
    _ = ((m₃.choose r : ℕ) : ℚ) *
          (((A + C : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ) -
            ((C - r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ)) := by rw [hid]
    _ = ((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ) * ((A + r : ℕ) : ℚ) := by
      rw [hCr_cast]; push_cast; ring

/-- **Elementary Shift Identity 3** (pure $B$-shift):
For $A \ge 1$, $B \ge 1$, and $m_3 \le C$,
$$(A + C - B)\, S(A, B, C, m_3) + B\, S(A, B - 1, C, m_3) = \binom{B + m_3}{C}.$$ -/
theorem geode3AuxSum_step_B (A B C m₃ : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hmC : m₃ ≤ C) :
    (((A + C : ℕ) : ℚ) - ((B : ℕ) : ℚ)) * geode3AuxSum A B C m₃ +
      ((B : ℕ) : ℚ) * geode3AuxSum A (B - 1) C m₃ =
      (((B + m₃).choose C : ℕ) : ℚ) := by
  rw [geode3AuxSum_def, geode3AuxSum_def, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_choose_mul_choose_sub B C m₃ hmC]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  have hAr : ((A + r : ℕ) : ℚ) ≠ 0 := by positivity
  have hid := nat_mul_choose_pred B (C - r) hB
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hAr]
  have hCr_cast : (((C - r : ℕ) : ℚ)) = ((C : ℕ) : ℚ) - ((r : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega)]
  calc (((A + C : ℕ) : ℚ) - ((B : ℕ) : ℚ)) *
          (((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ)) +
        ((B : ℕ) : ℚ) * (((m₃.choose r : ℕ) : ℚ) * (((B - 1).choose (C - r) : ℕ) : ℚ))
      = ((m₃.choose r : ℕ) : ℚ) *
          ((((A + C : ℕ) : ℚ) - ((B : ℕ) : ℚ)) * ((B.choose (C - r) : ℕ) : ℚ) +
            ((B : ℕ) : ℚ) * (((B - 1).choose (C - r) : ℕ) : ℚ)) := by ring
    _ = ((m₃.choose r : ℕ) : ℚ) *
          ((((A + C : ℕ) : ℚ) - ((B : ℕ) : ℚ)) * ((B.choose (C - r) : ℕ) : ℚ) +
            (((B : ℕ) : ℚ) - ((C - r : ℕ) : ℚ)) * ((B.choose (C - r) : ℕ) : ℚ)) := by rw [hid]
    _ = ((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ) * ((A + r : ℕ) : ℚ) := by
      rw [hCr_cast]; push_cast; ring

/-- **Elementary Shift Identity 4** (joint $(A, C) \to (A + 1, C - 1)$ shift):
For $A \ge 1$ and $m_3 + 1 \le C$,
$$(A + m_3 + 1)\, S(A + 1, B, C - 1, m_3) + A\, S(A, B, C, m_3) = \binom{B + m_3 + 1}{C}.$$ -/
theorem geode3AuxSum_step_AC (A B C m₃ : ℕ) (hA : 1 ≤ A) (hmC : m₃ + 1 ≤ C) :
    ((A + m₃ + 1 : ℕ) : ℚ) * geode3AuxSum (A + 1) B (C - 1) m₃ +
      ((A : ℕ) : ℚ) * geode3AuxSum A B C m₃ =
      (((B + (m₃ + 1)).choose C : ℕ) : ℚ) := by
  rw [← sum_choose_mul_choose_sub B C (m₃ + 1) hmC]
  have h1 :
      geode3AuxSum (A + 1) B (C - 1) m₃ =
        ∑ r ∈ range (m₃ + 1),
          (((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - (r + 1)) : ℕ) : ℚ)) /
            ((A + (r + 1) : ℕ) : ℚ) := by
    rw [geode3AuxSum_def]
    refine sum_congr rfl fun r _ => ?_
    have hsub : C - 1 - r = C - (r + 1) := by omega
    have hadd : A + 1 + r = A + (r + 1) := by omega
    rw [hsub, hadd]
  have h2 :
      geode3AuxSum A B C m₃ =
        (((m₃.choose 0 : ℕ) : ℚ) * ((B.choose (C - 0) : ℕ) : ℚ)) / ((A + 0 : ℕ) : ℚ) +
          ∑ r ∈ range (m₃ + 1),
            (((m₃.choose (r + 1) : ℕ) : ℚ) * ((B.choose (C - (r + 1)) : ℕ) : ℚ)) /
              ((A + (r + 1) : ℕ) : ℚ) := by
    have hpad :
        geode3AuxSum A B C m₃ =
          ∑ r ∈ range (m₃ + 1 + 1),
            (((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ)) / ((A + r : ℕ) : ℚ) := by
      rw [geode3AuxSum_def, sum_range_succ (n := m₃ + 1), Nat.choose_succ_self, Nat.cast_zero,
        zero_mul, zero_div, add_zero]
    rw [hpad, sum_range_succ' _ (m₃ + 1), add_comm]
  have h3 :
      (∑ r ∈ range (m₃ + 1 + 1),
        (((m₃ + 1).choose r : ℕ) : ℚ) * ((B.choose (C - r) : ℕ) : ℚ)) =
      (((m₃ + 1).choose 0 : ℕ) : ℚ) * ((B.choose (C - 0) : ℕ) : ℚ) +
        ∑ r ∈ range (m₃ + 1),
          (((m₃ + 1).choose (r + 1) : ℕ) : ℚ) * ((B.choose (C - (r + 1)) : ℕ) : ℚ) := by
    rw [sum_range_succ' _ (m₃ + 1), add_comm]
  have h0 :
      ((A : ℕ) : ℚ) *
          ((((m₃.choose 0 : ℕ) : ℚ) * ((B.choose (C - 0) : ℕ) : ℚ)) / ((A + 0 : ℕ) : ℚ)) =
        (((m₃ + 1).choose 0 : ℕ) : ℚ) * ((B.choose (C - 0) : ℕ) : ℚ) := by
    have hAne : ((A : ℕ) : ℚ) ≠ 0 := by positivity
    simp [mul_div_cancel₀ _ hAne]
  rw [h1, h2, h3, mul_add, h0, add_left_comm, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  have hAr : ((A + (r + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hAr]
  have hpas :
      (((m₃ + 1).choose (r + 1) : ℕ) : ℚ) =
        ((m₃.choose r : ℕ) : ℚ) + ((m₃.choose (r + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_succ m₃ r
  have habs :
      ((m₃ + 1 : ℕ) : ℚ) * ((m₃.choose r : ℕ) : ℚ) =
        ((r + 1 : ℕ) : ℚ) * (((m₃ + 1).choose (r + 1) : ℕ) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq m₃ r
    have hQ :
        (((m₃ + 1 : ℕ) : ℚ) * ((m₃.choose r : ℕ) : ℚ)) =
          ((((m₃ + 1).choose (r + 1) : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ)) := by
      exact_mod_cast h
    linarith
  calc ((A + m₃ + 1 : ℕ) : ℚ) *
          (((m₃.choose r : ℕ) : ℚ) * ((B.choose (C - (r + 1)) : ℕ) : ℚ)) +
        ((A : ℕ) : ℚ) *
          (((m₃.choose (r + 1) : ℕ) : ℚ) * ((B.choose (C - (r + 1)) : ℕ) : ℚ))
      = (((A : ℕ) : ℚ) * (((m₃.choose r : ℕ) : ℚ) + ((m₃.choose (r + 1) : ℕ) : ℚ)) +
          ((m₃ + 1 : ℕ) : ℚ) * ((m₃.choose r : ℕ) : ℚ)) *
        ((B.choose (C - (r + 1)) : ℕ) : ℚ) := by push_cast; ring
    _ = (((A : ℕ) : ℚ) * (((m₃ + 1).choose (r + 1) : ℕ) : ℚ) +
          ((r + 1 : ℕ) : ℚ) * (((m₃ + 1).choose (r + 1) : ℕ) : ℚ)) *
        ((B.choose (C - (r + 1)) : ℕ) : ℚ) := by rw [← hpas, habs]
    _ = (((m₃ + 1).choose (r + 1) : ℕ) : ℚ) * ((B.choose (C - (r + 1)) : ℕ) : ℚ) *
          ((A + (r + 1) : ℕ) : ℚ) := by push_cast; ring

/-- Explicit single-sum binomial formula for $G(m_1, m_2, m_3)$ (`Cgeode.tex:220-237`):
$$G(m_1, m_2, m_3) =
  \frac{(m_1 + m_2 + m_3)!}{m_1!\, m_2!\, m_3!}
    S(2(m_1 + m_2 + m_3) + 3, 2m_1 + 3m_2 + 3m_3 + 3, m_1 + m_2 + m_3 + 1, m_3).$$ -/
def geode3ClosedForm (m₁ m₂ m₃ : ℕ) : ℚ :=
  ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
    (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
    geode3AuxSum (2 * (m₁ + m₂ + m₃) + 3) (2 * m₁ + 3 * m₂ + 3 * m₃ + 3)
      (m₁ + m₂ + m₃ + 1) m₃

theorem geode3ClosedForm_def (m₁ m₂ m₃ : ℕ) :
    geode3ClosedForm m₁ m₂ m₃ =
      ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
        geode3AuxSum (2 * (m₁ + m₂ + m₃) + 3) (2 * m₁ + 3 * m₂ + 3 * m₃ + 3)
          (m₁ + m₂ + m₃ + 1) m₃ := by rfl

@[simp]
theorem geode3ClosedForm_zero_zero_zero : geode3ClosedForm 0 0 0 = 1 := by
  norm_num [geode3ClosedForm_def, geode3AuxSum_def, Nat.factorial, Nat.choose]

private theorem geode3ClosedForm_shift_m1 (m₁ m₂ m₃ : ℕ) :
    (if 1 ≤ m₁ then geode3ClosedForm (m₁ - 1) m₂ m₃ else 0) =
      ((((m₁ + m₂ + m₃ - 1).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
        (((m₁ : ℕ) : ℚ) *
          geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃ + 1)
            (m₁ + m₂ + m₃) m₃) := by
  rcases m₁ with _ | m₁
  · simp
  · simp only [Nat.le_add_left, ite_true, geode3ClosedForm_def, Nat.add_sub_cancel]
    have h1 : m₁ + m₂ + m₃ = (m₁ + 1) + m₂ + m₃ - 1 := by omega
    have h2 : 2 * (m₁ + m₂ + m₃) + 3 = 2 * ((m₁ + 1) + m₂ + m₃) + 1 := by omega
    have h3 : 2 * m₁ + 3 * m₂ + 3 * m₃ + 3 = 2 * (m₁ + 1) + 3 * m₂ + 3 * m₃ + 1 := by omega
    have h4 : m₁ + m₂ + m₃ + 1 = (m₁ + 1) + m₂ + m₃ := by omega
    rw [h2, h3, h4, h1, Nat.factorial_succ m₁]
    have hm1 : ((m₁ + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp

private theorem geode3ClosedForm_shift_m2 (m₁ m₂ m₃ : ℕ) :
    (if 1 ≤ m₂ then geode3ClosedForm m₁ (m₂ - 1) m₃ else 0) =
      ((((m₁ + m₂ + m₃ - 1).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
        (((m₂ : ℕ) : ℚ) *
          geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
            (m₁ + m₂ + m₃) m₃) := by
  rcases m₂ with _ | m₂
  · simp
  · simp only [Nat.le_add_left, ite_true, geode3ClosedForm_def, Nat.add_sub_cancel]
    have h1 : m₁ + m₂ + m₃ = m₁ + (m₂ + 1) + m₃ - 1 := by omega
    have h2 : 2 * (m₁ + m₂ + m₃) + 3 = 2 * (m₁ + (m₂ + 1) + m₃) + 1 := by omega
    have h3 : 2 * m₁ + 3 * m₂ + 3 * m₃ + 3 = 2 * m₁ + 3 * (m₂ + 1) + 3 * m₃ := by omega
    have h4 : m₁ + m₂ + m₃ + 1 = m₁ + (m₂ + 1) + m₃ := by omega
    rw [h2, h3, h4, h1, Nat.factorial_succ m₂]
    have hm2 : ((m₂ + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp

private theorem geode3ClosedForm_shift_m3 (m₁ m₂ m₃ : ℕ) :
    (if 1 ≤ m₃ then geode3ClosedForm m₁ m₂ (m₃ - 1) else 0) =
      ((((m₁ + m₂ + m₃ - 1).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
        (((2 * (m₁ + m₂ + m₃) + 1 + m₃ : ℕ) : ℚ) *
          geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
            (m₁ + m₂ + m₃) m₃ -
          (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃) : ℕ) : ℚ)) := by
  rcases m₃ with _ | m₃
  · have hA : ((2 * (m₁ + m₂) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h0 :
        ((2 * (m₁ + m₂) + 1 : ℕ) : ℚ) *
            geode3AuxSum (2 * (m₁ + m₂) + 1) (2 * m₁ + 3 * m₂) (m₁ + m₂) 0 -
          (((2 * m₁ + 3 * m₂).choose (m₁ + m₂) : ℕ) : ℚ) = 0 := by
      rw [geode3AuxSum_def, sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
        tsub_zero, add_zero, mul_div_cancel₀ _ hA, sub_self]
    simp only [add_zero, mul_zero]
    rw [h0, mul_zero]
    rfl
  · simp only [Nat.le_add_left, ite_true, geode3ClosedForm_def, Nat.add_sub_cancel]
    have h1 : m₁ + m₂ + m₃ = m₁ + m₂ + (m₃ + 1) - 1 := by omega
    have h2 : 2 * (m₁ + m₂ + m₃) + 3 = 2 * (m₁ + m₂ + (m₃ + 1)) + 1 := by omega
    have h3 : 2 * m₁ + 3 * m₂ + 3 * m₃ + 3 = 2 * m₁ + 3 * m₂ + 3 * (m₃ + 1) := by omega
    have h4 : m₁ + m₂ + m₃ + 1 = m₁ + m₂ + (m₃ + 1) := by omega
    rw [h2, h3, h4, h1]
    have hm3_step :=
      geode3AuxSum_step_m3 (2 * (m₁ + m₂ + (m₃ + 1)) + 1)
        (2 * m₁ + 3 * m₂ + 3 * (m₃ + 1)) (m₁ + m₂ + (m₃ + 1)) (m₃ + 1)
        (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hm3_step
    have hBadd :
        2 * m₁ + 3 * m₂ + 3 * (m₃ + 1) + (m₃ + 1) =
          2 * m₁ + 3 * m₂ + 4 * (m₃ + 1) := by omega
    rw [hBadd] at hm3_step
    have hsub :
        ((m₃ + 1 : ℕ) : ℚ) *
            geode3AuxSum (2 * (m₁ + m₂ + (m₃ + 1)) + 1)
              (2 * m₁ + 3 * m₂ + 3 * (m₃ + 1)) (m₁ + m₂ + (m₃ + 1)) m₃ =
          ((2 * (m₁ + m₂ + (m₃ + 1)) + 1 + (m₃ + 1) : ℕ) : ℚ) *
            geode3AuxSum (2 * (m₁ + m₂ + (m₃ + 1)) + 1)
              (2 * m₁ + 3 * m₂ + 3 * (m₃ + 1)) (m₁ + m₂ + (m₃ + 1)) (m₃ + 1) -
          (((2 * m₁ + 3 * m₂ + 4 * (m₃ + 1)).choose (m₁ + m₂ + (m₃ + 1)) : ℕ) : ℚ) := by
      linarith
    rw [← hsub, Nat.factorial_succ m₃]
    have hm3 : ((m₃ + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp

/-- The explicit single-sum formula `geode3ClosedForm` satisfies the three-dimensional Geode
step-sum recurrence (`Cgeode.tex:220-237`). -/
theorem geode3ClosedForm_step_sum (m₁ m₂ m₃ : ℕ) (hm : 1 ≤ m₁ + m₂ + m₃) :
    (if 1 ≤ m₁ then geode3ClosedForm (m₁ - 1) m₂ m₃ else 0) +
      (if 1 ≤ m₂ then geode3ClosedForm m₁ (m₂ - 1) m₃ else 0) +
      (if 1 ≤ m₃ then geode3ClosedForm m₁ m₂ (m₃ - 1) else 0) =
      hyperCatalan3 m₁ m₂ m₃ := by
  rw [geode3ClosedForm_shift_m1, geode3ClosedForm_shift_m2, geode3ClosedForm_shift_m3]
  have hBstep :=
    geode3AuxSum_step_B (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃ + 1)
      (m₁ + m₂ + m₃) m₃ (by omega) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hBstep
  have hBadd :
      2 * m₁ + 3 * m₂ + 3 * m₃ + 1 + m₃ = 2 * m₁ + 3 * m₂ + 4 * m₃ + 1 := by omega
  rw [hBadd] at hBstep
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m₁ + m₂ + m₃ ≠ 0) with ⟨k, hk⟩
  have hpasNat :
      (2 * m₁ + 3 * m₂ + 4 * m₃ + 1).choose (m₁ + m₂ + m₃) =
        (2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃ - 1) +
          (2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃) := by
    rw [hk, Nat.succ_sub_one]
    exact Nat.choose_succ_succ (2 * m₁ + 3 * m₂ + 4 * m₃) k
  have hpas :
      (((2 * m₁ + 3 * m₂ + 4 * m₃ + 1).choose (m₁ + m₂ + m₃) : ℕ) : ℚ) -
        (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃) : ℕ) : ℚ) =
      (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃ - 1) : ℕ) : ℚ) := by
    have hpasQ :
        (((2 * m₁ + 3 * m₂ + 4 * m₃ + 1).choose (m₁ + m₂ + m₃) : ℕ) : ℚ) =
          (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃ - 1) : ℕ) : ℚ) +
            (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃) : ℕ) : ℚ) := by
      exact_mod_cast hpasNat
    linarith
  have hcomb :
      ((m₁ : ℕ) : ℚ) *
          geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃ + 1)
            (m₁ + m₂ + m₃) m₃ +
        ((m₂ : ℕ) : ℚ) *
          geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
            (m₁ + m₂ + m₃) m₃ +
        (((2 * (m₁ + m₂ + m₃) + 1 + m₃ : ℕ) : ℚ) *
          geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
            (m₁ + m₂ + m₃) m₃ -
          (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃) : ℕ) : ℚ)) =
      (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃ - 1) : ℕ) : ℚ) := by
    push_cast at hBstep ⊢
    linarith
  have hhc :=
    mul_hyperCatalan_eq_choose_mul_multiFact ![m₁, m₂, m₃]
      (by rw [indexSum_triple]; exact hk)
  rw [hyperCatalanNumWeight_triple, multiFact_def, indexSum_triple, hk,
    Nat.factorial_succ k, Fin.prod_univ_three] at hhc
  have hk_sub : k = m₁ + m₂ + m₃ - 1 := by omega
  have hv0 : (![m₁, m₂, m₃] : Fin 3 → ℕ) 0 = m₁ := rfl
  have hv1 : (![m₁, m₂, m₃] : Fin 3 → ℕ) 1 = m₂ := rfl
  have hv2 : (![m₁, m₂, m₃] : Fin 3 → ℕ) 2 = m₃ := rfl
  rw [hv0, hv1, hv2, ← hyperCatalan3_def, hk_sub] at hhc
  have hmf :
      (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)) ≠ 0 := by
    positivity
  have hk1_ne : ((m₁ + m₂ + m₃ - 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hhc_cancel :
      ((((m₁ + m₂ + m₃ - 1).factorial : ℕ) : ℚ) *
        (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃ - 1) : ℕ) : ℚ)) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)) =
      hyperCatalan3 m₁ m₂ m₃ := by
    apply mul_left_cancel₀ hk1_ne
    push_cast at hhc ⊢
    rw [hhc]
    ring
  calc ((((m₁ + m₂ + m₃ - 1).factorial : ℕ) : ℚ) /
          (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
          (((m₁ : ℕ) : ℚ) *
            geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃ + 1)
              (m₁ + m₂ + m₃) m₃) +
        ((((m₁ + m₂ + m₃ - 1).factorial : ℕ) : ℚ) /
          (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
          (((m₂ : ℕ) : ℚ) *
            geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
              (m₁ + m₂ + m₃) m₃) +
        ((((m₁ + m₂ + m₃ - 1).factorial : ℕ) : ℚ) /
          (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
          (((2 * (m₁ + m₂ + m₃) + 1 + m₃ : ℕ) : ℚ) *
            geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
              (m₁ + m₂ + m₃) m₃ -
            (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃) : ℕ) : ℚ))
      = ((((m₁ + m₂ + m₃ - 1).factorial : ℕ) : ℚ) /
          (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
          (((m₁ : ℕ) : ℚ) *
            geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃ + 1)
              (m₁ + m₂ + m₃) m₃ +
          ((m₂ : ℕ) : ℚ) *
            geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
              (m₁ + m₂ + m₃) m₃ +
          (((2 * (m₁ + m₂ + m₃) + 1 + m₃ : ℕ) : ℚ) *
            geode3AuxSum (2 * (m₁ + m₂ + m₃) + 1) (2 * m₁ + 3 * m₂ + 3 * m₃)
              (m₁ + m₂ + m₃) m₃ -
            (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃) : ℕ) : ℚ))) := by ring
    _ = ((((m₁ + m₂ + m₃ - 1).factorial : ℕ) : ℚ) *
          (((2 * m₁ + 3 * m₂ + 4 * m₃).choose (m₁ + m₂ + m₃ - 1) : ℕ) : ℚ)) /
          (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ)) := by
      rw [hcomb, div_mul_eq_mul_div]
    _ = hyperCatalan3 m₁ m₂ m₃ := hhc_cancel

/-- **Explicit single-sum formula for $G(m_1, m_2, m_3)$** (`Cgeode.tex:220-237`):
Every three-dimensional Geode number is given by `geode3ClosedForm`. -/
theorem geode3_eq_closedForm (m₁ m₂ m₃ : ℕ) :
    geode3 m₁ m₂ m₃ = geode3ClosedForm m₁ m₂ m₃ := by
  let F : (Fin 3 → ℕ) → ℚ := fun m => geode3ClosedForm (m 0) (m 1) (m 2)
  have hstep :
      ∀ m : Fin 3 → ℕ, 1 ≤ indexSum m →
        (∑ i : Fin 3, if 1 ≤ m i then F (subOneAt m i) else 0) = hyperCatalan m := by
    intro m hm
    rw [indexSum_def, Fin.sum_univ_three] at hm
    have hs := geode3ClosedForm_step_sum (m 0) (m 1) (m 2) (by omega)
    rw [Fin.sum_univ_three]
    dsimp [F]
    have hs0 : subOneAt m 0 0 = m 0 - 1 ∧ subOneAt m 0 1 = m 1 ∧ subOneAt m 0 2 = m 2 := by
      simp
    have hs1 : subOneAt m 1 0 = m 0 ∧ subOneAt m 1 1 = m 1 - 1 ∧ subOneAt m 1 2 = m 2 := by
      simp
    have hs2 : subOneAt m 2 0 = m 0 ∧ subOneAt m 2 1 = m 1 ∧ subOneAt m 2 2 = m 2 - 1 := by
      simp
    rw [hs0.1, hs0.2.1, hs0.2.2, hs1.1, hs1.2.1, hs1.2.2, hs2.1, hs2.2.1, hs2.2.2]
    have hm_eq : ![m 0, m 1, m 2] = m := by
      ext i; fin_cases i <;> rfl
    rw [hyperCatalan3_def, hm_eq] at hs
    linarith
  exact (geodeNumber_unique_of_step_sum (by decide) F hstep ![m₁, m₂, m₃]).symm

/-- Explicit expanded single-sum representation of $G(m_1, m_2, m_3)$ (`Cgeode.tex:220-237`). -/
theorem geode3_eq_closed_sum (m₁ m₂ m₃ : ℕ) :
    geode3 m₁ m₂ m₃ =
      ((((m₁ + m₂ + m₃).factorial : ℕ) : ℚ) /
        (((m₁.factorial : ℕ) : ℚ) * ((m₂.factorial : ℕ) : ℚ) * ((m₃.factorial : ℕ) : ℚ))) *
        ∑ r ∈ range (m₃ + 1),
          (((m₃.choose r : ℕ) : ℚ) *
            (((2 * m₁ + 3 * m₂ + 3 * m₃ + 3).choose (m₁ + m₂ + m₃ + 1 - r) : ℕ) : ℚ)) /
            ((2 * (m₁ + m₂ + m₃) + 3 + r : ℕ) : ℚ) := by
  rw [geode3_eq_closedForm, geode3ClosedForm_def, geode3AuxSum_def]

/-- Every three-dimensional Geode number is strictly positive (`Cgeode.tex:91, 139`). -/
theorem geode3_pos (m₁ m₂ m₃ : ℕ) : 0 < geode3 m₁ m₂ m₃ := by
  rw [geode3_eq_closedForm, geode3ClosedForm_def]
  refine mul_pos (by positivity) ?_
  rw [geode3AuxSum_def, sum_range_succ' _ m₃]
  refine add_pos_of_nonneg_of_pos ?_ ?_
  · refine sum_nonneg fun r _ => ?_
    positivity
  · have hch :
        0 < (2 * m₁ + 3 * m₂ + 3 * m₃ + 3).choose (m₁ + m₂ + m₃ + 1 - 0) :=
      Nat.choose_pos (by omega)
    have hchQ :
        (0 : ℚ) < (((2 * m₁ + 3 * m₂ + 3 * m₃ + 3).choose (m₁ + m₂ + m₃ + 1 - 0) : ℕ) : ℚ) := by
      exact_mod_cast hch
    have hm30 : ((m₃.choose 0 : ℕ) : ℚ) = 1 := by simp
    rw [hm30, one_mul]
    exact div_pos hchQ (by positivity)

/-- Base value $G(0, 0, 0) = 1$ (`Cgeode.tex:85-86`). -/
@[simp]
theorem geode3_zero_zero_zero : geode3 0 0 0 = 1 := by
  rw [geode3_eq_closedForm, geode3ClosedForm_zero_zero_zero]

/-- Concrete benchmark value $G(1, 1, 1) = 319$ (`Cgeode.tex:187`). -/
theorem geode3_one_one_one : geode3 1 1 1 = 319 := by
  rw [geode3_eq_closedForm]
  norm_num [geode3ClosedForm_def, geode3AuxSum_def, Finset.sum_range_succ, Nat.factorial,
    Nat.choose]

/-- Concrete benchmark value $G(2, 2, 2) = 669123$ (`Cgeode.tex:187`). -/
theorem geode3_two_two_two : geode3 2 2 2 = 669123 := by
  rw [geode3_eq_closedForm]
  norm_num [geode3ClosedForm_def, geode3AuxSum_def, Finset.sum_range_succ, Nat.factorial,
    Nat.choose]

/-- Concrete benchmark value $G(4, 7, 8) = 11258614474275030033600$ (`Cgeode.tex:91`). -/
theorem geode3_four_seven_eight : geode3 4 7 8 = 11258614474275030033600 := by
  rw [geode3_eq_closedForm]
  norm_num [geode3ClosedForm_def, geode3AuxSum_def, Finset.sum_range_succ, Nat.factorial,
    Nat.choose]

/-- **Composite $\Delta = (2, 2, 1, 0)$ shift identity** for `geode3AuxSum` when $A = 2C + 1$:
Combining `geode3AuxSum_step_BC`, `geode3AuxSum_step_AC`, and `geode3AuxSum_step_B` expresses
$S(A, B, C, m_3)$ in terms of $S(A - 2, B - 2, C - 1, m_3)$ and $\binom{B - 1 + m_3}{C}$. -/
theorem geode3AuxSum_step_2210 (A B C m₃ : ℕ) (hAC : A = 2 * C + 1) (hC : 1 ≤ C) (hB : 3 ≤ B)
    (hmC : m₃ + 1 ≤ C) :
    (((B + m₃ : ℕ) : ℚ) - ((C : ℕ) : ℚ)) *
      (3 * ((A + C : ℕ) : ℚ) * ((A + m₃ : ℕ) : ℚ) *
        (((A - 1 + m₃ : ℕ) : ℚ)) * (((A - 2 + C : ℕ) : ℚ))) *
      geode3AuxSum A B C m₃ =
    (((B + m₃ : ℕ) : ℚ) - ((C : ℕ) : ℚ)) *
      (-2 * ((B : ℕ) : ℚ) * (((B - 1 : ℕ) : ℚ)) * (((A - 2 : ℕ) : ℚ))) *
      ((((A + C : ℕ) : ℚ) - ((B : ℕ) : ℚ) - 1) * geode3AuxSum (A - 2) (B - 2) (C - 1) m₃) +
    (3 * ((B + m₃ : ℕ) : ℚ) * ((A + B + m₃ : ℕ) : ℚ) *
        (((A - 1 + m₃ : ℕ) : ℚ)) * (((A - 2 + C : ℕ) : ℚ)) -
      2 * ((B : ℕ) : ℚ) * (((B + m₃ : ℕ) : ℚ) - ((C : ℕ) : ℚ)) *
        ((((A - 1 + m₃ : ℕ) : ℚ)) * (((A - 2 + C : ℕ) : ℚ)) +
          (((B - 1 : ℕ) : ℚ)) * ((C : ℕ) : ℚ))) *
      ((((B - 1 + m₃).choose C : ℕ) : ℚ)) := by
  have hE1 := geode3AuxSum_step_BC A B C m₃ (by omega) (by omega) hmC
  have hE2 := geode3AuxSum_step_AC (A - 1) (B - 1) C m₃ (by omega) hmC
  have hA1 : A - 1 + 1 = A := by omega
  have hAm1 : A - 1 + m₃ + 1 = A + m₃ := by omega
  have hBm1 : B - 1 + (m₃ + 1) = B + m₃ := by omega
  rw [hA1, hAm1, hBm1] at hE2
  have hE3 := geode3AuxSum_step_BC (A - 1) (B - 1) C m₃ (by omega) (by omega) hmC
  have hB2 : B - 1 - 1 = B - 2 := by omega
  rw [hB2] at hE3
  have hE4 := geode3AuxSum_step_AC (A - 2) (B - 2) C m₃ (by omega) hmC
  have hA2 : A - 2 + 1 = A - 1 := by omega
  have hAm2 : A - 2 + m₃ + 1 = A - 1 + m₃ := by omega
  have hBm2 : B - 2 + (m₃ + 1) = B - 1 + m₃ := by omega
  rw [hA2, hAm2, hBm2] at hE4
  have hE5 := geode3AuxSum_step_BC (A - 2) (B - 2) C m₃ (by omega) (by omega) hmC
  have hB3 : B - 2 - 1 = B - 3 := by omega
  rw [hB3] at hE5
  have hE6 := geode3AuxSum_step_B (A - 2) (B - 2) (C - 1) m₃ (by omega) (by omega) (by omega)
  rw [hB3] at hE6
  have hpasNat :
      (B - 1 + m₃).choose C = (B - 2 + m₃).choose (C - 1) + (B - 2 + m₃).choose C := by
    have hB1 : B - 1 + m₃ = (B - 2 + m₃) + 1 := by omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : C ≠ 0) with ⟨k, rfl⟩
    rw [hB1, Nat.succ_sub_one]
    exact Nat.choose_succ_succ (B - 2 + m₃) k
  have hpas :
      (((B - 1 + m₃).choose C : ℕ) : ℚ) =
        (((B - 2 + m₃).choose (C - 1) : ℕ) : ℚ) + (((B - 2 + m₃).choose C : ℕ) : ℚ) := by
    exact_mod_cast hpasNat
  have habs := nat_mul_choose_pred (B + m₃) C (by omega)
  have hBm_sub : B + m₃ - 1 = B - 1 + m₃ := by omega
  rw [hBm_sub] at habs
  have hA_cast : ((A : ℕ) : ℚ) = 2 * ((C : ℕ) : ℚ) + 1 := by
    rw [hAC]; push_cast; ring
  have hA1_cast : ((A - 1 : ℕ) : ℚ) = 2 * ((C : ℕ) : ℚ) := by
    have : A - 1 = 2 * C := by omega
    rw [this]; push_cast; ring
  have hA2_cast : ((A - 2 : ℕ) : ℚ) = 2 * ((C : ℕ) : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 2 ≤ A), hA_cast]; push_cast; ring
  have hB1_cast : ((B - 1 : ℕ) : ℚ) = ((B : ℕ) : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ B)]; push_cast; ring
  have hB2_cast : ((B - 2 : ℕ) : ℚ) = ((B : ℕ) : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ B)]; push_cast; ring
  have hC1_cast : ((C - 1 : ℕ) : ℚ) = ((C : ℕ) : ℚ) - 1 := by
    rw [Nat.cast_sub hC]; push_cast; ring
  push_cast at hE1 hE2 hE3 hE4 hE5 hE6 habs ⊢
  simp only [hA1_cast, hA2_cast, hB1_cast, hB2_cast, hC1_cast, hA_cast]
    at hE1 hE2 hE3 hE4 hE5 hE6 ⊢
  linear_combination
    (((B : ℚ) + (m₃ : ℚ) - (C : ℚ)) * 3 * (2 * (C : ℚ) + (m₃ : ℚ)) *
        (3 * (C : ℚ) - 1) * (2 * (C : ℚ) + 1 + (m₃ : ℚ))) * hE1 +
    (((B : ℚ) + (m₃ : ℚ) - (C : ℚ)) * 3 * (2 * (C : ℚ) + (m₃ : ℚ)) *
        (3 * (C : ℚ) - 1) * (B : ℚ)) * hE2 -
    (((B : ℚ) + (m₃ : ℚ) - (C : ℚ)) * 2 * (B : ℚ) * (2 * (C : ℚ) + (m₃ : ℚ)) *
        (3 * (C : ℚ) - 1)) * hE3 -
    (((B : ℚ) + (m₃ : ℚ) - (C : ℚ)) * 2 * (B : ℚ) * ((B : ℚ) - 1) *
        (3 * (C : ℚ) - 1)) * hE4 +
    (((B : ℚ) + (m₃ : ℚ) - (C : ℚ)) * 2 * (B : ℚ) * ((B : ℚ) - 1) *
        (2 * (C : ℚ) - 1)) * (hE5 + hE6 - hpas) -
    (3 * (2 * (C : ℚ) + 1 + (B : ℚ) + (m₃ : ℚ)) * (2 * (C : ℚ) + (m₃ : ℚ)) *
        (3 * (C : ℚ) - 1)) * habs

end Papers.arxiv_2508_10245
