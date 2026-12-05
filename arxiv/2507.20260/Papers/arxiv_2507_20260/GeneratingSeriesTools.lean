module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, "Rook decomposition of the
   Partition function", arXiv:2507.20260 (v1), https://arxiv.org/abs/2507.20260v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2507_20260.Defs

/-!
# Generating Series, Partition-Counting, and Analytic Lifting Tools

This module provides shared algebraic, combinatorial, and analytic tools for computing the exact
rational generating series of the rook-decomposition counts $R_k(n)$ ($k \in \{3, 4, 5\}$) in
N. Guru Sharan, "Rook decomposition of the Partition function" (`arXiv:2507.20260v1`):

1. **Formal `stepSum` telescoping in $\mathbb{Z}\llbracket X \rrbracket$**: `stepSum k A`,
   linearity and shift laws (`coeff_X_pow_mul`, `coeff_sum_range_X_pow_mul`), the telescoping
   identity `(1 - X ^ k) * stepSum k A`, and bounded-range summation formulas.
2. **Young diagram and partition counting series**: `ydSeries P`, transposition invariance,
   inclusion-exclusion unions, equivalence with `rookPartSeries ℤ k`, and
   `mkPartitionOfRowLens` with row/column length APIs.
3. **Analytic lifting to $\lVert q \rVert < 1$**: polynomial coefficient growth bounds, absolute
   summability and rational evaluation on $\lVert q \rVert < 1$ over any complete normed field
   `𝕜`, and cyclotomic non-vanishing helpers.

All declarations are proved from standard Lean axioms.

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 3 (`Generating functions`, `\ref{SectionGF}`, L266–986): supporting formal power-series
  telescoping (`stepSum`), partition-bijection enumeration (`ydSeries`, `mkPartitionOfRowLens`),
  and convergent-disk evaluation (`tsum_coeff_eq_div_of_mul_poly`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_20260

open scoped Finset

/-! ### Formal `stepSum` telescoping machinery in `ℤ⟦X⟧` -/

/-- Formal series $\sum_{m = 0}^{\infty} X^{k m} A(m)$ in $\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def stepSum (k : ℕ) (A : ℕ → PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.range (n + 1), if k * m ≤ n then (A m).coeff (n - k * m) else 0

/-- Definitional unfolding of `stepSum`. -/
theorem stepSum_def (k : ℕ) (A : ℕ → PowerSeries ℤ) :
    stepSum k A =
      PowerSeries.mk fun n ↦
        ∑ m ∈ Finset.range (n + 1), if k * m ≤ n then (A m).coeff (n - k * m) else 0 := by
  rfl

/-- Coefficient extraction for `stepSum`. -/
@[simp]
theorem coeff_stepSum (k : ℕ) (A : ℕ → PowerSeries ℤ) (n : ℕ) :
    (stepSum k A).coeff n =
      ∑ m ∈ Finset.range (n + 1), if k * m ≤ n then (A m).coeff (n - k * m) else 0 := by
  rw [stepSum_def, PowerSeries.coeff_mk]

/-- When `1 ≤ k`, `(stepSum k A).coeff n` is an unconditional sum over
`Finset.range (n / k + 1)`. -/
theorem coeff_stepSum_of_one_le {k : ℕ} (hk : 1 ≤ k) (A : ℕ → PowerSeries ℤ) (n : ℕ) :
    (stepSum k A).coeff n =
      ∑ m ∈ Finset.range (n / k + 1), (A m).coeff (n - k * m) := by
  rw [coeff_stepSum, ← Finset.sum_subset
    (Finset.range_subset_range.mpr (Nat.succ_le_succ (Nat.div_le_self n k)))]
  · refine Finset.sum_congr rfl fun m hm ↦ ite_eq_left_iff.mpr fun h ↦ ?_
    have hm_le : m ≤ n / k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact absurd ((Nat.mul_comm k m).le.trans ((Nat.le_div_iff_mul_le hk).mp hm_le)) h
  · intro m hm hnot
    rw [Finset.mem_range] at hm hnot
    have hlt := (Nat.div_lt_iff_lt_mul hk).mp (by omega : n / k < m)
    rw [Nat.mul_comm] at hlt
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le_of_gt hlt)

/-- `stepSum` of the zero sequence is `0`. -/
@[simp]
theorem stepSum_zero (k : ℕ) : stepSum k (fun _ ↦ (0 : PowerSeries ℤ)) = 0 := by
  ext n; simp

/-- `stepSum` is additive in the sequence of power series. -/
theorem stepSum_add (k : ℕ) (A B : ℕ → PowerSeries ℤ) :
    stepSum k (fun m ↦ A m + B m) = stepSum k A + stepSum k B := by
  ext n; simp only [coeff_stepSum, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> ring

/-- `stepSum` commutes with negation. -/
theorem stepSum_neg (k : ℕ) (A : ℕ → PowerSeries ℤ) :
    stepSum k (fun m ↦ -A m) = -stepSum k A := by
  ext n; simp only [coeff_stepSum, map_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> ring

/-- `stepSum` commutes with subtraction. -/
theorem stepSum_sub (k : ℕ) (A B : ℕ → PowerSeries ℤ) :
    stepSum k (fun m ↦ A m - B m) = stepSum k A - stepSum k B := by
  ext n; simp only [coeff_stepSum, map_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> ring

/-- Multiplying `stepSum` by a constant series distributes into each term. -/
theorem stepSum_const_mul (k : ℕ) (c : ℤ) (A : ℕ → PowerSeries ℤ) :
    PowerSeries.C c * stepSum k A = stepSum k (fun m ↦ PowerSeries.C c * A m) := by
  ext n; simp only [PowerSeries.coeff_C_mul, coeff_stepSum, Finset.mul_sum, mul_ite, mul_zero]

/-- Coefficient extraction for `X ^ c * f`. -/
theorem coeff_X_pow_mul {R : Type*} [Semiring R] (c : ℕ) (f : PowerSeries R) (n : ℕ) :
    (PowerSeries.X ^ c * f).coeff n = if c ≤ n then f.coeff (n - c) else 0 :=
  PowerSeries.coeff_X_pow_mul' f c n

/-- Coefficient extraction for `∑ l ∈ Finset.range U, X ^ l * B l`. -/
theorem coeff_sum_range_X_pow_mul {R : Type*} [Semiring R] (U : ℕ)
    (B : ℕ → PowerSeries R) (n : ℕ) :
    (∑ l ∈ Finset.range U, PowerSeries.X ^ l * B l).coeff n =
      ∑ l ∈ Finset.range U, if l ≤ n then (B l).coeff (n - l) else 0 := by
  rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ coeff_X_pow_mul l (B l) n

/-- When `1 ≤ k`, left multiplication by any `P : PowerSeries ℤ` distributes into
`stepSum k A`. -/
theorem mul_stepSum {k : ℕ} (hk : 1 ≤ k) (P : PowerSeries ℤ) (A : ℕ → PowerSeries ℤ) :
    P * stepSum k A = stepSum k (fun m ↦ P * A m) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_stepSum]
  have hL :
      ∑ a ∈ Finset.range (n + 1), P.coeff a * (stepSum k A).coeff (n - a) =
        ∑ a ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          if a + k * m ≤ n then P.coeff a * (A m).coeff (n - a - k * m) else 0 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [coeff_stepSum, Finset.mul_sum,
      ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n - a + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> omega
    · intro m hm hnot; rw [Finset.mem_range] at hm hnot
      have : m ≤ k * m := Nat.le_mul_of_pos_left m hk
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hR :
      ∑ m ∈ Finset.range (n + 1), (if k * m ≤ n then (P * A m).coeff (n - k * m) else 0) =
        ∑ m ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1),
          if a + k * m ≤ n then P.coeff a * (A m).coeff (n - a - k * m) else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hkm : k * m ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkm h), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n - k * m + 1 ≤ n + 1))]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_le : a ≤ n - k * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega), show n - k * m - a = n - a - k * m by omega]
      · intro a ha hnot; rw [Finset.mem_range] at ha hnot
        exact ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkm)]
      exact (Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega).symm
  rw [hL, hR, Finset.sum_comm]

/-- When `1 ≤ k`, `X ^ c` pulls out of `stepSum k`. -/
theorem stepSum_X_pow_mul {k : ℕ} (hk : 1 ≤ k) (c : ℕ) (A : ℕ → PowerSeries ℤ) :
    stepSum k (fun m ↦ PowerSeries.X ^ c * A m) = PowerSeries.X ^ c * stepSum k A :=
  (mul_stepSum hk (PowerSeries.X ^ c) A).symm

/-- General power-shift identity for `stepSum`: when `1 ≤ k + d`,
`stepSum k (fun m ↦ X ^ (d * m + c) * A m) = X ^ c * stepSum (k + d) A`. -/
theorem stepSum_X_pow_mul_add {k d : ℕ} (hkd : 1 ≤ k + d) (c : ℕ)
    (A : ℕ → PowerSeries ℤ) :
    stepSum k (fun m ↦ PowerSeries.X ^ (d * m + c) * A m) =
      PowerSeries.X ^ c * stepSum (k + d) A := by
  ext n
  rw [coeff_stepSum, coeff_X_pow_mul]
  by_cases hcn : c ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcn h), coeff_stepSum,
      ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n - c + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hmul : (k + d) * m = k * m + d * m := Nat.add_mul k d m
      simp only [coeff_X_pow_mul]
      split_ifs <;> try omega
      rw [show n - k * m - (d * m + c) = n - c - (k + d) * m by omega]
    · intro m hm hnot
      rw [Finset.mem_range] at hm hnot
      have hmul : (k + d) * m = k * m + d * m := Nat.add_mul k d m
      have : m ≤ (k + d) * m := Nat.le_mul_of_pos_left m hkd
      simp only [coeff_X_pow_mul]; split_ifs <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcn)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [coeff_X_pow_mul]; split_ifs <;> omega

/-- Shift identity for `stepSum`: multiplying term `m` by `X ^ (m + c)` increments `k` by `1`
and factors out `X ^ c`. -/
theorem stepSum_shift_X_pow (k c : ℕ) (A : ℕ → PowerSeries ℤ) :
    stepSum k (fun m ↦ PowerSeries.X ^ (m + c) * A m) =
      PowerSeries.X ^ c * stepSum (k + 1) A := by
  simpa [one_mul] using stepSum_X_pow_mul_add (k := k) (d := 1) (by omega) c A

private lemma coeff_stepSum_range_eq {k : ℕ} (hk : 1 ≤ k) (A : ℕ → PowerSeries ℤ)
    {n : ℕ} (hkn : k ≤ n) :
    (stepSum k A).coeff (n - k) =
      ∑ m ∈ Finset.range n, if k * m ≤ n - k then (A m).coeff (n - k - k * m) else 0 := by
  rw [coeff_stepSum,
    ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n - k + 1 ≤ n))]
  intro m hm hnot; rw [Finset.mem_range] at hm hnot
  have : m ≤ k * m := Nat.le_mul_of_pos_left m hk
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- **Telescoping identity for `stepSum`** (`1 ≤ k`):
`(1 - X ^ k) * stepSum k A = A 0 + X ^ k * stepSum k (fun m ↦ A (m + 1) - A m)`. -/
theorem one_sub_X_pow_mul_stepSum {k : ℕ} (hk : 1 ≤ k) (A : ℕ → PowerSeries ℤ) :
    (1 - PowerSeries.X ^ k) * stepSum k A =
      A 0 + PowerSeries.X ^ k * stepSum k (fun m ↦ A (m + 1) - A m) := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_add, coeff_X_pow_mul, coeff_X_pow_mul]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), ite_eq_left_iff.mpr (fun h ↦ absurd hkn h),
      coeff_stepSum_range_eq hk A hkn, coeff_stepSum_range_eq hk _ hkn,
      coeff_stepSum, Finset.sum_range_succ', Nat.mul_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le n) h), Nat.sub_zero]
    have hshift :
        ∑ m ∈ Finset.range n,
          (if k * (m + 1) ≤ n then (A (m + 1)).coeff (n - k * (m + 1)) else 0) =
        ∑ m ∈ Finset.range n,
          if k * m ≤ n - k then (A (m + 1)).coeff (n - k - k * m) else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Nat.mul_succ]
      split_ifs <;> first | omega | simp [show n - (k * m + k) = n - k - k * m by omega]
    have hdiff :
        ∑ m ∈ Finset.range n,
          (if k * m ≤ n - k then ((A (m + 1) - A m).coeff (n - k - k * m)) else 0) =
        (∑ m ∈ Finset.range n,
          if k * m ≤ n - k then (A (m + 1)).coeff (n - k - k * m) else 0) -
        ∑ m ∈ Finset.range n,
          if k * m ≤ n - k then (A m).coeff (n - k - k * m) else 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp [map_sub]
    rw [hshift, hdiff]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), ite_eq_right_iff.mpr (fun h ↦ absurd h hkn),
      sub_zero, add_zero, coeff_stepSum, Finset.sum_range_succ', Nat.mul_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le n) h), Nat.sub_zero]
    have hzero :
        ∑ m ∈ Finset.range n,
          (if k * (m + 1) ≤ n then (A (m + 1)).coeff (n - k * (m + 1)) else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ by rw [Nat.mul_succ] at h; omega
    rw [hzero, zero_add]

/-- Constant specialization of `one_sub_X_pow_mul_stepSum` (`1 ≤ k`). -/
theorem one_sub_X_pow_mul_stepSum_const {k : ℕ} (hk : 1 ≤ k) (C : PowerSeries ℤ) :
    (1 - PowerSeries.X ^ k) * stepSum k (fun _ ↦ C) = C := by
  rw [one_sub_X_pow_mul_stepSum hk]; simp

/-- Bounded-range telescoping lemma (`1 ≤ k`, `c : ℕ`):
`(1 - X ^ k) * stepSum k (fun m ↦ ∑ l ∈ Finset.range (m + c), X ^ l * B l)` equals
`(∑ l ∈ Finset.range c, X ^ l * B l) + X ^ (k + c) * stepSum (k + 1) (fun m ↦ B (m + c))`. -/
theorem one_sub_X_pow_mul_stepSum_sum_range {k : ℕ} (hk : 1 ≤ k) (c : ℕ)
    (B : ℕ → PowerSeries ℤ) :
    (1 - PowerSeries.X ^ k) *
        stepSum k (fun m ↦ ∑ l ∈ Finset.range (m + c), PowerSeries.X ^ l * B l) =
      (∑ l ∈ Finset.range c, PowerSeries.X ^ l * B l) +
        PowerSeries.X ^ (k + c) * stepSum (k + 1) (fun m ↦ B (m + c)) := by
  rw [one_sub_X_pow_mul_stepSum hk]
  have hstep :
      (fun m ↦
        (∑ l ∈ Finset.range (m + 1 + c), PowerSeries.X ^ l * B l) -
          ∑ l ∈ Finset.range (m + c), PowerSeries.X ^ l * B l) =
      fun m ↦ PowerSeries.X ^ (m + c) * B (m + c) := by
    funext m
    rw [show m + 1 + c = (m + c) + 1 by omega, Finset.sum_range_succ, add_sub_cancel_left]
  rw [zero_add, hstep, stepSum_shift_X_pow k c (fun m ↦ B (m + c)), ← mul_assoc, ← pow_add]

/-- Rewrites a sum over `Finset.Icc 1 U` as a `0`-padded sum over `Finset.range (U + 1)`. -/
theorem sum_Icc_one_eq_sum_range (U : ℕ) (f : ℕ → PowerSeries ℤ) :
    (∑ l ∈ Finset.Icc 1 U, f l) =
      ∑ l ∈ Finset.range (U + 1), if l = 0 then 0 else f l := by
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero]
  refine Finset.sum_bij (fun l _ ↦ l - 1)
    (fun l hl ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega))
    (fun l₁ hl₁ l₂ hl₂ heq ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
    (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by
      rw [Finset.mem_range] at hm; omega⟩, by omega⟩)
    (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Nat.sub_add_cancel hl.1])

/-- Every coefficient of `stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ))` is `1`. -/
theorem coeff_stepSum_one_const_one (r : ℕ) :
    (stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ))).coeff r = 1 := by
  rw [coeff_stepSum_of_one_le le_rfl, Nat.div_one]
  simp_rw [one_mul, PowerSeries.coeff_one]
  rw [Finset.sum_eq_single r]
  · simp
  · intro m hm hne; rw [Finset.mem_range] at hm
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot

/-! ### Young diagram and partition counting series (`ydSeries` and `mkPartitionOfRowLens`) -/

/-- Generating power series counting integer partitions whose Young diagram satisfies `P`. -/
noncomputable def ydSeries (P : YoungDiagram → Prop) [DecidablePred P] : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦
    (#((Finset.univ : Finset (Nat.Partition n)).filter
      fun p ↦ P (YoungDiagram.ofPartition p)) : ℤ)

/-- Definitional unfolding of `ydSeries`. -/
theorem ydSeries_def (P : YoungDiagram → Prop) [DecidablePred P] :
    ydSeries P =
      PowerSeries.mk fun n ↦
        (#((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ P (YoungDiagram.ofPartition p)) : ℤ) := by
  rfl

/-- Coefficient extraction for `ydSeries`. -/
@[simp]
theorem coeff_ydSeries (P : YoungDiagram → Prop) [DecidablePred P] (n : ℕ) :
    (ydSeries P).coeff n =
      (#((Finset.univ : Finset (Nat.Partition n)).filter
        fun p ↦ P (YoungDiagram.ofPartition p)) : ℤ) := by
  rw [ydSeries_def, PowerSeries.coeff_mk]

/-- Pointwise equivalent predicates yield identical `ydSeries`. -/
theorem ydSeries_congr {P Q : YoungDiagram → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ μ, P μ ↔ Q μ) : ydSeries P = ydSeries Q := by
  ext n; simp only [coeff_ydSeries]; congr 2; ext p; simp [h]

/-- Transposition invariance of `ydSeries`: `ydSeries (fun μ ↦ P μ.transpose) = ydSeries P`. -/
theorem ydSeries_transpose (P : YoungDiagram → Prop) [DecidablePred P] :
    ydSeries (fun μ ↦ P μ.transpose) = ydSeries P := by
  ext n; simp only [coeff_ydSeries]; congr 1
  refine Finset.card_bij (fun p _ ↦ p.conjugate) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [YoungDiagram.ofPartition_conjugate]
  · intro p₁ _ p₂ _ heq
    simpa [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate heq
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨p.conjugate, ?_, Nat.Partition.conjugate_conjugate p⟩
    rwa [YoungDiagram.ofPartition_conjugate, YoungDiagram.transpose_transpose]

/-- Disjoint union additivity for `ydSeries`. -/
theorem ydSeries_or_of_disjoint {P Q : YoungDiagram → Prop}
    [DecidablePred P] [DecidablePred Q] (hdisj : ∀ μ, ¬ (P μ ∧ Q μ)) :
    ydSeries (fun μ ↦ P μ ∨ Q μ) = ydSeries P + ydSeries Q := by
  ext n; simp only [coeff_ydSeries, map_add]
  have hunion :
      (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p ↦ P (YoungDiagram.ofPartition p) ∨ Q (YoungDiagram.ofPartition p)) =
        ((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ P (YoungDiagram.ofPartition p)) ∪
        ((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ Q (YoungDiagram.ofPartition p)) := by ext p; simp [Finset.mem_union]
  have hdj :
      Disjoint
        ((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ P (YoungDiagram.ofPartition p))
        ((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ Q (YoungDiagram.ofPartition p)) := by
    rw [Finset.disjoint_filter]
    intro p _ hp hq
    exact hdisj (YoungDiagram.ofPartition p) ⟨hp, hq⟩
  rw [hunion, Finset.card_union_of_disjoint hdj, Nat.cast_add]

/-- Inclusion-exclusion formula for the union of two Young diagram predicates in `ydSeries`. -/
theorem ydSeries_or (P Q : YoungDiagram → Prop) [DecidablePred P] [DecidablePred Q] :
    ydSeries (fun μ ↦ P μ ∨ Q μ) =
      ydSeries P + ydSeries Q - ydSeries (fun μ ↦ P μ ∧ Q μ) := by
  ext n; simp only [coeff_ydSeries, map_sub, map_add]
  set sP := (Finset.univ : Finset (Nat.Partition n)).filter fun p ↦ P (YoungDiagram.ofPartition p)
  set sQ := (Finset.univ : Finset (Nat.Partition n)).filter fun p ↦ Q (YoungDiagram.ofPartition p)
  have hunion :
      (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p ↦ P (YoungDiagram.ofPartition p) ∨ Q (YoungDiagram.ofPartition p)) =
        sP ∪ sQ := by ext p; simp [sP, sQ, Finset.mem_union]
  have hinter :
      (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p ↦ P (YoungDiagram.ofPartition p) ∧ Q (YoungDiagram.ofPartition p)) =
        sP ∩ sQ := by ext p; simp [sP, sQ, Finset.mem_inter]
  have hcard := Finset.card_union_add_card_inter sP sQ
  rw [hunion, hinter]; omega

/-- For `1 ≤ k`, `rookPartSeries ℤ k` equals `ydSeries (fun μ ↦ durfeeTriangle μ = k)`. -/
theorem rookPartSeries_eq_ydSeries {k : ℕ} (hk : 1 ≤ k) :
    rookPartSeries ℤ k = ydSeries (fun μ ↦ durfeeTriangle μ = k) := by
  ext n; rw [coeff_ydSeries]
  rcases n with _ | n
  · rw [coeff_rookPartSeries_zero]
    have hempty :
        ((Finset.univ : Finset (Nat.Partition 0)).filter
          fun p ↦ durfeeTriangle (YoungDiagram.ofPartition p) = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p _ hp
      have h0 : partDurfeeTriangle p = 0 := (partDurfeeTriangle_eq_zero_iff p).mpr rfl
      rw [partDurfeeTriangle_def] at h0; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
  · rw [coeff_rookPartSeries_succ, rookPartCount_eq_card_filter_partDurfeeTriangle]
    congr 2; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, partDurfeeTriangle_def]

/-- Identifies `ydSeries P` with the generating series of explicit finite types `S n`
bijecting with `{ p : Nat.Partition n // P (YoungDiagram.ofPartition p) }`. -/
theorem ydSeries_eq_mk_card_subtype {P : YoungDiagram → Prop} [DecidablePred P]
    {S : ℕ → Type*} [∀ n, Fintype (S n)]
    (e : ∀ n, { p : Nat.Partition n // P (YoungDiagram.ofPartition p) } ≃ S n) :
    ydSeries P = PowerSeries.mk fun n ↦ (Fintype.card (S n) : ℤ) := by
  ext n; rw [coeff_ydSeries, PowerSeries.coeff_mk]; congr 1
  rw [← Fintype.card_subtype]; exact Fintype.card_congr (e n)

/-- Constructs a partition `Nat.Partition n` from a weakly decreasing list `w` of positive natural
numbers summing to `n`. -/
def mkPartitionOfRowLens {n : ℕ} (w : List ℕ) (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x)
    (hsum : w.sum = n) : Nat.Partition n :=
  (YoungDiagram.ofRowLens w hw).toPartition (by
    rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos, hsum])

/-- The Young diagram of `mkPartitionOfRowLens w hw hpos hsum` is
`YoungDiagram.ofRowLens w hw`. -/
@[simp]
theorem ofPartition_mkPartitionOfRowLens {n : ℕ} (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n) :
    YoungDiagram.ofPartition (mkPartitionOfRowLens w hw hpos hsum) =
      YoungDiagram.ofRowLens w hw :=
  YoungDiagram.ofPartition_toPartition _

/-- The `rowLens` of `YoungDiagram.ofPartition (mkPartitionOfRowLens w hw hpos hsum)` is `w`. -/
theorem rowLens_mkPartitionOfRowLens {n : ℕ} (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n) :
    (YoungDiagram.ofPartition (mkPartitionOfRowLens w hw hpos hsum)).rowLens = w := by
  rw [ofPartition_mkPartitionOfRowLens, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

/-- Row lengths of `YoungDiagram.ofPartition (mkPartitionOfRowLens w hw hpos hsum)`. -/
theorem rowLen_mkPartitionOfRowLens {n : ℕ} (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n) (i : ℕ) :
    (YoungDiagram.ofPartition (mkPartitionOfRowLens w hw hpos hsum)).rowLen i = w.getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, rowLens_mkPartitionOfRowLens]

/-- The first column of `YoungDiagram.ofPartition (mkPartitionOfRowLens w hw hpos hsum)` has
length `w.length`. -/
theorem colLen_zero_mkPartitionOfRowLens {n : ℕ} (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n) :
    (YoungDiagram.ofPartition (mkPartitionOfRowLens w hw hpos hsum)).colLen 0 = w.length := by
  rw [← YoungDiagram.length_rowLens, rowLens_mkPartitionOfRowLens]

/-- Column `j` of `YoungDiagram.ofPartition (mkPartitionOfRowLens w hw hpos hsum)` has length
`w.countP (fun x ↦ decide (j < x))`. -/
theorem colLen_mkPartitionOfRowLens {n : ℕ} (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n) (j : ℕ) :
    (YoungDiagram.ofPartition (mkPartitionOfRowLens w hw hpos hsum)).colLen j =
      w.countP (fun x ↦ decide (j < x)) := by
  rw [YoungDiagram.colLen_ofPartition, mkPartitionOfRowLens, YoungDiagram.toPartition_parts,
    YoungDiagram.rowLens_ofRowLens_eq_self hpos, ← Multiset.countP_eq_card_filter,
    Multiset.coe_countP]

/-- Characterization of equality to `mkPartitionOfRowLens w hw hpos hsum` via `rowLens`. -/
theorem eq_mkPartitionOfRowLens_iff {n : ℕ} (p : Nat.Partition n) (w : List ℕ)
    (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = n) :
    p = mkPartitionOfRowLens w hw hpos hsum ↔ (YoungDiagram.ofPartition p).rowLens = w := by
  constructor
  · rintro rfl; exact rowLens_mkPartitionOfRowLens w hw hpos hsum
  · intro h; apply YoungDiagram.ofPartition_injective; rw [ofPartition_mkPartitionOfRowLens]
    calc
      YoungDiagram.ofPartition p
        = YoungDiagram.ofRowLens (YoungDiagram.ofPartition p).rowLens
            (YoungDiagram.rowLens_sorted _) := YoungDiagram.ofRowLens_to_rowLens_eq_self.symm
      _ = YoungDiagram.ofRowLens w hw := by congr 1

/-- Extensionality for `YoungDiagram.rowLens` from `μ.colLen 0 = w.length` and row lengths on
`i < w.length`. -/
theorem rowLens_eq_of_forall_rowLen {μ : YoungDiagram} {w : List ℕ}
    (hcol : μ.colLen 0 = w.length)
    (hrow : ∀ i (hi : i < w.length), μ.rowLen i = w[i]) :
    μ.rowLens = w := by
  refine List.ext_getElem (by rw [YoungDiagram.length_rowLens, hcol]) fun i _ h₂ ↦ ?_
  rw [YoungDiagram.get_rowLens]; exact hrow i h₂

/-- Extensionality for `YoungDiagram.rowLens` from `∀ i, μ.rowLen i = w.getD i 0` when all
entries of `w` are positive. -/
theorem rowLens_eq_of_forall_rowLen_getD {μ : YoungDiagram} {w : List ℕ}
    (hpos : ∀ x ∈ w, 0 < x) (hrow : ∀ i : ℕ, μ.rowLen i = w.getD i 0) :
    μ.rowLens = w := by
  refine rowLens_eq_of_forall_rowLen ?_ fun i hi ↦ ?_
  · apply le_antisymm
    · by_contra! hgt
      have hlen := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt)
      rw [hrow, List.getD_eq_default _ _ le_rfl] at hlen; omega
    · by_contra! hlt
      have h0 : μ.rowLen (μ.colLen 0) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl
      rw [hrow, List.getD_eq_getElem _ _ hlt] at h0
      have := hpos _ (List.getElem_mem hlt); omega
  · rw [hrow, List.getD_eq_getElem _ _ hi]

/-- Determines `μ.colLen 0 = k` when the first `k` rows are nonempty and row `k` is empty. -/
theorem colLen_zero_eq_of_rowLen {μ : YoungDiagram} {k : ℕ}
    (hpos : ∀ i < k, 0 < μ.rowLen i) (hzero : μ.rowLen k = 0) :
    μ.colLen 0 = k := by
  apply le_antisymm
  · by_contra! hgt
    have hlen := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt)
    omega
  · by_contra! hlt
    have h0 : μ.rowLen (μ.colLen 0) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl
    have h1 := hpos (μ.colLen 0) hlt; omega

/-! ### Analytic lifting from `ℤ⟦X⟧` rational equations to `‖q‖ < 1` -/

private lemma nat_pow_add_pow_le_succ_pow (n d : ℕ) :
    n ^ (d + 1) + (n + 1) ^ d ≤ (n + 1) ^ (d + 1) := by
  have h1 : n ^ (d + 1) ≤ n * (n + 1) ^ d := by
    rw [pow_succ']; exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) d)
  have h2 : n * (n + 1) ^ d + (n + 1) ^ d = (n + 1) ^ (d + 1) := by
    rw [pow_succ', add_mul, one_mul]
  omega

/-- If `f : PowerSeries ℤ` is annihilated by a product of factors `(1 - X ^ m)` (`1 ≤ m`) into a
polynomial `N.toPowerSeries`, then `|(f.coeff n)|` grows at most polynomially in `n`. -/
theorem exists_natAbs_coeff_le_of_mul_prod_one_sub {f : PowerSeries ℤ} {ms : List ℕ}
    (hms : ∀ m ∈ ms, 1 ≤ m) {N : Polynomial ℤ}
    (hprod :
      f * (ms.map fun m ↦ (1 - PowerSeries.X ^ m : PowerSeries ℤ)).prod = N.toPowerSeries) :
    ∃ C d : ℕ, ∀ n : ℕ, (f.coeff n).natAbs ≤ C * (n + 1) ^ d := by
  induction ms generalizing f with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one] at hprod
    refine ⟨∑ i ∈ Finset.range (N.natDegree + 1), (N.coeff i).natAbs, 0, fun n ↦ ?_⟩
    rw [hprod, Polynomial.coeff_coe, pow_zero, mul_one]
    by_cases hn : n < N.natDegree + 1
    · exact Finset.single_le_sum (f := fun i ↦ (N.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hn)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Int.natAbs_zero]
      exact Nat.zero_le _
  | cons m ms ih =>
    have hm : 1 ≤ m := hms m List.mem_cons_self
    have hms' : ∀ r ∈ ms, 1 ≤ r := fun r hr ↦ hms r (List.mem_cons_of_mem m hr)
    let g : PowerSeries ℤ := f * (1 - PowerSeries.X ^ m)
    have hgprod :
        g * (ms.map fun r ↦ (1 - PowerSeries.X ^ r : PowerSeries ℤ)).prod = N.toPowerSeries := by
      simpa [g, List.map_cons, List.prod_cons, mul_assoc] using hprod
    obtain ⟨C, d, hC⟩ := ih hms' hgprod
    refine ⟨C, d + 1, fun n ↦ ?_⟩
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have hcoeff : g.coeff n = f.coeff n - (f * PowerSeries.X ^ m).coeff n := by
        simp [g, mul_sub]
      rw [PowerSeries.coeff_mul_X_pow'] at hcoeff
      by_cases hmn : m ≤ n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmn h)] at hcoeff
        have hf_eq : f.coeff n = f.coeff (n - m) + g.coeff n := by omega
        have h1 : (f.coeff (n - m)).natAbs ≤ C * (n - m + 1) ^ (d + 1) :=
          ihn (n - m) (Nat.sub_lt (by omega) hm)
        have hpow_le : (n - m + 1) ^ (d + 1) ≤ n ^ (d + 1) :=
          Nat.pow_le_pow_left (by omega) (d + 1)
        calc
          (f.coeff n).natAbs
            ≤ (f.coeff (n - m)).natAbs + (g.coeff n).natAbs := by
              rw [hf_eq]; exact Int.natAbs_add_le _ _
          _ ≤ C * (n - m + 1) ^ (d + 1) + C * (n + 1) ^ d := Nat.add_le_add h1 (hC n)
          _ ≤ C * n ^ (d + 1) + C * (n + 1) ^ d :=
            Nat.add_le_add_right (Nat.mul_le_mul_left C hpow_le) _
          _ = C * (n ^ (d + 1) + (n + 1) ^ d) := (Nat.mul_add C _ _).symm
          _ ≤ C * (n + 1) ^ (d + 1) := Nat.mul_le_mul_left C (nat_pow_add_pow_le_succ_pow n d)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), sub_zero] at hcoeff
        calc
          (f.coeff n).natAbs = (g.coeff n).natAbs := by rw [hcoeff]
          _ ≤ C * (n + 1) ^ d := hC n
          _ ≤ C * (n + 1) ^ (d + 1) :=
            Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ d))

/-- Any formal series `f : PowerSeries ℤ` with polynomially bounded coefficients is norm-summable
at every `q` with `‖q‖ < 1` in any normed field `𝕜`. -/
theorem summable_norm_coeff_mul_pow {𝕜 : Type*} [NormedField 𝕜] {f : PowerSeries ℤ}
    (hbd : ∃ C d : ℕ, ∀ n : ℕ, (f.coeff n).natAbs ≤ C * (n + 1) ^ d)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(f.coeff n : 𝕜) * q ^ n‖ := by
  obtain ⟨C, d, hC⟩ := hbd
  have hq_norm : ‖‖q‖‖ < 1 := by simpa using hq
  have hs1 : Summable fun n : ℕ ↦ (C : ℝ) * 2 ^ d * ((n : ℝ) ^ d * ‖q‖ ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one d hq_norm).mul_left ((C : ℝ) * 2 ^ d)
  have hs2 : Summable fun n : ℕ ↦ (C : ℝ) * ‖q‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hs1.add hs2)
  have hnorm_int : ‖(f.coeff n : 𝕜)‖ ≤ ((f.coeff n).natAbs : ℝ) := by
    rw [← norm_natAbs]; simpa using Nat.norm_cast_le (α := 𝕜) (f.coeff n).natAbs
  have hcast : ((f.coeff n).natAbs : ℝ) ≤ (C : ℝ) * ((n : ℝ) + 1) ^ d := by exact_mod_cast hC n
  have hpow : ((n : ℝ) + 1) ^ d ≤ 2 ^ d * (n : ℝ) ^ d + 1 := by
    rcases n with _ | n
    · simp
    · have hp : (((n + 1 : ℕ) : ℝ) + 1) ^ d ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ d :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d
      rw [mul_pow] at hp; linarith
  rw [norm_mul, norm_pow]
  calc
    ‖(f.coeff n : 𝕜)‖ * ‖q‖ ^ n ≤ ((f.coeff n).natAbs : ℝ) * ‖q‖ ^ n := by gcongr
    _ ≤ ((C : ℝ) * ((n : ℝ) + 1) ^ d) * ‖q‖ ^ n := by gcongr
    _ ≤ ((C : ℝ) * (2 ^ d * (n : ℝ) ^ d + 1)) * ‖q‖ ^ n := by gcongr
    _ = (C : ℝ) * 2 ^ d * ((n : ℝ) ^ d * ‖q‖ ^ n) + (C : ℝ) * ‖q‖ ^ n := by ring

private lemma toPowerSeries_prod_one_sub (ms : List ℕ) :
    ((ms.map fun m ↦ (1 - Polynomial.X ^ m : Polynomial ℤ)).prod).toPowerSeries =
      (ms.map fun m ↦ (1 - PowerSeries.X ^ m : PowerSeries ℤ)).prod := by
  induction ms with
  | nil => simp
  | cons m ms ih => simp [ih]

/-- Summability of `∑' n, (f.coeff n : 𝕜) * q ^ n` on `‖q‖ < 1` from a rational equation
`f * D.toPowerSeries = N.toPowerSeries` whose denominator divides a product of `(1 - X ^ m)`. -/
theorem summable_coeff_mul_pow_of_mul_poly {f : PowerSeries ℤ} {D N : Polynomial ℤ}
    (hfD : f * D.toPowerSeries = N.toPowerSeries)
    (hD_div : ∃ (ms : List ℕ) (R : Polynomial ℤ),
      (∀ m ∈ ms, 1 ≤ m) ∧ D * R = (ms.map fun m ↦ 1 - Polynomial.X ^ m).prod)
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (f.coeff n : 𝕜) * q ^ n := by
  obtain ⟨ms, R, hms, hDR⟩ := hD_div
  have hprod :
      f * (ms.map fun m ↦ (1 - PowerSeries.X ^ m : PowerSeries ℤ)).prod =
        (N * R).toPowerSeries := by
    rw [← toPowerSeries_prod_one_sub ms, ← hDR, Polynomial.coe_mul, ← mul_assoc, hfD,
      ← Polynomial.coe_mul]
  exact (summable_norm_coeff_mul_pow
    (exists_natAbs_coeff_le_of_mul_prod_one_sub hms hprod) hq).of_norm

/-- Shifted summability `Summable (fun n ↦ (f.coeff (n + 1) : 𝕜) * q ^ (n + 1))` under the
hypotheses of `summable_coeff_mul_pow_of_mul_poly`. -/
theorem summable_coeff_succ_mul_pow_of_mul_poly {f : PowerSeries ℤ} {D N : Polynomial ℤ}
    (hfD : f * D.toPowerSeries = N.toPowerSeries)
    (hD_div : ∃ (ms : List ℕ) (R : Polynomial ℤ),
      (∀ m ∈ ms, 1 ≤ m) ∧ D * R = (ms.map fun m ↦ 1 - Polynomial.X ^ m).prod)
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (f.coeff (n + 1) : 𝕜) * q ^ (n + 1) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (f.coeff n : 𝕜) * q ^ n) 1).mpr
    (summable_coeff_mul_pow_of_mul_poly hfD hD_div hq)

private lemma coeff_mul_poly_eq_sum_range {f : PowerSeries ℤ} {D N : Polynomial ℤ}
    (hfD : f * D.toPowerSeries = N.toPowerSeries) (m : ℕ) :
    (∑ i ∈ Finset.range (D.natDegree + 1),
      if i ≤ m then f.coeff (m - i) * D.coeff i else 0) = N.coeff m := by
  have hD :
      D.toPowerSeries =
        ∑ i ∈ Finset.range (D.natDegree + 1), PowerSeries.C (D.coeff i) * PowerSeries.X ^ i := by
    conv_lhs => rw [D.as_sum_range, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
      PowerSeries.monomial_eq_C_mul_X_pow]
  have hcoeff := congrArg (PowerSeries.coeff m) hfD
  rw [hD, Finset.mul_sum, map_sum, Polynomial.coeff_coe] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_comm f (PowerSeries.C (D.coeff i)), mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow']
  split_ifs <;> ring

/-- **Analytic lifting theorem (`n = 0..∞`)**: if `f * D.toPowerSeries = N.toPowerSeries` in
`ℤ⟦X⟧` and `D` divides a product of factors `1 - X ^ m` (`1 ≤ m`), then at every `q` with
`‖q‖ < 1` and `D(q) ≠ 0` in a complete normed field `𝕜`, the power series converges to
`N(q) / D(q)`. -/
theorem tsum_coeff_eq_div_of_mul_poly {f : PowerSeries ℤ} {D N : Polynomial ℤ}
    (hfD : f * D.toPowerSeries = N.toPowerSeries)
    (hD_div : ∃ (ms : List ℕ) (R : Polynomial ℤ),
      (∀ m ∈ ms, 1 ≤ m) ∧ D * R = (ms.map fun m ↦ 1 - Polynomial.X ^ m).prod)
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (hDq : D.eval₂ (Int.castRingHom 𝕜) q ≠ 0) :
    (∑' n : ℕ, (f.coeff n : 𝕜) * q ^ n) =
      N.eval₂ (Int.castRingHom 𝕜) q / D.eval₂ (Int.castRingHom 𝕜) q := by
  have hsum := summable_coeff_mul_pow_of_mul_poly hfD hD_div hq
  refine (eq_div_iff hDq).mpr ?_
  set S : 𝕜 := ∑' n : ℕ, (f.coeff n : 𝕜) * q ^ n
  let g : ℕ → ℕ → 𝕜 := fun i m ↦
    (if i ≤ m then (f.coeff (m - i) : 𝕜) * (D.coeff i : 𝕜) else 0) * q ^ m
  have hg_hasSum : ∀ i : ℕ, HasSum (g i) (S * ((D.coeff i : 𝕜) * q ^ i)) := fun i ↦ by
    have hshift : HasSum (fun n : ℕ ↦ g i (n + i)) (S * ((D.coeff i : 𝕜) * q ^ i)) := by
      refine (hsum.hasSum.mul_right _).congr_fun fun n ↦ ?_
      dsimp only [g]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left i n) h),
        Nat.add_sub_cancel, pow_add]
      ring
    refine (hasSum_nat_add_iff' i).mp ?_
    have hzero : ∑ m ∈ Finset.range i, g i m = 0 := Finset.sum_eq_zero fun m hm ↦ by
      have hlt : m < i := Finset.mem_range.mp hm
      dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]
    rwa [hzero, sub_zero]
  have hsum_all := hasSum_sum fun i (_ : i ∈ Finset.range (D.natDegree + 1)) ↦ hg_hasSum i
  have htarget_eq :
      ∑ i ∈ Finset.range (D.natDegree + 1), S * ((D.coeff i : 𝕜) * q ^ i) =
        S * D.eval₂ (Int.castRingHom 𝕜) q := by
    rw [← Finset.mul_sum, Polynomial.eval₂_eq_sum_range]; simp only [Int.coe_castRingHom]
  have hterm_eq :
      (fun m : ℕ ↦ ∑ i ∈ Finset.range (D.natDegree + 1), g i m) =
        fun m : ℕ ↦ (N.coeff m : 𝕜) * q ^ m := by
    funext m; dsimp only [g]; rw [← Finset.sum_mul]; congr 1
    have hcast :
        ∑ i ∈ Finset.range (D.natDegree + 1),
            (if i ≤ m then (f.coeff (m - i) : 𝕜) * (D.coeff i : 𝕜) else 0) =
          ((∑ i ∈ Finset.range (D.natDegree + 1),
            if i ≤ m then f.coeff (m - i) * D.coeff i else 0 : ℤ) : 𝕜) := by
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
    rw [hcast, coeff_mul_poly_eq_sum_range hfD m]
  rw [htarget_eq, hterm_eq] at hsum_all
  have hN_hasSum :
      HasSum (fun m : ℕ ↦ (N.coeff m : 𝕜) * q ^ m) (N.eval₂ (Int.castRingHom 𝕜) q) := by
    rw [Polynomial.eval₂_eq_sum_range]; simp only [Int.coe_castRingHom]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_; rw [Finset.mem_range] at hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, zero_mul]
  exact hsum_all.unique hN_hasSum

/-- **Analytic lifting theorem (`n = 1..∞`)**: under `hf0 : f.coeff 0 = 0`, evaluates the shifted
series `∑' n, (f.coeff (n + 1) : 𝕜) * q ^ (n + 1)` as `N(q) / D(q)`. -/
theorem tsum_coeff_succ_eq_div_of_mul_poly {f : PowerSeries ℤ} (hf0 : f.coeff 0 = 0)
    {D N : Polynomial ℤ} (hfD : f * D.toPowerSeries = N.toPowerSeries)
    (hD_div : ∃ (ms : List ℕ) (R : Polynomial ℤ),
      (∀ m ∈ ms, 1 ≤ m) ∧ D * R = (ms.map fun m ↦ 1 - Polynomial.X ^ m).prod)
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (hDq : D.eval₂ (Int.castRingHom 𝕜) q ≠ 0) :
    (∑' n : ℕ, (f.coeff (n + 1) : 𝕜) * q ^ (n + 1)) =
      N.eval₂ (Int.castRingHom 𝕜) q / D.eval₂ (Int.castRingHom 𝕜) q := by
  have hsum := summable_coeff_mul_pow_of_mul_poly hfD hD_div hq
  have hsplit := hsum.tsum_eq_zero_add
  rw [hf0, Int.cast_zero, zero_mul, zero_add] at hsplit
  rw [← hsplit]
  exact tsum_coeff_eq_div_of_mul_poly hfD hD_div hq hDq

/-! ### Non-vanishing helpers on `‖q‖ < 1` -/

/-- For `‖q‖ < 1` in any normed field `𝕜` and `1 ≤ m`, `1 - q ^ m ≠ 0`. -/
theorem one_sub_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) : 1 - q ^ m ≠ 0 := by
  intro h
  have hpow : q ^ m = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖q‖ ^ m = 1 := by rw [← norm_pow, hpow, norm_one]
  have hlt : ‖q‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  linarith

/-- For `‖q‖ < 1` in any normed field `𝕜`, `1 + q ≠ 0`. -/
theorem one_add_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : 1 + q ≠ 0 := by
  intro h
  have hnorm : ‖q‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  linarith

/-- For `‖q‖ < 1` in any normed field `𝕜`, `1 + q ^ 2 ≠ 0`. -/
theorem one_add_sq_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : 1 + q ^ 2 ≠ 0 := by
  intro h
  have hnorm : ‖q‖ ^ 2 = 1 := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  have hlt : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  linarith

/-- For `‖q‖ < 1` in any normed field `𝕜`, `1 + q + q ^ 2 ≠ 0`. -/
theorem one_add_add_sq_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : 1 + q + q ^ 2 ≠ 0 := by
  have hprod : (1 - q) * (1 + q + q ^ 2) = 1 - q ^ 3 := by ring
  have hne : 1 - q ^ 3 ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
  rw [← hprod] at hne
  exact right_ne_zero_of_mul hne

end Papers.arxiv_2507_20260
