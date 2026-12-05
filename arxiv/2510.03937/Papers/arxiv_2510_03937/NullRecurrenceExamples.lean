module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Andrei Tudor,
   "A Transience Criterion For Uniformly Bounded Markov Chains With Asymptotically
   Zero Mean Drift", arXiv:2510.03937 (v1), https://arxiv.org/abs/2510.03937v1.
   Original paper copyright (c) 2025 Dan Andrei Tudor, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2510_03937.Defs

import Papers.arxiv_2510_03937.MeanDrifts

/-!
# Null-Recurrent Random Walk Examples (`arXiv:2510.03937`, Section 3)

Formalization of the two concrete classes of null-recurrent discrete-time Markov chains on `ℕ`
from Section 3 of Dan Andrei Tudor, *"A Transience Criterion For Uniformly Bounded Markov Chains
With Asymptotically Zero Mean Drift"* (`arXiv:2510.03937v1`), proved via
`Papers.arxiv_2510_03937.isNullRecurrent_of_eventually_meanDrift_zero`:

* **Stay-still random walk** (Example 3.10, illustrated in Figure 1 for
  `k = 1`): `Papers.arxiv_2510_03937.stayStillWalk`, `stayStillWalk_def`, `stayStillWalk_of_lt`,
  `stayStillWalk_of_ge`, `instIsMarkovKernelStayStillWalk`, `isIrreducible_stayStillWalk`,
  `isDownwardUniformlyBoundedWith_stayStillWalk`, `isUniformlyBoundedWith_stayStillWalk`,
  `meanDrift_stayStillWalk_of_lt`, `meanDrift_stayStillWalk_of_ge`, and
  `isNullRecurrent_stayStillWalk`.
* **Lopsided coprime random walk** (Example 3.11, illustrated in Figure 2 for
  `m = 1, n = 2`): `Papers.arxiv_2510_03937.lopsidedWalk`, `lopsidedWalk_def`,
  `lopsidedWalk_of_lt`, `lopsidedWalk_of_ge`, `instIsMarkovKernelLopsidedWalk`,
  `isIrreducible_lopsidedWalk`, `isDownwardUniformlyBoundedWith_lopsidedWalk`,
  `isUniformlyBoundedWith_lopsidedWalk`, `meanDrift_lopsidedWalk_of_ge`, and
  `isNullRecurrent_lopsidedWalk`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2510_03937

/-! ### 1. Stay-still random walk example (Example 3.10 and Figure 1 for `k = 1`) -/

/-- The **stay-still random walk** on `ℕ` with step radius `k : ℕ` (Example 3.10; Figure 1 shows
`k = 1`): states `i < k` step deterministically to `i + 1`, while states `i ≥ k` jump uniformly to
`{i - k, …, i + k}` with probability `1 / (2 * k + 1)` each. -/
noncomputable def stayStillWalk (k : ℕ) : Kernel ℕ ℕ where
  toFun i :=
    if i < k then Measure.dirac (i + 1)
    else ∑ j ∈ Finset.Icc (i - k) (i + k),
      ((1 : ℝ≥0∞) / (2 * k + 1)) • Measure.dirac j
  measurable' := measurable_of_countable _

/-- Definitional unfolding of `stayStillWalk`. -/
theorem stayStillWalk_def (k i : ℕ) :
    stayStillWalk k i =
      if i < k then Measure.dirac (i + 1)
      else ∑ j ∈ Finset.Icc (i - k) (i + k),
        ((1 : ℝ≥0∞) / (2 * k + 1)) • Measure.dirac j := by rfl

/-- Below `k`, `stayStillWalk k` moves deterministically to `i + 1`. -/
@[simp, grind =]
theorem stayStillWalk_of_lt {k i : ℕ} (hi : i < k) :
    stayStillWalk k i = Measure.dirac (i + 1) := by
  rw [stayStillWalk_def, ite_eq_left hi]

/-- At or above `k`, `stayStillWalk k` is uniform over `Finset.Icc (i - k) (i + k)`. -/
@[simp, grind =]
theorem stayStillWalk_of_ge {k i : ℕ} (hi : k ≤ i) :
    stayStillWalk k i = ∑ j ∈ Finset.Icc (i - k) (i + k),
      ((1 : ℝ≥0∞) / (2 * k + 1)) • Measure.dirac j := by
  rw [stayStillWalk_def, ite_eq_right (not_lt.mpr hi)]

private lemma sum_measure_apply {α : Type*} {s : Finset α} (μ : α → Measure ℕ) (B : Set ℕ) :
    (∑ a ∈ s, μ a) B = ∑ a ∈ s, μ a B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => simp [Finset.sum_insert hat, ih]

/-- `stayStillWalk k` is a Markov kernel for every `k : ℕ`. -/
instance instIsMarkovKernelStayStillWalk (k : ℕ) : IsMarkovKernel (stayStillWalk k) := by
  refine ⟨fun i ↦ ⟨?_⟩⟩
  by_cases hi : i < k
  · rw [stayStillWalk_of_lt hi, measure_univ]
  · have hki : k ≤ i := Nat.le_of_not_lt hi
    rw [stayStillWalk_of_ge hki, sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : i + k + 1 - (i - k) = 2 * k + 1 := by omega
    rw [hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, one_div]
    exact ENNReal.mul_inv_cancel (by positivity)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top k),
        ENNReal.one_ne_top⟩)

private lemma stayStillWalk_apply_singleton_of_ge {k i j : ℕ} (hi : k ≤ i) :
    stayStillWalk k i {j} =
      if j ∈ Finset.Icc (i - k) (i + k) then (1 : ℝ≥0∞) / (2 * k + 1) else 0 := by
  rw [stayStillWalk_of_ge hi, sum_measure_apply]
  by_cases hj : j ∈ Finset.Icc (i - k) (i + k)
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton j), mul_one]
    · intro m _ hmj
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton j),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hmj), mul_zero]
    · exact fun hnot ↦ absurd hj hnot
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmj : m ≠ j := fun h ↦ hj (h ▸ hm)
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton j),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hmj), mul_zero]

/-- For `k ≥ 1`, `stayStillWalk k` is irreducible with respect to counting measure on `ℕ`. -/
theorem isIrreducible_stayStillWalk {k : ℕ} (hk : 1 ≤ k) :
    (stayStillWalk k).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hfin : (2 : ℝ≥0∞) * (k : ℝ≥0∞) + 1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top k),
      ENNReal.one_ne_top⟩
  have hup_one (i : ℕ) : (stayStillWalk k).Reaches i (i + 1) := by
    refine Kernel.reaches_of_pos ?_
    by_cases hi : i < k
    · rw [stayStillWalk_of_lt hi, Measure.dirac_apply_of_mem (Set.mem_singleton (i + 1))]
      exact zero_lt_one
    · rw [stayStillWalk_apply_singleton_of_ge (Nat.le_of_not_lt hi),
        ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), one_div, ENNReal.inv_pos]
      exact hfin
  have hle_reaches {a b : ℕ} (hab : a ≤ b) : (stayStillWalk k).Reaches a b := by
    induction b, hab using Nat.le_induction with
    | base => exact Kernel.Reaches.refl a
    | succ m _ ih => exact ih.trans (hup_one m)
  have hdown_one (i : ℕ) : (stayStillWalk k).Reaches (i + 1) i := by
    refine (hle_reaches (b := i + k) (by omega)).trans (Kernel.reaches_of_pos ?_)
    rw [stayStillWalk_apply_singleton_of_ge (by omega : k ≤ i + k),
      ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), one_div, ENNReal.inv_pos]
    exact hfin
  intro a b
  rcases le_total a b with hab | hba
  · exact hle_reaches hab
  · induction a, hba using Nat.le_induction with
    | base => exact Kernel.Reaches.refl b
    | succ m _ ih => exact (hdown_one m).trans ih

/-- `stayStillWalk k` is downward uniformly bounded with bound `k`. -/
theorem isDownwardUniformlyBoundedWith_stayStillWalk (k : ℕ) :
    IsDownwardUniformlyBoundedWith (stayStillWalk k) k := by
  rw [isDownwardUniformlyBoundedWith_iff]
  intro i j hij
  by_cases hi : i < k
  · omega
  · rw [stayStillWalk_apply_singleton_of_ge (Nat.le_of_not_lt hi),
      ite_eq_right (fun hm ↦ by rw [Finset.mem_Icc] at hm; omega)]

/-- `stayStillWalk k` is uniformly bounded with bound `max k 1`. -/
theorem isUniformlyBoundedWith_stayStillWalk (k : ℕ) :
    IsUniformlyBoundedWith (stayStillWalk k) (max k 1) := by
  rw [isUniformlyBoundedWith_iff]
  intro i j hij
  by_cases hi : i < k
  · have hi1 : i + 1 ≠ j := by
      intro h; subst h
      have hle : (1 : ℤ) ≤ ((max k 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right k 1
      rw [show (i : ℤ) - ((i + 1 : ℕ) : ℤ) = -1 by push_cast; ring, abs_neg, abs_one] at hij
      omega
    rw [stayStillWalk_of_lt hi, Measure.dirac_apply' _ (measurableSet_singleton j),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hi1)]
  · have hk_le : (k : ℤ) ≤ ((max k 1 : ℕ) : ℤ) := by exact_mod_cast le_max_left k 1
    rw [stayStillWalk_apply_singleton_of_ge (Nat.le_of_not_lt hi),
      ite_eq_right (fun hm ↦ by rw [Finset.mem_Icc] at hm; rw [lt_abs] at hij; omega)]

/-- For `i < k`, `meanDrift (stayStillWalk k) i = 1`. -/
theorem meanDrift_stayStillWalk_of_lt {k i : ℕ} (hi : i < k) :
    meanDrift (stayStillWalk k) i = 1 := by
  rw [(isUniformlyBoundedWith_stayStillWalk k).meanDrift_eq_sum_Icc i]
  have hmem : i + 1 ∈ Finset.Icc (i - max k 1) (i + max k 1) :=
    Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_left (le_max_right k 1) i⟩
  rw [Finset.sum_eq_single (i + 1)]
  · rw [Measure.real_def, stayStillWalk_of_lt hi,
      Measure.dirac_apply_of_mem (Set.mem_singleton (i + 1)), ENNReal.toReal_one, one_mul]
    push_cast; ring
  · intro j _ hji
    rw [Measure.real_def, stayStillWalk_of_lt hi,
      Measure.dirac_apply' _ (measurableSet_singleton j),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hji.symm),
      ENNReal.toReal_zero, zero_mul]
  · exact fun hnot ↦ absurd hmem hnot

/-- For `i ≥ k`, `meanDrift (stayStillWalk k) i = 0` by reflection symmetry around `i`. -/
theorem meanDrift_stayStillWalk_of_ge {k i : ℕ} (hi : k ≤ i) :
    meanDrift (stayStillWalk k) i = 0 := by
  rw [meanDrift_def, tsum_eq_sum (s := Finset.Icc (i - k) (i + k)) fun j hj ↦ by
    rw [Measure.real_def, stayStillWalk_apply_singleton_of_ge hi, ite_eq_right hj,
      ENNReal.toReal_zero, zero_mul]]
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc (i - k) (i + k)) :
      (stayStillWalk k i).real {j} * ((j : ℝ) - (i : ℝ)) =
        (((1 : ℝ≥0∞) / (2 * k + 1)).toReal) * ((j : ℝ) - (i : ℝ)) := by
    rw [Measure.real_def, stayStillWalk_apply_singleton_of_ge hi, ite_eq_left hj]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  suffices hsum : (∑ j ∈ Finset.Icc (i - k) (i + k), ((j : ℝ) - (i : ℝ))) = 0 by
    rw [hsum, mul_zero]
  have hrev : (∑ j ∈ Finset.Icc (i - k) (i + k), ((j : ℝ) - (i : ℝ))) =
      ∑ j ∈ Finset.Icc (i - k) (i + k), -((j : ℝ) - (i : ℝ)) := by
    refine Finset.sum_bij (fun j _ ↦ 2 * i - j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun j hj ↦ ⟨2 * i - j, by rw [Finset.mem_Icc] at hj ⊢; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun j hj ↦ ?_)
    rw [Finset.mem_Icc] at hj
    have hle : j ≤ 2 * i := by omega
    symm
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [Finset.sum_neg_distrib] at hrev
  linarith

/-- For every `k ≥ 1`, every state of `stayStillWalk k` is null recurrent. -/
theorem isNullRecurrent_stayStillWalk {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    (stayStillWalk k).IsNullRecurrent x := by
  have := isIrreducible_stayStillWalk hk
  exact isNullRecurrent_of_eventually_meanDrift_zero (stayStillWalk k)
    (isDownwardUniformlyBounded_iff.mpr ⟨k, isDownwardUniformlyBoundedWith_stayStillWalk k⟩)
    (isUniformlyBoundedWith_stayStillWalk k).extMeanDrift_lt_top
    (N := k) (fun _ hi ↦ meanDrift_stayStillWalk_of_ge hi) x

/-! ### 2. Lopsided coprime random walk example (Example 3.11 and Figure 2 for `m = 1, n = 2`) -/

/-- The **lopsided random walk** on `ℕ` with jump sizes `m, n : ℕ` (Example 3.11; Figure 2 shows
`m = 1, n = 2`): when `m + n = 0` it stays in place; otherwise, from `i < m` it stays at `i` with
probability `n / (m + n)` and jumps to `i + n` with probability `m / (m + n)`, and from `i ≥ m` it
jumps to `i - m` with probability `n / (m + n)` and to `i + n` with probability `m / (m + n)`. -/
noncomputable def lopsidedWalk (m n : ℕ) : Kernel ℕ ℕ where
  toFun i :=
    if m + n = 0 then Measure.dirac i
    else if i < m then
      ((n : ℝ≥0∞) / (m + n)) • Measure.dirac i + ((m : ℝ≥0∞) / (m + n)) • Measure.dirac (i + n)
    else
      ((n : ℝ≥0∞) / (m + n)) • Measure.dirac (i - m) +
        ((m : ℝ≥0∞) / (m + n)) • Measure.dirac (i + n)
  measurable' := measurable_of_countable _

/-- Definitional unfolding of `lopsidedWalk`. -/
theorem lopsidedWalk_def (m n i : ℕ) :
    lopsidedWalk m n i =
      if m + n = 0 then Measure.dirac i
      else if i < m then
        ((n : ℝ≥0∞) / (m + n)) • Measure.dirac i +
          ((m : ℝ≥0∞) / (m + n)) • Measure.dirac (i + n)
      else
        ((n : ℝ≥0∞) / (m + n)) • Measure.dirac (i - m) +
          ((m : ℝ≥0∞) / (m + n)) • Measure.dirac (i + n) := by rfl

/-- Evaluation of `lopsidedWalk m n` for `i < m` when `m + n ≠ 0`. -/
theorem lopsidedWalk_of_lt {m n i : ℕ} (hmn : m + n ≠ 0) (hi : i < m) :
    lopsidedWalk m n i =
      ((n : ℝ≥0∞) / (m + n)) • Measure.dirac i +
        ((m : ℝ≥0∞) / (m + n)) • Measure.dirac (i + n) := by
  rw [lopsidedWalk_def, ite_eq_right hmn, ite_eq_left hi]

/-- Evaluation of `lopsidedWalk m n` for `i ≥ m` when `m + n ≠ 0`. -/
theorem lopsidedWalk_of_ge {m n i : ℕ} (hmn : m + n ≠ 0) (hi : m ≤ i) :
    lopsidedWalk m n i =
      ((n : ℝ≥0∞) / (m + n)) • Measure.dirac (i - m) +
        ((m : ℝ≥0∞) / (m + n)) • Measure.dirac (i + n) := by
  rw [lopsidedWalk_def, ite_eq_right hmn, ite_eq_right (not_lt.mpr hi)]

/-- `lopsidedWalk m n` is a Markov kernel for all `m, n : ℕ`. -/
instance instIsMarkovKernelLopsidedWalk (m n : ℕ) : IsMarkovKernel (lopsidedWalk m n) := by
  refine ⟨fun i ↦ ⟨?_⟩⟩
  by_cases hmn : m + n = 0
  · rw [lopsidedWalk_def, ite_eq_left hmn, measure_univ]
  · have hpos : (m : ℝ≥0∞) + (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hmn
    have hfin : (m : ℝ≥0∞) + (n : ℝ≥0∞) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, ENNReal.natCast_ne_top n⟩
    have hsum : (n : ℝ≥0∞) / (m + n) + (m : ℝ≥0∞) / (m + n) = 1 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, add_comm (n : ℝ≥0∞),
        ENNReal.mul_inv_cancel hpos hfin]
    by_cases hi : i < m
    · rw [lopsidedWalk_of_lt hmn hi]; simp [hsum]
    · rw [lopsidedWalk_of_ge hmn (Nat.le_of_not_lt hi)]; simp [hsum]

private lemma exists_nat_bezout_plus_minus {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) :
    (∃ a b : ℕ, a * n = b * m + 1) ∧ ∃ a' b' : ℕ, a' * n + 1 = b' * m := by
  have hbez : (1 : ℤ) = (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n := by
    have h := Nat.gcd_eq_gcd_ab m n
    rwa [hcop.gcd_eq_one, Nat.cast_one] at h
  set u : ℤ := m.gcdA n
  set v : ℤ := m.gcdB n
  let ku : ℕ := u.natAbs
  let kv : ℕ := v.natAbs
  let K : ℕ := ku + kv + 1
  have hu_le : u ≤ (ku : ℤ) := Int.le_natAbs
  have hu_ge : -(ku : ℤ) ≤ u := by
    have h : -u ≤ ((-u).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h
    dsimp [ku]; omega
  have hv_le : v ≤ (kv : ℤ) := Int.le_natAbs
  have hv_ge : -(kv : ℤ) ≤ v := by
    have h : -v ≤ ((-v).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h
    dsimp [kv]; omega
  have hKn : (ku : ℤ) ≤ (K : ℤ) * (n : ℤ) := by
    have h1 : (ku : ℤ) ≤ (K : ℤ) * 1 := by dsimp [K]; omega
    exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity))
  have hKm : (kv : ℤ) ≤ (K : ℤ) * (m : ℤ) := by
    have h1 : (kv : ℤ) ≤ (K : ℤ) * 1 := by dsimp [K]; omega
    exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity))
  refine ⟨?_, ?_⟩
  · set A : ℤ := (K : ℤ) * (m : ℤ) + v
    set B : ℤ := (K : ℤ) * (n : ℤ) - u
    have hA0 : 0 ≤ A := by dsimp [A]; linarith
    have hB0 : 0 ≤ B := by dsimp [B]; linarith
    have heqZ : A * (n : ℤ) = B * (m : ℤ) + 1 := by dsimp [A, B]; linarith
    refine ⟨A.toNat, B.toNat, ?_⟩
    have hZ : ((A.toNat * n : ℕ) : ℤ) = ((B.toNat * m + 1 : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hA0, Int.toNat_of_nonneg hB0, heqZ]
    exact Int.ofNat.inj hZ
  · set A' : ℤ := (K : ℤ) * (m : ℤ) - v
    set B' : ℤ := (K : ℤ) * (n : ℤ) + u
    have hA'0 : 0 ≤ A' := by dsimp [A']; linarith
    have hB'0 : 0 ≤ B' := by dsimp [B']; linarith
    have heqZ : A' * (n : ℤ) + 1 = B' * (m : ℤ) := by dsimp [A', B']; linarith
    refine ⟨A'.toNat, B'.toNat, ?_⟩
    have hZ : ((A'.toNat * n + 1 : ℕ) : ℤ) = ((B'.toNat * m : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hA'0, Int.toNat_of_nonneg hB'0, heqZ]
    exact Int.ofNat.inj hZ

/-- For `m ≥ 1`, `n ≥ 1`, and `Nat.Coprime m n`, `lopsidedWalk m n` is irreducible with respect to
counting measure on `ℕ`. -/
theorem isIrreducible_lopsidedWalk {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    (lopsidedWalk m n).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hmn : m + n ≠ 0 := by omega
  have hden_ne_top : (m : ℝ≥0∞) + (n : ℝ≥0∞) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, ENNReal.natCast_ne_top n⟩
  have hup_n (i : ℕ) : (lopsidedWalk m n).Reaches i (i + n) := by
    refine Kernel.reaches_of_pos ?_
    have hm_pos : 0 < (m : ℝ≥0∞) / (m + n) :=
      ENNReal.div_pos (Nat.cast_ne_zero.mpr (by omega)) hden_ne_top
    by_cases hi : i < m
    · rw [lopsidedWalk_of_lt hmn hi, add_apply]
      refine lt_of_lt_of_le ?_ le_add_self
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton (i + n)), mul_one]
      exact hm_pos
    · rw [lopsidedWalk_of_ge hmn (Nat.le_of_not_lt hi), add_apply]
      refine lt_of_lt_of_le ?_ le_add_self
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton (i + n)), mul_one]
      exact hm_pos
  have hdown_m {i : ℕ} (hi : m ≤ i) : (lopsidedWalk m n).Reaches i (i - m) := by
    refine Kernel.reaches_of_pos ?_
    have hn_pos : 0 < (n : ℝ≥0∞) / (m + n) :=
      ENNReal.div_pos (Nat.cast_ne_zero.mpr (by omega)) hden_ne_top
    rw [lopsidedWalk_of_ge hmn hi, add_apply]
    refine lt_of_lt_of_le ?_ le_self_add
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton (i - m)), mul_one]
    exact hn_pos
  have hup_iter (a i : ℕ) : (lopsidedWalk m n).Reaches i (i + a * n) := by
    induction a with
    | zero => simp [Kernel.Reaches.refl]
    | succ a ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ih.trans (hup_n (i + a * n))
  have hdown_iter : ∀ (b i : ℕ), b * m ≤ i → (lopsidedWalk m n).Reaches i (i - b * m) := by
    intro b
    induction b with
    | zero => intro i _; simp [Kernel.Reaches.refl]
    | succ b ih =>
      intro i hbi
      have hbm : b * m ≤ i := by nlinarith
      have hm_rem : m ≤ i - b * m := by rw [Nat.succ_mul] at hbi; omega
      have hstep := (ih i hbm).trans (hdown_m hm_rem)
      rwa [Nat.sub_sub, ← Nat.succ_mul] at hstep
  obtain ⟨⟨a, b, hab⟩, ⟨a', b', hab'⟩⟩ := exists_nat_bezout_plus_minus hm hn hcop
  have hup_one (i : ℕ) : (lopsidedWalk m n).Reaches i (i + 1) := by
    have hstep := (hup_iter a i).trans (hdown_iter b (i + a * n) (by omega))
    rwa [show i + a * n - b * m = i + 1 by omega] at hstep
  have hdown_one (i : ℕ) : (lopsidedWalk m n).Reaches (i + 1) i := by
    have hstep := (hup_iter a' (i + 1)).trans (hdown_iter b' (i + 1 + a' * n) (by omega))
    rwa [show i + 1 + a' * n - b' * m = i by omega] at hstep
  intro x y
  rcases le_total x y with hxy | hyx
  · induction y, hxy using Nat.le_induction with
    | base => exact Kernel.Reaches.refl x
    | succ k _ ih => exact ih.trans (hup_one k)
  · induction x, hyx using Nat.le_induction with
    | base => exact Kernel.Reaches.refl y
    | succ k _ ih => exact (hdown_one k).trans ih

/-- `lopsidedWalk m n` is downward uniformly bounded with bound `m`. -/
theorem isDownwardUniformlyBoundedWith_lopsidedWalk (m n : ℕ) :
    IsDownwardUniformlyBoundedWith (lopsidedWalk m n) m := by
  rw [isDownwardUniformlyBoundedWith_iff]
  intro i j hij
  by_cases hmn : m + n = 0
  · rw [lopsidedWalk_def, ite_eq_left hmn, Measure.dirac_apply' _ (measurableSet_singleton j),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by omega))]
  · by_cases hi : i < m
    · omega
    · rw [lopsidedWalk_of_ge hmn (Nat.le_of_not_lt hi), add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton j),
        Measure.dirac_apply' _ (measurableSet_singleton j),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by omega)),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by omega))]
      simp

/-- `lopsidedWalk m n` is uniformly bounded with bound `max m n`. -/
theorem isUniformlyBoundedWith_lopsidedWalk (m n : ℕ) :
    IsUniformlyBoundedWith (lopsidedWalk m n) (max m n) := by
  rw [isUniformlyBoundedWith_iff]
  intro i j hij
  have hm_le : (m : ℤ) ≤ ((max m n : ℕ) : ℤ) := by exact_mod_cast le_max_left m n
  have hn_le : (n : ℤ) ≤ ((max m n : ℕ) : ℤ) := by exact_mod_cast le_max_right m n
  by_cases hmn : m + n = 0
  · rw [lopsidedWalk_def, ite_eq_left hmn, Measure.dirac_apply' _ (measurableSet_singleton j),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by rw [lt_abs] at hij; omega))]
  · by_cases hi : i < m
    · rw [lopsidedWalk_of_lt hmn hi, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton j),
        Measure.dirac_apply' _ (measurableSet_singleton j),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by rw [lt_abs] at hij; omega)),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by rw [lt_abs] at hij; omega))]
      simp
    · rw [lopsidedWalk_of_ge hmn (Nat.le_of_not_lt hi), add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton j),
        Measure.dirac_apply' _ (measurableSet_singleton j),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by rw [lt_abs] at hij; omega)),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by rw [lt_abs] at hij; omega))]
      simp

/-- For `m ≥ 1`, `n ≥ 1`, and `i ≥ m`, `meanDrift (lopsidedWalk m n) i = 0`. -/
theorem meanDrift_lopsidedWalk_of_ge {m n i : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hi : m ≤ i) :
    meanDrift (lopsidedWalk m n) i = 0 := by
  have hmn : m + n ≠ 0 := by omega
  rw [meanDrift_def, tsum_eq_sum (s := ({i - m, i + n} : Finset ℕ)) fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h1 : i - m ≠ j := Ne.symm (Ne.intro hj.1)
    have h2 : i + n ≠ j := Ne.symm (Ne.intro hj.2)
    rw [Measure.real_def, lopsidedWalk_of_ge hmn hi, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton j),
      Measure.dirac_apply' _ (measurableSet_singleton j),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h1),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr h2)]
    simp]
  rw [Finset.sum_pair (by omega : i - m ≠ i + n)]
  have htoReal_den : ((m : ℝ≥0∞) + (n : ℝ≥0∞)).toReal = (m : ℝ) + (n : ℝ) := by
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top m) (ENNReal.natCast_ne_top n)]
    simp
  have hpm : (lopsidedWalk m n i).real {i - m} = (n : ℝ) / ((m : ℝ) + (n : ℝ)) := by
    rw [Measure.real_def, lopsidedWalk_of_ge hmn hi, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton (i - m)),
      Measure.dirac_apply' _ (measurableSet_singleton (i - m)),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by omega)),
      mul_one, mul_zero, add_zero, ENNReal.toReal_div, htoReal_den, ENNReal.toReal_natCast]
  have hpn : (lopsidedWalk m n i).real {i + n} = (m : ℝ) / ((m : ℝ) + (n : ℝ)) := by
    rw [Measure.real_def, lopsidedWalk_of_ge hmn hi, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton (i + n)),
      Measure.dirac_apply_of_mem (Set.mem_singleton (i + n)),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr (by omega)),
      mul_zero, mul_one, zero_add, ENNReal.toReal_div, htoReal_den, ENNReal.toReal_natCast]
  rw [hpm, hpn, Nat.cast_sub hi, Nat.cast_add]
  have hpos : (m : ℝ) + (n : ℝ) ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- For `m ≥ 1`, `n ≥ 1`, and `Nat.Coprime m n`, every state of `lopsidedWalk m n` is null
recurrent. -/
theorem isNullRecurrent_lopsidedWalk {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n)
    (x : ℕ) : (lopsidedWalk m n).IsNullRecurrent x := by
  have := isIrreducible_lopsidedWalk hm hn hcop
  exact isNullRecurrent_of_eventually_meanDrift_zero (lopsidedWalk m n)
    (isDownwardUniformlyBounded_iff.mpr ⟨m, isDownwardUniformlyBoundedWith_lopsidedWalk m n⟩)
    (isUniformlyBoundedWith_lopsidedWalk m n).extMeanDrift_lt_top
    (N := m) (fun _ hi ↦ meanDrift_lopsidedWalk_of_ge hm hn hi) x

end Papers.arxiv_2510_03937
