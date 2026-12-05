module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai,
   Yu-Liang Wu, "Projected Spread Models", arXiv:2501.01091, https://arxiv.org/abs/2501.01091.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.Probability.BranchingProcess.MultitypeSubstitution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2501_01091.Examples
public import Papers.arxiv_2501_01091.Patterns

import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Explicit Counterexamples and Discrepancy Witnesses

Formalizes explicit counterexamples and exact algebraic discrepancy proofs for the
notes recorded in `README.md#formalization-notes` for `arXiv:2501.01091v1`.

## Main declarations

1. **Signed-denominator ratio combination and Stolz–Cesàro counterexamples**:
   - `exists_ratio_add_counterexample_signed_denom`
   - `exists_cesaro_sum_counterexample_signed_denom`
2. **Periodic topological `1`-spread model counterexample without primitivity**:
   - `periodicP0`, `periodicP1`, `periodicSpreadS`
   - `periodicSpreadS_rootBijective`, `periodicSpreadS_isSpreadModel`
   - `xiMatrix_periodicSpreadS_isIrreducible`, `xiMatrix_periodicSpreadS_not_isPrimitive`
   - `xiMatrix_periodicSpreadS_perronRoot`, `xiMatrix_periodicSpreadS_leftEigvec`
   - `spreadRateRatio_periodicSpreadS_even`, `spreadRateRatio_periodicSpreadS_odd`
   - `periodicSpreadS_not_hasSpreadRate`
3. **Induced alphabet dimension mismatch without root-bijectivity**:
   - `nonRootBijectiveP0`, `nonRootBijectiveS`, `nonRootBijectiveS_counterexample`
   - `nonRootInjectiveThreeS`, `nonRootInjectiveThreeS_counterexample`
4. **Periodic supercritical random `1`-spread model counterexample without primitivity**:
   - `periodicRandProbs`, `periodicRandOffspring`, `periodicRandProcess`
   - `periodicRandom_counterexample`
5. **Worked-example matrix and closed-form discrepancies**:
   - `ex411PinvPrinted`, `ex411_printed_pinv_not_inv`
   - `ex412_printed_num_discrepancy`
   - `ex421_printed_mean_discrepancy`
   - `ex422_printed_mean_discrepancy`

## Source correspondence

Corresponds to `arXiv:2501.01091v1`:
- Ratio and Cesàro lemma (Lemma 2.2).
- Topological spread-rate theorems (Theorems 2.1, 2.3, 2.5, 2.6, 2.7, 2.8, and 2.9).
- Induced `ξ`-matrix equality (Lemma 2.4).
- Random spread-rate propositions and theorems (Proposition 3.1, Theorem 3.2, and Theorem 3.6).
- Worked examples (Examples 3.3–3.4 and Section 4).

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2501_01091

/-! ### 1. Sequence ratio combination and Stolz–Cesàro counterexamples -/

section SequenceCounterexamples

private lemma tendsto_two_mul_atTop : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩

private lemma tendsto_two_mul_add_one_atTop : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩

private lemma tendsto_one_div_nat_add_one :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Without positivity of `b n`, `a n / b n → 0` and `c n / d n → 0` with `b n ≠ 0`, `0 < c n`,
`0 < d n`, and `0 < b n + d n` can still satisfy `(a n + c n) / (b n + d n) → 1`. -/
theorem exists_ratio_add_counterexample_signed_denom :
    ∃ a b c d : ℕ → ℝ,
      (∀ n, b n ≠ 0) ∧
      (∀ n, 0 < c n) ∧
      (∀ n, 0 < d n) ∧
      (∀ n, 0 < b n + d n) ∧
      Tendsto (fun n ↦ a n / b n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ c n / d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (a n + c n) / (b n + d n)) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ (a n + c n) / (b n + d n)) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun _ ↦ 0
  let b : ℕ → ℝ := fun n ↦ -1 + 1 / ((n : ℝ) + 2)
  let c : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let d : ℕ → ℝ := fun _ ↦ 1
  have hc_pos : ∀ n, 0 < c n := fun n ↦ div_pos one_pos (by positivity)
  have hb_neg : ∀ n, b n < 0 := fun n ↦ by
    have hlt : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have h1 : Tendsto (fun n ↦ (a n + c n) / (b n + d n)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hbd : b n + d n = c n := by simp [b, c, d]
    simp [a, hbd, div_self (hc_pos n).ne']
  have hc0 : Tendsto (fun n ↦ c n / d n) atTop (𝓝 0) := by
    have hshift := tendsto_one_div_nat_add_one.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun n ↦ ?_
    simp [c, d]; ring
  refine ⟨a, b, c, d, fun n ↦ (hb_neg n).ne, hc_pos, fun _ ↦ one_pos,
    fun n ↦ by simpa [b, c, d] using hc_pos n, by simp [a],
    hc0, h1, fun h0 ↦ one_ne_zero (tendsto_nhds_unique h1 h0)⟩

private def cesaroA (n : ℕ) : ℝ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℝ) + 1 else 0

private def cesaroB (n : ℕ) : ℝ :=
  if n % 2 = 0 then (((n / 2 : ℕ) : ℝ) + 1) ^ 2 + 1 else -((((n / 2 : ℕ) : ℝ) + 1) ^ 2)

private lemma sum_cesaroB_even (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), cesaroB j = (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hev : (2 * m) % 2 = 0 ∧ (2 * m) / 2 = m := ⟨by omega, by omega⟩
    have hod : (2 * m + 1) % 2 = 1 ∧ (2 * m + 1) / 2 = m := ⟨by omega, by omega⟩
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih]
    simp [cesaroB, hev.1, hev.2, hod.1, hod.2]; ring

/-- Without positivity of `b n`, `a n / b n → 0` and `∑_{j ≤ n} b j → ∞` with `b n ≠ 0` and
strictly positive partial sums `0 < ∑_{j ≤ n} b j` need not imply
`(∑_{j ≤ n} a j) / (∑_{j ≤ n} b j) → 0`. -/
theorem exists_cesaro_sum_counterexample_signed_denom :
    ∃ a b : ℕ → ℝ,
      (∀ n, b n ≠ 0) ∧
      (∀ n, 0 < ∑ j ∈ Finset.range (n + 1), b j) ∧
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), b j) atTop atTop ∧
      Tendsto (fun n ↦ a n / b n) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ (∑ j ∈ Finset.range (n + 1), a j) /
          (∑ j ∈ Finset.range (n + 1), b j)) atTop (𝓝 0) := by
  have hb_ne : ∀ n, cesaroB n ≠ 0 := fun n ↦ by
    simp only [cesaroB]; split_ifs
    · positivity
    · exact neg_ne_zero.mpr (by positivity)
  have hsum_ge : ∀ n, ((n / 2 : ℕ) : ℝ) + 1 ≤ ∑ j ∈ Finset.range (n + 1), cesaroB j := fun n ↦ by
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hn : n = 2 * (n / 2) := by omega
      rw [hn, Finset.sum_range_succ, sum_cesaroB_even]
      have hev : (2 * (n / 2)) % 2 = 0 ∧ (2 * (n / 2)) / 2 = n / 2 := ⟨by omega, by omega⟩
      simp only [cesaroB, hev.1, hev.2, ↓reduceIte]
      nlinarith [sq_nonneg (((n / 2 : ℕ) : ℝ) + 1)]
    · have hn : n + 1 = 2 * (n / 2 + 1) := by omega
      rw [hn, sum_cesaroB_even]; push_cast; linarith
  have hhalf_le : ∀ n : ℕ, ((n : ℝ) + 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) + 1 := fun n ↦ by
    have hnat : n ≤ 2 * (n / 2) + 1 := by omega
    have hreal : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hB_pos : ∀ n, 0 < ∑ j ∈ Finset.range (n + 1), cesaroB j := fun n ↦
    lt_of_lt_of_le (by positivity) (hsum_ge n)
  have hB_top : Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), cesaroB j) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ (hhalf_le n).trans (hsum_ge n)) ?_
    exact Tendsto.atTop_div_const two_pos
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hquot : Tendsto (fun n ↦ cesaroA n / cesaroB n) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ 2 * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul tendsto_one_div_nat_add_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun n ↦ ?_)
      (fun n ↦ ?_)
    · simp only [cesaroA, cesaroB]; split_ifs
      · positivity
      · simp
    · simp only [cesaroA, cesaroB]; split_ifs with hmod
      · set x : ℝ := ((n / 2 : ℕ) : ℝ) + 1
        have hx_pos : 0 < x := by positivity
        have hx_ge : ((n : ℝ) + 1) / 2 ≤ x := hhalf_le n
        calc x / (x ^ 2 + 1) ≤ x / x ^ 2 :=
              div_le_div_of_nonneg_left hx_pos.le (by positivity) (by linarith)
          _ = 1 / x := by rw [sq]; field_simp [hx_pos.ne']
          _ ≤ 1 / (((n : ℝ) + 1) / 2) := one_div_le_one_div_of_le (by positivity) hx_ge
          _ = 2 * (1 / ((n : ℝ) + 1)) := by field_simp
      · simp only [zero_div]; positivity
  have hnot : ¬ Tendsto (fun n ↦ (∑ j ∈ Finset.range (n + 1), cesaroA j) /
      (∑ j ∈ Finset.range (n + 1), cesaroB j)) atTop (𝓝 0) := by
    intro h0
    have hsub : Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.range (2 * m + 2), cesaroA j) /
        (∑ j ∈ Finset.range (2 * m + 2), cesaroB j)) atTop (𝓝 0) :=
      h0.comp tendsto_two_mul_add_one_atTop
    have hge_one : ∀ m : ℕ, 1 ≤ (∑ j ∈ Finset.range (2 * m + 2), cesaroA j) /
        (∑ j ∈ Finset.range (2 * m + 2), cesaroB j) := fun m ↦ by
      have hden : ∑ j ∈ Finset.range (2 * m + 2), cesaroB j = (m : ℝ) + 1 := by
        simpa [Nat.mul_add] using sum_cesaroB_even (m + 1)
      have hnum : (m : ℝ) + 1 ≤ ∑ j ∈ Finset.range (2 * m + 2), cesaroA j := by
        have hmem : 2 * m ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
        have hval : cesaroA (2 * m) = (m : ℝ) + 1 := by
          have hev : (2 * m) % 2 = 0 ∧ (2 * m) / 2 = m := ⟨by omega, by omega⟩
          simp [cesaroA, hev.1, hev.2]
        rw [← hval]
        exact Finset.single_le_sum
          (fun j _ ↦ by simp only [cesaroA]; split_ifs <;> positivity) hmem
      rw [hden, le_div_iff₀ (by positivity), one_mul]
      exact hnum
    have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hsub (Filter.Eventually.of_forall hge_one)
    linarith
  exact ⟨cesaroA, cesaroB, hb_ne, hB_pos, hB_top, hquot, hnot⟩

end SequenceCounterexamples

/-! ### 2. Periodic `2 × 2` swap matrix helper and topological spread-rate counterexample -/

section PeriodicTopologicalCounterexample

private def swapTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![2, 0]]

private lemma swapTwoMatrix_pow_even (m : ℕ) :
    swapTwoMatrix ^ (2 * m) = Matrix.of ![![(2 : ℝ) ^ (2 * m), 0], ![0, (2 : ℝ) ^ (2 * m)]] := by
  induction m with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapTwoMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma swapTwoMatrix_pow_odd (m : ℕ) :
    swapTwoMatrix ^ (2 * m + 1) =
      Matrix.of ![![0, (2 : ℝ) ^ (2 * m + 1)], ![(2 : ℝ) ^ (2 * m + 1), 0]] := by
  rw [pow_succ, swapTwoMatrix_pow_even]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapTwoMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma swapTwoMatrix_isIrreducible : swapTwoMatrix.IsIrreducible := by
  have hnn : ∀ i j : Fin 2, 0 ≤ swapTwoMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [swapTwoMatrix]
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by omega, by simpa using (by norm_num [swapTwoMatrix_pow_even 1] :
      (0 : ℝ) < (swapTwoMatrix ^ (2 * 1)) 0 0)⟩
  · exact ⟨1, by omega, by norm_num [swapTwoMatrix]⟩
  · exact ⟨1, by omega, by norm_num [swapTwoMatrix]⟩
  · exact ⟨2, by omega, by simpa using (by norm_num [swapTwoMatrix_pow_even 1] :
      (0 : ℝ) < (swapTwoMatrix ^ (2 * 1)) 1 1)⟩

private lemma swapTwoMatrix_not_isPrimitive : ¬ swapTwoMatrix.IsPrimitive := by
  rintro ⟨_, k, _, hpos⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h := hpos 0 1; rw [swapTwoMatrix_pow_even] at h; norm_num at h
  · have h := hpos 0 0; rw [swapTwoMatrix_pow_odd] at h; norm_num at h

private lemma swapTwoMatrix_perronRoot : swapTwoMatrix.perronRoot = 2 := by
  refine Matrix.perronRoot_eq_of_isIrreducible_mulVec swapTwoMatrix_isIrreducible
    (by norm_num) (u := ![1, 1]) (fun i ↦ by fin_cases i <;> norm_num) ?_
  ext i; fin_cases i <;> norm_num [swapTwoMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- First pattern `p₀ = (0; 1, 1)` of the periodic two-type `1`-spread model on the `2`-tree. -/
def periodicP0 : TreePattern 2 1 (Fin 2) := TreePattern.ofChildren 0 fun _ ↦ some 1

/-- Second pattern `p₁ = (1; 0, 0)` of the periodic two-type `1`-spread model on the `2`-tree. -/
def periodicP1 : TreePattern 2 1 (Fin 2) := TreePattern.ofChildren 1 fun _ ↦ some 0

/-- Genuine two-type bipartite `1`-spread model `{(0; 1, 1), (1; 0, 0)}`. -/
def periodicSpreadS : Finset (TreePattern 2 1 (Fin 2)) := {periodicP0, periodicP1}

/-- `periodicSpreadS` is root-bijective onto `Fin 2`. -/
theorem periodicSpreadS_rootBijective : RootBijective periodicSpreadS := by
  intro b; fin_cases b
  · exact ⟨periodicP0, ⟨by simp [periodicSpreadS], rfl⟩, fun q ⟨hq, hqr⟩ ↦ by
      simp only [periodicSpreadS, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> first | rfl | exact absurd hqr (by decide)⟩
  · exact ⟨periodicP1, ⟨by simp [periodicSpreadS], rfl⟩, fun q ⟨hq, hqr⟩ ↦ by
      simp only [periodicSpreadS, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> first | rfl | exact absurd hqr (by decide)⟩

/-- `periodicSpreadS` is a valid `1`-spread model. -/
theorem periodicSpreadS_isSpreadModel : IsSpreadModel 1 periodicSpreadS :=
  periodicSpreadS_rootBijective.isSpreadModel_one

private lemma xiMatrix_periodicSpreadS_eq : xiMatrix periodicSpreadS = swapTwoMatrix := by
  have hInj := periodicSpreadS_rootBijective.rootInjective
  ext b c; fin_cases b <;> fin_cases c
  · change xiMatrix periodicSpreadS periodicP0.root 0 = swapTwoMatrix 0 0
    rw [xiMatrix_apply_of_rootInjective hInj (by simp [periodicSpreadS])]
    simp [periodicP0, swapTwoMatrix]
  · change xiMatrix periodicSpreadS periodicP0.root 1 = swapTwoMatrix 0 1
    rw [xiMatrix_apply_of_rootInjective hInj (by simp [periodicSpreadS])]
    simp [periodicP0, swapTwoMatrix]
  · change xiMatrix periodicSpreadS periodicP1.root 0 = swapTwoMatrix 1 0
    rw [xiMatrix_apply_of_rootInjective hInj (by simp [periodicSpreadS])]
    simp [periodicP1, swapTwoMatrix]
  · change xiMatrix periodicSpreadS periodicP1.root 1 = swapTwoMatrix 1 1
    rw [xiMatrix_apply_of_rootInjective hInj (by simp [periodicSpreadS])]
    simp [periodicP1, swapTwoMatrix]

/-- The `ξ`-matrix of `periodicSpreadS` is irreducible. -/
theorem xiMatrix_periodicSpreadS_isIrreducible : (xiMatrix periodicSpreadS).IsIrreducible := by
  rw [xiMatrix_periodicSpreadS_eq]; exact swapTwoMatrix_isIrreducible

/-- The `ξ`-matrix of `periodicSpreadS` is not primitive (it has period `2`). -/
theorem xiMatrix_periodicSpreadS_not_isPrimitive : ¬ (xiMatrix periodicSpreadS).IsPrimitive := by
  rw [xiMatrix_periodicSpreadS_eq]; exact swapTwoMatrix_not_isPrimitive

/-- The Perron root of `xiMatrix periodicSpreadS` equals `2`. -/
theorem xiMatrix_periodicSpreadS_perronRoot : (xiMatrix periodicSpreadS).perronRoot = 2 := by
  rw [xiMatrix_periodicSpreadS_eq]; exact swapTwoMatrix_perronRoot

/-- `![1 / 2, 1 / 2]` is the positive normalized left eigenvector of `xiMatrix periodicSpreadS`. -/
theorem xiMatrix_periodicSpreadS_leftEigvec :
    (∀ i : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) ∧
      ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 ∧
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) ᵥ* xiMatrix periodicSpreadS = (2 : ℝ) • ![1 / 2, 1 / 2] := by
  rw [xiMatrix_periodicSpreadS_eq]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two], ?_⟩
  ext j; fin_cases j <;> norm_num [swapTwoMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma spreadRateRatio_periodicSpreadS_eq (n : ℕ) :
    spreadRateRatio periodicSpreadS periodicP0 0 (fun _ ↦ 1) n =
      (swapTwoMatrix ^ n) 0 0 / ((swapTwoMatrix ^ n) 0 0 + (swapTwoMatrix ^ n) 0 1) := by
  have hp0 : periodicP0 ∈ periodicSpreadS := by simp [periodicSpreadS]
  have hInj := periodicSpreadS_rootBijective.rootInjective
  have hann : deltaAnnulus 2 (partialSum (fun _ ↦ 1) n) (partialSum (fun _ ↦ 1) (n + 1)) =
      sigmaShell 2 n := by rw [partialSum_one, partialSum_one, deltaAnnulus_succ_self]
  change (occCount (inducedInf periodicSpreadS periodicP0) _ 0 : ℝ) /
      ((suppOn (inducedInf periodicSpreadS periodicP0) _).card : ℝ) = _
  rw [hann]
  have hnum := xiMatrix_pow_apply_eq_occCount periodicSpreadS_isSpreadModel hInj hp0 0 n
  have hden := xiMatrix_pow_rowSum_eq_card_suppOn periodicSpreadS_isSpreadModel hInj hp0 n
  have hr0 : periodicP0.root = 0 := rfl
  rw [hr0, xiMatrix_periodicSpreadS_eq] at hnum hden
  rw [← hnum, ← hden, Fin.sum_univ_two]

/-- At even depths `2 * m`, the shell occurrence ratio of type `0` from `periodicP0` is `1`. -/
theorem spreadRateRatio_periodicSpreadS_even (m : ℕ) :
    spreadRateRatio periodicSpreadS periodicP0 0 (fun _ ↦ 1) (2 * m) = 1 := by
  rw [spreadRateRatio_periodicSpreadS_eq, swapTwoMatrix_pow_even]
  have h2 : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [h2]

/-- At odd depths `2 * m + 1`, the shell occurrence ratio of type `0` from `periodicP0` is `0`. -/
theorem spreadRateRatio_periodicSpreadS_odd (m : ℕ) :
    spreadRateRatio periodicSpreadS periodicP0 0 (fun _ ↦ 1) (2 * m + 1) = 0 := by
  rw [spreadRateRatio_periodicSpreadS_eq, swapTwoMatrix_pow_odd]; simp

/-- Without primitivity of `xiMatrix`, the shell ratios for `k_n = 1` oscillate between `1` and `0`
and fail to converge to the Perron eigenvector weight `1 / 2` (or to any limit). -/
theorem periodicSpreadS_not_hasSpreadRate :
    (∀ L : ℝ, ¬ HasSpreadRate periodicSpreadS periodicP0 0 (fun _ ↦ 1) L) ∧
      ¬ HasSpreadRate periodicSpreadS periodicP0 0 (fun _ ↦ 1) (1 / 2) ∧
      ¬ HasProjectedSpreadRate periodicSpreadS id periodicP0 0 (fun _ ↦ 1) (1 / 2) ∧
      ¬ HasProjectedKSpreadRate (k := 1) periodicSpreadS TreePattern.root periodicP0 0
          (fun _ ↦ 1) (1 / 2) := by
  have hall : ∀ L : ℝ, ¬ HasSpreadRate periodicSpreadS periodicP0 0 (fun _ ↦ 1) L := by
    intro L hL
    have hev : Tendsto (fun m : ℕ ↦ spreadRateRatio periodicSpreadS periodicP0 0 (fun _ ↦ 1)
        (2 * m)) atTop (𝓝 L) := hL.comp tendsto_two_mul_atTop
    have hod : Tendsto (fun m : ℕ ↦ spreadRateRatio periodicSpreadS periodicP0 0 (fun _ ↦ 1)
        (2 * m + 1)) atTop (𝓝 L) := hL.comp tendsto_two_mul_add_one_atTop
    simp only [spreadRateRatio_periodicSpreadS_even, spreadRateRatio_periodicSpreadS_odd] at hev hod
    have h1 : (1 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hev
    have h0 : (0 : ℝ) = L := tendsto_nhds_unique tendsto_const_nhds hod
    exact one_ne_zero (h1.trans h0.symm)
  have hproj_eq : projectedSpreadRateRatio periodicSpreadS id periodicP0 0 (fun _ ↦ 1) =
      spreadRateRatio periodicSpreadS periodicP0 0 (fun _ ↦ 1) := by
    have hpt : projectedTree id (inducedInf periodicSpreadS periodicP0) =
        inducedInf periodicSpreadS periodicP0 := by
      funext g; rw [projectedTree_apply]; simp
    ext n
    change (occCount (projectedTree id (inducedInf periodicSpreadS periodicP0)) _ 0 : ℝ) /
        ((suppOn (projectedTree id (inducedInf periodicSpreadS periodicP0)) _).card : ℝ) = _
    rw [hpt]; rfl
  have hk_eq : projectedKSpreadRateRatio (k := 1) periodicSpreadS TreePattern.root periodicP0 0
      (fun _ ↦ 1) = spreadRateRatio periodicSpreadS periodicP0 0 (fun _ ↦ 1) := by
    have htree : kBlockMap (k := 1) TreePattern.root (inducedInf periodicSpreadS periodicP0)
        (inducedInf_prefix_closed periodicSpreadS periodicP0) =
        inducedInf periodicSpreadS periodicP0 := by
      funext g
      change (if hh : (inducedInf periodicSpreadS periodicP0 g).isSome then
        some (infSubpattern (inducedInf periodicSpreadS periodicP0)
          (inducedInf_prefix_closed periodicSpreadS periodicP0) g hh 1).root else none) = _
      split_ifs with hh
      · have h1 := TreePattern.label_one (infSubpattern (inducedInf periodicSpreadS periodicP0)
          (inducedInf_prefix_closed periodicSpreadS periodicP0) g hh 1)
        simpa [infSubpattern_label] using h1.symm
      · cases h : inducedInf periodicSpreadS periodicP0 g with
        | none => rfl | some b => simp [h] at hh
    ext n
    change (occCount (kBlockMap (k := 1) TreePattern.root (inducedInf periodicSpreadS periodicP0)
        (inducedInf_prefix_closed periodicSpreadS periodicP0)) _ 0 : ℝ) /
      ((suppOn (kBlockMap (k := 1) TreePattern.root (inducedInf periodicSpreadS periodicP0)
        (inducedInf_prefix_closed periodicSpreadS periodicP0)) _).card : ℝ) = _
    rw [htree]; rfl
  refine ⟨hall, hall (1 / 2), fun h ↦ hall (1 / 2) ?_, fun h ↦ hall (1 / 2) ?_⟩
  · change Tendsto (projectedSpreadRateRatio periodicSpreadS id periodicP0 0 (fun _ ↦ 1))
      atTop (𝓝 (1 / 2)) at h
    rwa [hproj_eq] at h
  · change Tendsto (projectedKSpreadRateRatio (k := 1) periodicSpreadS TreePattern.root
      periodicP0 0 (fun _ ↦ 1)) atTop (𝓝 (1 / 2)) at h
    rwa [hk_eq] at h

end PeriodicTopologicalCounterexample

/-! ### 3. Induced alphabet dimension mismatch without `RootBijective` -/

section NonRootBijectiveCounterexamples

/-- Single-pattern model element `(0; 0, 0)` over `Fin 2`. -/
def nonRootBijectiveP0 : TreePattern 2 1 (Fin 2) := TreePattern.ofChildren 0 fun _ ↦ some 0

/-- Genuine `1`-spread model `{(0; 0, 0)}` over `Fin 2` omitting root `1`. -/
def nonRootBijectiveS : Finset (TreePattern 2 1 (Fin 2)) := {nonRootBijectiveP0}

/-- Without root-surjectivity, `nonRootBijectiveS` satisfies `IsSpreadModel 1` over `Fin 2` yet its
induced alphabet `B^[1]` has cardinality `1 ≠ 2`. -/
theorem nonRootBijectiveS_counterexample :
    IsSpreadModel 1 nonRootBijectiveS ∧
      ¬ RootBijective nonRootBijectiveS ∧
      (inducedIterAlphabet nonRootBijectiveS 1).card = 1 ∧
      (inducedIterAlphabet nonRootBijectiveS 1).card ≠ Fintype.card (Fin 2) := by
  have hS : IsSpreadModel 1 nonRootBijectiveS := by
    refine ⟨le_rfl, fun p hp i hi ↦ ?_⟩
    rw [nonRootBijectiveS, Finset.mem_singleton] at hp; subst hp
    refine ⟨nonRootBijectiveP0, ⟨by simp [nonRootBijectiveS], TreePattern.ext_zero ?_⟩,
      fun q ⟨hq, _⟩ ↦ by simpa [nonRootBijectiveS] using hq⟩
    rw [TreePattern.truncate_root, ← Option.some_inj, TreePattern.subpattern_root_eq]
    simp [nonRootBijectiveP0]
  have hnotBij : ¬ RootBijective nonRootBijectiveS := by
    intro hbij
    obtain ⟨q, ⟨hq, hqr⟩, _⟩ := hbij 1
    rw [nonRootBijectiveS, Finset.mem_singleton] at hq; subst hq
    exact absurd hqr (by decide)
  have hcard : (inducedIterAlphabet nonRootBijectiveS 1).card = 1 := by
    change (nonRootBijectiveS.image fun p ↦ inducedIter nonRootBijectiveS p 1).card = 1
    simp [nonRootBijectiveS]
  exact ⟨hS, hnotBij, hcard, by rw [hcard]; decide⟩

private def threePatQ1 : TreePattern 2 1 (Fin 2) :=
  TreePattern.ofChildren 1 fun i ↦ if i = 0 then some 0 else none

private def threePatQ2 : TreePattern 2 1 (Fin 2) := TreePattern.ofChildren 1 fun _ ↦ some 0

/-- Genuine three-pattern `1`-spread model `{(0; 0, 0), (1; 0), (1; 0, 0)}` over `Fin 2` in which
every symbol in `Fin 2` occurs as a root, yet root-injectivity fails and `|B^[1]| = 3 ≠ 2`. -/
def nonRootInjectiveThreeS : Finset (TreePattern 2 1 (Fin 2)) :=
  {nonRootBijectiveP0, threePatQ1, threePatQ2}

/-- In `nonRootInjectiveThreeS`, `IsSpreadModel 1` and root-surjectivity hold, yet
`¬ RootInjective` and `(inducedIterAlphabet nonRootInjectiveThreeS 1).card = 3 ≠ 2`. -/
theorem nonRootInjectiveThreeS_counterexample :
    IsSpreadModel 1 nonRootInjectiveThreeS ∧
      (∀ b : Fin 2, ∃ p ∈ nonRootInjectiveThreeS, p.root = b) ∧
      ¬ RootInjective nonRootInjectiveThreeS ∧
      (inducedIterAlphabet nonRootInjectiveThreeS 1).card = 3 ∧
      (inducedIterAlphabet nonRootInjectiveThreeS 1).card ≠ Fintype.card (Fin 2) := by
  have hne01 : nonRootBijectiveP0 ≠ threePatQ1 := fun h ↦ by
    have hr := congrArg TreePattern.root h; simp [nonRootBijectiveP0, threePatQ1] at hr
  have hne02 : nonRootBijectiveP0 ≠ threePatQ2 := fun h ↦ by
    have hr := congrArg TreePattern.root h; simp [nonRootBijectiveP0, threePatQ2] at hr
  have hne12 : threePatQ1 ≠ threePatQ2 := fun h ↦ by
    have hl := congrArg (fun p ↦ p.label (FreeMonoid.of (1 : Fin 2))) h
    simp [threePatQ1, threePatQ2] at hl
  have hS : IsSpreadModel 1 nonRootInjectiveThreeS := by
    refine ⟨le_rfl, fun p hp i hi ↦ ?_⟩
    have hchild0 : p.label (FreeMonoid.of i) = some 0 := by
      simp only [nonRootInjectiveThreeS, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · simp [nonRootBijectiveP0]
      · simp only [threePatQ1, TreePattern.ofChildren_of] at hi ⊢
        split_ifs at hi ⊢
        · rfl
        · simp at hi
      · simp [threePatQ2]
    refine ⟨nonRootBijectiveP0, ⟨by simp [nonRootInjectiveThreeS], TreePattern.ext_zero ?_⟩,
      fun q ⟨hq, hqtr⟩ ↦ ?_⟩
    · rw [TreePattern.truncate_root, ← Option.some_inj, TreePattern.subpattern_root_eq, hchild0]
      rfl
    · have hroot := congrArg (fun t : TreePattern 2 0 (Fin 2) ↦ some t.root) hqtr
      simp only [TreePattern.truncate_root, TreePattern.subpattern_root_eq, hchild0,
        Option.some.injEq] at hroot
      simp only [nonRootInjectiveThreeS, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · rfl
      · exact absurd hroot (by decide)
      · exact absurd hroot (by decide)
  have hsurj : ∀ b : Fin 2, ∃ p ∈ nonRootInjectiveThreeS, p.root = b := fun b ↦ by
    fin_cases b
    · exact ⟨nonRootBijectiveP0, by simp [nonRootInjectiveThreeS], rfl⟩
    · exact ⟨threePatQ1, by simp [nonRootInjectiveThreeS], rfl⟩
  have hnotInj : ¬ RootInjective nonRootInjectiveThreeS := fun hinj ↦
    hne12 (hinj threePatQ1 (by simp [nonRootInjectiveThreeS]) threePatQ2
      (by simp [nonRootInjectiveThreeS]) rfl)
  have halph : inducedIterAlphabet nonRootInjectiveThreeS 1 = nonRootInjectiveThreeS := by
    change (nonRootInjectiveThreeS.image fun p ↦ inducedIter nonRootInjectiveThreeS p 1) = _
    ext q; simp only [Finset.mem_image]
    exact ⟨fun ⟨p, hp, hpq⟩ ↦ hpq ▸ (inducedIter_eq_self hS hp).symm ▸ hp,
      fun hq ↦ ⟨q, hq, inducedIter_eq_self hS hq⟩⟩
  have hcard : (inducedIterAlphabet nonRootInjectiveThreeS 1).card = 3 := by
    rw [halph, nonRootInjectiveThreeS, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simpa using hne12
    · simp [hne01, hne02]
  exact ⟨hS, hsurj, hnotInj, hcard, by rw [hcard]; decide⟩

end NonRootBijectiveCounterexamples

/-! ### 4. Periodic supercritical random `1`-spread model counterexample -/

section PeriodicRandomCounterexample

/-- Trivial choice-space `PMF`s for the periodic two-type stochastic substitution counterexample. -/
def periodicRandProbs : ∀ _ : Fin 2, PMF Unit := fun _ ↦ PMF.pure ()

/-- Bipartite `2`-offspring rule: type `0` produces `(0, 2)` and type `1` produces `(2, 0)`. -/
def periodicRandOffspring : ∀ _ : Fin 2, Unit → (Fin 2 → ℕ)
  | 0, () => ![0, 2]
  | 1, () => ![2, 0]

/-- Canonical two-type stochastic substitution process started from a single type-`0` ancestor. -/
def periodicRandProcess : ℕ → CanonicalSubstSample (Fin 2) (fun _ ↦ Unit) → (Fin 2 → ℕ) :=
  canonicalSubstProcess periodicRandOffspring (Pi.single 0 1)

private lemma periodicRandStep_eq (t : ℕ) (n : Fin 2 → ℕ)
    (ω : CanonicalSubstSample (Fin 2) (fun _ ↦ Unit)) :
    canonicalSubstStep periodicRandOffspring t n ω = ![2 * n 1, 2 * n 0] := by
  ext j; fin_cases j <;>
    simp [canonicalSubstStep_apply, Fin.sum_univ_two, periodicRandOffspring, Nat.mul_comm]

private lemma periodicRandProcess_even_odd (m : ℕ)
    (ω : CanonicalSubstSample (Fin 2) (fun _ ↦ Unit)) :
    periodicRandProcess (2 * m) ω = ![2 ^ (2 * m), 0] ∧
      periodicRandProcess (2 * m + 1) ω = ![0, 2 ^ (2 * m + 1)] := by
  induction m with
  | zero =>
    constructor
    · ext j; fin_cases j <;> simp [periodicRandProcess, canonicalSubstProcess_zero]
    · simp only [Nat.mul_zero, zero_add, periodicRandProcess, canonicalSubstProcess_succ,
        canonicalSubstProcess_zero, periodicRandStep_eq]
      ext j; fin_cases j <;> simp
  | succ m ih =>
    have hodd := ih.2
    have hev' : periodicRandProcess (2 * (m + 1)) ω = ![2 ^ (2 * (m + 1)), 0] := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, periodicRandProcess,
        canonicalSubstProcess_succ]
      change canonicalSubstStep periodicRandOffspring (2 * m + 1)
        (periodicRandProcess (2 * m + 1) ω) ω = _
      rw [hodd, periodicRandStep_eq]
      ext j; fin_cases j <;> simp [pow_succ, Nat.mul_comm]
    have hodd' : periodicRandProcess (2 * (m + 1) + 1) ω = ![0, 2 ^ (2 * (m + 1) + 1)] := by
      rw [periodicRandProcess, canonicalSubstProcess_succ]
      change canonicalSubstStep periodicRandOffspring (2 * (m + 1))
        (periodicRandProcess (2 * (m + 1)) ω) ω = _
      rw [hev', periodicRandStep_eq]
      ext j; fin_cases j <;> simp [pow_succ, Nat.mul_comm]
    exact ⟨hev', hodd'⟩

/-- Genuine non-singular supercritical `IsStochasticSubstitutionProcess` with finite `Z log Z`
moments, irreducible mean matrix `[[0, 2], [2, 0]]`, Perron root `2 > 1`, positive normalized left
eigenvector `(1/2, 1/2)`, and sure non-extinction, whose normalized type-`0` population and
generation proportions alternate between `1` and `0` on every sample path. -/
theorem periodicRandom_counterexample :
    IsStochasticSubstitutionProcess (canonicalSubstFiltration (fun _ ↦ Unit))
      (canonicalSubstMeasure periodicRandProbs) periodicRandProbs periodicRandOffspring
      periodicRandProcess ∧
    (∀ i : Fin 2, ∀ u : Unit, ∑ j, periodicRandOffspring i u j = 2 ∧
      ∑ j, periodicRandOffspring i u j ≠ 1) ∧
    (∀ i j : Fin 2, ∑ u : Unit, (periodicRandProbs i u).toReal *
      ((periodicRandOffspring i u j : ℝ) * Real.log (periodicRandOffspring i u j : ℝ)) ≤
        2 * Real.log 2) ∧
    offspringMeanMatrix periodicRandProbs periodicRandOffspring = Matrix.of ![![0, 2], ![2, 0]] ∧
    (offspringMeanMatrix periodicRandProbs periodicRandOffspring).IsIrreducible ∧
    ¬ (offspringMeanMatrix periodicRandProbs periodicRandOffspring).IsPrimitive ∧
    (offspringMeanMatrix periodicRandProbs periodicRandOffspring).perronRoot = 2 ∧
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) ᵥ*
      offspringMeanMatrix periodicRandProbs periodicRandOffspring = (2 : ℝ) • ![1 / 2, 1 / 2] ∧
    (∀ t ω, ∃ j : Fin 2, 0 < periodicRandProcess t ω j) ∧
    (∀ m ω, (periodicRandProcess (2 * m) ω 0 : ℝ) / (2 : ℝ) ^ (2 * m) = 1 ∧
      (periodicRandProcess (2 * m + 1) ω 0 : ℝ) / (2 : ℝ) ^ (2 * m + 1) = 0 ∧
      (periodicRandProcess (2 * m) ω 0 : ℝ) /
        ∑ j : Fin 2, (periodicRandProcess (2 * m) ω j : ℝ) = 1 ∧
      (periodicRandProcess (2 * m + 1) ω 0 : ℝ) /
        ∑ j : Fin 2, (periodicRandProcess (2 * m + 1) ω j : ℝ) = 0) ∧
    (∀ ω L, ¬ Tendsto (fun t ↦ (periodicRandProcess t ω 0 : ℝ) / (2 : ℝ) ^ t) atTop (𝓝 L)) ∧
    (∀ ω L, ¬ Tendsto (fun t ↦ (periodicRandProcess t ω 0 : ℝ) /
        ∑ j : Fin 2, (periodicRandProcess t ω j : ℝ)) atTop (𝓝 L)) := by
  have hproc := isStochasticSubstitutionProcess_canonicalSubstProcess
    periodicRandProbs periodicRandOffspring (Pi.single 0 1)
  have hmean : offspringMeanMatrix periodicRandProbs periodicRandOffspring = swapTwoMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [offspringMeanMatrix_apply, periodicRandProbs, periodicRandOffspring, swapTwoMatrix]
  have hzlog : ∀ i j : Fin 2, ∑ u : Unit, (periodicRandProbs i u).toReal *
      ((periodicRandOffspring i u j : ℝ) * Real.log (periodicRandOffspring i u j : ℝ)) ≤
        2 * Real.log 2 := fun i j ↦ by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    fin_cases i <;> fin_cases j <;>
      simp [periodicRandProbs, periodicRandOffspring] <;> linarith
  have heig : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ᵥ* swapTwoMatrix = (2 : ℝ) • ![1 / 2, 1 / 2] := by
    ext j; fin_cases j <;> norm_num [swapTwoMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hnonext : ∀ t ω, ∃ j : Fin 2, 0 < periodicRandProcess t ω j := fun t ω ↦ by
    rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · exact ⟨0, by rw [(periodicRandProcess_even_odd m ω).1]; simp⟩
    · exact ⟨1, by rw [(periodicRandProcess_even_odd m ω).2]; simp⟩
  have halt : ∀ m ω, (periodicRandProcess (2 * m) ω 0 : ℝ) / (2 : ℝ) ^ (2 * m) = 1 ∧
      (periodicRandProcess (2 * m + 1) ω 0 : ℝ) / (2 : ℝ) ^ (2 * m + 1) = 0 ∧
      (periodicRandProcess (2 * m) ω 0 : ℝ) /
        ∑ j : Fin 2, (periodicRandProcess (2 * m) ω j : ℝ) = 1 ∧
      (periodicRandProcess (2 * m + 1) ω 0 : ℝ) /
        ∑ j : Fin 2, (periodicRandProcess (2 * m + 1) ω j : ℝ) = 0 := fun m ω ↦ by
    obtain ⟨hev, hodd⟩ := periodicRandProcess_even_odd m ω
    have h2ev : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hev, hodd]
    simp [Fin.sum_univ_two, h2ev]
  have hno_lim1 : ∀ ω L,
      ¬ Tendsto (fun t ↦ (periodicRandProcess t ω 0 : ℝ) / (2 : ℝ) ^ t) atTop (𝓝 L) := by
    intro ω L hL
    have hev := hL.comp tendsto_two_mul_atTop
    have hod := hL.comp tendsto_two_mul_add_one_atTop
    have hev1 : (fun m : ℕ ↦ (periodicRandProcess (2 * m) ω 0 : ℝ) / (2 : ℝ) ^ (2 * m)) =
        fun _ ↦ 1 := funext fun m ↦ (halt m ω).1
    have hod0 : (fun m : ℕ ↦ (periodicRandProcess (2 * m + 1) ω 0 : ℝ) / (2 : ℝ) ^ (2 * m + 1)) =
        fun _ ↦ 0 := funext fun m ↦ (halt m ω).2.1
    change Tendsto (fun m : ℕ ↦ (periodicRandProcess (2 * m) ω 0 : ℝ) / (2 : ℝ) ^ (2 * m))
      atTop (𝓝 L) at hev
    change Tendsto (fun m : ℕ ↦ (periodicRandProcess (2 * m + 1) ω 0 : ℝ) / (2 : ℝ) ^ (2 * m + 1))
      atTop (𝓝 L) at hod
    rw [hev1] at hev; rw [hod0] at hod
    exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds hev).trans
      (tendsto_nhds_unique tendsto_const_nhds hod).symm)
  have hno_lim2 : ∀ ω L, ¬ Tendsto (fun t ↦ (periodicRandProcess t ω 0 : ℝ) /
      ∑ j : Fin 2, (periodicRandProcess t ω j : ℝ)) atTop (𝓝 L) := by
    intro ω L hL
    have hev := hL.comp tendsto_two_mul_atTop
    have hod := hL.comp tendsto_two_mul_add_one_atTop
    have hev1 : (fun m : ℕ ↦ (periodicRandProcess (2 * m) ω 0 : ℝ) /
        ∑ j : Fin 2, (periodicRandProcess (2 * m) ω j : ℝ)) = fun _ ↦ 1 :=
      funext fun m ↦ (halt m ω).2.2.1
    have hod0 : (fun m : ℕ ↦ (periodicRandProcess (2 * m + 1) ω 0 : ℝ) /
        ∑ j : Fin 2, (periodicRandProcess (2 * m + 1) ω j : ℝ)) = fun _ ↦ 0 :=
      funext fun m ↦ (halt m ω).2.2.2
    change Tendsto (fun m : ℕ ↦ (periodicRandProcess (2 * m) ω 0 : ℝ) /
      ∑ j : Fin 2, (periodicRandProcess (2 * m) ω j : ℝ)) atTop (𝓝 L) at hev
    change Tendsto (fun m : ℕ ↦ (periodicRandProcess (2 * m + 1) ω 0 : ℝ) /
      ∑ j : Fin 2, (periodicRandProcess (2 * m + 1) ω j : ℝ)) atTop (𝓝 L) at hod
    rw [hev1] at hev; rw [hod0] at hod
    exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds hev).trans
      (tendsto_nhds_unique tendsto_const_nhds hod).symm)
  refine ⟨hproc, fun i u ↦ by fin_cases i <;> cases u <;> simp [periodicRandOffspring],
    hzlog, hmean, ?_, ?_, ?_, ?_, hnonext, halt, hno_lim1, hno_lim2⟩
  · rw [hmean]; exact swapTwoMatrix_isIrreducible
  · rw [hmean]; exact swapTwoMatrix_not_isPrimitive
  · rw [hmean]; exact swapTwoMatrix_perronRoot
  · rw [hmean]; exact heig

end PeriodicRandomCounterexample

/-! ### 5. Worked-example formula and matrix discrepancies -/

section WorkedExampleDiscrepancies

/-- Printed matrix for `P⁻¹` in the `(1, 0)` topological example with `(1, 1)` entry `-1 / 2`. -/
def ex411PinvPrinted : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![(Real.sqrt 3 - 1) / 2, (Real.sqrt 3 - 1) / 2, 2 - Real.sqrt 3],
      ![-1 / 2, -1 / 2, 0],
      ![-Real.sqrt 3 / 6, -Real.sqrt 3 / 6, (Real.sqrt 3 + 3) / 6]]

/-- With `(1, 1)` entry `-1 / 2` instead of `1 / 2`, `(ex411P * ex411PinvPrinted) 0 1 = 1 ≠ 0`,
so `ex411P * ex411PinvPrinted ≠ 1`. -/
theorem ex411_printed_pinv_not_inv :
    (ex411P * ex411PinvPrinted) 0 1 = 1 ∧
      (ex411P * ex411PinvPrinted) 0 1 ≠ 0 ∧
      ex411P * ex411PinvPrinted ≠ 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp00 : ex411P 0 0 = (2 * Real.sqrt 3 + 3) / 6 := rfl
  have hp01 : ex411P 0 1 = -1 := rfl
  have hp02 : ex411P 0 2 = (-Real.sqrt 3 + 1) / 2 := rfl
  have h01 : (ex411P * ex411PinvPrinted) 0 1 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three, hp00, hp01, hp02]
    simp only [ex411PinvPrinted, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring_nf; rw [hsq]; ring
  refine ⟨h01, by rw [h01]; norm_num, fun heq ↦ ?_⟩
  have h1 := congrFun (congrFun heq 0) 1
  rw [h01] at h1
  norm_num [Matrix.one_apply] at h1

/-- In the `(1, 1)` topological example, the printed numerator `2^n / 3 - 1/2 + (-(-1)^n) / 6`
differs from `(ex412Matrix ^ n) 2 1` at every odd `n = 2 * m + 1` (in particular `1/3 ≠ 0` at
`n = 1`). -/
theorem ex412_printed_num_discrepancy :
    (∀ m : ℕ, (2 : ℝ) ^ (2 * m + 1) / 3 - 1 / 2 + (-((-1 : ℝ) ^ (2 * m + 1))) / 6 ≠
      (ex412Matrix ^ (2 * m + 1)) 2 1) ∧
      (2 : ℝ) ^ 1 / 3 - 1 / 2 + (-((-1 : ℝ) ^ 1)) / 6 = 1 / 3 ∧
      (ex412Matrix ^ 1) 2 1 = 0 := by
  refine ⟨fun m ↦ ?_, by norm_num, by rw [(ex412Matrix_pow_row2_entries 1).2.1]; norm_num⟩
  rw [(ex412Matrix_pow_row2_entries (2 * m + 1)).2.1]
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hodd]; norm_num

/-- In the five-type random `0`-block example, the `(1, 1)` entry of the offspring mean matrix is
`2 / 3` rather than the printed `2 / 5`, strictly increasing the Perron root. -/
theorem ex421_printed_mean_discrepancy :
    offspringMeanMatrix ex421Probs ex421Offspring 1 1 = 2 / 3 ∧
      ex421MeanPrinted 1 1 = 2 / 5 ∧
      offspringMeanMatrix ex421Probs ex421Offspring ≠ ex421MeanPrinted ∧
      ex421MeanPrinted.perronRoot < ex421MeanTrue.perronRoot := by
  have hmtrue : ex421MeanTrue 1 1 = 2 / 3 := rfl
  have hprint : ex421MeanPrinted 1 1 = 2 / 5 := rfl
  have htrue : offspringMeanMatrix ex421Probs ex421Offspring 1 1 = 2 / 3 := by
    rw [ex421MeanTrue_eq_offspringMeanMatrix]; exact hmtrue
  refine ⟨htrue, hprint, fun h ↦ ?_,
    by linarith [ex421MeanPrinted_perronRoot_bounds.2, ex421MeanTrue_perronRoot_bounds.1]⟩
  have h11 := congrFun (congrFun h 1) 1
  rw [htrue, hprint] at h11; norm_num at h11

/-- In the two-type and induced four-type random `1`-block examples, the true base mean matrix is
`[[5/3, 1], [1, 1/2]] ≠ [[3/5, 2/3], [1, 1/2]]`, and the `(3, 2)` entry of the induced mean matrix
is `1 / 2` rather than `5 / 6`, strictly changing the Perron root. -/
theorem ex422_printed_mean_discrepancy :
    offspringMeanMatrix exR1Probs exR1Offspring = Matrix.of ![![5 / 3, 1], ![1, 1 / 2]] ∧
      offspringMeanMatrix exR1Probs exR1Offspring ≠ Matrix.of ![![3 / 5, 2 / 3], ![1, 1 / 2]] ∧
      offspringMeanMatrix exR2Probs exR2Offspring 3 2 = 1 / 2 ∧
      ex422MeanPrinted 3 2 = 5 / 6 ∧
      ex422MeanPrinted.perronRoot < ex422MeanTrue.perronRoot := by
  have hr1 : offspringMeanMatrix exR1Probs exR1Offspring = Matrix.of ![![5 / 3, 1], ![1, 1 / 2]] :=
    exR1Mean_eq_offspringMeanMatrix
  have hr1_ne : offspringMeanMatrix exR1Probs exR1Offspring ≠
      Matrix.of ![![3 / 5, 2 / 3], ![1, 1 / 2]] := by
    rw [hr1]; intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  have hmtrue : ex422MeanTrue 3 2 = 1 / 2 := rfl
  have hr2_true : offspringMeanMatrix exR2Probs exR2Offspring 3 2 = 1 / 2 := by
    rw [ex422MeanTrue_eq_offspringMeanMatrix]; exact hmtrue
  have hr2_print : ex422MeanPrinted 3 2 = 5 / 6 := rfl
  have hρ : ex422MeanPrinted.perronRoot < ex422MeanTrue.perronRoot := by
    rw [ex422MeanTrue_perronRoot.2]
    linarith [ex422EigvecApproxPaper_properties.2.2.2.1, exR1Mean_perronRoot.2.1]
  exact ⟨hr1, hr1_ne, hr2_true, hr2_print, hρ⟩

end WorkedExampleDiscrepancies

end Papers.arxiv_2501_01091
