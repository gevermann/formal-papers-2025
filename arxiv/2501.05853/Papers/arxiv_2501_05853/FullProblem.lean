module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov, "Multidimensional moment
   problem and diagonal Schur algorithm", arXiv:2501.05853, https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05853.ShiftedDiagonalProblem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Full Multidimensional Moment Problem (`Multdim_1.tex`, Section 4)

This module formalizes Section 4 (`arXiv:2501.05853v1`) under standard Lean axioms inside
`namespace Papers.«arxiv-2501.05853»`:

1. The disjoint `n`-branch partition of valid shifted-diagonal tuples via `firstZeroIdx`, the
   canonical diagonal-index bijection `diagDecompEquiv`, and the branch partition
   `diagDecompBranchEquiv` (`\eqref{20.5.eert_1}`, `\eqref{20.5.289s}`, `\eqref{20.4.eert_2cx}`).
2. Exact finite partial-sum decomposition `multidimPartialSum_eq_sum_shiftedDiagPartialSum`,
   norm-scale remainder estimates, repaired truncated and full asymptotic decomposition theorems
   (`solvesMultidimTruncatedMP_of_diagonal_decomposition`,
   `solvesMultidimFullMP_of_diagonal_branch_sums`,
   `solvesMultidimFullMP_of_finite_diagonal_support`), and bridges to the Section 3 J-fraction
   and odd/even S-fraction representations (`20pxprop5.2(1)`, `20.th5.11(1)`).
3. Full multidimensional Stieltjes-transform expansion
   (`solvesMultidimFullMP_stieltjesTransformMultidim`), axis-marginal moment consistency
   (`hasFullMoments1D_axis_marginal`), and the two-diagonal indeterminate non-vacuity witness
   `twoDiagTwoPowSqSeq_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal OnePoint

/-! ### Section 1: Disjoint $n$-Branch Partition & Diagonal-Index Bijection -/

section DiagonalPartition

/-- First coordinate index `k : Fin n` at which `jShift k = 0`, or `none` if every coordinate of
`jShift` is at least `1` (indexing the `n` disjoint branches of `\eqref{20.5.eert_1}` and
`\eqref{20.5.289s}`). -/
def firstZeroIdx {n : ℕ} (jShift : Fin n → ℕ) : Option (Fin n) :=
  let S := Finset.univ.filter (fun i : Fin n ↦ jShift i = 0)
  if h : S.Nonempty then some (S.min' h) else none

theorem firstZeroIdx_def {n : ℕ} (jShift : Fin n → ℕ) :
    firstZeroIdx jShift =
      if h : (Finset.univ.filter (fun i : Fin n ↦ jShift i = 0)).Nonempty then
        some ((Finset.univ.filter (fun i : Fin n ↦ jShift i = 0)).min' h)
      else none := by rfl

theorem firstZeroIdx_eq_some_iff {n : ℕ} {jShift : Fin n → ℕ} {k : Fin n} :
    firstZeroIdx jShift = some k ↔ (∀ i < k, 1 ≤ jShift i) ∧ jShift k = 0 := by
  rw [firstZeroIdx_def]
  set S := Finset.univ.filter (fun i : Fin n ↦ jShift i = 0)
  constructor
  · intro h
    split_ifs at h with hS
    obtain rfl := Option.some.inj h
    have hk_mem := Finset.min'_mem S hS
    rw [Finset.mem_filter] at hk_mem
    refine ⟨fun i hik ↦ ?_, hk_mem.2⟩
    by_contra! hi0
    have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    exact absurd (Finset.min'_le S i hi_mem) (not_le_of_gt hik)
  · rintro ⟨hlt, hk0⟩
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩
    have hS : S.Nonempty := ⟨k, hk_mem⟩
    split_ifs
    congr 1
    refine le_antisymm (Finset.min'_le S k hk_mem) ?_
    by_contra! hlt_min
    have hm_mem := Finset.min'_mem S hS
    rw [Finset.mem_filter] at hm_mem
    have h1 := hlt (S.min' hS) hlt_min
    omega

theorem firstZeroIdx_isSome_iff {n : ℕ} {jShift : Fin n → ℕ} :
    (firstZeroIdx jShift).isSome ↔ IsValidDiagShift jShift := by
  rw [isValidDiagShift_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
    exact ⟨k, (firstZeroIdx_eq_some_iff.mp hk).2⟩
  · rintro ⟨k, hk⟩
    have hS : (Finset.univ.filter (fun i : Fin n ↦ jShift i = 0)).Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    rw [firstZeroIdx_def]
    split_ifs
    rfl

theorem firstZeroIdx_eq_none_iff {n : ℕ} {jShift : Fin n → ℕ} :
    firstZeroIdx jShift = none ↔ ¬ IsValidDiagShift jShift := by
  rw [← firstZeroIdx_isSome_iff, Option.not_isSome_iff_eq_none]

/-- Minimum coordinate `min_i α i` of a multi-index `α : Fin n → ℕ` for `1 ≤ n`. -/
def diagMinCoord {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) : ℕ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α

theorem diagMinCoord_def {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) :
    diagMinCoord hn α = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α := by rfl

theorem diagMinCoord_le {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) (i : Fin n) :
    diagMinCoord hn α ≤ α i :=
  Finset.inf'_le α (Finset.mem_univ i)

theorem exists_eq_diagMinCoord {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) :
    ∃ k : Fin n, α k = diagMinCoord hn α := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α
  exact ⟨k, hk.symm⟩

/-- Valid shifted-diagonal base `i ↦ α i - diagMinCoord hn α` of a multi-index `α`. -/
def diagShiftPart {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) : Fin n → ℕ :=
  fun i ↦ α i - diagMinCoord hn α

theorem diagShiftPart_def {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) :
    diagShiftPart hn α = fun i ↦ α i - diagMinCoord hn α := by rfl

@[simp, grind =]
theorem diagShiftPart_apply {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) (i : Fin n) :
    diagShiftPart hn α i = α i - diagMinCoord hn α := by rfl

theorem diagShiftPart_add_diagMinCoord {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) (i : Fin n) :
    diagShiftPart hn α i + diagMinCoord hn α = α i :=
  Nat.sub_add_cancel (diagMinCoord_le hn α i)

theorem isValidDiagShift_diagShiftPart {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) :
    IsValidDiagShift (diagShiftPart hn α) := by
  obtain ⟨k, hk⟩ := exists_eq_diagMinCoord hn α
  exact isValidDiagShift_iff.mpr ⟨k, by simp [hk]⟩

theorem diagMinCoord_shift_add {n : ℕ} (hn : 1 ≤ n) {jShift : Fin n → ℕ}
    (hj : IsValidDiagShift jShift) (m : ℕ) :
    diagMinCoord hn (fun i ↦ jShift i + m) = m := by
  obtain ⟨k, hk⟩ := isValidDiagShift_iff.mp hj
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ Nat.le_add_left m (jShift i))
  calc diagMinCoord hn (fun i ↦ jShift i + m)
      ≤ jShift k + m := diagMinCoord_le hn (fun i ↦ jShift i + m) k
    _ = m := by rw [hk, zero_add]

theorem diagShiftPart_shift_add {n : ℕ} (hn : 1 ≤ n) {jShift : Fin n → ℕ}
    (hj : IsValidDiagShift jShift) (m : ℕ) :
    diagShiftPart hn (fun i ↦ jShift i + m) = jShift := by
  ext i
  rw [diagShiftPart_apply, diagMinCoord_shift_add hn hj m, Nat.add_sub_cancel]

/-- Canonical diagonal-index bijection (`\eqref{20.4.eert_2cx}`):
`{jShift : Fin n → ℕ // IsValidDiagShift jShift} × ℕ ≃ (Fin n → ℕ)` sending `(jShift, m)` to
`i ↦ jShift i + m`. -/
def diagDecompEquiv {n : ℕ} (hn : 1 ≤ n) :
    {jShift : Fin n → ℕ // IsValidDiagShift jShift} × ℕ ≃ (Fin n → ℕ) where
  toFun p i := p.1.1 i + p.2
  invFun α := (⟨diagShiftPart hn α, isValidDiagShift_diagShiftPart hn α⟩, diagMinCoord hn α)
  left_inv := fun ⟨⟨_, hj⟩, m⟩ ↦
    Prod.ext (Subtype.ext (diagShiftPart_shift_add hn hj m)) (diagMinCoord_shift_add hn hj m)
  right_inv α := funext (diagShiftPart_add_diagMinCoord hn α)

@[simp, grind =]
theorem diagDecompEquiv_apply {n : ℕ} (hn : 1 ≤ n)
    (p : {jShift : Fin n → ℕ // IsValidDiagShift jShift} × ℕ) (i : Fin n) :
    diagDecompEquiv hn p i = p.1.1 i + p.2 := by rfl

@[simp]
theorem diagDecompEquiv_symm_apply_fst {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) :
    ((diagDecompEquiv hn).symm α).1.1 = diagShiftPart hn α := by rfl

@[simp]
theorem diagDecompEquiv_symm_apply_snd {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℕ) :
    ((diagDecompEquiv hn).symm α).2 = diagMinCoord hn α := by rfl

theorem sum_diagDecompEquiv {n : ℕ} (hn : 1 ≤ n)
    (j : {jShift : Fin n → ℕ // IsValidDiagShift jShift}) (m : ℕ) :
    ∑ i, (diagDecompEquiv hn (j, m)) i = ∑ i, j.1 i + n * m := by
  simp_rw [diagDecompEquiv_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Disjoint `n`-branch partition of valid shifted-diagonal tuples indexed by `firstZeroIdx`
(`\eqref{20.5.eert_1}`, `\eqref{20.5.289s}`). -/
def diagDecompBranchEquiv {n : ℕ} :
    {jShift : Fin n → ℕ // IsValidDiagShift jShift} ≃
      Σ k : Fin n, {jShift : Fin n → ℕ // (∀ i < k, 1 ≤ jShift i) ∧ jShift k = 0} where
  toFun j :=
    let hsome := firstZeroIdx_isSome_iff.mpr j.2
    let k := (firstZeroIdx j.1).get hsome
    ⟨k, ⟨j.1, firstZeroIdx_eq_some_iff.mp (Option.some_get hsome).symm⟩⟩
  invFun p := ⟨p.2.1, isValidDiagShift_iff.mpr ⟨p.1, p.2.2.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv := by
    rintro ⟨k, ⟨jShift, hj⟩⟩
    have hsome : (firstZeroIdx jShift).isSome :=
      firstZeroIdx_isSome_iff.mpr (isValidDiagShift_iff.mpr ⟨k, hj.2⟩)
    have hk : (firstZeroIdx jShift).get hsome = k :=
      Option.some.inj ((Option.some_get hsome).trans (firstZeroIdx_eq_some_iff.mpr hj))
    have hsig : ∀ {k₁ k₂ : Fin n} (_ : k₁ = k₂)
        (h₁ : (∀ i < k₁, 1 ≤ jShift i) ∧ jShift k₁ = 0)
        (h₂ : (∀ i < k₂, 1 ≤ jShift i) ∧ jShift k₂ = 0),
        (⟨k₁, ⟨jShift, h₁⟩⟩ :
          Σ k : Fin n, {jShift : Fin n → ℕ // (∀ i < k, 1 ≤ jShift i) ∧ jShift k = 0}) =
          ⟨k₂, ⟨jShift, h₂⟩⟩ := by
      rintro k₁ _ rfl _ _; rfl
    exact hsig hk _ _

@[simp]
theorem diagDecompBranchEquiv_apply_fst {n : ℕ}
    (j : {jShift : Fin n → ℕ // IsValidDiagShift jShift}) :
    (diagDecompBranchEquiv j).1 = (firstZeroIdx j.1).get (firstZeroIdx_isSome_iff.mpr j.2) := by
  rfl

@[simp]
theorem diagDecompBranchEquiv_apply_coe {n : ℕ}
    (j : {jShift : Fin n → ℕ // IsValidDiagShift jShift}) :
    (diagDecompBranchEquiv j).2.1 = j.1 := by rfl

@[simp]
theorem diagDecompBranchEquiv_symm_apply_coe {n : ℕ}
    (p : Σ k : Fin n, {jShift : Fin n → ℕ // (∀ i < k, 1 ≤ jShift i) ∧ jShift k = 0}) :
    (diagDecompBranchEquiv.symm p).1 = p.2.1 := by rfl

end DiagonalPartition

/-! ### Section 2: Exact Finite & Asymptotic Partial-Sum Decomposition
(`20pxprop5.2(1)`, `20.th5.11(1)`) -/

section PartialSumDecomposition

/-- Finite set of valid diagonal shifts `jShift : Fin n → ℕ` of total degree `≤ ℓ`. -/
def validShiftsLe (n ℓ : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.range (ℓ + 1)).biUnion fun r ↦
    @Finset.filter (Fin n → ℕ) IsValidDiagShift (fun _ ↦ Classical.propDecidable _)
      (multiIndicesOfDeg n r)

theorem validShiftsLe_def (n ℓ : ℕ) :
    validShiftsLe n ℓ = (Finset.range (ℓ + 1)).biUnion fun r ↦
      @Finset.filter (Fin n → ℕ) IsValidDiagShift (fun _ ↦ Classical.propDecidable _)
        (multiIndicesOfDeg n r) := by rfl

theorem mem_validShiftsLe_iff {n ℓ : ℕ} {jShift : Fin n → ℕ} :
    jShift ∈ validShiftsLe n ℓ ↔ IsValidDiagShift jShift ∧ ∑ i, jShift i ≤ ℓ := by
  classical
  simp only [validShiftsLe_def, Finset.mem_biUnion, Finset.mem_range, @Finset.mem_filter,
    mem_multiIndicesOfDeg_iff]
  constructor
  · rintro ⟨r, hr, hsum, hj⟩; exact ⟨hj, by omega⟩
  · rintro ⟨hj, hsum⟩; exact ⟨∑ i, jShift i, Nat.lt_succ_of_le hsum, rfl, hj⟩

/-- The `k`-th branch of valid diagonal shifts of total degree `≤ ℓ` (`firstZeroIdx = some k`). -/
def validShiftsBranchLe (n ℓ : ℕ) (k : Fin n) : Finset (Fin n → ℕ) :=
  (validShiftsLe n ℓ).filter fun jShift ↦ firstZeroIdx jShift = some k

theorem validShiftsBranchLe_def (n ℓ : ℕ) (k : Fin n) :
    validShiftsBranchLe n ℓ k =
      (validShiftsLe n ℓ).filter fun jShift ↦ firstZeroIdx jShift = some k := by rfl

theorem mem_validShiftsBranchLe_iff {n ℓ : ℕ} {k : Fin n} {jShift : Fin n → ℕ} :
    jShift ∈ validShiftsBranchLe n ℓ k ↔
      IsValidDiagShift jShift ∧ ∑ i, jShift i ≤ ℓ ∧ firstZeroIdx jShift = some k := by
  rw [validShiftsBranchLe_def, Finset.mem_filter, mem_validShiftsLe_iff, and_assoc]

/-- Partitioning any sum over `validShiftsLe n ℓ` into the `n` disjoint `firstZeroIdx` branches.
-/
theorem sum_validShiftsLe_eq_branch {β : Type*} [AddCommMonoid β] (n ℓ : ℕ)
    (f : (Fin n → ℕ) → β) :
    ∑ jShift ∈ validShiftsLe n ℓ, f jShift =
      ∑ k : Fin n, ∑ jShift ∈ validShiftsBranchLe n ℓ k, f jShift := by
  have hpart : validShiftsLe n ℓ = Finset.univ.biUnion (validShiftsBranchLe n ℓ) := by
    ext jShift
    rw [Finset.mem_biUnion]
    constructor
    · intro hj
      have hv := (mem_validShiftsLe_iff.mp hj).1
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (firstZeroIdx_isSome_iff.mpr hv)
      exact ⟨k, Finset.mem_univ k, mem_validShiftsBranchLe_iff.mpr
        ⟨hv, (mem_validShiftsLe_iff.mp hj).2, hk⟩⟩
    · rintro ⟨k, _, hk⟩
      have hmem := mem_validShiftsBranchLe_iff.mp hk
      exact mem_validShiftsLe_iff.mpr ⟨hmem.1, hmem.2.1⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (validShiftsBranchLe n ℓ) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro jShift hj₁ hj₂
    exact hne (Option.some.inj
      ((mem_validShiftsBranchLe_iff.mp hj₁).2.2.symm.trans
        (mem_validShiftsBranchLe_iff.mp hj₂).2.2))
  rw [hpart, Finset.sum_biUnion hdisj]

/-- Exact ungrouped decomposition of `multidimPartialSum s ℓ z` as a sum of shifted-diagonal
partial sums over `validShiftsLe n ℓ`. -/
theorem multidimPartialSum_eq_sum_validShiftsLe {n : ℕ} (hn : 1 ≤ n) (s : (Fin n → ℕ) → ℝ)
    (ℓ : ℕ) (z : Fin n → ℂ) :
    multidimPartialSum s ℓ z =
      ∑ jShift ∈ validShiftsLe n ℓ,
        shiftedDiagPartialSum jShift s ((ℓ - ∑ i, jShift i) / n) z := by
  let term : (Fin n → ℕ) → ℂ := fun α ↦
    (Nat.multinomial Finset.univ α : ℂ) * (s α : ℂ) / ∏ i : Fin n, z i ^ (α i + 1)
  have hdisj_deg : Set.PairwiseDisjoint (↑(Finset.range (ℓ + 1))) (multiIndicesOfDeg n) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h1 h2
    exact hne ((mem_multiIndicesOfDeg_iff.mp h1).symm.trans (mem_multiIndicesOfDeg_iff.mp h2))
  have hlhs : multidimPartialSum s ℓ z =
      - ∑ α ∈ (Finset.range (ℓ + 1)).biUnion (multiIndicesOfDeg n), term α := by
    rw [multidimPartialSum_def, Finset.sum_biUnion hdisj_deg]
  have hrhs : (∑ jShift ∈ validShiftsLe n ℓ,
        shiftedDiagPartialSum jShift s ((ℓ - ∑ i, jShift i) / n) z) =
      - ∑ x ∈ (validShiftsLe n ℓ).sigma (fun jShift ↦
          Finset.range ((ℓ - ∑ i, jShift i) / n + 1)),
        term (fun i ↦ x.1 i + x.2) := by
    simp_rw [shiftedDiagPartialSum_def, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_sigma']
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [term, shiftedDiagAssocSeq_def]
  rw [hlhs, hrhs]
  congr 1
  symm
  refine Finset.sum_bij (fun x _ i ↦ x.1 i + x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    rcases x with ⟨jShift, m⟩
    simp only [Finset.mem_sigma, mem_validShiftsLe_iff, Finset.mem_range] at hx
    have hdeg : ∑ i, (jShift i + m) = ∑ i, jShift i + n * m := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hm_le : n * m ≤ ℓ - ∑ i, jShift i := by
      rw [mul_comm, ← Nat.le_div_iff_mul_le hn]; omega
    rw [Finset.mem_biUnion]
    exact ⟨∑ i, (jShift i + m), Finset.mem_range.mpr (by omega),
      mem_multiIndicesOfDeg_iff.mpr rfl⟩
  · intro x₁ h₁ x₂ h₂ heq
    rcases x₁ with ⟨j₁, m₁⟩
    rcases x₂ with ⟨j₂, m₂⟩
    simp only [Finset.mem_sigma, mem_validShiftsLe_iff] at h₁ h₂
    dsimp only at heq
    have hm_eq : m₁ = m₂ := by
      rw [← diagMinCoord_shift_add hn h₁.1.1 m₁, ← diagMinCoord_shift_add hn h₂.1.1 m₂, heq]
    have hj_eq : j₁ = j₂ := by
      rw [← diagShiftPart_shift_add hn h₁.1.1 m₁, ← diagShiftPart_shift_add hn h₂.1.1 m₂, heq]
    cases hm_eq; cases hj_eq; rfl
  · intro α hα
    simp only [Finset.mem_biUnion, Finset.mem_range] at hα
    obtain ⟨r, hr, hαr⟩ := hα
    have hdeg := mem_multiIndicesOfDeg_iff.mp hαr
    let jShift := diagShiftPart hn α
    let m := diagMinCoord hn α
    have hj_valid := isValidDiagShift_diagShiftPart hn α
    have heq_α : (fun i ↦ jShift i + m) = α := funext (diagShiftPart_add_diagMinCoord hn α)
    have hsum_jm : ∑ i, jShift i + n * m = r := by
      have := sum_diagDecompEquiv hn ⟨jShift, hj_valid⟩ m
      simpa [diagDecompEquiv_apply, heq_α, hdeg] using this.symm
    have hm_le : m ≤ (ℓ - ∑ i, jShift i) / n := by
      rw [Nat.le_div_iff_mul_le hn, mul_comm]; omega
    refine ⟨⟨jShift, m⟩, ?_, heq_α⟩
    simp only [Finset.mem_sigma, mem_validShiftsLe_iff, Finset.mem_range]
    exact ⟨⟨hj_valid, by omega⟩, Nat.lt_succ_of_le hm_le⟩

/-- Exact `n`-branch decomposition of `multidimPartialSum s ℓ z` (`20pxprop5.2(1)`,
`20.th5.11(1)`). -/
theorem multidimPartialSum_eq_sum_shiftedDiagPartialSum {n : ℕ} (hn : 1 ≤ n)
    (s : (Fin n → ℕ) → ℝ) (ℓ : ℕ) (z : Fin n → ℂ) :
    multidimPartialSum s ℓ z =
      ∑ k : Fin n, ∑ jShift ∈ validShiftsBranchLe n ℓ k,
        shiftedDiagPartialSum jShift s ((ℓ - ∑ i, jShift i) / n) z :=
  (multidimPartialSum_eq_sum_validShiftsLe hn s ℓ z).trans
    (sum_validShiftsLe_eq_branch n ℓ fun jShift ↦
      shiftedDiagPartialSum jShift s ((ℓ - ∑ i, jShift i) / n) z)

private lemma exists_le_multiIndex_of_sum_le {n : ℕ} (β : Fin n → ℕ) {ℓ : ℕ}
    (hℓ : ℓ ≤ ∑ i, β i) :
    ∃ α : Fin n → ℕ, ∑ i, α i = ℓ ∧ ∀ i, α i ≤ β i := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hℓ
  clear hℓ
  induction d generalizing β with
  | zero => exact ⟨β, by omega, fun _ ↦ le_rfl⟩
  | succ d ih =>
    have hpos : 0 < ∑ i, β i := by omega
    have hex : ∃ i₀ : Fin n, 0 < β i₀ := by
      by_contra! h0
      have hsum0 : ∑ i, β i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h0 i)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let β' : Fin n → ℕ := Function.update β i₀ (β i₀ - 1)
    have hsum' : ∑ i, β' i = ℓ + d := by
      have hadd := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i₀)
      have hadd' := Finset.add_sum_erase Finset.univ β' (Finset.mem_univ i₀)
      have herase : ∑ i ∈ Finset.univ.erase i₀, β' i = ∑ i ∈ Finset.univ.erase i₀, β i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
      dsimp only [β'] at hadd' ⊢
      rw [Function.update_self, herase] at hadd'
      omega
    obtain ⟨α, hα_sum, hα_le⟩ := ih β' hsum'
    refine ⟨α, hα_sum, fun i ↦ (hα_le i).trans ?_⟩
    by_cases hi : i = i₀
    · subst hi; simp [β']
    · simp [β', hi]

/-- Whenever `ℓ ≤ ∑ i, β i`, `1 / ∏ i, z i ^ (β i + 1) =O multidimNormScale ℓ` along
`multidimNontangentialFilter n ε`. -/
theorem inv_prod_pow_isBigO_multidimNormScale {n ℓ : ℕ} {β : Fin n → ℕ}
    (hℓ : ℓ ≤ ∑ i, β i) (ε : ℝ) :
    (fun z : Fin n → ℂ ↦ 1 / ∏ i, z i ^ (β i + 1)) =O[multidimNontangentialFilter n ε]
      (multidimNormScale ℓ) := by
  obtain ⟨α, hα_sum, hα_le⟩ := exists_le_multiIndex_of_sum_le β hℓ
  have hw1 : ∀ᶠ z : Fin n → ℂ in multidimNontangentialFilter n ε, ∀ i : Fin n, 1 ≤ ‖z i‖ :=
    eventually_all.mpr fun i ↦
      (tendsto_norm_coord_multidimNontangentialFilter ε i).eventually (eventually_ge_atTop 1)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hw1] with z hz
  have hprod_le : ∏ i : Fin n, ‖z i‖ ^ (α i + 1) ≤ ∏ i : Fin n, ‖z i‖ ^ (β i + 1) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
      pow_le_pow_right₀ (hz i) (Nat.add_le_add_right (hα_le i) 1)
  have hα_pos : 0 < ∏ i : Fin n, ‖z i‖ ^ (α i + 1) :=
    Finset.prod_pos fun i _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (hz i)) _
  rw [one_mul, norm_div, norm_one, norm_prod, Real.norm_of_nonneg (multidimNormScale_nonneg ℓ z)]
  simp_rw [norm_pow]
  calc 1 / ∏ i : Fin n, ‖z i‖ ^ (β i + 1)
      ≤ 1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1) := one_div_le_one_div_of_le hα_pos hprod_le
    _ ≤ multidimNormScale ℓ z := by
      rw [multidimNormScale_def]
      exact Finset.single_le_sum (f := fun γ ↦ 1 / ∏ i : Fin n, ‖z i‖ ^ (γ i + 1))
        (fun _ _ ↦ by positivity) (mem_multiIndicesOfDeg_iff.mpr hα_sum)

/-- Whenever `ℓ < ∑ i, β i`, `1 / ∏ i, z i ^ (β i + 1) =o multidimNormScale ℓ` along
`multidimNontangentialFilter n ε`. -/
theorem inv_prod_pow_isLittleO_multidimNormScale {n ℓ : ℕ} {β : Fin n → ℕ}
    (hℓ : ℓ < ∑ i, β i) (ε : ℝ) :
    (fun z : Fin n → ℂ ↦ 1 / ∏ i, z i ^ (β i + 1)) =o[multidimNontangentialFilter n ε]
      (multidimNormScale ℓ) := by
  obtain ⟨α, hα_sum, hα_le⟩ := exists_le_multiIndex_of_sum_le β hℓ.le
  have hex : ∃ i₀ : Fin n, α i₀ < β i₀ := by
    by_contra! hge
    have heq : α = β := funext fun i ↦ le_antisymm (hα_le i) (hge i)
    have hsum_eq : ∑ i, α i = ∑ i, β i := congrArg (fun f : Fin n → ℕ ↦ ∑ i, f i) heq
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hw1 : ∀ᶠ z : Fin n → ℂ in multidimNontangentialFilter n ε, ∀ i : Fin n, 1 ≤ ‖z i‖ :=
    eventually_all.mpr fun i ↦
      (tendsto_norm_coord_multidimNontangentialFilter ε i).eventually (eventually_ge_atTop 1)
  rw [isLittleO_iff]
  intro c hc
  have hzi₀ := (tendsto_norm_coord_multidimNontangentialFilter ε i₀).eventually
    (eventually_ge_atTop c⁻¹)
  filter_upwards [hw1, hzi₀] with z hz hzc
  have hzi₀_pos : 0 < ‖z i₀‖ := lt_of_lt_of_le zero_lt_one (hz i₀)
  have hc_inv : ‖z i₀‖⁻¹ ≤ c := (inv_le_iff_one_le_mul₀ hzi₀_pos).mpr
    (by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ hc).mp hzc)
  have hprod_le : ‖z i₀‖ * ∏ i : Fin n, ‖z i‖ ^ (α i + 1) ≤
      ∏ i : Fin n, ‖z i‖ ^ (β i + 1) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ‖z i‖ ^ (α i + 1)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ ‖z i‖ ^ (β i + 1)) (Finset.mem_univ i₀),
      ← mul_assoc]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    · rw [← pow_succ']
      exact pow_le_pow_right₀ (hz i₀) (by omega)
    · exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
        pow_le_pow_right₀ (hz i) (Nat.add_le_add_right (hα_le i) 1)
  have hα_pos : 0 < ∏ i : Fin n, ‖z i‖ ^ (α i + 1) :=
    Finset.prod_pos fun i _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (hz i)) _
  have hscale : 1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1) ≤ multidimNormScale ℓ z := by
    rw [multidimNormScale_def]
    exact Finset.single_le_sum (f := fun γ ↦ 1 / ∏ i : Fin n, ‖z i‖ ^ (γ i + 1))
      (fun _ _ ↦ by positivity) (mem_multiIndicesOfDeg_iff.mpr hα_sum)
  rw [norm_div, norm_one, norm_prod, Real.norm_of_nonneg (multidimNormScale_nonneg ℓ z)]
  simp_rw [norm_pow]
  calc 1 / ∏ i : Fin n, ‖z i‖ ^ (β i + 1)
      ≤ 1 / (‖z i₀‖ * ∏ i : Fin n, ‖z i‖ ^ (α i + 1)) :=
        one_div_le_one_div_of_le (mul_pos hzi₀_pos hα_pos) hprod_le
    _ = ‖z i₀‖⁻¹ * (1 / ∏ i : Fin n, ‖z i‖ ^ (α i + 1)) := by rw [one_div, mul_inv, one_div]
    _ ≤ c * multidimNormScale ℓ z := mul_le_mul hc_inv hscale (by positivity) hc.le

/-- Shifted-diagonal remainder scale `=O` bound whenever `ℓ ≤ ∑ i, jShift i + n * m`. -/
theorem inv_prod_pow_shiftedDiag_isBigO_multidimNormScale {n ℓ m : ℕ} (jShift : Fin n → ℕ)
    (hℓ : ℓ ≤ ∑ i, jShift i + n * m) (ε : ℝ) :
    (fun z : Fin n → ℂ ↦ 1 / ∏ i, z i ^ (jShift i + m + 1)) =O[multidimNontangentialFilter n ε]
      (multidimNormScale ℓ) := by
  refine inv_prod_pow_isBigO_multidimNormScale (β := fun i ↦ jShift i + m) ?_ ε
  simpa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using hℓ

/-- Shifted-diagonal remainder scale `=o` bound whenever `ℓ < ∑ i, jShift i + n * m`. -/
theorem inv_prod_pow_shiftedDiag_isLittleO_multidimNormScale {n ℓ m : ℕ} (jShift : Fin n → ℕ)
    (hℓ : ℓ < ∑ i, jShift i + n * m) (ε : ℝ) :
    (fun z : Fin n → ℂ ↦ 1 / ∏ i, z i ^ (jShift i + m + 1)) =o[multidimNontangentialFilter n ε]
      (multidimNormScale ℓ) := by
  refine inv_prod_pow_isLittleO_multidimNormScale (β := fun i ↦ jShift i + m) ?_ ε
  simpa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using hℓ

/-- Excess terms of `shiftedDiagPartialSum jShift s m` beyond `(ℓ - ∑ i, jShift i) / n` are
`o(multidimNormScale ℓ)` along `multidimNontangentialFilter n ε`. -/
theorem shiftedDiagPartialSum_diff_isLittleO_multidimNormScale {n ℓ m : ℕ} (hn : 1 ≤ n)
    (jShift : Fin n → ℕ) (s : (Fin n → ℕ) → ℝ) (hm : (ℓ - ∑ i, jShift i) / n ≤ m) (ε : ℝ) :
    (fun z ↦ shiftedDiagPartialSum jShift s m z -
        shiftedDiagPartialSum jShift s ((ℓ - ∑ i, jShift i) / n) z) =o[
      multidimNontangentialFilter n ε] (multidimNormScale ℓ) := by
  set q : ℕ := (ℓ - ∑ i, jShift i) / n
  have hsplit : ∀ z : Fin n → ℂ,
      shiftedDiagPartialSum jShift s m z - shiftedDiagPartialSum jShift s q z =
        ∑ r ∈ Finset.Ico (q + 1) (m + 1),
          -((shiftedDiagAssocSeq jShift s r : ℂ) * (1 / ∏ i : Fin n, z i ^ (jShift i + r + 1))) :=
    fun z ↦ by
      rw [shiftedDiagPartialSum_def, shiftedDiagPartialSum_def,
        ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hm 1), Finset.sum_neg_distrib]
      simp_rw [mul_one_div]; ring
  simp_rw [hsplit]
  refine IsLittleO.fun_sum fun r hr ↦ ?_
  have hr_gt : q + 1 ≤ r := (Finset.mem_Ico.mp hr).1
  have hlt_rem : ℓ - ∑ i, jShift i < n * r :=
    (Nat.lt_mul_div_succ (ℓ - ∑ i, jShift i) hn).trans_le (Nat.mul_le_mul_left n hr_gt)
  have hlt : ℓ < ∑ i, jShift i + n * r := by omega
  exact ((inv_prod_pow_shiftedDiag_isLittleO_multidimNormScale jShift hlt ε).const_mul_left
    _).neg_left

/-- **Repaired general asymptotic decomposition theorem (`20pxprop5.2(1)`, `20.th5.11(1)`)**:
if every branch summand `F_d jShift` (`jShift ∈ validShiftsLe n ℓ`) solves
`SolvesShiftedDiagTruncatedMP jShift s (m jShift)` with `ℓ ≤ ∑ i, jShift i + n * m jShift`,
and `F` equals the `n`-branch sum of `F_d` up to `o(multidimNormScale ℓ)`, then
`SolvesMultidimTruncatedMP s ℓ F`. -/
theorem solvesMultidimTruncatedMP_of_diagonal_decomposition {n ℓ : ℕ} (hn : 1 ≤ n)
    {s : (Fin n → ℕ) → ℝ} (F_d : (Fin n → ℕ) → (Fin n → ℂ) → ℂ) (m : (Fin n → ℕ) → ℕ)
    {F : (Fin n → ℂ) → ℂ}
    (hdiag : ∀ jShift ∈ validShiftsLe n ℓ,
      ℓ ≤ ∑ i, jShift i + n * m jShift ∧
        SolvesShiftedDiagTruncatedMP jShift s (m jShift) (F_d jShift))
    (htail : ∀ ε ∈ Ioo 0 (Real.pi / 2),
      (fun z ↦ F z - ∑ k : Fin n, ∑ jShift ∈ validShiftsBranchLe n ℓ k, F_d jShift z)
        =o[multidimNontangentialFilter n ε] (multidimNormScale ℓ)) :
    SolvesMultidimTruncatedMP s ℓ F := by
  rw [solvesMultidimTruncatedMP_iff]
  intro ε hε
  have hident : ∀ z : Fin n → ℂ,
      F z - multidimPartialSum s ℓ z =
        (F z - ∑ k : Fin n, ∑ jShift ∈ validShiftsBranchLe n ℓ k, F_d jShift z) +
          ∑ k : Fin n, ∑ jShift ∈ validShiftsBranchLe n ℓ k,
            ((F_d jShift z - shiftedDiagPartialSum jShift s (m jShift) z) +
              (shiftedDiagPartialSum jShift s (m jShift) z -
                shiftedDiagPartialSum jShift s ((ℓ - ∑ i, jShift i) / n) z)) := fun z ↦ by
    rw [multidimPartialSum_eq_sum_shiftedDiagPartialSum hn s ℓ z]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  simp_rw [hident]
  refine (htail ε hε).add (IsLittleO.fun_sum fun k _ ↦ IsLittleO.fun_sum fun jShift hj ↦ ?_)
  have hj_le : jShift ∈ validShiftsLe n ℓ := by
    rw [validShiftsBranchLe_def, Finset.mem_filter] at hj; exact hj.1
  obtain ⟨hdeg, hsol⟩ := hdiag jShift hj_le
  have h1 : (fun z ↦ F_d jShift z - shiftedDiagPartialSum jShift s (m jShift) z) =o[
      multidimNontangentialFilter n ε] (multidimNormScale ℓ) :=
    (solvesShiftedDiagTruncatedMP_iff.mp hsol ε hε).trans_isBigO
      (inv_prod_pow_shiftedDiag_isBigO_multidimNormScale jShift hdeg ε)
  have hm_ge : (ℓ - ∑ i, jShift i) / n ≤ m jShift := Nat.div_le_of_le_mul (by omega)
  exact h1.add (shiftedDiagPartialSum_diff_isLittleO_multidimNormScale hn jShift s hm_ge ε)

/-- Full-problem branch-sum decomposition theorem (`20pxprop5.2(1)`, `20.th5.11(1)`): if every
valid diagonal shift `jShift` solves `SolvesShiftedDiagFullMP jShift s (F_d jShift)` and the
branch tails at degree `ℓ` are `o(multidimNormScale ℓ)` for every `ℓ`, then
`SolvesMultidimFullMP s F`. -/
theorem solvesMultidimFullMP_of_diagonal_branch_sums {n : ℕ} (hn : 1 ≤ n)
    (s : (Fin n → ℕ) → ℝ) (F_d : (Fin n → ℕ) → (Fin n → ℂ) → ℂ) (F : (Fin n → ℂ) → ℂ)
    (hdiag : ∀ jShift : Fin n → ℕ, IsValidDiagShift jShift →
      SolvesShiftedDiagFullMP jShift s (F_d jShift))
    (htail : ∀ ℓ : ℕ, ∀ ε ∈ Ioo 0 (Real.pi / 2),
      (fun z ↦ F z - ∑ k : Fin n, ∑ jShift ∈ validShiftsBranchLe n ℓ k, F_d jShift z)
        =o[multidimNontangentialFilter n ε] (multidimNormScale ℓ)) :
    SolvesMultidimFullMP s F := by
  rw [solvesMultidimFullMP_iff]
  intro ℓ
  refine solvesMultidimTruncatedMP_of_diagonal_decomposition hn F_d (fun _ ↦ ℓ) (fun jShift hj ↦ ?_)
    (htail ℓ)
  have hvalid := (mem_validShiftsLe_iff.mp hj).1
  have hℓn : ℓ ≤ ∑ i, jShift i + n * ℓ :=
    le_add_of_nonneg_of_le (Nat.zero_le _) (Nat.le_mul_of_pos_left ℓ hn)
  exact ⟨hℓn, solvesShiftedDiagFullMP_iff.mp (hdiag jShift hvalid) ℓ⟩

/-- Finite-diagonal-support full-problem decomposition (`20pxprop5.2(1)`, `20.th5.11(1)`): when
`s` vanishes off finitely many valid shifts `J`, the exact `n`-branch sum of any solutions
`F_d jShift` (`jShift ∈ J`) of `SolvesShiftedDiagFullMP jShift s` solves `SolvesMultidimFullMP s`.
-/
theorem solvesMultidimFullMP_of_finite_diagonal_support {n : ℕ} (hn : 1 ≤ n)
    {s : (Fin n → ℕ) → ℝ} (J : Finset (Fin n → ℕ))
    (hJ_valid : ∀ jShift ∈ J, IsValidDiagShift jShift)
    (hsupp : ∀ α : Fin n → ℕ, diagShiftPart hn α ∉ J → s α = 0)
    (F_d : (Fin n → ℕ) → (Fin n → ℂ) → ℂ)
    (hF_d : ∀ jShift ∈ J, SolvesShiftedDiagFullMP jShift s (F_d jShift)) :
    SolvesMultidimFullMP s (fun z ↦
      ∑ k : Fin n, ∑ jShift ∈ J.filter (fun j ↦ firstZeroIdx j = some k), F_d jShift z) := by
  classical
  let F : (Fin n → ℂ) → ℂ := fun z ↦
    ∑ k : Fin n, ∑ jShift ∈ J.filter (fun j ↦ firstZeroIdx j = some k), F_d jShift z
  let F_d' : (Fin n → ℕ) → (Fin n → ℂ) → ℂ := fun jShift z ↦
    if jShift ∈ J then F_d jShift z else 0
  have hbranch_J : ∀ z : Fin n → ℂ, F z = ∑ jShift ∈ J, F_d jShift z := fun z ↦ by
    have hpart : J =
        Finset.univ.biUnion (fun k : Fin n ↦ J.filter (fun j ↦ firstZeroIdx j = some k)) := by
      ext j
      rw [Finset.mem_biUnion]
      constructor
      · intro hj
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (firstZeroIdx_isSome_iff.mpr (hJ_valid j hj))
        exact ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hj, hk⟩⟩
      · rintro ⟨_, _, hj⟩; exact (Finset.mem_filter.mp hj).1
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
        (fun k : Fin n ↦ J.filter (fun j ↦ firstZeroIdx j = some k)) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact hne (Option.some.inj
        ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    dsimp only [F]
    conv_rhs => rw [hpart, Finset.sum_biUnion hdisj]
  refine solvesMultidimFullMP_of_diagonal_branch_sums hn s F_d' F ?_ ?_
  · intro jShift hj
    by_cases hjJ : jShift ∈ J
    · simpa [F_d', hjJ] using hF_d jShift hjJ
    · rw [solvesShiftedDiagFullMP_iff]
      intro ℓ
      have hzero_seq : ∀ m : ℕ, shiftedDiagAssocSeq jShift s m = 0 := fun m ↦ by
        rw [shiftedDiagAssocSeq_def]
        have hs0 : s (fun k ↦ jShift k + m) = 0 :=
          hsupp _ (by rwa [diagShiftPart_shift_add hn hj m])
        simp [hs0]
      have hzero_ps : ∀ z : Fin n → ℂ, shiftedDiagPartialSum jShift s ℓ z = 0 := fun z ↦ by
        simp [shiftedDiagPartialSum_def, hzero_seq]
      rw [solvesShiftedDiagTruncatedMP_iff]
      intro ε _
      simp [F_d', hjJ, hzero_ps]
  · intro ℓ ε _
    have hdiff : ∀ z : Fin n → ℂ,
        F z - ∑ k : Fin n, ∑ jShift ∈ validShiftsBranchLe n ℓ k, F_d' jShift z =
          ∑ jShift ∈ J \ validShiftsLe n ℓ, F_d jShift z := fun z ↦ by
      rw [hbranch_J z, ← sum_validShiftsLe_eq_branch]
      have hsub : ∑ jShift ∈ validShiftsLe n ℓ, F_d' jShift z =
          ∑ jShift ∈ J.filter (· ∈ validShiftsLe n ℓ), F_d jShift z := by
        dsimp only [F_d']
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
      have hsplit : ∑ jShift ∈ J.filter (· ∈ validShiftsLe n ℓ), F_d jShift z +
          ∑ jShift ∈ J \ validShiftsLe n ℓ, F_d jShift z = ∑ jShift ∈ J, F_d jShift z := by
        rw [show J \ validShiftsLe n ℓ = J.filter (· ∉ validShiftsLe n ℓ) by
          ext j; rw [Finset.mem_sdiff, Finset.mem_filter]]
        exact Finset.sum_filter_add_sum_filter_not J (· ∈ validShiftsLe n ℓ) _
      rw [hsub, ← hsplit, add_sub_cancel_left]
    simp_rw [hdiff]
    refine IsLittleO.fun_sum fun jShift hj ↦ ?_
    rw [Finset.mem_sdiff] at hj
    have hgt : ℓ < ∑ i, jShift i := by
      by_contra! hle
      exact hj.2 (mem_validShiftsLe_iff.mpr ⟨hJ_valid jShift hj.1, hle⟩)
    have h0 := solvesShiftedDiagTruncatedMP_iff.mp
      (solvesShiftedDiagFullMP_iff.mp (hF_d jShift hj.1) 0) ε ‹_›
    have hF_O : F_d jShift =O[multidimNontangentialFilter n ε]
        (fun z ↦ 1 / ∏ i, z i ^ (jShift i + 1)) := by
      have hps0 : (fun z ↦ shiftedDiagPartialSum jShift s 0 z) =O[multidimNontangentialFilter n ε]
          (fun z ↦ 1 / ∏ i, z i ^ (jShift i + 1)) := by
        have hrew : (fun z ↦ shiftedDiagPartialSum jShift s 0 z) =
            fun z ↦ -((shiftedDiagAssocSeq jShift s 0 : ℂ)) *
              (1 / ∏ i, z i ^ (jShift i + 1)) := by
          ext z; simp [shiftedDiagPartialSum_def, div_eq_mul_inv]
        rw [hrew]
        exact (isBigO_refl _ _).const_mul_left _
      exact (h0.isBigO.add hps0).congr_left fun z ↦ by simp
    exact hF_O.trans_isLittleO (inv_prod_pow_isLittleO_multidimNormScale hgt ε)

/-- J-fraction branch-sum criterion (`20pxprop5.2(1)` + `20.th4.2`): if each branch summand
`F_d jShift` (`jShift ∈ validShiftsLe n ℓ`) satisfies the truncated J-fraction representation of
`shiftedDiag_jFraction_representation_iff` up to
`ℓ ≤ ∑ i, jShift i + n * (2 * nIdx jShift (N jShift) - 1)` and `F` matches the `n`-branch sum
up to `o(multidimNormScale ℓ)`, then `SolvesMultidimTruncatedMP s ℓ F`. -/
theorem solvesMultidimTruncatedMP_of_diagonal_jFraction_branch_sums {n ℓ : ℕ} (hn : 1 ≤ n)
    {s : (Fin n → ℕ) → ℝ} (N : (Fin n → ℕ) → ℕ) (nIdx : (Fin n → ℕ) → ℕ → ℕ)
    (F_d : (Fin n → ℕ) → (Fin n → ℂ) → ℂ) {F : (Fin n → ℂ) → ℂ}
    (hdiag : ∀ jShift ∈ validShiftsLe n ℓ,
      1 ≤ N jShift ∧ nIdx jShift 0 = 0 ∧
        (∀ j < N jShift, nIdx jShift j < nIdx jShift (j + 1)) ∧
        (∀ j < N jShift, IsNormalIndex (shiftedDiagAssocSeq jShift s) (nIdx jShift (j + 1))) ∧
        (∀ j < N jShift, ∀ k, nIdx jShift j < k → k < nIdx jShift (j + 1) →
          ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k) ∧
        ℓ ≤ ∑ i, jShift i + n * (2 * nIdx jShift (N jShift) - 1) ∧
        (∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → ℂ,
          τ =o[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) ∧
            ∀ᶠ z in multidimNontangentialFilter n ε, (F_d jShift z : OnePoint ℂ) =
              mobiusAct (shiftedDiagPreMatrixA jShift z)
                (jFraction (jAtomAOf (fun j ↦ nIdx jShift (j + 1) - nIdx jShift j)
                    (shiftedDiagAssocSeq jShift s))
                  (jAtomBOf (fun j ↦ nIdx jShift (j + 1) - nIdx jShift j)
                    (shiftedDiagAssocSeq jShift s))
                  (N jShift) (∏ i, z i) (τ z : OnePoint ℂ))))
    (htail : ∀ ε ∈ Ioo 0 (Real.pi / 2),
      (fun z ↦ F z - ∑ k : Fin n, ∑ jShift ∈ validShiftsBranchLe n ℓ k, F_d jShift z)
        =o[multidimNontangentialFilter n ε] (multidimNormScale ℓ)) :
    SolvesMultidimTruncatedMP s ℓ F :=
  solvesMultidimTruncatedMP_of_diagonal_decomposition hn F_d
    (fun jShift ↦ 2 * nIdx jShift (N jShift) - 1)
    (fun jShift hj ↦ by
      obtain ⟨hN, hn0, hmono, hnorm, hgap, hdeg, hrep⟩ := hdiag jShift hj
      exact ⟨hdeg, (shiftedDiag_jFraction_representation_iff hn hN jShift s (nIdx jShift)
        hn0 hmono hnorm hgap (F_d jShift)).mpr hrep⟩)
    htail

/-- Even S-fraction branch-sum criterion (`20.th5.11(1)` + `20.th4.4`). -/
theorem solvesMultidimTruncatedMP_of_diagonal_evenSFraction_branch_sums {n ℓ : ℕ} (hn : 1 ≤ n)
    {s : (Fin n → ℕ) → ℝ} (N : (Fin n → ℕ) → ℕ) (νIdx μIdx : (Fin n → ℕ) → ℕ → ℕ)
    (F_d : (Fin n → ℕ) → (Fin n → ℂ) → ℂ) {F : (Fin n → ℂ) → ℂ}
    (hdiag : ∀ jShift ∈ validShiftsLe n ℓ,
      1 ≤ N jShift ∧ μIdx jShift 0 = 0 ∧
        (∀ j < N jShift, μIdx jShift j < νIdx jShift (j + 1)) ∧
        (∀ j < N jShift, IsNormalIndex (shiftedDiagAssocSeq jShift s) (νIdx jShift (j + 1))) ∧
        (∀ j < N jShift, ∀ k, μIdx jShift j < k → k < νIdx jShift (j + 1) →
          ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k) ∧
        (∀ j < N jShift, νIdx jShift (j + 1) ≤ μIdx jShift (j + 1)) ∧
        (∀ j < N jShift, IsMuIndex (shiftedDiagAssocSeq jShift s) (μIdx jShift (j + 1))) ∧
        (∀ j < N jShift, ∀ k, νIdx jShift (j + 1) ≤ k → k < μIdx jShift (j + 1) →
          ¬ IsMuIndex (shiftedDiagAssocSeq jShift s) k) ∧
        ℓ ≤ ∑ i, jShift i + n * (2 * μIdx jShift (N jShift) - 1) ∧
        (∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → ℂ,
          τ =o[multidimNontangentialFilter n ε] (fun _ ↦ (1 : ℂ)) ∧
            ∀ᶠ z in multidimNontangentialFilter n ε, (F_d jShift z : OnePoint ℂ) =
              mobiusAct (shiftedDiagPreMatrixA jShift z)
                (evenSFraction
                  (sFracAtomMOf (fun j ↦ νIdx jShift (j + 1) - μIdx jShift j)
                    (fun j ↦ μIdx jShift (j + 1) - νIdx jShift (j + 1))
                    (shiftedDiagAssocSeq jShift s))
                  (sFracAtomLOf (fun j ↦ νIdx jShift (j + 1) - μIdx jShift j)
                    (fun j ↦ μIdx jShift (j + 1) - νIdx jShift (j + 1))
                    (shiftedDiagAssocSeq jShift s))
                  (N jShift) (∏ i, z i) (τ z : OnePoint ℂ))))
    (htail : ∀ ε ∈ Ioo 0 (Real.pi / 2),
      (fun z ↦ F z - ∑ k : Fin n, ∑ jShift ∈ validShiftsBranchLe n ℓ k, F_d jShift z)
        =o[multidimNontangentialFilter n ε] (multidimNormScale ℓ)) :
    SolvesMultidimTruncatedMP s ℓ F :=
  solvesMultidimTruncatedMP_of_diagonal_decomposition hn F_d
    (fun jShift ↦ 2 * μIdx jShift (N jShift) - 1)
    (fun jShift hj ↦ by
      obtain ⟨hN, hμ0, hord, hnu, hnuMin, hνμ, hmu, hmuMin, hdeg, hrep⟩ := hdiag jShift hj
      exact ⟨hdeg, (shiftedDiag_evenSFraction_representation_iff hn hN jShift s (νIdx jShift)
        (μIdx jShift) hμ0 hord hnu hnuMin hνμ hmu hmuMin (F_d jShift)).mpr hrep⟩)
    htail

/-- Odd S-fraction branch-sum criterion (`20.th5.11(1)` + `20.th4.3`). -/
theorem solvesMultidimTruncatedMP_of_diagonal_oddSFraction_branch_sums {n ℓ : ℕ} (hn : 1 ≤ n)
    {s : (Fin n → ℕ) → ℝ} (N : (Fin n → ℕ) → ℕ) (νIdx μIdx : (Fin n → ℕ) → ℕ → ℕ)
    (F_d : (Fin n → ℕ) → (Fin n → ℂ) → ℂ) {F : (Fin n → ℂ) → ℂ}
    (hdiag : ∀ jShift ∈ validShiftsLe n ℓ,
      1 ≤ N jShift ∧ μIdx jShift 0 = 0 ∧
        (∀ j < N jShift, μIdx jShift j < νIdx jShift (j + 1)) ∧
        (∀ j < N jShift, IsNormalIndex (shiftedDiagAssocSeq jShift s) (νIdx jShift (j + 1))) ∧
        (∀ j < N jShift, ∀ k, μIdx jShift j < k → k < νIdx jShift (j + 1) →
          ¬ IsNormalIndex (shiftedDiagAssocSeq jShift s) k) ∧
        (∀ j < N jShift - 1, νIdx jShift (j + 1) ≤ μIdx jShift (j + 1)) ∧
        (∀ j < N jShift - 1, IsMuIndex (shiftedDiagAssocSeq jShift s) (μIdx jShift (j + 1))) ∧
        (∀ j < N jShift - 1, ∀ k, νIdx jShift (j + 1) ≤ k → k < μIdx jShift (j + 1) →
          ¬ IsMuIndex (shiftedDiagAssocSeq jShift s) k) ∧
        ℓ ≤ ∑ i, jShift i + n * (2 * νIdx jShift (N jShift) - 2) ∧
        (∀ ε ∈ Ioo 0 (Real.pi / 2), ∃ τ : (Fin n → ℂ) → OnePoint ℂ,
          HasInvLittleO (multidimNontangentialFilter n ε) (fun z ↦ ∏ i, z i) τ ∧
            ∀ᶠ z in multidimNontangentialFilter n ε, (F_d jShift z : OnePoint ℂ) =
              mobiusAct (shiftedDiagPreMatrixA jShift z)
                (oddSFraction
                  (sFracAtomMOf (fun j ↦ νIdx jShift (j + 1) - μIdx jShift j)
                    (fun j ↦ μIdx jShift (j + 1) - νIdx jShift (j + 1))
                    (shiftedDiagAssocSeq jShift s))
                  (sFracAtomLOf (fun j ↦ νIdx jShift (j + 1) - μIdx jShift j)
                    (fun j ↦ μIdx jShift (j + 1) - νIdx jShift (j + 1))
                    (shiftedDiagAssocSeq jShift s))
                  (N jShift) (∏ i, z i) (τ z))))
    (htail : ∀ ε ∈ Ioo 0 (Real.pi / 2),
      (fun z ↦ F z - ∑ k : Fin n, ∑ jShift ∈ validShiftsBranchLe n ℓ k, F_d jShift z)
        =o[multidimNontangentialFilter n ε] (multidimNormScale ℓ)) :
    SolvesMultidimTruncatedMP s ℓ F :=
  solvesMultidimTruncatedMP_of_diagonal_decomposition hn F_d
    (fun jShift ↦ 2 * νIdx jShift (N jShift) - 2)
    (fun jShift hj ↦ by
      obtain ⟨hN, hμ0, hord, hnu, hnuMin, hνμ, hmu, hmuMin, hdeg, hrep⟩ := hdiag jShift hj
      exact ⟨hdeg, (shiftedDiag_oddSFraction_representation_iff hn hN jShift s (νIdx jShift)
        (μIdx jShift) hμ0 hord hnu hnuMin hνμ hmu hmuMin (F_d jShift)).mpr hrep⟩)
    htail

end PartialSumDecomposition

/-! ### Section 3: Measure Stieltjes Transform, Axis Marginals & Non-Vacuity Witness -/

section MeasureAndWitness

/-- For `1 ≤ n`, any finite Borel measure `μ` on `Fin n → ℝ≥0` realizing full multidimensional
moments `s` has `stieltjesTransformMultidim μ` solving `SolvesMultidimFullMP s`. -/
theorem solvesMultidimFullMP_stieltjesTransformMultidim {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (Fin n → ℝ≥0)} [IsFiniteMeasure μ] {s : (Fin n → ℕ) → ℝ}
    (hmom : HasFullMultidimMoments μ s) :
    SolvesMultidimFullMP s (stieltjesTransformMultidim μ) :=
  solvesMultidimFullMP_iff.mpr fun ℓ ↦
    solvesMultidimTruncatedMP_stieltjesTransformMultidim hn
      (hasFullMultidimMoments_iff_forall_hasMultidimMomentsUpTo.mp hmom ℓ)

/-- Axis-marginal consistency: for any coordinate `k : Fin n`, pushing forward a measure `μ` with
full multidimensional moments `s` onto coordinate `k` realizes the 1D axis moments
`m ↦ s (Function.update 0 k m)`. -/
theorem hasFullMoments1D_axis_marginal {n : ℕ} (k : Fin n) {μ : Measure (Fin n → ℝ≥0)}
    {s : (Fin n → ℕ) → ℝ} (hmom : HasFullMultidimMoments μ s) :
    HasFullMoments1D (μ.map (fun t : Fin n → ℝ≥0 ↦ t k)) (fun m ↦ s (Function.update 0 k m)) := by
  rw [hasFullMoments1D_iff]
  rw [hasFullMultidimMoments_iff] at hmom
  have hmeas : Measurable (fun t : Fin n → ℝ≥0 ↦ t k) := (continuous_apply k).measurable
  intro m
  have hm_cont : Continuous (fun u : ℝ≥0 ↦ (u : ℝ) ^ m) := by fun_prop
  have hcomp : (fun t : Fin n → ℝ≥0 ↦ (t k : ℝ) ^ m) =
      fun t : Fin n → ℝ≥0 ↦ ∏ i : Fin n, (t i : ℝ) ^ (Function.update (0 : Fin n → ℕ) k m i) := by
    ext t
    symm
    refine (Finset.prod_eq_single k (fun i _ hi ↦ by simp [Function.update_of_ne hi])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
    simp
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hm_cont.aestronglyMeasurable hmeas.aemeasurable]
    change Integrable (fun t : Fin n → ℝ≥0 ↦ (t k : ℝ) ^ m) μ
    rw [hcomp]
    exact (hmom (Function.update 0 k m)).1
  · rw [integral_map hmeas.aemeasurable hm_cont.aestronglyMeasurable]
    change ∫ t : Fin n → ℝ≥0, (t k : ℝ) ^ m ∂μ = s (Function.update 0 k m)
    rw [hcomp]
    exact (hmom (Function.update 0 k m)).2

/-- For `n = 1 ∨ n = 2`, if `s` vanishes off finitely many valid shifts `J` and each `jShift ∈ J`
admits a 1D representing measure `σ jShift` (`HasFullMoments1D`), the exact `n`-branch sum of
shifted-diagonal Stieltjes transforms `(∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D (σ jShift)`
solves `SolvesMultidimFullMP s`. -/
theorem solvesMultidimFullMP_of_finite_diagonal_support_stieltjesTransform1D {n : ℕ}
    (hn : n = 1 ∨ n = 2) {s : (Fin n → ℕ) → ℝ} (J : Finset (Fin n → ℕ))
    (hJ_valid : ∀ jShift ∈ J, IsValidDiagShift jShift)
    (hsupp : ∀ α : Fin n → ℕ,
      diagShiftPart (by rcases hn with rfl | rfl <;> omega : 1 ≤ n) α ∉ J → s α = 0)
    (σ : (Fin n → ℕ) → Measure ℝ≥0)
    (hσ : ∀ jShift ∈ J, HasFullMoments1D (σ jShift) (shiftedDiagAssocSeq jShift s)) :
    SolvesMultidimFullMP s (fun z ↦
      ∑ k : Fin n, ∑ jShift ∈ J.filter (fun j ↦ firstZeroIdx j = some k),
        (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D (σ jShift) (∏ i, z i)) := by
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> omega
  exact solvesMultidimFullMP_of_finite_diagonal_support hn1 J hJ_valid hsupp
    (fun jShift z ↦ (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D (σ jShift) (∏ i, z i))
    fun jShift hj ↦ (solvesShiftedDiagFullMP_inv_prod_pow_mul_stieltjesTransform1D hn jShift
      (hσ jShift hj)).1

/-- Two-dimensional multi-diagonal moment sequence combining the valid shifts `0` (branch `k = 0`)
and `![1, 0]` (branch `k = 1`) via `shiftedDiagTwoPowSqSeq`. -/
def twoDiagTwoPowSqSeq (α : Fin 2 → ℕ) : ℝ :=
  shiftedDiagTwoPowSqSeq 0 α + shiftedDiagTwoPowSqSeq ![1, 0] α

theorem twoDiagTwoPowSqSeq_def (α : Fin 2 → ℕ) :
    twoDiagTwoPowSqSeq α =
      shiftedDiagTwoPowSqSeq 0 α + shiftedDiagTwoPowSqSeq ![1, 0] α := by rfl

@[simp, grind =]
theorem twoDiagTwoPowSqSeq_apply (α : Fin 2 → ℕ) :
    twoDiagTwoPowSqSeq α =
      shiftedDiagTwoPowSqSeq 0 α + shiftedDiagTwoPowSqSeq ![1, 0] α := by rfl

/-- **Genuine multi-diagonal non-vacuity witness** (`n = 2`, `J = {0, ![1, 0]}`):
`twoDiagTwoPowSqSeq` is supported on the two distinct valid shifts `0` (`firstZeroIdx = some 0`)
and `![1, 0]` (`firstZeroIdx = some 1`); both branches have `IsPosDefStieltjesSeq` and
indeterminate associated 1D sequences `k ↦ 2 ^ (k ^ 2)`; and the two-branch Stieltjes-transform
sum solves `SolvesMultidimFullMP twoDiagTwoPowSqSeq`. -/
theorem twoDiagTwoPowSqSeq_witness :
    let J : Finset (Fin 2 → ℕ) := {0, ![1, 0]}
    (∀ jShift ∈ J, IsValidDiagShift jShift) ∧
      firstZeroIdx (0 : Fin 2 → ℕ) = some 0 ∧
      firstZeroIdx (![1, 0] : Fin 2 → ℕ) = some 1 ∧
      (∀ α : Fin 2 → ℕ, diagShiftPart (by omega : 1 ≤ 2) α ∉ J → twoDiagTwoPowSqSeq α = 0) ∧
      (∀ jShift ∈ J,
        shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq = (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) ∧
        IsPosDefStieltjesSeq (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) ∧
        (∃ μ₁ μ₂ : Measure ℝ≥0, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
          HasFullMoments1D μ₁ (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) ∧
          HasFullMoments1D μ₂ (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) ∧ μ₁ ≠ μ₂) ∧
        Summable (fun r ↦ posDefAtomM (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) (r + 1)) ∧
        Summable (fun r ↦ posDefAtomL (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) (r + 1))) ∧
      ∃ F_d : (Fin 2 → ℕ) → (Fin 2 → ℂ) → ℂ,
        (∀ jShift ∈ J, SolvesShiftedDiagFullMP jShift twoDiagTwoPowSqSeq (F_d jShift)) ∧
        SolvesMultidimFullMP twoDiagTwoPowSqSeq (fun z ↦
          ∑ k : Fin 2, ∑ jShift ∈ J.filter (fun j ↦ firstZeroIdx j = some k), F_d jShift z) := by
  intro J
  have hvalid0 : IsValidDiagShift (0 : Fin 2 → ℕ) := isValidDiagShift_zero (by omega)
  have hvalid1 : IsValidDiagShift (![1, 0] : Fin 2 → ℕ) := isValidDiagShift_iff.mpr ⟨1, rfl⟩
  have hJ_valid : ∀ jShift ∈ J, IsValidDiagShift jShift := fun jShift hj ↦ by
    rcases Finset.mem_insert.mp hj with rfl | hj1
    · exact hvalid0
    · rw [Finset.mem_singleton] at hj1; subst hj1; exact hvalid1
  have hf0 : firstZeroIdx (0 : Fin 2 → ℕ) = some 0 :=
    firstZeroIdx_eq_some_iff.mpr ⟨fun i hi ↦ absurd hi (Fin.not_lt_zero i), rfl⟩
  have hf1 : firstZeroIdx (![1, 0] : Fin 2 → ℕ) = some 1 :=
    firstZeroIdx_eq_some_iff.mpr ⟨fun i hi ↦ by
      fin_cases i
      · decide
      · exact absurd hi (by decide), rfl⟩
  have hsupp : ∀ α : Fin 2 → ℕ,
      diagShiftPart (by omega : 1 ≤ 2) α ∉ J → twoDiagTwoPowSqSeq α = 0 := by
    intro α hnot
    have h0 : shiftedDiagTwoPowSqSeq 0 α = 0 := by
      refine isShiftedDiagonalSeq_iff.mp (isShiftedDiagonalSeq_shiftedDiagTwoPowSqSeq 0) α ?_
      rintro ⟨m, hm⟩
      have heq : α = fun i ↦ (0 : Fin 2 → ℕ) i + m := funext hm
      exact hnot (by
        rw [heq, diagShiftPart_shift_add (by omega) hvalid0 m]; exact Finset.mem_insert_self _ _)
    have h1 : shiftedDiagTwoPowSqSeq ![1, 0] α = 0 := by
      refine isShiftedDiagonalSeq_iff.mp (isShiftedDiagonalSeq_shiftedDiagTwoPowSqSeq ![1, 0]) α ?_
      rintro ⟨m, hm⟩
      have heq : α = fun i ↦ (![1, 0] : Fin 2 → ℕ) i + m := funext hm
      exact hnot (by
        rw [heq, diagShiftPart_shift_add (by omega) hvalid1 m]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [twoDiagTwoPowSqSeq_apply, h0, h1, add_zero]
  have hassoc : ∀ jShift ∈ J,
      shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq = (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) := by
    intro jShift hj
    rcases Finset.mem_insert.mp hj with rfl | hj1
    · ext k
      have hz1 : shiftedDiagTwoPowSqSeq ![1, 0] (fun i : Fin 2 ↦ (0 : Fin 2 → ℕ) i + k) = 0 := by
        refine isShiftedDiagonalSeq_iff.mp
          (isShiftedDiagonalSeq_shiftedDiagTwoPowSqSeq ![1, 0]) _ ?_
        rintro ⟨m, hm⟩; have h0 := hm 0; have h1 := hm 1; simp at h0 h1; omega
      rw [shiftedDiagAssocSeq_def]; simp_rw [twoDiagTwoPowSqSeq_apply, hz1, add_zero]
      rw [← shiftedDiagAssocSeq_def]
      exact congrFun (shiftedDiagAssocSeq_shiftedDiagTwoPowSqSeq (jShift := 0) (by omega)) k
    · rw [Finset.mem_singleton] at hj1; subst hj1; ext k
      have hz0 : shiftedDiagTwoPowSqSeq 0 (fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℕ) i + k) = 0 := by
        refine isShiftedDiagonalSeq_iff.mp (isShiftedDiagonalSeq_shiftedDiagTwoPowSqSeq 0) _ ?_
        rintro ⟨m, hm⟩; have h0 := hm 0; have h1 := hm 1; simp at h0 h1; omega
      rw [shiftedDiagAssocSeq_def]; simp_rw [twoDiagTwoPowSqSeq_apply, hz0, zero_add]
      rw [← shiftedDiagAssocSeq_def]
      exact congrFun (shiftedDiagAssocSeq_shiftedDiagTwoPowSqSeq (jShift := ![1, 0]) (by omega)) k
  have hbranches : ∀ jShift ∈ J,
      shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq = (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) ∧
      IsPosDefStieltjesSeq (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) ∧
      (∃ μ₁ μ₂ : Measure ℝ≥0, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
        HasFullMoments1D μ₁ (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) ∧
        HasFullMoments1D μ₂ (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) ∧ μ₁ ≠ μ₂) ∧
      Summable (fun r ↦ posDefAtomM (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) (r + 1)) ∧
      Summable (fun r ↦ posDefAtomL (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) (r + 1)) := by
    intro jShift hj; rw [hassoc jShift hj]
    exact ⟨rfl, isPosDefStieltjesSeq_two_pow_sq, two_pow_sq_indeterminate⟩
  obtain ⟨⟨μ₁, μ₂, _, _, hmom₁, hmom₂, _⟩, _, _⟩ := two_pow_sq_indeterminate
  let σ : (Fin 2 → ℕ) → Measure ℝ≥0 := fun jShift ↦ if jShift = 0 then μ₁ else μ₂
  let F_d : (Fin 2 → ℕ) → (Fin 2 → ℂ) → ℂ := fun jShift z ↦
    (∏ i, z i ^ jShift i)⁻¹ * stieltjesTransform1D (σ jShift) (∏ i, z i)
  have hσ : ∀ jShift ∈ J,
      HasFullMoments1D (σ jShift) (shiftedDiagAssocSeq jShift twoDiagTwoPowSqSeq) :=
    fun jShift hj ↦ by
      rw [hassoc jShift hj]
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · simpa [σ] using hmom₁
      · rw [Finset.mem_singleton] at hj1; subst hj1
        have hne : (![1, 0] : Fin 2 → ℕ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
        simpa [σ, hne] using hmom₂
  exact ⟨hJ_valid, hf0, hf1, hsupp, hbranches, F_d,
    fun jShift hj ↦ (solvesShiftedDiagFullMP_inv_prod_pow_mul_stieltjesTransform1D (n := 2)
      (Or.inr rfl) jShift (hσ jShift hj)).1,
    solvesMultidimFullMP_of_finite_diagonal_support_stieltjesTransform1D (n := 2) (Or.inr rfl) J
      hJ_valid hsupp σ hσ⟩

end MeasureAndWitness

end Papers.arxiv_2501_05853

end
end
