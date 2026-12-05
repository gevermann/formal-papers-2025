module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angikar Ghosal, Andreas Karrenbauer,
   "Engineering Insights into Biclique Partitions and Fractional Binary Ranks of Matrices",
   arXiv:2502.06730, https://arxiv.org/abs/2502.06730. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06730.Duality
public import Mathlib.Analysis.Subadditive

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Kronecker Product Lower Bound, Multiplicativity of `bc_f`, and Fekete Limit

Proves sub-multiplicativity under Kronecker products, Fekete's convergence and infimum
characterization of `bp_f^\infty(A)` and `bp^\infty(A)`, Lemma `lem:lower`
(`bp_f(A ⊗ A') ≥ max { bc_f(A) · bp_f(A'), bp_f(A) · bc_f(A') }`), unconditional multiplicativity
of `bc_f(A ⊗ A') = bc_f(A) · bc_f(A')`, the `k`-th Kronecker power lower bound
`bp_f(A^{\otimes k})^{1/k} ≥ bc_f(A) · (bp_f(A) / bc_f(A))^{1/k}`, and the general sandwich chain
`i(A) ≤ bc_f(A) ≤ bp_f^\infty(A) ≤ bp_f(A) ≤ bp(A)` of Theorem `thm:main`
(`arXiv:2502.06730`, Sections 3 and 4).

## Main results

- `Papers.arxiv_2502_06730.fracBicliquePartitionNum_kronecker_le`: sub-multiplicativity of `bp_f`.
- `Papers.arxiv_2502_06730.tendsto_asympFracBicliquePartitionNum`: Fekete limit (`main.tex:614`).
- `Papers.arxiv_2502_06730.lemma_lower_bound`: Lemma `lem:lower` (`main.tex:622-625`).
- `Papers.arxiv_2502_06730.fracBicliqueCoverNum_kronecker`: multiplicativity of `bc_f`.
- `Papers.arxiv_2502_06730.rpow_fracBicliquePartitionNum_kroneckerPow_ge`: `k`-th root lower
  bound (`main.tex:672`).
- `Papers.arxiv_2502_06730.general_rank_chain`: general chain of Theorem `thm:main`
  (`main.tex:607`).
-/

public section

open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2502_06730

/-! ### 1. Kronecker Product of Weights and Sub-Multiplicativity -/

section Submultiplicativity

variable {m n m' n' R K : Type*}

/-- Kronecker product of two finitely supported biclique weight assignments
(`main.tex:432, 717`). -/
noncomputable def kroneckerWeight [Monoid R] [Semiring K]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R}
    (w₁ : Biclique A₁ →₀ K) (w₂ : Biclique A₂ →₀ K) :
    Biclique (A₁ ⊗ₖ A₂) →₀ K :=
  w₁.sum fun B₁ c₁ ↦ w₂.sum fun B₂ c₂ ↦ Finsupp.single (B₁.kronecker B₂) (c₁ * c₂)

/-- Nonnegativity of the Kronecker product of nonnegative biclique weight assignments. -/
theorem kroneckerWeight_nonneg [Monoid R] [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R}
    {w₁ : Biclique A₁ →₀ K} {w₂ : Biclique A₂ →₀ K}
    (hw₁ : ∀ B₁, 0 ≤ w₁ B₁) (hw₂ : ∀ B₂, 0 ≤ w₂ B₂) (B : Biclique (A₁ ⊗ₖ A₂)) :
    0 ≤ kroneckerWeight w₁ w₂ B := by
  classical
  dsimp only [kroneckerWeight, Finsupp.sum]
  induction w₁.support using Finset.induction_on with
  | empty => simp
  | insert B₁ s₁ hB₁ ih₁ =>
    rw [Finset.sum_insert hB₁, Finsupp.add_apply]
    refine add_nonneg ?_ ih₁
    induction w₂.support using Finset.induction_on with
    | empty => simp
    | insert B₂ s₂ hB₂ ih₂ =>
      rw [Finset.sum_insert hB₂, Finsupp.add_apply]
      refine add_nonneg ?_ ih₂
      rw [Finsupp.single_apply]
      split_ifs
      · exact mul_nonneg (hw₁ B₁) (hw₂ B₂)
      · exact le_rfl

/-- Total weight multiplies under `kroneckerWeight`. -/
theorem totalWeight_kroneckerWeight [Monoid R] [Semiring K]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R}
    (w₁ : Biclique A₁ →₀ K) (w₂ : Biclique A₂ →₀ K) :
    totalWeight (kroneckerWeight w₁ w₂) = totalWeight w₁ * totalWeight w₂ := by
  simp only [kroneckerWeight, Finsupp.sum, totalWeight_finset_sum, totalWeight_single]
  rw [totalWeight_eq_sum, totalWeight_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun B₁ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Edge weights multiply under `kroneckerWeight`. -/
theorem edgeWeight_kroneckerWeight [Monoid R] [Semiring K]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R}
    (w₁ : Biclique A₁ →₀ K) (w₂ : Biclique A₂ →₀ K) (i : m × m') (j : n × n') :
    edgeWeight (kroneckerWeight w₁ w₂) i j = edgeWeight w₁ i.1 j.1 * edgeWeight w₂ i.2 j.2 := by
  simp only [kroneckerWeight, Finsupp.sum, edgeWeight_finset_sum]
  rw [edgeWeight_eq_sum, edgeWeight_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B₂ _ ↦ ?_
  rw [edgeWeight_single]
  by_cases h₁ : B₁.Contains i.1 j.1 <;> by_cases h₂ : B₂.Contains i.2 j.2
  · have h12 : (B₁.kronecker B₂).Contains i j :=
      (Biclique.contains_kronecker_iff B₁ B₂ i j).mpr ⟨h₁, h₂⟩
    rw [B₁.toMatrix_apply_of_contains h₁, B₂.toMatrix_apply_of_contains h₂,
      (B₁.kronecker B₂).toMatrix_apply_of_contains h12, mul_one, mul_one, mul_one]
  · have h12 : ¬ (B₁.kronecker B₂).Contains i j := by
      rw [Biclique.contains_kronecker_iff]; tauto
    rw [B₂.toMatrix_apply_of_not_contains h₂, (B₁.kronecker B₂).toMatrix_apply_of_not_contains h12]
    simp
  · have h12 : ¬ (B₁.kronecker B₂).Contains i j := by
      rw [Biclique.contains_kronecker_iff]; tauto
    rw [B₁.toMatrix_apply_of_not_contains h₁, (B₁.kronecker B₂).toMatrix_apply_of_not_contains h12]
    simp
  · have h12 : ¬ (B₁.kronecker B₂).Contains i j := by
      rw [Biclique.contains_kronecker_iff]; tauto
    rw [B₁.toMatrix_apply_of_not_contains h₁, (B₁.kronecker B₂).toMatrix_apply_of_not_contains h12]
    simp

/-- The Kronecker product of feasible fractional biclique partitions is a feasible fractional
biclique partition (`main.tex:432, 717-719`). -/
theorem isFracBicliquePartition_kroneckerWeight [MonoidWithZero R] [NeZero (1 : R)]
    [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R} (hA₁ : IsZeroOne A₁) (hA₂ : IsZeroOne A₂)
    {w₁ : Biclique A₁ →₀ K} {w₂ : Biclique A₂ →₀ K}
    (hw₁ : IsFracBicliquePartition A₁ w₁) (hw₂ : IsFracBicliquePartition A₂ w₂) :
    IsFracBicliquePartition (A₁ ⊗ₖ A₂) (kroneckerWeight w₁ w₂) := by
  rw [isFracBicliquePartition_iff]
  refine ⟨kroneckerWeight_nonneg hw₁.nonneg hw₂.nonneg, fun i j hij ↦ ?_⟩
  rw [Matrix.kroneckerMap_apply] at hij
  obtain ⟨h1, h2⟩ := (mul_eq_one_iff_of_isZeroOne (hA₁.apply i.1 j.1) (hA₂.apply i.2 j.2)).mp hij
  rw [edgeWeight_kroneckerWeight, hw₁.edgeWeight_eq_one h1, hw₂.edgeWeight_eq_one h2, mul_one]

/-- The Kronecker product of feasible fractional biclique covers is a feasible fractional
biclique cover (`main.tex:432`). -/
theorem isFracBicliqueCover_kroneckerWeight [MonoidWithZero R] [NeZero (1 : R)]
    [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R} (hA₁ : IsZeroOne A₁) (hA₂ : IsZeroOne A₂)
    {w₁ : Biclique A₁ →₀ K} {w₂ : Biclique A₂ →₀ K}
    (hw₁ : IsFracBicliqueCover A₁ w₁) (hw₂ : IsFracBicliqueCover A₂ w₂) :
    IsFracBicliqueCover (A₁ ⊗ₖ A₂) (kroneckerWeight w₁ w₂) := by
  rw [isFracBicliqueCover_iff]
  refine ⟨kroneckerWeight_nonneg hw₁.nonneg hw₂.nonneg, fun i j hij ↦ ?_⟩
  rw [Matrix.kroneckerMap_apply] at hij
  obtain ⟨h1, h2⟩ := (mul_eq_one_iff_of_isZeroOne (hA₁.apply i.1 j.1) (hA₂.apply i.2 j.2)).mp hij
  rw [edgeWeight_kroneckerWeight]
  have hle1 : (1 : K) ≤ edgeWeight w₁ i.1 j.1 := hw₁.one_le_edgeWeight h1
  have hle2 : (1 : K) ≤ edgeWeight w₂ i.2 j.2 := hw₂.one_le_edgeWeight h2
  calc (1 : K) = 1 * 1 := (mul_one 1).symm
    _ ≤ edgeWeight w₁ i.1 j.1 * edgeWeight w₂ i.2 j.2 :=
        mul_le_mul hle1 hle2 zero_le_one (zero_le_one.trans hle1)

/-- **Sub-multiplicativity of `bp_f`** (`main.tex:432`):
`bp_f(A₁ ⊗ A₂) ≤ bp_f(A₁) · bp_f(A₂)`. -/
theorem fracBicliquePartitionNum_kronecker_le [Finite m] [Finite n] [Finite m'] [Finite n']
    [MonoidWithZero R] [NeZero (1 : R)]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R} (hA₁ : IsZeroOne A₁) (hA₂ : IsZeroOne A₂) :
    fracBicliquePartitionNum (A₁ ⊗ₖ A₂) ≤
      fracBicliquePartitionNum A₁ * fracBicliquePartitionNum A₂ := by
  obtain ⟨w₁, hw₁, hval₁⟩ := exists_isLeast_fracBicliquePartition A₁
  obtain ⟨w₂, hw₂, hval₂⟩ := exists_isLeast_fracBicliquePartition A₂
  rw [← hval₁, ← hval₂, ← totalWeight_kroneckerWeight w₁ w₂]
  exact (isFracBicliquePartition_kroneckerWeight hA₁ hA₂ hw₁ hw₂).fracBicliquePartitionNum_le

/-- **Sub-multiplicativity of `bc_f`** (`main.tex:432`):
`bc_f(A₁ ⊗ A₂) ≤ bc_f(A₁) · bc_f(A₂)`. -/
theorem fracBicliqueCoverNum_kronecker_le [Finite m] [Finite n] [Finite m'] [Finite n']
    [MonoidWithZero R] [NeZero (1 : R)]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R} (hA₁ : IsZeroOne A₁) (hA₂ : IsZeroOne A₂) :
    fracBicliqueCoverNum (A₁ ⊗ₖ A₂) ≤
      fracBicliqueCoverNum A₁ * fracBicliqueCoverNum A₂ := by
  obtain ⟨w₁, hw₁, hval₁⟩ := exists_isLeast_fracBicliqueCover A₁
  obtain ⟨w₂, hw₂, hval₂⟩ := exists_isLeast_fracBicliqueCover A₂
  rw [← hval₁, ← hval₂, ← totalWeight_kroneckerWeight w₁ w₂]
  exact (isFracBicliqueCover_kroneckerWeight hA₁ hA₂ hw₁ hw₂).fracBicliqueCoverNum_le

/-- **Sub-multiplicativity of `bp` (binary rank)** (`main.tex:432`):
`bp(A₁ ⊗ A₂) ≤ bp(A₁) · bp(A₂)`. -/
theorem bicliquePartitionNum_kronecker_le [Finite m] [Finite n] [Finite m'] [Finite n']
    [MonoidWithZero R] [NeZero (1 : R)]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R} (hA₁ : IsZeroOne A₁) (hA₂ : IsZeroOne A₂) :
    bicliquePartitionNum (A₁ ⊗ₖ A₂) ≤ bicliquePartitionNum A₁ * bicliquePartitionNum A₂ := by
  obtain ⟨U₁, V₁, hP₁⟩ := exists_isOnesRectPartition_bicliquePartitionNum A₁
  obtain ⟨U₂, V₂, hP₂⟩ := exists_isOnesRectPartition_bicliquePartitionNum A₂
  let d₁ := bicliquePartitionNum A₁
  let d₂ := bicliquePartitionNum A₂
  let e : Fin (d₁ * d₂) ≃ Fin d₁ × Fin d₂ := finProdFinEquiv.symm
  rw [bicliquePartitionNum_le_iff]
  refine ⟨fun l ↦ U₁ (e l).1 ×ˢ U₂ (e l).2, fun l ↦ V₁ (e l).1 ×ˢ V₂ (e l).2, ?_⟩
  rw [isOnesRectPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro l ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩
    rw [Matrix.kroneckerMap_apply, hP₁.apply_eq_one hi₁ hj₁, hP₂.apply_eq_one hi₂ hj₂, mul_one]
  · rintro l₁ l₂ ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩ ⟨hi₁', hi₂'⟩ ⟨hj₁', hj₂'⟩
    exact e.injective (Prod.ext
      (hP₁.unique_index hi₁ hj₁ hi₁' hj₁')
      (hP₂.unique_index hi₂ hj₂ hi₂' hj₂'))
  · rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ hij
    rw [Matrix.kroneckerMap_apply] at hij
    obtain ⟨h1, h2⟩ := (mul_eq_one_iff_of_isZeroOne (hA₁.apply i₁ j₁) (hA₂.apply i₂ j₂)).mp hij
    obtain ⟨a, ha₁, ha₂⟩ := hP₁.exists_cover h1
    obtain ⟨b, hb₁, hb₂⟩ := hP₂.exists_cover h2
    refine ⟨e.symm (a, b), ?_, ?_⟩
    · simp only [Equiv.apply_symm_apply]; exact ⟨ha₁, hb₁⟩
    · simp only [Equiv.apply_symm_apply]; exact ⟨ha₂, hb₂⟩

/-- **Sub-multiplicativity of `bc` (Boolean rank)** (`main.tex:432`):
`bc(A₁ ⊗ A₂) ≤ bc(A₁) · bc(A₂)`. -/
theorem bicliqueCoverNum_kronecker_le [Finite m] [Finite n] [Finite m'] [Finite n']
    [MonoidWithZero R] [NeZero (1 : R)]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R} (hA₁ : IsZeroOne A₁) (hA₂ : IsZeroOne A₂) :
    bicliqueCoverNum (A₁ ⊗ₖ A₂) ≤ bicliqueCoverNum A₁ * bicliqueCoverNum A₂ := by
  obtain ⟨U₁, V₁, hC₁⟩ := exists_isOnesRectCover_bicliqueCoverNum A₁
  obtain ⟨U₂, V₂, hC₂⟩ := exists_isOnesRectCover_bicliqueCoverNum A₂
  let d₁ := bicliqueCoverNum A₁
  let d₂ := bicliqueCoverNum A₂
  let e : Fin (d₁ * d₂) ≃ Fin d₁ × Fin d₂ := finProdFinEquiv.symm
  rw [bicliqueCoverNum_le_iff]
  refine ⟨fun l ↦ U₁ (e l).1 ×ˢ U₂ (e l).2, fun l ↦ V₁ (e l).1 ×ˢ V₂ (e l).2, ?_⟩
  rw [isOnesRectCover_iff]
  refine ⟨?_, ?_⟩
  · rintro l ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩
    rw [Matrix.kroneckerMap_apply, hC₁.apply_eq_one hi₁ hj₁, hC₂.apply_eq_one hi₂ hj₂, mul_one]
  · rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ hij
    rw [Matrix.kroneckerMap_apply] at hij
    obtain ⟨h1, h2⟩ := (mul_eq_one_iff_of_isZeroOne (hA₁.apply i₁ j₁) (hA₂.apply i₂ j₂)).mp hij
    obtain ⟨a, ha₁, ha₂⟩ := hC₁.exists_cover h1
    obtain ⟨b, hb₁, hb₂⟩ := hC₂.exists_cover h2
    refine ⟨e.symm (a, b), ?_, ?_⟩
    · simp only [Equiv.apply_symm_apply]; exact ⟨ha₁, hb₁⟩
    · simp only [Equiv.apply_symm_apply]; exact ⟨ha₂, hb₂⟩

/-- The sequence `k ↦ bp_f(A^{\otimes k})` is sub-multiplicative (`main.tex:151, 612`). -/
theorem submultiplicative_fracBicliquePartitionNum_kroneckerPow [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A) :
    Submultiplicative (fun k : ℕ ↦ fracBicliquePartitionNum (kroneckerPow A k)) := by
  intro k l
  dsimp only
  rw [← fracBicliquePartitionNum_reindex (finAddFunEquiv m k l) (finAddFunEquiv n k l),
    kroneckerPow_add_reindex]
  exact fracBicliquePartitionNum_kronecker_le (isZeroOne_kroneckerPow hA k)
    (isZeroOne_kroneckerPow hA l)

/-- **Fekete's Lemma for `bp_f^\infty(A)`** (`main.tex:153, 614`): the sequence
`bp_f(A^{\otimes k})^{1/k}` converges to `asympFracBicliquePartitionNum A`. -/
theorem tendsto_asympFracBicliquePartitionNum [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A) :
    Filter.Tendsto
      (fun k : ℕ ↦ fracBicliquePartitionNum (kroneckerPow A k) ^ (k : ℝ)⁻¹)
      Filter.atTop (𝓝 (asympFracBicliquePartitionNum A)) := by
  rw [asympFracBicliquePartitionNum_eq_sInf]
  exact (submultiplicative_fracBicliquePartitionNum_kroneckerPow hA).tendsto_lim
    (fun k ↦ fracBicliquePartitionNum_nonneg (kroneckerPow A k))

/-- **Infimum upper bound** (`main.tex:614`): for every `k ≥ 1`,
`bp_f^\infty(A) ≤ bp_f(A^{\otimes k})^{1/k}`. -/
theorem asympFracBicliquePartitionNum_le_rpow [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A)
    {k : ℕ} (hk : k ≠ 0) :
    asympFracBicliquePartitionNum A ≤ fracBicliquePartitionNum (kroneckerPow A k) ^ (k : ℝ)⁻¹ := by
  rw [asympFracBicliquePartitionNum_eq_sInf]
  exact (submultiplicative_fracBicliquePartitionNum_kroneckerPow hA).lim_le_rpow
    (fun j ↦ fracBicliquePartitionNum_nonneg (kroneckerPow A j)) hk

/-- For every binary matrix `A`, `bp_f^\infty(A) ≤ bp_f(A)` (`main.tex:607`). -/
theorem asympFracBicliquePartitionNum_le_fracBicliquePartitionNum [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A) :
    asympFracBicliquePartitionNum A ≤ fracBicliquePartitionNum A := by
  have h1 := asympFracBicliquePartitionNum_le_rpow hA (k := 1) (by decide)
  simpa [fracBicliquePartitionNum_kroneckerPow_one] using h1

/-- The sequence `k ↦ bp(A^{\otimes k})` is sub-multiplicative (`main.tex:151, 432`). -/
theorem submultiplicative_bicliquePartitionNum_kroneckerPow [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A) :
    Submultiplicative (fun k : ℕ ↦ (bicliquePartitionNum (kroneckerPow A k) : ℝ)) := by
  intro k l
  dsimp only
  rw [← bicliquePartitionNum_reindex (finAddFunEquiv m k l) (finAddFunEquiv n k l),
    kroneckerPow_add_reindex]
  exact_mod_cast bicliquePartitionNum_kronecker_le (isZeroOne_kroneckerPow hA k)
    (isZeroOne_kroneckerPow hA l)

/-- **Fekete's Lemma for `bp^\infty(A)`** (`main.tex:153`): `bp(A^{\otimes k})^{1/k}` converges
to `asympBinaryRank A`. -/
theorem tendsto_asympBinaryRank [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A) :
    Filter.Tendsto
      (fun k : ℕ ↦ (bicliquePartitionNum (kroneckerPow A k) : ℝ) ^ (k : ℝ)⁻¹)
      Filter.atTop (𝓝 (asympBinaryRank A)) := by
  rw [asympBinaryRank_eq_sInf]
  exact (submultiplicative_bicliquePartitionNum_kroneckerPow hA).tendsto_lim
    (fun k ↦ Nat.cast_nonneg _)

end Submultiplicativity

/-! ### 2. Proof of Lemma `lem:lower` and Multiplicativity of `bc_f` -/

section LowerBoundProof

variable {m n m' n' R : Type*}

/-- Projection `\pi(B)` of a biclique `B` of `A ⊗ₖ A'` onto `A` (`main.tex:635`): contains
row `i` iff some `(i, i') ∈ B.rows`, and column `j` iff some `(j, j') ∈ B.cols`. -/
noncomputable def Biclique.projLeft [MonoidWithZero R] [NeZero (1 : R)]
    {A : Matrix m n R} {A' : Matrix m' n' R} (hA : IsZeroOne A) (hA' : IsZeroOne A')
    (B : Biclique (A ⊗ₖ A')) : Biclique A := by
  classical
  exact
    { rows := B.rows.image Prod.fst
      cols := B.cols.image Prod.fst
      rows_nonempty := B.rows_nonempty.image _
      cols_nonempty := B.cols_nonempty.image _
      all_ones := by
        intro i hi j hj
        obtain ⟨⟨_, i'⟩, hi', rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨⟨_, j'⟩, hj', rfl⟩ := Finset.mem_image.mp hj
        exact ((mul_eq_one_iff_of_isZeroOne (hA.apply _ _) (hA'.apply _ _)).mp
          (B.all_ones hi' hj')).1 }

/-- Membership in `B.projLeft` holds iff `B` intersects the `(i, j)`-block (`main.tex:635`). -/
theorem Biclique.contains_projLeft_iff [MonoidWithZero R] [NeZero (1 : R)]
    {A : Matrix m n R} {A' : Matrix m' n' R} (hA : IsZeroOne A) (hA' : IsZeroOne A')
    (B : Biclique (A ⊗ₖ A')) (i : m) (j : n) :
    (B.projLeft hA hA').Contains i j ↔ ∃ i' j', B.Contains (i, i') (j, j') := by
  classical
  simp only [Biclique.contains_iff, Biclique.projLeft, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨i₁, i'⟩, hi, rfl⟩, ⟨⟨j₁, j'⟩, hj, rfl⟩⟩
    exact ⟨i', j', hi, hj⟩
  · rintro ⟨i', j', hi, hj⟩
    exact ⟨⟨(i, i'), hi, rfl⟩, ⟨(j, j'), hj, rfl⟩⟩

/-- Slice of a biclique `B` of `A ⊗ₖ A'` inside block `(i, j)` (when `B.projLeft` contains
`(i, j)`), producing a biclique of `A'` (`main.tex:643`). -/
noncomputable def Biclique.sliceLeft [MonoidWithZero R] [NeZero (1 : R)]
    {A : Matrix m n R} {A' : Matrix m' n' R} (hA : IsZeroOne A) (hA' : IsZeroOne A')
    (B : Biclique (A ⊗ₖ A')) {i : m} {j : n} (h : (B.projLeft hA hA').Contains i j) :
    Biclique A' := by
  classical
  have hne : ∃ i' j', B.Contains (i, i') (j, j') :=
    (B.contains_projLeft_iff hA hA' i j).mp h
  exact
    { rows := (B.rows.filter (·.1 = i)).image Prod.snd
      cols := (B.cols.filter (·.1 = j)).image Prod.snd
      rows_nonempty := by
        obtain ⟨i', _, hc⟩ := hne
        exact ⟨i', Finset.mem_image.mpr ⟨(i, i'), Finset.mem_filter.mpr ⟨hc.mem_rows, rfl⟩, rfl⟩⟩
      cols_nonempty := by
        obtain ⟨_, j', hc⟩ := hne
        exact ⟨j', Finset.mem_image.mpr ⟨(j, j'), Finset.mem_filter.mpr ⟨hc.mem_cols, rfl⟩, rfl⟩⟩
      all_ones := by
        intro i' hi' j' hj'
        obtain ⟨⟨i₁, i₂⟩, hi, rfl⟩ := Finset.mem_image.mp hi'
        obtain ⟨⟨j₁, j₂⟩, hj, rfl⟩ := Finset.mem_image.mp hj'
        rw [Finset.mem_filter] at hi hj
        exact ((mul_eq_one_iff_of_isZeroOne (hA.apply _ _) (hA'.apply _ _)).mp
          (B.all_ones hi.1 hj.1)).2 }

/-- Membership in `B.sliceLeft` matches membership of `((i, i'), (j, j'))` in `B`. -/
theorem Biclique.contains_sliceLeft_iff [MonoidWithZero R] [NeZero (1 : R)]
    {A : Matrix m n R} {A' : Matrix m' n' R} (hA : IsZeroOne A) (hA' : IsZeroOne A')
    (B : Biclique (A ⊗ₖ A')) {i : m} {j : n} (h : (B.projLeft hA hA').Contains i j)
    (i' : m') (j' : n') :
    (B.sliceLeft hA hA' h).Contains i' j' ↔ B.Contains (i, i') (j, j') := by
  classical
  simp only [Biclique.contains_iff, Biclique.sliceLeft, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨i₁, i₂⟩, ⟨hi, rfl⟩, rfl⟩, ⟨⟨j₁, j₂⟩, ⟨hj, rfl⟩, rfl⟩⟩
    exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩
    exact ⟨⟨(i, i'), ⟨hi, rfl⟩, rfl⟩, ⟨(j, j'), ⟨hj, rfl⟩, rfl⟩⟩

private theorem projLeft_weight_ge_of_slice [MonoidWithZero R] [NeZero (1 : R)]
    {A : Matrix m n R} {A' : Matrix m' n' R} (hA : IsZeroOne A) (hA' : IsZeroOne A')
    (w : Biclique (A ⊗ₖ A') →₀ ℝ) (hw0 : ∀ B, 0 ≤ w B) (i : m) (j : n) :
    ∃ w' : Biclique A' →₀ ℝ,
      (∀ B', 0 ≤ w' B') ∧
      totalWeight w' = edgeWeight (w.mapDomain (Biclique.projLeft hA hA')) i j ∧
      ∀ i' j', A' i' j' = 1 → edgeWeight w' i' j' = edgeWeight w (i, i') (j, j') := by
  classical
  let S : Finset (Biclique (A ⊗ₖ A')) :=
    w.support.filter fun B ↦ (B.projLeft hA hA').Contains i j
  let w' : Biclique A' →₀ ℝ :=
    ∑ B ∈ S.attach, Finsupp.single (B.1.sliceLeft hA hA' (Finset.mem_filter.mp B.2).2) (w B.1)
  refine ⟨w', ?_, ?_, ?_⟩
  · intro B'
    dsimp only [w']
    induction S.attach using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply]
      refine add_nonneg ?_ ih
      rw [Finsupp.single_apply]
      split_ifs
      · exact hw0 a.1
      · exact le_rfl
  · calc totalWeight w'
        = ∑ B ∈ S, w B := by
          rw [totalWeight_finset_sum]
          simp only [totalWeight_single]
          exact Finset.sum_attach S w
      _ = ∑ B ∈ w.support, w B * (B.projLeft hA hA').toMatrix (K := ℝ) i j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          by_cases hc : (B.projLeft hA hA').Contains i j
          · simp [hc, Biclique.toMatrix_apply_of_contains hc]
          · simp [hc, Biclique.toMatrix_apply_of_not_contains hc]
      _ = edgeWeight (w.mapDomain (Biclique.projLeft hA hA')) i j :=
          (edgeWeight_mapDomain (Biclique.projLeft hA hA') w i j).symm
  · intro i' j' _
    rw [edgeWeight_finset_sum]
    calc ∑ B ∈ S.attach,
          edgeWeight (Finsupp.single (B.1.sliceLeft hA hA' (Finset.mem_filter.mp B.2).2) (w B.1))
            i' j'
        = ∑ B ∈ S, w B * B.toMatrix (K := ℝ) (i, i') (j, j') := by
          rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [edgeWeight_single]
          congr 1
          by_cases hc : B.1.Contains (i, i') (j, j')
          · have hc' : (B.1.sliceLeft hA hA' (Finset.mem_filter.mp B.2).2).Contains i' j' :=
              (B.1.contains_sliceLeft_iff hA hA' _ i' j').mpr hc
            rw [Biclique.toMatrix_apply_of_contains hc', Biclique.toMatrix_apply_of_contains hc]
          · have hc' : ¬ (B.1.sliceLeft hA hA' (Finset.mem_filter.mp B.2).2).Contains i' j' := by
              rwa [B.1.contains_sliceLeft_iff]
            rw [Biclique.toMatrix_apply_of_not_contains hc',
              Biclique.toMatrix_apply_of_not_contains hc]
      _ = edgeWeight w (i, i') (j, j') := by
          rw [edgeWeight_eq_sum]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun B hBw hBS ↦ ?_
          have hnotproj : ¬ (B.projLeft hA hA').Contains i j := fun hc ↦
            hBS (Finset.mem_filter.mpr ⟨hBw, hc⟩)
          have hnot : ¬ B.Contains (i, i') (j, j') := fun hc ↦
            hnotproj ((B.contains_projLeft_iff hA hA' i j).mpr ⟨i', j', hc⟩)
          rw [B.toMatrix_apply_of_not_contains hnot, mul_zero]

/-- First half of Lemma `lem:lower` (`main.tex:630-658`):
`bc_f(A) · bp_f(A') ≤ bp_f(A ⊗ A')`. -/
theorem fracBicliqueCoverNum_mul_fracBicliquePartitionNum_le_kronecker
    [Finite m] [Finite n] [Finite m'] [Finite n']
    [MonoidWithZero R] [NeZero (1 : R)]
    {A : Matrix m n R} {A' : Matrix m' n' R} (hA : IsZeroOne A) (hA' : IsZeroOne A') :
    fracBicliqueCoverNum A * fracBicliquePartitionNum A' ≤
      fracBicliquePartitionNum (A ⊗ₖ A') := by
  classical
  by_cases hA'0 : fracBicliquePartitionNum A' = 0
  · rw [hA'0, mul_zero]
    exact fracBicliquePartitionNum_nonneg _
  · have hpos : 0 < fracBicliquePartitionNum A' :=
      lt_of_le_of_ne (fracBicliquePartitionNum_nonneg A') (Ne.symm hA'0)
    refine le_fracBicliquePartitionNum fun w hw ↦ ?_
    let wA : Biclique A →₀ ℝ :=
      (fracBicliquePartitionNum A')⁻¹ • w.mapDomain (Biclique.projLeft hA hA')
    have hwA : IsFracBicliqueCover A wA := by
      rw [isFracBicliqueCover_iff]
      refine ⟨fun B ↦ ?_, fun i j hij ↦ ?_⟩
      · exact mul_nonneg (inv_nonneg.mpr hpos.le) (Finsupp.mapDomain_nonneg hw.nonneg B)
      · obtain ⟨w', hw'0, hw'tot, hw'edge⟩ :=
          projLeft_weight_ge_of_slice hA hA' w hw.nonneg i j
        have hw'part : IsFracBicliquePartition A' w' := by
          rw [isFracBicliquePartition_iff]
          refine ⟨hw'0, fun i' j' hi'j' ↦ ?_⟩
          rw [hw'edge i' j' hi'j']
          exact hw.edgeWeight_eq_one (by rw [Matrix.kroneckerMap_apply, hij, hi'j', mul_one])
        have hge : fracBicliquePartitionNum A' ≤
            edgeWeight (w.mapDomain (Biclique.projLeft hA hA')) i j := by
          rw [← hw'tot]
          exact hw'part.fracBicliquePartitionNum_le
        rw [edgeWeight_smul]
        calc (1 : ℝ) = (fracBicliquePartitionNum A')⁻¹ * fracBicliquePartitionNum A' :=
              (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ (fracBicliquePartitionNum A')⁻¹ *
                edgeWeight (w.mapDomain (Biclique.projLeft hA hA')) i j :=
              mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hpos.le)
    have hcov := hwA.fracBicliqueCoverNum_le
    rw [totalWeight_smul, totalWeight_mapDomain] at hcov
    calc fracBicliqueCoverNum A * fracBicliquePartitionNum A'
        ≤ ((fracBicliquePartitionNum A')⁻¹ * totalWeight w) * fracBicliquePartitionNum A' :=
          mul_le_mul_of_nonneg_right hcov hpos.le
      _ = totalWeight w := by field_simp [hpos.ne']

/-- Commutativity of `bp_f(A ⊗ A')` under swapping the two Kronecker factors (`main.tex:659`). -/
theorem fracBicliquePartitionNum_kronecker_comm
    [Finite m] [Finite n] [Finite m'] [Finite n'] [CommMonoid R]
    (A : Matrix m n R) (A' : Matrix m' n' R) :
    fracBicliquePartitionNum (A ⊗ₖ A') = fracBicliquePartitionNum (A' ⊗ₖ A) := by
  have hre : Matrix.reindex (Equiv.prodComm m m') (Equiv.prodComm n n') (A ⊗ₖ A') = A' ⊗ₖ A := by
    ext ⟨i', i⟩ ⟨j', j⟩
    simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply, mul_comm]
  rw [← hre, fracBicliquePartitionNum_reindex]

/-- **Lemma `lem:lower`** (`main.tex:622-625`, Section 4): for arbitrary binary matrices `A` and
`A'`, `bp_f(A ⊗ A') ≥ max { bc_f(A) · bp_f(A'), bp_f(A) · bc_f(A') }`. -/
theorem lemma_lower_bound [Finite m] [Finite n] [Finite m'] [Finite n']
    [CommMonoidWithZero R] [NeZero (1 : R)]
    {A : Matrix m n R} {A' : Matrix m' n' R} (hA : IsZeroOne A) (hA' : IsZeroOne A') :
    max (fracBicliqueCoverNum A * fracBicliquePartitionNum A')
        (fracBicliquePartitionNum A * fracBicliqueCoverNum A') ≤
      fracBicliquePartitionNum (A ⊗ₖ A') := by
  refine max_le (fracBicliqueCoverNum_mul_fracBicliquePartitionNum_le_kronecker hA hA') ?_
  rw [fracBicliquePartitionNum_kronecker_comm A A', mul_comm]
  exact fracBicliqueCoverNum_mul_fracBicliquePartitionNum_le_kronecker hA' hA

/-- **Multiplicativity of `bc_f`** (Watts 2006 Theorem 5.3, cited at `main.tex:157, 432, 620, 664`),
proved unconditionally under standard Lean axioms via the same projection-and-slice argument:
`bc_f(A ⊗ A') = bc_f(A) · bc_f(A')`. -/
theorem fracBicliqueCoverNum_kronecker [Finite m] [Finite n] [Finite m'] [Finite n']
    [MonoidWithZero R] [NeZero (1 : R)]
    {A : Matrix m n R} {A' : Matrix m' n' R} (hA : IsZeroOne A) (hA' : IsZeroOne A') :
    fracBicliqueCoverNum (A ⊗ₖ A') = fracBicliqueCoverNum A * fracBicliqueCoverNum A' := by
  classical
  apply le_antisymm (fracBicliqueCoverNum_kronecker_le hA hA')
  by_cases hA'0 : fracBicliqueCoverNum A' = 0
  · rw [hA'0, mul_zero]
    exact fracBicliqueCoverNum_nonneg _
  · have hpos : 0 < fracBicliqueCoverNum A' :=
      lt_of_le_of_ne (fracBicliqueCoverNum_nonneg A') (Ne.symm hA'0)
    refine le_fracBicliqueCoverNum fun w hw ↦ ?_
    let wA : Biclique A →₀ ℝ :=
      (fracBicliqueCoverNum A')⁻¹ • w.mapDomain (Biclique.projLeft hA hA')
    have hwA : IsFracBicliqueCover A wA := by
      rw [isFracBicliqueCover_iff]
      refine ⟨fun B ↦ ?_, fun i j hij ↦ ?_⟩
      · exact mul_nonneg (inv_nonneg.mpr hpos.le) (Finsupp.mapDomain_nonneg hw.nonneg B)
      · obtain ⟨w', hw'0, hw'tot, hw'edge⟩ :=
          projLeft_weight_ge_of_slice hA hA' w hw.nonneg i j
        have hw'cov : IsFracBicliqueCover A' w' := by
          rw [isFracBicliqueCover_iff]
          refine ⟨hw'0, fun i' j' hi'j' ↦ ?_⟩
          rw [hw'edge i' j' hi'j']
          exact hw.one_le_edgeWeight (by rw [Matrix.kroneckerMap_apply, hij, hi'j', mul_one])
        have hge : fracBicliqueCoverNum A' ≤
            edgeWeight (w.mapDomain (Biclique.projLeft hA hA')) i j := by
          rw [← hw'tot]
          exact hw'cov.fracBicliqueCoverNum_le
        rw [edgeWeight_smul]
        calc (1 : ℝ) = (fracBicliqueCoverNum A')⁻¹ * fracBicliqueCoverNum A' :=
              (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ (fracBicliqueCoverNum A')⁻¹ *
                edgeWeight (w.mapDomain (Biclique.projLeft hA hA')) i j :=
              mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hpos.le)
    have hcov := hwA.fracBicliqueCoverNum_le
    rw [totalWeight_smul, totalWeight_mapDomain] at hcov
    calc fracBicliqueCoverNum A * fracBicliqueCoverNum A'
        ≤ ((fracBicliqueCoverNum A')⁻¹ * totalWeight w) * fracBicliqueCoverNum A' :=
          mul_le_mul_of_nonneg_right hcov hpos.le
      _ = totalWeight w := by field_simp [hpos.ne']

/-- Exact formula `bc_f(A^{\otimes k}) = bc_f(A)^k` (`main.tex:664`). -/
theorem fracBicliqueCoverNum_kroneckerPow [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A) (k : ℕ) :
    fracBicliqueCoverNum (kroneckerPow A k) = fracBicliqueCoverNum A ^ k := by
  induction k with
  | zero =>
    have h : kroneckerPow A 0 = Matrix.of fun (_ : Fin 0 → m) (_ : Fin 0 → n) ↦ (1 : R) := by
      ext u v; simp [kroneckerPow_apply]
    rw [h, fracBicliqueCoverNum_allOnes, pow_zero]
  | succ k ih =>
    rw [← fracBicliqueCoverNum_reindex (finAddFunEquiv m k 1) (finAddFunEquiv n k 1),
      kroneckerPow_add_reindex,
      fracBicliqueCoverNum_kronecker (isZeroOne_kroneckerPow hA k) (isZeroOne_kroneckerPow hA 1),
      ih, ← fracBicliqueCoverNum_reindex (Equiv.funUnique (Fin 1) m) (Equiv.funUnique (Fin 1) n),
      kroneckerPow_one_reindex, pow_succ]

/-- **Kronecker-power lower bound** (`main.tex:664`): for every `k ≥ 1`,
`bp_f(A) · bc_f(A)^{k - 1} ≤ bp_f(A^{\otimes k})`. -/
theorem fracBicliquePartitionNum_kroneckerPow_ge [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A)
    {k : ℕ} (hk : 1 ≤ k) :
    fracBicliquePartitionNum A * fracBicliqueCoverNum A ^ (k - 1) ≤
      fracBicliquePartitionNum (kroneckerPow A k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show j + 1 - 1 = j by omega]
  have hre :
      fracBicliquePartitionNum (kroneckerPow A (j + 1)) =
        fracBicliquePartitionNum (kroneckerPow A j ⊗ₖ kroneckerPow A 1) := by
    rw [← fracBicliquePartitionNum_reindex (finAddFunEquiv m j 1) (finAddFunEquiv n j 1),
      kroneckerPow_add_reindex]
  rw [hre]
  have hlem := (le_max_left _ _).trans
    (lemma_lower_bound (isZeroOne_kroneckerPow hA j) (isZeroOne_kroneckerPow hA 1))
  rw [fracBicliqueCoverNum_kroneckerPow hA j, fracBicliquePartitionNum_kroneckerPow_one,
    mul_comm] at hlem
  exact hlem

/-- **`k`-th root Kronecker-power lower bound** (`main.tex:672`): for every `k ≥ 1` and
binary matrix `A` with `bc_f(A) > 0`,
`bc_f(A) · (bp_f(A) / bc_f(A))^{1/k} ≤ bp_f(A^{\otimes k})^{1/k}`. -/
theorem rpow_fracBicliquePartitionNum_kroneckerPow_ge [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A)
    (hpos : 0 < fracBicliqueCoverNum A) {k : ℕ} (hk : 1 ≤ k) :
    fracBicliqueCoverNum A * (fracBicliquePartitionNum A / fracBicliqueCoverNum A) ^ (k : ℝ)⁻¹ ≤
      fracBicliquePartitionNum (kroneckerPow A k) ^ (k : ℝ)⁻¹ := by
  have hge := fracBicliquePartitionNum_kroneckerPow_ge hA hk
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hbp0 : 0 ≤ fracBicliquePartitionNum A := fracBicliquePartitionNum_nonneg A
  have hrewrite :
      fracBicliquePartitionNum A * fracBicliqueCoverNum A ^ (k - 1) =
        (fracBicliquePartitionNum A / fracBicliqueCoverNum A) * fracBicliqueCoverNum A ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show j + 1 - 1 = j by omega, pow_succ]
    field_simp [hpos.ne']
  rw [hrewrite] at hge
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg (div_nonneg hbp0 hpos.le) (pow_nonneg hpos.le k))
    hge (inv_nonneg.mpr hkpos.le)
  rw [Real.mul_rpow (div_nonneg hbp0 hpos.le) (pow_nonneg hpos.le k),
    ← Real.rpow_natCast (fracBicliqueCoverNum A) k,
    ← Real.rpow_mul hpos.le, mul_inv_cancel₀ hkpos.ne', Real.rpow_one, mul_comm] at hrpow
  exact hrpow

/-- **Lower bound on the asymptotic fractional binary rank** (`main.tex:607, 620`):
`bc_f(A) ≤ bp_f^\infty(A)`. -/
theorem fracBicliqueCoverNum_le_asympFracBicliquePartitionNum [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A) :
    fracBicliqueCoverNum A ≤ asympFracBicliquePartitionNum A := by
  rw [asympFracBicliquePartitionNum_eq_sInf]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  have hk' : 1 ≤ k := Set.mem_Ici.mp hk
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  by_cases h0 : fracBicliqueCoverNum A = 0
  · rw [h0]
    exact Real.rpow_nonneg (fracBicliquePartitionNum_nonneg _) _
  · have hpos : 0 < fracBicliqueCoverNum A :=
      lt_of_le_of_ne (fracBicliqueCoverNum_nonneg A) (Ne.symm h0)
    have hge1 : 1 ≤ fracBicliquePartitionNum A / fracBicliqueCoverNum A :=
      (one_le_div hpos).mpr (fracBicliqueCoverNum_le_fracBicliquePartitionNum A)
    have hrpow1 : 1 ≤ (fracBicliquePartitionNum A / fracBicliqueCoverNum A) ^ (k : ℝ)⁻¹ :=
      Real.one_le_rpow hge1 (inv_nonneg.mpr hkpos.le)
    calc fracBicliqueCoverNum A
        = fracBicliqueCoverNum A * 1 := (mul_one _).symm
      _ ≤ fracBicliqueCoverNum A *
            (fracBicliquePartitionNum A / fracBicliqueCoverNum A) ^ (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hrpow1 hpos.le
      _ ≤ fracBicliquePartitionNum (kroneckerPow A k) ^ (k : ℝ)⁻¹ :=
          rpow_fracBicliquePartitionNum_kroneckerPow_ge hA hpos hk'

/-- **General inequality chain of Theorem `thm:main`** (`main.tex:607`):
for every finite binary matrix `A`,
`i(A) ≤ bc_f(A) ≤ bp_f^\infty(A) ≤ bp_f(A) ≤ bp(A)`. -/
theorem general_rank_chain [Finite m] [Finite n]
    [CommMonoidWithZero R] [NeZero (1 : R)] {A : Matrix m n R} (hA : IsZeroOne A) :
    (isolationNum A : ℝ) ≤ fracBicliqueCoverNum A ∧
      fracBicliqueCoverNum A ≤ asympFracBicliquePartitionNum A ∧
      asympFracBicliquePartitionNum A ≤ fracBicliquePartitionNum A ∧
      fracBicliquePartitionNum A ≤ (bicliquePartitionNum A : ℝ) :=
  ⟨isolationNum_le_fracBicliqueCoverNum A,
   fracBicliqueCoverNum_le_asympFracBicliquePartitionNum hA,
   asympFracBicliquePartitionNum_le_fracBicliquePartitionNum hA,
   fracBicliquePartitionNum_le_bicliquePartitionNum A⟩

end LowerBoundProof

end Papers.arxiv_2502_06730
