module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Alfredo Marín, Justo
   Puerto, "Exact Matrix Seriation through Mathematical Optimization: Stress and
   Effectiveness-Based Models", arXiv:2506.19821, https://arxiv.org/abs/2506.19821. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19821.SeriationDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneity, Measure of Effectiveness, and Normalization Definitions

Foundational definitions for the modified homogeneity operator `\mathcal{H}_p(A)`,
McCormick's Measure of Effectiveness (`eq:Mcornick`), and matrix entry extrema/normalization
(`heatmaps_arxiv.tex`, `arXiv:2506.19821`, Sections 1 and 2).

## Main declarations

- **Modified homogeneity**: `homogeneityMeasure`.
- **Measure of Effectiveness**: `entryOrZero`, `measureOfEffectiveness`,
  `literalMeasureOfEffectiveness`, `measureOfEffectiveness_eq_adjacent_sum`,
  `maxEffectiveness`, `IsOptimalEffectivenessSeriation`,
  `exists_isOptimalEffectivenessSeriation`, `maxCoordEffectiveness`,
  `IsOptimalCoordEffectivenessSeriation`, `exists_isOptimalCoordEffectivenessSeriation`.
- **Matrix extrema and normalization**: `minEntry`, `maxEntry`, `minEntry_le`, `le_maxEntry`,
  `minEntry_le_maxEntry`, `paperNormalizeMatrix`, `minmaxNormalizeMatrix`.

## Source correspondence

- `heatmaps_arxiv.tex` Section 1 (`sec:1`): modified homogeneity `\mathcal{H}_p(A)` and
  Measure of Effectiveness (`eq:Mcornick`).
- `heatmaps_arxiv.tex` Section 2 normalization (`\tilde{a}_{ij}`).

## Formalization notes

See `README.md#formalization-notes` for verified counterexamples concerning the asymmetric
`1/2` factor in Equation (3), the reflexive homogeneity bound, and the normalization range.
-/

public section

namespace Papers.arxiv_2506_19821

open Finset

/-! ### Modified homogeneity measure and Measure of Effectiveness -/

section HomogeneityAndEffectiveness

/-- Modified homogeneity measure `\mathcal{H}_p(A)` over neighborhood system `N`. -/
noncomputable def homogeneityMeasure {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) : ℝ :=
  (1 / ((n : ℝ) * (m : ℝ))) *
    ∑ k : Fin n, ∑ l : Fin m,
      (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p

lemma homogeneityMeasure_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) :
    homogeneityMeasure A N p =
      (1 / ((n : ℝ) * (m : ℝ))) *
        ∑ k : Fin n, ∑ l : Fin m,
          (1 / ((N (k, l)).card : ℝ)) * ∑ kl' ∈ N (k, l), |A k l - A kl'.1 kl'.2| ^ p := by
  rfl

/-- Zero-padded integer indexing helper `a_{k, l}` returning `0` outside `0 ≤ k < n, 0 ≤ l < m`,
used to express McCormick's Measure of Effectiveness. -/
noncomputable def entryOrZero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k l : ℤ) : ℝ :=
  if h : 0 ≤ k ∧ k < n ∧ 0 ≤ l ∧ l < m then
    A ⟨k.toNat, by omega⟩ ⟨l.toNat, by omega⟩
  else 0

lemma entryOrZero_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k l : ℤ) :
    entryOrZero A k l =
      if h : 0 ≤ k ∧ k < n ∧ 0 ≤ l ∧ l < m then
        A ⟨k.toNat, by omega⟩ ⟨l.toNat, by omega⟩
      else 0 := by
  rfl

@[simp]
lemma entryOrZero_fin {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (k : Fin n) (l : Fin m) :
    entryOrZero A (k : ℤ) (l : ℤ) = A k l := by
  rw [entryOrZero_def]
  split_ifs with h
  · rfl
  · exfalso
    exact h ⟨Int.natCast_nonneg _, by exact_mod_cast k.isLt,
      Int.natCast_nonneg _, by exact_mod_cast l.isLt⟩

/-- McCormick's Measure of Effectiveness with the symmetric `1 / 2` factor on both horizontal and
vertical neighbor sums. -/
noncomputable def measureOfEffectiveness {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      ∑ k : Fin n, ∑ l : Fin m,
        A k l * (entryOrZero A k ((l : ℤ) + 1) + entryOrZero A k ((l : ℤ) - 1)) +
    (1 / 2 : ℝ) *
      ∑ k : Fin n, ∑ l : Fin m,
        A k l * (entryOrZero A ((k : ℤ) + 1) l + entryOrZero A ((k : ℤ) - 1) l)

lemma measureOfEffectiveness_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    measureOfEffectiveness A =
      (1 / 2 : ℝ) *
          ∑ k : Fin n, ∑ l : Fin m,
            A k l * (entryOrZero A k ((l : ℤ) + 1) + entryOrZero A k ((l : ℤ) - 1)) +
        (1 / 2 : ℝ) *
          ∑ k : Fin n, ∑ l : Fin m,
            A k l * (entryOrZero A ((k : ℤ) + 1) l + entryOrZero A ((k : ℤ) - 1) l) := by
  rfl

/-- Asymmetric Measure of Effectiveness variant omitting the `1 / 2` factor in front of the
vertical neighbor sum. -/
noncomputable def literalMeasureOfEffectiveness {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      ∑ k : Fin n, ∑ l : Fin m,
        A k l * (entryOrZero A k ((l : ℤ) + 1) + entryOrZero A k ((l : ℤ) - 1)) +
    ∑ k : Fin n, ∑ l : Fin m,
      A k l * (entryOrZero A ((k : ℤ) + 1) l + entryOrZero A ((k : ℤ) - 1) l)

lemma literalMeasureOfEffectiveness_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    literalMeasureOfEffectiveness A =
      (1 / 2 : ℝ) *
          ∑ k : Fin n, ∑ l : Fin m,
            A k l * (entryOrZero A k ((l : ℤ) + 1) + entryOrZero A k ((l : ℤ) - 1)) +
        ∑ k : Fin n, ∑ l : Fin m,
          A k l * (entryOrZero A ((k : ℤ) + 1) l + entryOrZero A ((k : ℤ) - 1) l) := by
  rfl

lemma entryOrZero_fin_add_one_right {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (k : Fin n) (l : Fin m) :
    entryOrZero A (k : ℤ) ((l : ℤ) + 1) =
      if h : l.val + 1 < m then A k ⟨l.val + 1, h⟩ else 0 := by
  rw [entryOrZero_def]
  split_ifs with h1 h2 h2
  · congr 2
  · omega
  · exfalso
    exact h1 ⟨Int.natCast_nonneg _, by exact_mod_cast k.isLt, by omega, by exact_mod_cast h2⟩
  · rfl

lemma entryOrZero_fin_sub_one_right {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (k : Fin n) (l : Fin m) :
    entryOrZero A (k : ℤ) ((l : ℤ) - 1) =
      if h : 0 < l.val then A k ⟨l.val - 1, by omega⟩ else 0 := by
  rw [entryOrZero_def]
  split_ifs with h1 h2 h2
  · exact congrArg (A k) (Fin.ext (by dsimp only; omega))
  · omega
  · exfalso
    exact h1 ⟨Int.natCast_nonneg _, by exact_mod_cast k.isLt, by omega, by omega⟩
  · rfl

lemma entryOrZero_fin_add_one_left {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (k : Fin n) (l : Fin m) :
    entryOrZero A ((k : ℤ) + 1) (l : ℤ) =
      if h : k.val + 1 < n then A ⟨k.val + 1, h⟩ l else 0 := by
  rw [entryOrZero_def]
  split_ifs with h1 h2 h2
  · congr 2
  · omega
  · exfalso
    exact h1 ⟨by omega, by exact_mod_cast h2, Int.natCast_nonneg _, by exact_mod_cast l.isLt⟩
  · rfl

lemma entryOrZero_fin_sub_one_left {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (k : Fin n) (l : Fin m) :
    entryOrZero A ((k : ℤ) - 1) (l : ℤ) =
      if h : 0 < k.val then A ⟨k.val - 1, by omega⟩ l else 0 := by
  rw [entryOrZero_def]
  split_ifs with h1 h2 h2
  · exact congrArg (fun r ↦ A r l) (Fin.ext (by dsimp only; omega))
  · omega
  · exfalso
    exact h1 ⟨by omega, by omega, Int.natCast_nonneg _, by exact_mod_cast l.isLt⟩
  · rfl

private lemma sum_fin_succ_pair {N : ℕ} (f : Fin N → ℝ) :
    ∑ i : Fin N, (if h : i.val + 1 < N then f i * f ⟨i.val + 1, h⟩ else 0) =
      ∑ i : Fin N, if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ * f i else 0 := by
  induction N with
  | zero => simp
  | succ N _ =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : ¬((Fin.last N : Fin (N + 1)).val + 1 < N + 1) := by simp
    have hzero : ¬(0 < (0 : Fin (N + 1)).val) := by simp
    simp only [hlast, hzero, ↓reduceDIte, add_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : i.castSucc.val + 1 < N + 1 := by simp [Fin.val_castSucc]
    have hi2 : 0 < i.succ.val := by simp
    simp only [hi1, hi2, ↓reduceDIte]
    have h1 : (⟨i.castSucc.val + 1, hi1⟩ : Fin (N + 1)) = i.succ := by
      ext; simp [Fin.val_castSucc, Fin.val_succ]
    have h2 : (⟨i.succ.val - 1, by omega⟩ : Fin (N + 1)) = i.castSucc := by
      ext; simp [Fin.val_castSucc, Fin.val_succ]
    rw [h1, h2, mul_comm]

/-- Expansion of `measureOfEffectiveness A` as the sum over adjacent horizontal and vertical
matrix pairs `(A k l) * (A k (l + 1))` and `(A k l) * (A (k + 1) l)`. -/
theorem measureOfEffectiveness_eq_adjacent_sum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    measureOfEffectiveness A =
      (∑ k : Fin n, ∑ l : Fin m,
        if h : l.val + 1 < m then A k l * A k ⟨l.val + 1, h⟩ else 0) +
      (∑ k : Fin n, ∑ l : Fin m,
        if h : k.val + 1 < n then A k l * A ⟨k.val + 1, h⟩ l else 0) := by
  rw [measureOfEffectiveness_def]
  have hcol : ∀ k : Fin n,
      (∑ l : Fin m, A k l * (entryOrZero A k ((l : ℤ) + 1) + entryOrZero A k ((l : ℤ) - 1))) =
        2 * ∑ l : Fin m, if h : l.val + 1 < m then A k l * A k ⟨l.val + 1, h⟩ else 0 := by
    intro k
    have hm1 : ∀ l : Fin m, A k l * entryOrZero A k ((l : ℤ) + 1) =
        if h : l.val + 1 < m then A k l * A k ⟨l.val + 1, h⟩ else 0 := fun l ↦ by
      rw [entryOrZero_fin_add_one_right]; split_ifs <;> ring
    have hm2 : ∀ l : Fin m, A k l * entryOrZero A k ((l : ℤ) - 1) =
        if h : 0 < l.val then A k ⟨l.val - 1, by omega⟩ * A k l else 0 := fun l ↦ by
      rw [entryOrZero_fin_sub_one_right]; split_ifs <;> ring
    simp_rw [mul_add, Finset.sum_add_distrib, hm1, hm2, ← sum_fin_succ_pair (fun l ↦ A k l)]
    ring
  have hrow : ∀ l : Fin m,
      (∑ k : Fin n, A k l * (entryOrZero A ((k : ℤ) + 1) l + entryOrZero A ((k : ℤ) - 1) l)) =
        2 * ∑ k : Fin n, if h : k.val + 1 < n then A k l * A ⟨k.val + 1, h⟩ l else 0 := by
    intro l
    have hm1 : ∀ k : Fin n, A k l * entryOrZero A ((k : ℤ) + 1) l =
        if h : k.val + 1 < n then A k l * A ⟨k.val + 1, h⟩ l else 0 := fun k ↦ by
      rw [entryOrZero_fin_add_one_left]; split_ifs <;> ring
    have hm2 : ∀ k : Fin n, A k l * entryOrZero A ((k : ℤ) - 1) l =
        if h : 0 < k.val then A ⟨k.val - 1, by omega⟩ l * A k l else 0 := fun k ↦ by
      rw [entryOrZero_fin_sub_one_left]; split_ifs <;> ring
    simp_rw [mul_add, Finset.sum_add_distrib, hm1, hm2, ← sum_fin_succ_pair (fun k ↦ A k l)]
    ring
  simp_rw [hcol]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k l ↦ A k l * (entryOrZero A ((k : ℤ) + 1) l + entryOrZero A ((k : ℤ) - 1) l))]
  simp_rw [hrow]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun l k ↦ if h : k.val + 1 < n then A k l * A ⟨k.val + 1, h⟩ l else 0)]
  ring

/-- Maximum achievable Measure of Effectiveness over row and column permutations. -/
noncomputable def maxEffectiveness {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  sSup (Set.range fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) ↦
    measureOfEffectiveness (reorderMatrix A σ.1 σ.2))

lemma maxEffectiveness_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    maxEffectiveness A =
      sSup (Set.range fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) ↦
        measureOfEffectiveness (reorderMatrix A σ.1 σ.2)) := by
  rfl

/-- Optimality predicate for uncoordinated Measure of Effectiveness maximization. -/
def IsOptimalEffectivenessSeriation {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) : Prop :=
  ∀ τr : Equiv.Perm (Fin n), ∀ τc : Equiv.Perm (Fin m),
    measureOfEffectiveness (reorderMatrix A τr τc) ≤
      measureOfEffectiveness (reorderMatrix A σr σc)

lemma isOptimalEffectivenessSeriation_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalEffectivenessSeriation A σr σc ↔
      ∀ τr : Equiv.Perm (Fin n), ∀ τc : Equiv.Perm (Fin m),
        measureOfEffectiveness (reorderMatrix A τr τc) ≤
          measureOfEffectiveness (reorderMatrix A σr σc) :=
  Iff.rfl

theorem le_maxEffectiveness {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    measureOfEffectiveness (reorderMatrix A σr σc) ≤ maxEffectiveness A := by
  rw [maxEffectiveness_def]
  apply le_csSup
  · exact (Finset.univ.image (fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) ↦
      measureOfEffectiveness (reorderMatrix A σ.1 σ.2))).bddAbove.mono (by simp)
  · exact ⟨(σr, σc), rfl⟩

theorem exists_isOptimalEffectivenessSeriation {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ σr : Equiv.Perm (Fin n), ∃ σc : Equiv.Perm (Fin m),
      IsOptimalEffectivenessSeriation A σr σc ∧
        measureOfEffectiveness (reorderMatrix A σr σc) = maxEffectiveness A := by
  classical
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin m))).Nonempty :=
    ⟨(1, 1), Finset.mem_univ _⟩
  obtain ⟨⟨σr, σc⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) ↦
      measureOfEffectiveness (reorderMatrix A σ.1 σ.2)) hne
  have hopt : IsOptimalEffectivenessSeriation A σr σc :=
    fun τr τc ↦ hmax (τr, τc) (Finset.mem_univ _)
  refine ⟨σr, σc, hopt, le_antisymm (le_maxEffectiveness A σr σc) ?_⟩
  rw [maxEffectiveness_def]
  exact csSup_le ⟨measureOfEffectiveness (reorderMatrix A 1 1), (1, 1), rfl⟩
    fun _ ⟨⟨τr, τc⟩, h⟩ ↦ h ▸ hopt τr τc

/-- Maximum achievable Measure of Effectiveness under coordinated permutations (`σr = σc`). -/
noncomputable def maxCoordEffectiveness {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (Set.range fun σ : Equiv.Perm (Fin n) ↦
    measureOfEffectiveness (reorderMatrix A σ σ))

lemma maxCoordEffectiveness_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    maxCoordEffectiveness A =
      sSup (Set.range fun σ : Equiv.Perm (Fin n) ↦
        measureOfEffectiveness (reorderMatrix A σ σ)) := by
  rfl

/-- Optimality predicate for coordinated Measure of Effectiveness maximization (`σr = σc`). -/
def IsOptimalCoordEffectivenessSeriation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin n),
    measureOfEffectiveness (reorderMatrix A τ τ) ≤
      measureOfEffectiveness (reorderMatrix A σ σ)

lemma isOptimalCoordEffectivenessSeriation_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordEffectivenessSeriation A σ ↔
      ∀ τ : Equiv.Perm (Fin n),
        measureOfEffectiveness (reorderMatrix A τ τ) ≤
          measureOfEffectiveness (reorderMatrix A σ σ) :=
  Iff.rfl

theorem le_maxCoordEffectiveness {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    measureOfEffectiveness (reorderMatrix A σ σ) ≤ maxCoordEffectiveness A := by
  rw [maxCoordEffectiveness_def]
  apply le_csSup
  · exact (Finset.univ.image (fun τ : Equiv.Perm (Fin n) ↦
      measureOfEffectiveness (reorderMatrix A τ τ))).bddAbove.mono (by simp)
  · exact ⟨σ, rfl⟩

theorem exists_isOptimalCoordEffectivenessSeriation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      IsOptimalCoordEffectivenessSeriation A σ ∧
        measureOfEffectiveness (reorderMatrix A σ σ) = maxCoordEffectiveness A := by
  classical
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun τ : Equiv.Perm (Fin n) ↦ measureOfEffectiveness (reorderMatrix A τ τ)) hne
  have hopt : IsOptimalCoordEffectivenessSeriation A σ :=
    fun τ ↦ hmax τ (Finset.mem_univ _)
  refine ⟨σ, hopt, le_antisymm (le_maxCoordEffectiveness A σ) ?_⟩
  rw [maxCoordEffectiveness_def]
  exact csSup_le ⟨measureOfEffectiveness (reorderMatrix A 1 1), 1, rfl⟩
    fun _ ⟨τ, h⟩ ↦ h ▸ hopt τ

end HomogeneityAndEffectiveness

/-! ### Matrix extrema and normalization transformations -/

section Normalization

/-- Minimum entry of a matrix over `Fin n × Fin m` (returning `0` if empty). -/
noncomputable def minEntry {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  if h : 0 < n ∧ 0 < m then
    (Finset.univ : Finset (Fin n × Fin m)).inf'
      ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩ (fun ij ↦ A ij.1 ij.2)
  else 0

lemma minEntry_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    minEntry A =
      if h : 0 < n ∧ 0 < m then
        (Finset.univ : Finset (Fin n × Fin m)).inf'
          ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩ (fun ij ↦ A ij.1 ij.2)
      else 0 := by
  rfl

/-- Maximum entry of a matrix over `Fin n × Fin m` (returning `0` if empty). -/
noncomputable def maxEntry {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  if h : 0 < n ∧ 0 < m then
    (Finset.univ : Finset (Fin n × Fin m)).sup'
      ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩ (fun ij ↦ A ij.1 ij.2)
  else 0

lemma maxEntry_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    maxEntry A =
      if h : 0 < n ∧ 0 < m then
        (Finset.univ : Finset (Fin n × Fin m)).sup'
          ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩ (fun ij ↦ A ij.1 ij.2)
      else 0 := by
  rfl

theorem minEntry_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    minEntry A ≤ A i j := by
  rw [minEntry_def]
  split_ifs with h
  · exact Finset.inf'_le (fun ij : Fin n × Fin m ↦ A ij.1 ij.2) (Finset.mem_univ (i, j))
  · exact absurd ⟨hn, hm⟩ h

theorem le_maxEntry {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    A i j ≤ maxEntry A := by
  rw [maxEntry_def]
  split_ifs with h
  · exact Finset.le_sup' (fun ij : Fin n × Fin m ↦ A ij.1 ij.2) (Finset.mem_univ (i, j))
  · exact absurd ⟨hn, hm⟩ h

theorem minEntry_le_maxEntry {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    minEntry A ≤ maxEntry A :=
  (minEntry_le hn hm A ⟨0, hn⟩ ⟨0, hm⟩).trans (le_maxEntry hn hm A ⟨0, hn⟩ ⟨0, hm⟩)

/-- Entrywise shift-and-max-scale transformation
`\tilde{a}_{ij} = (a_{ij} - a_{\min}) / a_{\max}`. -/
noncomputable def paperNormalizeMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (A i j - minEntry A) / maxEntry A

lemma paperNormalizeMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    paperNormalizeMatrix A = Matrix.of fun i j ↦ (A i j - minEntry A) / maxEntry A := by
  rfl

@[simp]
lemma paperNormalizeMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    paperNormalizeMatrix A i j = (A i j - minEntry A) / maxEntry A := by
  rfl

/-- Standard min-max normalization `(a_{ij} - a_{\min}) / (a_{\max} - a_{\min})` mapping any
non-constant matrix into `[0, 1]`. -/
noncomputable def minmaxNormalizeMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (A i j - minEntry A) / (maxEntry A - minEntry A)

lemma minmaxNormalizeMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    minmaxNormalizeMatrix A =
      Matrix.of fun i j ↦ (A i j - minEntry A) / (maxEntry A - minEntry A) := by
  rfl

@[simp]
lemma minmaxNormalizeMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    minmaxNormalizeMatrix A i j = (A i j - minEntry A) / (maxEntry A - minEntry A) := by
  rfl

end Normalization

end Papers.arxiv_2506_19821
