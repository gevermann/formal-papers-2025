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

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2506_19821.SeriationDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gavish–Graves Hamiltonian Path Models for Matrix Seriation

Formalization of the Gavish–Graves compact mixed-integer linear programming formulation for
Hamiltonian paths on complete graphs and its use in two-graph (`HPM`) and coordinated
(`CoordHPM`) matrix seriation (`heatmaps_arxiv.tex`,
`arXiv:2506.19821`, Section 3, under standard Lean axioms).

## Main declarations

- **Single-graph Gavish–Graves feasibility**: `IsGGFeasible` (`tsp:1a`–`tsp:9b` with repaired
  flow conservation `tsp:14`), `IsLiteralGGFeasible` (literal `tsp:4a` where the same outgoing
  sum appears on both sides, shown to force `t = 1` and infeasibility for `n ≠ 1`).
- **Permutation bijection**: `ggAdjOfPerm`, `ggLastOfPerm`, `ggFlowOfPerm`,
  `isGGFeasible_of_perm`, `existsUnique_perm_of_isGGFeasible`, `isGGFeasible_iff_exists_perm`,
  `ggTupleEquivPerm`, and arc-weight identity `sum_mul_ggAdjOfPerm_eq`.
- **Hamiltonian walk bridge**: `hamiltonianWalkOfPerm`, `hamiltonianWalkOfPerm_isHamiltonian`,
  `permOfHamiltonianWalk`, round-trip theorems, `permEquivHamiltonianWalk`, and
  `exists_isGGFeasible_iff_hasHamiltonianPath` on `SimpleGraph.completeGraph (Fin n)`.
- **Two-graph (`HPM`) and coordinated (`CoordHPM`) models**: `IsHPMFeasible`, `hpmObjective`,
  `permHpmObjective`, `IsHPMMinOptimal`, `IsHPMMaxOptimal`, `IsCoordHPMFeasible`,
  `coordHpmObjective`, `permCoordHpmObjective`, decomposition into independent row/column
  Hamiltonian path problems, and optimality equivalences with `Equiv.Perm`.

## Source correspondence

- `heatmaps_arxiv.tex` Section 3 (`sec:3`), equations `tsp:obj` and `tsp:1a`–`tsp:9b` with
  repaired flow conservation `tsp:14` (L564).

## Formalization Notes

- Literal `tsp:4a`–`tsp:4b` (L431–L432) write `∑ k, g^R_{ik}` on both sides instead of
  incoming flow `∑ k, g^R_{ki}` on the right-hand side (`tsp:14`), forcing `t_i = 1` for every
  `i` and rendering the literal system infeasible for `n ≠ 1`.
- Literal `tsp:1b` (L426) indexes the sum over `k ∈ M` and quantifies `∀ j ∈ N` instead of
  `ℓ ∈ M` and `∀ j ∈ M` (repaired in `tsp:11`).
-/

public section

namespace Papers.arxiv_2506_19821

open Finset

/-! ### Single-graph Gavish–Graves Hamiltonian path feasibility -/

section GavishGravesFeasibility

/-- Repaired Gavish–Graves single-graph Hamiltonian path feasibility on `n` vertices.
Here `z i k` indicates directed arc `(i, k)` (`z i i = 0`), `t i` indicates that `i` is the
last vertex in the path, and `g i k` encodes the integer flow along arc `(i, k)`. -/
def IsGGFeasible (n : ℕ) (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, z i i = 0) ∧
  (∀ i k, i ≠ k → Optimization.IsBinary (z i k)) ∧
  (∀ i, Optimization.IsBinary (t i)) ∧
  (∀ i, g i i = 0) ∧
  (∀ i k, i ≠ k → ∃ c : ℕ, g i k = (c : ℝ)) ∧
  (∀ i, (∑ k ∈ Finset.univ.erase i, z i k) + t i = 1) ∧
  (∑ i : Fin n, t i = 1) ∧
  (∀ k, ∑ i ∈ Finset.univ.erase k, z i k ≤ 1) ∧
  (∀ i, (∑ k, g k i) - (n : ℝ) * t i + 1 ≤ ∑ k, g i k) ∧
  (∀ i k, i ≠ k → g i k ≤ ((n : ℝ) - 1) * z i k) ∧
  (∀ i k, i ≠ k → z i k ≤ g i k)

lemma isGGFeasible_def (n : ℕ) (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) :
    IsGGFeasible n z t g =
      ((∀ i, z i i = 0) ∧ (∀ i k, i ≠ k → Optimization.IsBinary (z i k)) ∧
      (∀ i, Optimization.IsBinary (t i)) ∧ (∀ i, g i i = 0) ∧
      (∀ i k, i ≠ k → ∃ c : ℕ, g i k = (c : ℝ)) ∧
      (∀ i, (∑ k ∈ Finset.univ.erase i, z i k) + t i = 1) ∧
      (∑ i : Fin n, t i = 1) ∧ (∀ k, ∑ i ∈ Finset.univ.erase k, z i k ≤ 1) ∧
      (∀ i, (∑ k, g k i) - (n : ℝ) * t i + 1 ≤ ∑ k, g i k) ∧
      (∀ i k, i ≠ k → g i k ≤ ((n : ℝ) - 1) * z i k) ∧
      (∀ i k, i ≠ k → z i k ≤ g i k)) := by rfl

lemma isGGFeasible_iff (n : ℕ) (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) :
    IsGGFeasible n z t g ↔
      (∀ i, z i i = 0) ∧ (∀ i k, i ≠ k → Optimization.IsBinary (z i k)) ∧
      (∀ i, Optimization.IsBinary (t i)) ∧ (∀ i, g i i = 0) ∧
      (∀ i k, i ≠ k → ∃ c : ℕ, g i k = (c : ℝ)) ∧
      (∀ i, (∑ k ∈ Finset.univ.erase i, z i k) + t i = 1) ∧
      (∑ i : Fin n, t i = 1) ∧ (∀ k, ∑ i ∈ Finset.univ.erase k, z i k ≤ 1) ∧
      (∀ i, (∑ k, g k i) - (n : ℝ) * t i + 1 ≤ ∑ k, g i k) ∧
      (∀ i k, i ≠ k → g i k ≤ ((n : ℝ) - 1) * z i k) ∧
      (∀ i k, i ≠ k → z i k ≤ g i k) := Iff.rfl

/-- Literal single-graph Gavish–Graves feasibility where the flow inequality repeats the
outgoing sum `∑ k, g i k` on the lower-bound side as printed in the source formulation. -/
def IsLiteralGGFeasible (n : ℕ) (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, z i i = 0) ∧
  (∀ i k, i ≠ k → Optimization.IsBinary (z i k)) ∧
  (∀ i, Optimization.IsBinary (t i)) ∧
  (∀ i, g i i = 0) ∧
  (∀ i k, i ≠ k → ∃ c : ℕ, g i k = (c : ℝ)) ∧
  (∀ i, (∑ k ∈ Finset.univ.erase i, z i k) + t i = 1) ∧
  (∑ i : Fin n, t i = 1) ∧
  (∀ k, ∑ i ∈ Finset.univ.erase k, z i k ≤ 1) ∧
  (∀ i, (∑ k, g i k) - (n : ℝ) * t i + 1 ≤ ∑ k, g i k) ∧
  (∀ i k, i ≠ k → g i k ≤ ((n : ℝ) - 1) * z i k) ∧
  (∀ i k, i ≠ k → z i k ≤ g i k)

lemma isLiteralGGFeasible_def (n : ℕ) (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) :
    IsLiteralGGFeasible n z t g =
      ((∀ i, z i i = 0) ∧ (∀ i k, i ≠ k → Optimization.IsBinary (z i k)) ∧
      (∀ i, Optimization.IsBinary (t i)) ∧ (∀ i, g i i = 0) ∧
      (∀ i k, i ≠ k → ∃ c : ℕ, g i k = (c : ℝ)) ∧
      (∀ i, (∑ k ∈ Finset.univ.erase i, z i k) + t i = 1) ∧
      (∑ i : Fin n, t i = 1) ∧ (∀ k, ∑ i ∈ Finset.univ.erase k, z i k ≤ 1) ∧
      (∀ i, (∑ k, g i k) - (n : ℝ) * t i + 1 ≤ ∑ k, g i k) ∧
      (∀ i k, i ≠ k → g i k ≤ ((n : ℝ) - 1) * z i k) ∧
      (∀ i k, i ≠ k → z i k ≤ g i k)) := by rfl

lemma isLiteralGGFeasible_iff (n : ℕ) (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) :
    IsLiteralGGFeasible n z t g ↔
      (∀ i, z i i = 0) ∧ (∀ i k, i ≠ k → Optimization.IsBinary (z i k)) ∧
      (∀ i, Optimization.IsBinary (t i)) ∧ (∀ i, g i i = 0) ∧
      (∀ i k, i ≠ k → ∃ c : ℕ, g i k = (c : ℝ)) ∧
      (∀ i, (∑ k ∈ Finset.univ.erase i, z i k) + t i = 1) ∧
      (∑ i : Fin n, t i = 1) ∧ (∀ k, ∑ i ∈ Finset.univ.erase k, z i k ≤ 1) ∧
      (∀ i, (∑ k, g i k) - (n : ℝ) * t i + 1 ≤ ∑ k, g i k) ∧
      (∀ i k, i ≠ k → g i k ≤ ((n : ℝ) - 1) * z i k) ∧
      (∀ i k, i ≠ k → z i k ≤ g i k) := Iff.rfl

/-- Any feasible solution of the literal system forces `t i = 1` for every vertex `i`. -/
theorem IsLiteralGGFeasible.t_eq_one {n : ℕ} {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ}
    {g : Matrix (Fin n) (Fin n) ℝ} (h : IsLiteralGGFeasible n z t g) (i : Fin n) : t i = 1 := by
  have h1 : 1 ≤ (n : ℝ) * t i := by linarith [h.2.2.2.2.2.2.2.2.1 i]
  by_contra hne
  rw [(h.2.2.1 i).eq_zero_of_ne_one hne, mul_zero] at h1
  linarith

/-- The literal system is infeasible whenever `n ≠ 1`. -/
theorem not_isLiteralGGFeasible_of_ne_one {n : ℕ} (hn : n ≠ 1)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ) :
    ¬ IsLiteralGGFeasible n z t g := fun h ↦ by
  have hsum : (n : ℝ) = 1 := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ = ∑ i : Fin n, t i := Finset.sum_congr rfl fun i _ ↦ (h.t_eq_one i).symm
      _ = 1 := h.2.2.2.2.2.2.1
  exact hn (Nat.cast_injective (R := ℝ) (by simpa using hsum))

section Accessors

variable {n : ℕ} {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ}
  {g : Matrix (Fin n) (Fin n) ℝ}

private lemma IsGGFeasible.z_diag (h : IsGGFeasible n z t g) (i : Fin n) : z i i = 0 := h.1 i

private lemma IsGGFeasible.z_binary_all (h : IsGGFeasible n z t g) (i k : Fin n) :
    Optimization.IsBinary (z i k) := by
  by_cases hik : i = k
  · subst hik; rw [h.z_diag]; exact Optimization.isBinary_zero
  · exact h.2.1 i k hik

private lemma IsGGFeasible.z_nonneg (h : IsGGFeasible n z t g) (i k : Fin n) : 0 ≤ z i k :=
  (h.z_binary_all i k).nonneg

private lemma IsGGFeasible.t_binary (h : IsGGFeasible n z t g) (i : Fin n) :
    Optimization.IsBinary (t i) := h.2.2.1 i

private lemma IsGGFeasible.g_nonneg (h : IsGGFeasible n z t g) (i k : Fin n) : 0 ≤ g i k := by
  by_cases hik : i = k
  · subst hik; rw [h.2.2.2.1]
  · obtain ⟨c, hc⟩ := h.2.2.2.2.1 i k hik; rw [hc]; exact Nat.cast_nonneg c

/-- Feasibility forces the vertex count `n` to be positive. -/
theorem IsGGFeasible.pos (h : IsGGFeasible n z t g) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  have hsum := h.2.2.2.2.2.2.1
  simp at hsum

private lemma IsGGFeasible.g_eq_zero_of_z_eq_zero (h : IsGGFeasible n z t g) {i k : Fin n}
    (hz : z i k = 0) : g i k = 0 := by
  by_cases hik : i = k
  · subst hik; exact h.2.2.2.1 i
  · have hle := h.2.2.2.2.2.2.2.2.2.1 i k hik
    rw [hz, mul_zero] at hle
    exact le_antisymm hle (h.g_nonneg i k)

private lemma IsGGFeasible.sum_out_add_t (h : IsGGFeasible n z t g) (i : Fin n) :
    (∑ k : Fin n, z i k) + t i = 1 := by
  have hadd := Finset.add_sum_erase Finset.univ (fun k ↦ z i k) (Finset.mem_univ i)
  rw [h.z_diag i, zero_add] at hadd
  rw [← hadd]
  exact h.2.2.2.2.2.1 i

private lemma IsGGFeasible.sum_in_le (h : IsGGFeasible n z t g) (k : Fin n) :
    ∑ i : Fin n, z i k ≤ 1 := by
  have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ z i k) (Finset.mem_univ k)
  rw [h.z_diag k, zero_add] at hadd
  rw [← hadd]
  exact h.2.2.2.2.2.2.2.1 k

end Accessors

theorem not_isGGFeasible_zero (z : Matrix (Fin 0) (Fin 0) ℝ) (t : Fin 0 → ℝ)
    (g : Matrix (Fin 0) (Fin 0) ℝ) : ¬ IsGGFeasible 0 z t g :=
  fun h ↦ absurd h.pos (Nat.lt_irrefl 0)

end GavishGravesFeasibility

/-! ### Forward map from permutations and arc-weight sums -/

section PermToGG

/-- Directed successor adjacency matrix `ggAdjOfPerm σ`: entry `(i, k)` is `1` iff
`(σ i).val + 1 = (σ k).val`. -/
def ggAdjOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ if (σ i).val + 1 = (σ k).val then (1 : ℝ) else 0

lemma ggAdjOfPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ggAdjOfPerm σ = Matrix.of fun i k ↦ if (σ i).val + 1 = (σ k).val then (1 : ℝ) else 0 := by
  rfl

@[simp]
lemma ggAdjOfPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    ggAdjOfPerm σ i k = if (σ i).val + 1 = (σ k).val then (1 : ℝ) else 0 := by rfl

lemma ggAdjOfPerm_diag {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ggAdjOfPerm σ i i = 0 := by
  rw [ggAdjOfPerm_apply, ite_eq_right_iff]; intro h; omega

lemma ggAdjOfPerm_isBinary {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    Optimization.IsBinary (ggAdjOfPerm σ i k) := by
  rw [ggAdjOfPerm_apply]; exact Optimization.isBinary_ite _

lemma ggAdjOfPerm_eq_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    ggAdjOfPerm σ i k = 1 ↔ (σ i).val + 1 = (σ k).val := by
  rw [ggAdjOfPerm_apply]; split_ifs with h <;> simp [h]

/-- Last-element indicator `ggLastOfPerm σ`: entry `i` is `1` iff `(σ i).val + 1 = n`. -/
def ggLastOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  if (σ i).val + 1 = n then (1 : ℝ) else 0

lemma ggLastOfPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ggLastOfPerm σ = fun i ↦ if (σ i).val + 1 = n then (1 : ℝ) else 0 := by rfl

@[simp]
lemma ggLastOfPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ggLastOfPerm σ i = if (σ i).val + 1 = n then (1 : ℝ) else 0 := by rfl

lemma ggLastOfPerm_isBinary {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Optimization.IsBinary (ggLastOfPerm σ i) := by
  rw [ggLastOfPerm_apply]; exact Optimization.isBinary_ite _

lemma ggLastOfPerm_eq_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ggLastOfPerm σ i = 1 ↔ (σ i).val + 1 = n := by
  rw [ggLastOfPerm_apply]; split_ifs with h <;> simp [h]

/-- Integer arc-flow matrix `ggFlowOfPerm σ`: entry `(i, k)` equals `(σ i).val + 1` on path
arcs `(σ i).val + 1 = (σ k).val` and `0` elsewhere. -/
def ggFlowOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ if (σ i).val + 1 = (σ k).val then ((σ i).val + 1 : ℝ) else 0

lemma ggFlowOfPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ggFlowOfPerm σ =
      Matrix.of fun i k ↦ if (σ i).val + 1 = (σ k).val then ((σ i).val + 1 : ℝ) else 0 := by
  rfl

@[simp]
lemma ggFlowOfPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    ggFlowOfPerm σ i k = if (σ i).val + 1 = (σ k).val then ((σ i).val + 1 : ℝ) else 0 := by rfl

lemma ggFlowOfPerm_diag {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ggFlowOfPerm σ i i = 0 := by
  rw [ggFlowOfPerm_apply, ite_eq_right_iff]; intro h; omega

private lemma sum_eq_of_unique_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (f : Fin n → ℝ) :
    (∑ k : Fin n, if (σ i).val + 1 = (σ k).val then f k else 0) =
      if h : (σ i).val + 1 < n then f (σ.symm ⟨(σ i).val + 1, h⟩) else 0 := by
  split_ifs with hlt
  · set k₀ : Fin n := σ.symm ⟨(σ i).val + 1, hlt⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
    · intro k _ hk
      simp [show (σ i).val + 1 ≠ (σ k).val from
        fun heq ↦ hk (σ.injective (Fin.ext (by simp [k₀, heq])))]
    · simp
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have := (σ k).isLt; simp [show (σ i).val + 1 ≠ (σ k).val by omega]

private lemma sum_eq_of_unique_pred {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n)
    (f : Fin n → ℝ) :
    (∑ i : Fin n, if (σ i).val + 1 = (σ k).val then f i else 0) =
      if h : 0 < (σ k).val then f (σ.symm ⟨(σ k).val - 1, by omega⟩) else 0 := by
  split_ifs with hpos
  · set i₀ : Fin n := σ.symm ⟨(σ k).val - 1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · simp [show (σ i₀).val + 1 = (σ k).val by simp [i₀]; omega]
    · intro i _ hi
      simp [show (σ i).val + 1 ≠ (σ k).val from
        fun heq ↦ hi (σ.injective (Fin.ext (by simp [i₀]; omega)))]
    · simp
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [show (σ i).val + 1 ≠ (σ k).val by omega]

/-- Every permutation `σ : Equiv.Perm (Fin n)` with `0 < n` yields a feasible solution to the
Gavish–Graves system. -/
theorem isGGFeasible_of_perm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    IsGGFeasible n (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) := by
  refine ⟨ggAdjOfPerm_diag σ, fun i k _ ↦ ggAdjOfPerm_isBinary σ i k, ggLastOfPerm_isBinary σ,
    ggFlowOfPerm_diag σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k _; rw [ggFlowOfPerm_apply]; split_ifs
    · exact ⟨(σ i).val + 1, by push_cast; rfl⟩
    · exact ⟨0, by simp⟩
  · intro i
    have hadd := Finset.add_sum_erase Finset.univ (fun k ↦ ggAdjOfPerm σ i k) (Finset.mem_univ i)
    rw [ggAdjOfPerm_diag, zero_add] at hadd; rw [hadd]
    simp_rw [ggAdjOfPerm_apply]
    rw [sum_eq_of_unique_succ σ i (fun _ ↦ 1), ggLastOfPerm_apply]
    have := (σ i).isLt; split_ifs <;> first | omega | norm_num
  · set i_last : Fin n := σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [Finset.sum_eq_single i_last]
    · simp [i_last]; omega
    · intro i _ hi
      simp [show (σ i).val + 1 ≠ n from
        fun heq ↦ hi (σ.injective (Fin.ext (by simp [i_last]; omega)))]
    · simp
  · intro k
    have hadd := Finset.add_sum_erase Finset.univ (fun i ↦ ggAdjOfPerm σ i k) (Finset.mem_univ k)
    rw [ggAdjOfPerm_diag, zero_add] at hadd; rw [hadd]
    simp_rw [ggAdjOfPerm_apply]; rw [sum_eq_of_unique_pred σ k (fun _ ↦ (1 : ℝ))]
    split_ifs <;> norm_num
  · intro i
    simp_rw [ggFlowOfPerm_apply]
    rw [sum_eq_of_unique_succ σ i (fun _ ↦ ((σ i).val + 1 : ℝ)),
      sum_eq_of_unique_pred σ i (fun k ↦ ((σ k).val + 1 : ℝ)), ggLastOfPerm_apply]
    have hi := (σ i).isLt
    have hin_eq : (if h : 0 < (σ i).val then
        ((σ (σ.symm ⟨(σ i).val - 1, by omega⟩)).val + 1 : ℝ) else 0) = ((σ i).val : ℝ) := by
      split_ifs with hpos
      · simp only [Equiv.apply_symm_apply]
        exact_mod_cast (by omega : ((σ i).val - 1 : ℕ) + 1 = (σ i).val)
      · simp [show (σ i).val = 0 by omega]
    rw [hin_eq]
    by_cases hlt : (σ i).val + 1 < n
    · simp [hlt, show (σ i).val + 1 ≠ n by omega]
    · have heq : (σ i).val + 1 = n := by omega
      have hcast : ((σ i).val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
      simp only [↓reduceDIte, ↓reduceIte, heq, Nat.lt_irrefl]; linarith
  · intro i k _; rw [ggFlowOfPerm_apply, ggAdjOfPerm_apply]; split_ifs with h
    · have hk := (σ k).isLt
      have hle : ((σ i).val + 1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : _ ≤ _)
      rw [Nat.cast_sub hn, Nat.cast_one] at hle; linarith
    · simp
  · intro i k _; rw [ggAdjOfPerm_apply, ggFlowOfPerm_apply]; split_ifs
    · exact_mod_cast Nat.succ_le_succ (Nat.zero_le (σ i).val)
    · rfl

/-- Removing diagonal entries from `∑ i, ∑ k, w i k * z i k` leaves the sum unchanged whenever
`z` vanishes on the diagonal. -/
theorem sum_erase_mul_eq_sum_mul_of_diag_zero {n : ℕ} (w z : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, z i i = 0) :
    (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, w i k * z i k) =
      ∑ i : Fin n, ∑ k : Fin n, w i k * z i k := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd := Finset.add_sum_erase Finset.univ (fun k ↦ w i k * z i k) (Finset.mem_univ i)
  rw [hdiag i, mul_zero, zero_add] at hadd; exact hadd

/-- Rewriting the arc-weighted sum `∑ i, ∑ k, w i k * ggAdjOfPerm σ i k` along the ordered
path vertices `σ.symm 0, σ.symm 1, ..., σ.symm (n - 1)`. -/
theorem sum_mul_ggAdjOfPerm_eq {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, ∑ k : Fin n, w i k * ggAdjOfPerm σ i k =
      ∑ p : Fin (n - 1), w (σ.symm ⟨p.val, by omega⟩) (σ.symm ⟨p.val + 1, by omega⟩) := by
  simp_rw [ggAdjOfPerm_apply, mul_ite, mul_one, mul_zero, sum_eq_of_unique_succ σ _ (w _)]
  rw [← Equiv.sum_comp σ.symm]; simp only [Equiv.apply_symm_apply]
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    simp only [show ¬((Fin.last m : Fin (m + 1)).val + 1 < m + 1) by simp, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [show p.castSucc.val + 1 < m + 1 by simp [Fin.val_castSucc], ↓reduceDIte]; rfl

/-- Off-diagonal form of `sum_mul_ggAdjOfPerm_eq`. -/
theorem sum_erase_mul_ggAdjOfPerm_eq {n : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, w i k * ggAdjOfPerm σ i k) =
      ∑ p : Fin (n - 1), w (σ.symm ⟨p.val, by omega⟩) (σ.symm ⟨p.val + 1, by omega⟩) := by
  rw [sum_erase_mul_eq_sum_mul_of_diag_zero w (ggAdjOfPerm σ) (ggAdjOfPerm_diag σ)]
  exact sum_mul_ggAdjOfPerm_eq w σ

end PermToGG

/-! ### Exact inverse map and uniqueness from `IsGGFeasible` -/

section GGToPerm

private lemma existsUnique_eq_one_of_sum_eq_one {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hf : ∀ i, Optimization.IsBinary (f i)) (hsum : ∑ i, f i = 1) :
    ∃! i, f i = 1 := by
  classical
  have hex : ∃ i, f i = 1 := by
    by_contra hnone; push Not at hnone
    simp [fun i ↦ (hf i).eq_zero_of_ne_one (hnone i)] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra hne
  have h1 : f i₀ + ∑ j ∈ Finset.univ.erase i₀, f j = 1 := by
    rw [Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀), hsum]
  linarith [Finset.single_le_sum (fun j _ ↦ (hf j).nonneg)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)]

private lemma eq_of_eq_one_of_sum_le_one {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i ≤ 1)
    {a b : ι} (ha : f a = 1) (hb : f b = 1) : a = b := by
  classical
  by_contra hne
  have h1 : f a + ∑ j ∈ Finset.univ.erase a, f j ≤ 1 := by
    rw [Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]; exact hsum
  linarith [Finset.single_le_sum (fun j _ ↦ hf j)
    (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ b⟩)]

/-- A Gavish–Graves feasible solution selects a unique last vertex `i` with `t i = 1`. -/
theorem IsGGFeasible.existsUnique_last {n : ℕ} {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ}
    {g : Matrix (Fin n) (Fin n) ℝ} (h : IsGGFeasible n z t g) : ∃! i : Fin n, t i = 1 :=
  existsUnique_eq_one_of_sum_eq_one h.t_binary h.2.2.2.2.2.2.1

/-- At the last vertex (`t i = 1`), all outgoing arc indicators vanish. -/
theorem IsGGFeasible.out_zero_of_t_eq_one {n : ℕ} {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ}
    {g : Matrix (Fin n) (Fin n) ℝ} (h : IsGGFeasible n z t g) {i : Fin n} (hti : t i = 1)
    (k : Fin n) : z i k = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h.z_nonneg i j).mp
    (by linarith [h.sum_out_add_t i]) k (Finset.mem_univ k)

/-- At any non-last vertex (`t i = 0`), there is a unique outgoing arc `z i k = 1`. -/
theorem IsGGFeasible.existsUnique_succ_of_t_eq_zero {n : ℕ} {z : Matrix (Fin n) (Fin n) ℝ}
    {t : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ} (h : IsGGFeasible n z t g) {i : Fin n}
    (hti : t i = 0) : ∃! k : Fin n, z i k = 1 :=
  existsUnique_eq_one_of_sum_eq_one (h.z_binary_all i) (by linarith [h.sum_out_add_t i])

/-- Every vertex except the unique starting vertex has a unique predecessor in `z`. -/
theorem IsGGFeasible.existsUnique_first {n : ℕ} {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ}
    {g : Matrix (Fin n) (Fin n) ℝ} (h : IsGGFeasible n z t g) :
    ∃! k : Fin n, ∀ i : Fin n, z i k = 0 := by
  classical
  have hsum_eq : ∑ k : Fin n, ∑ i : Fin n, z i k = (n : ℝ) - 1 := by
    rw [Finset.sum_comm]
    calc ∑ i : Fin n, ∑ k : Fin n, z i k
        = ∑ i : Fin n, (1 - t i) := Finset.sum_congr rfl fun i _ ↦ by linarith [h.sum_out_add_t i]
      _ = (∑ _i : Fin n, (1 : ℝ)) - ∑ i : Fin n, t i := by rw [Finset.sum_sub_distrib]
      _ = (n : ℝ) - 1 := by simp [h.2.2.2.2.2.2.1]
  have hind : ∀ k : Fin n, ∑ i : Fin n, z i k = if ∃ i, z i k = 1 then (1 : ℝ) else 0 := by
    intro k; split_ifs with hex
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · exact hi₀
      · intro i _ hi
        exact (h.z_binary_all i k).eq_zero_of_ne_one fun hi1 ↦
          hi (eq_of_eq_one_of_sum_le_one (fun j ↦ h.z_nonneg j k) (h.sum_in_le k) hi1 hi₀)
      · simp
    · push Not at hex
      exact Finset.sum_eq_zero fun i _ ↦ (h.z_binary_all i k).eq_zero_of_ne_one (hex i)
  simp_rw [hind] at hsum_eq
  set S : Finset (Fin n) := Finset.univ.filter fun k ↦ ∃ i, z i k = 1
  have hS : (S.card : ℝ) = (n : ℝ) - 1 := by simpa [S, Finset.sum_boole] using hsum_eq
  have hSc : S.card = n - 1 := Nat.cast_injective (R := ℝ) (by
    rw [hS, Nat.cast_sub h.pos, Nat.cast_one])
  have hcompl : (Finset.univ \ S).card = 1 := by
    have hs := Finset.card_sdiff_add_card_inter Finset.univ S
    rw [Finset.univ_inter S, Finset.card_univ, Fintype.card_fin, hSc] at hs
    have hpos := h.pos; omega
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcompl
  have hmem_iff : ∀ k : Fin n, k ∈ Finset.univ \ S ↔ ∀ i, z i k = 0 := fun k ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_exists, S]
    exact ⟨fun hne i ↦ (h.z_binary_all i k).eq_zero_of_ne_one (hne i),
      fun hz i ↦ by rw [hz i]; norm_num⟩
  exact ⟨k₀, (hmem_iff k₀).mp (by rw [hk₀]; simp),
    fun k hk ↦ Finset.mem_singleton.mp (hk₀ ▸ (hmem_iff k).mpr hk)⟩

/-- Along consecutive arcs `r → s → u` with `z r s = 1` and `z s u = 1`, the flow `g` increases
strictly by at least `1`. -/
theorem IsGGFeasible.flow_strict_increase {n : ℕ} {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ}
    {g : Matrix (Fin n) (Fin n) ℝ} (h : IsGGFeasible n z t g) {r s u : Fin n}
    (hrs : z r s = 1) (hsu : z s u = 1) : g r s + 1 ≤ g s u := by
  have hts : t s = 0 := by
    linarith [Finset.single_le_sum (fun k _ ↦ h.z_nonneg s k) (Finset.mem_univ u),
      h.sum_out_add_t s, (h.t_binary s).nonneg]
  have hin : ∑ i : Fin n, g i s = g r s := by
    rw [Finset.sum_eq_single r]
    · intro i _ hi
      exact h.g_eq_zero_of_z_eq_zero ((h.z_binary_all i s).eq_zero_of_ne_one fun hi1 ↦
        hi (eq_of_eq_one_of_sum_le_one (fun j ↦ h.z_nonneg j s) (h.sum_in_le s) hi1 hrs))
    · simp
  have hout : ∑ k : Fin n, g s k = g s u := by
    have hsum_out : ∑ k : Fin n, z s k ≤ 1 := by linarith [h.sum_out_add_t s]
    rw [Finset.sum_eq_single u]
    · intro k _ hk
      exact h.g_eq_zero_of_z_eq_zero ((h.z_binary_all s k).eq_zero_of_ne_one fun hk1 ↦
        hk (eq_of_eq_one_of_sum_le_one (fun j ↦ h.z_nonneg s j) hsum_out hk1 hsu))
    · simp
  have hfc := h.2.2.2.2.2.2.2.2.1 s
  rw [hin, hout, hts, mul_zero, sub_zero] at hfc; exact hfc

section InverseConstruction

variable {n : ℕ} {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ}
  {g : Matrix (Fin n) (Fin n) ℝ}

private noncomputable def ggLastVertex (h : IsGGFeasible n z t g) : Fin n :=
  Classical.choose h.existsUnique_last.exists

private lemma ggLastVertex_t (h : IsGGFeasible n z t g) : t (ggLastVertex h) = 1 :=
  Classical.choose_spec h.existsUnique_last.exists

private lemma t_eq_one_iff_eq_ggLast (h : IsGGFeasible n z t g) (i : Fin n) :
    t i = 1 ↔ i = ggLastVertex h :=
  ⟨fun hi ↦ h.existsUnique_last.unique hi (ggLastVertex_t h), fun hi ↦ hi ▸ ggLastVertex_t h⟩

private lemma t_eq_zero_iff_ne_ggLast (h : IsGGFeasible n z t g) (i : Fin n) :
    t i = 0 ↔ i ≠ ggLastVertex h :=
  ⟨fun hi heq ↦ by rw [heq, ggLastVertex_t h] at hi; norm_num at hi,
   fun hne ↦ (h.t_binary i).eq_zero_of_ne_one fun hi1 ↦ hne ((t_eq_one_iff_eq_ggLast h i).mp hi1)⟩

private noncomputable def ggSuccMap (h : IsGGFeasible n z t g) (i : Fin n) : Fin n :=
  if hi : t i = 0 then Classical.choose (h.existsUnique_succ_of_t_eq_zero hi).exists
  else ggLastVertex h

private lemma z_ggSuccMap (h : IsGGFeasible n z t g) {i : Fin n} (hi : i ≠ ggLastVertex h) :
    z i (ggSuccMap h i) = 1 := by
  have hti : t i = 0 := (t_eq_zero_iff_ne_ggLast h i).mpr hi
  simp only [ggSuccMap, hti, ↓reduceDIte]
  exact Classical.choose_spec (h.existsUnique_succ_of_t_eq_zero hti).exists

private lemma z_eq_one_iff_ggSuccMap (h : IsGGFeasible n z t g) (i k : Fin n) :
    z i k = 1 ↔ i ≠ ggLastVertex h ∧ k = ggSuccMap h i :=
  ⟨fun hik ↦
    have hi : i ≠ ggLastVertex h := fun heq ↦ by
      rw [heq, h.out_zero_of_t_eq_one (ggLastVertex_t h) k] at hik; norm_num at hik
    ⟨hi, (h.existsUnique_succ_of_t_eq_zero
      ((t_eq_zero_iff_ne_ggLast h i).mpr hi)).unique hik (z_ggSuccMap h hi)⟩,
   fun ⟨hi, hk⟩ ↦ hk ▸ z_ggSuccMap h hi⟩

private lemma iter_flow_lower (h : IsGGFeasible n z t g) :
    ∀ k : ℕ, 1 ≤ k → ∀ x : Fin n, (∀ j < k, (ggSuccMap h)^[j] x ≠ ggLastVertex h) →
      (k : ℝ) ≤ g ((ggSuccMap h)^[k - 1] x) ((ggSuccMap h)^[k] x)
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, x, hne => by
    have hz : z x (ggSuccMap h x) = 1 := z_ggSuccMap h (hne 0 Nat.zero_lt_one)
    have hne_succ : x ≠ ggSuccMap h x := fun heq ↦ by rw [← heq, h.z_diag] at hz; norm_num at hz
    simpa [hz] using h.2.2.2.2.2.2.2.2.2.2 x (ggSuccMap h x) hne_succ
  | k + 2, _, x, hne => by
    have ih := iter_flow_lower h (k + 1) (by omega) x fun j hj ↦ hne j (by omega)
    have hz1 : z ((ggSuccMap h)^[k] x) ((ggSuccMap h)^[k + 1] x) = 1 := by
      simpa [Function.iterate_succ_apply'] using z_ggSuccMap h (hne k (by omega))
    have hz2 : z ((ggSuccMap h)^[k + 1] x) ((ggSuccMap h)^[k + 2] x) = 1 := by
      simpa [Function.iterate_succ_apply'] using z_ggSuccMap h (hne (k + 1) (by omega))
    have hstep := h.flow_strict_increase hz1 hz2
    simp only [Nat.add_sub_cancel] at ih ⊢; push_cast at ih ⊢; linarith

private lemma exists_iter_eq_ggLast (h : IsGGFeasible n z t g) (x : Fin n) :
    ∃ k < n, (ggSuccMap h)^[k] x = ggLastVertex h := by
  by_contra hnone; push Not at hnone
  have hn := h.pos
  have hlow := iter_flow_lower h n hn x hnone
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr hn
  have hz : z ((ggSuccMap h)^[n - 1] x) ((ggSuccMap h)^[n] x) = 1 := by
    have hstep : (ggSuccMap h)^[n] x = ggSuccMap h ((ggSuccMap h)^[n - 1] x) := by
      subst hm; simpa using Function.iterate_succ_apply' (ggSuccMap h) m x
    rw [hstep]; exact z_ggSuccMap h (hnone (n - 1) (by omega))
  have hne : (ggSuccMap h)^[n - 1] x ≠ (ggSuccMap h)^[n] x :=
    fun heq ↦ by rw [heq, h.z_diag] at hz; norm_num at hz
  have hup := h.2.2.2.2.2.2.2.2.2.1 _ _ hne
  rw [hz, mul_one] at hup; linarith

private noncomputable def ggDist (h : IsGGFeasible n z t g) (x : Fin n) : ℕ := by
  classical exact Nat.find (exists_iter_eq_ggLast h x)

private lemma ggDist_lt (h : IsGGFeasible n z t g) (x : Fin n) : ggDist h x < n := by
  classical
  obtain ⟨k, hk, hspec⟩ := exists_iter_eq_ggLast h x
  exact lt_of_le_of_lt (Nat.find_min' (exists_iter_eq_ggLast h x) ⟨hk, hspec⟩) hk

private lemma ggDist_spec (h : IsGGFeasible n z t g) (x : Fin n) :
    (ggSuccMap h)^[ggDist h x] x = ggLastVertex h := by
  classical exact (Nat.find_spec (exists_iter_eq_ggLast h x)).2

private lemma ggDist_eq_zero_iff (h : IsGGFeasible n z t g) (x : Fin n) :
    ggDist h x = 0 ↔ x = ggLastVertex h := by
  classical
  exact ⟨fun hd ↦ by simpa [hd] using ggDist_spec h x,
    fun hx ↦ Nat.eq_zero_of_le_zero
      (Nat.find_min' (exists_iter_eq_ggLast h x) ⟨h.pos, by simpa using hx⟩)⟩

private lemma ggDist_succ_add_one (h : IsGGFeasible n z t g) {x : Fin n}
    (hx : x ≠ ggLastVertex h) : ggDist h (ggSuccMap h x) + 1 = ggDist h x := by
  classical
  have hpos : 0 < ggDist h x := Nat.pos_of_ne_zero fun hz ↦ hx ((ggDist_eq_zero_iff h x).mp hz)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one.mpr hpos
  have hspec : (ggSuccMap h)^[ggDist h x - 1] (ggSuccMap h x) = ggLastVertex h := by
    have hstep : (ggSuccMap h)^[ggDist h x - 1] (ggSuccMap h x) =
        (ggSuccMap h)^[ggDist h x] x := by
      rw [hd, Nat.add_sub_cancel]; exact (Function.iterate_succ_apply (ggSuccMap h) d x).symm
    rw [hstep]; exact ggDist_spec h x
  have hlt := ggDist_lt h x
  have hle : ggDist h (ggSuccMap h x) ≤ ggDist h x - 1 :=
    Nat.find_min' (exists_iter_eq_ggLast h (ggSuccMap h x)) ⟨by omega, hspec⟩
  have hge : ggDist h x ≤ ggDist h (ggSuccMap h x) + 1 :=
    Nat.find_min' (exists_iter_eq_ggLast h x) ⟨by omega,
      by rw [Function.iterate_succ_apply]; exact ggDist_spec h (ggSuccMap h x)⟩
  omega

private lemma ggDist_injective_aux (h : IsGGFeasible n z t g) :
    ∀ k : ℕ, ∀ x y : Fin n, ggDist h x = k → ggDist h y = k → x = y
  | 0, x, y, hx, hy =>
    ((ggDist_eq_zero_iff h x).mp hx).trans ((ggDist_eq_zero_iff h y).mp hy).symm
  | k + 1, x, y, hx, hy => by
    have hx_ne : x ≠ ggLastVertex h :=
      fun heq ↦ by have := (ggDist_eq_zero_iff h x).mpr heq; omega
    have hy_ne : y ≠ ggLastVertex h :=
      fun heq ↦ by have := (ggDist_eq_zero_iff h y).mpr heq; omega
    have hs_eq : ggSuccMap h x = ggSuccMap h y :=
      ggDist_injective_aux h k (ggSuccMap h x) (ggSuccMap h y)
        (by have := ggDist_succ_add_one h hx_ne; omega)
        (by have := ggDist_succ_add_one h hy_ne; omega)
    exact eq_of_eq_one_of_sum_le_one (fun j ↦ h.z_nonneg j _) (h.sum_in_le _)
      (z_ggSuccMap h hx_ne) (hs_eq ▸ z_ggSuccMap h hy_ne)

private lemma ggDist_injective (h : IsGGFeasible n z t g) : Function.Injective (ggDist h) :=
  fun _ _ hxy ↦ ggDist_injective_aux h _ _ _ hxy rfl

private noncomputable def permOfFeasible (h : IsGGFeasible n z t g) : Equiv.Perm (Fin n) :=
  let posOf : Fin n → Fin n := fun x ↦ ⟨n - 1 - ggDist h x, by
    have := ggDist_lt h x; have := h.pos; omega⟩
  have hinj : Function.Injective posOf := fun x y hxy ↦ by
    have hval := congrArg Fin.val hxy; dsimp only [posOf] at hval
    have := ggDist_lt h x; have := ggDist_lt h y; have := h.pos
    exact ggDist_injective h (by omega)
  Equiv.ofBijective posOf ((Fintype.bijective_iff_injective_and_card posOf).mpr ⟨hinj, rfl⟩)

/-- Every Gavish–Graves feasible tuple `(z, t, g)` arises from a unique permutation
`σ : Equiv.Perm (Fin n)`. -/
theorem existsUnique_perm_of_isGGFeasible {n : ℕ} {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ}
    {g : Matrix (Fin n) (Fin n) ℝ} (h : IsGGFeasible n z t g) :
    ∃! σ : Equiv.Perm (Fin n),
      z = ggAdjOfPerm σ ∧ t = ggLastOfPerm σ ∧ g = ggFlowOfPerm σ := by
  set σ : Equiv.Perm (Fin n) := permOfFeasible h
  have hpos := h.pos
  have hval : ∀ x : Fin n, (σ x).val = n - 1 - ggDist h x := fun _ ↦ rfl
  have hz : z = ggAdjOfPerm σ := by
    ext i k; rw [ggAdjOfPerm_apply]
    have hi := ggDist_lt h i; have hk := ggDist_lt h k
    have hiff : z i k = 1 ↔ (σ i).val + 1 = (σ k).val := by
      rw [z_eq_one_iff_ggSuccMap h i k, hval i, hval k]
      refine ⟨fun ⟨hne, heq⟩ ↦ by have := ggDist_succ_add_one h hne; rw [← heq] at this; omega,
        fun heq ↦ ?_⟩
      have hne : i ≠ ggLastVertex h :=
        fun heqi ↦ by have := (ggDist_eq_zero_iff h i).mpr heqi; omega
      exact ⟨hne, ggDist_injective h (by have := ggDist_succ_add_one h hne; omega)⟩
    split_ifs with hcond
    · exact hiff.mpr hcond
    · exact (h.z_binary_all i k).eq_zero_of_ne_one (mt hiff.mp hcond)
  have ht : t = ggLastOfPerm σ := by
    ext i; rw [ggLastOfPerm_apply]
    have hi := ggDist_lt h i
    have hiff : t i = 1 ↔ (σ i).val + 1 = n := by
      rw [t_eq_one_iff_eq_ggLast h i, ← ggDist_eq_zero_iff h i, hval i]; omega
    split_ifs with hcond
    · exact hiff.mpr hcond
    · exact (h.t_binary i).eq_zero_of_ne_one (mt hiff.mp hcond)
  have hg : g = ggFlowOfPerm σ := by
    let v : ∀ p : ℕ, p < n → Fin n := fun p hp ↦ σ.symm ⟨p, hp⟩
    have hv_arc : ∀ p (hp : p + 1 < n), z (v p (by omega)) (v (p + 1) hp) = 1 := fun p hp ↦ by
      rw [hz, ggAdjOfPerm_eq_one_iff]; simp [v]
    have hlow : ∀ p (hp : p + 1 < n), (p + 1 : ℝ) ≤ g (v p (by omega)) (v (p + 1) hp) := by
      intro p; induction p with
      | zero =>
        intro hp; have harc := hv_arc 0 hp
        have hne : v 0 (by omega) ≠ v 1 hp :=
          fun heq ↦ by rw [heq, h.z_diag] at harc; norm_num at harc
        simpa [harc] using h.2.2.2.2.2.2.2.2.2.2 _ _ hne
      | succ p ih =>
        intro hp
        have hstep := h.flow_strict_increase (hv_arc p (by omega)) (hv_arc (p + 1) hp)
        push_cast; linarith [ih (by omega)]
    have hdiff : ∀ d p (hpd : p + d + 1 < n),
        g (v p (by omega)) (v (p + 1) (by omega)) + (d : ℝ) ≤
          g (v (p + d) (by omega)) (v (p + d + 1) hpd) := by
      intro d; induction d with
      | zero => intro p _; simp
      | succ d ih =>
        intro p hpd
        have h1 := h.flow_strict_increase (hv_arc p (by omega)) (hv_arc (p + 1) (by omega))
        have h2 := ih (p + 1) (by omega)
        have heq1 : v (p + 1 + d) (by omega) = v (p + (d + 1)) (by omega) := by
          simp only [v]; congr 1; ext; dsimp; omega
        have heq2 : v (p + 1 + d + 1) (by omega) = v (p + (d + 1) + 1) hpd := by
          simp only [v]; congr 1; ext; dsimp; omega
        rw [heq1, heq2] at h2; push_cast; linarith
    ext i k; rw [ggFlowOfPerm_apply]; split_ifs with hik
    · set p : ℕ := (σ i).val
      have hp : p + 1 < n := by rw [hik]; exact (σ k).isLt
      have hi_eq : v p (by omega) = i := by simp [v, p]
      have hk_eq : v (p + 1) hp = k := σ.injective (by simp [v, p, hik])
      have hlo := hlow p hp
      have hhi_step := hdiff (n - 2 - p) p (by omega)
      have he1 : v (p + (n - 2 - p)) (by omega) = v (n - 2) (by omega) := by
        simp only [v]; congr 1; ext; dsimp; omega
      have he2 : v (p + (n - 2 - p) + 1) (by omega) = v (n - 1) (by omega) := by
        simp only [v]; congr 1; ext; dsimp; omega
      have harc_end := hv_arc (n - 2) (by omega)
      have he3 : v (n - 2 + 1) (by omega) = v (n - 1) (by omega) := by
        simp only [v]; congr 1; ext; dsimp; omega
      rw [he3] at harc_end
      have hne_end : v (n - 2) (by omega) ≠ v (n - 1) (by omega) :=
        fun heq ↦ by rw [heq, h.z_diag] at harc_end; norm_num at harc_end
      have htop := h.2.2.2.2.2.2.2.2.2.1 _ _ hne_end
      rw [harc_end, mul_one] at htop; rw [he1, he2, hi_eq, hk_eq] at hhi_step
      rw [hi_eq, hk_eq] at hlo
      have hcast : ((n - 2 - p : ℕ) : ℝ) + ((p : ℝ) + 1) = (n : ℝ) - 1 := by
        have hc : ((n - 2 - p + (p + 1) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) :=
          congrArg Nat.cast (by omega : n - 2 - p + (p + 1) = n - 1)
        rwa [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub hpos, Nat.cast_one] at hc
      exact le_antisymm (by linarith) (by simpa [p] using hlo)
    · exact h.g_eq_zero_of_z_eq_zero
        (by rw [hz, ggAdjOfPerm_apply, ite_eq_right_iff]; exact fun h' ↦ absurd h' hik)
  refine ⟨σ, ⟨hz, ht, hg⟩, fun τ ⟨hzτ, htτ, _⟩ ↦ ?_⟩
  have hsymm : ∀ d : ℕ, d < n →
      τ.symm ⟨n - 1 - d, by omega⟩ = σ.symm ⟨n - 1 - d, by omega⟩ := by
    intro d; induction d with
    | zero =>
      intro _
      have h1 : ggLastOfPerm τ (τ.symm ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩) = 1 := by
        simp; omega
      have h2 : ggLastOfPerm σ (τ.symm ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩) = 1 := by
        rw [← ht, htτ]; exact h1
      rw [ggLastOfPerm_eq_one_iff] at h2
      exact σ.injective (Fin.ext (by simp; omega))
    | succ d ih =>
      intro hd
      set u := τ.symm ⟨n - 1 - (d + 1), by omega⟩
      set w := τ.symm ⟨n - 1 - d, by omega⟩
      have h1 : ggAdjOfPerm τ u w = 1 := by
        rw [ggAdjOfPerm_eq_one_iff]; simp only [u, w, Equiv.apply_symm_apply]; omega
      have h2 : ggAdjOfPerm σ u w = 1 := by rw [← hz, hzτ]; exact h1
      rw [ggAdjOfPerm_eq_one_iff] at h2
      have hσw : (σ w).val = n - 1 - d := by rw [ih (by omega)]; simp
      exact σ.injective (Fin.ext (by simp; omega))
  apply Equiv.symm_bijective.injective; ext k
  have hk := k.isLt
  have hfin : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
  have hsymm_k := hsymm (n - 1 - k.val) (by omega)
  rw [hfin] at hsymm_k; exact congrArg Fin.val hsymm_k

/-- Exact equivalence between Gavish–Graves feasibility and existence of a permutation `σ`, when
`0 < n`. -/
theorem isGGFeasible_iff_exists_perm {n : ℕ} (hn : 0 < n) (z : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ) :
    IsGGFeasible n z t g ↔
      ∃ σ : Equiv.Perm (Fin n), z = ggAdjOfPerm σ ∧ t = ggLastOfPerm σ ∧ g = ggFlowOfPerm σ :=
  ⟨fun h ↦ ⟨Classical.choose (existsUnique_perm_of_isGGFeasible h).exists,
      Classical.choose_spec (existsUnique_perm_of_isGGFeasible h).exists⟩,
   by rintro ⟨σ, rfl, rfl, rfl⟩; exact isGGFeasible_of_perm hn σ⟩

/-- Explicit bijection between Gavish–Graves feasible triples `(z, t, g)` and permutations
`σ : Equiv.Perm (Fin n)` for `0 < n`. -/
noncomputable def ggTupleEquivPerm {n : ℕ} (hn : 0 < n) :
    { p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ //
      IsGGFeasible n p.1 p.2.1 p.2.2 } ≃ Equiv.Perm (Fin n) where
  toFun p := Classical.choose (existsUnique_perm_of_isGGFeasible p.2).exists
  invFun σ := ⟨(ggAdjOfPerm σ, ggLastOfPerm σ, ggFlowOfPerm σ), isGGFeasible_of_perm hn σ⟩
  left_inv p := by
    obtain ⟨⟨z, t, g⟩, hp⟩ := p
    have hspec := Classical.choose_spec (existsUnique_perm_of_isGGFeasible hp).exists
    exact Subtype.ext (Prod.ext hspec.1.symm (Prod.ext hspec.2.1.symm hspec.2.2.symm))
  right_inv σ := by
    have hp := isGGFeasible_of_perm hn σ
    exact (existsUnique_perm_of_isGGFeasible hp).unique
      (Classical.choose_spec (existsUnique_perm_of_isGGFeasible hp).exists) ⟨rfl, rfl, rfl⟩

@[simp]
lemma ggTupleEquivPerm_symm_apply {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    ((ggTupleEquivPerm hn).symm σ).1 = (ggAdjOfPerm σ, ggLastOfPerm σ, ggFlowOfPerm σ) := by
  rfl

end InverseConstruction

end GGToPerm

/-! ### Bridge to `SimpleGraph.Walk.IsHamiltonian` on `completeGraph (Fin n)` -/

section HamiltonianWalkBridge

private def walkPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ (d : ℕ) (hd : d < n),
      (SimpleGraph.completeGraph (Fin n)).Walk
        (σ.symm ⟨0, Nat.zero_lt_of_lt hd⟩) (σ.symm ⟨d, hd⟩)
  | 0, _ => SimpleGraph.Walk.nil
  | d + 1, hd =>
    have hd0 : d < n := Nat.lt_of_succ_lt hd
    have hadj : (SimpleGraph.completeGraph (Fin n)).Adj
        (σ.symm ⟨d, hd0⟩) (σ.symm ⟨d + 1, hd⟩) := by
      simp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj, ne_eq,
        Equiv.apply_eq_iff_eq, Fin.ext_iff]; omega
    (walkPrefix σ d hd0).concat hadj

private lemma walkPrefix_length {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ (d : ℕ) (hd : d < n), (walkPrefix σ d hd).length = d
  | 0, _ => rfl
  | d + 1, hd => by simp [walkPrefix, walkPrefix_length σ d (Nat.lt_of_succ_lt hd)]

private lemma walkPrefix_support {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ (d : ℕ) (hd : d < n),
      (walkPrefix σ d hd).support = List.ofFn fun j : Fin (d + 1) ↦ σ.symm ⟨j.val, by omega⟩
  | 0, _ => by simp [walkPrefix]
  | d + 1, hd => by
    have ih := walkPrefix_support σ d (Nat.lt_of_succ_lt hd)
    simp only [walkPrefix, SimpleGraph.Walk.support_concat, ih]
    conv_rhs => rw [List.ofFn_succ', List.concat_eq_append]
    rfl

/-- Hamiltonian walk on `completeGraph (Fin n)` visiting vertices
`σ.symm 0, σ.symm 1, ..., σ.symm ⟨n - 1, _⟩` in sequence. -/
def hamiltonianWalkOfPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (SimpleGraph.completeGraph (Fin n)).Walk
      (σ.symm ⟨0, hn⟩) (σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :=
  walkPrefix σ (n - 1) (Nat.sub_lt hn Nat.one_pos)

theorem hamiltonianWalkOfPerm_length {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (hamiltonianWalkOfPerm hn σ).length = n - 1 :=
  walkPrefix_length σ (n - 1) (Nat.sub_lt hn Nat.one_pos)

theorem hamiltonianWalkOfPerm_support {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (hamiltonianWalkOfPerm hn σ).support = List.ofFn σ.symm := by
  have hsup := walkPrefix_support σ (n - 1) (Nat.sub_lt hn Nat.one_pos)
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [SimpleGraph.Walk.length_support, hamiltonianWalkOfPerm_length, Nat.sub_add_cancel hn,
      List.length_ofFn]
  · change (walkPrefix σ (n - 1) (Nat.sub_lt hn Nat.one_pos)).support[i]'hi1 = _
    simp only [hsup, List.getElem_ofFn]

/-- The walk `hamiltonianWalkOfPerm hn σ` is Hamiltonian in `completeGraph (Fin n)`. -/
theorem hamiltonianWalkOfPerm_isHamiltonian {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (hamiltonianWalkOfPerm hn σ).IsHamiltonian := by
  rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq]
  refine ⟨?_, by rw [hamiltonianWalkOfPerm_length, Fintype.card_fin]⟩
  rw [SimpleGraph.Walk.isPath_def, hamiltonianWalkOfPerm_support]
  exact List.nodup_ofFn.mpr σ.symm.injective

/-- Permutation sending each vertex `i : Fin n` to its `0`-indexed position along a
Hamiltonian walk `p` in `completeGraph (Fin n)`. -/
def permOfHamiltonianWalk {n : ℕ} {u v : Fin n}
    {p : (SimpleGraph.completeGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    Equiv.Perm (Fin n) :=
  hp.supportGetEquiv.symm.trans (finCongr (hp.length_support.trans (Fintype.card_fin n)))

lemma permOfHamiltonianWalk_def {n : ℕ} {u v : Fin n}
    {p : (SimpleGraph.completeGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    permOfHamiltonianWalk hp =
      hp.supportGetEquiv.symm.trans
        (finCongr (hp.length_support.trans (Fintype.card_fin n))) := by
  rfl

@[simp]
lemma permOfHamiltonianWalk_symm_apply {n : ℕ} {u v : Fin n}
    {p : (SimpleGraph.completeGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) (k : Fin n) :
    (permOfHamiltonianWalk hp).symm k =
      p.support[k.val]'(by rw [hp.length_support, Fintype.card_fin]; exact k.isLt) := by
  rw [permOfHamiltonianWalk_def]
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
    SimpleGraph.Walk.IsHamiltonian.supportGetEquiv_apply]
  rfl

/-- Extracting the permutation from `hamiltonianWalkOfPerm hn σ` recovers `σ`. -/
@[simp]
theorem permOfHamiltonianWalk_hamiltonianWalkOfPerm {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) :
    permOfHamiltonianWalk (hamiltonianWalkOfPerm_isHamiltonian hn σ) = σ := by
  apply Equiv.symm_bijective.injective; ext k; simp [hamiltonianWalkOfPerm_support]

theorem hamiltonianWalkOfPerm_permOfHamiltonianWalk_endpoints {n : ℕ} {u v : Fin n}
    {p : (SimpleGraph.completeGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    (permOfHamiltonianWalk hp).symm ⟨0, Fin.pos u⟩ = u ∧
      (permOfHamiltonianWalk hp).symm ⟨n - 1, Nat.sub_lt (Fin.pos u) Nat.one_pos⟩ = v := by
  have hlen : p.length = n - 1 := by simpa [Fintype.card_fin] using hp.length_eq
  refine ⟨by rw [permOfHamiltonianWalk_symm_apply, SimpleGraph.Walk.support_getElem_eq_getVert,
    SimpleGraph.Walk.getVert_zero], ?_⟩
  rw [permOfHamiltonianWalk_symm_apply, SimpleGraph.Walk.support_getElem_eq_getVert]
  dsimp; rw [← hlen, SimpleGraph.Walk.getVert_length]

/-- Reconstructing the Hamiltonian walk from `permOfHamiltonianWalk hp` recovers `p`. -/
theorem hamiltonianWalkOfPerm_permOfHamiltonianWalk {n : ℕ} {u v : Fin n}
    {p : (SimpleGraph.completeGraph (Fin n)).Walk u v} (hp : p.IsHamiltonian) :
    (hamiltonianWalkOfPerm (Fin.pos u) (permOfHamiltonianWalk hp)).copy
      (hamiltonianWalkOfPerm_permOfHamiltonianWalk_endpoints hp).1
      (hamiltonianWalkOfPerm_permOfHamiltonianWalk_endpoints hp).2 = p := by
  apply SimpleGraph.Walk.ext_support
  rw [SimpleGraph.Walk.support_copy, hamiltonianWalkOfPerm_support]
  refine List.ext_getElem (by rw [List.length_ofFn, hp.length_support, Fintype.card_fin])
    fun i hi1 _ ↦ ?_
  have hi : i < n := by simpa using hi1
  simp [permOfHamiltonianWalk_symm_apply hp ⟨i, hi⟩]

private lemma walk_sigma_eq {V : Type*} {G : SimpleGraph V} {P : ∀ {u v}, G.Walk u v → Prop}
    {u₁ v₁ u₂ v₂ : V} {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hcopy : p₁.copy hu hv = p₂)
    (h₁ : P p₁) (h₂ : P p₂) :
    (⟨u₁, v₁, ⟨p₁, h₁⟩⟩ : Σ u v : V, { p : G.Walk u v // P p }) = ⟨u₂, v₂, ⟨p₂, h₂⟩⟩ := by
  subst hu; subst hv; simp only [SimpleGraph.Walk.copy_rfl_rfl] at hcopy; subst hcopy; rfl

/-- Explicit bijection between `Equiv.Perm (Fin n)` and Hamiltonian walks in
`SimpleGraph.completeGraph (Fin n)` when `0 < n`. -/
noncomputable def permEquivHamiltonianWalk {n : ℕ} (hn : 0 < n) :
    Equiv.Perm (Fin n) ≃
      Σ u v : Fin n,
        { p : (SimpleGraph.completeGraph (Fin n)).Walk u v // p.IsHamiltonian } where
  toFun σ :=
    ⟨σ.symm ⟨0, hn⟩, σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩,
      ⟨hamiltonianWalkOfPerm hn σ, hamiltonianWalkOfPerm_isHamiltonian hn σ⟩⟩
  invFun w := permOfHamiltonianWalk w.2.2.2
  left_inv σ := permOfHamiltonianWalk_hamiltonianWalkOfPerm hn σ
  right_inv w := by
    rcases w with ⟨u, v, ⟨p, hp⟩⟩
    exact walk_sigma_eq (hamiltonianWalkOfPerm_permOfHamiltonianWalk_endpoints hp).1
      (hamiltonianWalkOfPerm_permOfHamiltonianWalk_endpoints hp).2
      (hamiltonianWalkOfPerm_permOfHamiltonianWalk hp)
      (hamiltonianWalkOfPerm_isHamiltonian (Fin.pos u) (permOfHamiltonianWalk hp)) hp

/-- Feasibility of the Gavish–Graves system on `n` vertices is equivalent to the existence of a
Hamiltonian path in `SimpleGraph.completeGraph (Fin n)`. -/
theorem exists_isGGFeasible_iff_hasHamiltonianPath (n : ℕ) :
    (∃ z t g, IsGGFeasible n z t g) ↔ (SimpleGraph.completeGraph (Fin n)).HasHamiltonianPath := by
  rw [SimpleGraph.hasHamiltonianPath_def]
  exact ⟨fun ⟨_, _, _, h⟩ ↦
      let ⟨σ, _⟩ := existsUnique_perm_of_isGGFeasible h
      ⟨σ.symm ⟨0, h.pos⟩, σ.symm ⟨n - 1, Nat.sub_lt h.pos Nat.one_pos⟩,
        hamiltonianWalkOfPerm h.pos σ, hamiltonianWalkOfPerm_isHamiltonian h.pos σ⟩,
    fun ⟨u, _, _, hp⟩ ↦
      let σ := permOfHamiltonianWalk hp
      ⟨ggAdjOfPerm σ, ggLastOfPerm σ, ggFlowOfPerm σ, isGGFeasible_of_perm (Fin.pos u) σ⟩⟩

end HamiltonianWalkBridge

/-! ### Two-graph (`HPM`) and coordinated (`CoordHPM`) Hamiltonian path models -/

section TwoGraphAndCoordinatedModels

/-- Feasibility of the two-graph Gavish–Graves Hamiltonian path model (`HPM`). -/
def IsHPMFeasible {n m : ℕ} (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ)
    (gR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ)
    (gC : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsGGFeasible n zR tR gR ∧ IsGGFeasible m zC tC gC

lemma isHPMFeasible_def {n m : ℕ} (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ)
    (gR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ)
    (gC : Matrix (Fin m) (Fin m) ℝ) :
    IsHPMFeasible zR tR gR zC tC gC = (IsGGFeasible n zR tR gR ∧ IsGGFeasible m zC tC gC) := by
  rfl

@[simp]
lemma isHPMFeasible_iff {n m : ℕ} (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ)
    (gR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ)
    (gC : Matrix (Fin m) (Fin m) ℝ) :
    IsHPMFeasible zR tR gR zC tC gC ↔ IsGGFeasible n zR tR gR ∧ IsGGFeasible m zC tC gC :=
  Iff.rfl

/-- Objective function of the two-graph Hamiltonian path model (`HPM`). -/
def hpmObjective {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ k : Fin n, wR i k * zR i k) + (∑ j : Fin m, ∑ l : Fin m, wC j l * zC j l)

lemma hpmObjective_def {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ)
    (wC : Matrix (Fin m) (Fin m) ℝ) (zR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) :
    hpmObjective wR wC zR zC =
      (∑ i : Fin n, ∑ k : Fin n, wR i k * zR i k) +
        (∑ j : Fin m, ∑ l : Fin m, wC j l * zC j l) := by rfl

/-- Permutation-space objective for the two-graph Hamiltonian path model (`HPM`). -/
def permHpmObjective {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) : ℝ :=
  (∑ p : Fin (n - 1), wR (σr.symm ⟨p.val, by omega⟩) (σr.symm ⟨p.val + 1, by omega⟩)) +
    (∑ q : Fin (m - 1), wC (σc.symm ⟨q.val, by omega⟩) (σc.symm ⟨q.val + 1, by omega⟩))

lemma permHpmObjective_def {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ)
    (wC : Matrix (Fin m) (Fin m) ℝ) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    permHpmObjective wR wC σr σc =
      (∑ p : Fin (n - 1), wR (σr.symm ⟨p.val, by omega⟩) (σr.symm ⟨p.val + 1, by omega⟩)) +
        (∑ q : Fin (m - 1), wC (σc.symm ⟨q.val, by omega⟩) (σc.symm ⟨q.val + 1, by omega⟩)) := by
  rfl

@[simp]
theorem hpmObjective_of_perm {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ)
    (wC : Matrix (Fin m) (Fin m) ℝ) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    hpmObjective wR wC (ggAdjOfPerm σr) (ggAdjOfPerm σc) = permHpmObjective wR wC σr σc := by
  rw [hpmObjective_def, permHpmObjective_def, sum_mul_ggAdjOfPerm_eq, sum_mul_ggAdjOfPerm_eq]

private lemma hpmObjective_neg {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ)
    (wC : Matrix (Fin m) (Fin m) ℝ) (zR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) :
    hpmObjective (-wR) (-wC) zR zC = -hpmObjective wR wC zR zC := by
  rw [hpmObjective_def, hpmObjective_def]
  simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring

theorem isHPMFeasible_iff_exists_perm {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ) :
    IsHPMFeasible zR tR gR zC tC gC ↔
      (∃ σr : Equiv.Perm (Fin n),
          zR = ggAdjOfPerm σr ∧ tR = ggLastOfPerm σr ∧ gR = ggFlowOfPerm σr) ∧
        (∃ σc : Equiv.Perm (Fin m),
          zC = ggAdjOfPerm σc ∧ tC = ggLastOfPerm σc ∧ gC = ggFlowOfPerm σc) := by
  rw [isHPMFeasible_iff, isGGFeasible_iff_exists_perm hn, isGGFeasible_iff_exists_perm hm]

theorem isHPMFeasible_iff_hasHamiltonianPath (n m : ℕ) :
    (∃ (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
        (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ),
        IsHPMFeasible zR tR gR zC tC gC) ↔
      (SimpleGraph.completeGraph (Fin n)).HasHamiltonianPath ∧
        (SimpleGraph.completeGraph (Fin m)).HasHamiltonianPath := by
  rw [← exists_isGGFeasible_iff_hasHamiltonianPath n,
    ← exists_isGGFeasible_iff_hasHamiltonianPath m]
  exact ⟨fun ⟨zR, tR, gR, zC, tC, gC, hR, hC⟩ ↦ ⟨⟨zR, tR, gR, hR⟩, ⟨zC, tC, gC, hC⟩⟩,
    fun ⟨⟨zR, tR, gR, hR⟩, ⟨zC, tC, gC, hC⟩⟩ ↦ ⟨zR, tR, gR, zC, tC, gC, hR, hC⟩⟩

/-- Minimization optimality predicate for the two-graph (`HPM`) model. -/
def IsHPMMinOptimal {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsHPMFeasible zR tR gR zC tC gC ∧
    ∀ zR' tR' gR' zC' tC' gC', IsHPMFeasible zR' tR' gR' zC' tC' gC' →
      hpmObjective wR wC zR zC ≤ hpmObjective wR wC zR' zC'

/-- Maximization optimality predicate for the two-graph (`HPM`) model. -/
def IsHPMMaxOptimal {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsHPMFeasible zR tR gR zC tC gC ∧
    ∀ zR' tR' gR' zC' tC' gC', IsHPMFeasible zR' tR' gR' zC' tC' gC' →
      hpmObjective wR wC zR' zC' ≤ hpmObjective wR wC zR zC

/-- Optimality of permutation `(σr, σc)` minimizing `permHpmObjective`. -/
def IsPermHPMMinOptimal {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) : Prop :=
  ∀ τr : Equiv.Perm (Fin n), ∀ τc : Equiv.Perm (Fin m),
    permHpmObjective wR wC σr σc ≤ permHpmObjective wR wC τr τc

/-- Optimality of permutation `(σr, σc)` maximizing `permHpmObjective`. -/
def IsPermHPMMaxOptimal {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) : Prop :=
  ∀ τr : Equiv.Perm (Fin n), ∀ τc : Equiv.Perm (Fin m),
    permHpmObjective wR wC τr τc ≤ permHpmObjective wR wC σr σc

private lemma isHPMMaxOptimal_iff_min_neg {n m : ℕ} (wR : Matrix (Fin n) (Fin n) ℝ)
    (wC : Matrix (Fin m) (Fin m) ℝ) (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ)
    (gR : Matrix (Fin n) (Fin n) ℝ) (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ)
    (gC : Matrix (Fin m) (Fin m) ℝ) :
    IsHPMMaxOptimal wR wC zR tR gR zC tC gC ↔
      IsHPMMinOptimal (-wR) (-wC) zR tR gR zC tC gC := by
  simp only [IsHPMMaxOptimal, IsHPMMinOptimal, hpmObjective_neg, neg_le_neg_iff]

/-- Minimization optimality in `(HPM)` decomposes into two independent minimum-weight Hamiltonian
path problems over `Equiv.Perm (Fin n)` and `Equiv.Perm (Fin m)`. -/
theorem isHPMMinOptimal_of_perm_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsHPMMinOptimal wR wC (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) ↔
      (∀ τr : Equiv.Perm (Fin n),
        (∑ p : Fin (n - 1), wR (σr.symm ⟨p.val, by omega⟩) (σr.symm ⟨p.val + 1, by omega⟩)) ≤
          ∑ p : Fin (n - 1), wR (τr.symm ⟨p.val, by omega⟩) (τr.symm ⟨p.val + 1, by omega⟩)) ∧
      (∀ τc : Equiv.Perm (Fin m),
        (∑ q : Fin (m - 1), wC (σc.symm ⟨q.val, by omega⟩) (σc.symm ⟨q.val + 1, by omega⟩)) ≤
          ∑ q : Fin (m - 1), wC (τc.symm ⟨q.val, by omega⟩) (τc.symm ⟨q.val + 1, by omega⟩)) := by
  have hfeas : IsHPMFeasible (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
      (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) :=
    ⟨isGGFeasible_of_perm hn σr, isGGFeasible_of_perm hm σc⟩
  constructor
  · rintro ⟨_, hmin⟩; refine ⟨fun τr ↦ ?_, fun τc ↦ ?_⟩
    · have hle := hmin (ggAdjOfPerm τr) (ggLastOfPerm τr) (ggFlowOfPerm τr)
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc)
        ⟨isGGFeasible_of_perm hn τr, isGGFeasible_of_perm hm σc⟩
      simp only [hpmObjective_of_perm, permHpmObjective_def] at hle; linarith
    · have hle := hmin (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
        (ggAdjOfPerm τc) (ggLastOfPerm τc) (ggFlowOfPerm τc)
        ⟨isGGFeasible_of_perm hn σr, isGGFeasible_of_perm hm τc⟩
      simp only [hpmObjective_of_perm, permHpmObjective_def] at hle; linarith
  · rintro ⟨hR, hC⟩; refine ⟨hfeas, fun zR' tR' gR' zC' tC' gC' h' ↦ ?_⟩
    rw [isHPMFeasible_iff_exists_perm hn hm] at h'
    obtain ⟨⟨τr, rfl, rfl, rfl⟩, ⟨τc, rfl, rfl, rfl⟩⟩ := h'
    simp only [hpmObjective_of_perm, permHpmObjective_def]; exact add_le_add (hR τr) (hC τc)

/-- Maximization optimality in `(HPM)` decomposes into two independent maximum-weight Hamiltonian
path problems over `Equiv.Perm (Fin n)` and `Equiv.Perm (Fin m)`. -/
theorem isHPMMaxOptimal_of_perm_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsHPMMaxOptimal wR wC (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) ↔
      (∀ τr : Equiv.Perm (Fin n),
        (∑ p : Fin (n - 1), wR (τr.symm ⟨p.val, by omega⟩) (τr.symm ⟨p.val + 1, by omega⟩)) ≤
          ∑ p : Fin (n - 1), wR (σr.symm ⟨p.val, by omega⟩) (σr.symm ⟨p.val + 1, by omega⟩)) ∧
      (∀ τc : Equiv.Perm (Fin m),
        (∑ q : Fin (m - 1), wC (τc.symm ⟨q.val, by omega⟩) (τc.symm ⟨q.val + 1, by omega⟩)) ≤
          ∑ q : Fin (m - 1), wC (σc.symm ⟨q.val, by omega⟩) (σc.symm ⟨q.val + 1, by omega⟩)) := by
  rw [isHPMMaxOptimal_iff_min_neg, isHPMMinOptimal_of_perm_iff hn hm]
  simp [Finset.sum_neg_distrib]

theorem isHPMMinOptimal_of_perm_iff_perm {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsHPMMinOptimal wR wC (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) ↔
      IsPermHPMMinOptimal wR wC σr σc := by
  rw [isHPMMinOptimal_of_perm_iff hn hm]
  refine ⟨fun ⟨hR, hC⟩ τr τc ↦ add_le_add (hR τr) (hC τc), fun hopt ↦ ⟨fun τr ↦ ?_, fun τc ↦ ?_⟩⟩
  · have := hopt τr σc; rw [permHpmObjective_def, permHpmObjective_def] at this; linarith
  · have := hopt σr τc; rw [permHpmObjective_def, permHpmObjective_def] at this; linarith

theorem isHPMMaxOptimal_of_perm_iff_perm {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsHPMMaxOptimal wR wC (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr)
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) ↔
      IsPermHPMMaxOptimal wR wC σr σc := by
  rw [isHPMMaxOptimal_of_perm_iff hn hm]
  refine ⟨fun ⟨hR, hC⟩ τr τc ↦ add_le_add (hR τr) (hC τc), fun hopt ↦ ⟨fun τr ↦ ?_, fun τc ↦ ?_⟩⟩
  · have := hopt τr σc; rw [permHpmObjective_def, permHpmObjective_def] at this; linarith
  · have := hopt σr τc; rw [permHpmObjective_def, permHpmObjective_def] at this; linarith

/-- Feasibility predicate for the coordinated single-permutation model (`CoordHPM`). -/
def IsCoordHPMFeasible (n : ℕ) (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsGGFeasible n z t g

lemma isCoordHPMFeasible_def (n : ℕ) (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) : IsCoordHPMFeasible n z t g = IsGGFeasible n z t g := by
  rfl

@[simp]
lemma isCoordHPMFeasible_iff (n : ℕ) (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) : IsCoordHPMFeasible n z t g ↔ IsGGFeasible n z t g :=
  Iff.rfl

/-- Objective function of the coordinated Hamiltonian path model (`CoordHPM`). -/
def coordHpmObjective {n : ℕ} (wR wC z : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ k : Fin n, (wR i k + wC i k) * z i k

lemma coordHpmObjective_def {n : ℕ} (wR wC z : Matrix (Fin n) (Fin n) ℝ) :
    coordHpmObjective wR wC z = ∑ i : Fin n, ∑ k : Fin n, (wR i k + wC i k) * z i k := by rfl

/-- Permutation-space objective of the coordinated Hamiltonian path model (`CoordHPM`). -/
def permCoordHpmObjective {n : ℕ} (wR wC : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ p : Fin (n - 1),
    (wR (σ.symm ⟨p.val, by omega⟩) (σ.symm ⟨p.val + 1, by omega⟩) +
      wC (σ.symm ⟨p.val, by omega⟩) (σ.symm ⟨p.val + 1, by omega⟩))

lemma permCoordHpmObjective_def {n : ℕ} (wR wC : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    permCoordHpmObjective wR wC σ =
      ∑ p : Fin (n - 1),
        (wR (σ.symm ⟨p.val, by omega⟩) (σ.symm ⟨p.val + 1, by omega⟩) +
          wC (σ.symm ⟨p.val, by omega⟩) (σ.symm ⟨p.val + 1, by omega⟩)) := by rfl

theorem coordHpmObjective_eq_hpmObjective {n : ℕ} (wR wC z : Matrix (Fin n) (Fin n) ℝ) :
    coordHpmObjective wR wC z = hpmObjective wR wC z z := by
  rw [coordHpmObjective_def, hpmObjective_def]; simp_rw [add_mul, Finset.sum_add_distrib]

@[simp]
theorem coordHpmObjective_of_perm {n : ℕ} (wR wC : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    coordHpmObjective wR wC (ggAdjOfPerm σ) = permCoordHpmObjective wR wC σ := by
  rw [coordHpmObjective_def, permCoordHpmObjective_def]
  exact sum_mul_ggAdjOfPerm_eq (wR + wC) σ

private lemma coordHpmObjective_neg {n : ℕ} (wR wC z : Matrix (Fin n) (Fin n) ℝ) :
    coordHpmObjective (-wR) (-wC) z = -coordHpmObjective wR wC z := by
  rw [coordHpmObjective_def, coordHpmObjective_def]
  have hterm : ∀ i k : Fin n, ((-wR) i k + (-wC) i k) * z i k = -((wR i k + wC i k) * z i k) :=
    fun _ _ ↦ by simp; ring
  simp_rw [hterm, Finset.sum_neg_distrib]

/-- Minimization optimality predicate for `CoordHPM`. -/
def IsCoordHPMMinOptimal {n : ℕ} (wR wC : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsCoordHPMFeasible n z t g ∧
    ∀ z' t' g', IsCoordHPMFeasible n z' t' g' →
      coordHpmObjective wR wC z ≤ coordHpmObjective wR wC z'

/-- Maximization optimality predicate for `CoordHPM`. -/
def IsCoordHPMMaxOptimal {n : ℕ} (wR wC : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsCoordHPMFeasible n z t g ∧
    ∀ z' t' g', IsCoordHPMFeasible n z' t' g' →
      coordHpmObjective wR wC z' ≤ coordHpmObjective wR wC z

/-- Permutation-space minimization optimality for `CoordHPM`. -/
def IsPermCoordHPMMinOptimal {n : ℕ} (wR wC : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin n), permCoordHpmObjective wR wC σ ≤ permCoordHpmObjective wR wC τ

/-- Permutation-space maximization optimality for `CoordHPM`. -/
def IsPermCoordHPMMaxOptimal {n : ℕ} (wR wC : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin n), permCoordHpmObjective wR wC τ ≤ permCoordHpmObjective wR wC σ

theorem isCoordHPMMinOptimal_of_perm_iff {n : ℕ} (hn : 0 < n)
    (wR wC : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    IsCoordHPMMinOptimal wR wC (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) ↔
      IsPermCoordHPMMinOptimal wR wC σ :=
  ⟨fun ⟨_, hmin⟩ τ ↦ by
      simpa [coordHpmObjective_of_perm] using
        hmin (ggAdjOfPerm τ) (ggLastOfPerm τ) (ggFlowOfPerm τ) (isGGFeasible_of_perm hn τ),
   fun hopt ↦ ⟨isGGFeasible_of_perm hn σ, fun z' t' g' h' ↦ by
      rw [isCoordHPMFeasible_iff, isGGFeasible_iff_exists_perm hn] at h'
      obtain ⟨τ, rfl, rfl, rfl⟩ := h'
      simpa [coordHpmObjective_of_perm] using hopt τ⟩⟩

theorem isCoordHPMMaxOptimal_of_perm_iff {n : ℕ} (hn : 0 < n)
    (wR wC : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    IsCoordHPMMaxOptimal wR wC (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) ↔
      IsPermCoordHPMMaxOptimal wR wC σ := by
  have heq : IsCoordHPMMaxOptimal wR wC (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) ↔
      IsCoordHPMMinOptimal (-wR) (-wC) (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) := by
    simp only [IsCoordHPMMaxOptimal, IsCoordHPMMinOptimal, coordHpmObjective_neg, neg_le_neg_iff]
  rw [heq, isCoordHPMMinOptimal_of_perm_iff hn]
  simp only [IsPermCoordHPMMinOptimal, IsPermCoordHPMMaxOptimal, permCoordHpmObjective_def]
  have hterm : ∀ i k : Fin n, (-wR) i k + (-wC) i k = -(wR i k + wC i k) :=
    fun _ _ ↦ by simp; ring
  simp_rw [hterm, Finset.sum_neg_distrib, neg_le_neg_iff]

theorem exists_isHPMMinOptimal {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (wR : Matrix (Fin n) (Fin n) ℝ) (wC : Matrix (Fin m) (Fin m) ℝ) :
    ∃ zR tR gR zC tC gC, IsHPMMinOptimal wR wC zR tR gR zC tC gC := by
  classical
  obtain ⟨⟨σr, σc⟩, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) ↦ permHpmObjective wR wC σ.1 σ.2)
    ⟨(1, 1), Finset.mem_univ _⟩
  exact ⟨ggAdjOfPerm σr, ggLastOfPerm σr, ggFlowOfPerm σr,
    ggAdjOfPerm σc, ggLastOfPerm σc, ggFlowOfPerm σc,
    (isHPMMinOptimal_of_perm_iff_perm hn hm wR wC σr σc).mpr fun τr τc ↦
      hmin (τr, τc) (Finset.mem_univ _)⟩

theorem exists_isCoordHPMMinOptimal {n : ℕ} (hn : 0 < n) (wR wC : Matrix (Fin n) (Fin n) ℝ) :
    ∃ z t g, IsCoordHPMMinOptimal wR wC z t g := by
  classical
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun τ : Equiv.Perm (Fin n) ↦ permCoordHpmObjective wR wC τ) ⟨1, Finset.mem_univ _⟩
  exact ⟨ggAdjOfPerm σ, ggLastOfPerm σ, ggFlowOfPerm σ,
    (isCoordHPMMinOptimal_of_perm_iff hn wR wC σ).mpr fun τ ↦ hmin τ (Finset.mem_univ _)⟩

end TwoGraphAndCoordinatedModels

end Papers.arxiv_2506_19821
