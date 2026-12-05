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

public import Papers.arxiv_2506_19821.PositionAssignment

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Position Assignment Model: Linearization 2 (`PAM_L2`)

Formalization of Section 2.2 (`Position Assignment Model: Linearization 2`) of
`heatmaps_arxiv.tex` (`arXiv:2506.19821`), establishing the exact
entrywise linearization `s_{kℓ}` of the reordered matrix `reorderMatrix A σr σc` for matrices
with entries in `[0, 1]`, the equivalence of `(PAM_L2)` and its `p`-order cone epigraph
reformulation `(ν, ρ)` with `(PAM)` and permutation-based stress seriation, the four strengthening
valid inequalities, and the coordinated square (`x = y`) specialization under standard Lean
axioms.

## Main declarations

- **Linearization 2 bounds & exactness**: `IsPAML2Bounds`, `IsPAML2Feasible`,
  `IsPAML2Bounds.eq_reorderMatrix`, `IsPAML2Bounds.nonneg`, `isPAML2Bounds_iff_eq_reorder`,
  `isPAML2Bounds_iff_eq_assignMatrixEntry`, `isPAML2Feasible_iff_eq_reorder`.
- **`(PAM_L2)` objective & optimality**: `pamL2Objective`, `pamL2Objective_eq_pamObjective`,
  `pamL2Objective_eq_totalStress`, `IsPAML2Optimal`,
  `isPAML2Optimal_iff_isOptimalStressSeriation`, `exists_isPAML2Optimal`.
- **Conic epigraph reformulation `(ν, ρ)`**: `IsPAML2EpigraphFeasible`,
  `pamL2EpigraphObjective`, `IsPAML2EpigraphOptimal`,
  `pamL2Objective_le_pamL2EpigraphObjective`, `exists_isPAML2EpigraphFeasible_eq`,
  `isPAML2EpigraphOptimal_iff_isOptimalStressSeriation`, `exists_isPAML2EpigraphOptimal`.
- **Valid strengthening inequalities**: `pamL2_valid_rowSum`, `pamL2_valid_colSum`,
  `pamL2_valid_colLower`, `pamL2_valid_colUpper`.
- **Coordinated square special case (`x = y`)**: `IsCoordPAML2Feasible`,
  `IsCoordPAML2Optimal`, `isCoordPAML2Optimal_iff_isOptimalCoordStressSeriation`,
  `exists_isCoordPAML2Optimal`, `IsCoordPAML2EpigraphFeasible`, `IsCoordPAML2EpigraphOptimal`,
  `isCoordPAML2EpigraphOptimal_iff_isOptimalCoordStressSeriation`,
  `exists_isCoordPAML2EpigraphOptimal`.

## Source correspondence

- `heatmaps_arxiv.tex` Section 2.2: continuous reordered-entry variables `s_{kℓ} ≥ 0`, big-M
  linearization bounds (`f1a:ctr5`, `f1a:ctr6`), reformulated objective (`f1a:obj`), mixed-integer
  `p`-order cone epigraph variables `ν_{kℓk'ℓ'}` and `ρ_{kℓ}` (normalizing the objective index set
  typo `k, ℓ ∈ N` to `k ∈ N, ℓ ∈ M` matching the constraint domain `∀ k ∈ N, ℓ ∈ M`), and the four
  valid strengthening inequalities (`∑_ℓ s_{kℓ}`, `∑_k s_{kℓ}`, and column-activated bounds).
-/

public section

namespace Papers.arxiv_2506_19821

open Finset

/-! ### Linearization 2 bounds (`f1a:ctr5`, `f1a:ctr6`) and exactness on `[0, 1]` -/

section PAML2Bounds

/-- Big-M indicator bounds coupling the continuous reordered-entry matrix `s` to the row and
column assignment matrices `x` and `y`:
`x i k + ∑ j, A i j * y j l - 1 ≤ s k l` and `s k l ≤ 1 - x i k + ∑ j, A i j * y j l`
for all `i, k : Fin n` and `l : Fin m`. -/
def IsPAML2Bounds {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (∀ i k : Fin n, ∀ l : Fin m, x i k + (∑ j : Fin m, A i j * y j l) - 1 ≤ s k l) ∧
    (∀ i k : Fin n, ∀ l : Fin m, s k l ≤ 1 - x i k + ∑ j : Fin m, A i j * y j l)

@[simp]
lemma isPAML2Bounds_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2Bounds A x y s ↔
      (∀ i k : Fin n, ∀ l : Fin m, x i k + (∑ j : Fin m, A i j * y j l) - 1 ≤ s k l) ∧
        (∀ i k : Fin n, ∀ l : Fin m, s k l ≤ 1 - x i k + ∑ j : Fin m, A i j * y j l) :=
  Iff.rfl

lemma IsPAML2Bounds.lower {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hs : IsPAML2Bounds A x y s)
    (i k : Fin n) (l : Fin m) :
    x i k + (∑ j : Fin m, A i j * y j l) - 1 ≤ s k l :=
  hs.1 i k l

lemma IsPAML2Bounds.upper {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hs : IsPAML2Bounds A x y s)
    (i k : Fin n) (l : Fin m) :
    s k l ≤ 1 - x i k + ∑ j : Fin m, A i j * y j l :=
  hs.2 i k l

/-- Feasibility predicate for Linearization 2 `(PAM_L2)`, combining binary assignment feasibility
`IsPAMFeasible x y`, nonnegativity `0 ≤ s k l`, and coupling bounds `IsPAML2Bounds A x y s`. -/
def IsPAML2Feasible {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  IsPAMFeasible x y ∧ (∀ k : Fin n, ∀ l : Fin m, 0 ≤ s k l) ∧ IsPAML2Bounds A x y s

@[simp]
lemma isPAML2Feasible_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2Feasible A x y s ↔
      IsPAMFeasible x y ∧ (∀ k : Fin n, ∀ l : Fin m, 0 ≤ s k l) ∧ IsPAML2Bounds A x y s :=
  Iff.rfl

lemma IsPAML2Feasible.pamFeasible {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (h : IsPAML2Feasible A x y s) :
    IsPAMFeasible x y :=
  h.1

lemma IsPAML2Feasible.nonneg {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (h : IsPAML2Feasible A x y s)
    (k : Fin n) (l : Fin m) :
    0 ≤ s k l :=
  h.2.1 k l

lemma IsPAML2Feasible.bounds {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (h : IsPAML2Feasible A x y s) :
    IsPAML2Bounds A x y s :=
  h.2.2

private lemma sum_mul_assignMatrixOfPerm_col {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σc : Equiv.Perm (Fin m)) (i : Fin n) (l : Fin m) :
    ∑ j : Fin m, A i j * assignMatrixOfPerm σc j l = A i (σc.symm l) := by
  rw [Finset.sum_eq_single (σc.symm l)]
  · simp [assignMatrixOfPerm_apply]
  · intro j _ hj
    have hne : σc j ≠ l := fun h ↦ hj (σc.symm_apply_eq.mpr h.symm).symm
    simp [assignMatrixOfPerm_apply, hne]
  · intro hmem
    exact (hmem (Finset.mem_univ (σc.symm l))).elim

private lemma sum_mul_assignMatrixOfPerm_row {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (k : Fin n) (j : Fin m) :
    ∑ i : Fin n, A i j * assignMatrixOfPerm σr i k = A (σr.symm k) j := by
  rw [Finset.sum_eq_single (σr.symm k)]
  · simp [assignMatrixOfPerm_apply]
  · intro i _ hi
    have hne : σr i ≠ k := fun h ↦ hi (σr.symm_apply_eq.mpr h.symm).symm
    simp [assignMatrixOfPerm_apply, hne]
  · intro hmem
    exact (hmem (Finset.mem_univ (σr.symm k))).elim

/-- Soundness of the `(PAM_L2)` bounds: for any permutations `(σr, σc)` (without even requiring
`A ∈ [0, 1]`), activating the lower and upper bounds at `i = σr.symm k` forces
`s = reorderMatrix A σr σc`. -/
theorem IsPAML2Bounds.eq_reorderMatrix_of_perm {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {σr : Equiv.Perm (Fin n)} {σc : Equiv.Perm (Fin m)} {s : Matrix (Fin n) (Fin m) ℝ}
    (hs : IsPAML2Bounds A (assignMatrixOfPerm σr) (assignMatrixOfPerm σc) s) :
    s = reorderMatrix A σr σc := by
  ext k l
  have hlo := hs.lower (σr.symm k) k l
  have hhi := hs.upper (σr.symm k) k l
  rw [sum_mul_assignMatrixOfPerm_col] at hlo hhi
  have hx1 : assignMatrixOfPerm σr (σr.symm k) k = 1 := by simp [assignMatrixOfPerm_apply]
  rw [hx1] at hlo hhi
  rw [reorderMatrix_apply]
  linarith

/-- Soundness of the `(PAM_L2)` bounds for arbitrary feasible assignment matrices `(x, y)`:
`s = reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix y hy)`. -/
theorem IsPAML2Bounds.eq_reorderMatrix {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ}
    (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y) (hs : IsPAML2Bounds A x y s) :
    s = reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  have hs' : IsPAML2Bounds A (assignMatrixOfPerm (permOfAssignMatrix x hx))
      (assignMatrixOfPerm (permOfAssignMatrix y hy)) s := by
    rwa [assignMatrixOfPerm_permOfAssignMatrix, assignMatrixOfPerm_permOfAssignMatrix]
  exact hs'.eq_reorderMatrix_of_perm

/-- Every matrix `s` satisfying `IsPAML2Bounds A x y s` for binary assignment matrices `(x, y)`
equals the bilinear entry expression `s k l = ∑ i, ∑ j, A i j * x i k * y j l`. -/
theorem IsPAML2Bounds.eq_assignMatrixEntry {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hxy : IsPAMFeasible x y) (hs : IsPAML2Bounds A x y s)
    (k : Fin n) (l : Fin m) :
    s k l = assignMatrixEntry A x y k l := by
  obtain ⟨hx, hy⟩ := (isPAMFeasible_iff x y).mp hxy
  rw [hs.eq_reorderMatrix hx hy, ← assignMatrixEntry_assignMatrixOfPerm,
    assignMatrixOfPerm_permOfAssignMatrix, assignMatrixOfPerm_permOfAssignMatrix]

/-- Entrywise bilinear expansion `s k l = ∑ i, ∑ j, A i j * x i k * y j l` forced by
`IsPAML2Bounds A x y s` and `IsPAMFeasible x y`. -/
theorem IsPAML2Bounds.eq_sum_mul {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hxy : IsPAMFeasible x y) (hs : IsPAML2Bounds A x y s)
    (k : Fin n) (l : Fin m) :
    s k l = ∑ i : Fin n, ∑ j : Fin m, A i j * x i k * y j l := by
  rw [hs.eq_assignMatrixEntry hxy k l, assignMatrixEntry_def]

/-- When `A` has nonnegative entries (`0 ≤ A i j`), `IsPAMFeasible x y` and
`IsPAML2Bounds A x y s` automatically entail `0 ≤ s k l`. -/
theorem IsPAML2Bounds.nonneg {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hxy : IsPAMFeasible x y) (hs : IsPAML2Bounds A x y s)
    (k : Fin n) (l : Fin m) :
    0 ≤ s k l := by
  obtain ⟨hx, hy⟩ := (isPAMFeasible_iff x y).mp hxy
  rw [hs.eq_reorderMatrix hx hy, reorderMatrix_apply]
  exact hA0 _ _

/-- Completeness of `(PAM_L2)` bounds on `[0, 1]`: when every entry of `A` lies in `[0, 1]`,
the reordered matrix `reorderMatrix A σr σc` satisfies `IsPAML2Bounds` for the permutation
assignment matrices `(assignMatrixOfPerm σr, assignMatrixOfPerm σc)`. -/
theorem isPAML2Bounds_reorderMatrix {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsPAML2Bounds A (assignMatrixOfPerm σr) (assignMatrixOfPerm σc) (reorderMatrix A σr σc) := by
  refine ⟨fun i k l ↦ ?_, fun i k l ↦ ?_⟩
  · rw [sum_mul_assignMatrixOfPerm_col, reorderMatrix_apply, assignMatrixOfPerm_apply]
    split_ifs with hik
    · subst hik
      rw [σr.symm_apply_apply]
      linarith
    · have h1 := (hA i (σc.symm l)).2
      have h2 := (hA (σr.symm k) (σc.symm l)).1
      linarith
  · rw [sum_mul_assignMatrixOfPerm_col, reorderMatrix_apply, assignMatrixOfPerm_apply]
    split_ifs with hik
    · subst hik
      rw [σr.symm_apply_apply]
      linarith
    · have h1 := (hA i (σc.symm l)).1
      have h2 := (hA (σr.symm k) (σc.symm l)).2
      linarith

/-- Key exactness theorem for Linearization 2 (`PAM_L2`) on permutation assignment matrices:
for `A` with entries in `[0, 1]`, `IsPAML2Bounds` holds if and only if
`s = reorderMatrix A σr σc`. -/
theorem isPAML2Bounds_assignMatrixOfPerm_iff_eq_reorder {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (s : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2Bounds A (assignMatrixOfPerm σr) (assignMatrixOfPerm σc) s ↔
      s = reorderMatrix A σr σc :=
  ⟨IsPAML2Bounds.eq_reorderMatrix_of_perm, fun hs ↦ hs ▸ isPAML2Bounds_reorderMatrix hA σr σc⟩

/-- Key exactness theorem for Linearization 2 (`PAM_L2`) on general binary assignment matrices:
when `x` and `y` are assignment matrices and `A` has entries in `[0, 1]`, `IsPAML2Bounds A x y s`
holds if and only if `s = reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix y hy)`. -/
theorem isPAML2Bounds_iff_eq_reorder {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y) (s : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2Bounds A x y s ↔
      s = reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  conv_lhs =>
    rw [← assignMatrixOfPerm_permOfAssignMatrix x hx,
      ← assignMatrixOfPerm_permOfAssignMatrix y hy]
  exact isPAML2Bounds_assignMatrixOfPerm_iff_eq_reorder hA _ _ s

/-- Exact bilinear characterization of `IsPAML2Bounds`: when `IsPAMFeasible x y` and `A` has
entries in `[0, 1]`, `IsPAML2Bounds A x y s` holds if and only if
`∀ k l, s k l = ∑ i, ∑ j, A i j * x i k * y j l`. -/
theorem isPAML2Bounds_iff_eq_assignMatrixEntry {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    (hxy : IsPAMFeasible x y) (s : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2Bounds A x y s ↔ ∀ k l, s k l = ∑ i, ∑ j, A i j * x i k * y j l := by
  obtain ⟨hx, hy⟩ := (isPAMFeasible_iff x y).mp hxy
  rw [isPAML2Bounds_iff_eq_reorder hA hx hy]
  constructor
  · intro hs k l
    rw [hs, ← assignMatrixEntry_assignMatrixOfPerm, assignMatrixOfPerm_permOfAssignMatrix,
      assignMatrixOfPerm_permOfAssignMatrix, assignMatrixEntry_def]
  · intro hs
    ext k l
    rw [hs k l, ← assignMatrixEntry_def]
    conv_lhs =>
      rw [← assignMatrixOfPerm_permOfAssignMatrix x hx,
        ← assignMatrixOfPerm_permOfAssignMatrix y hy]
    exact assignMatrixEntry_assignMatrixOfPerm A _ _ k l

/-- Exact characterization of full `(PAM_L2)` feasibility on `[0, 1]`: `IsPAML2Feasible A x y s`
holds if and only if `x` and `y` are binary assignment matrices and `s` is the reordered matrix
induced by `(x, y)` (nonnegativity `0 ≤ s k l` is automatically satisfied). -/
theorem isPAML2Feasible_iff_eq_reorder {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2Feasible A x y s ↔
      ∃ (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y),
        s = reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  rw [isPAML2Feasible_iff]
  constructor
  · rintro ⟨hxy, -, hs⟩
    obtain ⟨hx, hy⟩ := (isPAMFeasible_iff x y).mp hxy
    exact ⟨hx, hy, hs.eq_reorderMatrix hx hy⟩
  · rintro ⟨hx, hy, rfl⟩
    have hxy : IsPAMFeasible x y := (isPAMFeasible_iff x y).mpr ⟨hx, hy⟩
    have hs : IsPAML2Bounds A x y
        (reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix y hy)) :=
      (isPAML2Bounds_iff_eq_reorder hA hx hy _).mpr rfl
    exact ⟨hxy, fun k l ↦ by rw [reorderMatrix_apply]; exact (hA _ _).1, hs⟩

theorem isPAML2Feasible_assignMatrixOfPerm_reorderMatrix {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsPAML2Feasible A (assignMatrixOfPerm σr) (assignMatrixOfPerm σc)
      (reorderMatrix A σr σc) :=
  (isPAML2Feasible_iff _ _ _ _).mpr
    ⟨(isPAMFeasible_iff _ _).mpr
      ⟨isAssignmentMatrix_assignMatrixOfPerm σr, isAssignmentMatrix_assignMatrixOfPerm σc⟩,
      fun _ _ ↦ by rw [reorderMatrix_apply]; exact (hA _ _).1,
      isPAML2Bounds_reorderMatrix hA σr σc⟩

end PAML2Bounds

/-! ### `(PAM_L2)` objective and equivalence with `(PAM)` and `totalStress` -/

section PAML2Objective

/-- Objective function of `(PAM_L2)`:
`∑ k, ∑ l, ∑ kl' ∈ N (k, l), |s k l - s kl'.1 kl'.2| ^ p`. -/
noncomputable def pamL2Objective {n m : ℕ}
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin m, ∑ kl' ∈ N (k, l), |s k l - s kl'.1 kl'.2| ^ p

lemma pamL2Objective_def {n m : ℕ}
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) :
    pamL2Objective N p s =
      ∑ k : Fin n, ∑ l : Fin m, ∑ kl' ∈ N (k, l), |s k l - s kl'.1 kl'.2| ^ p := by
  rfl

theorem pamL2Objective_nonneg {n m : ℕ}
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ pamL2Objective N p s := by
  rw [pamL2Objective_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

@[simp]
theorem pamL2Objective_reorderMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    pamL2Objective N p (reorderMatrix A σr σc) = totalStress A N p σr σc := by
  rw [pamL2Objective_def, totalStress_eq_reordered]

/-- For any `(x, y, s)` satisfying `IsPAMFeasible x y` and `IsPAML2Bounds A x y s`, the `(PAM_L2)`
objective equals the nonlinear `(PAM)` objective `pamObjective A N p x y`. -/
theorem pamL2Objective_eq_pamObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hxy : IsPAMFeasible x y) (hs : IsPAML2Bounds A x y s) :
    pamL2Objective N p s = pamObjective A N p x y := by
  rw [pamL2Objective_def, pamObjective_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun kl' _ ↦ ?_
  rw [hs.eq_sum_mul hxy k l, hs.eq_sum_mul hxy kl'.1 kl'.2]

/-- For any feasible `(PAM_L2)` solution `(x, y, s)`, `pamL2Objective N p s` equals the total
stress of the induced permutations. -/
theorem pamL2Objective_eq_totalStress {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ}
    (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y) (hs : IsPAML2Bounds A x y s) :
    pamL2Objective N p s =
      totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  rw [hs.eq_reorderMatrix hx hy, pamL2Objective_reorderMatrix]

/-- Optimality predicate for Linearization 2 `(PAM_L2)`. -/
def IsPAML2Optimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  IsPAML2Feasible A x y s ∧
    ∀ x' y' s', IsPAML2Feasible A x' y' s' → pamL2Objective N p s ≤ pamL2Objective N p s'

lemma isPAML2Optimal_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2Optimal A N p x y s ↔
      IsPAML2Feasible A x y s ∧
        ∀ x' y' s', IsPAML2Feasible A x' y' s' →
          pamL2Objective N p s ≤ pamL2Objective N p s' :=
  Iff.rfl

/-- Exact equivalence between `(PAM_L2)` optimality and `(PAM)` optimality when `A` has entries
in `[0, 1]`. -/
theorem isPAML2Optimal_iff_isPAMOptimal {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2Optimal A N p x y s ↔
      IsPAML2Feasible A x y s ∧ IsPAMOptimal A N p x y ∧
        pamL2Objective N p s = pamObjective A N p x y := by
  rw [isPAML2Optimal_iff, isPAMOptimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    have heq := pamL2Objective_eq_pamObjective A N p hfeas.pamFeasible hfeas.bounds
    refine ⟨hfeas, ⟨hfeas.pamFeasible, fun x' y' hxy' ↦ ?_⟩, heq⟩
    obtain ⟨hx', hy'⟩ := (isPAMFeasible_iff x' y').mp hxy'
    let s' := reorderMatrix A (permOfAssignMatrix x' hx') (permOfAssignMatrix y' hy')
    have hfeas' : IsPAML2Feasible A x' y' s' :=
      (isPAML2Feasible_iff_eq_reorder hA x' y' s').mpr ⟨hx', hy', rfl⟩
    rw [← heq, ← pamL2Objective_eq_pamObjective A N p hxy' hfeas'.bounds]
    exact hopt x' y' s' hfeas'
  · rintro ⟨hfeas, ⟨-, hopt⟩, heq⟩
    refine ⟨hfeas, fun x' y' s' hfeas' ↦ ?_⟩
    rw [heq, pamL2Objective_eq_pamObjective A N p hfeas'.pamFeasible hfeas'.bounds]
    exact hopt x' y' hfeas'.pamFeasible

/-- Exact equivalence between `(PAM_L2)` optimality and optimal stress seriation for matrices
with entries in `[0, 1]`. -/
theorem isPAML2Optimal_iff_isOptimalStressSeriation {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2Optimal A N p x y s ↔
      ∃ (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y),
        s = reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) ∧
        IsOptimalStressSeriation A N p (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) ∧
        pamL2Objective N p s =
          totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  rw [isPAML2Optimal_iff_isPAMOptimal hA]
  constructor
  · rintro ⟨hfeas, hopt, heq⟩
    obtain ⟨hx, hy, hs⟩ := (isPAML2Feasible_iff_eq_reorder hA x y s).mp hfeas
    obtain ⟨_, _, hser⟩ := (isPAMOptimal_iff_isOptimalStressSeriation A N p x y).mp hopt
    exact ⟨hx, hy, hs, hser, heq.trans (pamObjective_eq_totalStress A N p hx hy)⟩
  · rintro ⟨hx, hy, hs, hser, heq⟩
    have hfeas : IsPAML2Feasible A x y s :=
      (isPAML2Feasible_iff_eq_reorder hA x y s).mpr ⟨hx, hy, hs⟩
    exact ⟨hfeas, (isPAMOptimal_iff_isOptimalStressSeriation A N p x y).mpr ⟨hx, hy, hser⟩,
      heq.trans (pamObjective_eq_totalStress A N p hx hy).symm⟩

theorem exists_isPAML2Optimal {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) :
    ∃ x y s, IsPAML2Optimal A N p x y s := by
  obtain ⟨σr, σc, hopt, -⟩ := exists_isOptimalStressSeriation A N p
  refine ⟨assignMatrixOfPerm σr, assignMatrixOfPerm σc, reorderMatrix A σr σc,
    (isPAML2Optimal_iff_isOptimalStressSeriation hA N p _ _ _).mpr
      ⟨isAssignmentMatrix_assignMatrixOfPerm σr, isAssignmentMatrix_assignMatrixOfPerm σc,
        ?_, ?_, ?_⟩⟩
  · simp only [permOfAssignMatrix_assignMatrixOfPerm]
  · simpa only [permOfAssignMatrix_assignMatrixOfPerm] using hopt
  · simp only [permOfAssignMatrix_assignMatrixOfPerm, pamL2Objective_reorderMatrix]

end PAML2Objective

/-! ### Conic epigraph reformulation `(ν, ρ)` of `(PAM_L2)` -/

section PAML2Epigraph

/-- Feasibility predicate for the mixed-integer `p`-order cone epigraph reformulation of
`(PAM_L2)` introducing `ν : Fin n → Fin m → Fin n → Fin m → ℝ` and
`ρ : Matrix (Fin n) (Fin m) ℝ` (`s_{kℓ} - s_{k'ℓ'} ≤ ν_{kℓk'ℓ'}`,
`s_{k'ℓ'} - s_{kℓ} ≤ ν_{kℓk'ℓ'}`, and `∑_{(k', ℓ') ∈ N_{kℓ}} ν_{kℓk'ℓ'}^p ≤ ρ_{kℓ}`). -/
def IsPAML2EpigraphFeasible {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) (ν : Fin n → Fin m → Fin n → Fin m → ℝ)
    (ρ : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  IsPAML2Feasible A x y s ∧
    (∀ k : Fin n, ∀ l : Fin m, ∀ k' : Fin n, ∀ l' : Fin m, (k', l') ∈ N (k, l) →
      s k l - s k' l' ≤ ν k l k' l') ∧
    (∀ k : Fin n, ∀ l : Fin m, ∀ k' : Fin n, ∀ l' : Fin m, (k', l') ∈ N (k, l) →
      s k' l' - s k l ≤ ν k l k' l') ∧
    (∀ k : Fin n, ∀ l : Fin m, ∑ kl' ∈ N (k, l), (ν k l kl'.1 kl'.2) ^ p ≤ ρ k l)

lemma isPAML2EpigraphFeasible_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) (ν : Fin n → Fin m → Fin n → Fin m → ℝ)
    (ρ : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2EpigraphFeasible A N p x y s ν ρ ↔
      IsPAML2Feasible A x y s ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) → s k l - s k' l' ≤ ν k l k' l') ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) → s k' l' - s k l ≤ ν k l k' l') ∧
        (∀ k l, ∑ kl' ∈ N (k, l), (ν k l kl'.1 kl'.2) ^ p ≤ ρ k l) :=
  Iff.rfl

lemma IsPAML2EpigraphFeasible.pamL2Feasible {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {N : Fin n × Fin m → Finset (Fin n × Fin m)} {p : ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} {ν : Fin n → Fin m → Fin n → Fin m → ℝ}
    {ρ : Matrix (Fin n) (Fin m) ℝ}
    (h : IsPAML2EpigraphFeasible A N p x y s ν ρ) : IsPAML2Feasible A x y s :=
  h.1

/-- Objective function `∑ k : Fin n, ∑ l : Fin m, ρ k l` of the conic epigraph reformulation of
`(PAM_L2)` (summing over all row positions `k : Fin n` and column positions `l : Fin m`,
matching the domain of `ρ_{kℓ}`). -/
def pamL2EpigraphObjective {n m : ℕ} (ρ : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin m, ρ k l

lemma pamL2EpigraphObjective_def {n m : ℕ} (ρ : Matrix (Fin n) (Fin m) ℝ) :
    pamL2EpigraphObjective ρ = ∑ k : Fin n, ∑ l : Fin m, ρ k l := by
  rfl

/-- Optimality predicate for the conic epigraph reformulation of `(PAM_L2)`. -/
def IsPAML2EpigraphOptimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) (ν : Fin n → Fin m → Fin n → Fin m → ℝ)
    (ρ : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  IsPAML2EpigraphFeasible A N p x y s ν ρ ∧
    ∀ x' y' s' ν' ρ', IsPAML2EpigraphFeasible A N p x' y' s' ν' ρ' →
      pamL2EpigraphObjective ρ ≤ pamL2EpigraphObjective ρ'

lemma isPAML2EpigraphOptimal_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) (ν : Fin n → Fin m → Fin n → Fin m → ℝ)
    (ρ : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2EpigraphOptimal A N p x y s ν ρ ↔
      IsPAML2EpigraphFeasible A N p x y s ν ρ ∧
        ∀ x' y' s' ν' ρ', IsPAML2EpigraphFeasible A N p x' y' s' ν' ρ' →
          pamL2EpigraphObjective ρ ≤ pamL2EpigraphObjective ρ' :=
  Iff.rfl

/-- For `0 ≤ p`, every epigraph-feasible `(PAM_L2)` tuple bounds `pamL2Objective N p s` above. -/
theorem pamL2Objective_le_pamL2EpigraphObjective {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {N : Fin n × Fin m → Finset (Fin n × Fin m)} {p : ℝ} (hp : 0 ≤ p)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} {ν : Fin n → Fin m → Fin n → Fin m → ℝ}
    {ρ : Matrix (Fin n) (Fin m) ℝ}
    (hfeas : IsPAML2EpigraphFeasible A N p x y s ν ρ) :
    pamL2Objective N p s ≤ pamL2EpigraphObjective ρ := by
  obtain ⟨-, hν1, hν2, hρ⟩ := hfeas
  rw [pamL2Objective_def, pamL2EpigraphObjective_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
    le_trans (Finset.sum_le_sum fun kl' hkl' ↦ ?_) (hρ k l)
  have habs : |s k l - s kl'.1 kl'.2| ≤ ν k l kl'.1 kl'.2 :=
    abs_le.mpr ⟨by linarith [hν2 k l kl'.1 kl'.2 hkl'], hν1 k l kl'.1 kl'.2 hkl'⟩
  exact Real.rpow_le_rpow (abs_nonneg _) habs hp

theorem totalStress_le_pamL2EpigraphObjective {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {N : Fin n × Fin m → Finset (Fin n × Fin m)} {p : ℝ} (hp : 0 ≤ p)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} {ν : Fin n → Fin m → Fin n → Fin m → ℝ}
    {ρ : Matrix (Fin n) (Fin m) ℝ}
    (hfeas : IsPAML2EpigraphFeasible A N p x y s ν ρ) :
    totalStress A N p
        (permOfAssignMatrix x ((isPAMFeasible_iff x y).mp hfeas.pamL2Feasible.pamFeasible).1)
        (permOfAssignMatrix y ((isPAMFeasible_iff x y).mp hfeas.pamL2Feasible.pamFeasible).2) ≤
      pamL2EpigraphObjective ρ := by
  have hxy := (isPAMFeasible_iff x y).mp hfeas.pamL2Feasible.pamFeasible
  rw [← pamL2Objective_eq_totalStress A N p hxy.1 hxy.2 hfeas.pamL2Feasible.bounds]
  exact pamL2Objective_le_pamL2EpigraphObjective hp hfeas

/-- Every feasible `(PAM_L2)` solution `(x, y, s)` lifts to a tight conic epigraph tuple `(ν, ρ)`
with equal objective value. -/
theorem exists_isPAML2EpigraphFeasible_eq {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hfeas : IsPAML2Feasible A x y s) :
    ∃ ν ρ, IsPAML2EpigraphFeasible A N p x y s ν ρ ∧
      pamL2EpigraphObjective ρ = pamL2Objective N p s := by
  let ν : Fin n → Fin m → Fin n → Fin m → ℝ := fun k l k' l' ↦ |s k l - s k' l'|
  let ρ : Matrix (Fin n) (Fin m) ℝ := fun k l ↦ ∑ kl' ∈ N (k, l), (ν k l kl'.1 kl'.2) ^ p
  refine ⟨ν, ρ, ⟨hfeas, ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ _ _ _ _ ↦ le_abs_self _
  · exact fun k l k' l' _ ↦ (neg_le_abs (s k l - s k' l')).trans_eq' (by ring)
  · exact fun _ _ ↦ le_rfl
  · rw [pamL2EpigraphObjective_def, pamL2Objective_def]

/-- Exact equivalence between conic epigraph optimality and `(PAM_L2)` optimality for `0 ≤ p`. -/
theorem isPAML2EpigraphOptimal_iff_isPAML2Optimal_and_eq {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (N : Fin n × Fin m → Finset (Fin n × Fin m))
    {p : ℝ} (hp : 0 ≤ p)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) (ν : Fin n → Fin m → Fin n → Fin m → ℝ)
    (ρ : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2EpigraphOptimal A N p x y s ν ρ ↔
      IsPAML2EpigraphFeasible A N p x y s ν ρ ∧ IsPAML2Optimal A N p x y s ∧
        pamL2EpigraphObjective ρ = pamL2Objective N p s := by
  rw [isPAML2EpigraphOptimal_iff, isPAML2Optimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨ν₀, ρ₀, hfeas₀, heq₀⟩ := exists_isPAML2EpigraphFeasible_eq N p hfeas.pamL2Feasible
    have heq : pamL2EpigraphObjective ρ = pamL2Objective N p s :=
      le_antisymm ((hopt x y s ν₀ ρ₀ hfeas₀).trans_eq heq₀)
        (pamL2Objective_le_pamL2EpigraphObjective hp hfeas)
    refine ⟨hfeas, ⟨hfeas.pamL2Feasible, fun x' y' s' hfeas' ↦ ?_⟩, heq⟩
    obtain ⟨ν', ρ', hepi', heq'⟩ := exists_isPAML2EpigraphFeasible_eq N p hfeas'
    exact (heq.symm.trans_le (hopt x' y' s' ν' ρ' hepi')).trans_eq heq'
  · rintro ⟨hfeas, ⟨-, hopt⟩, heq⟩
    refine ⟨hfeas, fun x' y' s' ν' ρ' hfeas' ↦ ?_⟩
    exact (heq.trans_le (hopt x' y' s' hfeas'.pamL2Feasible)).trans
      (pamL2Objective_le_pamL2EpigraphObjective hp hfeas')

/-- Exact equivalence between conic epigraph optimality and optimal stress seriation for `0 ≤ p`
and matrices `A` with entries in `[0, 1]`. -/
theorem isPAML2EpigraphOptimal_iff_isOptimalStressSeriation {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Matrix (Fin m) (Fin m) ℝ)
    (s : Matrix (Fin n) (Fin m) ℝ) (ν : Fin n → Fin m → Fin n → Fin m → ℝ)
    (ρ : Matrix (Fin n) (Fin m) ℝ) :
    IsPAML2EpigraphOptimal A N p x y s ν ρ ↔
      IsPAML2EpigraphFeasible A N p x y s ν ρ ∧
        ∃ (hx : IsAssignmentMatrix x) (hy : IsAssignmentMatrix y),
          s = reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) ∧
          IsOptimalStressSeriation A N p (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) ∧
          pamL2EpigraphObjective ρ =
            totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix y hy) := by
  rw [isPAML2EpigraphOptimal_iff_isPAML2Optimal_and_eq A N hp]
  constructor
  · rintro ⟨hfeas, hopt, heq⟩
    obtain ⟨hx, hy, hs, hser, heqL2⟩ :=
      (isPAML2Optimal_iff_isOptimalStressSeriation hA N p x y s).mp hopt
    exact ⟨hfeas, hx, hy, hs, hser, heq.trans heqL2⟩
  · rintro ⟨hfeas, hx, hy, hs, hser, heq⟩
    have hL2 := pamL2Objective_eq_totalStress A N p hx hy hfeas.pamL2Feasible.bounds
    refine ⟨hfeas, (isPAML2Optimal_iff_isOptimalStressSeriation hA N p x y s).mpr
      ⟨hx, hy, hs, hser, hL2⟩, heq.trans hL2.symm⟩

theorem exists_isPAML2EpigraphOptimal {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 ≤ p) :
    ∃ x y s ν ρ, IsPAML2EpigraphOptimal A N p x y s ν ρ := by
  obtain ⟨x, y, s, hopt⟩ := exists_isPAML2Optimal hA N p
  obtain ⟨ν, ρ, hfeas, heq⟩ := exists_isPAML2EpigraphFeasible_eq N p hopt.1
  exact ⟨x, y, s, ν, ρ,
    (isPAML2EpigraphOptimal_iff_isPAML2Optimal_and_eq A N hp x y s ν ρ).mpr
      ⟨hfeas, hopt, heq⟩⟩

end PAML2Epigraph

/-! ### Four valid strengthening inequalities for `(PAM_L2)` -/

section ValidInequalities

/-- First valid equality (`∑_ℓ s_{kℓ} = ∑_i ∑_j a_{ij} x_{ik}` for all `k`):
the sum of row `k` of `s` equals the row sum of the original row `i` assigned to position `k`. -/
theorem pamL2_valid_rowSum_of_bounds {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hxy : IsPAMFeasible x y) (hs : IsPAML2Bounds A x y s)
    (k : Fin n) :
    ∑ l : Fin m, s k l = ∑ i : Fin n, ∑ j : Fin m, A i j * x i k := by
  obtain ⟨_, hy⟩ := (isPAMFeasible_iff x y).mp hxy
  simp_rw [hs.eq_sum_mul hxy k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, hy.row_sum j, mul_one]

/-- First valid equality (`∑_ℓ s_{kℓ} = ∑_i ∑_j a_{ij} x_{ik}`) for `IsPAML2Feasible A x y s`. -/
theorem pamL2_valid_rowSum {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hfeas : IsPAML2Feasible A x y s) (k : Fin n) :
    ∑ l : Fin m, s k l = ∑ i : Fin n, ∑ j : Fin m, A i j * x i k :=
  pamL2_valid_rowSum_of_bounds hfeas.pamFeasible hfeas.bounds k

/-- Second valid equality (`∑_k s_{kℓ} = ∑_i ∑_j a_{ij} y_{jℓ}` for all `ℓ`):
the sum of column `ℓ` of `s` equals the column sum of the original column `j` assigned to
position `ℓ`. -/
theorem pamL2_valid_colSum_of_bounds {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hxy : IsPAMFeasible x y) (hs : IsPAML2Bounds A x y s)
    (l : Fin m) :
    ∑ k : Fin n, s k l = ∑ i : Fin n, ∑ j : Fin m, A i j * y j l := by
  obtain ⟨hx, _⟩ := (isPAMFeasible_iff x y).mp hxy
  simp_rw [fun k ↦ hs.eq_sum_mul hxy k l]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : ∀ k : Fin n, A i j * x i k * y j l = A i j * y j l * x i k := fun _ ↦ by ring
  simp_rw [hmul, ← Finset.mul_sum, hx.row_sum i, mul_one]

/-- Second valid equality (`∑_k s_{kℓ} = ∑_i ∑_j a_{ij} y_{jℓ}`) for `IsPAML2Feasible A x y s`. -/
theorem pamL2_valid_colSum {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hfeas : IsPAML2Feasible A x y s) (l : Fin m) :
    ∑ k : Fin n, s k l = ∑ i : Fin n, ∑ j : Fin m, A i j * y j l :=
  pamL2_valid_colSum_of_bounds hfeas.pamFeasible hfeas.bounds l

/-- Third valid inequality (`y_{jℓ} + ∑_i a_{ij} x_{ik} - 1 ≤ s_{kℓ}`):
symmetric column-activated lower bound valid whenever `A` has entries in `[0, 1]` and
`IsPAML2Feasible A x y s` holds. -/
theorem pamL2_valid_colLower {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hfeas : IsPAML2Feasible A x y s)
    (j l : Fin m) (k : Fin n) :
    y j l + (∑ i : Fin n, A i j * x i k) - 1 ≤ s k l := by
  obtain ⟨hx, hy⟩ := (isPAMFeasible_iff x y).mp hfeas.pamFeasible
  rw [hfeas.bounds.eq_reorderMatrix hx hy, reorderMatrix_apply]
  conv_lhs =>
    rw [← assignMatrixOfPerm_permOfAssignMatrix y hy,
      ← assignMatrixOfPerm_permOfAssignMatrix x hx]
  rw [sum_mul_assignMatrixOfPerm_row, assignMatrixOfPerm_apply]
  split_ifs with hjl
  · subst hjl
    rw [(permOfAssignMatrix y hy).symm_apply_apply]
    linarith
  · have h1 := (hA ((permOfAssignMatrix x hx).symm k) j).2
    have h2 := (hA ((permOfAssignMatrix x hx).symm k) ((permOfAssignMatrix y hy).symm l)).1
    linarith

/-- Fourth valid inequality (`s_{kℓ} ≤ 1 - y_{jℓ} + ∑_i a_{ij} x_{ik}`):
symmetric column-activated upper bound valid whenever `A` has entries in `[0, 1]` and
`IsPAML2Feasible A x y s` holds. -/
theorem pamL2_valid_colUpper {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    {x : Matrix (Fin n) (Fin n) ℝ} {y : Matrix (Fin m) (Fin m) ℝ}
    {s : Matrix (Fin n) (Fin m) ℝ} (hfeas : IsPAML2Feasible A x y s)
    (j l : Fin m) (k : Fin n) :
    s k l ≤ 1 - y j l + ∑ i : Fin n, A i j * x i k := by
  obtain ⟨hx, hy⟩ := (isPAMFeasible_iff x y).mp hfeas.pamFeasible
  rw [hfeas.bounds.eq_reorderMatrix hx hy, reorderMatrix_apply]
  conv_rhs =>
    rw [← assignMatrixOfPerm_permOfAssignMatrix y hy,
      ← assignMatrixOfPerm_permOfAssignMatrix x hx]
  rw [sum_mul_assignMatrixOfPerm_row, assignMatrixOfPerm_apply]
  split_ifs with hjl
  · subst hjl
    rw [(permOfAssignMatrix y hy).symm_apply_apply]
    linarith
  · have h1 := (hA ((permOfAssignMatrix x hx).symm k) j).1
    have h2 := (hA ((permOfAssignMatrix x hx).symm k) ((permOfAssignMatrix y hy).symm l)).2
    linarith

end ValidInequalities

/-! ### Coordinated square special case (`n = m`, `x = y`) and `[0, 1]` sharpness -/

section CoordinatedPAML2

/-- Feasibility predicate for the coordinated square `(PAM_L2)` model (`n = m`, `x = y`). -/
def IsCoordPAML2Feasible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPAML2Feasible A x x s

lemma isCoordPAML2Feasible_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ) :
    IsCoordPAML2Feasible A x s ↔
      IsAssignmentMatrix x ∧ (∀ k l : Fin n, 0 ≤ s k l) ∧ IsPAML2Bounds A x x s := by
  change IsPAML2Feasible A x x s ↔ _
  rw [isPAML2Feasible_iff, isPAMFeasible_iff]
  exact ⟨fun ⟨⟨hx, _⟩, hr⟩ ↦ ⟨hx, hr⟩, fun ⟨hx, hr⟩ ↦ ⟨⟨hx, hx⟩, hr⟩⟩

lemma IsCoordPAML2Feasible.isAssignmentMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {s : Matrix (Fin n) (Fin n) ℝ}
    (h : IsCoordPAML2Feasible A x s) : IsAssignmentMatrix x :=
  ((isCoordPAML2Feasible_iff A x s).mp h).1

lemma IsCoordPAML2Feasible.bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Matrix (Fin n) (Fin n) ℝ} {s : Matrix (Fin n) (Fin n) ℝ}
    (h : IsCoordPAML2Feasible A x s) : IsPAML2Bounds A x x s :=
  ((isCoordPAML2Feasible_iff A x s).mp h).2.2

theorem isCoordPAML2Feasible_iff_eq_reorder {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ) :
    IsCoordPAML2Feasible A x s ↔
      ∃ hx : IsAssignmentMatrix x,
        s = reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix x hx) := by
  change IsPAML2Feasible A x x s ↔ _
  rw [isPAML2Feasible_iff_eq_reorder hA]
  exact ⟨fun ⟨hx, _, hs⟩ ↦ ⟨hx, hs⟩, fun ⟨hx, hs⟩ ↦ ⟨hx, hx, hs⟩⟩

/-- Optimality predicate for the coordinated square `(PAM_L2)` model (`x = y`). -/
def IsCoordPAML2Optimal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsCoordPAML2Feasible A x s ∧
    ∀ x' s', IsCoordPAML2Feasible A x' s' → pamL2Objective N p s ≤ pamL2Objective N p s'

lemma isCoordPAML2Optimal_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ) :
    IsCoordPAML2Optimal A N p x s ↔
      IsCoordPAML2Feasible A x s ∧
        ∀ x' s', IsCoordPAML2Feasible A x' s' →
          pamL2Objective N p s ≤ pamL2Objective N p s' :=
  Iff.rfl

/-- Exact equivalence between coordinated `(PAM_L2)` optimality and optimal coordinated stress
seriation `IsOptimalCoordStressSeriation` when `A` has entries in `[0, 1]`. -/
theorem isCoordPAML2Optimal_iff_isOptimalCoordStressSeriation {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ) :
    IsCoordPAML2Optimal A N p x s ↔
      ∃ hx : IsAssignmentMatrix x,
        s = reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix x hx) ∧
        IsOptimalCoordStressSeriation A N p (permOfAssignMatrix x hx) ∧
        pamL2Objective N p s =
          totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix x hx) := by
  rw [isCoordPAML2Optimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨hx, hs⟩ := (isCoordPAML2Feasible_iff_eq_reorder hA x s).mp hfeas
    have heq := pamL2Objective_eq_totalStress A N p hx hx hfeas.bounds
    refine ⟨hx, hs, ?_, heq⟩
    rw [isOptimalCoordStressSeriation_iff]
    intro τ
    have hfeas' : IsCoordPAML2Feasible A (assignMatrixOfPerm τ) (reorderMatrix A τ τ) :=
      isPAML2Feasible_assignMatrixOfPerm_reorderMatrix hA τ τ
    calc
      totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix x hx)
        = pamL2Objective N p s := heq.symm
      _ ≤ pamL2Objective N p (reorderMatrix A τ τ) := hopt _ _ hfeas'
      _ = totalStress A N p τ τ := pamL2Objective_reorderMatrix A N p τ τ
  · rintro ⟨hx, hs, hser, heq⟩
    have hfeas : IsCoordPAML2Feasible A x s :=
      (isCoordPAML2Feasible_iff_eq_reorder hA x s).mpr ⟨hx, hs⟩
    refine ⟨hfeas, fun x' s' hfeas' ↦ ?_⟩
    obtain ⟨hx', hs'⟩ := (isCoordPAML2Feasible_iff_eq_reorder hA x' s').mp hfeas'
    rw [heq, hs', pamL2Objective_reorderMatrix]
    exact (isOptimalCoordStressSeriation_iff A N p _).mp hser (permOfAssignMatrix x' hx')

theorem exists_isCoordPAML2Optimal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ) :
    ∃ x s, IsCoordPAML2Optimal A N p x s := by
  obtain ⟨σ, hopt, -⟩ := exists_isOptimalCoordStressSeriation A N p
  refine ⟨assignMatrixOfPerm σ, reorderMatrix A σ σ,
    (isCoordPAML2Optimal_iff_isOptimalCoordStressSeriation hA N p _ _).mpr
      ⟨isAssignmentMatrix_assignMatrixOfPerm σ, ?_, ?_, ?_⟩⟩
  · simp only [permOfAssignMatrix_assignMatrixOfPerm]
  · simpa only [permOfAssignMatrix_assignMatrixOfPerm] using hopt
  · simp only [permOfAssignMatrix_assignMatrixOfPerm, pamL2Objective_reorderMatrix]

/-- Feasibility predicate for the coordinated square conic epigraph `(PAM_L2)` model (`x = y`). -/
def IsCoordPAML2EpigraphFeasible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ)
    (ν : Fin n → Fin n → Fin n → Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPAML2EpigraphFeasible A N p x x s ν ρ

lemma isCoordPAML2EpigraphFeasible_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ)
    (ν : Fin n → Fin n → Fin n → Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℝ) :
    IsCoordPAML2EpigraphFeasible A N p x s ν ρ ↔
      IsCoordPAML2Feasible A x s ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) → s k l - s k' l' ≤ ν k l k' l') ∧
        (∀ k l k' l', (k', l') ∈ N (k, l) → s k' l' - s k l ≤ ν k l k' l') ∧
        (∀ k l, ∑ kl' ∈ N (k, l), (ν k l kl'.1 kl'.2) ^ p ≤ ρ k l) :=
  Iff.rfl

/-- Optimality predicate for the coordinated square conic epigraph `(PAM_L2)` model (`x = y`). -/
def IsCoordPAML2EpigraphOptimal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ)
    (ν : Fin n → Fin n → Fin n → Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsCoordPAML2EpigraphFeasible A N p x s ν ρ ∧
    ∀ x' s' ν' ρ', IsCoordPAML2EpigraphFeasible A N p x' s' ν' ρ' →
      pamL2EpigraphObjective ρ ≤ pamL2EpigraphObjective ρ'

lemma isCoordPAML2EpigraphOptimal_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ)
    (ν : Fin n → Fin n → Fin n → Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℝ) :
    IsCoordPAML2EpigraphOptimal A N p x s ν ρ ↔
      IsCoordPAML2EpigraphFeasible A N p x s ν ρ ∧
        ∀ x' s' ν' ρ', IsCoordPAML2EpigraphFeasible A N p x' s' ν' ρ' →
          pamL2EpigraphObjective ρ ≤ pamL2EpigraphObjective ρ' :=
  Iff.rfl

/-- Exact equivalence between coordinated conic epigraph `(PAM_L2)` optimality and optimal
coordinated stress seriation for `0 ≤ p` and `A` with entries in `[0, 1]`. -/
theorem isCoordPAML2EpigraphOptimal_iff_isOptimalCoordStressSeriation {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) {p : ℝ} (hp : 0 ≤ p)
    (x : Matrix (Fin n) (Fin n) ℝ) (s : Matrix (Fin n) (Fin n) ℝ)
    (ν : Fin n → Fin n → Fin n → Fin n → ℝ) (ρ : Matrix (Fin n) (Fin n) ℝ) :
    IsCoordPAML2EpigraphOptimal A N p x s ν ρ ↔
      IsCoordPAML2EpigraphFeasible A N p x s ν ρ ∧
        ∃ hx : IsAssignmentMatrix x,
          s = reorderMatrix A (permOfAssignMatrix x hx) (permOfAssignMatrix x hx) ∧
          IsOptimalCoordStressSeriation A N p (permOfAssignMatrix x hx) ∧
          pamL2EpigraphObjective ρ =
            totalStress A N p (permOfAssignMatrix x hx) (permOfAssignMatrix x hx) := by
  rw [isCoordPAML2EpigraphOptimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    have hcfeas : IsCoordPAML2Feasible A x s := hfeas.pamL2Feasible
    obtain ⟨ν₀, ρ₀, hepi₀, heq₀⟩ := exists_isPAML2EpigraphFeasible_eq N p hcfeas
    have heq : pamL2EpigraphObjective ρ = pamL2Objective N p s :=
      le_antisymm ((hopt x s ν₀ ρ₀ hepi₀).trans_eq heq₀)
        (pamL2Objective_le_pamL2EpigraphObjective hp hfeas)
    have hoptL2 : IsCoordPAML2Optimal A N p x s := by
      refine ⟨hcfeas, fun x' s' hcfeas' ↦ ?_⟩
      obtain ⟨ν', ρ', hepi', heq'⟩ := exists_isPAML2EpigraphFeasible_eq N p hcfeas'
      exact (heq.symm.trans_le (hopt x' s' ν' ρ' hepi')).trans_eq heq'
    obtain ⟨hx, hs, hser, heqS⟩ :=
      (isCoordPAML2Optimal_iff_isOptimalCoordStressSeriation hA N p x s).mp hoptL2
    exact ⟨hfeas, hx, hs, hser, heq.trans heqS⟩
  · rintro ⟨hfeas, hx, hs, hser, heq⟩
    have hcfeas : IsCoordPAML2Feasible A x s := hfeas.pamL2Feasible
    have hL2 := pamL2Objective_eq_totalStress A N p hx hx hcfeas.bounds
    have hoptL2 : IsCoordPAML2Optimal A N p x s :=
      (isCoordPAML2Optimal_iff_isOptimalCoordStressSeriation hA N p x s).mpr
        ⟨hx, hs, hser, hL2⟩
    refine ⟨hfeas, fun x' s' ν' ρ' hfeas' ↦ ?_⟩
    exact ((heq.trans hL2.symm).trans_le (hoptL2.2 x' s' hfeas'.pamL2Feasible)).trans
      (pamL2Objective_le_pamL2EpigraphObjective hp hfeas')

theorem exists_isCoordPAML2EpigraphOptimal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) {p : ℝ} (hp : 0 ≤ p) :
    ∃ x s ν ρ, IsCoordPAML2EpigraphOptimal A N p x s ν ρ := by
  obtain ⟨x, s, hopt⟩ := exists_isCoordPAML2Optimal hA N p
  obtain ⟨ν, ρ, hepi, heq⟩ := exists_isPAML2EpigraphFeasible_eq N p hopt.1
  obtain ⟨hx, hs, hser, heqS⟩ :=
    (isCoordPAML2Optimal_iff_isOptimalCoordStressSeriation hA N p x s).mp hopt
  exact ⟨x, s, ν, ρ,
    (isCoordPAML2EpigraphOptimal_iff_isOptimalCoordStressSeriation hA N hp x s ν ρ).mpr
      ⟨hepi, hx, hs, hser, heq.trans heqS⟩⟩

/-- Sharpness of the `[0, 1]` normalization hypothesis for `(PAM_L2)`: on the `2 × 1` matrix
with entries `0` and `2` (so `A 1 0 - A 0 0 = 2 > 1`), no matrix `s` satisfies `IsPAML2Bounds`
at the identity permutations. -/
theorem not_exists_isPAML2Bounds_outside_unitInterval :
    ¬ ∃ s : Matrix (Fin 2) (Fin 1) ℝ,
      IsPAML2Bounds (Matrix.of ![![(0 : ℝ)], ![(2 : ℝ)]])
        (assignMatrixOfPerm 1) (assignMatrixOfPerm 1) s := by
  rintro ⟨s, hs⟩
  have heq := hs.eq_reorderMatrix_of_perm
  have hlo := hs.lower 1 0 0
  rw [sum_mul_assignMatrixOfPerm_col, heq, reorderMatrix_one] at hlo
  have hx0 : assignMatrixOfPerm (1 : Equiv.Perm (Fin 2)) 1 0 = 0 := by
    simp [assignMatrixOfPerm_apply]
  rw [hx0] at hlo
  have h10 : (1 : Equiv.Perm (Fin 1)).symm 0 = 0 := rfl
  rw [h10] at hlo
  norm_num [Matrix.of_apply] at hlo

end CoordinatedPAML2

end Papers.arxiv_2506_19821
