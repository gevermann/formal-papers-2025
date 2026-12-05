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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations of Matrix Reordering, Neighborhoods, and Stress Seriation

Core definitions and structural lemmas for matrix reordering, parameterized grid neighborhoods,
and `ℓ_p` stress seriation (`heatmaps_arxiv.tex`,
`arXiv:2506.19821`, Sections 1 and 3.4).

## Main declarations

- **Matrix reordering**: `reorderMatrix`, `reorderMatrix_eq_permMatrix_mul`,
  `reorderMatrix_eq_sum_indicator`.
- **Grid neighborhoods**: `gridCoord`, `ballNeighborhood`, `vonNeumannNeighborhood`,
  `mooreNeighborhood`, `radiusTwoNeighborhood`, `crossTwoNeighborhood`,
  `punctureNeighborhood`, together with exact integer-coordinate characterizations and
  reversal symmetries (`rowRev_mem_ballNeighborhood_iff`,
  `colRev_mem_ballNeighborhood_iff`, `bothRev_mem_ballNeighborhood_iff`).
- **Stress seriation**: `entryStress`, `literalEntryStress`, `totalStress`,
  `totalStress_eq_reordered`, `totalStress_nonneg`, `totalStress_eq_totalStress_puncture`,
  `minStress`, `IsOptimalStressSeriation`, `exists_isOptimalStressSeriation`,
  `minCoordStress`, `IsOptimalCoordStressSeriation`, `exists_isOptimalCoordStressSeriation`.

## Source correspondence

- `heatmaps_arxiv.tex` Section 1 (`sec:1`): matrix reordering (`A_{\sigma_r,\sigma_c} = P A Q`),
  parameterized neighborhoods `\mathcal{N}^\varepsilon_{ij}`, `fig:neigh` (`neigh.tex`),
  stress (`eq:stress:lp`, `eq:stressmin`), and coordinated seriation.
- `heatmaps_arxiv.tex` Section 3.4 (`fig:neigh_cross`, `neigh_cross.tex`): 2-steps
  cross-shaped neighborhood `\mathcal{N}^\oplus_{ij}`.

## Formalization Notes

See `README.md#formalization-notes` for verified counterexamples concerning the literal
indexing in `eq:stress:lp`.
-/

public section

namespace Papers.arxiv_2506_19821

open Finset

/-! ### Matrix reordering via row and column permutations -/

section MatrixReordering

/-- Reordering a real `n × m` matrix `A` by row permutation `σr` and column permutation `σc`,
where row `i` is placed at position `σr i` and column `j` at position `σc j`, places entry
`A (σr.symm k) (σc.symm l)` at position `(k, l)`. -/
def reorderMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  A.submatrix σr.symm σc.symm

lemma reorderMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    reorderMatrix A σr σc = A.submatrix σr.symm σc.symm := by
  rfl

@[simp]
lemma reorderMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (k : Fin n) (l : Fin m) :
    reorderMatrix A σr σc k l = A (σr.symm k) (σc.symm l) := by
  rfl

@[simp]
lemma reorderMatrix_one {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    reorderMatrix A 1 1 = A := by
  ext k l
  rw [reorderMatrix_apply]
  have hk : (1 : Equiv.Perm (Fin n)).symm k = k := rfl
  have hl : (1 : Equiv.Perm (Fin m)).symm l = l := rfl
  rw [hk, hl]

/-- Matrix multiplication representation `A_{σr, σc} = P * A * Q` using the row permutation matrix
`P = σr⁻¹.permMatrix ℝ` (`P k i = 1 ↔ σr i = k`) and column permutation matrix
`Q = σc.permMatrix ℝ` (`Q j l = 1 ↔ σc j = l`). -/
theorem reorderMatrix_eq_permMatrix_mul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    reorderMatrix A σr σc = σr⁻¹.permMatrix ℝ * A * σc.permMatrix ℝ := by
  have h1 : σr⁻¹.permMatrix ℝ * A = A.submatrix σr.symm id := by
    simpa [Equiv.Perm.permMatrix] using
      (PEquiv.toMatrix_toPEquiv_mul (α := ℝ) (σr⁻¹ : Equiv.Perm (Fin n)) A)
  have h2 : A.submatrix σr.symm id * σc.permMatrix ℝ = A.submatrix σr.symm σc.symm := by
    simpa [Equiv.Perm.permMatrix] using
      (PEquiv.mul_toMatrix_toPEquiv (α := ℝ) (A.submatrix σr.symm id) (σc : Equiv.Perm (Fin m)))
  rw [reorderMatrix_def, h1, h2]

/-- Entrywise expansion of the reordered matrix in terms of row/column indicator entries. -/
theorem reorderMatrix_eq_sum_indicator {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (k : Fin n) (l : Fin m) :
    reorderMatrix A σr σc k l =
      ∑ i : Fin n, ∑ j : Fin m,
        A i j * (if σr i = k then (1 : ℝ) else 0) * (if σc j = l then (1 : ℝ) else 0) := by
  rw [reorderMatrix_apply]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin m, A i j * (if σr i = k then (1 : ℝ) else 0) *
        (if σc j = l then (1 : ℝ) else 0)) =
        A i (σc.symm l) * (if σr i = k then (1 : ℝ) else 0) := by
    intro i
    rw [Finset.sum_eq_single (σc.symm l)]
    · simp
    · intro j _ hj
      have hne : σc j ≠ l := fun h ↦ hj (σc.symm_apply_eq.mpr h.symm).symm
      simp [hne]
    · simp
  simp_rw [hrow]
  rw [Finset.sum_eq_single (σr.symm k)]
  · simp
  · intro i _ hi
    have hne : σr i ≠ k := fun h ↦ hi (σr.symm_apply_eq.mpr h.symm).symm
    simp [hne]
  · simp

end MatrixReordering

/-! ### Grid neighborhoods and reversal symmetries -/

section Neighborhoods

/-- Embedding of grid cell `(i, j) : Fin n × Fin m` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridCoord {n m : ℕ} (p : Fin n × Fin m) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(p.1 : ℝ), (p.2 : ℝ)]

lemma gridCoord_def {n m : ℕ} (p : Fin n × Fin m) :
    gridCoord p = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(p.1 : ℝ), (p.2 : ℝ)] := by
  rfl

@[simp]
lemma gridCoord_apply_zero {n m : ℕ} (p : Fin n × Fin m) :
    gridCoord p 0 = (p.1 : ℝ) := by
  rfl

@[simp]
lemma gridCoord_apply_one {n m : ℕ} (p : Fin n × Fin m) :
    gridCoord p 1 = (p.2 : ℝ) := by
  rfl

/-- Squared Euclidean norm of the displacement between two grid cells. -/
theorem norm_sq_gridCoord_sub {n m : ℕ} (p q : Fin n × Fin m) :
    ‖gridCoord q - gridCoord p‖ ^ 2 =
      ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2 + ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Parameterized Euclidean ball neighborhood `\mathcal{N}^\varepsilon_{ij}` on `Fin n × Fin m`:
all pairs `(k, l)` with `‖(k, l) - (i, j)‖₂ ≤ ε`. -/
noncomputable def ballNeighborhood (n m : ℕ) (ε : ℝ) (p : Fin n × Fin m) :
    Finset (Fin n × Fin m) :=
  Finset.univ.filter fun q ↦ ‖gridCoord q - gridCoord p‖ ≤ ε

lemma ballNeighborhood_def (n m : ℕ) (ε : ℝ) (p : Fin n × Fin m) :
    ballNeighborhood n m ε p = Finset.univ.filter fun q ↦ ‖gridCoord q - gridCoord p‖ ≤ ε := by
  rfl

@[simp]
lemma mem_ballNeighborhood_iff {n m : ℕ} {ε : ℝ} {p q : Fin n × Fin m} :
    q ∈ ballNeighborhood n m ε p ↔ ‖gridCoord q - gridCoord p‖ ≤ ε := by
  rw [ballNeighborhood_def, Finset.mem_filter]
  simp

/-- Squared-distance characterization of `ballNeighborhood n m ε p` for `0 ≤ ε`. -/
theorem mem_ballNeighborhood_iff_sq {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {p q : Fin n × Fin m} :
    q ∈ ballNeighborhood n m ε p ↔
      ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2 + ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2 ≤ ε ^ 2 := by
  rw [mem_ballNeighborhood_iff, ← norm_sq_gridCoord_sub]
  constructor
  · intro h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · intro h
    have hsqrt := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε] at hsqrt

/-- Integer squared-distance characterization of `ballNeighborhood n m ε p` for `0 ≤ ε`. -/
theorem mem_ballNeighborhood_iff_int_sq {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {p q : Fin n × Fin m} :
    q ∈ ballNeighborhood n m ε p ↔
      (((q.1 : ℤ) - (p.1 : ℤ)) ^ 2 + ((q.2 : ℤ) - (p.2 : ℤ)) ^ 2 : ℝ) ≤ ε ^ 2 := by
  rw [mem_ballNeighborhood_iff_sq hε]
  push_cast
  rfl

theorem self_mem_ballNeighborhood {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (p : Fin n × Fin m) :
    p ∈ ballNeighborhood n m ε p := by
  rw [mem_ballNeighborhood_iff, sub_self, norm_zero]
  exact hε

theorem mem_ballNeighborhood_symm {n m : ℕ} {ε : ℝ} {p q : Fin n × Fin m} :
    q ∈ ballNeighborhood n m ε p ↔ p ∈ ballNeighborhood n m ε q := by
  simp [mem_ballNeighborhood_iff, norm_sub_rev]

theorem rowRev_mem_ballNeighborhood_iff {n m : ℕ} {ε : ℝ} {p q : Fin n × Fin m} :
    (q.1.rev, q.2) ∈ ballNeighborhood n m ε (p.1.rev, p.2) ↔
      q ∈ ballNeighborhood n m ε p := by
  by_cases hε : 0 ≤ ε
  · rw [mem_ballNeighborhood_iff_sq hε, mem_ballNeighborhood_iff_sq hε]
    have hrev : ∀ a b : Fin n,
        ((a.rev : ℝ) - (b.rev : ℝ)) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
      intro a b
      have hpos : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos a)
      have hadd : ∀ c : Fin n, (c.rev : ℝ) = (n : ℝ) - 1 - (c : ℝ) := by
        intro c
        have hv : (c.rev : ℕ) + (c : ℕ) = n - 1 := by simp [Fin.val_rev]; omega
        have hc : ((c.rev : ℕ) : ℝ) + ((c : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hv
        rw [Nat.cast_sub hpos] at hc
        push_cast at hc
        linarith
      rw [hadd a, hadd b]
      ring
    simp only [hrev]
  · have hlt : ε < 0 := lt_of_not_ge hε
    simp [mem_ballNeighborhood_iff, not_le.mpr (hlt.trans_le (norm_nonneg _))]

theorem colRev_mem_ballNeighborhood_iff {n m : ℕ} {ε : ℝ} {p q : Fin n × Fin m} :
    (q.1, q.2.rev) ∈ ballNeighborhood n m ε (p.1, p.2.rev) ↔
      q ∈ ballNeighborhood n m ε p := by
  by_cases hε : 0 ≤ ε
  · rw [mem_ballNeighborhood_iff_sq hε, mem_ballNeighborhood_iff_sq hε]
    have hrev : ∀ a b : Fin m,
        ((a.rev : ℝ) - (b.rev : ℝ)) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
      intro a b
      have hpos : 1 ≤ m := Nat.succ_le_of_lt (Fin.pos a)
      have hadd : ∀ c : Fin m, (c.rev : ℝ) = (m : ℝ) - 1 - (c : ℝ) := by
        intro c
        have hv : (c.rev : ℕ) + (c : ℕ) = m - 1 := by simp [Fin.val_rev]; omega
        have hc : ((c.rev : ℕ) : ℝ) + ((c : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hv
        rw [Nat.cast_sub hpos] at hc
        push_cast at hc
        linarith
      rw [hadd a, hadd b]
      ring
    simp only [hrev]
  · have hlt : ε < 0 := lt_of_not_ge hε
    simp [mem_ballNeighborhood_iff, not_le.mpr (hlt.trans_le (norm_nonneg _))]

theorem bothRev_mem_ballNeighborhood_iff {n m : ℕ} {ε : ℝ} {p q : Fin n × Fin m} :
    (q.1.rev, q.2.rev) ∈ ballNeighborhood n m ε (p.1.rev, p.2.rev) ↔
      q ∈ ballNeighborhood n m ε p := by
  have h1 := rowRev_mem_ballNeighborhood_iff (n := n) (m := m) (ε := ε)
    (p := (p.1, p.2.rev)) (q := (q.1, q.2.rev))
  exact h1.trans (colRev_mem_ballNeighborhood_iff (n := n) (m := m) (ε := ε) (p := p) (q := q))

private lemma mem_ballNeighborhood_iff_int_mul_sq {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {c k : ℤ} (hc : 0 < c) (hεk : (c : ℝ) * ε ^ 2 = (k : ℝ)) {p q : Fin n × Fin m} :
    q ∈ ballNeighborhood n m ε p ↔
      c * (((q.1 : ℤ) - (p.1 : ℤ)) ^ 2 + ((q.2 : ℤ) - (p.2 : ℤ)) ^ 2) ≤ k := by
  rw [mem_ballNeighborhood_iff_int_sq hε]
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hmul : (((q.1 : ℤ) - (p.1 : ℤ)) ^ 2 + ((q.2 : ℤ) - (p.2 : ℤ)) ^ 2 : ℝ) ≤ ε ^ 2 ↔
      ((c * (((q.1 : ℤ) - (p.1 : ℤ)) ^ 2 + ((q.2 : ℤ) - (p.2 : ℤ)) ^ 2) : ℤ) : ℝ) ≤
        (k : ℝ) := by
    push_cast
    rw [← hεk]
    constructor
    · intro h; exact mul_le_mul_of_nonneg_left h hcR.le
    · intro h; exact le_of_mul_le_mul_left h hcR
  exact hmul.trans Int.cast_le

/-- von Neumann neighborhood (`ε = 1`), matching `neigh.tex` (left). -/
noncomputable def vonNeumannNeighborhood (n m : ℕ) (p : Fin n × Fin m) :
    Finset (Fin n × Fin m) :=
  ballNeighborhood n m 1 p

lemma vonNeumannNeighborhood_def (n m : ℕ) (p : Fin n × Fin m) :
    vonNeumannNeighborhood n m p = ballNeighborhood n m 1 p := by
  rfl

/-- Exact `ℓ₁` characterization of the von Neumann neighborhood:
`(k, l) ∈ N^1_{ij} ↔ |k - i| + |l - j| ≤ 1`. -/
theorem mem_vonNeumannNeighborhood_iff {n m : ℕ} {p q : Fin n × Fin m} :
    q ∈ vonNeumannNeighborhood n m p ↔
      |(q.1 : ℤ) - (p.1 : ℤ)| + |(q.2 : ℤ) - (p.2 : ℤ)| ≤ 1 := by
  rw [vonNeumannNeighborhood_def, mem_ballNeighborhood_iff_int_mul_sq
    (c := 1) (k := 1) (by norm_num) (by norm_num) (by norm_num)]
  set dx : ℤ := (q.1 : ℤ) - (p.1 : ℤ)
  set dy : ℤ := (q.2 : ℤ) - (p.2 : ℤ)
  rw [one_mul]
  constructor
  · intro hZ
    have hdx : |dx| ≤ 1 := by nlinarith [sq_abs dx, sq_nonneg dy]
    have hdy : |dy| ≤ 1 := by nlinarith [sq_abs dy, sq_nonneg dx]
    by_cases hdx0 : dx = 0
    · simp [hdx0, hdy]
    · have hdxsq : 1 ≤ dx ^ 2 := by
        have : 1 ≤ |dx| := Int.one_le_abs hdx0
        nlinarith [sq_abs dx]
      have hdy0 : dy = 0 := by nlinarith [sq_nonneg dy]
      simp [hdy0, hdx]
  · intro h
    have h1 : 0 ≤ |dx| := abs_nonneg dx
    have h2 : 0 ≤ |dy| := abs_nonneg dy
    nlinarith [sq_abs dx, sq_abs dy]

/-- Moore neighborhood (`ε = 1.5`), matching `neigh.tex` (center). -/
noncomputable def mooreNeighborhood (n m : ℕ) (p : Fin n × Fin m) :
    Finset (Fin n × Fin m) :=
  ballNeighborhood n m (3 / 2) p

lemma mooreNeighborhood_def (n m : ℕ) (p : Fin n × Fin m) :
    mooreNeighborhood n m p = ballNeighborhood n m (3 / 2) p := by
  rfl

/-- Exact Chebyshev characterization of the Moore neighborhood:
`(k, l) ∈ N^{1.5}_{ij} ↔ max |k - i| |l - j| ≤ 1`. -/
theorem mem_mooreNeighborhood_iff {n m : ℕ} {p q : Fin n × Fin m} :
    q ∈ mooreNeighborhood n m p ↔
      max |(q.1 : ℤ) - (p.1 : ℤ)| |(q.2 : ℤ) - (p.2 : ℤ)| ≤ 1 := by
  rw [mooreNeighborhood_def, mem_ballNeighborhood_iff_int_mul_sq
    (c := 4) (k := 9) (by norm_num) (by norm_num) (by norm_num)]
  set dx : ℤ := (q.1 : ℤ) - (p.1 : ℤ)
  set dy : ℤ := (q.2 : ℤ) - (p.2 : ℤ)
  constructor
  · intro h4
    have hdx : -1 ≤ dx ∧ dx ≤ 1 := ⟨by nlinarith [sq_nonneg dy], by nlinarith [sq_nonneg dy]⟩
    have hdy : -1 ≤ dy ∧ dy ≤ 1 := ⟨by nlinarith [sq_nonneg dx], by nlinarith [sq_nonneg dx]⟩
    exact max_le (abs_le.mpr hdx) (abs_le.mpr hdy)
  · intro h
    have hx := abs_le.mp (max_le_iff.mp h).1
    have hy := abs_le.mp (max_le_iff.mp h).2
    have hdx1 : -1 ≤ dx := hx.1
    have hdx2 : dx ≤ 1 := hx.2
    have hdy1 : -1 ≤ dy := hy.1
    have hdy2 : dy ≤ 1 := hy.2
    interval_cases dx <;> interval_cases dy <;> norm_num

/-- Radius-2 Euclidean neighborhood (`ε = 2`), matching `neigh.tex` (right). -/
noncomputable def radiusTwoNeighborhood (n m : ℕ) (p : Fin n × Fin m) :
    Finset (Fin n × Fin m) :=
  ballNeighborhood n m 2 p

lemma radiusTwoNeighborhood_def (n m : ℕ) (p : Fin n × Fin m) :
    radiusTwoNeighborhood n m p = ballNeighborhood n m 2 p := by
  rfl

/-- Exact coordinate characterization of the radius-2 neighborhood (`neigh.tex` right plot):
either `max |dx| |dy| ≤ 1` (Moore) or an axial step of length `2`. -/
theorem mem_radiusTwoNeighborhood_iff {n m : ℕ} {p q : Fin n × Fin m} :
    q ∈ radiusTwoNeighborhood n m p ↔
      max |(q.1 : ℤ) - (p.1 : ℤ)| |(q.2 : ℤ) - (p.2 : ℤ)| ≤ 1 ∨
        (|(q.1 : ℤ) - (p.1 : ℤ)| = 2 ∧ q.2 = p.2) ∨
        (q.1 = p.1 ∧ |(q.2 : ℤ) - (p.2 : ℤ)| = 2) := by
  rw [radiusTwoNeighborhood_def, mem_ballNeighborhood_iff_int_mul_sq
    (c := 1) (k := 4) (by norm_num) (by norm_num) (by norm_num)]
  set dx : ℤ := (q.1 : ℤ) - (p.1 : ℤ)
  set dy : ℤ := (q.2 : ℤ) - (p.2 : ℤ)
  rw [one_mul]
  constructor
  · intro hZ
    have hdx1 : -2 ≤ dx := by nlinarith [sq_nonneg dy]
    have hdx2 : dx ≤ 2 := by nlinarith [sq_nonneg dy]
    have hdy1 : -2 ≤ dy := by nlinarith [sq_nonneg dx]
    have hdy2 : dy ≤ 2 := by nlinarith [sq_nonneg dx]
    by_cases hx2 : |dx| = 2
    · have hsq : dx ^ 2 = 4 := by rw [← sq_abs dx, hx2]; norm_num
      have hdy0 : dy = 0 := by nlinarith
      exact Or.inr (Or.inl ⟨hx2, Fin.ext (by omega)⟩)
    · by_cases hy2 : |dy| = 2
      · have hsq : dy ^ 2 = 4 := by rw [← sq_abs dy, hy2]; norm_num
        have hdx0 : dx = 0 := by nlinarith
        exact Or.inr (Or.inr ⟨Fin.ext (by omega), hy2⟩)
      · have h1 : |dx| ≤ 2 := abs_le.mpr ⟨hdx1, hdx2⟩
        have h2 : |dy| ≤ 2 := abs_le.mpr ⟨hdy1, hdy2⟩
        exact Or.inl (max_le (by omega) (by omega))
  · rintro (hm | ⟨hx2, hq2⟩ | ⟨hq1, hy2⟩)
    · have hx := abs_le.mp (max_le_iff.mp hm).1
      have hy := abs_le.mp (max_le_iff.mp hm).2
      have hdx1 : -1 ≤ dx := hx.1
      have hdx2 : dx ≤ 1 := hx.2
      have hdy1 : -1 ≤ dy := hy.1
      have hdy2 : dy ≤ 1 := hy.2
      interval_cases dx <;> interval_cases dy <;> norm_num
    · have hdy0 : dy = 0 := by simp [dy, hq2]
      have hsq : dx ^ 2 = 4 := by rw [← sq_abs dx, hx2]; norm_num
      rw [hdy0]
      linarith
    · have hdx0 : dx = 0 := by simp [dx, hq1]
      have hsq : dy ^ 2 = 4 := by rw [← sq_abs dy, hy2]; norm_num
      rw [hdx0]
      linarith

/-- Two-step cross-shaped neighborhood `\mathcal{N}^\oplus_{ij}` consisting of axial grid offsets
up to distance `2`. -/
def crossTwoNeighborhood (n m : ℕ) (p : Fin n × Fin m) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun q ↦
    (|(q.1 : ℤ) - (p.1 : ℤ)| ≤ 2 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ |(q.2 : ℤ) - (p.2 : ℤ)| ≤ 2)

lemma crossTwoNeighborhood_def (n m : ℕ) (p : Fin n × Fin m) :
    crossTwoNeighborhood n m p =
      Finset.univ.filter fun q ↦
        (|(q.1 : ℤ) - (p.1 : ℤ)| ≤ 2 ∧ q.2 = p.2) ∨
          (q.1 = p.1 ∧ |(q.2 : ℤ) - (p.2 : ℤ)| ≤ 2) := by
  rfl

@[simp]
lemma mem_crossTwoNeighborhood_iff {n m : ℕ} {p q : Fin n × Fin m} :
    q ∈ crossTwoNeighborhood n m p ↔
      (|(q.1 : ℤ) - (p.1 : ℤ)| ≤ 2 ∧ q.2 = p.2) ∨
        (q.1 = p.1 ∧ |(q.2 : ℤ) - (p.2 : ℤ)| ≤ 2) := by
  rw [crossTwoNeighborhood_def, Finset.mem_filter]
  simp

theorem self_mem_crossTwoNeighborhood {n m : ℕ} (p : Fin n × Fin m) :
    p ∈ crossTwoNeighborhood n m p := by
  simp

/-- Punctured (irreflexive) neighborhood removing the cell `p` itself from `N p`. -/
def punctureNeighborhood {n m : ℕ} (N : Fin n × Fin m → Finset (Fin n × Fin m))
    (p : Fin n × Fin m) : Finset (Fin n × Fin m) :=
  (N p).erase p

lemma punctureNeighborhood_def {n m : ℕ}
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : Fin n × Fin m) :
    punctureNeighborhood N p = (N p).erase p := by
  rfl

@[simp]
lemma mem_punctureNeighborhood_iff {n m : ℕ}
    {N : Fin n × Fin m → Finset (Fin n × Fin m)} {p q : Fin n × Fin m} :
    q ∈ punctureNeighborhood N p ↔ q ≠ p ∧ q ∈ N p := by
  rw [punctureNeighborhood_def, Finset.mem_erase]

end Neighborhoods

/-! ### Stress seriation objectives and optimal permutations -/

section StressSeriation

/-- Local `ℓ_p` stress at entry `(i, j)` of `A` under permutations `(σr, σc)` and neighborhood
system `N` (normalized indexing matching the reordered matrix `reorderMatrix A σr σc`). -/
noncomputable def entryStress {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (i : Fin n) (j : Fin m) : ℝ :=
  ∑ kl ∈ Finset.univ.filter (fun kl : Fin n × Fin m ↦ (σr kl.1, σc kl.2) ∈ N (σr i, σc j)),
    |A i j - A kl.1 kl.2| ^ p

lemma entryStress_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (i : Fin n) (j : Fin m) :
    entryStress A N p σr σc i j =
      ∑ kl ∈ Finset.univ.filter (fun kl : Fin n × Fin m ↦ (σr kl.1, σc kl.2) ∈ N (σr i, σc j)),
        |A i j - A kl.1 kl.2| ^ p := by
  rfl

/-- Literal printed stress formula indexing `A` by `(σr i, σc j)` and `(σr k, σc l)` while also
checking neighborhood membership at `(σr k, σc l) ∈ N (σr i, σc j)`. -/
noncomputable def literalEntryStress {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (i : Fin n) (j : Fin m) : ℝ :=
  ∑ kl ∈ Finset.univ.filter (fun kl : Fin n × Fin m ↦ (σr kl.1, σc kl.2) ∈ N (σr i, σc j)),
    |A (σr i) (σc j) - A (σr kl.1) (σc kl.2)| ^ p

lemma literalEntryStress_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (i : Fin n) (j : Fin m) :
    literalEntryStress A N p σr σc i j =
      ∑ kl ∈ Finset.univ.filter (fun kl : Fin n × Fin m ↦ (σr kl.1, σc kl.2) ∈ N (σr i, σc j)),
        |A (σr i) (σc j) - A (σr kl.1) (σc kl.2)| ^ p := by
  rfl

/-- Entry stress expressed directly on the reordered matrix `B = reorderMatrix A σr σc`. -/
theorem entryStress_eq_reordered {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (i : Fin n) (j : Fin m) :
    entryStress A N p σr σc i j =
      ∑ kl' ∈ N (σr i, σc j),
        |reorderMatrix A σr σc (σr i) (σc j) - reorderMatrix A σr σc kl'.1 kl'.2| ^ p := by
  classical
  rw [entryStress_def]
  refine Finset.sum_bij (fun kl _ ↦ (σr kl.1, σc kl.2)) ?_ ?_ ?_ ?_
  · intro kl hkl
    simpa using (Finset.mem_filter.mp hkl).2
  · intro a _ b _ hab
    exact Prod.ext (σr.injective (congrArg Prod.fst hab)) (σc.injective (congrArg Prod.snd hab))
  · intro kl' hkl'
    refine ⟨(σr.symm kl'.1, σc.symm kl'.2), ?_, by simp⟩
    simp [hkl']
  · intro kl _
    simp [reorderMatrix_apply]

/-- Total stress objective `∑_{i, j} S^{\ell_p}_{ij}(σr, σc)` for matrix seriation. -/
noncomputable def totalStress {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, entryStress A N p σr σc i j

lemma totalStress_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A N p σr σc = ∑ i : Fin n, ∑ j : Fin m, entryStress A N p σr σc i j := by
  rfl

/-- Total stress equals the neighborhood difference sum over the reordered matrix `B = P A Q`. -/
theorem totalStress_eq_reordered {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A N p σr σc =
      ∑ k : Fin n, ∑ l : Fin m, ∑ kl' ∈ N (k, l),
        |reorderMatrix A σr σc k l - reorderMatrix A σr σc kl'.1 kl'.2| ^ p := by
  rw [totalStress_def]
  simp_rw [entryStress_eq_reordered]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun ij _ ↦ (σr ij.1, σc ij.2)) (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ Prod.ext (σr.injective (congrArg Prod.fst hab))
      (σc.injective (congrArg Prod.snd hab)))
    (fun kl _ ↦ ⟨(σr.symm kl.1, σc.symm kl.2), Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)

theorem totalStress_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    0 ≤ totalStress A N p σr σc := by
  rw [totalStress_eq_reordered]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Removing self-neighbors `(k, l)` from `N (k, l)` leaves total stress unchanged when `0 < p`. -/
theorem totalStress_eq_totalStress_puncture {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) {p : ℝ} (hp : 0 < p)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A N p σr σc = totalStress A (punctureNeighborhood N) p σr σc := by
  rw [totalStress_eq_reordered, totalStress_eq_reordered]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [punctureNeighborhood_def]
  by_cases hmem : (k, l) ∈ N (k, l)
  · rw [← Finset.add_sum_erase (N (k, l)) _ hmem]
    simp [hp.ne']
  · rw [Finset.erase_eq_of_notMem hmem]

/-- Minimum achievable stress over all row and column permutations `(σr, σc)`. -/
noncomputable def minStress {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) : ℝ :=
  sInf (Set.range fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) ↦ totalStress A N p σ.1 σ.2)

lemma minStress_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) :
    minStress A N p =
      sInf (Set.range fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) ↦
        totalStress A N p σ.1 σ.2) := by
  rfl

/-- Optimality predicate for uncoordinated stress seriation. -/
def IsOptimalStressSeriation {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) : Prop :=
  ∀ τr : Equiv.Perm (Fin n), ∀ τc : Equiv.Perm (Fin m),
    totalStress A N p σr σc ≤ totalStress A N p τr τc

lemma isOptimalStressSeriation_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalStressSeriation A N p σr σc ↔
      ∀ τr : Equiv.Perm (Fin n), ∀ τc : Equiv.Perm (Fin m),
        totalStress A N p σr σc ≤ totalStress A N p τr τc :=
  Iff.rfl

theorem minStress_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    minStress A N p ≤ totalStress A N p σr σc := by
  rw [minStress_def]
  apply csInf_le
  · exact (Finset.univ.image (fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) ↦
      totalStress A N p σ.1 σ.2)).bddBelow.mono (by simp)
  · exact ⟨(σr, σc), rfl⟩

theorem exists_isOptimalStressSeriation {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ) :
    ∃ σr : Equiv.Perm (Fin n), ∃ σc : Equiv.Perm (Fin m),
      IsOptimalStressSeriation A N p σr σc ∧ totalStress A N p σr σc = minStress A N p := by
  classical
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin m))).Nonempty :=
    ⟨(1, 1), Finset.mem_univ _⟩
  obtain ⟨⟨σr, σc⟩, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) ↦ totalStress A N p σ.1 σ.2) hne
  have hopt : IsOptimalStressSeriation A N p σr σc :=
    fun τr τc ↦ hmin (τr, τc) (Finset.mem_univ _)
  refine ⟨σr, σc, hopt, le_antisymm ?_ (minStress_le A N p σr σc)⟩
  rw [minStress_def]
  exact le_csInf ⟨totalStress A N p 1 1, (1, 1), rfl⟩ fun _ ⟨⟨τr, τc⟩, h⟩ ↦ h ▸ hopt τr τc

theorem isOptimalStressSeriation_iff_eq_minStress {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    IsOptimalStressSeriation A N p σr σc ↔ totalStress A N p σr σc = minStress A N p := by
  constructor
  · intro h
    refine le_antisymm ?_ (minStress_le A N p σr σc)
    rw [minStress_def]
    exact le_csInf ⟨totalStress A N p 1 1, (1, 1), rfl⟩ fun _ ⟨⟨τr, τc⟩, hx⟩ ↦ hx ▸ h τr τc
  · intro h τr τc
    rw [h]
    exact minStress_le A N p τr τc

/-- Minimum achievable stress under coordinated row/column permutations (`σr = σc`). -/
noncomputable def minCoordStress {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ) : ℝ :=
  sInf (Set.range fun σ : Equiv.Perm (Fin n) ↦ totalStress A N p σ σ)

lemma minCoordStress_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ) :
    minCoordStress A N p =
      sInf (Set.range fun σ : Equiv.Perm (Fin n) ↦ totalStress A N p σ σ) := by
  rfl

/-- Optimality predicate for coordinated (`σr = σc`) stress seriation on square matrices. -/
def IsOptimalCoordStressSeriation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin n), totalStress A N p σ σ ≤ totalStress A N p τ τ

lemma isOptimalCoordStressSeriation_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ) (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordStressSeriation A N p σ ↔
      ∀ τ : Equiv.Perm (Fin n), totalStress A N p σ σ ≤ totalStress A N p τ τ :=
  Iff.rfl

theorem minCoordStress_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ) (σ : Equiv.Perm (Fin n)) :
    minCoordStress A N p ≤ totalStress A N p σ σ := by
  rw [minCoordStress_def]
  apply csInf_le
  · exact (Finset.univ.image (fun τ : Equiv.Perm (Fin n) ↦ totalStress A N p τ τ)).bddBelow.mono
      (by simp)
  · exact ⟨σ, rfl⟩

theorem exists_isOptimalCoordStressSeriation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      IsOptimalCoordStressSeriation A N p σ ∧ totalStress A N p σ σ = minCoordStress A N p := by
  classical
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun τ : Equiv.Perm (Fin n) ↦ totalStress A N p τ τ) hne
  have hopt : IsOptimalCoordStressSeriation A N p σ :=
    fun τ ↦ hmin τ (Finset.mem_univ _)
  refine ⟨σ, hopt, le_antisymm ?_ (minCoordStress_le A N p σ)⟩
  rw [minCoordStress_def]
  exact le_csInf ⟨totalStress A N p 1 1, 1, rfl⟩ fun _ ⟨τ, h⟩ ↦ h ▸ hopt τ

theorem isOptimalCoordStressSeriation_iff_eq_minCoordStress {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n × Fin n → Finset (Fin n × Fin n)) (p : ℝ) (σ : Equiv.Perm (Fin n)) :
    IsOptimalCoordStressSeriation A N p σ ↔ totalStress A N p σ σ = minCoordStress A N p := by
  constructor
  · intro h
    refine le_antisymm ?_ (minCoordStress_le A N p σ)
    rw [minCoordStress_def]
    exact le_csInf ⟨totalStress A N p 1 1, 1, rfl⟩ fun _ ⟨τ, hx⟩ ↦ hx ▸ h τ
  · intro h τ
    rw [h]
    exact minCoordStress_le A N p τ

end StressSeriation

end Papers.arxiv_2506_19821
