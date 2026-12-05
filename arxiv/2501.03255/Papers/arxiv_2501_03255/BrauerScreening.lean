module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Mian Li, Jian-Yi Chen, Bing-Zhao Li, "A
   novel STAP algorithm via volume cross-correlation function on the Grassmann manifold",
   arXiv:2501.03255 (v1), https://arxiv.org/abs/2501.03255. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Brauer Disk Localization and Clutter-Target Screening for Toeplitz Covariance Matrices

This module formalizes under standard Lean axioms the spectral localization and clutter-vs-target
training-sample screening stage for Toeplitz Hermitian positive definite (THPD) covariance matrices:

1. **General Brauer ovals of Cassini (`Matrix.brauerCassiniOval`)**: via
   `PaperLib.Analysis.Matrix.Perturbation`, every eigenvalue of a square matrix `A` of order
   `2 ≤ n` belongs to `A.brauerCassiniOval i j` for some distinct pair `i ≠ j`, refining
   Gershgorin's row-disc union.
2. **Brauer disk theorem for complex Toeplitz matrices (`brauerDiskRadius`, `brauerUnionRegion`)**:
   when `R` is Toeplitz of order `2 ≤ n`, constant main-diagonal entries collapse every Cassini oval
   into a concentric closed disk around `R 0 0` of radius
   `D = max_{i ≠ j} √(a_i(R) * a_j(R))`, so `spectrum ℂ R ⊆ brauerUnionRegion R`. Symmetric and
   Hermitian Toeplitz matrices furthermore satisfy row-sum reversal symmetry
   `R.offDiagRowSum (Fin.rev i) = R.offDiagRowSum i`, reducing distinct row sums to the first
   `brauerCeilHalf n = ⌈n / 2⌉` rows, and a concrete `3 × 3` tridiagonal THPD matrix witnesses
   strict containment `brauerUnionRegion R ⊂ ⋃ i, R.gershgorinDisc i` (`√2 < 2`) with sharp
   attainment `minEigenvalueBrauerRadius R hH = √2`.
3. **Brauer cluster boundary and clutter/target screening (`brauerClusterThreshold`,
   `screenClutterIndices`)**: arithmetic-to-geometric mean scaling of the reference clutter radius
   `ρ` by the positive snapshot-power centers `(R_k 0 0).re` satisfies `ρ ≤ T_B` with equality iff
   `ρ = 0` or all centers coincide, and screening by `minEigenvalueBrauerRadius R_q hH < T_B`
   cleanly characterizes covariance matrices whose eigenvalues lie strictly inside the open disk of
   radius `T_B` around `R_q 0 0`.

## Main declarations

- `Papers.arxiv_2501_03255.offDiagPairs`,
  `Papers.arxiv_2501_03255.brauerDiskRadius`,
  `Papers.arxiv_2501_03255.brauerCeilHalf`,
  `Papers.arxiv_2501_03255.brauerDiskSet`,
  `Papers.arxiv_2501_03255.brauerUnionRegion`,
  `Papers.arxiv_2501_03255.brauerUnionRegion_eq_closedBall`,
  `Papers.arxiv_2501_03255.toeplitz_brauerCassiniOval_subset_brauerUnionRegion`,
  `Papers.arxiv_2501_03255.toeplitz_hasEigenvalue_mem_brauerUnionRegion`,
  `Papers.arxiv_2501_03255.toeplitz_spectrum_subset_brauerUnionRegion`.
- `Papers.arxiv_2501_03255.offDiagRowSum_rev_of_isToeplitz_of_isSymm`,
  `Papers.arxiv_2501_03255.offDiagRowSum_rev_of_isToeplitz_of_isHermitian`,
  `Papers.arxiv_2501_03255.brauerDiskRadius_le_max_offDiagRowSum`,
  `Papers.arxiv_2501_03255.brauerUnionRegion_subset_iUnion_gershgorinDisc`,
  `Papers.arxiv_2501_03255.tridiagThpdWitness`,
  `Papers.arxiv_2501_03255.brauerUnionRegion_tridiagThpdWitness_ssubset_gershgorin`.
- `Papers.arxiv_2501_03255.brauerCenter`,
  `Papers.arxiv_2501_03255.minEigenvalueBrauerRadius`,
  `Papers.arxiv_2501_03255.minEigenvalueBrauerRadius_le_brauerDiskRadius`,
  `Papers.arxiv_2501_03255.arithMeanCenters`,
  `Papers.arxiv_2501_03255.geomMeanCenters`,
  `Papers.arxiv_2501_03255.brauerClusterThreshold`,
  `Papers.arxiv_2501_03255.rho_le_brauerClusterThreshold`,
  `Papers.arxiv_2501_03255.brauerClusterThreshold_eq_rho_iff`,
  `Papers.arxiv_2501_03255.isClutterRadius`,
  `Papers.arxiv_2501_03255.isClutterRadiusClosed`,
  `Papers.arxiv_2501_03255.screenClutterIndices`,
  `Papers.arxiv_2501_03255.screenTargetIndices`,
  `Papers.arxiv_2501_03255.thpd_brauerCluster_screening`.

## Source correspondence

- `arXiv:2501.03255v1`, Section 3.2 (`\label{3.2}`, lines 341–381):
  - Theorem 1 (Brauer Disk Theorem, lines 343–357): `brauerDiskRadius`, `brauerCeilHalf`,
    `brauerCeilHalf_two_mul`, `brauerCeilHalf_two_mul_add_one`, `brauerDiskSet`,
    `brauerUnionRegion`, `brauerUnionRegion_eq_closedBall`,
    `toeplitz_hasEigenvalue_mem_brauerUnionRegion`, `toeplitz_spectrum_subset_brauerUnionRegion`,
    `offDiagRowSum_rev_of_isToeplitz_of_isSymm`, `offDiagRowSum_rev_of_isToeplitz_of_isHermitian`,
    `brauerDiskRadius_le_max_offDiagRowSum`,
    `brauerUnionRegion_tridiagThpdWitness_ssubset_gershgorin`.
  - Steps (1)–(4) and Eq. (25) (lines 362–380): `brauerCenter`, `minEigenvalueBrauerRadius`,
    `minEigenvalueBrauerRadius_le_brauerDiskRadius`, `arithMeanCenters`, `geomMeanCenters`,
    `brauerClusterThreshold`, `rho_le_brauerClusterThreshold`,
    `brauerClusterThreshold_eq_rho_iff`, `isClutterRadius`, `isClutterRadiusClosed`,
    `screenClutterIndices`, `screenTargetIndices`.
- `arXiv:2501.03255v1`, Algorithm 1 (`\label{algorithm1}`, steps 2–3, lines 513–514):
  `mem_screenClutterIndices_minEigenvalueBrauerRadius_iff`,
  `spectrum_subset_ball_of_mem_screenClutterIndices_brauerDiskRadius`,
  `thpd_brauerCluster_screening`, `thpd_screening_twoSample_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_03255

open scoped Matrix ComplexOrder

private lemma hasEigenvalue_toLin'_iff_mem_spectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ ↔ μ ∈ spectrum ℂ A :=
  Module.End.hasEigenvalue_iff_mem_spectrum.trans (congrArg (μ ∈ ·) A.spectrum_toLin').to_iff

/-! ### 1. Brauer Disk Theorem for Complex Toeplitz Matrices -/

/-- Finset of ordered off-diagonal index pairs `(i, j)` with `i ≠ j` in `Fin n × Fin n`. -/
def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

/-- Definitional expansion of `offDiagPairs`. -/
theorem offDiagPairs_def (n : ℕ) :
    offDiagPairs n = Finset.univ.filter fun p ↦ p.1 ≠ p.2 := by
  rfl

/-- Membership characterization for `offDiagPairs`. -/
@[simp, grind =] theorem mem_offDiagPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ offDiagPairs n ↔ p.1 ≠ p.2 := by
  simp [offDiagPairs_def]

/-- For `2 ≤ n`, the finset `offDiagPairs n` is nonempty. -/
theorem offDiagPairs_nonempty {n : ℕ} (hn : 2 ≤ n) : (offDiagPairs n).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [mem_offDiagPairs_iff, Fin.ext_iff]

/-- `offDiagPairs n` is nonempty if and only if `2 ≤ n`. -/
theorem offDiagPairs_nonempty_iff {n : ℕ} : (offDiagPairs n).Nonempty ↔ 2 ≤ n := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, offDiagPairs_nonempty⟩
  have hne : p.1.1 ≠ p.2.1 := Fin.val_ne_of_ne (mem_offDiagPairs_iff.mp hp)
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  omega

/-- For `n < 2`, `offDiagPairs n` is empty. -/
theorem offDiagPairs_eq_empty_of_lt_two {n : ℕ} (hn : n < 2) : offDiagPairs n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact (offDiagPairs_nonempty_iff.mp ⟨p, hp⟩).not_gt hn

/-- The Brauer disk radius `D` of `R : Matrix (Fin n) (Fin n) ℂ`, equal for `2 ≤ n` to the maximum
over `i ≠ j` of `√(R.offDiagRowSum i * R.offDiagRowSum j)`, and `0` when `n < 2`. -/
def brauerDiskRadius {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  if hn : 2 ≤ n then
    (offDiagPairs n).sup' (offDiagPairs_nonempty hn)
      (fun p ↦ Real.sqrt (R.offDiagRowSum p.1 * R.offDiagRowSum p.2))
  else 0

/-- Definitional expansion of `brauerDiskRadius`. -/
theorem brauerDiskRadius_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    brauerDiskRadius R =
      if hn : 2 ≤ n then
        (offDiagPairs n).sup' (offDiagPairs_nonempty hn)
          (fun p ↦ Real.sqrt (R.offDiagRowSum p.1 * R.offDiagRowSum p.2))
      else 0 := by
  rfl

/-- Explicit `Finset.sup'` formula for `brauerDiskRadius` when `2 ≤ n`. -/
theorem brauerDiskRadius_of_two_le {n : ℕ} (hn : 2 ≤ n) (R : Matrix (Fin n) (Fin n) ℂ) :
    brauerDiskRadius R =
      (offDiagPairs n).sup' (offDiagPairs_nonempty hn)
        (fun p ↦ Real.sqrt (R.offDiagRowSum p.1 * R.offDiagRowSum p.2)) := by
  simp [brauerDiskRadius_def, hn]

/-- Degenerate-dimension guard: `brauerDiskRadius R = 0` when `n < 2`. -/
theorem brauerDiskRadius_of_lt_two {n : ℕ} (hn : n < 2) (R : Matrix (Fin n) (Fin n) ℂ) :
    brauerDiskRadius R = 0 := by
  have hnot : ¬ 2 ≤ n := by omega
  simp [brauerDiskRadius_def, hnot]

/-- The Brauer disk radius `brauerDiskRadius R` is always nonnegative. -/
theorem brauerDiskRadius_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ brauerDiskRadius R := by
  rw [brauerDiskRadius_def]
  split_ifs with hn
  · obtain ⟨p, hp⟩ := offDiagPairs_nonempty hn
    exact (Real.sqrt_nonneg _).trans
      (Finset.le_sup' (fun q : Fin n × Fin n ↦
        Real.sqrt (R.offDiagRowSum q.1 * R.offDiagRowSum q.2)) hp)
  · exact le_rfl

/-- Every distinct pair `i ≠ j` satisfies
`√(R.offDiagRowSum i * R.offDiagRowSum j) ≤ brauerDiskRadius R`. -/
theorem sqrt_offDiagRowSum_mul_le_brauerDiskRadius {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    {i j : Fin n} (hij : i ≠ j) :
    Real.sqrt (R.offDiagRowSum i * R.offDiagRowSum j) ≤ brauerDiskRadius R := by
  have hmem : (i, j) ∈ offDiagPairs n := mem_offDiagPairs_iff.mpr hij
  have hn : 2 ≤ n := offDiagPairs_nonempty_iff.mp ⟨(i, j), hmem⟩
  rw [brauerDiskRadius_of_two_le hn]
  exact Finset.le_sup'
    (fun p : Fin n × Fin n ↦ Real.sqrt (R.offDiagRowSum p.1 * R.offDiagRowSum p.2)) hmem

/-- Upper-bound characterization of `brauerDiskRadius R` when `2 ≤ n`. -/
theorem brauerDiskRadius_le_iff {n : ℕ} (hn : 2 ≤ n) {R : Matrix (Fin n) (Fin n) ℂ} {B : ℝ} :
    brauerDiskRadius R ≤ B ↔
      ∀ i j : Fin n, i ≠ j → Real.sqrt (R.offDiagRowSum i * R.offDiagRowSum j) ≤ B := by
  rw [brauerDiskRadius_of_two_le hn, Finset.sup'_le_iff]
  refine ⟨fun h i j hij ↦ h (i, j) (mem_offDiagPairs_iff.mpr hij), fun h p hp ↦ ?_⟩
  exact h p.1 p.2 (mem_offDiagPairs_iff.mp hp)

/-- For `2 ≤ n`, `brauerDiskRadius R` is attained at some distinct pair `i ≠ j`. -/
theorem exists_ne_sqrt_offDiagRowSum_mul_eq_brauerDiskRadius {n : ℕ} (hn : 2 ≤ n)
    (R : Matrix (Fin n) (Fin n) ℂ) :
    ∃ i j : Fin n, i ≠ j ∧
      Real.sqrt (R.offDiagRowSum i * R.offDiagRowSum j) = brauerDiskRadius R := by
  rw [brauerDiskRadius_of_two_le hn]
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup' (offDiagPairs_nonempty hn)
    (fun q : Fin n × Fin n ↦ Real.sqrt (R.offDiagRowSum q.1 * R.offDiagRowSum q.2))
  exact ⟨p.1, p.2, mem_offDiagPairs_iff.mp hp, heq.symm⟩

/-- Integer ceiling half-order `⌈n / 2⌉ = (n + 1) / 2` indexing the Brauer circle family. -/
def brauerCeilHalf (n : ℕ) : ℕ := (n + 1) / 2

/-- Definitional expansion of `brauerCeilHalf`. -/
theorem brauerCeilHalf_def (n : ℕ) : brauerCeilHalf n = (n + 1) / 2 := by rfl

/-- Exact even-order parity formula `brauerCeilHalf (2 * k) = k`. -/
@[simp, grind =] theorem brauerCeilHalf_two_mul (k : ℕ) : brauerCeilHalf (2 * k) = k := by
  rw [brauerCeilHalf_def]
  omega

/-- Exact odd-order parity formula `brauerCeilHalf (2 * k + 1) = k + 1`. -/
@[simp, grind =] theorem brauerCeilHalf_two_mul_add_one (k : ℕ) :
    brauerCeilHalf (2 * k + 1) = k + 1 := by
  rw [brauerCeilHalf_def]
  omega

/-- For `1 ≤ n`, `brauerCeilHalf n` is strictly positive. -/
theorem pos_brauerCeilHalf_of_pos {n : ℕ} (hn : 0 < n) : 0 < brauerCeilHalf n := by
  rw [brauerCeilHalf_def]
  omega

/-- For `2 ≤ n`, `brauerCeilHalf n` is strictly positive. -/
theorem pos_brauerCeilHalf_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < brauerCeilHalf n :=
  pos_brauerCeilHalf_of_pos (by omega)

/-- The `i`-th Brauer circle set `\mathrm{Y}_i(R) = Metric.closedBall (R 0 0) (brauerDiskRadius R)`
of a complex matrix `R : Matrix (Fin n) (Fin n) ℂ` for `i : Fin (brauerCeilHalf n)`. -/
def brauerDiskSet {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (i : Fin (brauerCeilHalf n)) : Set ℂ :=
  have : NeZero n := ⟨by have hlt : i.1 < (n + 1) / 2 := i.isLt; omega⟩
  Metric.closedBall (R 0 0) (brauerDiskRadius R)

/-- Definitional expansion of `brauerDiskSet` when `[NeZero n]`. -/
theorem brauerDiskSet_def {n : ℕ} [NeZero n] (R : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin (brauerCeilHalf n)) :
    brauerDiskSet R i = Metric.closedBall (R 0 0) (brauerDiskRadius R) := by
  rfl

/-- Membership characterization for `brauerDiskSet` when `[NeZero n]`. -/
@[simp, grind =] theorem mem_brauerDiskSet_iff {n : ℕ} [NeZero n] {R : Matrix (Fin n) (Fin n) ℂ}
    {i : Fin (brauerCeilHalf n)} {z : ℂ} :
    z ∈ brauerDiskSet R i ↔ ‖z - R 0 0‖ ≤ brauerDiskRadius R := by
  rw [brauerDiskSet_def, Metric.mem_closedBall, dist_eq_norm]

/-- The Brauer union region `\mathrm{Y}(R) = ⋃ i : Fin (brauerCeilHalf n), brauerDiskSet R i`. -/
def brauerUnionRegion {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  ⋃ i : Fin (brauerCeilHalf n), brauerDiskSet R i

/-- Definitional expansion of `brauerUnionRegion`. -/
theorem brauerUnionRegion_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    brauerUnionRegion R = ⋃ i : Fin (brauerCeilHalf n), brauerDiskSet R i := by
  rfl

/-- For `2 ≤ n`, the union `\mathrm{Y}(R)` of the `brauerCeilHalf n` concentric Brauer circle sets
collapses to the closed disk `Metric.closedBall (R 0 0) (brauerDiskRadius R)`. -/
theorem brauerUnionRegion_eq_closedBall {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (R : Matrix (Fin n) (Fin n) ℂ) :
    brauerUnionRegion R = Metric.closedBall (R 0 0) (brauerDiskRadius R) := by
  have : Nonempty (Fin (brauerCeilHalf n)) := ⟨⟨0, pos_brauerCeilHalf_of_two_le hn⟩⟩
  simp only [brauerUnionRegion_def, brauerDiskSet_def]
  exact Set.iUnion_const _

/-- Membership characterization for `brauerUnionRegion` when `2 ≤ n`. -/
theorem mem_brauerUnionRegion_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) {R : Matrix (Fin n) (Fin n) ℂ}
    {z : ℂ} :
    z ∈ brauerUnionRegion R ↔ ‖z - R 0 0‖ ≤ brauerDiskRadius R := by
  rw [brauerUnionRegion_eq_closedBall hn, Metric.mem_closedBall, dist_eq_norm]

/-- Every main-diagonal entry of a Toeplitz matrix `R` equals `R 0 0`. -/
theorem toeplitz_diag_eq_zero_zero {n : ℕ} [NeZero n] {R : Matrix (Fin n) (Fin n) ℂ}
    (hT : R.IsToeplitz) (i : Fin n) :
    R i i = R 0 0 :=
  hT i i 0 0 (by simp)

/-- For a complex Toeplitz matrix `R` of order `2 ≤ n` and distinct indices `i ≠ j`, the `(i, j)`
Cassini oval `R.brauerCassiniOval i j` is contained in `brauerUnionRegion R`. -/
theorem toeplitz_brauerCassiniOval_subset_brauerUnionRegion {n : ℕ} (hn : 2 ≤ n)
    {R : Matrix (Fin n) (Fin n) ℂ} (hT : R.IsToeplitz) {i j : Fin n} (hij : i ≠ j) :
    R.brauerCassiniOval i j ⊆ brauerUnionRegion R := by
  have : NeZero n := ⟨by omega⟩
  intro z hz
  rw [mem_brauerUnionRegion_iff hn]
  rw [Matrix.mem_brauerCassiniOval_iff, toeplitz_diag_eq_zero_zero hT i,
    toeplitz_diag_eq_zero_zero hT j] at hz
  have hsq : ‖z - R 0 0‖ ^ 2 ≤ R.offDiagRowSum i * R.offDiagRowSum j := by
    simpa [sq] using hz
  exact (Real.le_sqrt_of_sq_le hsq).trans (sqrt_offDiagRowSum_mul_le_brauerDiskRadius R hij)

/-- **Brauer disk theorem for complex Toeplitz matrices (eigenvalue form)**: if `2 ≤ n` and
`R : Matrix (Fin n) (Fin n) ℂ` is Toeplitz, then every eigenvalue of `Matrix.toLin' R` belongs to
`brauerUnionRegion R`. -/
theorem toeplitz_hasEigenvalue_mem_brauerUnionRegion {n : ℕ} (hn : 2 ≤ n)
    {R : Matrix (Fin n) (Fin n) ℂ} (hT : R.IsToeplitz) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' R) μ) :
    μ ∈ brauerUnionRegion R := by
  obtain ⟨i, j, hij, hmem⟩ :=
    Matrix.exists_mem_brauerCassiniOval_of_hasEigenvalue_of_card_ge_two (by simpa using hn) hμ
  exact toeplitz_brauerCassiniOval_subset_brauerUnionRegion hn hT hij hmem

/-- **Brauer disk theorem for complex Toeplitz matrices (spectrum form)**: if `2 ≤ n` and
`R : Matrix (Fin n) (Fin n) ℂ` is Toeplitz, then `spectrum ℂ R ⊆ brauerUnionRegion R`. -/
theorem toeplitz_spectrum_subset_brauerUnionRegion {n : ℕ} (hn : 2 ≤ n)
    {R : Matrix (Fin n) (Fin n) ℂ} (hT : R.IsToeplitz) :
    spectrum ℂ R ⊆ brauerUnionRegion R := by
  intro μ hμ
  exact toeplitz_hasEigenvalue_mem_brauerUnionRegion hn hT
    ((hasEigenvalue_toLin'_iff_mem_spectrum R μ).mpr hμ)

/-! ### 3. Centrosymmetry of Row Sums and Strict Tightness over Gershgorin Discs -/

/-- Reversal symmetry connecting row and column off-diagonal sums of any Toeplitz matrix:
`R.offDiagRowSum (Fin.rev i) = R.offDiagColSum i`. -/
theorem offDiagRowSum_rev_eq_offDiagColSum_of_isToeplitz {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hT : R.IsToeplitz) (i : Fin n) :
    R.offDiagRowSum (Fin.rev i) = R.offDiagColSum i := by
  rw [Matrix.offDiagRowSum_def, Matrix.offDiagColSum_def]
  symm
  refine Finset.sum_bij (fun k _ ↦ Fin.rev k) ?_ (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) ?_ ?_
  · intro k hk
    exact Finset.mem_erase.mpr
      ⟨fun hEq ↦ (Finset.mem_erase.mp hk).1 (Fin.rev_inj.mp hEq), Finset.mem_univ _⟩
  · intro j hj
    refine ⟨Fin.rev j, Finset.mem_erase.mpr ⟨fun hEq ↦ (Finset.mem_erase.mp hj).1 ?_,
      Finset.mem_univ _⟩, Fin.rev_rev j⟩
    simpa [hEq] using (Fin.rev_rev j).symm
  · intro k _
    have hentry : R (Fin.rev i) (Fin.rev k) = R k i := by
      apply hT
      have hi := i.isLt
      have hk_lt := k.isLt
      rw [Fin.val_rev, Fin.val_rev]
      omega
    rw [hentry]

/-- For a symmetric complex Toeplitz matrix `R`, off-diagonal row sums are invariant under order
reversal `Fin.rev`. -/
theorem offDiagRowSum_rev_of_isToeplitz_of_isSymm {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hT : R.IsToeplitz) (hS : R.IsSymm) (i : Fin n) :
    R.offDiagRowSum (Fin.rev i) = R.offDiagRowSum i := by
  rw [offDiagRowSum_rev_eq_offDiagColSum_of_isToeplitz hT i,
    Matrix.offDiagColSum_eq_offDiagRowSum_transpose, hS.eq]

/-- For a Hermitian Toeplitz matrix `R`, off-diagonal row sums are invariant under order reversal
`Fin.rev`. -/
theorem offDiagRowSum_rev_of_isToeplitz_of_isHermitian {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hT : R.IsToeplitz) (hH : R.IsHermitian) (i : Fin n) :
    R.offDiagRowSum (Fin.rev i) = R.offDiagRowSum i := by
  rw [offDiagRowSum_rev_eq_offDiagColSum_of_isToeplitz hT i, hH.offDiagColSum_eq_offDiagRowSum]

/-- Embedding of a half-order index `k : Fin (brauerCeilHalf n)` into `Fin n`. -/
def brauerHalfToFin {n : ℕ} (k : Fin (brauerCeilHalf n)) : Fin n :=
  ⟨k.1, by have hlt : k.1 < (n + 1) / 2 := k.isLt; omega⟩

/-- Definitional value of `brauerHalfToFin`. -/
@[simp, grind =] theorem val_brauerHalfToFin {n : ℕ} (k : Fin (brauerCeilHalf n)) :
    (brauerHalfToFin k).1 = k.1 := by
  rfl

/-- For a symmetric Toeplitz matrix `R`, every row's off-diagonal sum already occurs among the
first `brauerCeilHalf n` rows. -/
theorem exists_brauerHalf_offDiagRowSum_eq_of_isSymm {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hT : R.IsToeplitz) (hS : R.IsSymm) (j : Fin n) :
    ∃ k : Fin (brauerCeilHalf n), R.offDiagRowSum (brauerHalfToFin k) = R.offDiagRowSum j := by
  by_cases hj : j.1 < brauerCeilHalf n
  · refine ⟨⟨j.1, hj⟩, ?_⟩
    have heq : brauerHalfToFin ⟨j.1, hj⟩ = j := Fin.ext rfl
    rw [heq]
  · have hrev_lt : (Fin.rev j).1 < brauerCeilHalf n := by
      have hj_lt := j.isLt
      rw [Fin.val_rev, brauerCeilHalf_def]
      rw [brauerCeilHalf_def] at hj
      omega
    refine ⟨⟨(Fin.rev j).1, hrev_lt⟩, ?_⟩
    have heq : brauerHalfToFin ⟨(Fin.rev j).1, hrev_lt⟩ = Fin.rev j := Fin.ext rfl
    rw [heq, offDiagRowSum_rev_of_isToeplitz_of_isSymm hT hS j]

/-- For a Hermitian Toeplitz matrix `R`, every row's off-diagonal sum already occurs among the
first `brauerCeilHalf n` rows. -/
theorem exists_brauerHalf_offDiagRowSum_eq_of_isHermitian {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hT : R.IsToeplitz) (hH : R.IsHermitian) (j : Fin n) :
    ∃ k : Fin (brauerCeilHalf n), R.offDiagRowSum (brauerHalfToFin k) = R.offDiagRowSum j := by
  by_cases hj : j.1 < brauerCeilHalf n
  · refine ⟨⟨j.1, hj⟩, ?_⟩
    have heq : brauerHalfToFin ⟨j.1, hj⟩ = j := Fin.ext rfl
    rw [heq]
  · have hrev_lt : (Fin.rev j).1 < brauerCeilHalf n := by
      have hj_lt := j.isLt
      rw [Fin.val_rev, brauerCeilHalf_def]
      rw [brauerCeilHalf_def] at hj
      omega
    refine ⟨⟨(Fin.rev j).1, hrev_lt⟩, ?_⟩
    have heq : brauerHalfToFin ⟨(Fin.rev j).1, hrev_lt⟩ = Fin.rev j := Fin.ext rfl
    rw [heq, offDiagRowSum_rev_of_isToeplitz_of_isHermitian hT hH j]

/-- The Brauer disk radius `brauerDiskRadius R` never exceeds the maximum row Gershgorin radius
`max_i R.offDiagRowSum i`. -/
theorem brauerDiskRadius_le_max_offDiagRowSum {n : ℕ} [NeZero n] (R : Matrix (Fin n) (Fin n) ℂ) :
    brauerDiskRadius R ≤
      (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty R.offDiagRowSum := by
  set M := (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty R.offDiagRowSum
  have hM_nonneg : 0 ≤ M :=
    (R.offDiagRowSum_nonneg 0).trans (Finset.le_sup' R.offDiagRowSum (Finset.mem_univ 0))
  by_cases hn : 2 ≤ n
  · rw [brauerDiskRadius_le_iff hn]
    intro i j _
    have hi : R.offDiagRowSum i ≤ M := Finset.le_sup' R.offDiagRowSum (Finset.mem_univ i)
    have hj : R.offDiagRowSum j ≤ M := Finset.le_sup' R.offDiagRowSum (Finset.mem_univ j)
    refine Real.sqrt_le_left hM_nonneg |>.mpr ?_
    calc
      R.offDiagRowSum i * R.offDiagRowSum j ≤ M * M :=
        mul_le_mul hi hj (R.offDiagRowSum_nonneg j) hM_nonneg
      _ = M ^ 2 := (sq M).symm
  · rw [brauerDiskRadius_of_lt_two (by omega)]
    exact hM_nonneg

/-- For every Toeplitz matrix `R` of order `2 ≤ n`, `brauerUnionRegion R` is contained in the
union of the row Gershgorin discs of `R`. -/
theorem brauerUnionRegion_subset_iUnion_gershgorinDisc {n : ℕ} (hn : 2 ≤ n)
    {R : Matrix (Fin n) (Fin n) ℂ} (hT : R.IsToeplitz) :
    brauerUnionRegion R ⊆ ⋃ i : Fin n, R.gershgorinDisc i := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty)
      R.offDiagRowSum
  intro z hz
  rw [mem_brauerUnionRegion_iff hn] at hz
  refine Set.mem_iUnion.mpr ⟨i₀, ?_⟩
  rw [Matrix.mem_gershgorinDisc_iff, toeplitz_diag_eq_zero_zero hT i₀]
  exact hz.trans ((brauerDiskRadius_le_max_offDiagRowSum R).trans hi₀.le)

/-- Concrete `3 × 3` tridiagonal Toeplitz Hermitian positive definite matrix with main diagonal `3`
and first off-diagonals `1` (`r_0 = 3, r_1 = 1, r_2 = 0`), witnessing strict tightness of the
Brauer disk region inside the Gershgorin union. -/
def tridiagThpdWitness : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.bandedToeplitz 3 1 (fun _ ↦ 1) 3 (fun _ ↦ 1)

/-- `tridiagThpdWitness` is Toeplitz. -/
theorem tridiagThpdWitness_isToeplitz : tridiagThpdWitness.IsToeplitz :=
  Matrix.isToeplitz_bandedToeplitz _ _ _

/-- `tridiagThpdWitness` is symmetric. -/
theorem tridiagThpdWitness_isSymm : tridiagThpdWitness.IsSymm :=
  Matrix.isSymm_bandedToeplitz_of_eq _ _

/-- `tridiagThpdWitness` is Hermitian. -/
theorem tridiagThpdWitness_isHermitian : tridiagThpdWitness.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tridiagThpdWitness, Matrix.bandedToeplitz_def]

private lemma tridiagThpdWitness_offDiagRowSum_zero :
    tridiagThpdWitness.offDiagRowSum 0 = 1 := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 3 ↦ ‖tridiagThpdWitness 0 j‖)
    (Finset.mem_univ 0)
  rw [Fin.sum_univ_three, ← Matrix.offDiagRowSum_def] at h
  have h00 : ‖tridiagThpdWitness 0 0‖ = 3 := by
    simp [tridiagThpdWitness]
  have h01 : ‖tridiagThpdWitness 0 1‖ = 1 := by
    rw [tridiagThpdWitness, Matrix.bandedToeplitz_apply_upper _ _ _ (by decide) (by decide)]
    simp
  have h02 : ‖tridiagThpdWitness 0 2‖ = 0 := by
    rw [tridiagThpdWitness, Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by decide))]
    simp
  linarith

private lemma tridiagThpdWitness_offDiagRowSum_one :
    tridiagThpdWitness.offDiagRowSum 1 = 2 := by
  have h := Finset.add_sum_erase Finset.univ (fun j : Fin 3 ↦ ‖tridiagThpdWitness 1 j‖)
    (Finset.mem_univ 1)
  rw [Fin.sum_univ_three, ← Matrix.offDiagRowSum_def] at h
  have h10 : ‖tridiagThpdWitness 1 0‖ = 1 := by
    rw [tridiagThpdWitness, Matrix.bandedToeplitz_apply_lower _ _ _ (by decide) (by decide)]
    simp
  have h11 : ‖tridiagThpdWitness 1 1‖ = 3 := by
    simp [tridiagThpdWitness]
  have h12 : ‖tridiagThpdWitness 1 2‖ = 1 := by
    rw [tridiagThpdWitness, Matrix.bandedToeplitz_apply_upper _ _ _ (by decide) (by decide)]
    simp
  linarith

private lemma tridiagThpdWitness_offDiagRowSum_two :
    tridiagThpdWitness.offDiagRowSum 2 = 1 := by
  have hrev : Fin.rev (0 : Fin 3) = 2 := by decide
  rw [← hrev]
  exact (offDiagRowSum_rev_of_isToeplitz_of_isSymm tridiagThpdWitness_isToeplitz
    tridiagThpdWitness_isSymm 0).trans tridiagThpdWitness_offDiagRowSum_zero

/-- `tridiagThpdWitness` is strictly row diagonally dominant and positive definite. -/
theorem tridiagThpdWitness_posDef : tridiagThpdWitness.PosDef := by
  refine tridiagThpdWitness_isHermitian.posDef_of_isStrictlyRowDiagDominant ?_ ?_
  · intro i
    simp [tridiagThpdWitness]
  · intro i
    have hdiag : ‖tridiagThpdWitness i i‖ = 3 := by simp [tridiagThpdWitness]
    rw [hdiag]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tridiagThpdWitness_offDiagRowSum_zero,
        tridiagThpdWitness_offDiagRowSum_one, tridiagThpdWitness_offDiagRowSum_two] <;>
      norm_num

/-- The Brauer disk radius of `tridiagThpdWitness` equals `√2`. -/
theorem brauerDiskRadius_tridiagThpdWitness :
    brauerDiskRadius tridiagThpdWitness = Real.sqrt 2 := by
  apply le_antisymm
  · rw [brauerDiskRadius_le_iff (by decide)]
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tridiagThpdWitness_offDiagRowSum_zero,
        tridiagThpdWitness_offDiagRowSum_one, tridiagThpdWitness_offDiagRowSum_two]
      exact Real.sqrt_le_sqrt (by norm_num)
  · have h01 := sqrt_offDiagRowSum_mul_le_brauerDiskRadius tridiagThpdWitness
      (show (0 : Fin 3) ≠ 1 by decide)
    rwa [tridiagThpdWitness_offDiagRowSum_zero, tridiagThpdWitness_offDiagRowSum_one, one_mul]
      at h01

/-- The maximum Gershgorin radius of `tridiagThpdWitness` equals `2`. -/
theorem max_offDiagRowSum_tridiagThpdWitness :
    (Finset.univ : Finset (Fin 3)).sup' Finset.univ_nonempty tridiagThpdWitness.offDiagRowSum =
      2 := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tridiagThpdWitness_offDiagRowSum_zero,
        tridiagThpdWitness_offDiagRowSum_one, tridiagThpdWitness_offDiagRowSum_two] <;>
      norm_num
  · have h1 := Finset.le_sup' tridiagThpdWitness.offDiagRowSum (Finset.mem_univ (1 : Fin 3))
    rwa [tridiagThpdWitness_offDiagRowSum_one] at h1

/-- Strict inequality `brauerDiskRadius tridiagThpdWitness < max_i offDiagRowSum i` (`√2 < 2`). -/
theorem brauerDiskRadius_tridiagThpdWitness_lt_max_offDiagRowSum :
    brauerDiskRadius tridiagThpdWitness <
      (Finset.univ : Finset (Fin 3)).sup'
        Finset.univ_nonempty tridiagThpdWitness.offDiagRowSum := by
  rw [brauerDiskRadius_tridiagThpdWitness, max_offDiagRowSum_tridiagThpdWitness]
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Strict localization improvement: for `tridiagThpdWitness`, `brauerUnionRegion` is a proper
subset of the Gershgorin disc union `⋃ i, gershgorinDisc i`. -/
theorem brauerUnionRegion_tridiagThpdWitness_ssubset_gershgorin :
    brauerUnionRegion tridiagThpdWitness ⊂ ⋃ i : Fin 3, tridiagThpdWitness.gershgorinDisc i := by
  rw [ssubset_iff_subset_not_subset]
  refine ⟨brauerUnionRegion_subset_iUnion_gershgorinDisc (by decide) tridiagThpdWitness_isToeplitz,
    ?_⟩
  intro hsub
  have h5_mem : (5 : ℂ) ∈ ⋃ i : Fin 3, tridiagThpdWitness.gershgorinDisc i := by
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [Matrix.mem_gershgorinDisc_iff, tridiagThpdWitness_offDiagRowSum_one]
    have h11 : tridiagThpdWitness 1 1 = 3 := by simp [tridiagThpdWitness]
    rw [h11]
    norm_num
  have h5_brauer := (mem_brauerUnionRegion_iff (by decide)).mp (hsub h5_mem)
  rw [brauerDiskRadius_tridiagThpdWitness] at h5_brauer
  have h00 : tridiagThpdWitness 0 0 = 3 := by simp [tridiagThpdWitness]
  rw [h00] at h5_brauer
  have hnorm : ‖(5 : ℂ) - 3‖ = 2 := by norm_num
  rw [hnorm] at h5_brauer
  have hlt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  linarith

/-! ### 4. Brauer Center, Minimum Eigenvalue Radius, and Cluster Boundary $T_B$ -/

/-- Real Brauer disk center `(R 0 0).re` of `R : Matrix (Fin n) (Fin n) ℂ` (equal to the snapshot
power `P_0` for a Hermitian Toeplitz covariance matrix). -/
def brauerCenter {n : ℕ} [NeZero n] (R : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (R 0 0).re

/-- Definitional expansion of `brauerCenter`. -/
theorem brauerCenter_def {n : ℕ} [NeZero n] (R : Matrix (Fin n) (Fin n) ℂ) :
    brauerCenter R = (R 0 0).re := by
  rfl

/-- For a Hermitian matrix `R`, `R 0 0` is real and equals `(brauerCenter R : ℂ)`. -/
theorem ofReal_brauerCenter_eq_diag_of_isHermitian {n : ℕ} [NeZero n]
    {R : Matrix (Fin n) (Fin n) ℂ} (hH : R.IsHermitian) :
    (brauerCenter R : ℂ) = R 0 0 :=
  RCLike.conj_eq_iff_re.mp (hH.apply 0 0)

/-- Every positive definite matrix `R` has strictly positive Brauer center `0 < brauerCenter R`. -/
theorem brauerCenter_pos_of_posDef {n : ℕ} [NeZero n] {R : Matrix (Fin n) (Fin n) ℂ}
    (hPD : R.PosDef) :
    0 < brauerCenter R :=
  (Complex.pos_iff.mp (hPD.diag_pos (i := 0))).1

/-- Minimum Brauer disk radius centered at `brauerCenter R` enclosing all eigenvalues of a
Hermitian matrix `R`, defined by `max_i |hH.eigenvalues i - brauerCenter R|`. -/
def minEigenvalueBrauerRadius {n : ℕ} [NeZero n] (R : Matrix (Fin n) (Fin n) ℂ)
    (hH : R.IsHermitian) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty
    (fun i ↦ |hH.eigenvalues i - brauerCenter R|)

/-- Definitional expansion of `minEigenvalueBrauerRadius`. -/
theorem minEigenvalueBrauerRadius_def {n : ℕ} [NeZero n] (R : Matrix (Fin n) (Fin n) ℂ)
    (hH : R.IsHermitian) :
    minEigenvalueBrauerRadius R hH =
      (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty
        (fun i ↦ |hH.eigenvalues i - brauerCenter R|) := by
  rfl

/-- `minEigenvalueBrauerRadius R hH` is always nonnegative. -/
theorem minEigenvalueBrauerRadius_nonneg {n : ℕ} [NeZero n] (R : Matrix (Fin n) (Fin n) ℂ)
    (hH : R.IsHermitian) :
    0 ≤ minEigenvalueBrauerRadius R hH :=
  (abs_nonneg _).trans
    (Finset.le_sup' (fun i : Fin n ↦ |hH.eigenvalues i - brauerCenter R|) (Finset.mem_univ 0))

/-- Every eigenvalue of a Hermitian matrix `R` deviates from `brauerCenter R` by at most
`minEigenvalueBrauerRadius R hH`. -/
theorem abs_eigenvalues_sub_brauerCenter_le_minEigenvalueBrauerRadius {n : ℕ} [NeZero n]
    (R : Matrix (Fin n) (Fin n) ℂ) (hH : R.IsHermitian) (i : Fin n) :
    |hH.eigenvalues i - brauerCenter R| ≤ minEigenvalueBrauerRadius R hH :=
  Finset.le_sup' (fun k : Fin n ↦ |hH.eigenvalues k - brauerCenter R|) (Finset.mem_univ i)

/-- Some eigenvalue of `R` achieves `|hH.eigenvalues i - brauerCenter R| =
minEigenvalueBrauerRadius R hH`. -/
theorem exists_abs_eigenvalues_sub_brauerCenter_eq_minEigenvalueBrauerRadius {n : ℕ} [NeZero n]
    (R : Matrix (Fin n) (Fin n) ℂ) (hH : R.IsHermitian) :
    ∃ i : Fin n, |hH.eigenvalues i - brauerCenter R| = minEigenvalueBrauerRadius R hH := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty)
    (fun k : Fin n ↦ |hH.eigenvalues k - brauerCenter R|)
  exact ⟨i, hi.symm⟩

/-- Exact minimality characterization: a closed disk around `R 0 0` of radius `r` contains
`spectrum ℂ R` if and only if `minEigenvalueBrauerRadius R hH ≤ r`. -/
theorem spectrum_subset_closedBall_iff_minEigenvalueBrauerRadius_le {n : ℕ} [NeZero n]
    {R : Matrix (Fin n) (Fin n) ℂ} (hH : R.IsHermitian) {r : ℝ} :
    spectrum ℂ R ⊆ Metric.closedBall (R 0 0) r ↔ minEigenvalueBrauerRadius R hH ≤ r := by
  rw [hH.spectrum_eq_image_range, minEigenvalueBrauerRadius_def, Finset.sup'_le_iff]
  constructor
  · intro hsub i _
    have hmem : ((hH.eigenvalues i : ℝ) : ℂ) ∈ RCLike.ofReal '' Set.range hH.eigenvalues :=
      ⟨hH.eigenvalues i, ⟨i, rfl⟩, rfl⟩
    have hball := hsub hmem
    rw [Metric.mem_closedBall, dist_eq_norm, ← ofReal_brauerCenter_eq_diag_of_isHermitian hH,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hball
    exact hball
  · rintro hle _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← ofReal_brauerCenter_eq_diag_of_isHermitian hH]
    change ‖((hH.eigenvalues i : ℂ) - (brauerCenter R : ℂ))‖ ≤ r
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hle i (Finset.mem_univ i)

/-- Every spectral point of a Hermitian matrix `R` lies within `minEigenvalueBrauerRadius R hH` of
`R 0 0`. -/
theorem spectrum_subset_closedBall_minEigenvalueBrauerRadius {n : ℕ} [NeZero n]
    (R : Matrix (Fin n) (Fin n) ℂ) (hH : R.IsHermitian) :
    spectrum ℂ R ⊆ Metric.closedBall (R 0 0) (minEigenvalueBrauerRadius R hH) :=
  (spectrum_subset_closedBall_iff_minEigenvalueBrauerRadius_le hH).mpr le_rfl

/-- For a Hermitian Toeplitz matrix `R` of order `2 ≤ n`, the spectral spread
`minEigenvalueBrauerRadius R hH` is bounded above by `brauerDiskRadius R`. -/
theorem minEigenvalueBrauerRadius_le_brauerDiskRadius {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {R : Matrix (Fin n) (Fin n) ℂ} (hT : R.IsToeplitz) (hH : R.IsHermitian) :
    minEigenvalueBrauerRadius R hH ≤ brauerDiskRadius R :=
  (spectrum_subset_closedBall_iff_minEigenvalueBrauerRadius_le hH).mp
    (brauerUnionRegion_eq_closedBall hn R ▸ toeplitz_spectrum_subset_brauerUnionRegion hn hT)

private lemma exists_tridiagThpdWitness_eigenvector :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧
      tridiagThpdWitness *ᵥ v = ((3 : ℂ) + (Real.sqrt 2 : ℂ)) • v := by
  let v : Fin 3 → ℂ := fun k ↦
    if k.1 = 0 then 1 else if k.1 = 1 then (Real.sqrt 2 : ℂ) else 1
  have hv_ne : v ≠ 0 := fun h0 ↦ by simpa [v] using congr_fun h0 0
  have hsq2 : ((Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  refine ⟨v, hv_ne, funext fun i ↦ ?_⟩
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · have h00 : tridiagThpdWitness 0 0 = 3 := by simp [tridiagThpdWitness]
    have h01 : tridiagThpdWitness 0 1 = 1 := by
      rw [tridiagThpdWitness, Matrix.bandedToeplitz_apply_upper _ _ _ (by decide) (by decide)]
    have h02 : tridiagThpdWitness 0 2 = 0 := by
      rw [tridiagThpdWitness,
        Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by decide))]
    simp [v, h00, h01, h02]
  · have h10 : tridiagThpdWitness 1 0 = 1 := by
      rw [tridiagThpdWitness, Matrix.bandedToeplitz_apply_lower _ _ _ (by decide) (by decide)]
    have h11 : tridiagThpdWitness 1 1 = 3 := by simp [tridiagThpdWitness]
    have h12 : tridiagThpdWitness 1 2 = 1 := by
      rw [tridiagThpdWitness, Matrix.bandedToeplitz_apply_upper _ _ _ (by decide) (by decide)]
    dsimp [v]
    rw [h10, h11, h12]
    linear_combination -hsq2
  · have h20 : tridiagThpdWitness 2 0 = 0 := by
      rw [tridiagThpdWitness,
        Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by decide))]
    have h21 : tridiagThpdWitness 2 1 = 1 := by
      rw [tridiagThpdWitness, Matrix.bandedToeplitz_apply_lower _ _ _ (by decide) (by decide)]
    have h22 : tridiagThpdWitness 2 2 = 3 := by simp [tridiagThpdWitness]
    dsimp [v]
    rw [h20, h21, h22]
    ring

/-- Sharpness on `tridiagThpdWitness`: the minimum eigenvalue Brauer radius attains
`brauerDiskRadius tridiagThpdWitness = √2` with equality. -/
theorem minEigenvalueBrauerRadius_tridiagThpdWitness :
    minEigenvalueBrauerRadius tridiagThpdWitness tridiagThpdWitness_isHermitian = Real.sqrt 2 := by
  apply le_antisymm
  · exact (minEigenvalueBrauerRadius_le_brauerDiskRadius (by decide)
      tridiagThpdWitness_isToeplitz tridiagThpdWitness_isHermitian).trans_eq
      brauerDiskRadius_tridiagThpdWitness
  · obtain ⟨v, hv_ne, hAv⟩ := exists_tridiagThpdWitness_eigenvector
    have heig : Module.End.HasEigenvalue (Matrix.toLin' tridiagThpdWitness)
        ((3 : ℂ) + (Real.sqrt 2 : ℂ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨by simpa [Matrix.toLin'_apply] using hAv, hv_ne⟩
    have hmem : ((3 : ℂ) + (Real.sqrt 2 : ℂ)) ∈ spectrum ℂ tridiagThpdWitness :=
      (hasEigenvalue_toLin'_iff_mem_spectrum _ _).mp heig
    have hball := spectrum_subset_closedBall_minEigenvalueBrauerRadius tridiagThpdWitness
      tridiagThpdWitness_isHermitian hmem
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have h00 : tridiagThpdWitness 0 0 = 3 := by simp [tridiagThpdWitness]
    rw [h00, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      at hball
    exact hball

/-- Arithmetic mean `K⁻¹ * ∑ k, c k` of `K` Brauer disk centers `c : Fin K → ℝ`. -/
def arithMeanCenters {K : ℕ} (c : Fin K → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, c k

/-- Definitional expansion of `arithMeanCenters`. -/
theorem arithMeanCenters_def {K : ℕ} (c : Fin K → ℝ) :
    arithMeanCenters c = (K : ℝ)⁻¹ * ∑ k : Fin K, c k := by
  rfl

/-- Geometric mean `(∏ k, c k) ^ (K⁻¹)` of `K` Brauer disk centers `c : Fin K → ℝ`. -/
def geomMeanCenters {K : ℕ} (c : Fin K → ℝ) : ℝ :=
  (∏ k : Fin K, c k) ^ ((K : ℝ)⁻¹)

/-- Definitional expansion of `geomMeanCenters`. -/
theorem geomMeanCenters_def {K : ℕ} (c : Fin K → ℝ) :
    geomMeanCenters c = (∏ k : Fin K, c k) ^ ((K : ℝ)⁻¹) := by
  rfl

/-- Brauer cluster boundary threshold `T_B = (arithMeanCenters c / geomMeanCenters c) * ρ` scaling
the reference clutter radius `ρ` by the arithmetic-to-geometric mean ratio of `c`. -/
def brauerClusterThreshold {K : ℕ} (c : Fin K → ℝ) (ρ : ℝ) : ℝ :=
  (arithMeanCenters c / geomMeanCenters c) * ρ

/-- Definitional expansion of `brauerClusterThreshold`. -/
theorem brauerClusterThreshold_def {K : ℕ} (c : Fin K → ℝ) (ρ : ℝ) :
    brauerClusterThreshold c ρ = (arithMeanCenters c / geomMeanCenters c) * ρ := by
  rfl

/-- For strictly positive centers `c k > 0`, the geometric mean `geomMeanCenters c` is strictly
positive. -/
theorem geomMeanCenters_pos {K : ℕ} {c : Fin K → ℝ} (hc : ∀ k, 0 < c k) :
    0 < geomMeanCenters c :=
  Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hc k) _

/-- For `0 < K` and strictly positive centers `c k > 0`, `arithMeanCenters c` is strictly
positive. -/
theorem arithMeanCenters_pos {K : ℕ} (hK : 0 < K) {c : Fin K → ℝ} (hc : ∀ k, 0 < c k) :
    0 < arithMeanCenters c := by
  have huniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hK)) (Finset.sum_pos (fun k _ ↦ hc k) huniv)

private lemma geomMeanCenters_eq_prod_rpow {K : ℕ} {c : Fin K → ℝ} (hc : ∀ k, 0 ≤ c k) :
    geomMeanCenters c = ∏ k : Fin K, c k ^ ((K : ℝ)⁻¹) := by
  rw [geomMeanCenters_def, Real.finsetProd_rpow Finset.univ c (fun k _ ↦ hc k)]

/-- **AM–GM inequality for Brauer centers**: for `0 < K` and nonnegative centers `c`,
`geomMeanCenters c ≤ arithMeanCenters c`. -/
theorem geomMeanCenters_le_arithMeanCenters {K : ℕ} (hK : 0 < K) {c : Fin K → ℝ}
    (hc : ∀ k, 0 ≤ c k) :
    geomMeanCenters c ≤ arithMeanCenters c := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ ((K : ℝ)⁻¹ : ℝ) :=
    fun _ _ ↦ inv_nonneg.mpr hK_pos.le
  have hw_sum : (∑ _k ∈ (Finset.univ : Finset (Fin K)), (K : ℝ)⁻¹) = 1 := by
    simp [mul_inv_cancel₀ hK_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (K : ℝ)⁻¹) c
    hw_nn hw_sum (fun k _ ↦ hc k)
  rwa [← geomMeanCenters_eq_prod_rpow hc, ← Finset.mul_sum, ← arithMeanCenters_def] at hamgm

/-- **AM–GM equality characterization for Brauer centers**: for `0 < K` and positive centers
`c k > 0`, `geomMeanCenters c = arithMeanCenters c` if and only if all centers are equal. -/
theorem geomMeanCenters_eq_arithMeanCenters_iff {K : ℕ} (hK : 0 < K) {c : Fin K → ℝ}
    (hc : ∀ k, 0 < c k) :
    geomMeanCenters c = arithMeanCenters c ↔ ∀ j k : Fin K, c j = c k := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hw_pos : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 < ((K : ℝ)⁻¹ : ℝ) :=
    fun _ _ ↦ inv_pos.mpr hK_pos
  have hw_sum : (∑ _k ∈ (Finset.univ : Finset (Fin K)), (K : ℝ)⁻¹) = 1 := by
    simp [mul_inv_cancel₀ hK_pos.ne']
  have heq := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ (fun _ ↦ (K : ℝ)⁻¹) c
    hw_pos hw_sum (fun k _ ↦ (hc k).le)
  rw [← geomMeanCenters_eq_prod_rpow (fun k ↦ (hc k).le), ← Finset.mul_sum,
    ← arithMeanCenters_def] at heq
  simpa using heq

/-- For `0 < K` and positive centers `c k > 0`, the AM–GM ratio satisfies
`1 ≤ arithMeanCenters c / geomMeanCenters c`. -/
theorem one_le_arithMeanCenters_div_geomMeanCenters {K : ℕ} (hK : 0 < K) {c : Fin K → ℝ}
    (hc : ∀ k, 0 < c k) :
    1 ≤ arithMeanCenters c / geomMeanCenters c :=
  (one_le_div (geomMeanCenters_pos hc)).mpr
    (geomMeanCenters_le_arithMeanCenters hK fun k ↦ (hc k).le)

/-- **Inflation lower bound `ρ ≤ T_B`**: for `0 < K`, positive centers `c k > 0`, and `0 ≤ ρ`,
`ρ ≤ brauerClusterThreshold c ρ`. -/
theorem rho_le_brauerClusterThreshold {K : ℕ} (hK : 0 < K) {c : Fin K → ℝ} (hc : ∀ k, 0 < c k)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ ≤ brauerClusterThreshold c ρ := by
  rw [brauerClusterThreshold_def]
  simpa using mul_le_mul_of_nonneg_right (one_le_arithMeanCenters_div_geomMeanCenters hK hc) hρ

/-- Nonnegativity of `brauerClusterThreshold c ρ` for `0 < K`, `c k > 0`, and `0 ≤ ρ`. -/
theorem brauerClusterThreshold_nonneg {K : ℕ} (hK : 0 < K) {c : Fin K → ℝ} (hc : ∀ k, 0 < c k)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ brauerClusterThreshold c ρ :=
  hρ.trans (rho_le_brauerClusterThreshold hK hc hρ)

/-- Strict positivity of `brauerClusterThreshold c ρ` when `0 < K`, `c k > 0`, and `0 < ρ`. -/
theorem brauerClusterThreshold_pos {K : ℕ} (hK : 0 < K) {c : Fin K → ℝ} (hc : ∀ k, 0 < c k)
    {ρ : ℝ} (hρ : 0 < ρ) :
    0 < brauerClusterThreshold c ρ :=
  hρ.trans_le (rho_le_brauerClusterThreshold hK hc hρ.le)

/-- **Exact homogeneity characterization of `T_B = ρ`**: for `0 < K` and positive centers
`c k > 0`, `brauerClusterThreshold c ρ = ρ` holds if and only if `ρ = 0` or all centers coincide. -/
theorem brauerClusterThreshold_eq_rho_iff {K : ℕ} (hK : 0 < K) {c : Fin K → ℝ}
    (hc : ∀ k, 0 < c k) (ρ : ℝ) :
    brauerClusterThreshold c ρ = ρ ↔ ρ = 0 ∨ ∀ j k : Fin K, c j = c k := by
  have hgm_pos : 0 < geomMeanCenters c := geomMeanCenters_pos hc
  rw [brauerClusterThreshold_def]
  have hsub : (arithMeanCenters c / geomMeanCenters c) * ρ = ρ ↔
      (arithMeanCenters c / geomMeanCenters c - 1) * ρ = 0 := by
    constructor <;> intro h <;> linear_combination h
  rw [hsub, mul_eq_zero, sub_eq_zero, div_eq_one_iff_eq hgm_pos.ne', eq_comm,
    geomMeanCenters_eq_arithMeanCenters_iff hK hc, or_comm]

/-- Scale invariance of `brauerClusterThreshold` under uniform positive scaling of all centers. -/
theorem brauerClusterThreshold_smul_centers {K : ℕ} (hK : 0 < K) {c : Fin K → ℝ}
    (hc : ∀ k, 0 < c k) {α : ℝ} (hα : 0 < α) (ρ : ℝ) :
    brauerClusterThreshold (fun k ↦ α * c k) ρ = brauerClusterThreshold c ρ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have ham : arithMeanCenters (fun k ↦ α * c k) = α * arithMeanCenters c := by
    rw [arithMeanCenters_def, arithMeanCenters_def, ← Finset.mul_sum]
    ring
  have hgm : geomMeanCenters (fun k ↦ α * c k) = α * geomMeanCenters c := by
    rw [geomMeanCenters_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Real.mul_rpow (pow_nonneg hα.le K)
        (Finset.prod_nonneg fun k _ ↦ (hc k).le),
      ← Real.rpow_natCast α K, ← Real.rpow_mul hα.le, mul_inv_cancel₀ hK_pos.ne', Real.rpow_one,
      ← geomMeanCenters_def]
  rw [brauerClusterThreshold_def, brauerClusterThreshold_def, ham, hgm,
    mul_div_mul_left _ _ hα.ne']

/-! ### 5. Clutter vs Target Classification and Sample Screening -/

/-- Strict clutter-radius classification predicate `r < TB`. -/
def isClutterRadius (TB r : ℝ) : Prop := r < TB

/-- Definitional expansion of `isClutterRadius`. -/
theorem isClutterRadius_def (TB r : ℝ) : isClutterRadius TB r ↔ r < TB := by rfl

/-- Characterization of `isClutterRadius`. -/
@[simp, grind =] theorem isClutterRadius_iff {TB r : ℝ} : isClutterRadius TB r ↔ r < TB := by
  rfl

/-- Closed clutter-radius classification predicate `r ≤ TB`. -/
def isClutterRadiusClosed (TB r : ℝ) : Prop := r ≤ TB

/-- Definitional expansion of `isClutterRadiusClosed`. -/
theorem isClutterRadiusClosed_def (TB r : ℝ) : isClutterRadiusClosed TB r ↔ r ≤ TB := by rfl

/-- Characterization of `isClutterRadiusClosed`. -/
@[simp, grind =] theorem isClutterRadiusClosed_iff {TB r : ℝ} :
    isClutterRadiusClosed TB r ↔ r ≤ TB := by
  rfl

/-- Strict clutter classification implies closed clutter classification. -/
theorem isClutterRadius_imp_closed {TB r : ℝ} (h : isClutterRadius TB r) :
    isClutterRadiusClosed TB r :=
  h.le

/-- Complementary target-radius classification predicate `TB ≤ r`. -/
def isTargetRadius (TB r : ℝ) : Prop := TB ≤ r

/-- Definitional expansion of `isTargetRadius`. -/
theorem isTargetRadius_def (TB r : ℝ) : isTargetRadius TB r ↔ TB ≤ r := by rfl

/-- Characterization of `isTargetRadius`. -/
@[simp, grind =] theorem isTargetRadius_iff {TB r : ℝ} : isTargetRadius TB r ↔ TB ≤ r := by rfl

/-- Logical complementarity `¬ isClutterRadius TB r ↔ isTargetRadius TB r`. -/
theorem not_isClutterRadius_iff_isTargetRadius {TB r : ℝ} :
    ¬ isClutterRadius TB r ↔ isTargetRadius TB r :=
  not_lt

/-- Screened finset of clutter-plus-noise training sample indices `q : Fin Q` satisfying
`rad q < TB`. -/
def screenClutterIndices {Q : ℕ} (TB : ℝ) (rad : Fin Q → ℝ) : Finset (Fin Q) :=
  Finset.univ.filter fun q ↦ rad q < TB

/-- Definitional expansion of `screenClutterIndices`. -/
theorem screenClutterIndices_def {Q : ℕ} (TB : ℝ) (rad : Fin Q → ℝ) :
    screenClutterIndices TB rad = Finset.univ.filter fun q ↦ rad q < TB := by
  rfl

/-- Membership characterization for `screenClutterIndices`. -/
@[simp, grind =] theorem mem_screenClutterIndices_iff {Q : ℕ} {TB : ℝ} {rad : Fin Q → ℝ}
    {q : Fin Q} :
    q ∈ screenClutterIndices TB rad ↔ rad q < TB := by
  simp [screenClutterIndices_def]

/-- Every screened clutter index `q ∈ screenClutterIndices TB rad` satisfies
`isClutterRadius TB (rad q)`. -/
theorem isClutterRadius_of_mem_screenClutterIndices {Q : ℕ} {TB : ℝ} {rad : Fin Q → ℝ}
    {q : Fin Q} (hq : q ∈ screenClutterIndices TB rad) :
    isClutterRadius TB (rad q) :=
  mem_screenClutterIndices_iff.mp hq

/-- Complementary finset of target-bearing sample indices `q : Fin Q` satisfying `TB ≤ rad q`. -/
def screenTargetIndices {Q : ℕ} (TB : ℝ) (rad : Fin Q → ℝ) : Finset (Fin Q) :=
  Finset.univ.filter fun q ↦ TB ≤ rad q

/-- Definitional expansion of `screenTargetIndices`. -/
theorem screenTargetIndices_def {Q : ℕ} (TB : ℝ) (rad : Fin Q → ℝ) :
    screenTargetIndices TB rad = Finset.univ.filter fun q ↦ TB ≤ rad q := by
  rfl

/-- Membership characterization for `screenTargetIndices`. -/
@[simp, grind =] theorem mem_screenTargetIndices_iff {Q : ℕ} {TB : ℝ} {rad : Fin Q → ℝ}
    {q : Fin Q} :
    q ∈ screenTargetIndices TB rad ↔ TB ≤ rad q := by
  simp [screenTargetIndices_def]

/-- `screenClutterIndices TB rad` and `screenTargetIndices TB rad` are disjoint. -/
theorem disjoint_screenClutterIndices_screenTargetIndices {Q : ℕ} (TB : ℝ) (rad : Fin Q → ℝ) :
    Disjoint (screenClutterIndices TB rad) (screenTargetIndices TB rad) := by
  rw [Finset.disjoint_left]
  intro q hcl htg
  exact (mem_screenClutterIndices_iff.mp hcl).not_ge (mem_screenTargetIndices_iff.mp htg)

/-- `screenClutterIndices TB rad` and `screenTargetIndices TB rad` partition `Finset.univ`. -/
theorem screenClutterIndices_union_screenTargetIndices {Q : ℕ} (TB : ℝ) (rad : Fin Q → ℝ) :
    screenClutterIndices TB rad ∪ screenTargetIndices TB rad = Finset.univ := by
  ext q
  simp only [Finset.mem_union, mem_screenClutterIndices_iff, mem_screenTargetIndices_iff,
    Finset.mem_univ, iff_true]
  exact lt_or_ge (rad q) TB

/-- Threshold monotonicity of `screenClutterIndices`. -/
theorem screenClutterIndices_mono {Q : ℕ} {TB₁ TB₂ : ℝ} (hTB : TB₁ ≤ TB₂) (rad : Fin Q → ℝ) :
    screenClutterIndices TB₁ rad ⊆ screenClutterIndices TB₂ rad := by
  intro q hq
  exact mem_screenClutterIndices_iff.mpr ((mem_screenClutterIndices_iff.mp hq).trans_le hTB)

/-- Exact spectral characterization of clutter screening by `minEigenvalueBrauerRadius`: sample
`q` is screened as clutter if and only if every spectral value of `R q` lies strictly inside the
open Brauer cluster disk `{z : ℂ | ‖z - R q 0 0‖ < TB}`. -/
theorem mem_screenClutterIndices_minEigenvalueBrauerRadius_iff {Q n : ℕ} [NeZero n] {TB : ℝ}
    {R : Fin Q → Matrix (Fin n) (Fin n) ℂ} (hH : ∀ q, (R q).IsHermitian) {q : Fin Q} :
    q ∈ screenClutterIndices TB (fun k ↦ minEigenvalueBrauerRadius (R k) (hH k)) ↔
      spectrum ℂ (R q) ⊆ {z : ℂ | ‖z - R q 0 0‖ < TB} := by
  rw [mem_screenClutterIndices_iff]
  constructor
  · intro hlt z hz
    have hle := Metric.mem_closedBall.mp
      (spectrum_subset_closedBall_minEigenvalueBrauerRadius (R q) (hH q) hz)
    rw [dist_eq_norm] at hle
    exact hle.trans_lt hlt
  · intro hsub
    obtain ⟨i₀, hi₀⟩ :=
      exists_abs_eigenvalues_sub_brauerCenter_eq_minEigenvalueBrauerRadius (R q) (hH q)
    have hmem : (((hH q).eigenvalues i₀ : ℝ) : ℂ) ∈ spectrum ℂ (R q) := by
      rw [(hH q).spectrum_eq_image_range]
      exact ⟨(hH q).eigenvalues i₀, ⟨i₀, rfl⟩, rfl⟩
    have hlt : ‖(((hH q).eigenvalues i₀ : ℝ) : ℂ) - R q 0 0‖ < TB := hsub hmem
    rw [← ofReal_brauerCenter_eq_diag_of_isHermitian (hH q), ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, hi₀] at hlt
    exact hlt

/-- Exact spectral characterization of target screening by `minEigenvalueBrauerRadius`: sample `q`
is classified as target-bearing if and only if at least one spectral value of `R q` lies outside
the open Brauer cluster disk `{z : ℂ | ‖z - R q 0 0‖ < TB}`. -/
theorem mem_screenTargetIndices_minEigenvalueBrauerRadius_iff {Q n : ℕ} [NeZero n] {TB : ℝ}
    {R : Fin Q → Matrix (Fin n) (Fin n) ℂ} (hH : ∀ q, (R q).IsHermitian) {q : Fin Q} :
    q ∈ screenTargetIndices TB (fun k ↦ minEigenvalueBrauerRadius (R k) (hH k)) ↔
      ∃ z ∈ spectrum ℂ (R q), TB ≤ ‖z - R q 0 0‖ := by
  have hiff : q ∈ screenTargetIndices TB (fun k ↦ minEigenvalueBrauerRadius (R k) (hH k)) ↔
      ¬ q ∈ screenClutterIndices TB (fun k ↦ minEigenvalueBrauerRadius (R k) (hH k)) := by
    rw [mem_screenTargetIndices_iff, mem_screenClutterIndices_iff, not_lt]
  rw [hiff, mem_screenClutterIndices_minEigenvalueBrauerRadius_iff hH, Set.not_subset]
  simp only [Set.mem_ofPred_eq, not_lt]

/-- For Toeplitz matrices `R q` of order `2 ≤ n`, screening by `brauerDiskRadius (R q) < TB`
ensures that every eigenvalue / spectral point of `R q` lies strictly inside
`{z : ℂ | ‖z - R q 0 0‖ < TB}`. -/
theorem spectrum_subset_ball_of_mem_screenClutterIndices_brauerDiskRadius {Q n : ℕ} [NeZero n]
    (hn : 2 ≤ n) {TB : ℝ} {R : Fin Q → Matrix (Fin n) (Fin n) ℂ}
    (hT : ∀ q, (R q).IsToeplitz) {q : Fin Q}
    (hq : q ∈ screenClutterIndices TB (fun k ↦ brauerDiskRadius (R k))) :
    spectrum ℂ (R q) ⊆ {z : ℂ | ‖z - R q 0 0‖ < TB} := by
  intro z hz
  have hmem := toeplitz_spectrum_subset_brauerUnionRegion hn (hT q) hz
  rw [mem_brauerUnionRegion_iff hn] at hmem
  exact hmem.trans_lt (mem_screenClutterIndices_iff.mp hq)

/-- For Hermitian Toeplitz matrices of order `2 ≤ n`, screening by `brauerDiskRadius` is
conservative inside screening by `minEigenvalueBrauerRadius`. -/
theorem screenClutterIndices_brauerDiskRadius_subset_minEigenvalue {Q n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (TB : ℝ) {R : Fin Q → Matrix (Fin n) (Fin n) ℂ}
    (hT : ∀ q, (R q).IsToeplitz) (hH : ∀ q, (R q).IsHermitian) :
    screenClutterIndices TB (fun k ↦ brauerDiskRadius (R k)) ⊆
      screenClutterIndices TB (fun k ↦ minEigenvalueBrauerRadius (R k) (hH k)) := by
  intro q hq
  rw [mem_screenClutterIndices_iff] at hq ⊢
  exact (minEigenvalueBrauerRadius_le_brauerDiskRadius hn (hT q) (hH q)).trans_lt hq

/-- **End-to-end THPD Brauer cluster screening theorem**: for `0 < Q`, `2 ≤ n`, a training family
`R : Fin Q → Matrix (Fin n) (Fin n) ℂ` of Toeplitz positive definite covariance matrices, and
`0 ≤ ρ`, every center `brauerCenter (R q)` is strictly positive, the cluster boundary
`TB = brauerClusterThreshold (fun k ↦ brauerCenter (R k)) ρ` satisfies `ρ ≤ TB`, and every
screened clutter sample `q` matches both conservative `brauerDiskRadius` inclusion and exact
eigenvalue localization inside `{z : ℂ | ‖z - R q 0 0‖ < TB}`. -/
theorem thpd_brauerCluster_screening {Q n : ℕ} (hQ : 0 < Q) (hn : 2 ≤ n)
    {R : Fin Q → Matrix (Fin n) (Fin n) ℂ} (hT : ∀ q, (R q).IsToeplitz)
    (hPD : ∀ q, (R q).PosDef) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    have : NeZero n := ⟨by omega⟩
    let c : Fin Q → ℝ := fun k ↦ brauerCenter (R k)
    let TB : ℝ := brauerClusterThreshold c ρ
    (∀ q, 0 < c q) ∧
      ρ ≤ TB ∧
      (∀ q, minEigenvalueBrauerRadius (R q) (hPD q).isHermitian ≤ brauerDiskRadius (R q)) ∧
      (∀ q ∈ screenClutterIndices TB (fun k ↦ minEigenvalueBrauerRadius (R k) (hPD k).isHermitian),
        (R q).IsToeplitz ∧ (R q).PosDef ∧ spectrum ℂ (R q) ⊆ {z : ℂ | ‖z - R q 0 0‖ < TB}) := by
  have : NeZero n := ⟨by omega⟩
  dsimp only
  have hc : ∀ q, 0 < brauerCenter (R q) := fun q ↦ brauerCenter_pos_of_posDef (hPD q)
  refine ⟨hc, rho_le_brauerClusterThreshold hQ hc hρ,
    fun q ↦ minEigenvalueBrauerRadius_le_brauerDiskRadius hn (hT q) (hPD q).isHermitian,
    fun q hq ↦ ⟨hT q, hPD q, ?_⟩⟩
  exact (mem_screenClutterIndices_minEigenvalueBrauerRadius_iff
    (fun k ↦ (hPD k).isHermitian)).mp hq

/-- Concrete `2`-sample `3 × 3` THPD non-vacuity witness demonstrating strict center heterogeneity
(`1 < TB`) and exact clutter-vs-target separation (`screenClutterIndices = {0}`,
`screenTargetIndices = {1}`). -/
theorem thpd_screening_twoSample_witness :
    ∃ (R : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (hPD : ∀ q, (R q).PosDef),
      (∀ q, (R q).IsToeplitz) ∧
        let c : Fin 2 → ℝ := fun q ↦ brauerCenter (R q)
        let TB : ℝ := brauerClusterThreshold c 1
        let rad : Fin 2 → ℝ := fun q ↦ minEigenvalueBrauerRadius (R q) (hPD q).isHermitian
        1 < TB ∧
          screenClutterIndices TB rad = {0} ∧
          screenTargetIndices TB rad = {1} := by
  let R₀ : Matrix (Fin 3) (Fin 3) ℂ :=
    (2⁻¹ : ℂ) • tridiagThpdWitness + (3 / 2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let R₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    tridiagThpdWitness + (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let R : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun q ↦ if q = 0 then R₀ else R₁
  have hT₀ : R₀.IsToeplitz :=
    (tridiagThpdWitness_isToeplitz.smul (2⁻¹ : ℂ)).add (Matrix.isToeplitz_smul_one _)
  have hT₁ : R₁.IsToeplitz := tridiagThpdWitness_isToeplitz.add Matrix.isToeplitz_one
  have hT : ∀ q, (R q).IsToeplitz := fun q ↦ by
    fin_cases q <;> dsimp only [Fin.zero_eta, Fin.mk_one, R] <;> simp [hT₀, hT₁]
  have hPD₀ : R₀.PosDef := by
    have hreal : ((2⁻¹ : ℝ) • tridiagThpdWitness +
        (3 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef :=
      (tridiagThpdWitness_posDef.smul (a := (2⁻¹ : ℝ)) (by norm_num)).add
        ((Matrix.PosDef.one : (1 : Matrix (Fin 3) (Fin 3) ℂ).PosDef).smul
          (a := (3 / 2 : ℝ)) (by norm_num))
    have heq : ((2⁻¹ : ℝ) • tridiagThpdWitness +
        (3 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = R₀ := by
      ext i j
      simp [R₀, Complex.real_smul]
    rwa [heq] at hreal
  have hPD₁ : R₁.PosDef := tridiagThpdWitness_posDef.add Matrix.PosDef.one
  have hPD : ∀ q, (R q).PosDef := fun q ↦ by
    fin_cases q
    · exact hPD₀
    · exact hPD₁
  have hrow₀ : ∀ i : Fin 3, R₀.offDiagRowSum i ≤ 1 := by
    intro i
    have hscale : R₀.offDiagRowSum i = (2⁻¹ : ℝ) * tridiagThpdWitness.offDiagRowSum i := by
      rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [R₀, Matrix.one_apply_ne hne]
    rw [hscale]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tridiagThpdWitness_offDiagRowSum_zero,
        tridiagThpdWitness_offDiagRowSum_one, tridiagThpdWitness_offDiagRowSum_two] <;>
      norm_num
  refine ⟨R, hPD, hT, ?_⟩
  dsimp only
  set c : Fin 2 → ℝ := fun q ↦ brauerCenter (R q)
  set TB : ℝ := brauerClusterThreshold c 1
  set rad : Fin 2 → ℝ := fun q ↦ minEigenvalueBrauerRadius (R q) (hPD q).isHermitian
  have hc0 : c 0 = 3 := by simp [c, R, R₀, brauerCenter_def, tridiagThpdWitness]; norm_num
  have hc1 : c 1 = 4 := by simp [c, R, R₁, brauerCenter_def, tridiagThpdWitness]; norm_num
  have hc_pos : ∀ q, 0 < c q := fun q ↦ brauerCenter_pos_of_posDef (hPD q)
  have hTB_ge : 1 ≤ TB := rho_le_brauerClusterThreshold (by decide) hc_pos zero_le_one
  have hTB_ne : TB ≠ 1 := by
    intro heq
    rcases (brauerClusterThreshold_eq_rho_iff (by decide) hc_pos 1).mp heq with h0 | hall
    · norm_num at h0
    · have h01 := hall 0 1
      linarith
  have hTB_gt1 : 1 < TB := lt_of_le_of_ne hTB_ge hTB_ne.symm
  have hrad0_le1 : rad 0 ≤ 1 := by
    have hle := minEigenvalueBrauerRadius_le_brauerDiskRadius (by decide) (hT 0)
      (hPD 0).isHermitian
    refine hle.trans ?_
    have hmax := brauerDiskRadius_le_max_offDiagRowSum (R 0)
    refine hmax.trans ?_
    rw [Finset.sup'_le_iff]
    intro i _
    simpa [R] using hrow₀ i
  have hTB_lt_sqrt2 : TB < Real.sqrt 2 := by
    have ham : arithMeanCenters c = 7 / 2 := by
      rw [arithMeanCenters_def, Fin.sum_univ_two, hc0, hc1]
      norm_num
    have hgm_sq : geomMeanCenters c ^ 2 = 12 := by
      rw [geomMeanCenters_def, Fin.prod_univ_two, hc0, hc1]
      norm_num
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hgm_pos : 0 < geomMeanCenters c := geomMeanCenters_pos hc_pos
    have hTB_eq : TB = (7 / 2) / geomMeanCenters c := by
      change brauerClusterThreshold c 1 = (7 / 2) / geomMeanCenters c
      rw [brauerClusterThreshold_def, ham, mul_one]
    rw [hTB_eq, div_lt_iff₀ hgm_pos]
    have hsq_lt : (7 / 2 : ℝ) ^ 2 < (Real.sqrt 2 * geomMeanCenters c) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hgm_sq]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.sqrt_nonneg 2) hgm_pos.le) hsq_lt
  have hrad1_eq : rad 1 = Real.sqrt 2 := by
    apply le_antisymm
    · have hle := minEigenvalueBrauerRadius_le_brauerDiskRadius (by decide) (hT 1)
        (hPD 1).isHermitian
      have hbd : brauerDiskRadius (R 1) = Real.sqrt 2 := by
        have hsame : ∀ i : Fin 3, (R 1).offDiagRowSum i = tridiagThpdWitness.offDiagRowSum i := by
          intro i
          rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [R, R₁, Matrix.one_apply_ne (Finset.mem_erase.mp hj).1.symm]
        rw [brauerDiskRadius_of_two_le (by decide), ← brauerDiskRadius_tridiagThpdWitness,
          brauerDiskRadius_of_two_le (by decide)]
        exact Finset.sup'_congr (offDiagPairs_nonempty (by decide)) rfl fun p _ ↦ by
          rw [hsame p.1, hsame p.2]
      exact hle.trans_eq hbd
    · obtain ⟨v, hv_ne, hAv₀⟩ := exists_tridiagThpdWitness_eigenvector
      have hAv : R₁ *ᵥ v = ((4 : ℂ) + (Real.sqrt 2 : ℂ)) • v := by
        rw [Matrix.add_mulVec, hAv₀, Matrix.one_mulVec]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have heig : Module.End.HasEigenvalue (Matrix.toLin' (R 1))
          ((4 : ℂ) + (Real.sqrt 2 : ℂ)) :=
        Module.End.hasEigenvalue_of_hasEigenvector
          ⟨by simpa [R, Matrix.toLin'_apply] using hAv, hv_ne⟩
      have hmem : ((4 : ℂ) + (Real.sqrt 2 : ℂ)) ∈ spectrum ℂ (R 1) :=
        (hasEigenvalue_toLin'_iff_mem_spectrum _ _).mp heig
      have hball := spectrum_subset_closedBall_minEigenvalueBrauerRadius (R 1)
        (hPD 1).isHermitian hmem
      rw [Metric.mem_closedBall, dist_eq_norm] at hball
      have h00 : R 1 0 0 = 4 := by simp [R, R₁, tridiagThpdWitness]; norm_num
      rw [h00, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2)] at hball
      exact hball
  refine ⟨hTB_gt1, ?_, ?_⟩
  · ext q
    rw [mem_screenClutterIndices_iff, Finset.mem_singleton]
    fin_cases q
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hrad0_le1.trans_lt hTB_gt1⟩
    · exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr (hTB_lt_sqrt2.le.trans_eq hrad1_eq.symm)),
        fun h10 ↦ absurd h10 (by decide)⟩
  · ext q
    rw [mem_screenTargetIndices_iff, Finset.mem_singleton]
    fin_cases q
    · exact ⟨fun hle ↦ absurd hle (not_le.mpr (hrad0_le1.trans_lt hTB_gt1)),
        fun h01 ↦ absurd h01 (by decide)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hTB_lt_sqrt2.le.trans_eq hrad1_eq.symm⟩

end Papers.arxiv_2501_03255
