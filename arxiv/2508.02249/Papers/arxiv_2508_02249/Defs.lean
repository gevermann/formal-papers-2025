module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kuhlmann, Robert Weismantel, "A
   Threshold Number for the Shortest Vector Problem in the Infinity Norm", arXiv:2508.02249
   (v4), https://arxiv.org/abs/2508.02249v4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions for the $\ell_\infty$ Shortest Vector Threshold Phenomenon

This module defines the fundamental notions of $\Delta$-modular, row $\Delta$-modular, and totally
$\Delta$-modular integer matrices, Camion bases,
the $\ell_\infty$-norm shortest-vector threshold functions $f(\Delta)$ and $\overline{f}(\Delta)$,
the subspace determinant bound $\Delta_I$, the full-rank subdeterminant greatest common divisor
$\gcd(A)$, vector support, standard-form integer linear program optimality, and the algorithm
output/result types.

## Main declarations

- `Papers.arxiv_2508_02249.IsDeltaModular`: full-column-rank $\Delta$-modular integer matrix
  (Definition `\label{def_delta}`).
- `Papers.arxiv_2508_02249.IsRowDeltaModular`: full-row-rank matrix whose transpose is
  $\Delta$-modular.
- `Papers.arxiv_2508_02249.IsTotallyDeltaModular`: integer matrix whose $k \times k$ minors are
  all bounded by $\Delta$ in absolute value for every $k \le m$ (together with full row rank and
  attainment of $\Delta$ as a full-rank subdeterminant).
- `Papers.arxiv_2508_02249.IsCamionBasis`: invertible full-rank submatrix $B$ of $A$ such that
  some column signing $A B^{-1} \mathrm{diag}(\sigma)$ has every row non-negative or non-positive
  (Definition `\label{def_camionbasis}`).
- `Papers.arxiv_2508_02249.intVecInfNorm`: integer $\ell_\infty$ norm
  $\|v\|_\infty = \max_i |v_i| \in \mathbb{N}$.
- `Papers.arxiv_2508_02249.svThresholdSet`, `Papers.arxiv_2508_02249.svThreshold`: the
  threshold dimension defined in `\eqref{supremum}` (proved equal to $\Delta - 1$ in Theorem
  `\label{thm_shortest_vector}`).
- `Papers.arxiv_2508_02249.subspaceMaxDet`, `Papers.arxiv_2508_02249.subspaceSvThresholdSet`,
  `Papers.arxiv_2508_02249.subspaceSvThreshold`: the subspace maximum determinant $\Delta_I$ and
  subspace threshold supremum (Lemma `\label{lemma_subspaces_to_fullrank}`).
- `Papers.arxiv_2508_02249.fullRankRowSubdetGcd`,
  `Papers.arxiv_2508_02249.fullRankColSubdetGcd`: greatest common divisor of all full-rank
  subdeterminants of an integer matrix.
- `Papers.arxiv_2508_02249.vecSupport`, `Papers.arxiv_2508_02249.IsOptimalStandardILP`:
  vector support and optimal integer solutions for standard-form integer linear programs
  `\eqref{ilp_standard_form}`.
- `Papers.arxiv_2508_02249.SvpAlgorithmOutput`, `Papers.arxiv_2508_02249.SvpAlgorithmResult`:
  output and execution trace record types for Algorithm `\label{algorithm_main}`.

## Source correspondence

Corresponds to definitions and notation in Sections 1–5 of
`shortest_vector.tex` (`arXiv:2508.02249v4`):
- `\label{def_delta}`: `IsDeltaModular`.
- `\label{def_camionbasis}`: `IsCamionBasis`.
- `\eqref{supremum}`: `svThresholdSet`, `svThreshold`.
- `\label{ilp_standard_form}`: `IsOptimalStandardILP`, `vecSupport`.
- Section `\label{sec_standard_form_proofs}`: `subspaceMaxDet`, `subspaceSvThreshold`,
  `fullRankRowSubdetGcd`, `fullRankColSubdetGcd`.
- Algorithm `\label{algorithm_main}`: `SvpAlgorithmOutput`, `SvpAlgorithmResult`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_02249

open Matrix

/-! ### Integer $\ell_\infty$ norm and vector support -/

/-- The integer $\ell_\infty$ norm $\|v\|_\infty = \max_{i} |v_i|$ of a vector `v : Fin m → ℤ`,
valued in `ℕ` (equal to `0` when `m = 0`). -/
def intVecInfNorm {m : ℕ} (v : Fin m → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin m ↦ (v i).natAbs

/-- Definitional unfolding of `intVecInfNorm`. -/
lemma intVecInfNorm_def {m : ℕ} (v : Fin m → ℤ) :
    intVecInfNorm v = Finset.univ.sup fun i : Fin m ↦ (v i).natAbs := by
  rfl

/-- `intVecInfNorm v ≤ k` holds if and only if `|v i| ≤ k` for every coordinate `i`. -/
@[simp]
lemma intVecInfNorm_le_iff {m : ℕ} {v : Fin m → ℤ} {k : ℕ} :
    intVecInfNorm v ≤ k ↔ ∀ i : Fin m, (v i).natAbs ≤ k := by
  simp [intVecInfNorm, Finset.sup_le_iff]

/-- Coordinatewise signed bound equivalent to `intVecInfNorm v ≤ 1`. -/
lemma intVecInfNorm_le_one_iff {m : ℕ} {v : Fin m → ℤ} :
    intVecInfNorm v ≤ 1 ↔ ∀ i : Fin m, -(1 : ℤ) ≤ v i ∧ v i ≤ 1 := by
  rw [intVecInfNorm_le_iff]
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro h
    have habs : |v i| ≤ (1 : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    exact abs_le.mp habs
  · intro ⟨h1, h2⟩
    have habs : |v i| ≤ (1 : ℤ) := abs_le.mpr ⟨h1, h2⟩
    have hnat : ((v i).natAbs : ℤ) ≤ 1 := by simpa [Int.natCast_natAbs] using habs
    exact_mod_cast hnat

/-- `intVecInfNorm v = 0` holds if and only if `v = 0`. -/
@[simp]
lemma intVecInfNorm_eq_zero_iff {m : ℕ} {v : Fin m → ℤ} :
    intVecInfNorm v = 0 ↔ v = 0 := by
  rw [← Nat.le_zero, intVecInfNorm_le_iff]
  constructor
  · intro h
    ext i
    exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h i))
  · intro hv i
    simp [hv]

/-- If `v ≠ 0` and `intVecInfNorm v ≤ 1`, then `intVecInfNorm v = 1`. -/
lemma intVecInfNorm_eq_one_of_ne_zero {m : ℕ} {v : Fin m → ℤ}
    (hv : v ≠ 0) (hle : intVecInfNorm v ≤ 1) : intVecInfNorm v = 1 := by
  have hpos : 0 < intVecInfNorm v :=
    Nat.pos_of_ne_zero (mt intVecInfNorm_eq_zero_iff.mp hv)
  omega

/-- Negation preserves `intVecInfNorm`. -/
@[simp]
lemma intVecInfNorm_neg {m : ℕ} (v : Fin m → ℤ) :
    intVecInfNorm (-v) = intVecInfNorm v := by
  simp [intVecInfNorm]

/-- `intVecInfNorm v` equals the standard real $\ell_\infty$ norm on `Fin m → ℝ`. -/
theorem intVecInfNorm_cast_eq_norm {m : ℕ} (v : Fin m → ℤ) :
    (intVecInfNorm v : ℝ) = ‖fun i : Fin m ↦ (v i : ℝ)‖ := by
  rw [Pi.norm_def]
  have hentry : ∀ i : Fin m, ‖(v i : ℝ)‖₊ = ((v i).natAbs : NNReal) := fun i ↦ by
    apply NNReal.eq
    simp [Real.norm_eq_abs, Int.cast_abs]
  simp only [intVecInfNorm, hentry]
  have hmap : ((Finset.univ.sup fun i : Fin m ↦ (v i).natAbs : ℕ) : NNReal) =
      Finset.univ.sup fun i : Fin m ↦ ((v i).natAbs : NNReal) :=
    Finset.apply_sup_eq_sup_comp (s := (Finset.univ : Finset (Fin m)))
      (f := fun i : Fin m ↦ (v i).natAbs) (g := (Nat.cast : ℕ → NNReal))
      (fun a b ↦ Nat.cast_max a b) Nat.cast_zero
  rw [← hmap]
  rfl

/-- Coordinatewise integer-norm lower bound `2 ≤ intVecInfNorm v` means `∃ i, 2 ≤ |v i|`. -/
lemma two_le_intVecInfNorm_iff {m : ℕ} {v : Fin m → ℤ} :
    2 ≤ intVecInfNorm v ↔ ∃ i : Fin m, 2 ≤ (v i).natAbs := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hle : intVecInfNorm v ≤ 1 := intVecInfNorm_le_iff.mpr fun i ↦ Nat.lt_succ_iff.mp (hnot i)
    omega
  · rintro ⟨i, hi⟩
    exact le_trans hi (Finset.le_sup (f := fun j : Fin m ↦ (v j).natAbs) (Finset.mem_univ i))

/-- The support $\mathrm{supp}(x) = \{ i \in \mathrm{Fin}\, n \mid x_i \ne 0 \}$ of a vector
`x : Fin n → R`. -/
def vecSupport {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] (x : Fin n → R) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

/-- Definitional unfolding of `vecSupport`. -/
lemma vecSupport_def {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] (x : Fin n → R) :
    vecSupport x = Finset.univ.filter fun i ↦ x i ≠ 0 := by
  rfl

/-- Membership in `vecSupport x`. -/
@[simp]
lemma mem_vecSupport_iff {n : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {x : Fin n → R} {i : Fin n} :
    i ∈ vecSupport x ↔ x i ≠ 0 := by
  simp [vecSupport]

/-! ### Full column/row rank and $\Delta$-modularity -/

/-- A matrix `A : Matrix (Fin m) (Fin n) ℤ` has full column rank if `A.rank = n` (equivalently
`A.mulVec` is injective over `ℤ`, or over `ℚ`/`ℝ`). -/
def HasFullColRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  A.rank = n

/-- Definitional unfolding of `HasFullColRank`. -/
lemma hasFullColRank_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    HasFullColRank A = (A.rank = n) := by
  rfl

/-- `HasFullColRank A` holds if and only if `A.mulVec` is injective on `Fin n → ℤ`. -/
theorem hasFullColRank_iff_mulVec_injective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} :
    HasFullColRank A ↔ Function.Injective A.mulVec := by
  have h := Matrix.rank_eq_card_iff_mulVec_injective A
  simpa [HasFullColRank, Fintype.card_fin] using h

/-- Full column rank implies `n ≤ m`. -/
lemma HasFullColRank.le_rows {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullColRank A) : n ≤ m := by
  have h1 := Matrix.rank_le_height A
  rw [HasFullColRank] at hA
  omega

/-- Full column rank over `ℤ` implies `A *ᵥ z = 0 ↔ z = 0` for `z : Fin n → ℤ`. -/
lemma HasFullColRank.mulVec_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullColRank A) {z : Fin n → ℤ} (hz : z ≠ 0) : A *ᵥ z ≠ 0 := by
  intro h
  apply hz
  apply (hasFullColRank_iff_mulVec_injective.mp hA)
  simpa using h

/-- Full column rank implies the columns of `A` are linearly independent over `ℤ`. -/
lemma HasFullColRank.linearIndependent_cols {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullColRank A) : LinearIndependent ℤ A.col := by
  have hinj : Function.Injective A.mulVec := hasFullColRank_iff_mulVec_injective.mp hA
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : A *ᵥ g = 0 := by
    ext i
    have hgi := congrFun hg i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hgi
  have hg0 : g = 0 := hinj (by simpa using hmul)
  intro i
  exact congrFun hg0 i

/-- Full column rank implies there exists an invertible $n \times n$ submatrix of `A` (given by
a row selection `r : Fin n → Fin m`). -/
theorem HasFullColRank.exists_submatrix_det_ne_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : HasFullColRank A) :
    ∃ r : Fin n → Fin m, (A.submatrix r id).det ≠ 0 := by
  have hli_row : LinearIndependent ℤ Aᵀ.row := hA.linearIndependent_cols
  obtain ⟨e, he⟩ := (Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero
    (A := Aᵀ)).mp hli_row
  refine ⟨e, ?_⟩
  have hdet : (A.submatrix e id).det = (Aᵀ.submatrix id e).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hdet]
  exact he

/-- Definition `\label{def_delta}`: A matrix `A : Matrix (Fin m) (Fin n) ℤ` is `Δ`-modular if
it has full column rank, every $n \times n$ submatrix `A.submatrix r id` satisfies
`|(A.submatrix r id).det| ≤ Δ`, and at least one $n \times n$ submatrix attains
`|(A.submatrix r id).det| = Δ`. -/
def IsDeltaModular {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  HasFullColRank A ∧
    (∀ r : Fin n → Fin m, (A.submatrix r id).det.natAbs ≤ Δ) ∧
    (∃ r : Fin n → Fin m, (A.submatrix r id).det.natAbs = Δ)

/-- Definitional unfolding of `IsDeltaModular`. -/
lemma isDeltaModular_def {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    IsDeltaModular Δ A =
      (HasFullColRank A ∧
        (∀ r : Fin n → Fin m, (A.submatrix r id).det.natAbs ≤ Δ) ∧
        (∃ r : Fin n → Fin m, (A.submatrix r id).det.natAbs = Δ)) := by
  rfl

/-- Unfolding equivalence for `IsDeltaModular`. -/
@[simp]
lemma isDeltaModular_iff {m n : ℕ} {Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} :
    IsDeltaModular Δ A ↔
      HasFullColRank A ∧
        (∀ r : Fin n → Fin m, (A.submatrix r id).det.natAbs ≤ Δ) ∧
        (∃ r : Fin n → Fin m, (A.submatrix r id).det.natAbs = Δ) :=
  Iff.rfl

/-- Every `Δ`-modular matrix satisfies `1 ≤ Δ` (since it has full column rank, hence a nonzero
full-rank subdeterminant). -/
lemma IsDeltaModular.one_le {m n : ℕ} {Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsDeltaModular Δ A) : 1 ≤ Δ := by
  obtain ⟨r, hr⟩ := hA.1.exists_submatrix_det_ne_zero
  have hle := hA.2.1 r
  have hpos : 0 < (A.submatrix r id).det.natAbs := Int.natAbs_pos.mpr hr
  omega

/-- Right-multiplication by a unimodular matrix `U : Matrix (Fin n) (Fin n) ℤ` (`|det U| = 1`)
preserves `IsDeltaModular Δ`. -/
theorem IsDeltaModular.mul_unimodular {m n : ℕ} {Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsDeltaModular Δ A) {U : Matrix (Fin n) (Fin n) ℤ} (hU : U.det.natAbs = 1) :
    IsDeltaModular Δ (A * U) := by
  have hU_unit : IsUnit U.det := Int.isUnit_iff_natAbs_eq.mpr hU
  refine ⟨?_, ?_, ?_⟩
  · rw [HasFullColRank, Matrix.rank_mul_eq_left_of_isUnit_det U A hU_unit]
    exact hA.1
  · intro r
    have hsub : (A * U).submatrix r id = A.submatrix r id * U := by
      ext i j; simp [Matrix.mul_apply, Matrix.submatrix]
    rw [hsub, Matrix.det_mul, Int.natAbs_mul, hU, mul_one]
    exact hA.2.1 r
  · obtain ⟨r, hr⟩ := hA.2.2
    refine ⟨r, ?_⟩
    have hsub : (A * U).submatrix r id = A.submatrix r id * U := by
      ext i j; simp [Matrix.mul_apply, Matrix.submatrix]
    rw [hsub, Matrix.det_mul, Int.natAbs_mul, hU, mul_one]
    exact hr

/-- A matrix `A : Matrix (Fin m) (Fin n) ℤ` is row `Δ`-modular if `Aᵀ` is `Δ`-modular (Section 2:
full row rank and maximum absolute value of an $m \times m$ subdeterminant equals `Δ`). -/
def IsRowDeltaModular {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsDeltaModular Δ Aᵀ

/-- Definitional unfolding of `IsRowDeltaModular`. -/
lemma isRowDeltaModular_def {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    IsRowDeltaModular Δ A = IsDeltaModular Δ Aᵀ := by
  rfl

/-- Unfolding equivalence for `IsRowDeltaModular`. -/
@[simp]
lemma isRowDeltaModular_iff {m n : ℕ} {Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} :
    IsRowDeltaModular Δ A ↔ IsDeltaModular Δ Aᵀ :=
  Iff.rfl

/-- A matrix `A : Matrix (Fin m) (Fin n) ℤ` is totally `Δ`-modular (Section 2) if it has full row
rank (`IsRowDeltaModular Δ A`) and every $k \times k$ submatrix of `A` (for all $k \in \mathbb{N}$)
has determinant at most `Δ` in absolute value. -/
def IsTotallyDeltaModular {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsRowDeltaModular Δ A ∧
    ∀ (k : ℕ) (r : Fin k → Fin m) (c : Fin k → Fin n), (A.submatrix r c).det.natAbs ≤ Δ

/-- Definitional unfolding of `IsTotallyDeltaModular`. -/
lemma isTotallyDeltaModular_def {m n : ℕ} (Δ : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    IsTotallyDeltaModular Δ A =
      (IsRowDeltaModular Δ A ∧
        ∀ (k : ℕ) (r : Fin k → Fin m) (c : Fin k → Fin n),
          (A.submatrix r c).det.natAbs ≤ Δ) := by
  rfl

/-- Unfolding equivalence for `IsTotallyDeltaModular`. -/
@[simp]
lemma isTotallyDeltaModular_iff {m n : ℕ} {Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} :
    IsTotallyDeltaModular Δ A ↔
      IsRowDeltaModular Δ A ∧
        ∀ (k : ℕ) (r : Fin k → Fin m) (c : Fin k → Fin n),
          (A.submatrix r c).det.natAbs ≤ Δ :=
  Iff.rfl

/-! ### Camion bases (Definition `\label{def_camionbasis}`) -/

/-- Definition `\label{def_camionbasis}`: a full-rank $n \times n$ submatrix
`B = A.submatrix rB id` of `A : Matrix (Fin m) (Fin n) K` is a Camion basis if there exist
signs $\sigma_1, \ldots, \sigma_n \in \{-1, 1\}$ such that every row of
$A B^{-1} \mathrm{diag}(\sigma_1, \ldots, \sigma_n)$ is either non-negative (every entry $\ge 0$)
or non-positive (every entry $\le 0$). -/
def IsCamionBasis {m n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    (A : Matrix (Fin m) (Fin n) K) (rB : Fin n → Fin m) : Prop :=
  (A.submatrix rB id).det ≠ 0 ∧
    ∃ σ : Fin n → K, (∀ j : Fin n, σ j = 1 ∨ σ j = -1) ∧
      let C : Matrix (Fin m) (Fin n) K :=
        A * (A.submatrix rB id)⁻¹ * Matrix.diagonal σ
      ∀ i : Fin m, (∀ j : Fin n, 0 ≤ C i j) ∨ (∀ j : Fin n, C i j ≤ 0)

/-- Definitional unfolding of `IsCamionBasis`. -/
lemma isCamionBasis_def {m n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    (A : Matrix (Fin m) (Fin n) K) (rB : Fin n → Fin m) :
    IsCamionBasis A rB =
      ((A.submatrix rB id).det ≠ 0 ∧
        ∃ σ : Fin n → K, (∀ j : Fin n, σ j = 1 ∨ σ j = -1) ∧
          let C : Matrix (Fin m) (Fin n) K :=
            A * (A.submatrix rB id)⁻¹ * Matrix.diagonal σ
          ∀ i : Fin m, (∀ j : Fin n, 0 ≤ C i j) ∨ (∀ j : Fin n, C i j ≤ 0)) := by
  rfl

/-- Unfolding equivalence for `IsCamionBasis`. -/
@[simp]
lemma isCamionBasis_iff {m n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    {A : Matrix (Fin m) (Fin n) K} {rB : Fin n → Fin m} :
    IsCamionBasis A rB ↔
      (A.submatrix rB id).det ≠ 0 ∧
        ∃ σ : Fin n → K, (∀ j : Fin n, σ j = 1 ∨ σ j = -1) ∧
          let C : Matrix (Fin m) (Fin n) K :=
            A * (A.submatrix rB id)⁻¹ * Matrix.diagonal σ
          ∀ i : Fin m, (∀ j : Fin n, 0 ≤ C i j) ∨ (∀ j : Fin n, C i j ≤ 0) :=
  Iff.rfl

/-! ### Threshold functions $f(\Delta)$ and $\overline{f}(\Delta)$ -/

/-- The set of column dimensions $n \in \mathbb{N}$ admitting a $\Delta$-modular matrix
$A \in \mathbb{Z}^{m \times n}$ with $\|A z\|_\infty \ge 2$ for every nonzero $z \in \mathbb{Z}^n$,
as in `\eqref{supremum}`. -/
def svThresholdSet (Δ : ℕ) : Set ℕ :=
  {n : ℕ | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
    IsDeltaModular Δ A ∧ ∀ z : Fin n → ℤ, z ≠ 0 → 2 ≤ intVecInfNorm (A *ᵥ z)}

/-- Definitional unfolding of `svThresholdSet`. -/
lemma svThresholdSet_def (Δ : ℕ) :
    svThresholdSet Δ =
      {n : ℕ | ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
        IsDeltaModular Δ A ∧ ∀ z : Fin n → ℤ, z ≠ 0 → 2 ≤ intVecInfNorm (A *ᵥ z)} := by
  rfl

/-- Membership characterization for `svThresholdSet`. -/
@[simp]
lemma mem_svThresholdSet_iff {Δ n : ℕ} :
    n ∈ svThresholdSet Δ ↔
      ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℤ),
        IsDeltaModular Δ A ∧ ∀ z : Fin n → ℤ, z ≠ 0 → 2 ≤ intVecInfNorm (A *ᵥ z) :=
  Iff.rfl

/-- The shortest-vector threshold function defined in `\eqref{supremum}` as the supremum of
`svThresholdSet Δ`. -/
noncomputable def svThreshold (Δ : ℕ) : ℕ :=
  sSup (svThresholdSet Δ)

/-- Definitional unfolding of `svThreshold`. -/
lemma svThreshold_def (Δ : ℕ) :
    svThreshold Δ = sSup (svThresholdSet Δ) := by
  rfl

/-- Given `A : Matrix (Fin m) (Fin n) ℤ` and a row index set `I : Finset (Fin m)` with
`I.card ≤ n`, `subspaceMaxDet A I` is
$\Delta_I = \max \{ |\det [A_I; A_J]| : J \subseteq [m], |J| = n - |I| \}$
from Section `\label{sec_standard_form_proofs}`. -/
noncomputable def subspaceMaxDet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) : ℕ :=
  (Finset.univ : Finset (Fin (n - I.card) → Fin m)).sup fun rJ ↦
    let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    let rowFn : Fin I.card ⊕ Fin (n - I.card) → Fin m := Sum.elim (fun k ↦ (eI k).1) rJ
    if h : I.card + (n - I.card) = n then
      (A.submatrix (rowFn ∘ (finSumFinEquiv.trans (finCongr h)).symm) id).det.natAbs
    else 0

/-- Definitional unfolding of `subspaceMaxDet`. -/
lemma subspaceMaxDet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m)) :
    subspaceMaxDet A I =
      (Finset.univ : Finset (Fin (n - I.card) → Fin m)).sup fun rJ ↦
        let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
        let rowFn : Fin I.card ⊕ Fin (n - I.card) → Fin m := Sum.elim (fun k ↦ (eI k).1) rJ
        if h : I.card + (n - I.card) = n then
          (A.submatrix (rowFn ∘ (finSumFinEquiv.trans (finCongr h)).symm) id).det.natAbs
        else 0 := by
  rfl

/-- `subspaceMaxDet A I` is bounded above by `Δ` whenever `A` is `Δ`-modular. -/
lemma subspaceMaxDet_le_of_isDeltaModular {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsDeltaModular Δ A) (I : Finset (Fin m)) :
    subspaceMaxDet A I ≤ Δ := by
  rw [subspaceMaxDet_def, Finset.sup_le_iff]
  intro rJ _
  split_ifs with h
  · exact hA.2.1 _
  · exact Nat.zero_le _

/-- The subspace matrix family $\overline{\mathcal{M}_\Delta}$ and threshold set from
Section `\label{sec_standard_form_proofs}`: dimensions $n - |I|$ admitting `(A, I)` with `A` of
full column rank, `A_I` having linearly independent rows, `subspaceMaxDet A I = Δ`, and
`‖A z‖_∞ ≥ 2` for all nonzero `z ∈ ker A_I ∩ ℤ^n`. -/
def subspaceSvThresholdSet (Δ : ℕ) : Set ℕ :=
  {d : ℕ | ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m)),
    HasFullColRank A ∧
      LinearIndependent ℚ (fun i : I ↦ (A.map (Int.cast : ℤ → ℚ)).row i.1) ∧
      subspaceMaxDet A I = Δ ∧
      d = n - I.card ∧
      ∀ z : Fin n → ℤ, z ≠ 0 → (∀ i ∈ I, (A *ᵥ z) i = 0) → 2 ≤ intVecInfNorm (A *ᵥ z)}

/-- Definitional unfolding of `subspaceSvThresholdSet`. -/
lemma subspaceSvThresholdSet_def (Δ : ℕ) :
    subspaceSvThresholdSet Δ =
      {d : ℕ | ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m)),
        HasFullColRank A ∧
          LinearIndependent ℚ (fun i : I ↦ (A.map (Int.cast : ℤ → ℚ)).row i.1) ∧
          subspaceMaxDet A I = Δ ∧
          d = n - I.card ∧
          ∀ z : Fin n → ℤ, z ≠ 0 → (∀ i ∈ I, (A *ᵥ z) i = 0) → 2 ≤ intVecInfNorm (A *ᵥ z)} := by
  rfl

/-- Membership characterization for `subspaceSvThresholdSet`. -/
@[simp]
lemma mem_subspaceSvThresholdSet_iff {Δ d : ℕ} :
    d ∈ subspaceSvThresholdSet Δ ↔
      ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (I : Finset (Fin m)),
        HasFullColRank A ∧
          LinearIndependent ℚ (fun i : I ↦ (A.map (Int.cast : ℤ → ℚ)).row i.1) ∧
          subspaceMaxDet A I = Δ ∧
          d = n - I.card ∧
          ∀ z : Fin n → ℤ, z ≠ 0 → (∀ i ∈ I, (A *ᵥ z) i = 0) → 2 ≤ intVecInfNorm (A *ᵥ z) :=
  Iff.rfl

/-- The subspace shortest-vector threshold function $\overline{f}(\Delta)$ from
Section `\label{sec_standard_form_proofs}`. -/
noncomputable def subspaceSvThreshold (Δ : ℕ) : ℕ :=
  sSup (subspaceSvThresholdSet Δ)

/-- Definitional unfolding of `subspaceSvThreshold`. -/
lemma subspaceSvThreshold_def (Δ : ℕ) :
    subspaceSvThreshold Δ = sSup (subspaceSvThresholdSet Δ) := by
  rfl

/-! ### Full-rank subdeterminant GCD and standard-form ILP optimality -/

/-- The greatest common divisor $\gcd(A)$ of all full-row-rank ($m \times m$) subdeterminants of
`A : Matrix (Fin m) (Fin n) ℤ` (Section `\label{sec_standard_form_proofs}`). -/
def fullRankRowSubdetGcd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  (Finset.univ : Finset (Fin m → Fin n)).gcd fun c ↦ (A.submatrix id c).det.natAbs

/-- Definitional unfolding of `fullRankRowSubdetGcd`. -/
lemma fullRankRowSubdetGcd_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    fullRankRowSubdetGcd A =
      (Finset.univ : Finset (Fin m → Fin n)).gcd fun c ↦ (A.submatrix id c).det.natAbs := by
  rfl

/-- The greatest common divisor $\gcd(W)$ of all full-column-rank ($k \times k$) subdeterminants
of `W : Matrix (Fin n) (Fin k) ℤ`, equal to `fullRankRowSubdetGcd Wᵀ`. -/
def fullRankColSubdetGcd {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℤ) : ℕ :=
  fullRankRowSubdetGcd Wᵀ

/-- Definitional unfolding of `fullRankColSubdetGcd`. -/
lemma fullRankColSubdetGcd_def {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℤ) :
    fullRankColSubdetGcd W = fullRankRowSubdetGcd Wᵀ := by
  rfl

/-- `fullRankRowSubdetGcd A` divides every $m \times m$ subdeterminant of `A`. -/
lemma fullRankRowSubdetGcd_dvd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin m → Fin n) :
    fullRankRowSubdetGcd A ∣ (A.submatrix id c).det.natAbs :=
  Finset.gcd_dvd (Finset.mem_univ c)

/-- `fullRankColSubdetGcd W` divides every $k \times k$ subdeterminant of `W`. -/
lemma fullRankColSubdetGcd_dvd {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℤ) (r : Fin k → Fin n) :
    fullRankColSubdetGcd W ∣ (W.submatrix r id).det.natAbs := by
  have h := fullRankRowSubdetGcd_dvd Wᵀ r
  have hdet : (Wᵀ.submatrix id r).det = (W.submatrix r id).det := by
    rw [← Matrix.det_transpose]
    rfl
  simpa [fullRankColSubdetGcd, hdet] using h

/-- Divisibility characterization of `fullRankRowSubdetGcd A`. -/
lemma dvd_fullRankRowSubdetGcd_iff {m n d : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} :
    d ∣ fullRankRowSubdetGcd A ↔ ∀ c : Fin m → Fin n, d ∣ (A.submatrix id c).det.natAbs := by
  simp [fullRankRowSubdetGcd, Finset.dvd_gcd_iff]

/-- Divisibility characterization of `fullRankColSubdetGcd W`. -/
lemma dvd_fullRankColSubdetGcd_iff {n k d : ℕ} {W : Matrix (Fin n) (Fin k) ℤ} :
    d ∣ fullRankColSubdetGcd W ↔ ∀ r : Fin k → Fin n, d ∣ (W.submatrix r id).det.natAbs := by
  rw [fullRankColSubdetGcd, dvd_fullRankRowSubdetGcd_iff]
  refine forall_congr' fun r ↦ ?_
  have hdet : (Wᵀ.submatrix id r).det = (W.submatrix r id).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hdet]

/-- `fullRankRowSubdetGcd A` is positive whenever `Aᵀ` has full column rank. -/
lemma fullRankRowSubdetGcd_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullColRank Aᵀ) : 0 < fullRankRowSubdetGcd A := by
  obtain ⟨r, hr⟩ := hA.exists_submatrix_det_ne_zero
  have hdvd := fullRankRowSubdetGcd_dvd A r
  have hdet : (A.submatrix id r).det = (Aᵀ.submatrix r id).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hdet] at hdvd
  exact Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
    exact hr hdvd

/-- `fullRankColSubdetGcd W` is positive whenever `W` has full column rank. -/
lemma fullRankColSubdetGcd_pos {n k : ℕ} {W : Matrix (Fin n) (Fin k) ℤ}
    (hW : HasFullColRank W) : 0 < fullRankColSubdetGcd W := by
  simpa [fullRankColSubdetGcd] using fullRankRowSubdetGcd_pos (A := Wᵀ) (by simpa using hW)

/-- Optimality of an integer vector `z : Fin n → ℤ` for the standard-form integer linear program
`\eqref{ilp_standard_form}`:
$\max \{ c^\top x \mid A x = b,\, x \ge 0,\, x \in \mathbb{Z}^n \}$. -/
def IsOptimalStandardILP {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℝ) (z : Fin n → ℤ) : Prop :=
  A *ᵥ z = b ∧ 0 ≤ z ∧
    ∀ x : Fin n → ℤ, A *ᵥ x = b → 0 ≤ x →
      c ⬝ᵥ (fun j ↦ (x j : ℝ)) ≤ c ⬝ᵥ (fun j ↦ (z j : ℝ))

/-- Definitional unfolding of `IsOptimalStandardILP`. -/
lemma isOptimalStandardILP_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℝ) (z : Fin n → ℤ) :
    IsOptimalStandardILP A b c z =
      (A *ᵥ z = b ∧ 0 ≤ z ∧
        ∀ x : Fin n → ℤ, A *ᵥ x = b → 0 ≤ x →
          c ⬝ᵥ (fun j ↦ (x j : ℝ)) ≤ c ⬝ᵥ (fun j ↦ (z j : ℝ))) := by
  rfl

/-- Unfolding equivalence for `IsOptimalStandardILP`. -/
@[simp]
lemma isOptimalStandardILP_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {c : Fin n → ℝ} {z : Fin n → ℤ} :
    IsOptimalStandardILP A b c z ↔
      A *ᵥ z = b ∧ 0 ≤ z ∧
        ∀ x : Fin n → ℤ, A *ᵥ x = b → 0 ≤ x →
          c ⬝ᵥ (fun j ↦ (x j : ℝ)) ≤ c ⬝ᵥ (fun j ↦ (z j : ℝ)) :=
  Iff.rfl

/-! ### Output and trace types for Algorithm `\label{algorithm_main}` -/

/-- Terminal output of Algorithm `\label{algorithm_main}`: either a nonzero integer vector
`z : Fin n → ℤ` satisfying `‖A z‖_∞ = 1` (producing the shortest lattice vector `A *ᵥ z`),
or a row selection `rB : Fin n → Fin m` whose submatrix `A.submatrix rB id` has determinant
strictly exceeding `Δ` in absolute value. -/
inductive SvpAlgorithmOutput (m n : ℕ) where
  | shortVector (z : Fin n → ℤ) : SvpAlgorithmOutput m n
  | largeSubmatrix (rB : Fin n → Fin m) : SvpAlgorithmOutput m n

/-- Complete execution result of Algorithm `\label{algorithm_main}`, recording the terminal output,
the number of loop pivot iterations performed, and the accumulated arithmetic operation count. -/
@[ext]
structure SvpAlgorithmResult (m n : ℕ) where
  /-- Terminal output returned by Algorithm `\label{algorithm_main}`. -/
  output : SvpAlgorithmOutput m n
  /-- Number of loop iterations performed before termination. -/
  iterations : ℕ
  /-- Cumulative arithmetic operation count charged across initialization and all iterations. -/
  arithOps : ℕ

end Papers.arxiv_2508_02249
