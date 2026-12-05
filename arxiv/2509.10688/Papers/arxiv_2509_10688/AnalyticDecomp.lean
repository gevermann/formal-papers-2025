module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Shan Chen, Hongguo Xu, "Combined
   perturbation bounds for eigenstructure of Hermitian matrices and singular structure of
   general matrices", arXiv:2509.10688v1, https://arxiv.org/abs/2509.10688v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10688.AnalyticRellich
public import Papers.arxiv_2509_10688.BlockCalculus

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.OrthogonalRows

/-!
# Real-Analytic Block Hermitian Decompositions and Rectangular Singular Value Decompositions

This module establishes under standard Lean axioms the multi-block unitary analytic gauge
transformations, horizontal-frame Hermitian block decompositions, global real-analytic rectangular
singular value decompositions (Bunse-Gerstner–Byers–Mehrmann–Nichols), and horizontal-frame block
singular value decompositions underlying `arXiv:2509.10688`:

1. **Analytic closure of block slices and block-diagonal assemblies**: preservation of
   `IsEntrywiseAnalytic` across `colSlice`, `ofColSlices`, `blockDiagMat`, `tallDiagPad`,
   `tallBlockDiagPad`, `tallSlice`, and `tallNullSlice`.
2. **Multi-block unitary analytic gauge transformation**: for any real-analytic unitary path
   `U(t) = [U_1(t), ..., U_k(t)]` and skew-Hermitian real-analytic generators `Φ_j(t)`, existence
   of real-analytic unitary block gauges `P_j(t)` with `P_j(0) = I` solving
   `(U_j(t) P_j(t))ᴴ d/dt(U_j(t) P_j(t)) = Φ_j(t)`.
3. **Horizontal-frame real-analytic Hermitian block decomposition**: for any real-analytic
   Hermitian path `H(t)` (and in particular the affine pencil `A + t ΔA`), existence of a
   real-analytic unitary path `U(t)` and Hermitian real-analytic diagonal blocks `Λ_j(t)` such
   that `H(t) = U(t) \mathrm{diag}(Λ_1(t), ..., Λ_k(t)) U(t)ᴴ` and `U_j(t)ᴴ \dot{U}_j(t) = 0`.
4. **Global real-analytic rectangular SVD**: for any `m × n` (`n ≤ m`) entrywise real-analytic
   complex matrix path `B(t)` on `ℝ`, existence of real-analytic unitary paths `W(t)` (`m × m`)
   and `V(t)` (`n × n`) together with real-analytic signed singular-value functions `σ_j(t)` on
   `ℝ` factoring `B(t) = W(t) [diag(σ(t)); 0] V(t)ᴴ`, proved by column-deflation induction across
   isolated zeros via rank-one Kato projection transport and logarithmic-derivative phase ODEs.
5. **Horizontal-frame real-analytic block SVD**: existence of real-analytic unitary left/right
   frames `W(t) = [W_1(t), ..., W_k(t), W_{k+1}(t)]` and `V(t) = [V_1(t), ..., V_k(t)]` and
   real-analytic diagonal blocks `Σ_j(t)` factoring `B + t ΔB` with `W_j(t)ᴴ \dot{W}_j(t) = 0`
   for `1 ≤ j ≤ k + 1` and `V_j(t)ᴴ \dot{V}_j(t) = 0` for `1 ≤ j ≤ k`.

## Main declarations

- `Papers.«arxiv-2509.10688».exists_unitary_analytic_block_gauge`,
  `Papers.«arxiv-2509.10688».exists_unitary_analytic_block_gauge_assembled`.
- `Papers.«arxiv-2509.10688».exists_hermitian_analytic_block_gauge_zero`,
  `Papers.«arxiv-2509.10688».exists_hermitian_analytic_block_decomp_of_analytic`,
  `Papers.«arxiv-2509.10688».exists_hermitian_analytic_block_decomp`.
- `Papers.«arxiv-2509.10688».exists_analytic_svd`,
  `Papers.«arxiv-2509.10688».exists_analytic_svd_affine`.
- `Papers.«arxiv-2509.10688».exists_svd_analytic_block_gauge_zero`,
  `Papers.«arxiv-2509.10688».exists_svd_analytic_block_decomp_of_analytic`,
  `Papers.«arxiv-2509.10688».exists_svd_analytic_block_decomp`.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 2 (Lemma 2.1, Eqs. (2.1)–(2.3), Lemma 2.2, Eq. (2.4)) and
  Section 3 (Eqs. (3.2)–(3.3), Lemma 3.2, Eq. (3.4)).
-/

public section

noncomputable section

open Complex Filter Metric Set
open scoped BigOperators ComplexConjugate Matrix Topology

namespace Papers.arxiv_2509_10688

/-! ### 1. Entrywise Real-Analyticity of Block Slices and Block-Diagonal Assemblies -/

/-- Column-block slicing `colSlice` preserves entrywise real-analyticity. -/
theorem isEntrywiseAnalytic_colSlice {m : Type*} {k : ℕ} {r : Fin k → ℕ}
    {U : ℝ → Matrix m (Fin (∑ j, r j)) ℂ} (hU : IsEntrywiseAnalytic U) (j : Fin k) :
    IsEntrywiseAnalytic (fun t ↦ colSlice (U t) j) :=
  (isEntrywiseAnalytic_def _).mpr fun row c t _ ↦
    hU.analyticAt row ((blockEquiv r).symm ⟨j, c⟩) t

/-- Column-block reassembly `ofColSlices` preserves entrywise real-analyticity. -/
theorem isEntrywiseAnalytic_ofColSlices {m : Type*} {k : ℕ} {r : Fin k → ℕ}
    {B : ∀ j : Fin k, ℝ → Matrix m (Fin (r j)) ℂ} (hB : ∀ j, IsEntrywiseAnalytic (B j)) :
    IsEntrywiseAnalytic (fun t ↦ ofColSlices (fun j ↦ B j t)) :=
  (isEntrywiseAnalytic_def _).mpr fun row a t _ ↦
    (hB (blockEquiv r a).1).analyticAt row (blockEquiv r a).2 t

/-- Block-diagonal assembly `blockDiagMat` preserves entrywise real-analyticity. -/
theorem isEntrywiseAnalytic_blockDiagMat {k : ℕ} {r : Fin k → ℕ}
    {L : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hL : ∀ j, IsEntrywiseAnalytic (L j)) :
    IsEntrywiseAnalytic (fun t ↦ blockDiagMat (fun j ↦ L j t)) := by
  rw [isEntrywiseAnalytic_def]
  intro a b t _
  rcases hpa : blockEquiv r a with ⟨ja, ca⟩
  rcases hpb : blockEquiv r b with ⟨jb, cb⟩
  by_cases hjb : ja = jb
  · subst hjb
    have heq : (fun s ↦ blockDiagMat (fun j ↦ L j s) a b) = fun s ↦ L ja s ca cb :=
      funext fun s ↦ by simp [blockDiagMat_def, hpa, hpb]
    rw [heq]; exact (hL ja).analyticAt ca cb t
  · have heq : (fun s ↦ blockDiagMat (fun j ↦ L j s) a b) = fun _ ↦ 0 := funext fun s ↦ by
      rw [blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      change Matrix.blockDiagonal' (fun j ↦ L j s) (blockEquiv r a) (blockEquiv r b) = 0
      rw [hpa, hpb]
      exact Matrix.blockDiagonal'_apply_ne (fun j ↦ L j s) ca cb hjb
    rw [heq]; exact analyticAt_const

/-- Zero-padded tall embedding `tallDiagPad` preserves entrywise real-analyticity. -/
theorem isEntrywiseAnalytic_tallDiagPad {m n : ℕ} (hmn : n ≤ m)
    {S : ℝ → Matrix (Fin n) (Fin n) ℂ} (hS : IsEntrywiseAnalytic S) :
    IsEntrywiseAnalytic (fun t ↦ tallDiagPad hmn (S t)) := by
  rw [isEntrywiseAnalytic_def]
  intro i j t _
  by_cases hi : i.1 < n
  · have heq : (fun s ↦ tallDiagPad hmn (S s) i j) = fun s ↦ S s ⟨i.1, hi⟩ j :=
      funext fun s ↦ dite_eq_left hi
    rw [heq]; exact hS.analyticAt ⟨i.1, hi⟩ j t
  · have heq : (fun s ↦ tallDiagPad hmn (S s) i j) = fun _ ↦ 0 :=
      funext fun s ↦ dite_eq_right hi
    rw [heq]; exact analyticAt_const

/-- Zero-padded tall block-diagonal assembly `tallBlockDiagPad` preserves entrywise
real-analyticity. -/
theorem isEntrywiseAnalytic_tallBlockDiagPad {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m)
    {S : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hS : ∀ j, IsEntrywiseAnalytic (S j)) :
    IsEntrywiseAnalytic (fun t ↦ tallBlockDiagPad hle (fun j ↦ S j t)) :=
  isEntrywiseAnalytic_tallDiagPad hle (isEntrywiseAnalytic_blockDiagMat hS)

/-- Leading tall column-block slicing `tallSlice` preserves entrywise real-analyticity. -/
theorem isEntrywiseAnalytic_tallSlice {p : Type*} {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ i : Fin k, r i ≤ m) {W : ℝ → Matrix p (Fin m) ℂ}
    (hW : IsEntrywiseAnalytic W) (j : Fin k) :
    IsEntrywiseAnalytic (fun t ↦ tallSlice hle (W t) j) :=
  (isEntrywiseAnalytic_def _).mpr fun row c t _ ↦
    hW.analyticAt row (Fin.castLE hle ((blockEquiv r).symm ⟨j, c⟩)) t

/-- Trailing null-space column-block slicing `tallNullSlice` preserves entrywise
real-analyticity. -/
theorem isEntrywiseAnalytic_tallNullSlice {p : Type*} {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ i : Fin k, r i ≤ m) {W : ℝ → Matrix p (Fin m) ℂ}
    (hW : IsEntrywiseAnalytic W) :
    IsEntrywiseAnalytic (fun t ↦ tallNullSlice hle (W t)) :=
  (isEntrywiseAnalytic_def _).mpr fun row c t _ ↦
    hW.analyticAt row ⟨(∑ i : Fin k, r i) + c.1, by omega⟩ t

private lemma isEntrywiseAnalytic_diagonal_ofReal {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ c, AnalyticOnNhd ℝ (f c) Set.univ) :
    IsEntrywiseAnalytic (fun t ↦ Matrix.diagonal fun c ↦ (f c t : ℂ)) := by
  rw [isEntrywiseAnalytic_def]
  intro a b t _
  obtain rfl | hab := eq_or_ne a b
  · have heq : (fun s ↦ Matrix.diagonal (fun c ↦ (f c s : ℂ)) a a) = fun s ↦ (f a s : ℂ) :=
      funext fun _ ↦ Matrix.diagonal_apply_eq _ a
    rw [heq]; exact (Complex.ofRealCLM.analyticAt _).comp (hf a t trivial)
  · have heq : (fun s ↦ Matrix.diagonal (fun c ↦ (f c s : ℂ)) a b) = fun _ ↦ 0 :=
      funext fun _ ↦ Matrix.diagonal_apply_ne _ hab
    rw [heq]; exact analyticAt_const

/-! ### 2. Multi-Block Unitary Analytic Gauge Transformation -/

/-- **Multi-block unitary analytic gauge transformation**: for any entrywise real-analytic unitary
path `U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ` partitioned into `k` column blocks
`colSlice (U t) j` of widths `r j` and any family of entrywise real-analytic skew-Hermitian
generators `Φ j : ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ`, there exist entrywise real-analytic
unitary paths `P j` anchored at `P j 0 = 1` such that
`(colSlice (U t) j * P j t)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j * P j s) t = Φ j t`
for every block `j` and every `t : ℝ`. -/
theorem exists_unitary_analytic_block_gauge {k : ℕ} {r : Fin k → ℕ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Φ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hU_ana : IsEntrywiseAnalytic U)
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hΦ_ana : ∀ j, IsEntrywiseAnalytic (Φ j))
    (hΦ_skew : ∀ j t, (Φ j t)ᴴ = -Φ j t) :
    ∃ P : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ,
      (∀ j, IsEntrywiseAnalytic (P j)) ∧
      (∀ j, P j 0 = 1) ∧
      (∀ j t, P j t ∈ Matrix.unitaryGroup (Fin (r j)) ℂ) ∧
      ∀ j t, (colSlice (U t) j * P j t)ᴴ *
        matrixDeriv (fun s ↦ colSlice (U s) j * P j s) t = Φ j t := by
  have hblk : ∀ j : Fin k, ∃ Pj : ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ,
      IsEntrywiseAnalytic Pj ∧ Pj 0 = 1 ∧ (∀ t, Pj t ∈ Matrix.unitaryGroup (Fin (r j)) ℂ) ∧
      ∀ t, (colSlice (U t) j * Pj t)ᴴ *
        matrixDeriv (fun s ↦ colSlice (U s) j * Pj s) t = Φ j t := fun j ↦
    exists_unitary_analytic_gauge_single (isEntrywiseAnalytic_colSlice hU_ana j)
      (fun t ↦ colSlice_orthonormalCols_of_mem_unitaryGroup (hU_unit t) j)
      (hΦ_ana j) (hΦ_skew j)
  choose P hP_ana hP0 hP_unit hP_ode using hblk
  exact ⟨P, hP_ana, hP0, hP_unit, hP_ode⟩

/-- **Block-assembled multi-block unitary analytic gauge transformation**: assembling the block
gauges `P j t` into `U_hat t = U t * blockDiagMat (fun j ↦ P j t)` yields an entrywise
real-analytic unitary path `U_hat` anchored at `U_hat 0 = U 0` whose column blocks
`colSlice (U_hat t) j = colSlice (U t) j * P j t` satisfy
`(colSlice (U_hat t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U_hat s) j) t = Φ j t`. -/
theorem exists_unitary_analytic_block_gauge_assembled {k : ℕ} {r : Fin k → ℕ}
    {U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Φ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hU_ana : IsEntrywiseAnalytic U)
    (hU_unit : ∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hΦ_ana : ∀ j, IsEntrywiseAnalytic (Φ j))
    (hΦ_skew : ∀ j t, (Φ j t)ᴴ = -Φ j t) :
    ∃ (P : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ)
      (U_hat : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ),
      (∀ j, IsEntrywiseAnalytic (P j)) ∧
      (∀ j, P j 0 = 1) ∧
      (∀ j t, P j t ∈ Matrix.unitaryGroup (Fin (r j)) ℂ) ∧
      (∀ t, U_hat t = U t * blockDiagMat (fun j ↦ P j t)) ∧
      IsEntrywiseAnalytic U_hat ∧
      U_hat 0 = U 0 ∧
      (∀ t, U_hat t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ) ∧
      (∀ j t, colSlice (U_hat t) j = colSlice (U t) j * P j t) ∧
      ∀ j t, (colSlice (U_hat t) j)ᴴ *
        matrixDeriv (fun s ↦ colSlice (U_hat s) j) t = Φ j t := by
  obtain ⟨P, hP_ana, hP0, hP_unit, hP_ode⟩ :=
    exists_unitary_analytic_block_gauge hU_ana hU_unit hΦ_ana hΦ_skew
  let U_hat : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ :=
    fun t ↦ U t * blockDiagMat (fun j ↦ P j t)
  have hUhat0 : U_hat 0 = U 0 := by
    change U 0 * blockDiagMat (fun j ↦ P j 0) = U 0
    rw [show (fun j ↦ P j 0) = fun _ ↦ 1 from funext hP0, blockDiagMat_one, Matrix.mul_one]
  have hslice : ∀ j t, colSlice (U_hat t) j = colSlice (U t) j * P j t := fun j t ↦
    colSlice_mul_blockDiagMat (U t) (fun i ↦ P i t) j
  refine ⟨P, U_hat, hP_ana, hP0, hP_unit, fun _ ↦ rfl,
    isEntrywiseAnalytic_mul hU_ana (isEntrywiseAnalytic_blockDiagMat hP_ana), hUhat0,
    fun t ↦ (Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ).mul_mem (hU_unit t)
      (mem_unitaryGroup_blockDiagMat fun j ↦ hP_unit j t),
    hslice, fun j t ↦ ?_⟩
  rw [hslice j t, show (fun s ↦ colSlice (U_hat s) j) = fun s ↦ colSlice (U s) j * P j s from
    funext (hslice j)]
  exact hP_ode j t

/-! ### 3. Real-Analytic Block Decomposition of Hermitian Pencils -/

private lemma blockDiagMat_diagonal {k : ℕ} (r : Fin k → ℕ) (d : Fin (∑ j, r j) → ℂ) :
    blockDiagMat (fun j : Fin k ↦
      Matrix.diagonal (fun c : Fin (r j) ↦ d ((blockEquiv r).symm ⟨j, c⟩))) =
      Matrix.diagonal d := by
  ext a b
  rw [blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  change Matrix.blockDiagonal'
    (fun j : Fin k ↦ Matrix.diagonal (fun c : Fin (r j) ↦ d ((blockEquiv r).symm ⟨j, c⟩)))
    (blockEquiv r a) (blockEquiv r b) = Matrix.diagonal d a b
  obtain rfl | hab := eq_or_ne a b
  · rcases hpa : blockEquiv r a with ⟨ja, ca⟩
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      ← hpa, Equiv.symm_apply_apply]
  · rw [Matrix.diagonal_apply_ne _ hab]
    rcases hpa : blockEquiv r a with ⟨ja, ca⟩
    rcases hpb : blockEquiv r b with ⟨jb, cb⟩
    by_cases hj : ja = jb
    · subst hj
      have hcab : ca ≠ cb := fun h ↦ hab ((blockEquiv r).injective (by rw [hpa, hpb, h]))
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.diagonal_apply_ne _ hcab]
    · exact Matrix.blockDiagonal'_apply_ne
        (fun j ↦ Matrix.diagonal fun c ↦ d ((blockEquiv r).symm ⟨j, c⟩)) ca cb hj

/-- **Horizontal gauge fixing for a real-analytic Hermitian block decomposition**: given any
real-analytic unitary block decomposition `H t = U₀ t * blockDiagMat (fun j ↦ Λ₀ j t) * (U₀ t)ᴴ`
with Hermitian diagonal blocks `Λ₀ j t`, there exists a gauge-transformed real-analytic unitary
block decomposition `(U, Λ)` preserving the initial data `U 0 = U₀ 0` and `Λ j 0 = Λ₀ j 0` and
satisfying the horizontal condition
`(colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0` for all `j` and `t`. -/
theorem exists_hermitian_analytic_block_gauge_zero {k : ℕ} {r : Fin k → ℕ}
    {H U₀ : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    {Λ₀ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hU₀_ana : IsEntrywiseAnalytic U₀)
    (hΛ₀_ana : ∀ j, IsEntrywiseAnalytic (Λ₀ j))
    (hU₀_unit : ∀ t, U₀ t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ)
    (hΛ₀_herm : ∀ j t, (Λ₀ j t).IsHermitian)
    (hH_eq : ∀ t, H t = U₀ t * blockDiagMat (fun j ↦ Λ₀ j t) * (U₀ t)ᴴ) :
    ∃ (U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ)
      (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
      IsEntrywiseAnalytic U ∧
      (∀ j, IsEntrywiseAnalytic (Λ j)) ∧
      U 0 = U₀ 0 ∧
      (∀ j, Λ j 0 = Λ₀ j 0) ∧
      (∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ) ∧
      (∀ j t, (Λ j t).IsHermitian) ∧
      (∀ t : ℝ, H t = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ) ∧
      ∀ (j : Fin k) (t : ℝ),
        (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0 := by
  obtain ⟨P, U, hP_ana, hP0, hP_unit, hU_def, hU_ana, hU0, hU_unit, _, hU_gauge⟩ :=
    exists_unitary_analytic_block_gauge_assembled hU₀_ana hU₀_unit
      (Φ := fun j _ ↦ 0) (fun _ ↦ isEntrywiseAnalytic_const 0) (fun _ _ ↦ by simp)
  let Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ :=
    fun j t ↦ (P j t)ᴴ * Λ₀ j t * P j t
  have hΛ_ana : ∀ j, IsEntrywiseAnalytic (Λ j) := fun j ↦
    isEntrywiseAnalytic_mul
      (isEntrywiseAnalytic_mul (isEntrywiseAnalytic_conjTranspose (hP_ana j)) (hΛ₀_ana j))
      (hP_ana j)
  have hΛ_herm : ∀ j t, (Λ j t).IsHermitian := fun j t ↦ by
    dsimp only [Λ]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (hΛ₀_herm j t).eq, ← Matrix.mul_assoc]
  refine ⟨U, Λ, hU_ana, hΛ_ana, hU0, fun j ↦ by simp [Λ, hP0 j], hU_unit, hΛ_herm,
    fun t ↦ ?_, hU_gauge⟩
  have hP_r : ∀ j, P j t * (P j t)ᴴ = 1 := fun j ↦
    Matrix.mem_unitaryGroup_iff.mp (hP_unit j t)
  have hblk : blockDiagMat (fun j ↦ P j t) * blockDiagMat (fun j ↦ Λ j t) *
      (blockDiagMat (fun j ↦ P j t))ᴴ = blockDiagMat (fun j ↦ Λ₀ j t) := by
    rw [blockDiagMat_conjTranspose, blockDiagMat_mul, blockDiagMat_mul]
    congr 1; funext j
    calc P j t * ((P j t)ᴴ * Λ₀ j t * P j t) * (P j t)ᴴ
        = (P j t * (P j t)ᴴ) * Λ₀ j t * (P j t * (P j t)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Λ₀ j t := by rw [hP_r j, Matrix.one_mul, Matrix.mul_one]
  calc H t = U₀ t * blockDiagMat (fun j ↦ Λ₀ j t) * (U₀ t)ᴴ := hH_eq t
    _ = U₀ t * (blockDiagMat (fun j ↦ P j t) * blockDiagMat (fun j ↦ Λ j t) *
          (blockDiagMat (fun j ↦ P j t))ᴴ) * (U₀ t)ᴴ := by rw [hblk]
    _ = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ := by
          simp only [hU_def t, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Real-analytic horizontal-frame block decomposition of an analytic Hermitian path**: for any
entrywise real-analytic Hermitian matrix path `H : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ`,
there exist an entrywise real-analytic unitary path `U` and entrywise real-analytic Hermitian
diagonal blocks `Λ j` factoring `H t = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ` with
`(colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0` everywhere on `ℝ`. -/
theorem exists_hermitian_analytic_block_decomp_of_analytic {k : ℕ} {r : Fin k → ℕ}
    {H : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    (hH_ana : IsEntrywiseAnalytic H) (hH_herm : ∀ t, (H t).IsHermitian) :
    ∃ (U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ)
      (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
      IsEntrywiseAnalytic U ∧
      (∀ j, IsEntrywiseAnalytic (Λ j)) ∧
      (∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ) ∧
      (∀ j t, (Λ j t).IsHermitian) ∧
      (∀ t : ℝ, H t = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ) ∧
      ∀ (j : Fin k) (t : ℝ),
        (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0 := by
  obtain ⟨U₀, lam, hU₀_ana, hlam_ana, hU₀_unit, hH_spec⟩ :=
    exists_rellich_unitary_spectral hH_ana hH_herm
  let Λ₀ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ := fun j t ↦
    Matrix.diagonal fun c ↦ (lam ((blockEquiv r).symm ⟨j, c⟩) t : ℂ)
  have hΛ₀_ana : ∀ j, IsEntrywiseAnalytic (Λ₀ j) := fun j ↦
    isEntrywiseAnalytic_diagonal_ofReal fun c ↦ hlam_ana ((blockEquiv r).symm ⟨j, c⟩)
  have hΛ₀_herm : ∀ j t, (Λ₀ j t).IsHermitian := fun j t ↦ by
    rw [Matrix.IsHermitian]; ext a b
    obtain rfl | hab := eq_or_ne a b
    · simp [Λ₀]
    · simp [Λ₀, Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (Ne.symm hab)]
  have hH_blk : ∀ t, H t = U₀ t * blockDiagMat (fun j ↦ Λ₀ j t) * (U₀ t)ᴴ := fun t ↦ by
    rw [hH_spec t, ← blockDiagMat_diagonal r (fun i ↦ (lam i t : ℂ))]
  obtain ⟨U, Λ, hU_ana, hΛ_ana, _, _, hU_unit, hΛ_herm, hH_eq, hU_gauge⟩ :=
    exists_hermitian_analytic_block_gauge_zero hU₀_ana hΛ₀_ana hU₀_unit hΛ₀_herm hH_blk
  exact ⟨U, Λ, hU_ana, hΛ_ana, hU_unit, hΛ_herm, hH_eq, hU_gauge⟩

/-- **Real-analytic horizontal-frame block decomposition of an affine Hermitian pencil**: for any
pair of Hermitian matrices `A, ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ`, there exist an
entrywise real-analytic unitary path `U` and entrywise real-analytic Hermitian diagonal blocks
`Λ j` such that `A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ` and
`(colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0` for all `j` and `t`. -/
theorem exists_hermitian_analytic_block_decomp {k : ℕ} {r : Fin k → ℕ}
    {A ΔA : Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ}
    (hA : A.IsHermitian) (hΔA : ΔA.IsHermitian) :
    ∃ (U : ℝ → Matrix (Fin (∑ j, r j)) (Fin (∑ j, r j)) ℂ)
      (Λ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
      IsEntrywiseAnalytic U ∧
      (∀ j, IsEntrywiseAnalytic (Λ j)) ∧
      (∀ t, U t ∈ Matrix.unitaryGroup (Fin (∑ j, r j)) ℂ) ∧
      (∀ j t, (Λ j t).IsHermitian) ∧
      (∀ t : ℝ, A + (t : ℂ) • ΔA = U t * blockDiagMat (fun j ↦ Λ j t) * (U t)ᴴ) ∧
      ∀ (j : Fin k) (t : ℝ),
        (colSlice (U t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (U s) j) t = 0 := by
  refine exists_hermitian_analytic_block_decomp_of_analytic (isEntrywiseAnalytic_affine A ΔA)
    fun t ↦ ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    RCLike.star_def, Complex.conj_ofReal, hA.eq, hΔA.eq]

/-! ### 4. Global Real-Analytic Rectangular Singular Value Decomposition -/

section AnalyticSVD

private def permMat {d : ℕ} (π : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ if i = π j then 1 else 0

private lemma mul_permMat_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ)
    (π : Equiv.Perm (Fin d)) (i : Fin m) (j : Fin d) :
    (A * permMat π) i j = A i (π j) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (π j)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma permMat_mem_unitaryGroup {d : ℕ} (π : Equiv.Perm (Fin d)) :
    permMat π ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext a b
  change ((permMat π)ᴴ * permMat π) a b = (1 : Matrix (Fin d) (Fin d) ℂ) a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (π a)]
  · simp [π.injective.eq_iff]
  · intro k _ hk; simp [hk]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma analyticAt_deriv_of_analyticAt {f : ℝ → ℂ} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f t₀) : AnalyticAt ℝ (_root_.deriv f) t₀ := by
  obtain ⟨p, r, hp⟩ := hf
  have happ := (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).comp_hasFPowerSeriesOnBall hp.fderiv
  have hfun : (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)) ∘ fderiv ℝ f = _root_.deriv f := by
    ext t; rfl
  rw [hfun] at happ
  exact happ.analyticAt

private lemma analyticAt_real_sqrt {x₀ : ℝ} (hx₀ : 0 < x₀) :
    AnalyticAt ℝ Real.sqrt x₀ := by
  have h1 : AnalyticAt ℝ (fun y : ℝ ↦ (1 + y) ^ ((1 : ℝ) / 2)) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1 : ℝ) / 2)).analyticAt
  have h2 : AnalyticAt ℝ (fun x : ℝ ↦ (x₀ : ℝ) ^ ((1 : ℝ) / 2) *
      (1 + (x - x₀) / x₀) ^ ((1 : ℝ) / 2)) x₀ :=
    analyticAt_const.mul (h1.comp_of_eq
      ((analyticAt_id.sub analyticAt_const).div_const) (by simp))
  refine h2.congr ?_
  filter_upwards [Ioi_mem_nhds hx₀] with x hx
  have hx_pos : 0 < x := hx
  rw [← Real.mul_rpow hx₀.le (by
    have : 1 + (x - x₀) / x₀ = x / x₀ := by field_simp [hx₀.ne']; ring
    rw [this]; exact div_nonneg hx_pos.le hx₀.le)]
  have hmul : x₀ * (1 + (x - x₀) / x₀) = x := by field_simp [hx₀.ne']; ring
  rw [hmul, Real.sqrt_eq_rpow]

private lemma analyticAt_vec_norm {d : ℕ} {v : ℝ → Fin d → ℂ} {t₀ : ℝ}
    (hv : ∀ j, AnalyticAt ℝ (fun t ↦ v t j) t₀) (hne : v t₀ ≠ 0) :
    AnalyticAt ℝ (fun t ↦ Real.sqrt (∑ j : Fin d, Complex.normSq (v t j))) t₀ := by
  have hsq : ∀ j : Fin d, AnalyticAt ℝ (fun t ↦ Complex.normSq (v t j)) t₀ := fun j ↦ by
    have hre : AnalyticAt ℝ (fun t ↦ (v t j).re) t₀ :=
      (Complex.reCLM.analyticAt _).comp (hv j)
    have him : AnalyticAt ℝ (fun t ↦ (v t j).im) t₀ :=
      (Complex.imCLM.analyticAt _).comp (hv j)
    have heq : (fun t ↦ Complex.normSq (v t j)) =
        fun t ↦ (v t j).re * (v t j).re + (v t j).im * (v t j).im :=
      funext fun t ↦ Complex.normSq_apply (v t j)
    rw [heq]; exact (hre.mul hre).add (him.mul him)
  have hsum : AnalyticAt ℝ (fun t ↦ ∑ j : Fin d, Complex.normSq (v t j)) t₀ :=
    Finset.univ.analyticAt_fun_sum fun j _ ↦ hsq j
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, v t₀ j₀ ≠ 0 := Function.ne_iff.mp hne
  have hpos : 0 < ∑ j : Fin d, Complex.normSq (v t₀ j) :=
    Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩
  exact (analyticAt_real_sqrt hpos).comp_of_eq hsum rfl

private lemma exists_unitary_first_col {d : ℕ} {u₀ : Fin (d + 1) → ℂ}
    (hu₀ : star u₀ ⬝ᵥ u₀ = 1) :
    ∃ Q₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ,
      Q₀ ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ ∧ ∀ i, Q₀ i 0 = u₀ i := by
  let V : Matrix (Fin 1) (Fin (d + 1)) ℂ := Matrix.of fun _ i ↦ starRingEnd ℂ (u₀ i)
  have hVV : V * Vᴴ = 1 := by
    ext a b
    have ha : a = 0 := Fin.ext (Nat.lt_one_iff.mp a.2)
    have hb : b = 0 := Fin.ext (Nat.lt_one_iff.mp b.2)
    subst ha; subst hb
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hu₀
  have hinj : Function.Injective (fun _ : Fin 1 ↦ (0 : Fin (d + 1))) := fun a b _ ↦
    Fin.ext ((Nat.lt_one_iff.mp a.2).trans (Nat.lt_one_iff.mp b.2).symm)
  obtain ⟨Q, hQ, hsub⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq V hinj hVV
  refine ⟨Qᴴ, Unitary.star_mem (Matrix.mem_unitaryGroup_iff.mpr hQ), fun i ↦ ?_⟩
  have hrow := congrArg (fun M : Matrix (Fin 1) (Fin (d + 1)) ℂ ↦ M 0 i) hsub
  dsimp only [Matrix.submatrix_apply, id_eq, V, Matrix.of_apply] at hrow
  rw [Matrix.conjTranspose_apply, RCLike.star_def, hrow, starRingEnd_self_apply]

/-- Local minimal-vanishing-order desingularization of a nonzero real-analytic vector path `c` at
`t₀`: factors `c t = (s t : ℂ) * u t` on `(t₀ - δ, t₀ + δ)` with `u` real-analytic and unit-norm,
`s t : ℝ`, and `s t ≠ 0` for `t ≠ t₀`. -/
private lemma exists_local_desing_unit_vec {d : ℕ} {c : ℝ → Fin d → ℂ}
    (hc_ana : ∀ i, AnalyticOnNhd ℝ (fun t ↦ c t i) Set.univ)
    (hc_ne : ∃ t_nz i_nz, c t_nz i_nz ≠ 0) (t₀ : ℝ) :
    ∃ (δ : ℝ) (u : ℝ → Fin d → ℂ) (s : ℝ → ℝ),
      0 < δ ∧
      (∀ i, AnalyticOnNhd ℝ (fun t ↦ u t i) (Ioo (t₀ - δ) (t₀ + δ))) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), star (u t) ⬝ᵥ u t = 1) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ i, c t i = (s t : ℂ) * u t i) ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), t ≠ t₀ → s t ≠ 0 := by
  classical
  obtain ⟨t_nz, i_nz, hnz⟩ := hc_ne
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ ¬ ∀ᶠ t in 𝓝 t₀, c t i = 0
  have hSne : S.Nonempty := ⟨i_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ i_nz, fun hev ↦ hnz <|
    (hc_ana i_nz).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ trivial hev trivial⟩⟩
  have hfac : ∀ i : Fin d, i ∈ S → ∃ (n : ℕ) (g : ℝ → ℂ),
      AnalyticAt ℝ g t₀ ∧ g t₀ ≠ 0 ∧ ∀ᶠ t in 𝓝 t₀, c t i = (t - t₀) ^ n • g t :=
    fun i hi ↦ ((hc_ana i t₀ trivial).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr
      (Finset.mem_filter.mp hi).2
  let ord : Fin d → ℕ := fun i ↦ if hi : i ∈ S then (hfac i hi).choose else 0
  obtain ⟨i₀, hi₀S, hi₀_min⟩ := S.exists_min_image ord hSne
  let k₀ : ℕ := ord i₀
  have hk₀_eq : k₀ = (hfac i₀ hi₀S).choose := by simp [k₀, ord, hi₀S]
  have hdiv : ∀ i : Fin d, ∃ h : ℝ → ℂ, AnalyticAt ℝ h t₀ ∧
      (i = i₀ → h t₀ ≠ 0) ∧ ∀ᶠ t in 𝓝 t₀, c t i = ((t - t₀) ^ k₀ : ℝ) • h t := fun i ↦ by
    by_cases hiS : i ∈ S
    · let ni := (hfac i hiS).choose
      let gi := (hfac i hiS).choose_spec.choose
      have hspec := (hfac i hiS).choose_spec.choose_spec
      have hgi_ne : gi t₀ ≠ 0 := hspec.2.1
      have hle : k₀ ≤ ni := by simpa [k₀, ord, hi₀S, hiS, ni] using hi₀_min i hiS
      refine ⟨fun t ↦ ((t - t₀) ^ (ni - k₀) : ℝ) • gi t,
        ((analyticAt_id.sub analyticAt_const).pow _).smul hspec.1,
        by rintro rfl; simp [ni, ← hk₀_eq, hgi_ne], ?_⟩
      filter_upwards [hspec.2.2] with t ht
      rw [ht, smul_smul, ← pow_add, Nat.add_sub_of_le hle]
    · have hi_zero : ∀ᶠ t in 𝓝 t₀, c t i = 0 :=
        Classical.not_not.mp fun hnot ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)
      refine ⟨fun _ ↦ 0, analyticAt_const, fun hieq ↦ False.elim (hiS (hieq ▸ hi₀S)), ?_⟩
      filter_upwards [hi_zero] with t ht; simp [ht]
  choose h hh_ana hh_i₀ hh_ev using hdiv
  have hh_ne0 : (fun i ↦ h i t₀) ≠ 0 := fun hz ↦ hh_i₀ i₀ rfl (congrFun hz i₀)
  let nrm : ℝ → ℝ := fun t ↦ Real.sqrt (∑ i : Fin d, Complex.normSq (h i t))
  have hnrm_ana : AnalyticAt ℝ nrm t₀ := analyticAt_vec_norm hh_ana hh_ne0
  have hnrm_pos0 : 0 < nrm t₀ := Real.sqrt_pos.mpr
    (Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr (hh_i₀ i₀ rfl)⟩)
  let u : ℝ → Fin d → ℂ := fun t i ↦ ((nrm t)⁻¹ : ℝ) • h i t
  let s : ℝ → ℝ := fun t ↦ (t - t₀) ^ k₀ * nrm t
  have hu_ana_ev : ∀ i, ∀ᶠ t in 𝓝 t₀, AnalyticAt ℝ (fun x ↦ u x i) t := fun i ↦ by
    obtain ⟨p, r, hp⟩ := (hnrm_ana.inv hnrm_pos0.ne').smul (hh_ana i)
    filter_upwards [Metric.eball_mem_nhds t₀ hp.r_pos] with t ht
    exact hp.analyticAt_of_mem ht
  have hpos_ev : ∀ᶠ t in 𝓝 t₀, 0 < nrm t :=
    hnrm_ana.continuousAt.eventually (Ioi_mem_nhds hnrm_pos0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_all.mpr hu_ana_ev).and (hpos_ev.and (eventually_all.mpr hh_ev)))
  have hIoo : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), dist t t₀ < δ := fun t ht ↦ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨δ, u, s, hδ, fun i t ht ↦ (hball (hIoo t ht)).1 i,
    fun t ht ↦ ?_, fun t ht i ↦ ?_, fun t ht htne ↦ ?_⟩
  · have ht_pos : 0 < nrm t := (hball (hIoo t ht)).2.1
    have hsq : nrm t ^ 2 = ∑ i : Fin d, Complex.normSq (h i t) :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    simp only [u, dotProduct, Pi.star_apply, RCLike.star_def, Complex.real_smul]
    have hterm : ∀ i : Fin d,
        (starRingEnd ℂ) ((((nrm t)⁻¹ : ℝ) : ℂ) * h i t) * ((((nrm t)⁻¹ : ℝ) : ℂ) * h i t) =
          ((((nrm t)⁻¹ ^ 2 : ℝ) : ℂ) * (Complex.normSq (h i t) : ℂ)) := fun i ↦ by
      rw [map_mul, Complex.conj_ofReal]
      calc (((nrm t)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (h i t) * ((((nrm t)⁻¹ : ℝ) : ℂ) * h i t)
          = ((((nrm t)⁻¹ : ℝ) : ℂ) * (((nrm t)⁻¹ : ℝ) : ℂ)) *
              (h i t * (starRingEnd ℂ) (h i t)) := by ring
        _ = ((((nrm t)⁻¹ ^ 2 : ℝ) : ℂ) * (Complex.normSq (h i t) : ℂ)) := by
              rw [Complex.mul_conj]; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, ← hsq]
    push_cast; field_simp [ht_pos.ne']
  · have ht_pos : 0 < nrm t := (hball (hIoo t ht)).2.1
    rw [(hball (hIoo t ht)).2.2 i]
    simp only [u, s, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [ht_pos.ne']
  · exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr htne)) (hball (hIoo t ht)).2.1.ne'

/-- Global rank-one real-analytic Hermitian idempotent `P` spanning a nonzero real-analytic vector
path `c : ℝ → Fin (m' + 1) → ℂ` across all isolated zeros on `ℝ`, together with a constant unit
anchor `u₀` spanning `P 0`. -/
private lemma exists_global_rankOne_proj_of_analytic_vec {m' : ℕ}
    {c : ℝ → Fin (m' + 1) → ℂ}
    (hc_ana : ∀ i, AnalyticOnNhd ℝ (fun t ↦ c t i) Set.univ)
    (hc_ne : ∃ t_nz i_nz, c t_nz i_nz ≠ 0) :
    ∃ (P : ℝ → Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℂ) (u₀ : Fin (m' + 1) → ℂ),
      IsEntrywiseAnalytic P ∧
      (∀ t, (P t)ᴴ = P t) ∧
      (∀ t, P t * P t = P t) ∧
      star u₀ ⬝ᵥ u₀ = 1 ∧
      P 0 = Matrix.of (fun i j ↦ u₀ i * starRingEnd ℂ (u₀ j)) ∧
      ∀ t, (P t).mulVec (c t) = c t := by
  choose δ u_loc s_loc hδ hu_ana hu_unit hc_eq hs_ne using
    exists_local_desing_unit_vec hc_ana hc_ne
  let P_loc : ℝ → ℝ → Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℂ :=
    fun t₀ t ↦ Matrix.of fun i j ↦ u_loc t₀ t i * starRingEnd ℂ (u_loc t₀ t j)
  have hP_loc_ana : ∀ t₀ i j,
      AnalyticOnNhd ℝ (fun t ↦ P_loc t₀ t i j) (Ioo (t₀ - δ t₀) (t₀ + δ t₀)) :=
    fun t₀ i j t ht ↦
      (hu_ana t₀ i t ht).mul ((Complex.conjCLE.analyticAt _).comp (hu_ana t₀ j t ht))
  have hP_loc_formula : ∀ t₀ t, t ∈ Ioo (t₀ - δ t₀) (t₀ + δ t₀) → s_loc t₀ t ≠ 0 →
      ∀ i j, P_loc t₀ t i j =
        (((∑ k : Fin (m' + 1), Complex.normSq (c t k))⁻¹ : ℝ) : ℂ) *
          (c t i * starRingEnd ℂ (c t j)) := by
    intro t₀ t ht hs i j
    have hu_sq : ∑ k : Fin (m' + 1), Complex.normSq (u_loc t₀ t k) = 1 := by
      have hre := congrArg Complex.re (hu_unit t₀ t ht)
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, Complex.one_re] at hre
      exact (Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]).trans hre
    have hc_sq : ∑ k : Fin (m' + 1), Complex.normSq (c t k) = s_loc t₀ t ^ 2 := by
      have hterm : ∀ k : Fin (m' + 1),
          Complex.normSq (c t k) = s_loc t₀ t ^ 2 * Complex.normSq (u_loc t₀ t k) := fun k ↦ by
        rw [hc_eq t₀ t ht k, map_mul, Complex.normSq_ofReal]; ring
      simp_rw [hterm, ← Finset.mul_sum, hu_sq, mul_one]
    rw [hc_sq, hc_eq t₀ t ht i, hc_eq t₀ t ht j, map_mul, Complex.conj_ofReal]
    dsimp only [P_loc, Matrix.of_apply]
    have hs_c : (s_loc t₀ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    push_cast; field_simp [hs_c]
  have hself_mem : ∀ x : ℝ, x ∈ Ioo (x - δ x) (x + δ x) :=
    fun x ↦ ⟨by linarith [hδ x], by linarith [hδ x]⟩
  have hP_ovlp : ∀ (t₁ t₂ x : ℝ),
      x ∈ Ioo (t₁ - δ t₁) (t₁ + δ t₁) → x ∈ Ioo (t₂ - δ t₂) (t₂ + δ t₂) →
      P_loc t₁ x = P_loc t₂ x := fun t₁ t₂ x hx₁ hx₂ ↦ by
    have hc_punc : ∀ᶠ t in 𝓝[≠] x, s_loc t₁ t ≠ 0 ∧ s_loc t₂ t ≠ 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioo.mem_nhds hx₁, isOpen_Ioo.mem_nhds hx₂,
        isOpen_Ioo.mem_nhds (hself_mem x)] with t ht₁ ht₂ htx hne
      obtain ⟨k₀, hk₀⟩ : ∃ k₀, u_loc x t k₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have := hu_unit x t htx; simp [dotProduct, hall] at this
      have hct_ne : c t k₀ ≠ 0 := by
        rw [hc_eq x t htx k₀]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hs_ne x t htx hne)) hk₀
      exact ⟨fun h1 ↦ hct_ne (by rw [hc_eq t₁ t ht₁ k₀, h1, Complex.ofReal_zero, zero_mul]),
        fun h2 ↦ hct_ne (by rw [hc_eq t₂ t ht₂ k₀, h2, Complex.ofReal_zero, zero_mul])⟩
    have heq_punc : ∀ᶠ t in 𝓝[≠] x, P_loc t₁ t = P_loc t₂ t := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx₁),
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx₂), hc_punc] with t ht₁ ht₂ ⟨hs₁, hs₂⟩
      ext i j
      rw [hP_loc_formula t₁ t ht₁ hs₁ i j, hP_loc_formula t₂ t ht₂ hs₂ i j]
    ext i j
    have hfreq : ∃ᶠ t in 𝓝[≠] x, P_loc t₁ t i j = P_loc t₂ t i j :=
      (heq_punc.mono fun t ht ↦ congrArg (fun M ↦ M i j) ht).frequently
    have hev_nhds : (fun t ↦ P_loc t₁ t i j) =ᶠ[𝓝 x] fun t ↦ P_loc t₂ t i j :=
      ((hP_loc_ana t₁ i j x hx₁).frequently_eq_iff_eventually_eq
        (hP_loc_ana t₂ i j x hx₂)).mp hfreq
    exact hev_nhds.eq_of_nhds
  let P_glob : ℝ → Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℂ := fun x ↦ P_loc x x
  have hP_glob_ana : IsEntrywiseAnalytic P_glob :=
    (isEntrywiseAnalytic_def _).mpr fun i j t₀ _ ↦ by
      have hev : (fun x ↦ P_glob x i j) =ᶠ[𝓝 t₀] fun x ↦ P_loc t₀ x i j := by
        filter_upwards [isOpen_Ioo.mem_nhds (hself_mem t₀)] with x hx
        exact congrArg (fun M ↦ M i j) (hP_ovlp x t₀ x (hself_mem x) hx)
      exact (hP_loc_ana t₀ i j t₀ (hself_mem t₀)).congr hev.symm
  have hP_glob_herm : ∀ t, (P_glob t)ᴴ = P_glob t := fun t ↦ by
    ext i j; simp [P_glob, P_loc, Matrix.conjTranspose_apply, mul_comm]
  have hP_glob_idem : ∀ t, P_glob t * P_glob t = P_glob t := fun t ↦ by
    ext i j
    simp only [P_glob, P_loc, Matrix.mul_apply, Matrix.of_apply]
    calc ∑ k : Fin (m' + 1),
          (u_loc t t i * starRingEnd ℂ (u_loc t t k)) *
            (u_loc t t k * starRingEnd ℂ (u_loc t t j))
        = u_loc t t i * (∑ k : Fin (m' + 1), starRingEnd ℂ (u_loc t t k) * u_loc t t k) *
            starRingEnd ℂ (u_loc t t j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = u_loc t t i * 1 * starRingEnd ℂ (u_loc t t j) := by
          congr 2
          simpa [dotProduct, Pi.star_apply, RCLike.star_def] using hu_unit t t (hself_mem t)
      _ = u_loc t t i * starRingEnd ℂ (u_loc t t j) := by ring
  refine ⟨P_glob, u_loc 0 0, hP_glob_ana, hP_glob_herm, hP_glob_idem,
    hu_unit 0 0 (hself_mem 0), rfl, fun t ↦ ?_⟩
  ext i
  simp only [P_glob, P_loc, Matrix.mulVec, dotProduct, Matrix.of_apply, hc_eq t t (hself_mem t)]
  calc ∑ k : Fin (m' + 1),
        u_loc t t i * starRingEnd ℂ (u_loc t t k) * ((s_loc t t : ℂ) * u_loc t t k)
      = (s_loc t t : ℂ) * u_loc t t i *
          ∑ k : Fin (m' + 1), starRingEnd ℂ (u_loc t t k) * u_loc t t k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (s_loc t t : ℂ) * u_loc t t i * 1 := by
        congr 1
        simpa [dotProduct, Pi.star_apply, RCLike.star_def] using hu_unit t t (hself_mem t)
    _ = (s_loc t t : ℂ) * u_loc t t i := mul_one _

/-- **Global real-analytic polar decomposition of a nonzero complex scalar path**: any real-analytic
`α : ℝ → ℂ` not identically zero factors globally on `ℝ` as `α t = θ t * (σ₀ t : ℂ)` with `θ`
real-analytic of unit modulus (`star (θ t) * θ t = 1`) and `σ₀ : ℝ → ℝ` real-analytic. -/
private lemma exists_analytic_polar_scalar {α : ℝ → ℂ}
    (hα_ana : AnalyticOnNhd ℝ α Set.univ) (hα_ne : ∃ t₁, α t₁ ≠ 0) :
    ∃ (θ : ℝ → ℂ) (σ₀ : ℝ → ℝ),
      AnalyticOnNhd ℝ θ Set.univ ∧
      AnalyticOnNhd ℝ σ₀ Set.univ ∧
      (∀ t, starRingEnd ℂ (θ t) * θ t = 1) ∧
      ∀ t, α t = θ t * (σ₀ t : ℂ) := by
  obtain ⟨t₁, ht₁_ne⟩ := hα_ne
  choose δ θ_v s_loc hδ hθ_v_ana hθ_v_unit hα_eq hs_ne using
    exists_local_desing_unit_vec (c := fun t (_ : Fin 1) ↦ α t) (fun _ ↦ hα_ana) ⟨t₁, 0, ht₁_ne⟩
  let θ_loc : ℝ → ℝ → ℂ := fun t₀ t ↦ θ_v t₀ t 0
  have hθ_loc_ana : ∀ t₀, AnalyticOnNhd ℝ (θ_loc t₀) (Ioo (t₀ - δ t₀) (t₀ + δ t₀)) :=
    fun t₀ ↦ hθ_v_ana t₀ 0
  have hθ_loc_unit : ∀ t₀, ∀ t ∈ Ioo (t₀ - δ t₀) (t₀ + δ t₀),
      starRingEnd ℂ (θ_loc t₀ t) * θ_loc t₀ t = 1 := fun t₀ t ht ↦ by
    simpa [θ_loc, dotProduct, Pi.star_apply, RCLike.star_def] using hθ_v_unit t₀ t ht
  have hα_loc : ∀ t₀, ∀ t ∈ Ioo (t₀ - δ t₀) (t₀ + δ t₀),
      α t = (s_loc t₀ t : ℂ) * θ_loc t₀ t := fun t₀ t ht ↦ hα_eq t₀ t ht 0
  have hnorm_loc : ∀ t₀, ∀ t ∈ Ioo (t₀ - δ t₀) (t₀ + δ t₀),
      Complex.normSq (α t) = s_loc t₀ t ^ 2 := fun t₀ t ht ↦ by
    rw [hα_loc t₀ t ht, map_mul, Complex.normSq_ofReal]
    have hu : Complex.normSq (θ_loc t₀ t) = 1 := by
      have := congrArg Complex.re (hθ_loc_unit t₀ t ht)
      rwa [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
    rw [hu]; ring
  let ψ_loc : ℝ → ℝ → ℂ := fun t₀ t ↦ _root_.deriv (θ_loc t₀) t * starRingEnd ℂ (θ_loc t₀ t)
  have hψ_loc_ana : ∀ t₀, AnalyticOnNhd ℝ (ψ_loc t₀) (Ioo (t₀ - δ t₀) (t₀ + δ t₀)) :=
    fun t₀ t ht ↦ (analyticAt_deriv_of_analyticAt (hθ_loc_ana t₀ t ht)).mul
      ((Complex.conjCLE.analyticAt _).comp (hθ_loc_ana t₀ t ht))
  have hψ_loc_skew : ∀ t₀, ∀ t ∈ Ioo (t₀ - δ t₀) (t₀ + δ t₀),
      starRingEnd ℂ (ψ_loc t₀ t) = -ψ_loc t₀ t := fun t₀ t ht ↦ by
    have hd : HasDerivAt (θ_loc t₀) (_root_.deriv (θ_loc t₀) t) t :=
      (hθ_loc_ana t₀ t ht).differentiableAt.hasDerivAt
    have h1 := hd.star.mul hd
    have h2 : HasDerivAt (fun s ↦ starRingEnd ℂ (θ_loc t₀ s) * θ_loc t₀ s) 0 t := by
      refine (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hθ_loc_unit t₀ s hs
    have hsum0 := h1.unique h2
    simp only [RCLike.star_def] at hsum0
    refine eq_neg_of_add_eq_zero_left ?_
    dsimp only [ψ_loc]; rw [map_mul, starRingEnd_self_apply]
    linear_combination hsum0
  have hself_mem : ∀ x : ℝ, x ∈ Ioo (x - δ x) (x + δ x) :=
    fun x ↦ ⟨by linarith [hδ x], by linarith [hδ x]⟩
  have hψ_ovlp : ∀ (t₁ t₂ x : ℝ),
      x ∈ Ioo (t₁ - δ t₁) (t₁ + δ t₁) → x ∈ Ioo (t₂ - δ t₂) (t₂ + δ t₂) →
      ψ_loc t₁ x = ψ_loc t₂ x := fun t₁ t₂ x hx₁ hx₂ ↦ by
    let q : ℝ → ℂ := fun t ↦ starRingEnd ℂ (θ_loc t₁ t) * θ_loc t₂ t
    have hq_ana : AnalyticAt ℝ q x :=
      ((Complex.conjCLE.analyticAt _).comp (hθ_loc_ana t₁ x hx₁)).mul (hθ_loc_ana t₂ x hx₂)
    have hq_sq_punc : ∀ᶠ t in 𝓝[≠] x, q t * q t - 1 = 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioo.mem_nhds hx₁, isOpen_Ioo.mem_nhds hx₂,
        isOpen_Ioo.mem_nhds (hself_mem x)] with t ht₁ ht₂ htx hne
      have hαt_ne : α t ≠ 0 := by
        rw [hα_loc x t htx]
        have hθx_ne : θ_loc x t ≠ 0 := fun hz ↦ by
          have := hθ_loc_unit x t htx; simp [hz] at this
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hs_ne x t htx hne)) hθx_ne
      have hs₂_ne : (s_loc t₂ t : ℂ) ≠ 0 :=
        fun hz ↦ hαt_ne (by rw [hα_loc t₂ t ht₂, hz, zero_mul])
      have hrel : (s_loc t₂ t : ℂ) * q t = (s_loc t₁ t : ℂ) := by
        dsimp only [q]
        calc (s_loc t₂ t : ℂ) * (starRingEnd ℂ (θ_loc t₁ t) * θ_loc t₂ t)
            = starRingEnd ℂ (θ_loc t₁ t) * ((s_loc t₂ t : ℂ) * θ_loc t₂ t) := by ring
          _ = starRingEnd ℂ (θ_loc t₁ t) * ((s_loc t₁ t : ℂ) * θ_loc t₁ t) := by
                rw [← hα_loc t₂ t ht₂, hα_loc t₁ t ht₁]
          _ = (s_loc t₁ t : ℂ) * (starRingEnd ℂ (θ_loc t₁ t) * θ_loc t₁ t) := by ring
          _ = (s_loc t₁ t : ℂ) := by rw [hθ_loc_unit t₁ t ht₁, mul_one]
      have hnorm_sq : s_loc t₁ t ^ 2 = s_loc t₂ t ^ 2 :=
        (hnorm_loc t₁ t ht₁).symm.trans (hnorm_loc t₂ t ht₂)
      have hsq_eq : (s_loc t₂ t : ℂ) ^ 2 * (q t * q t - 1) = 0 := by
        calc (s_loc t₂ t : ℂ) ^ 2 * (q t * q t - 1)
            = ((s_loc t₂ t : ℂ) * q t) ^ 2 - (s_loc t₂ t : ℂ) ^ 2 := by ring
          _ = (s_loc t₁ t : ℂ) ^ 2 - (s_loc t₂ t : ℂ) ^ 2 := by rw [hrel]
          _ = ((s_loc t₁ t ^ 2 - s_loc t₂ t ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = 0 := by rw [hnorm_sq, sub_self, Complex.ofReal_zero]
      exact (mul_eq_zero.mp hsq_eq).resolve_left (pow_ne_zero 2 hs₂_ne)
    have hq_sq_ev : (fun t ↦ q t * q t - 1) =ᶠ[𝓝 x] 0 :=
      ((hq_ana.mul hq_ana).sub analyticAt_const).frequently_zero_iff_eventually_zero.mp
        hq_sq_punc.frequently
    have hqx_sq : q x * q x = 1 := sub_eq_zero.mp hq_sq_ev.eq_of_nhds
    have hqx_ne : q x ≠ 0 := fun hz ↦ by rw [hz, zero_mul] at hqx_sq; exact zero_ne_one hqx_sq
    have hdq_zero : _root_.deriv q x = 0 := by
      have hdq := hq_ana.differentiableAt.hasDerivAt
      have h1 : HasDerivAt (fun t ↦ q t * q t - 1)
          (_root_.deriv q x * q x + q x * _root_.deriv q x) x := by
        simpa using (hdq.mul hdq).sub_const (1 : ℂ)
      have h2 : HasDerivAt (fun t ↦ q t * q t - 1) 0 x :=
        (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hq_sq_ev
      have h2q : (2 : ℂ) * q x * _root_.deriv q x = 0 := by linear_combination h1.unique h2
      exact (mul_eq_zero.mp h2q).resolve_left (mul_ne_zero two_ne_zero hqx_ne)
    have hθ2_eq : θ_loc t₂ =ᶠ[𝓝 x] fun t ↦ θ_loc t₁ t * q t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx₁] with t ht₁
      dsimp only [q]
      calc θ_loc t₂ t = (starRingEnd ℂ (θ_loc t₁ t) * θ_loc t₁ t) * θ_loc t₂ t := by
            rw [hθ_loc_unit t₁ t ht₁, one_mul]
        _ = θ_loc t₁ t * (starRingEnd ℂ (θ_loc t₁ t) * θ_loc t₂ t) := by ring
    have hdθ2 : _root_.deriv (θ_loc t₂) x = _root_.deriv (θ_loc t₁) x * q x := by
      have h1 := (hθ_loc_ana t₂ x hx₂).differentiableAt.hasDerivAt
      have h2 := (hθ_loc_ana t₁ x hx₁).differentiableAt.hasDerivAt.mul
        hq_ana.differentiableAt.hasDerivAt
      have heq := h1.unique (h2.congr_of_eventuallyEq hθ2_eq)
      rwa [hdq_zero, mul_zero, add_zero] at heq
    have hqx_unit : q x * starRingEnd ℂ (q x) = 1 := by
      dsimp only [q]; rw [map_mul, starRingEnd_self_apply]
      calc (starRingEnd ℂ (θ_loc t₁ x) * θ_loc t₂ x) *
            (θ_loc t₁ x * starRingEnd ℂ (θ_loc t₂ x))
          = (starRingEnd ℂ (θ_loc t₁ x) * θ_loc t₁ x) *
              (starRingEnd ℂ (θ_loc t₂ x) * θ_loc t₂ x) := by ring
        _ = 1 := by rw [hθ_loc_unit t₁ x hx₁, hθ_loc_unit t₂ x hx₂, mul_one]
    have hθ2x : θ_loc t₂ x = θ_loc t₁ x * q x := hθ2_eq.eq_of_nhds
    symm
    calc ψ_loc t₂ x
        = (_root_.deriv (θ_loc t₁) x * q x) *
            (starRingEnd ℂ (θ_loc t₁ x) * starRingEnd ℂ (q x)) := by
          dsimp only [ψ_loc]; rw [hdθ2, hθ2x, map_mul]
      _ = (_root_.deriv (θ_loc t₁) x * starRingEnd ℂ (θ_loc t₁ x)) *
            (q x * starRingEnd ℂ (q x)) := by ring
      _ = ψ_loc t₁ x := by rw [hqx_unit, mul_one]
  let ψ_glob : ℝ → ℂ := fun x ↦ ψ_loc x x
  have hψ_glob_ana : AnalyticOnNhd ℝ ψ_glob Set.univ := fun t₀ _ ↦ by
    have hev : ψ_glob =ᶠ[𝓝 t₀] ψ_loc t₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds (hself_mem t₀)] with x hx
      exact hψ_ovlp x t₀ x (hself_mem x) hx
    exact (hψ_loc_ana t₀ t₀ (hself_mem t₀)).congr hev.symm
  have hψ_glob_skew : ∀ t, starRingEnd ℂ (ψ_glob t) = -ψ_glob t :=
    fun t ↦ hψ_loc_skew t t (hself_mem t)
  let Ψ_mat : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun t ↦ Matrix.of fun _ _ ↦ ψ_glob t
  have hΨ_mat_ana : IsEntrywiseAnalytic Ψ_mat :=
    (isEntrywiseAnalytic_def _).mpr fun _ _ t _ ↦ hψ_glob_ana t trivial
  have hΨ_mat_skew : ∀ t, (Ψ_mat t)ᴴ = -Ψ_mat t := fun t ↦ by
    ext a b
    have ha : a = 0 := Fin.ext (Nat.lt_one_iff.mp a.2)
    have hb : b = 0 := Fin.ext (Nat.lt_one_iff.mp b.2)
    subst ha; subst hb
    simpa [Ψ_mat, Matrix.conjTranspose_apply, RCLike.star_def] using hψ_glob_skew t
  obtain ⟨Θ, hΘ_ana, hΘ0, hΘ_unit, hΘ_deriv⟩ :=
    exists_unitary_analytic_ode_left hΨ_mat_ana hΨ_mat_skew 0
  let θ : ℝ → ℂ := fun t ↦ θ_loc 0 0 * Θ t 0 0
  have hθ_ana : AnalyticOnNhd ℝ θ Set.univ := fun t _ ↦
    analyticAt_const.mul (hΘ_ana.analyticAt 0 0 t)
  have hθ_unit : ∀ t, starRingEnd ℂ (θ t) * θ t = 1 := fun t ↦ by
    have hΘ_u : starRingEnd ℂ (Θ t 0 0) * Θ t 0 0 = 1 := by
      have hent := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0)
        (Matrix.mem_unitaryGroup_iff'.mp (hΘ_unit t))
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def] using hent
    dsimp only [θ]; rw [map_mul]
    calc (starRingEnd ℂ (θ_loc 0 0) * starRingEnd ℂ (Θ t 0 0)) * (θ_loc 0 0 * Θ t 0 0)
        = (starRingEnd ℂ (θ_loc 0 0) * θ_loc 0 0) *
            (starRingEnd ℂ (Θ t 0 0) * Θ t 0 0) := by ring
      _ = 1 := by rw [hθ_loc_unit 0 0 (hself_mem 0), hΘ_u, mul_one]
  have hθ_deriv : ∀ t, HasDerivAt θ (ψ_glob t * θ t) t := fun t ↦ by
    refine ((hΘ_deriv t 0 0).const_mul (θ_loc 0 0)).congr_deriv ?_
    have hm : (Ψ_mat t * Θ t) 0 0 = ψ_glob t * Θ t 0 0 := by simp [Ψ_mat, Matrix.mul_apply]
    rw [hm]; dsimp only [θ]; ring
  have hθ_eq_loc0 : ∀ t ∈ Ioo (0 - δ 0) (0 + δ 0), θ t = θ_loc 0 t := by
    let g : ℝ → ℂ := fun s ↦ starRingEnd ℂ (θ s) * θ_loc 0 s
    have hg_deriv : ∀ s ∈ Ioo (0 - δ 0) (0 + δ 0), HasDerivAt g 0 s := fun s hs ↦ by
      refine ((hθ_deriv s).star.mul
        (hθ_loc_ana 0 s hs).differentiableAt.hasDerivAt).congr_deriv ?_
      have hψ0 : ψ_glob s = ψ_loc 0 s := hψ_ovlp s 0 s (hself_mem s) hs
      have hψθ : ψ_loc 0 s * θ_loc 0 s = _root_.deriv (θ_loc 0) s := by
        dsimp only [ψ_loc]
        calc _root_.deriv (θ_loc 0) s * starRingEnd ℂ (θ_loc 0 s) * θ_loc 0 s
            = _root_.deriv (θ_loc 0) s * (starRingEnd ℂ (θ_loc 0 s) * θ_loc 0 s) := by ring
          _ = _root_.deriv (θ_loc 0) s := by rw [hθ_loc_unit 0 s hs, mul_one]
      simp only [RCLike.star_def]
      rw [map_mul, hψ_glob_skew s, hψ0]
      calc -ψ_loc 0 s * starRingEnd ℂ (θ s) * θ_loc 0 s +
            starRingEnd ℂ (θ s) * _root_.deriv (θ_loc 0) s
          = -starRingEnd ℂ (θ s) * (ψ_loc 0 s * θ_loc 0 s) +
              starRingEnd ℂ (θ s) * _root_.deriv (θ_loc 0) s := by ring
        _ = 0 := by rw [hψθ]; ring
    have hg_const : ∀ t ∈ Ioo (0 - δ 0) (0 + δ 0), g t = g 0 := fun t ht ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hg_deriv s hs).deriv) ht (hself_mem 0)
    have hg0 : g 0 = 1 := by
      have hΘ00 : Θ 0 0 0 = 1 := by rw [hΘ0]; rfl
      dsimp only [g, θ]; rw [hΘ00, mul_one]; exact hθ_loc_unit 0 0 (hself_mem 0)
    intro t ht
    have hgt : starRingEnd ℂ (θ t) * θ_loc 0 t = 1 := (hg_const t ht).trans hg0
    calc θ t = θ t * (starRingEnd ℂ (θ t) * θ_loc 0 t) := by rw [hgt, mul_one]
      _ = (starRingEnd ℂ (θ t) * θ t) * θ_loc 0 t := by ring
      _ = θ_loc 0 t := by rw [hθ_unit t, one_mul]
  let ζ : ℝ → ℂ := fun t ↦ starRingEnd ℂ (θ t) * α t
  have hζ_ana : AnalyticOnNhd ℝ ζ Set.univ := fun t _ ↦
    ((Complex.conjCLE.analyticAt _).comp (hθ_ana t trivial)).mul (hα_ana t trivial)
  let σ₀ : ℝ → ℝ := fun t ↦ (ζ t).re
  have hσ₀_ana : AnalyticOnNhd ℝ σ₀ Set.univ := fun t _ ↦
    (Complex.reCLM.analyticAt _).comp (hζ_ana t trivial)
  have hζ_im_ana : AnalyticOnNhd ℝ (fun t ↦ (ζ t).im) Set.univ := fun t _ ↦
    (Complex.imCLM.analyticAt _).comp (hζ_ana t trivial)
  have hζ_im_ev : (fun t ↦ (ζ t).im) =ᶠ[𝓝 0] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (hself_mem 0)] with t ht
    change (starRingEnd ℂ (θ t) * α t).im = 0
    rw [hθ_eq_loc0 t ht, hα_loc 0 t ht]
    have hval : starRingEnd ℂ (θ_loc 0 t) * ((s_loc 0 t : ℂ) * θ_loc 0 t) = (s_loc 0 t : ℂ) := by
      calc starRingEnd ℂ (θ_loc 0 t) * ((s_loc 0 t : ℂ) * θ_loc 0 t)
          = (s_loc 0 t : ℂ) * (starRingEnd ℂ (θ_loc 0 t) * θ_loc 0 t) := by ring
        _ = (s_loc 0 t : ℂ) := by rw [hθ_loc_unit 0 t ht, mul_one]
    rw [hval, Complex.ofReal_im]
  have hζ_im_zero : ∀ t, (ζ t).im = 0 := fun t ↦
    hζ_im_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ trivial hζ_im_ev trivial
  refine ⟨θ, σ₀, hθ_ana, hσ₀_ana, hθ_unit, fun t ↦ ?_⟩
  have hζ_eq : ζ t = (σ₀ t : ℂ) := Complex.ext rfl (by simp [hζ_im_zero t])
  calc α t = (starRingEnd ℂ (θ t) * θ t) * α t := by rw [hθ_unit t, one_mul]
    _ = θ t * ζ t := by dsimp only [ζ]; ring
    _ = θ t * (σ₀ t : ℂ) := by rw [hζ_eq]

private def borderUnitary {d : ℕ} (z : ℂ) (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases z (fun _ ↦ 0) j)
    (fun a ↦ Fin.cases 0 (fun b ↦ U a b) j) i

private lemma isEntrywiseAnalytic_borderUnitary {d : ℕ} {z : ℝ → ℂ}
    {U : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hz : AnalyticOnNhd ℝ z Set.univ) (hU : IsEntrywiseAnalytic U) :
    IsEntrywiseAnalytic (fun t ↦ borderUnitary (z t) (U t)) := by
  rw [isEntrywiseAnalytic_def]
  intro i j t _
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  · simpa [borderUnitary] using hz t trivial
  · simpa [borderUnitary] using analyticAt_const
  · simpa [borderUnitary] using analyticAt_const
  · simpa [borderUnitary] using hU.analyticAt a b t

private lemma borderUnitary_mem_unitaryGroup {d : ℕ} {z : ℂ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hz : starRingEnd ℂ z * z = 1) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    borderUnitary z U ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have hUr : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  ext i j
  change ((borderUnitary z U)ᴴ * borderUnitary z U) i j =
    (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  · simpa [borderUnitary, RCLike.star_def] using hz
  · simp [borderUnitary, (Fin.succ_ne_zero b).symm]
  · simp [borderUnitary]
  · have hab := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M a b) hUr
    simpa [borderUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.succ_inj] using hab

private lemma borderUnitary_deflate_tallDiagPad {m' n : ℕ} (hmn : n + 1 ≤ m' + 1)
    (hm'n : n ≤ m') {M : Matrix (Fin (m' + 1)) (Fin (n + 1)) ℂ}
    {θ : ℂ} {σ₀ : ℝ} {W_red : Matrix (Fin m') (Fin m') ℂ}
    {V_red : Matrix (Fin n) (Fin n) ℂ} {σ_red : Fin n → ℝ}
    (h00 : M 0 0 = θ * (σ₀ : ℂ))
    (hcol0 : ∀ a : Fin m', M a.succ 0 = 0)
    (hrow0 : ∀ b : Fin n, M 0 b.succ = 0)
    (hred : (Matrix.of fun a b ↦ M a.succ b.succ) =
      W_red * tallDiagPad hm'n (Matrix.diagonal (fun b ↦ (σ_red b : ℂ))) * V_redᴴ) :
    M = borderUnitary θ W_red *
      tallDiagPad hmn
        (Matrix.diagonal (fun j ↦ (Fin.cases (motive := fun _ ↦ ℝ) σ₀ σ_red j : ℂ))) *
      (borderUnitary 1 V_red)ᴴ := by
  let d : Fin (n + 1) → ℂ :=
    fun j ↦ (Fin.cases (motive := fun _ ↦ ℝ) σ₀ σ_red j : ℂ)
  let P_mat : Matrix (Fin (m' + 1)) (Fin (n + 1)) ℂ := tallDiagPad hmn (Matrix.diagonal d)
  let P_red : Matrix (Fin m') (Fin n) ℂ :=
    tallDiagPad hm'n (Matrix.diagonal (fun c ↦ (σ_red c : ℂ)))
  have hpad_00 : P_mat 0 0 = (σ₀ : ℂ) := by simp [P_mat, tallDiagPad_apply, d]
  have hpad_0s : ∀ b : Fin n, P_mat 0 b.succ = 0 := fun b ↦ by
    simp [P_mat, tallDiagPad_apply, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero b).symm]
  have hpad_s0 : ∀ a : Fin m', P_mat a.succ 0 = 0 := fun a ↦ by
    simp only [P_mat, tallDiagPad_apply]
    split_ifs with ha
    · exact Matrix.diagonal_apply_ne _ (by simp [Fin.ext_iff])
    · rfl
  have hpad_ss : ∀ (a : Fin m') (b : Fin n), P_mat a.succ b.succ = P_red a b := fun a b ↦ by
    simp only [P_mat, P_red, tallDiagPad_apply, Fin.val_succ]
    by_cases ha : a.1 < n
    · have has : a.1 + 1 < n + 1 := Nat.succ_lt_succ ha
      rw [dite_eq_left has, dite_eq_left ha]
      have hidx : (⟨a.1 + 1, has⟩ : Fin (n + 1)) = (⟨a.1, ha⟩ : Fin n).succ := Fin.ext rfl
      rw [hidx]
      obtain rfl | hab := eq_or_ne (⟨a.1, ha⟩ : Fin n) b
      · simp [d]
      · rw [Matrix.diagonal_apply_ne _ (Fin.succ_inj.ne.mpr hab),
          Matrix.diagonal_apply_ne _ hab]
    · have has : ¬ a.1 + 1 < n + 1 := fun h ↦ ha (Nat.lt_of_succ_lt_succ h)
      rw [dite_eq_right has, dite_eq_right ha]
  change M = borderUnitary θ W_red * P_mat * (borderUnitary 1 V_red)ᴴ
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  · simp [borderUnitary, hpad_00, h00]
  · simp [borderUnitary, hpad_0s, hrow0]
  · simp [borderUnitary, hpad_s0, hcol0]
  · have hab := congrArg (fun X : Matrix (Fin m') (Fin n) ℂ ↦ X a b) hred
    dsimp only [Matrix.of_apply] at hab
    change M a.succ b.succ = _ at hab
    rw [hab]
    change (W_red * P_red * V_redᴴ) a b = _
    simp [borderUnitary, hpad_ss, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma exists_analytic_svd_aux :
    ∀ (n m : ℕ) (hmn : n ≤ m) {B : ℝ → Matrix (Fin m) (Fin n) ℂ},
      IsEntrywiseAnalytic B →
      ∃ (W : ℝ → Matrix (Fin m) (Fin m) ℂ) (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
        (σ : Fin n → ℝ → ℝ),
        IsEntrywiseAnalytic W ∧
        IsEntrywiseAnalytic V ∧
        (∀ j, AnalyticOnNhd ℝ (σ j) Set.univ) ∧
        (∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
        (∀ t, V t ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
        ∀ t : ℝ, B t = W t * tallDiagPad hmn (Matrix.diagonal (fun j ↦ (σ j t : ℂ))) * (V t)ᴴ
  | 0, m, hmn, B, _ =>
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun j ↦ Fin.elim0 j,
      isEntrywiseAnalytic_const 1, isEntrywiseAnalytic_const 1, fun j ↦ Fin.elim0 j,
      fun _ ↦ (Matrix.unitaryGroup (Fin m) ℂ).one_mem,
      fun _ ↦ (Matrix.unitaryGroup (Fin 0) ℂ).one_mem,
      fun _ ↦ Matrix.ext fun _ j ↦ Fin.elim0 j⟩
  | n + 1, m, hmn, B, hB => by
    rcases m with _ | m'
    · omega
    have hm'n : n ≤ m' := Nat.succ_le_succ_iff.mp hmn
    by_cases hzero : ∀ t i j, B t i j = 0
    · refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 0,
        isEntrywiseAnalytic_const 1, isEntrywiseAnalytic_const 1, fun _ _ _ ↦ analyticAt_const,
        fun _ ↦ (Matrix.unitaryGroup (Fin (m' + 1)) ℂ).one_mem,
        fun _ ↦ (Matrix.unitaryGroup (Fin (n + 1)) ℂ).one_mem, fun t ↦ ?_⟩
      have hdiag0 : Matrix.diagonal (fun _ : Fin (n + 1) ↦ ((0 : ℝ) : ℂ)) = 0 := by
        ext a b; simp [Matrix.diagonal_apply]
      rw [hdiag0, tallDiagPad_zero, Matrix.mul_zero, Matrix.zero_mul]
      ext i j; exact hzero t i j
    · push Not at hzero
      obtain ⟨t_nz, i_nz, j_orig, hB_nz⟩ := hzero
      let G : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t ↦ (B t)ᴴ * B t
      have hG_ana : IsEntrywiseAnalytic G :=
        isEntrywiseAnalytic_mul (isEntrywiseAnalytic_conjTranspose hB) hB
      have hG_herm : ∀ t, (G t).IsHermitian := fun t ↦ by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      obtain ⟨V₁, μ, hV₁_ana, _, hV₁_unit, hG_eq⟩ :=
        exists_rellich_unitary_spectral hG_ana hG_herm
      let C₁ : ℝ → Matrix (Fin (m' + 1)) (Fin (n + 1)) ℂ := fun t ↦ B t * V₁ t
      have hC₁_nz : ∃ j₀ t₁ i₁, C₁ t₁ i₁ j₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hC₁0 : C₁ t_nz = 0 := Matrix.ext fun i j ↦ hall j t_nz i
        have hV₁_r : V₁ t_nz * (V₁ t_nz)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hV₁_unit t_nz)
        have hB0 : B t_nz = 0 := by
          calc B t_nz = B t_nz * (V₁ t_nz * (V₁ t_nz)ᴴ) := by rw [hV₁_r, Matrix.mul_one]
            _ = C₁ t_nz * (V₁ t_nz)ᴴ := (Matrix.mul_assoc _ _ _).symm
            _ = 0 := by rw [hC₁0, Matrix.zero_mul]
        exact hB_nz (by rw [hB0]; rfl)
      obtain ⟨j₀, t₁, i₁, hC₁_ne⟩ := hC₁_nz
      let π : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
      let V₂ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t ↦ V₁ t * permMat π
      have hV₂_ana : IsEntrywiseAnalytic V₂ :=
        isEntrywiseAnalytic_mul hV₁_ana (isEntrywiseAnalytic_const (permMat π))
      have hV₂_unit : ∀ t, V₂ t ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := fun t ↦
        (Matrix.unitaryGroup (Fin (n + 1)) ℂ).mul_mem (hV₁_unit t) (permMat_mem_unitaryGroup π)
      let C : ℝ → Matrix (Fin (m' + 1)) (Fin (n + 1)) ℂ := fun t ↦ B t * V₂ t
      have hC_ana : IsEntrywiseAnalytic C := isEntrywiseAnalytic_mul hB hV₂_ana
      have hC_eq_C₁ : ∀ t, C t = C₁ t * permMat π :=
        fun t ↦ (Matrix.mul_assoc (B t) (V₁ t) (permMat π)).symm
      have hC_col0_ne : C t₁ i₁ 0 ≠ 0 := by
        rwa [hC_eq_C₁ t₁, mul_permMat_apply, Equiv.swap_apply_left]
      have hC_orth : ∀ (t : ℝ) (b : Fin n), ((C t)ᴴ * C t) 0 b.succ = 0 := fun t b ↦ by
        have hC₁_gram : (C₁ t)ᴴ * C₁ t = Matrix.diagonal (fun k ↦ (μ k t : ℂ)) := by
          have hV₁_l : (V₁ t)ᴴ * V₁ t = 1 := Matrix.mem_unitaryGroup_iff'.mp (hV₁_unit t)
          calc (C₁ t)ᴴ * C₁ t = (V₁ t)ᴴ * G t * V₁ t := by
                simp only [C₁, G, Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = ((V₁ t)ᴴ * V₁ t) * Matrix.diagonal (fun k ↦ (μ k t : ℂ)) *
                  ((V₁ t)ᴴ * V₁ t) := by rw [hG_eq t]; simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun k ↦ (μ k t : ℂ)) := by
                rw [hV₁_l, Matrix.one_mul, Matrix.mul_one]
        have hentry : ((C t)ᴴ * C t) 0 b.succ = ((C₁ t)ᴴ * C₁ t) (π 0) (π b.succ) := by
          rw [hC_eq_C₁ t, Matrix.mul_apply, Matrix.mul_apply]
          simp only [Matrix.conjTranspose_apply, mul_permMat_apply]
        rw [hentry, hC₁_gram, Matrix.diagonal_apply_ne _ (π.injective.ne (Fin.succ_ne_zero b).symm)]
      obtain ⟨P_glob, u₀, hP_ana, hP_herm, hP_idem, hu₀_unit, hP0_eq, hPc⟩ :=
        exists_global_rankOne_proj_of_analytic_vec
          (c := fun t i ↦ C t i 0) (fun i ↦ (isEntrywiseAnalytic_def C).mp hC_ana i 0)
          ⟨t₁, i₁, hC_col0_ne⟩
      obtain ⟨W_kato, hWk_ana, _, hWk_unit, hPWk⟩ :=
        exists_kato_projection_transport hP_ana hP_herm hP_idem 0
      obtain ⟨Q₀, hQ₀_unit, hQ₀_col0⟩ := exists_unitary_first_col hu₀_unit
      let Q : ℝ → Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℂ := fun t ↦ W_kato t * Q₀
      have hQ_ana : IsEntrywiseAnalytic Q :=
        isEntrywiseAnalytic_mul hWk_ana (isEntrywiseAnalytic_const Q₀)
      have hQ_unit : ∀ t, Q t ∈ Matrix.unitaryGroup (Fin (m' + 1)) ℂ := fun t ↦
        (Matrix.unitaryGroup (Fin (m' + 1)) ℂ).mul_mem (hWk_unit t) hQ₀_unit
      let E₀ : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℂ :=
        Matrix.diagonal fun k ↦ if k = 0 then 1 else 0
      have hP0Q0 : P_glob 0 * Q₀ = Q₀ * E₀ := by
        have hQ₀_l : Q₀ᴴ * Q₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ₀_unit
        have hrhs : ∀ i j, (Q₀ * E₀) i j = if j = 0 then u₀ i else 0 := fun i j ↦ by
          dsimp only [E₀]; rw [Matrix.mul_diagonal]
          split_ifs with hj
          · subst hj; rw [mul_one, hQ₀_col0]
          · exact mul_zero _
        ext i j; rw [hrhs i j, hP0_eq, Matrix.mul_apply]
        simp only [Matrix.of_apply]
        by_cases hj : j = 0
        · subst hj; simp only [↓reduceIte]
          calc ∑ k : Fin (m' + 1), u₀ i * starRingEnd ℂ (u₀ k) * Q₀ k 0
              = u₀ i * ∑ k : Fin (m' + 1), starRingEnd ℂ (u₀ k) * u₀ k := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by rw [hQ₀_col0 k]; ring
            _ = u₀ i * 1 := congrArg (u₀ i * ·)
                (by simpa [dotProduct, Pi.star_apply, RCLike.star_def] using hu₀_unit)
            _ = u₀ i := mul_one _
        · simp only [hj, ↓reduceIte]
          have horth : ∑ k : Fin (m' + 1), starRingEnd ℂ (u₀ k) * Q₀ k j = 0 := by
            have hent := congrArg (fun X : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℂ ↦ X 0 j) hQ₀_l
            have hj0 : (0 : Fin (m' + 1)) ≠ j := Ne.symm hj
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hQ₀_col0, hj0,
              RCLike.star_def] using hent
          calc ∑ k : Fin (m' + 1), u₀ i * starRingEnd ℂ (u₀ k) * Q₀ k j
              = u₀ i * ∑ k : Fin (m' + 1), starRingEnd ℂ (u₀ k) * Q₀ k j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = 0 := by rw [horth, mul_zero]
      have hQP : ∀ t, (Q t)ᴴ * P_glob t = E₀ * (Q t)ᴴ := fun t ↦ by
        have hPQ : P_glob t * Q t = Q t * E₀ := by
          dsimp only [Q]
          rw [← Matrix.mul_assoc, hPWk t, Matrix.mul_assoc, hP0Q0, ← Matrix.mul_assoc]
        have hE0_herm : E₀ᴴ = E₀ := by
          ext a b
          obtain rfl | hab := eq_or_ne a b
          · simp only [E₀, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
            split_ifs <;> simp
          · simp [E₀, Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (Ne.symm hab)]
        have hconj := congrArg Matrix.conjTranspose hPQ
        rw [Matrix.conjTranspose_mul (P_glob t) (Q t), Matrix.conjTranspose_mul (Q t) E₀,
          hP_herm t, hE0_herm] at hconj
        exact hconj
      let M : ℝ → Matrix (Fin (m' + 1)) (Fin (n + 1)) ℂ := fun t ↦ (Q t)ᴴ * C t
      have hM_ana : IsEntrywiseAnalytic M :=
        isEntrywiseAnalytic_mul (isEntrywiseAnalytic_conjTranspose hQ_ana) hC_ana
      have hM_col0 : ∀ (t : ℝ) (a : Fin m'), M t a.succ 0 = 0 := fun t a ↦ by
        have hmv : M t a.succ 0 = ((Q t)ᴴ.mulVec (fun k ↦ C t k 0)) a.succ := by
          simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [hmv, ← hPc t, Matrix.mulVec_mulVec, hQP t]
        simp [E₀, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Fin.succ_ne_zero a]
      let α : ℝ → ℂ := fun t ↦ M t 0 0
      have hα_ana : AnalyticOnNhd ℝ α Set.univ := (isEntrywiseAnalytic_def M).mp hM_ana 0 0
      have hC_col0_eq : ∀ (t : ℝ) (k : Fin (m' + 1)), C t k 0 = α t * Q t k 0 := fun t k ↦ by
        have hQ_r : Q t * (Q t)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hQ_unit t)
        have hQM : Q t * M t = C t := by
          dsimp only [M]; rw [← Matrix.mul_assoc, hQ_r, Matrix.one_mul]
        rw [← hQM, Matrix.mul_apply, Fin.sum_univ_succ]
        have htail : ∑ a : Fin m', Q t k a.succ * M t a.succ 0 = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by rw [hM_col0 t a, mul_zero]
        rw [htail, add_zero, mul_comm]
      have hα_ne : ∃ t, α t ≠ 0 :=
        ⟨t₁, fun hz ↦ hC_col0_ne (by rw [hC_col0_eq t₁ i₁, hz, zero_mul])⟩
      have hM_row0 : ∀ (t : ℝ) (b : Fin n), M t 0 b.succ = 0 := fun t b ↦ by
        have hmul0 : ∀ s : ℝ, starRingEnd ℂ (α s) * M s 0 b.succ = 0 := fun s ↦ by
          calc starRingEnd ℂ (α s) * M s 0 b.succ
              = ∑ k : Fin (m' + 1), starRingEnd ℂ (α s * Q s k 0) * C s k b.succ := by
                simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, map_mul,
                  RCLike.star_def, Finset.mul_sum, mul_assoc]
            _ = ((C s)ᴴ * C s) 0 b.succ := by
                simp_rw [← hC_col0_eq s]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
            _ = 0 := hC_orth s b
        have hα_t1 : α t₁ ≠ 0 := fun hz ↦ hC_col0_ne (by rw [hC_col0_eq t₁ i₁, hz, zero_mul])
        have hev0 : (fun s ↦ M s 0 b.succ) =ᶠ[𝓝 t₁] 0 := by
          filter_upwards [(hα_ana t₁ trivial).continuousAt.eventually_ne hα_t1] with s hs
          exact (mul_eq_zero.mp (hmul0 s)).resolve_left ((map_ne_zero _).mpr hs)
        exact ((isEntrywiseAnalytic_def M).mp hM_ana 0 b.succ
          ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hev0 trivial
      obtain ⟨θ, σ₀, hθ_ana, hσ₀_ana, hθ_unit, hα_polar⟩ :=
        exists_analytic_polar_scalar hα_ana hα_ne
      let B_red : ℝ → Matrix (Fin m') (Fin n) ℂ :=
        fun t ↦ Matrix.of fun a b ↦ M t a.succ b.succ
      have hB_red_ana : IsEntrywiseAnalytic B_red :=
        (isEntrywiseAnalytic_def B_red).mpr fun a b ↦
          (isEntrywiseAnalytic_def M).mp hM_ana a.succ b.succ
      obtain ⟨W_red, V_red, σ_red, hWr_ana, hVr_ana, hσr_ana, hWr_unit, hVr_unit, hBr_eq⟩ :=
        exists_analytic_svd_aux n m' hm'n hB_red_ana
      let W : ℝ → Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℂ :=
        fun t ↦ Q t * borderUnitary (θ t) (W_red t)
      let V : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
        fun t ↦ V₂ t * borderUnitary 1 (V_red t)
      let σ : Fin (n + 1) → ℝ → ℝ := fun j t ↦ Fin.cases (σ₀ t) (fun b ↦ σ_red b t) j
      refine ⟨W, V, σ,
        isEntrywiseAnalytic_mul hQ_ana (isEntrywiseAnalytic_borderUnitary hθ_ana hWr_ana),
        isEntrywiseAnalytic_mul hV₂_ana
          (isEntrywiseAnalytic_borderUnitary (fun _ _ ↦ analyticAt_const) hVr_ana),
        fun j ↦ Fin.cases hσ₀_ana hσr_ana j,
        fun t ↦ (Matrix.unitaryGroup (Fin (m' + 1)) ℂ).mul_mem (hQ_unit t)
          (borderUnitary_mem_unitaryGroup (hθ_unit t) (hWr_unit t)),
        fun t ↦ (Matrix.unitaryGroup (Fin (n + 1)) ℂ).mul_mem (hV₂_unit t)
          (borderUnitary_mem_unitaryGroup (by simp) (hVr_unit t)),
        fun t ↦ ?_⟩
      have hQ_r : Q t * (Q t)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hQ_unit t)
      have hV₂_r : V₂ t * (V₂ t)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hV₂_unit t)
      have hM_fac : M t = borderUnitary (θ t) (W_red t) *
          tallDiagPad hmn (Matrix.diagonal (fun j ↦ (σ j t : ℂ))) *
          (borderUnitary 1 (V_red t))ᴴ :=
        borderUnitary_deflate_tallDiagPad hmn hm'n (hα_polar t) (hM_col0 t) (hM_row0 t) (hBr_eq t)
      calc B t = B t * (V₂ t * (V₂ t)ᴴ) := by rw [hV₂_r, Matrix.mul_one]
        _ = C t * (V₂ t)ᴴ := (Matrix.mul_assoc (B t) (V₂ t) (V₂ t)ᴴ).symm
        _ = (Q t * (Q t)ᴴ) * C t * (V₂ t)ᴴ := by rw [hQ_r, Matrix.one_mul]
        _ = Q t * M t * (V₂ t)ᴴ := by simp only [M, Matrix.mul_assoc]
        _ = W t * tallDiagPad hmn (Matrix.diagonal (fun j ↦ (σ j t : ℂ))) * (V t)ᴴ := by
            rw [hM_fac]; simp only [W, V, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Global real-analytic rectangular singular value decomposition**
(Bunse-Gerstner–Byers–Mehrmann–Nichols): for any `m × n` (`n ≤ m`) entrywise real-analytic matrix
path `B : ℝ → Matrix (Fin m) (Fin n) ℂ`, there exist entrywise real-analytic unitary paths `W`
(`m × m`) and `V` (`n × n`) and real-analytic signed singular-value functions `σ : Fin n → ℝ → ℝ`
on `Set.univ` factoring `B t = W t * tallDiagPad hmn (Matrix.diagonal (fun j ↦ (σ j t : ℂ))) *
(V t)ᴴ` for all `t : ℝ`. -/
theorem exists_analytic_svd {m n : ℕ} (hmn : n ≤ m)
    {B : ℝ → Matrix (Fin m) (Fin n) ℂ} (hB : IsEntrywiseAnalytic B) :
    ∃ (W : ℝ → Matrix (Fin m) (Fin m) ℂ) (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
      (σ : Fin n → ℝ → ℝ),
      IsEntrywiseAnalytic W ∧
      IsEntrywiseAnalytic V ∧
      (∀ j, AnalyticOnNhd ℝ (σ j) Set.univ) ∧
      (∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      (∀ t, V t ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      ∀ t : ℝ, B t = W t * tallDiagPad hmn (Matrix.diagonal (fun j ↦ (σ j t : ℂ))) * (V t)ᴴ :=
  exists_analytic_svd_aux n m hmn hB

/-- **Global real-analytic rectangular SVD for affine matrix pencils**: for any `m × n` (`n ≤ m`)
matrices `B` and `ΔB`, the affine pencil `t ↦ B + (t : ℂ) • ΔB` admits real-analytic unitary paths
`W` and `V` and real-analytic signed singular-value functions `σ` on `ℝ`. -/
theorem exists_analytic_svd_affine {m n : ℕ} (hmn : n ≤ m)
    (B ΔB : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (W : ℝ → Matrix (Fin m) (Fin m) ℂ) (V : ℝ → Matrix (Fin n) (Fin n) ℂ)
      (σ : Fin n → ℝ → ℝ),
      IsEntrywiseAnalytic W ∧
      IsEntrywiseAnalytic V ∧
      (∀ j, AnalyticOnNhd ℝ (σ j) Set.univ) ∧
      (∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      (∀ t, V t ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      ∀ t : ℝ,
        B + (t : ℂ) • ΔB =
          W t * tallDiagPad hmn (Matrix.diagonal (fun j ↦ (σ j t : ℂ))) * (V t)ᴴ :=
  exists_analytic_svd hmn (isEntrywiseAnalytic_affine B ΔB)

end AnalyticSVD

/-! ### 5. Real-Analytic Block SVD with Horizontal Singular Frames -/

section BlockSVD

private def tallBlockDiagFull {m k : ℕ} {r : Fin k → ℕ} (hle : ∑ j : Fin k, r j ≤ m)
    (P : ∀ j : Fin k, Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (P_null : Matrix (Fin (m - ∑ j : Fin k, r j)) (Fin (m - ∑ j : Fin k, r j)) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.reindex (tallSplitEquiv hle) (tallSplitEquiv hle)
    (Matrix.fromBlocks (blockDiagMat P) 0 0 P_null)

private lemma tallSplitEquiv_symm_castLE {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m) (a : Fin (∑ j : Fin k, r j)) :
    (tallSplitEquiv hle).symm (Fin.castLE hle a) = Sum.inl a :=
  (tallSplitEquiv hle).symm_apply_eq.mpr (tallSplitEquiv_inl hle a).symm

private lemma tallBlockDiagFull_one {m k : ℕ} {r : Fin k → ℕ} (hle : ∑ j : Fin k, r j ≤ m) :
    tallBlockDiagFull hle (fun _ ↦ 1) 1 = 1 := by
  rw [tallBlockDiagFull, blockDiagMat_one, Matrix.fromBlocks_one]
  ext a b; simp [Matrix.one_apply]

private lemma isEntrywiseAnalytic_tallBlockDiagFull {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m)
    {P : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    {P_null : ℝ → Matrix (Fin (m - ∑ j : Fin k, r j)) (Fin (m - ∑ j : Fin k, r j)) ℂ}
    (hP : ∀ j, IsEntrywiseAnalytic (P j)) (hPn : IsEntrywiseAnalytic P_null) :
    IsEntrywiseAnalytic (fun t ↦ tallBlockDiagFull hle (fun j ↦ P j t) (P_null t)) := by
  have hblk := isEntrywiseAnalytic_blockDiagMat hP
  rw [isEntrywiseAnalytic_def]
  intro a b t _
  let sa := (tallSplitEquiv hle).symm a
  let sb := (tallSplitEquiv hle).symm b
  change AnalyticAt ℝ
    (fun s ↦ Matrix.fromBlocks (blockDiagMat (fun j ↦ P j s)) 0 0 (P_null s) sa sb) t
  rcases sa with ia | ja <;> rcases sb with ib | jb
  · exact hblk.analyticAt ia ib t
  · exact analyticAt_const
  · exact analyticAt_const
  · exact hPn.analyticAt ja jb t

private lemma mem_unitaryGroup_tallBlockDiagFull {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m)
    {P : ∀ j : Fin k, Matrix (Fin (r j)) (Fin (r j)) ℂ}
    {P_null : Matrix (Fin (m - ∑ j : Fin k, r j)) (Fin (m - ∑ j : Fin k, r j)) ℂ}
    (hP : ∀ j, P j ∈ Matrix.unitaryGroup (Fin (r j)) ℂ)
    (hPn : P_null ∈ Matrix.unitaryGroup (Fin (m - ∑ j : Fin k, r j)) ℂ) :
    tallBlockDiagFull hle P P_null ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have hP_l : (blockDiagMat P)ᴴ * blockDiagMat P = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (mem_unitaryGroup_blockDiagMat hP)
  have hPn_l : P_nullᴴ * P_null = 1 := Matrix.mem_unitaryGroup_iff'.mp hPn
  have hfb : (Matrix.fromBlocks (blockDiagMat P) 0 0 P_null)ᴴ *
      Matrix.fromBlocks (blockDiagMat P) 0 0 P_null = 1 := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [hP_l, hPn_l, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.fromBlocks_one]
  change (tallBlockDiagFull hle P P_null)ᴴ * tallBlockDiagFull hle P P_null = 1
  dsimp only [tallBlockDiagFull]
  rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, hfb]
  ext a b; simp [Matrix.one_apply]

private lemma tallSlice_mul_tallBlockDiagFull {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m) (W : Matrix (Fin m) (Fin m) ℂ)
    (P : ∀ j : Fin k, Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (P_null : Matrix (Fin (m - ∑ j : Fin k, r j)) (Fin (m - ∑ j : Fin k, r j)) ℂ)
    (j : Fin k) :
    tallSlice hle (W * tallBlockDiagFull hle P P_null) j = tallSlice hle W j * P j := by
  have hsub : (W * tallBlockDiagFull hle P P_null).submatrix id (Fin.castLE hle) =
      W.submatrix id (Fin.castLE hle) * blockDiagMat P := by
    ext row a
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    have hsplit := (Equiv.sum_comp (tallSplitEquiv hle) fun col : Fin m ↦
      W row col * tallBlockDiagFull hle P P_null col (Fin.castLE hle a)).symm
    rw [hsplit, Fintype.sum_sum_type]
    have hright : ∑ c : Fin (m - ∑ j : Fin k, r j),
        W row (tallSplitEquiv hle (Sum.inr c)) *
          tallBlockDiagFull hle P P_null (tallSplitEquiv hle (Sum.inr c)) (Fin.castLE hle a) =
        0 := Finset.sum_eq_zero fun c _ ↦ by
      simp [tallBlockDiagFull, tallSplitEquiv_symm_castLE]
    rw [hright, add_zero]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp [tallBlockDiagFull, tallSplitEquiv_symm_castLE]
  rw [tallSlice_eq_colSlice_submatrix, hsub, colSlice_mul_blockDiagMat,
    ← tallSlice_eq_colSlice_submatrix]

private lemma tallNullSlice_mul_tallBlockDiagFull {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m) (W : Matrix (Fin m) (Fin m) ℂ)
    (P : ∀ j : Fin k, Matrix (Fin (r j)) (Fin (r j)) ℂ)
    (P_null : Matrix (Fin (m - ∑ j : Fin k, r j)) (Fin (m - ∑ j : Fin k, r j)) ℂ) :
    tallNullSlice hle (W * tallBlockDiagFull hle P P_null) = tallNullSlice hle W * P_null := by
  ext row c
  simp only [tallNullSlice_apply, Matrix.mul_apply]
  have hinr : (⟨(∑ i : Fin k, r i) + c.1, by omega⟩ : Fin m) = tallSplitEquiv hle (Sum.inr c) :=
    Fin.ext (tallSplitEquiv_inr hle c).symm
  rw [hinr]
  have hsplit := (Equiv.sum_comp (tallSplitEquiv hle) fun col : Fin m ↦
    W row col * tallBlockDiagFull hle P P_null col (tallSplitEquiv hle (Sum.inr c))).symm
  rw [hsplit, Fintype.sum_sum_type]
  have hleft : ∑ b : Fin (∑ j : Fin k, r j),
      W row (tallSplitEquiv hle (Sum.inl b)) *
        tallBlockDiagFull hle P P_null (tallSplitEquiv hle (Sum.inl b))
          (tallSplitEquiv hle (Sum.inr c)) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by simp [tallBlockDiagFull, tallSplitEquiv_symm_castLE]
  rw [hleft, zero_add]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hinr_d : tallSplitEquiv hle (Sum.inr d) = ⟨(∑ i : Fin k, r i) + d.1, by omega⟩ :=
    Fin.ext (tallSplitEquiv_inr hle d)
  simp only [tallBlockDiagFull, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]
  rw [hinr_d]

/-- **Horizontal gauge fixing for a real-analytic tall block SVD**: given any real-analytic unitary
block SVD `B t = W₀ t * tallBlockDiagPad hle (fun j ↦ S₀ j t) * (V₀ t)ᴴ`, there exist
real-analytic unitary paths `W` and `V` and real-analytic diagonal blocks `S_blk j` preserving
`W 0 = W₀ 0`, `V 0 = V₀ 0`, and `S_blk j 0 = S₀ j 0`, factoring `B t`, and satisfying the
horizontal frame conditions on every `tallSlice`, `tallNullSlice`, and `colSlice`. -/
theorem exists_svd_analytic_block_gauge_zero {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m)
    {B : ℝ → Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ}
    {W₀ : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V₀ : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ}
    {S₀ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ}
    (hW₀_ana : IsEntrywiseAnalytic W₀) (hV₀_ana : IsEntrywiseAnalytic V₀)
    (hS₀_ana : ∀ j, IsEntrywiseAnalytic (S₀ j))
    (hW₀_unit : ∀ t, W₀ t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV₀_unit : ∀ t, V₀ t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ)
    (hB_eq : ∀ t, B t = W₀ t * tallBlockDiagPad hle (fun j ↦ S₀ j t) * (V₀ t)ᴴ) :
    ∃ (W : ℝ → Matrix (Fin m) (Fin m) ℂ)
      (V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ)
      (S_blk : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
      IsEntrywiseAnalytic W ∧ IsEntrywiseAnalytic V ∧ (∀ j, IsEntrywiseAnalytic (S_blk j)) ∧
      W 0 = W₀ 0 ∧ V 0 = V₀ 0 ∧ (∀ j, S_blk j 0 = S₀ j 0) ∧
      (∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      (∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ) ∧
      (∀ t : ℝ, B t = W t * tallBlockDiagPad hle (fun j ↦ S_blk j t) * (V t)ᴴ) ∧
      (∀ (j : Fin k) (t : ℝ),
        (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0) ∧
      (∀ t : ℝ,
        (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0) ∧
      ∀ (j : Fin k) (t : ℝ),
        (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0 := by
  have hP_ex : ∀ j : Fin k, ∃ Pj : ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ,
      IsEntrywiseAnalytic Pj ∧ Pj 0 = 1 ∧ (∀ t, Pj t ∈ Matrix.unitaryGroup (Fin (r j)) ℂ) ∧
      ∀ t, (tallSlice hle (W₀ t) j * Pj t)ᴴ *
        matrixDeriv (fun s ↦ tallSlice hle (W₀ s) j * Pj s) t = 0 := fun j ↦
    exists_unitary_analytic_gauge_single (isEntrywiseAnalytic_tallSlice hle hW₀_ana j)
      (fun t ↦ tallSlice_orthonormalCols_of_mem_unitaryGroup hle (hW₀_unit t) j)
      (isEntrywiseAnalytic_const 0) (fun _ ↦ by simp)
  choose P hP_ana hP0 hP_unit hP_ode using hP_ex
  obtain ⟨P_null, hPn_ana, hPn0, hPn_unit, hPn_ode⟩ :=
    exists_unitary_analytic_gauge_single (isEntrywiseAnalytic_tallNullSlice hle hW₀_ana)
      (fun t ↦ tallNullSlice_orthonormalCols_of_mem_unitaryGroup hle (hW₀_unit t))
      (isEntrywiseAnalytic_const 0) (fun _ ↦ by simp)
  obtain ⟨Q, V, hQ_ana, hQ0, hQ_unit, _, hV_ana, hV0, hV_unit, hV_slice, hV_ode⟩ :=
    exists_unitary_analytic_block_gauge_assembled hV₀_ana hV₀_unit
      (Φ := fun j _ ↦ 0) (fun _ ↦ isEntrywiseAnalytic_const 0) (fun _ _ ↦ by simp)
  let W : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun t ↦ W₀ t * tallBlockDiagFull hle (fun j ↦ P j t) (P_null t)
  let S_blk : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ :=
    fun j t ↦ (P j t)ᴴ * S₀ j t * Q j t
  have hW0 : W 0 = W₀ 0 := by
    change W₀ 0 * tallBlockDiagFull hle (fun j ↦ P j 0) (P_null 0) = W₀ 0
    rw [show (fun j ↦ P j 0) = fun _ ↦ 1 from funext hP0, hPn0, tallBlockDiagFull_one,
      Matrix.mul_one]
  have hS_ana : ∀ j, IsEntrywiseAnalytic (S_blk j) := fun j ↦
    isEntrywiseAnalytic_mul
      (isEntrywiseAnalytic_mul (isEntrywiseAnalytic_conjTranspose (hP_ana j)) (hS₀_ana j))
      (hQ_ana j)
  have hW_slice : ∀ j t, tallSlice hle (W t) j = tallSlice hle (W₀ t) j * P j t :=
    fun j t ↦ tallSlice_mul_tallBlockDiagFull hle (W₀ t) (fun i ↦ P i t) (P_null t) j
  have hW_null : ∀ t, tallNullSlice hle (W t) = tallNullSlice hle (W₀ t) * P_null t :=
    fun t ↦ tallNullSlice_mul_tallBlockDiagFull hle (W₀ t) (fun i ↦ P i t) (P_null t)
  refine ⟨W, V, S_blk,
    isEntrywiseAnalytic_mul hW₀_ana (isEntrywiseAnalytic_tallBlockDiagFull hle hP_ana hPn_ana),
    hV_ana, hS_ana, hW0, hV0, fun j ↦ by simp [S_blk, hP0 j, hQ0 j],
    fun t ↦ (Matrix.unitaryGroup (Fin m) ℂ).mul_mem (hW₀_unit t)
      (mem_unitaryGroup_tallBlockDiagFull hle (fun j ↦ hP_unit j t) (hPn_unit t)),
    hV_unit, fun t ↦ ?_, fun j t ↦ ?_, fun t ↦ ?_, hV_ode⟩
  · rw [hB_eq t, mul_tallBlockDiagPad_mul_conjTranspose hle (W₀ t) (V₀ t),
      mul_tallBlockDiagPad_mul_conjTranspose hle (W t) (V t)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hPj_r : P j t * (P j t)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hP_unit j t)
    have hQj_r : Q j t * (Q j t)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hQ_unit j t)
    rw [hW_slice j t, hV_slice j t]
    dsimp only [S_blk]
    symm
    calc (tallSlice hle (W₀ t) j * P j t) * ((P j t)ᴴ * S₀ j t * Q j t) *
          (colSlice (V₀ t) j * Q j t)ᴴ
        = tallSlice hle (W₀ t) j * (P j t * (P j t)ᴴ) * S₀ j t *
            (Q j t * (Q j t)ᴴ) * (colSlice (V₀ t) j)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = tallSlice hle (W₀ t) j * S₀ j t * (colSlice (V₀ t) j)ᴴ := by
          rw [hPj_r, hQj_r, Matrix.mul_one, Matrix.mul_one]
  · rw [hW_slice j t, show (fun s ↦ tallSlice hle (W s) j) =
      fun s ↦ tallSlice hle (W₀ s) j * P j s from funext (hW_slice j)]
    exact hP_ode j t
  · rw [hW_null t, show (fun s ↦ tallNullSlice hle (W s)) =
      fun s ↦ tallNullSlice hle (W₀ s) * P_null s from funext hW_null]
    exact hPn_ode t

/-- **Real-analytic horizontal-frame block SVD of an entrywise real-analytic matrix path**: for any
`m × (∑ j, r j)` (`∑ j, r j ≤ m`) entrywise real-analytic matrix path `B`, there exist entrywise
real-analytic unitary paths `W` and `V` and entrywise real-analytic diagonal blocks `S_blk j`
factoring `B t = W t * tallBlockDiagPad hle (fun j ↦ S_blk j t) * (V t)ᴴ` with vanishing diagonal
frame derivatives on all `tallSlice`, `tallNullSlice`, and `colSlice` blocks. -/
theorem exists_svd_analytic_block_decomp_of_analytic {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m)
    {B : ℝ → Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ} (hB : IsEntrywiseAnalytic B) :
    ∃ (W : ℝ → Matrix (Fin m) (Fin m) ℂ)
      (V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ)
      (S_blk : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
      IsEntrywiseAnalytic W ∧ IsEntrywiseAnalytic V ∧ (∀ j, IsEntrywiseAnalytic (S_blk j)) ∧
      (∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      (∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ) ∧
      (∀ t : ℝ, B t = W t * tallBlockDiagPad hle (fun j ↦ S_blk j t) * (V t)ᴴ) ∧
      (∀ (j : Fin k) (t : ℝ),
        (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0) ∧
      (∀ t : ℝ,
        (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0) ∧
      ∀ (j : Fin k) (t : ℝ),
        (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0 := by
  obtain ⟨W₀, V₀, σ, hW₀_ana, hV₀_ana, hσ_ana, hW₀_unit, hV₀_unit, hB_svd⟩ :=
    exists_analytic_svd hle hB
  let S₀ : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ := fun j t ↦
    Matrix.diagonal fun c ↦ (σ ((blockEquiv r).symm ⟨j, c⟩) t : ℂ)
  have hS₀_ana : ∀ j, IsEntrywiseAnalytic (S₀ j) := fun j ↦
    isEntrywiseAnalytic_diagonal_ofReal fun c ↦ hσ_ana ((blockEquiv r).symm ⟨j, c⟩)
  have hB_blk : ∀ t, B t = W₀ t * tallBlockDiagPad hle (fun j ↦ S₀ j t) * (V₀ t)ᴴ := fun t ↦ by
    rw [hB_svd t, tallBlockDiagPad_def, blockDiagMat_diagonal r (fun i ↦ (σ i t : ℂ))]
  obtain ⟨W, V, S_blk, hW_ana, hV_ana, hS_ana, _, _, _, hW_unit, hV_unit, hB_eq,
    hW_ode, hWn_ode, hV_ode⟩ :=
    exists_svd_analytic_block_gauge_zero hle hW₀_ana hV₀_ana hS₀_ana hW₀_unit hV₀_unit hB_blk
  exact ⟨W, V, S_blk, hW_ana, hV_ana, hS_ana, hW_unit, hV_unit, hB_eq, hW_ode, hWn_ode, hV_ode⟩

/-- **Real-analytic horizontal-frame block SVD of an affine rectangular pencil**: for any matrices
`B, ΔB : Matrix (Fin m) (Fin (∑ j, r j)) ℂ` with `∑ j, r j ≤ m`, there exist entrywise
real-analytic unitary paths `W` (`m × m`) and `V` (`(∑ j, r j) × (∑ j, r j)`) and entrywise
real-analytic diagonal blocks `S_blk j` (`r j × r j`) factoring
`B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S_blk j t) * (V t)ᴴ` with
`(tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0`,
`(tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0`, and
`(colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0` for all `j` and `t`. -/
theorem exists_svd_analytic_block_decomp {m k : ℕ} {r : Fin k → ℕ}
    (hle : ∑ j : Fin k, r j ≤ m) (B ΔB : Matrix (Fin m) (Fin (∑ j : Fin k, r j)) ℂ) :
    ∃ (W : ℝ → Matrix (Fin m) (Fin m) ℂ)
      (V : ℝ → Matrix (Fin (∑ j : Fin k, r j)) (Fin (∑ j : Fin k, r j)) ℂ)
      (S_blk : ∀ j : Fin k, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
      IsEntrywiseAnalytic W ∧ IsEntrywiseAnalytic V ∧ (∀ j, IsEntrywiseAnalytic (S_blk j)) ∧
      (∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      (∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, r j)) ℂ) ∧
      (∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S_blk j t) * (V t)ᴴ) ∧
      (∀ (j : Fin k) (t : ℝ),
        (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0) ∧
      (∀ t : ℝ,
        (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0) ∧
      ∀ (j : Fin k) (t : ℝ),
        (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0 :=
  exists_svd_analytic_block_decomp_of_analytic hle (isEntrywiseAnalytic_affine B ΔB)

end BlockSVD

end Papers.arxiv_2509_10688
end
