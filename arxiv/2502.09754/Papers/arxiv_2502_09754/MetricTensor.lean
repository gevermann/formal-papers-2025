module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Buenger, Weizhang Huang, Erik Van
   Vleck, "Robust Adaptive Meshing, Mesh Density Functions, and Nonlocal Observations for
   Ensemble Based Data Assimilation", arXiv:2502.09754 (v1), https://arxiv.org/abs/2502.09754.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Metric Tensor Intersection, Look-Ahead Accumulation, and the Nagumo Traveling Wave

This module formalizes the mathematical theory of symmetric positive definite (SPD) metric
tensor intersection, temporal and ensemble look-ahead metric tensor accumulation, and the
bistable Nagumo reaction-diffusion traveling wave benchmark in Lean under standard Lean axioms.

Given two $d \times d$ real SPD matrices $A$ and $B$, simultaneous congruence diagonalization
produces a nonsingular matrix $P$ and positive scalars $b_1, \dots, b_d$ satisfying
$P A P^{\mathsf{T}} = I$ and $P B P^{\mathsf{T}} = \mathrm{diag}(b_1, \dots, b_d)$. The metric
tensor intersection
$$A \cap B = P^{-1} \mathrm{diag}(\max(1, b_1), \dots, \max(1, b_d)) P^{-\mathsf{T}}$$
is proved to be independent of the choice of simultaneous congruence diagonalizer $P$, symmetric
positive definite, idempotent, commutative, Loewner-dominating and determinant-dominating over
both $A$ and $B$, and associative on commuting diagonal families and in one spatial dimension.

Iterated left-fold metric tensor intersection defines temporal metric tensor accumulation and
both the non-flowing and flowing look-ahead ensemble metric tensors, which preserve positive
definiteness and dominate all constituent ensemble forecast and observation metric tensors in
both the Loewner partial order and determinant. Finally, the exact $\tanh$ traveling wave
solution of the cubic Nagumo bistable reaction-diffusion equation and its one-dimensional
arc-length monitor metric tensor are formalized and verified.

## Main declarations

* `Papers.arxiv_2502_09754.IsSimultaneousDiag`,
  `Papers.arxiv_2502_09754.exists_isSimultaneousDiag`, and
  `Papers.arxiv_2502_09754.simultaneousDiag_max_one_unique`: simultaneous congruence
  diagonalization, existence for SPD pairs, and frame/basis invariance.
* `Papers.arxiv_2502_09754.metricIntersect` and
  `Papers.arxiv_2502_09754.metricIntersect_eq_of_isSimultaneousDiag`: SPD metric tensor
  intersection $A \cap B$, positive definiteness, symmetry, idempotence, commutativity, Loewner
  and determinant dominance, Loewner absorption, diagonal evaluation, and a $2 \times 2$
  non-commuting SPD benchmark (`Papers.arxiv_2502_09754.metricIntersect_benchmarkSPD`).
* `Papers.arxiv_2502_09754.det_le_det_of_posSemidef_sub`: general determinant monotonicity
  $\det A \le \det C$ under Loewner dominance $(C - A).\mathrm{PosSemidef}$ for SPD $A$.
* `Papers.arxiv_2502_09754.accumMetricTensor`,
  `Papers.arxiv_2502_09754.lahMetricTensorNonFlow`, and
  `Papers.arxiv_2502_09754.lahMetricTensorFlow`: recursive temporal accumulation and look-ahead
  ensemble metric tensors, with Loewner/determinant dominance, 1D static-observation equivalence,
  and identity-observation reduction.
* `Papers.arxiv_2502_09754.nagumoReaction`,
  `Papers.arxiv_2502_09754.nagumoWaveProfile`,
  `Papers.arxiv_2502_09754.nagumoTravelingWave`,
  `Papers.arxiv_2502_09754.nagumoParamOfSpeed`,
  `Papers.arxiv_2502_09754.nagumoTravelingWave_pde`, and
  `Papers.arxiv_2502_09754.arcLengthMonitor1D`: the cubic Nagumo reaction-diffusion PDE, its
  smooth monotone $\tanh$ traveling wave solution, and its 1D arc-length monitor metric tensor.

## Source correspondence

* `main.tex` (`arXiv:2502.09754v1`), Section 2.2
  (`\label{eq:intersection}`, lines 336–345): SPD metric tensor intersection via simultaneous
  congruence diagonalization.
* `main.tex` (`arXiv:2502.09754v1`), Section 3, Section 3.1, and Section 3.2
  (`\label{LAHMesh2}`, lines 431–490):
  ensemble/temporal metric tensor accumulation and non-flowing vs. flowing look-ahead metric
  tensors.
* `main.tex` (`arXiv:2502.09754v1`), Section 3.3
  (`\label{RDE}`, lines 499–552): Nagumo bistable reaction-diffusion equation,
  exact traveling wave profile and speed relation, arc-length monitor metric tensor, and unit
  observation tensor specialization.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2502_09754

/-! ### Simultaneous Congruence Diagonalization and Metric Tensor Intersection -/

/-- Simultaneous congruence diagonalization of two $d \times d$ real matrices $A$ and $B$ by an
invertible matrix $P$ with diagonal spectrum $b : \mathrm{Fin}\,d \to \mathbb{R}$, meaning
$P$ is a unit in the matrix ring, $P A P^{\mathsf{T}} = I$, and
$P B P^{\mathsf{T}} = \mathrm{diag}(b)$. -/
def IsSimultaneousDiag {d : ℕ} (A B P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) : Prop :=
  IsUnit P ∧ P * A * Pᵀ = 1 ∧ P * B * Pᵀ = Matrix.diagonal b

theorem isSimultaneousDiag_def {d : ℕ} (A B P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) :
    IsSimultaneousDiag A B P b =
      (IsUnit P ∧ P * A * Pᵀ = 1 ∧ P * B * Pᵀ = Matrix.diagonal b) :=
  rfl

@[simp, grind =]
theorem isSimultaneousDiag_iff {d : ℕ} {A B P : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ} :
    IsSimultaneousDiag A B P b ↔
      IsUnit P ∧ P * A * Pᵀ = 1 ∧ P * B * Pᵀ = Matrix.diagonal b :=
  Iff.rfl

/-- Recovering a matrix from a congruence product $P M P^{\mathsf{T}}$ when $P$ is a unit. -/
private theorem eq_inv_congr_of_isUnit {d : ℕ} {M P C : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsUnit P) (hPM : P * M * Pᵀ = C) :
    M = P⁻¹ * C * (P⁻¹)ᵀ := by
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  have hdetT : IsUnit Pᵀ.det := by simpa [Matrix.det_transpose] using hdet
  have h1 : P⁻¹ * (P * M * Pᵀ) = M * Pᵀ := by
    rw [Matrix.mul_assoc P M Pᵀ, Matrix.nonsing_inv_mul_cancel_left P (M * Pᵀ) hdet]
  calc
    M = (M * Pᵀ) * (Pᵀ)⁻¹ := (Matrix.mul_nonsing_inv_cancel_right Pᵀ M hdetT).symm
    _ = P⁻¹ * C * (P⁻¹)ᵀ := by rw [← h1, hPM, P.transpose_nonsing_inv]

/-- Under `IsSimultaneousDiag A B P b`, $A$ is recovered as $P^{-1} (P^{-1})^{\mathsf{T}}$. -/
theorem IsSimultaneousDiag.eq_inv_mul_inv_transpose {d : ℕ}
    {A B P : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ}
    (h : IsSimultaneousDiag A B P b) :
    A = P⁻¹ * (P⁻¹)ᵀ := by
  simpa using eq_inv_congr_of_isUnit h.1 h.2.1

/-- Under `IsSimultaneousDiag A B P b`, $B$ is recovered as
$P^{-1} \mathrm{diag}(b) (P^{-1})^{\mathsf{T}}$. -/
theorem IsSimultaneousDiag.eq_inv_mul_diagonal_mul_inv_transpose {d : ℕ}
    {A B P : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ}
    (h : IsSimultaneousDiag A B P b) :
    B = P⁻¹ * Matrix.diagonal b * (P⁻¹)ᵀ :=
  eq_inv_congr_of_isUnit h.1 h.2.2

/-- Any two real symmetric positive definite $d \times d$ matrices admit a simultaneous
congruence diagonalization with strictly positive generalized eigenvalues. -/
theorem exists_isSimultaneousDiag {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ),
      IsSimultaneousDiag A B P b ∧ ∀ i, 0 < b i := by
  let hAh : A.IsHermitian := hA.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let a : Fin d → ℝ := hAh.eigenvalues
  have ha : ∀ i, 0 < a i := fun i ↦ hA.eigenvalues_pos i
  have hU_orth : U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
    have h1 := Unitary.coe_mul_star_self hAh.eigenvectorUnitary
    have h2 := Unitary.coe_star_mul_self hAh.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using And.intro h1 h2
  have hA_spec : A = U * Matrix.diagonal a * Uᵀ := by
    have hs := hAh.spectral_theorem
    simpa [U, a, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hs
  let s : Fin d → ℝ := fun i ↦ (Real.sqrt (a i))⁻¹
  have hs_ne : ∀ i, s i ≠ 0 := fun i ↦ inv_ne_zero (Real.sqrt_ne_zero'.mpr (ha i))
  have hs_unit : IsUnit (Matrix.diagonal s) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ Ne.isUnit (hs_ne i))
  have hUT_unit : IsUnit Uᵀ := IsUnit.of_mul_eq_one U hU_orth.2
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal s * Uᵀ
  have hS_unit : IsUnit S := hs_unit.mul hUT_unit
  have hSA : S * A * Sᵀ = 1 := by
    calc
      S * A * Sᵀ
        = Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal s := by
          simp [S, hA_spec, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal s * Matrix.diagonal a * Matrix.diagonal s := by
          simp only [hU_orth.2, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            let r : ℝ := Real.sqrt (a i)
            have hsqrt : r * r = a i := Real.mul_self_sqrt (ha i).le
            have hnz : r ≠ 0 := Real.sqrt_ne_zero'.mpr (ha i)
            have hsq : s i * a i * s i = 1 := by
              change r⁻¹ * a i * r⁻¹ = 1
              calc
                r⁻¹ * a i * r⁻¹ = (r⁻¹ * r) * (r * r⁻¹) := by rw [← hsqrt]; ring
                _ = 1 := by rw [inv_mul_cancel₀ hnz, mul_inv_cancel₀ hnz, mul_one]
            simp [hsq]
          · simp [hij]
  let C : Matrix (Fin d) (Fin d) ℝ := S * B * Sᵀ
  have hC_pos : C.PosDef := by
    have hiff := Matrix.IsUnit.posDef_star_right_conjugate_iff (x := B) hS_unit
    simpa [C, Matrix.star_eq_conjTranspose] using hiff.mpr hB
  let hCh : C.IsHermitian := hC_pos.isHermitian
  let V : Matrix (Fin d) (Fin d) ℝ := (hCh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let b : Fin d → ℝ := hCh.eigenvalues
  have hb : ∀ i, 0 < b i := fun i ↦ hC_pos.eigenvalues_pos i
  have hV_orth : V * Vᵀ = 1 ∧ Vᵀ * V = 1 := by
    have h1 := Unitary.coe_mul_star_self hCh.eigenvectorUnitary
    have h2 := Unitary.coe_star_mul_self hCh.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose] using And.intro h1 h2
  have hVC : Vᵀ * C * V = Matrix.diagonal b := by
    have hs := hCh.conjStarAlgAut_star_eigenvectorUnitary
    simpa [V, b, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hs
  have hVT_unit : IsUnit Vᵀ := IsUnit.of_mul_eq_one V hV_orth.2
  refine ⟨Vᵀ * S, b, ⟨hVT_unit.mul hS_unit, ?_, ?_⟩, hb⟩
  · calc
      (Vᵀ * S) * A * (Vᵀ * S)ᵀ = Vᵀ * (S * A * Sᵀ) * V := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hSA, Matrix.mul_one, hV_orth.2]
  · calc
      (Vᵀ * S) * B * (Vᵀ * S)ᵀ = Vᵀ * C * V := by
        simp [C, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal b := hVC

/-- Orthogonal intertwining of diagonal matrices commutes with any scalar function applied to
the diagonal entries. -/
private theorem orthogonal_intertwine_diagonal_map {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {b₁ b₂ : Fin d → ℝ} (f : ℝ → ℝ)
    (hQ : Q * Qᵀ = 1) (hb : Q * Matrix.diagonal b₁ * Qᵀ = Matrix.diagonal b₂) :
    Q * Matrix.diagonal (fun i ↦ f (b₁ i)) * Qᵀ = Matrix.diagonal (fun i ↦ f (b₂ i)) := by
  have hQ_inv : Q⁻¹ = Qᵀ := Matrix.inv_eq_right_inv hQ
  have hQTQ : Qᵀ * Q = 1 := by
    have hdet : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp (IsUnit.of_mul_eq_one Qᵀ hQ)
    simpa [hQ_inv] using Matrix.nonsing_inv_mul Q hdet
  have hinter : Q * Matrix.diagonal b₁ = Matrix.diagonal b₂ * Q := by
    calc
      Q * Matrix.diagonal b₁ = (Q * Matrix.diagonal b₁ * Qᵀ) * Q := by
        simp [Matrix.mul_assoc, hQTQ]
      _ = Matrix.diagonal b₂ * Q := by rw [hb]
  have hf_inter :
      Q * Matrix.diagonal (fun j ↦ f (b₁ j)) = Matrix.diagonal (fun i ↦ f (b₂ i)) * Q := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hq : Q i j = 0
    · simp [hq]
    · have hij : Q i j * b₁ j = b₂ i * Q i j := by
        have h := congr_fun (congr_fun hinter i) j
        rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      have hbij : b₁ j = b₂ i := mul_left_cancel₀ hq (hij.trans (mul_comm (b₂ i) (Q i j)))
      rw [hbij, mul_comm]
  calc
    Q * Matrix.diagonal (fun j ↦ f (b₁ j)) * Qᵀ
      = Matrix.diagonal (fun i ↦ f (b₂ i)) * (Q * Qᵀ) := by rw [hf_inter, Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ f (b₂ i)) := by rw [hQ, Matrix.mul_one]

/-- Frame/basis invariance of simultaneous congruence spectral calculus: for any scalar function
$f : \mathbb{R} \to \mathbb{R}$, the matrix $P^{-1} \mathrm{diag}(f \circ b) (P^{-1})^{\mathsf{T}}$
is independent of the choice of simultaneous congruence diagonalizer $(P, b)$ of $(A, B)$. -/
theorem simultaneousDiag_map_unique {d : ℕ}
    {A B P₁ P₂ : Matrix (Fin d) (Fin d) ℝ} {b₁ b₂ : Fin d → ℝ} (f : ℝ → ℝ)
    (h₁ : IsSimultaneousDiag A B P₁ b₁) (h₂ : IsSimultaneousDiag A B P₂ b₂) :
    P₁⁻¹ * Matrix.diagonal (fun i ↦ f (b₁ i)) * (P₁⁻¹)ᵀ =
      P₂⁻¹ * Matrix.diagonal (fun i ↦ f (b₂ i)) * (P₂⁻¹)ᵀ := by
  have hA₁ := h₁.eq_inv_mul_inv_transpose
  have hB₁ := h₁.eq_inv_mul_diagonal_mul_inv_transpose
  rcases h₁ with ⟨_, -, -⟩
  rcases h₂ with ⟨hP₂, hPA₂, hPB₂⟩
  have hdet₂ : IsUnit P₂.det := P₂.isUnit_iff_isUnit_det.mp hP₂
  let Q : Matrix (Fin d) (Fin d) ℝ := P₂ * P₁⁻¹
  have hQ_orth : Q * Qᵀ = 1 := by
    calc
      Q * Qᵀ = P₂ * (P₁⁻¹ * (P₁⁻¹)ᵀ) * P₂ᵀ := by simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P₂ * A * P₂ᵀ := by rw [← hA₁]
      _ = 1 := hPA₂
  have hQ_diag : Q * Matrix.diagonal b₁ * Qᵀ = Matrix.diagonal b₂ := by
    calc
      Q * Matrix.diagonal b₁ * Qᵀ = P₂ * (P₁⁻¹ * Matrix.diagonal b₁ * (P₁⁻¹)ᵀ) * P₂ᵀ := by
        simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P₂ * B * P₂ᵀ := by rw [← hB₁]
      _ = Matrix.diagonal b₂ := hPB₂
  have hQ_map := orthogonal_intertwine_diagonal_map f hQ_orth hQ_diag
  have hP₁_eq : P₁⁻¹ = P₂⁻¹ * Q := (Matrix.nonsing_inv_mul_cancel_left P₂ P₁⁻¹ hdet₂).symm
  calc
    P₁⁻¹ * Matrix.diagonal (fun i ↦ f (b₁ i)) * (P₁⁻¹)ᵀ
      = P₂⁻¹ * (Q * Matrix.diagonal (fun i ↦ f (b₁ i)) * Qᵀ) * (P₂⁻¹)ᵀ := by
        rw [hP₁_eq]
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = P₂⁻¹ * Matrix.diagonal (fun i ↦ f (b₂ i)) * (P₂⁻¹)ᵀ := by rw [hQ_map]

/-- Frame/basis invariance of the metric tensor intersection formula: any two simultaneous
congruence diagonalizations $(P_1, b_1)$ and $(P_2, b_2)$ of $(A, B)$ yield the exact same
matrix $P^{-1} \mathrm{diag}(\max(1, b_i)) (P^{-1})^{\mathsf{T}}$. -/
theorem simultaneousDiag_max_one_unique {d : ℕ}
    {A B P₁ P₂ : Matrix (Fin d) (Fin d) ℝ} {b₁ b₂ : Fin d → ℝ}
    (h₁ : IsSimultaneousDiag A B P₁ b₁) (h₂ : IsSimultaneousDiag A B P₂ b₂) :
    P₁⁻¹ * Matrix.diagonal (fun i ↦ max 1 (b₁ i)) * (P₁⁻¹)ᵀ =
      P₂⁻¹ * Matrix.diagonal (fun i ↦ max 1 (b₂ i)) * (P₂⁻¹)ᵀ :=
  simultaneousDiag_map_unique (fun x ↦ max 1 x) h₁ h₂

/-- Metric tensor intersection $A \cap B$ of two $d \times d$ real symmetric positive definite
matrices $A$ and $B$, defined via simultaneous congruence diagonalization by
$P^{-1} \mathrm{diag}(\max(1, b_1), \dots, \max(1, b_d)) (P^{-1})^{\mathsf{T}}$ when $A$ and $B$
are positive definite (and defaulting to $A$ outside the SPD cone). -/
noncomputable def metricIntersect {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  @dite _ (A.PosDef ∧ B.PosDef) (Classical.propDecidable _)
    (fun h ↦
      let P := (exists_isSimultaneousDiag h.1 h.2).choose
      let b := (exists_isSimultaneousDiag h.1 h.2).choose_spec.choose
      P⁻¹ * Matrix.diagonal (fun i ↦ max 1 (b i)) * (P⁻¹)ᵀ)
    (fun _ ↦ A)

theorem metricIntersect_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    metricIntersect A B =
      @dite _ (A.PosDef ∧ B.PosDef) (Classical.propDecidable _)
        (fun h ↦
          let P := (exists_isSimultaneousDiag h.1 h.2).choose
          let b := (exists_isSimultaneousDiag h.1 h.2).choose_spec.choose
          P⁻¹ * Matrix.diagonal (fun i ↦ max 1 (b i)) * (P⁻¹)ᵀ)
        (fun _ ↦ A) :=
  rfl

/-- Canonical characterization of `metricIntersect A B`: for any simultaneous congruence
diagonalization `IsSimultaneousDiag A B P b` of SPD matrices $A$ and $B$,
`metricIntersect A B = P⁻¹ * Matrix.diagonal (fun i ↦ max 1 (b i)) * (P⁻¹)ᵀ`. -/
theorem metricIntersect_eq_of_isSimultaneousDiag {d : ℕ}
    {A B P : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hP : IsSimultaneousDiag A B P b) :
    metricIntersect A B = P⁻¹ * Matrix.diagonal (fun i ↦ max 1 (b i)) * (P⁻¹)ᵀ := by
  rw [metricIntersect_def, dite_eq_left_of_eq_true (eq_true ⟨hA, hB⟩)]
  exact simultaneousDiag_max_one_unique
    (exists_isSimultaneousDiag hA hB).choose_spec.choose_spec.1 hP

/-! ### Algebraic and Loewner-Order Properties of `metricIntersect` -/

/-- The metric tensor intersection of two SPD matrices is symmetric positive definite. -/
theorem posDef_metricIntersect {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (metricIntersect A B).PosDef := by
  obtain ⟨P, b, hP, -⟩ := exists_isSimultaneousDiag hA hB
  rw [metricIntersect_eq_of_isSimultaneousDiag hA hB hP]
  have hP_inv_unit : IsUnit P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hP.1
  have hdiag : (Matrix.diagonal (fun i ↦ max 1 (b i))).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 (b i))
  have hiff := Matrix.IsUnit.posDef_star_right_conjugate_iff
    (x := Matrix.diagonal (fun i ↦ max 1 (b i))) hP_inv_unit
  simpa [Matrix.star_eq_conjTranspose] using hiff.mpr hdiag

/-- The metric tensor intersection of two SPD matrices is symmetric. -/
theorem isSymm_metricIntersect {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (metricIntersect A B).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDef_metricIntersect hA hB).isHermitian

/-- Metric tensor intersection is idempotent on SPD matrices: $A \cap A = A$. -/
@[simp]
theorem metricIntersect_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    metricIntersect A A = A := by
  obtain ⟨P, _, hP, -⟩ := exists_isSimultaneousDiag hA hA
  have hdiag : IsSimultaneousDiag A A P (fun _ ↦ 1) :=
    ⟨hP.1, hP.2.1, hP.2.1.trans Matrix.diagonal_one.symm⟩
  rw [metricIntersect_eq_of_isSimultaneousDiag hA hA hdiag]
  simpa using hdiag.eq_inv_mul_inv_transpose.symm

/-- Metric tensor intersection is commutative on SPD matrices: $A \cap B = B \cap A$. -/
theorem metricIntersect_comm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    metricIntersect A B = metricIntersect B A := by
  obtain ⟨P, b, hP, hb⟩ := exists_isSimultaneousDiag hA hB
  let s : Fin d → ℝ := fun i ↦ (Real.sqrt (b i))⁻¹
  let r : Fin d → ℝ := fun i ↦ Real.sqrt (b i)
  have hsr : ∀ i, s i * r i = 1 := fun i ↦ inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hb i))
  have hrs : ∀ i, r i * s i = 1 := fun i ↦ mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hb i))
  have hs_unit : IsUnit (Matrix.diagonal s) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
      Ne.isUnit (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hb i))))
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal s * P
  have hQ_diag : IsSimultaneousDiag B A Q (fun i ↦ (b i)⁻¹) := by
    refine ⟨hs_unit.mul hP.1, ?_, ?_⟩
    · calc
        Q * B * Qᵀ = Matrix.diagonal s * (P * B * Pᵀ) * Matrix.diagonal s := by
          simp [Q, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = Matrix.diagonal s * Matrix.diagonal b * Matrix.diagonal s := by rw [hP.2.2]
        _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            have hsqrt : r i * r i = b i := Real.mul_self_sqrt (hb i).le
            have hsq : s i * b i * s i = 1 := by
              calc
                s i * b i * s i = (s i * r i) * (r i * s i) := by rw [← hsqrt]; ring
                _ = 1 := by rw [hsr i, hrs i, mul_one]
            simp [hsq]
          · simp [hij]
    · calc
        Q * A * Qᵀ = Matrix.diagonal s * (P * A * Pᵀ) * Matrix.diagonal s := by
          simp [Q, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = Matrix.diagonal s * Matrix.diagonal s := by rw [hP.2.1, Matrix.mul_one]
        _ = Matrix.diagonal (fun i ↦ (b i)⁻¹) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i; dsimp [s]
          rw [← mul_inv, Real.mul_self_sqrt (hb i).le]
  have hQ_inv : Q⁻¹ = P⁻¹ * Matrix.diagonal r := by
    apply Matrix.inv_eq_right_inv
    have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.1
    calc
      Q * (P⁻¹ * Matrix.diagonal r)
        = Matrix.diagonal s * (P * P⁻¹) * Matrix.diagonal r := by simp [Q, Matrix.mul_assoc]
      _ = Matrix.diagonal s * Matrix.diagonal r := by
          rw [Matrix.mul_nonsing_inv P hdet, Matrix.mul_one]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [hsr i]
          · simp [hij]
  rw [metricIntersect_eq_of_isSimultaneousDiag hA hB hP,
    metricIntersect_eq_of_isSimultaneousDiag hB hA hQ_diag, hQ_inv]
  have hdiag_eq :
      Matrix.diagonal (fun i ↦ max 1 (b i)) =
        Matrix.diagonal r * Matrix.diagonal (fun i ↦ max 1 (b i)⁻¹) * Matrix.diagonal r := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    have hbi : 0 < b i := hb i
    symm
    calc
      r i * max 1 (b i)⁻¹ * r i = (r i * r i) * max 1 (b i)⁻¹ := by ring
      _ = b i * max 1 (b i)⁻¹ := by rw [Real.mul_self_sqrt hbi.le]
      _ = max (b i * 1) (b i * (b i)⁻¹) := mul_max_of_nonneg 1 (b i)⁻¹ hbi.le
      _ = max 1 (b i) := by rw [mul_one, mul_inv_cancel₀ hbi.ne', max_comm]
  rw [hdiag_eq]
  simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- `metricIntersect A B` dominates $A$ in the Loewner positive semidefinite order. -/
theorem posSemidef_metricIntersect_sub_left {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (metricIntersect A B - A).PosSemidef := by
  obtain ⟨P, b, hP, -⟩ := exists_isSimultaneousDiag hA hB
  have hsub :
      metricIntersect A B - A =
        P⁻¹ * Matrix.diagonal (fun i ↦ max 1 (b i) - 1) * (P⁻¹)ᵀ := by
    rw [metricIntersect_eq_of_isSimultaneousDiag hA hB hP, hP.eq_inv_mul_inv_transpose]
    have hdiff :
        Matrix.diagonal (fun i ↦ max 1 (b i)) - (1 : Matrix (Fin d) (Fin d) ℝ) =
          Matrix.diagonal (fun i ↦ max 1 (b i) - 1) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc
      P⁻¹ * Matrix.diagonal (fun i ↦ max 1 (b i)) * (P⁻¹)ᵀ - P⁻¹ * (P⁻¹)ᵀ
        = P⁻¹ * (Matrix.diagonal (fun i ↦ max 1 (b i)) - 1) * (P⁻¹)ᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = P⁻¹ * Matrix.diagonal (fun i ↦ max 1 (b i) - 1) * (P⁻¹)ᵀ := by rw [hdiff]
  rw [hsub]
  have hP_inv_unit : IsUnit P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hP.1
  have hdiag : (Matrix.diagonal (fun i ↦ max 1 (b i) - 1)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (le_max_left 1 (b i))
  have hiff := Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (x := Matrix.diagonal (fun i ↦ max 1 (b i) - 1)) hP_inv_unit
  simpa [Matrix.star_eq_conjTranspose] using hiff.mpr hdiag

/-- `metricIntersect A B` dominates $B$ in the Loewner positive semidefinite order. -/
theorem posSemidef_metricIntersect_sub_right {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (metricIntersect A B - B).PosSemidef := by
  rw [metricIntersect_comm hA hB]
  exact posSemidef_metricIntersect_sub_left hB hA

/-- Helper: under `IsSimultaneousDiag A C P c`, $(C - A)$ positive semidefinite implies
$1 \le c_i$ for all $i$. -/
private theorem one_le_of_isSimultaneousDiag_posSemidef_sub {d : ℕ}
    {A C P : Matrix (Fin d) (Fin d) ℝ} {c : Fin d → ℝ}
    (hP : IsSimultaneousDiag A C P c) (hCA : (C - A).PosSemidef) (i : Fin d) :
    1 ≤ c i := by
  have hP_sub : P * (C - A) * Pᵀ = Matrix.diagonal (fun j ↦ c j - 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hP.2.2, hP.2.1]
    ext r s; by_cases hrs : r = s <;> simp [hrs]
  have hdiag_psd : (Matrix.diagonal (fun j ↦ c j - 1)).PosSemidef := by
    rw [← hP_sub]
    have hiff := Matrix.IsUnit.posSemidef_star_right_conjugate_iff (x := C - A) hP.1
    simpa [Matrix.star_eq_conjTranspose] using hiff.mpr hCA
  exact sub_nonneg.mp (Matrix.posSemidef_diagonal_iff.mp hdiag_psd i)

/-- General Loewner-order determinant monotonicity: if $A$ is SPD and $C - A$ is positive
semidefinite, then $C$ is SPD and $\det A \le \det C$. -/
theorem det_le_det_of_posSemidef_sub {d : ℕ} {A C : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hCA : (C - A).PosSemidef) :
    A.det ≤ C.det := by
  have hC : C.PosDef := add_sub_cancel A C ▸ hA.add_posSemidef hCA
  obtain ⟨P, c, hP, -⟩ := exists_isSimultaneousDiag hA hC
  have hprod : (1 : ℝ) ≤ ∏ i : Fin d, c i :=
    Finset.one_le_prod₀ fun i _ ↦ one_le_of_isSimultaneousDiag_posSemidef_sub hP hCA i
  have hAdet : A.det = (P⁻¹).det * (P⁻¹).det := by
    rw [hP.eq_inv_mul_inv_transpose, Matrix.det_mul, Matrix.det_transpose]
  have hCdet : C.det = ((P⁻¹).det * (P⁻¹).det) * ∏ i : Fin d, c i := by
    rw [hP.eq_inv_mul_diagonal_mul_inv_transpose, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_transpose]
    ring
  rw [hAdet, hCdet]
  exact le_mul_of_one_le_right (mul_self_nonneg (P⁻¹).det) hprod

/-- Determinant dominance of `metricIntersect A B` over its left argument $A$. -/
theorem det_le_det_metricIntersect_left {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    A.det ≤ (metricIntersect A B).det :=
  det_le_det_of_posSemidef_sub hA (posSemidef_metricIntersect_sub_left hA hB)

/-- Determinant dominance of `metricIntersect A B` over its right argument $B$. -/
theorem det_le_det_metricIntersect_right {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    B.det ≤ (metricIntersect A B).det :=
  det_le_det_of_posSemidef_sub hB (posSemidef_metricIntersect_sub_right hA hB)

/-- Loewner absorption on the right: if $A$ is SPD and $B - A$ is positive semidefinite, then
$A \cap B = B$. -/
theorem metricIntersect_eq_right_of_posSemidef_sub {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    metricIntersect A B = B := by
  have hB : B.PosDef := add_sub_cancel A B ▸ hA.add_posSemidef hBA
  obtain ⟨P, b, hP, -⟩ := exists_isSimultaneousDiag hA hB
  rw [metricIntersect_eq_of_isSimultaneousDiag hA hB hP]
  have hmax : (fun i ↦ max 1 (b i)) = b := funext fun i ↦
    max_eq_right (one_le_of_isSimultaneousDiag_posSemidef_sub hP hBA i)
  rw [hmax]
  exact hP.eq_inv_mul_diagonal_mul_inv_transpose.symm

/-- Loewner absorption on the left: if $B$ is SPD and $A - B$ is positive semidefinite, then
$A \cap B = A$. -/
theorem metricIntersect_eq_left_of_posSemidef_sub {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) (hAB : (A - B).PosSemidef) :
    metricIntersect A B = A := by
  have hA : A.PosDef := add_sub_cancel B A ▸ hB.add_posSemidef hAB
  rw [metricIntersect_comm hA hB]
  exact metricIntersect_eq_right_of_posSemidef_sub hB hAB

/-- Intersecting any metric tensor $A \succeq I$ with the identity matrix $I$ returns $A$. -/
theorem metricIntersect_one_right {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA1 : (A - 1).PosSemidef) :
    metricIntersect A 1 = A :=
  metricIntersect_eq_left_of_posSemidef_sub Matrix.PosDef.one hA1

/-- Intersecting the identity matrix $I$ on the left with any metric tensor $A \succeq I$
returns $A$. -/
theorem metricIntersect_one_left {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA1 : (A - 1).PosSemidef) :
    metricIntersect 1 A = A :=
  metricIntersect_eq_right_of_posSemidef_sub Matrix.PosDef.one hA1

/-- Metric tensor intersection of two positive definite diagonal matrices is the entrywise
maximum of their diagonal entries. -/
theorem metricIntersect_diagonal {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    metricIntersect (Matrix.diagonal a) (Matrix.diagonal b) =
      Matrix.diagonal (fun i ↦ max (a i) (b i)) := by
  have hA : (Matrix.diagonal a).PosDef := Matrix.PosDef.diagonal ha
  have hB : (Matrix.diagonal b).PosDef := Matrix.PosDef.diagonal hb
  let s : Fin d → ℝ := fun i ↦ (Real.sqrt (a i))⁻¹
  let r : Fin d → ℝ := fun i ↦ Real.sqrt (a i)
  have hsr : ∀ i, s i * r i = 1 := fun i ↦ inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (ha i))
  have hrs : ∀ i, r i * s i = 1 := fun i ↦ mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (ha i))
  have hs_unit : IsUnit (Matrix.diagonal s) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
      Ne.isUnit (inv_ne_zero (Real.sqrt_ne_zero'.mpr (ha i))))
  have hdiag :
      IsSimultaneousDiag (Matrix.diagonal a) (Matrix.diagonal b)
        (Matrix.diagonal s) (fun i ↦ b i / a i) := by
    refine ⟨hs_unit, ?_, ?_⟩
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hsqrt : r i * r i = a i := Real.mul_self_sqrt (ha i).le
        have hsq : s i * a i * s i = 1 := by
          calc
            s i * a i * s i = (s i * r i) * (r i * s i) := by rw [← hsqrt]; ring
            _ = 1 := by rw [hsr i, hrs i, mul_one]
        simp [hsq]
      · simp [hij]
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      have hsqrt : s i * s i = (a i)⁻¹ := by
        dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (ha i).le]
      calc
        s i * b i * s i = b i * (s i * s i) := by ring
        _ = b i / a i := by rw [hsqrt, div_eq_mul_inv]
  have hinv : (Matrix.diagonal s)⁻¹ = Matrix.diagonal r := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hsr i]
    · simp [hij]
  rw [metricIntersect_eq_of_isSimultaneousDiag hA hB hdiag, hinv, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  have hai : 0 < a i := ha i
  calc
    r i * max 1 (b i / a i) * r i = (r i * r i) * max 1 (b i / a i) := by ring
    _ = a i * max 1 (b i / a i) := by rw [Real.mul_self_sqrt hai.le]
    _ = max (a i * 1) (a i * (b i / a i)) := mul_max_of_nonneg 1 (b i / a i) hai.le
    _ = max (a i) (b i) := by rw [mul_one, mul_div_cancel₀ (b i) hai.ne']

/-- Associativity of `metricIntersect` on positive definite diagonal matrices. -/
theorem metricIntersect_diagonal_assoc {d : ℕ} {a b c : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) :
    metricIntersect (metricIntersect (Matrix.diagonal a) (Matrix.diagonal b))
        (Matrix.diagonal c) =
      metricIntersect (Matrix.diagonal a)
        (metricIntersect (Matrix.diagonal b) (Matrix.diagonal c)) := by
  have hab : ∀ i, 0 < max (a i) (b i) := fun i ↦ lt_of_lt_of_le (ha i) (le_max_left _ _)
  have hbc : ∀ i, 0 < max (b i) (c i) := fun i ↦ lt_of_lt_of_le (hb i) (le_max_left _ _)
  rw [metricIntersect_diagonal ha hb, metricIntersect_diagonal hab hc,
    metricIntersect_diagonal hb hc, metricIntersect_diagonal ha hbc]
  congr 1; ext i
  exact max_assoc (a i) (b i) (c i)

/-- Every $1 \times 1$ matrix is equal to the diagonal matrix of its $(0, 0)$ entry. -/
private theorem matrix_fin_one_eq_diagonal (A : Matrix (Fin 1) (Fin 1) ℝ) :
    A = Matrix.diagonal (fun _ ↦ A 0 0) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.diagonal_apply_eq]

/-- Positive definiteness of a $1 \times 1$ real matrix is equivalent to positivity of its
$(0, 0)$ entry. -/
theorem posDef_fin_one_iff {A : Matrix (Fin 1) (Fin 1) ℝ} :
    A.PosDef ↔ 0 < A 0 0 := by
  conv_lhs => rw [matrix_fin_one_eq_diagonal A]
  simp [Matrix.posDef_diagonal_iff]

/-- Evaluation of `metricIntersect` on $1 \times 1$ SPD matrices as the scalar maximum. -/
@[simp]
theorem metricIntersect_fin_one_apply {A B : Matrix (Fin 1) (Fin 1) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (i j : Fin 1) :
    metricIntersect A B i j = max (A 0 0) (B 0 0) := by
  have ha : ∀ _ : Fin 1, 0 < A 0 0 := fun _ ↦ posDef_fin_one_iff.mp hA
  have hb : ∀ _ : Fin 1, 0 < B 0 0 := fun _ ↦ posDef_fin_one_iff.mp hB
  conv_lhs => rw [matrix_fin_one_eq_diagonal A, matrix_fin_one_eq_diagonal B]
  rw [metricIntersect_diagonal ha hb, Subsingleton.elim i 0, Subsingleton.elim j 0,
    Matrix.diagonal_apply_eq]

/-- Associativity of `metricIntersect` on $1 \times 1$ SPD matrices (1D spatial meshes). -/
theorem metricIntersect_fin_one_assoc {A B C : Matrix (Fin 1) (Fin 1) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    metricIntersect (metricIntersect A B) C =
      metricIntersect A (metricIntersect B C) := by
  have ha : ∀ _ : Fin 1, 0 < A 0 0 := fun _ ↦ posDef_fin_one_iff.mp hA
  have hb : ∀ _ : Fin 1, 0 < B 0 0 := fun _ ↦ posDef_fin_one_iff.mp hB
  have hc : ∀ _ : Fin 1, 0 < C 0 0 := fun _ ↦ posDef_fin_one_iff.mp hC
  rw [matrix_fin_one_eq_diagonal A, matrix_fin_one_eq_diagonal B, matrix_fin_one_eq_diagonal C]
  exact metricIntersect_diagonal_assoc ha hb hc

/-! ### Non-Commuting $2 \times 2$ SPD Metric Tensor Intersection Benchmark -/

/-- First $2 \times 2$ SPD benchmark matrix $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$. -/
def benchmarkSPDLeft : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 1]]

/-- Second $2 \times 2$ SPD benchmark matrix
$\begin{pmatrix} 9/2 & 4 \\ 4 & 4 \end{pmatrix}$, which does not commute with
`benchmarkSPDLeft` and is Loewner-incomparable to `benchmarkSPDLeft`. -/
noncomputable def benchmarkSPDRight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(9 : ℝ) / 2, 4], ![4, 4]]

/-- Exact $2 \times 2$ metric tensor intersection
$\begin{pmatrix} 5 & 4 \\ 4 & 4 \end{pmatrix}$ of `benchmarkSPDLeft` and
`benchmarkSPDRight`. -/
def benchmarkSPDExpected : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![5, 4], ![4, 4]]

/-- Non-commutativity and closed-form evaluation of `metricIntersect` on the non-diagonal
$2 \times 2$ SPD pair `(benchmarkSPDLeft, benchmarkSPDRight)`. -/
theorem metricIntersect_benchmarkSPD :
    benchmarkSPDLeft.PosDef ∧
      benchmarkSPDRight.PosDef ∧
      benchmarkSPDLeft * benchmarkSPDRight ≠ benchmarkSPDRight * benchmarkSPDLeft ∧
      metricIntersect benchmarkSPDLeft benchmarkSPDRight = benchmarkSPDExpected := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  have hP_mul : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_unit : IsUnit P := IsUnit.of_mul_eq_one Pinv hP_mul
  have hP_inv : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hP_mul
  have hPinv_unit : IsUnit Pinv := hP_inv ▸ Matrix.isUnit_nonsing_inv_iff.mpr hP_unit
  have hA_eq : benchmarkSPDLeft = Pinv * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Pinvᵀ := by
    ext i j
    (fin_cases i <;> fin_cases j <;>
      simp [benchmarkSPDLeft, Pinv, Matrix.mul_apply, Fin.sum_univ_two]); norm_num
  have hB_eq :
      benchmarkSPDRight = Pinv * Matrix.diagonal ![(1 : ℝ) / 2, 4] * Pinvᵀ := by
    ext i j
    (fin_cases i <;> fin_cases j <;>
      (rw [eq_comm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal];
        simp [benchmarkSPDRight, Pinv])); norm_num
  have hA_pos : benchmarkSPDLeft.PosDef := by
    rw [hA_eq]
    have hiff := Matrix.IsUnit.posDef_star_right_conjugate_iff
      (x := (1 : Matrix (Fin 2) (Fin 2) ℝ)) hPinv_unit
    simpa [Matrix.star_eq_conjTranspose] using hiff.mpr Matrix.PosDef.one
  have hB_pos : benchmarkSPDRight.PosDef := by
    rw [hB_eq]
    have hdiag : (Matrix.diagonal ![(1 : ℝ) / 2, 4]).PosDef :=
      Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hiff := Matrix.IsUnit.posDef_star_right_conjugate_iff
      (x := Matrix.diagonal ![(1 : ℝ) / 2, 4]) hPinv_unit
    simpa [Matrix.star_eq_conjTranspose] using hiff.mpr hdiag
  have hnoncomm :
      benchmarkSPDLeft * benchmarkSPDRight ≠ benchmarkSPDRight * benchmarkSPDLeft := by
    intro hcomm
    have h01 := congr_fun (congr_fun hcomm 0) 1
    simp [benchmarkSPDLeft, benchmarkSPDRight, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hsim : IsSimultaneousDiag benchmarkSPDLeft benchmarkSPDRight P ![(1 : ℝ) / 2, 4] := by
    refine ⟨hP_unit, ?_, ?_⟩
    · calc
        P * benchmarkSPDLeft * Pᵀ = P * (Pinv * 1 * Pinvᵀ) * Pᵀ := by rw [hA_eq]
        _ = (P * Pinv) * (P * Pinv)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hP_mul, Matrix.transpose_one, Matrix.mul_one]
    · calc
        P * benchmarkSPDRight * Pᵀ
          = P * (Pinv * Matrix.diagonal ![(1 : ℝ) / 2, 4] * Pinvᵀ) * Pᵀ := by rw [hB_eq]
        _ = (P * Pinv) * Matrix.diagonal ![(1 : ℝ) / 2, 4] * (P * Pinv)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal ![(1 : ℝ) / 2, 4] := by
          rw [hP_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨hA_pos, hB_pos, hnoncomm, ?_⟩
  rw [metricIntersect_eq_of_isSimultaneousDiag hA_pos hB_pos hsim, hP_inv]
  ext i j
  (fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal];
      simp [benchmarkSPDExpected, Pinv])); norm_num

/-! ### Temporal Accumulation and Look-Ahead Ensemble Metric Tensors -/

/-- Recursive left-fold accumulation of a finite nonempty sequence of $d \times d$ metric tensors
$M_0, M_1, \dots, M_n$, realizing $\mathbb{M}[t_0, t_0] = \mathbb{M}(t_0)$ and
$\mathbb{M}[t_0, t_{j+1}] = \mathbb{M}[t_0, t_j] \cap \mathbb{M}(t_{j+1})$. -/
noncomputable def accumMetricTensor {d : ℕ} :
    ∀ {n : ℕ}, (Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ
  | 0, M => M 0
  | _ + 1, M =>
      metricIntersect (accumMetricTensor (fun k ↦ M k.castSucc)) (M (Fin.last _))

@[simp, grind =]
theorem accumMetricTensor_zero {d : ℕ} (M : Fin 1 → Matrix (Fin d) (Fin d) ℝ) :
    accumMetricTensor M = M 0 :=
  rfl

@[simp, grind =]
theorem accumMetricTensor_succ {d n : ℕ} (M : Fin (n + 2) → Matrix (Fin d) (Fin d) ℝ) :
    accumMetricTensor M =
      metricIntersect (accumMetricTensor (fun k ↦ M k.castSucc)) (M (Fin.last (n + 1))) :=
  rfl

/-- Equivalence of `accumMetricTensor` with `Fin.foldl` starting at `M 0`. -/
theorem accumMetricTensor_eq_foldl {d n : ℕ} (M : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ) :
    accumMetricTensor M =
      Fin.foldl n (fun acc k ↦ metricIntersect acc (M k.succ)) (M 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [accumMetricTensor_succ, Fin.foldl_succ_last, ih (fun k ↦ M k.castSucc)]
    have hstep :
        (fun acc (k : Fin m) ↦ metricIntersect acc (M k.castSucc.succ)) =
          fun acc (k : Fin m) ↦ metricIntersect acc (M k.succ.castSucc) := by
      funext acc k; rw [Fin.succ_castSucc]
    rw [hstep, Fin.succ_last, Fin.castSucc_zero]

/-- Positive definiteness is preserved by `accumMetricTensor`. -/
theorem posDef_accumMetricTensor {d n : ℕ} {M : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ k, (M k).PosDef) :
    (accumMetricTensor M).PosDef := by
  induction n with
  | zero => exact hM 0
  | succ m ih =>
    rw [accumMetricTensor_succ]
    exact posDef_metricIntersect (ih fun k ↦ hM k.castSucc) (hM (Fin.last (m + 1)))

/-- Symmetry is preserved by `accumMetricTensor`. -/
theorem isSymm_accumMetricTensor {d n : ℕ} {M : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ k, (M k).PosDef) :
    (accumMetricTensor M).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDef_accumMetricTensor hM).isHermitian

/-- Transitivity of Loewner positive semidefinite dominance on square real matrices. -/
private theorem posSemidef_sub_trans {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ}
    (hCB : (C - B).PosSemidef) (hBA : (B - A).PosSemidef) :
    (C - A).PosSemidef :=
  sub_add_sub_cancel C B A ▸ hCB.add hBA

/-- `accumMetricTensor M` dominates every constituent tensor `M k` in the Loewner partial
order. -/
theorem posSemidef_accumMetricTensor_sub {d n : ℕ}
    {M : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ k, (M k).PosDef) (k : Fin (n + 1)) :
    (accumMetricTensor M - M k).PosSemidef := by
  induction n with
  | zero =>
    rw [Fin.eq_zero k, accumMetricTensor_zero, sub_self]
    exact Matrix.PosSemidef.zero
  | succ m ih =>
    rw [accumMetricTensor_succ]
    have hacc : (accumMetricTensor (fun j ↦ M j.castSucc)).PosDef :=
      posDef_accumMetricTensor fun j ↦ hM j.castSucc
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · exact posSemidef_metricIntersect_sub_right hacc (hM (Fin.last (m + 1)))
    · exact posSemidef_sub_trans
        (posSemidef_metricIntersect_sub_left hacc (hM (Fin.last (m + 1))))
        (ih (fun r ↦ hM r.castSucc) j)

/-- Determinant monotonicity of `accumMetricTensor`: $\det(M_k) \le \det(\mathrm{accum}(M))$
for every index $k$. -/
theorem det_le_det_accumMetricTensor {d n : ℕ}
    {M : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ k, (M k).PosDef) (k : Fin (n + 1)) :
    (M k).det ≤ (accumMetricTensor M).det :=
  det_le_det_of_posSemidef_sub (hM k) (posSemidef_accumMetricTensor_sub hM k)

/-- Non-flowing look-ahead ensemble metric tensor
$$\mathbb{M}_{\mathrm{LAH}} =
  \bigcap_{i=1}^{N_{se}} \left[\mathbb{M}^{(i)}[t, t + \Delta t] \cap
    \mathbb{M}^{\mathrm{obs}}(t + \Delta t)\right],$$
intersecting each small-ensemble member's accumulated forecast metric tensor with the
next-analysis observation metric tensor before intersecting across the small ensemble. -/
noncomputable def lahMetricTensorNonFlow {d N_se J : ℕ}
    (M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ)
    (M_obs_final : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  accumMetricTensor fun i ↦ metricIntersect (accumMetricTensor (M_ens i)) M_obs_final

theorem lahMetricTensorNonFlow_def {d N_se J : ℕ}
    (M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ)
    (M_obs_final : Matrix (Fin d) (Fin d) ℝ) :
    lahMetricTensorNonFlow M_ens M_obs_final =
      accumMetricTensor fun i ↦ metricIntersect (accumMetricTensor (M_ens i)) M_obs_final :=
  rfl

/-- Flowing look-ahead ensemble metric tensor
$$\mathbb{M}_{\mathrm{LAH}} =
  \bigcap_{i=1}^{N_{se}} \left[\bigcap_{j=0}^{J}
    \left(\mathbb{M}^{(i)}[t_0, t_j] \cap \mathbb{M}^{\mathrm{obs}}(t_j)\right)\right],$$
incorporating time-dependent observation metric tensors across all intermediate pre-forecast
times $t_0, \dots, t_J$. -/
noncomputable def lahMetricTensorFlow {d N_se J : ℕ}
    (M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ)
    (M_obs : Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  accumMetricTensor fun i ↦
    accumMetricTensor fun j ↦
      metricIntersect
        (accumMetricTensor fun k : Fin (j.val + 1) ↦
          M_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩)
        (M_obs j)

theorem lahMetricTensorFlow_def {d N_se J : ℕ}
    (M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ)
    (M_obs : Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ) :
    lahMetricTensorFlow M_ens M_obs =
      accumMetricTensor fun i ↦
        accumMetricTensor fun j ↦
          metricIntersect
            (accumMetricTensor fun k : Fin (j.val + 1) ↦
              M_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩)
            (M_obs j) :=
  rfl

/-- Positive definiteness of the non-flowing look-ahead ensemble metric tensor. -/
theorem posDef_lahMetricTensorNonFlow {d N_se J : ℕ}
    {M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    {M_obs_final : Matrix (Fin d) (Fin d) ℝ}
    (h_ens : ∀ i j, (M_ens i j).PosDef) (h_obs : M_obs_final.PosDef) :
    (lahMetricTensorNonFlow M_ens M_obs_final).PosDef :=
  posDef_accumMetricTensor fun i ↦
    posDef_metricIntersect (posDef_accumMetricTensor (h_ens i)) h_obs

/-- Loewner dominance of `lahMetricTensorNonFlow` over every ensemble forecast tensor
`M_ens i j`. -/
theorem posSemidef_lahMetricTensorNonFlow_sub_ens {d N_se J : ℕ}
    {M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    {M_obs_final : Matrix (Fin d) (Fin d) ℝ}
    (h_ens : ∀ i j, (M_ens i j).PosDef) (h_obs : M_obs_final.PosDef)
    (i : Fin (N_se + 1)) (j : Fin (J + 1)) :
    (lahMetricTensorNonFlow M_ens M_obs_final - M_ens i j).PosSemidef := by
  have h_step : ∀ r, (metricIntersect (accumMetricTensor (M_ens r)) M_obs_final).PosDef :=
    fun r ↦ posDef_metricIntersect (posDef_accumMetricTensor (h_ens r)) h_obs
  exact posSemidef_sub_trans
    (posSemidef_accumMetricTensor_sub h_step i)
    (posSemidef_sub_trans
      (posSemidef_metricIntersect_sub_left (posDef_accumMetricTensor (h_ens i)) h_obs)
      (posSemidef_accumMetricTensor_sub (h_ens i) j))

/-- Loewner dominance of `lahMetricTensorNonFlow` over the observation metric tensor
`M_obs_final`. -/
theorem posSemidef_lahMetricTensorNonFlow_sub_obs {d N_se J : ℕ}
    {M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    {M_obs_final : Matrix (Fin d) (Fin d) ℝ}
    (h_ens : ∀ i j, (M_ens i j).PosDef) (h_obs : M_obs_final.PosDef) :
    (lahMetricTensorNonFlow M_ens M_obs_final - M_obs_final).PosSemidef := by
  have h_step : ∀ r, (metricIntersect (accumMetricTensor (M_ens r)) M_obs_final).PosDef :=
    fun r ↦ posDef_metricIntersect (posDef_accumMetricTensor (h_ens r)) h_obs
  exact posSemidef_sub_trans
    (posSemidef_accumMetricTensor_sub h_step 0)
    (posSemidef_metricIntersect_sub_right (posDef_accumMetricTensor (h_ens 0)) h_obs)

/-- Determinant dominance of `lahMetricTensorNonFlow` over every ensemble forecast tensor
and the final observation tensor. -/
theorem det_le_det_lahMetricTensorNonFlow {d N_se J : ℕ}
    {M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    {M_obs_final : Matrix (Fin d) (Fin d) ℝ}
    (h_ens : ∀ i j, (M_ens i j).PosDef) (h_obs : M_obs_final.PosDef)
    (i : Fin (N_se + 1)) (j : Fin (J + 1)) :
    (M_ens i j).det ≤ (lahMetricTensorNonFlow M_ens M_obs_final).det ∧
      M_obs_final.det ≤ (lahMetricTensorNonFlow M_ens M_obs_final).det :=
  ⟨det_le_det_of_posSemidef_sub (h_ens i j)
      (posSemidef_lahMetricTensorNonFlow_sub_ens h_ens h_obs i j),
    det_le_det_of_posSemidef_sub h_obs
      (posSemidef_lahMetricTensorNonFlow_sub_obs h_ens h_obs)⟩

/-- Positive definiteness of the flowing look-ahead ensemble metric tensor. -/
theorem posDef_lahMetricTensorFlow {d N_se J : ℕ}
    {M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    {M_obs : Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    (h_ens : ∀ i j, (M_ens i j).PosDef) (h_obs : ∀ j, (M_obs j).PosDef) :
    (lahMetricTensorFlow M_ens M_obs).PosDef :=
  posDef_accumMetricTensor fun i ↦
    posDef_accumMetricTensor fun j ↦
      posDef_metricIntersect
        (posDef_accumMetricTensor fun k ↦
          h_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩)
        (h_obs j)

/-- Loewner dominance of `lahMetricTensorFlow` over every ensemble forecast tensor `M_ens i j`. -/
theorem posSemidef_lahMetricTensorFlow_sub_ens {d N_se J : ℕ}
    {M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    {M_obs : Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    (h_ens : ∀ i j, (M_ens i j).PosDef) (h_obs : ∀ j, (M_obs j).PosDef)
    (i : Fin (N_se + 1)) (j : Fin (J + 1)) :
    (lahMetricTensorFlow M_ens M_obs - M_ens i j).PosSemidef := by
  let pref (r : Fin (N_se + 1)) (s : Fin (J + 1)) : Matrix (Fin d) (Fin d) ℝ :=
    accumMetricTensor fun k : Fin (s.val + 1) ↦
      M_ens r ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt s.isLt)⟩
  have h_pref : ∀ r s, (pref r s).PosDef := fun r s ↦
    posDef_accumMetricTensor fun k ↦
      h_ens r ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt s.isLt)⟩
  have h_inner : ∀ r s, (metricIntersect (pref r s) (M_obs s)).PosDef := fun r s ↦
    posDef_metricIntersect (h_pref r s) (h_obs s)
  have h_outer : ∀ r, (accumMetricTensor fun s ↦ metricIntersect (pref r s) (M_obs s)).PosDef :=
    fun r ↦ posDef_accumMetricTensor (h_inner r)
  have h4 : (pref i j - M_ens i j).PosSemidef := by
    simpa [pref] using posSemidef_accumMetricTensor_sub
      (M := fun k : Fin (j.val + 1) ↦
        M_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩)
      (fun k ↦ h_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩)
      (Fin.last j.val)
  exact posSemidef_sub_trans (posSemidef_accumMetricTensor_sub h_outer i)
    (posSemidef_sub_trans (posSemidef_accumMetricTensor_sub (h_inner i) j)
      (posSemidef_sub_trans (posSemidef_metricIntersect_sub_left (h_pref i j) (h_obs j)) h4))

/-- Loewner dominance of `lahMetricTensorFlow` over every intermediate observation tensor
`M_obs j`. -/
theorem posSemidef_lahMetricTensorFlow_sub_obs {d N_se J : ℕ}
    {M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    {M_obs : Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    (h_ens : ∀ i j, (M_ens i j).PosDef) (h_obs : ∀ j, (M_obs j).PosDef)
    (j : Fin (J + 1)) :
    (lahMetricTensorFlow M_ens M_obs - M_obs j).PosSemidef := by
  let pref (r : Fin (N_se + 1)) (s : Fin (J + 1)) : Matrix (Fin d) (Fin d) ℝ :=
    accumMetricTensor fun k : Fin (s.val + 1) ↦
      M_ens r ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt s.isLt)⟩
  have h_pref : ∀ r s, (pref r s).PosDef := fun r s ↦
    posDef_accumMetricTensor fun k ↦
      h_ens r ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt s.isLt)⟩
  have h_inner : ∀ r s, (metricIntersect (pref r s) (M_obs s)).PosDef := fun r s ↦
    posDef_metricIntersect (h_pref r s) (h_obs s)
  have h_outer : ∀ r, (accumMetricTensor fun s ↦ metricIntersect (pref r s) (M_obs s)).PosDef :=
    fun r ↦ posDef_accumMetricTensor (h_inner r)
  exact posSemidef_sub_trans
    (posSemidef_accumMetricTensor_sub h_outer 0)
    (posSemidef_sub_trans
      (posSemidef_accumMetricTensor_sub (h_inner 0) j)
      (posSemidef_metricIntersect_sub_right (h_pref 0 j) (h_obs j)))

/-- Determinant dominance of `lahMetricTensorFlow` over every ensemble forecast tensor
and every observation tensor. -/
theorem det_le_det_lahMetricTensorFlow {d N_se J : ℕ}
    {M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    {M_obs : Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    (h_ens : ∀ i j, (M_ens i j).PosDef) (h_obs : ∀ j, (M_obs j).PosDef)
    (i : Fin (N_se + 1)) (j : Fin (J + 1)) :
    (M_ens i j).det ≤ (lahMetricTensorFlow M_ens M_obs).det ∧
      (M_obs j).det ≤ (lahMetricTensorFlow M_ens M_obs).det :=
  ⟨det_le_det_of_posSemidef_sub (h_ens i j)
      (posSemidef_lahMetricTensorFlow_sub_ens h_ens h_obs i j),
    det_le_det_of_posSemidef_sub (h_obs j)
      (posSemidef_lahMetricTensorFlow_sub_obs h_ens h_obs j)⟩

/-- Scalar supremum formula for `accumMetricTensor` on $1 \times 1$ SPD matrices. -/
private theorem accumMetricTensor_fin_one_apply {n : ℕ}
    {F : Fin (n + 1) → Matrix (Fin 1) (Fin 1) ℝ}
    (hF : ∀ k, (F k).PosDef) (a b : Fin 1) :
    accumMetricTensor F a b =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ F k 0 0) := by
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [accumMetricTensor_succ]
    have hacc : (accumMetricTensor (fun k ↦ F k.castSucc)).PosDef :=
      posDef_accumMetricTensor fun k ↦ hF k.castSucc
    rw [metricIntersect_fin_one_apply hacc (hF (Fin.last (m + 1))) 0 0,
      ih (fun k ↦ hF k.castSucc)]
    apply le_antisymm
    · refine max_le ?_ (Finset.le_sup' (fun k ↦ F k 0 0) (Finset.mem_univ (Fin.last (m + 1))))
      refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      exact Finset.le_sup' (fun r ↦ F r 0 0) (Finset.mem_univ k.castSucc)
    · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · exact le_max_right _ _
      · exact le_trans
          (Finset.le_sup' (fun r : Fin (m + 1) ↦ F r.castSucc 0 0) (Finset.mem_univ j))
          (le_max_left _ _)

/-- In one spatial dimension ($d = 1$), when the observation metric tensor is static
($M_{\mathrm{obs}}(t_j) = M_{\mathrm{obs,const}}$ for all $j$), the flowing and non-flowing
look-ahead ensemble metric tensors coincide identically. -/
theorem lahMetricTensorFlow_eq_nonFlow_of_const_obs_fin_one {N_se J : ℕ}
    {M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {M_obs_const : Matrix (Fin 1) (Fin 1) ℝ}
    (h_ens : ∀ i j, (M_ens i j).PosDef) (h_obs : M_obs_const.PosDef) :
    lahMetricTensorFlow M_ens (fun _ ↦ M_obs_const) =
      lahMetricTensorNonFlow M_ens M_obs_const := by
  let pref (i : Fin (N_se + 1)) (j : Fin (J + 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
    accumMetricTensor fun k : Fin (j.val + 1) ↦
      M_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩
  have h_pref : ∀ i j, (pref i j).PosDef := fun i j ↦
    posDef_accumMetricTensor fun k ↦
      h_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩
  have h_pref_apply : ∀ i (j : Fin (J + 1)),
      pref i j 0 0 =
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (j.val + 1) ↦
          M_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩ 0 0) :=
    fun i j ↦ accumMetricTensor_fin_one_apply
      (fun k : Fin (j.val + 1) ↦
        h_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩) 0 0
  have h_inner : ∀ i j, (metricIntersect (pref i j) M_obs_const).PosDef := fun i j ↦
    posDef_metricIntersect (h_pref i j) h_obs
  have h_flow_i :
      ∀ i, (accumMetricTensor fun j ↦ metricIntersect (pref i j) M_obs_const).PosDef :=
    fun i ↦ posDef_accumMetricTensor (h_inner i)
  have h_nonflow_i :
      ∀ i, (metricIntersect (accumMetricTensor (M_ens i)) M_obs_const).PosDef :=
    fun i ↦ posDef_metricIntersect (posDef_accumMetricTensor (h_ens i)) h_obs
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0,
    lahMetricTensorFlow_def, lahMetricTensorNonFlow_def,
    accumMetricTensor_fin_one_apply h_flow_i 0 0,
    accumMetricTensor_fin_one_apply h_nonflow_i 0 0]
  congr 1; ext i
  rw [accumMetricTensor_fin_one_apply (h_inner i) 0 0,
    metricIntersect_fin_one_apply (posDef_accumMetricTensor (h_ens i)) h_obs 0 0,
    accumMetricTensor_fin_one_apply (h_ens i) 0 0]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    rw [metricIntersect_fin_one_apply (h_pref i j) h_obs 0 0, h_pref_apply i j]
    refine max_le (le_trans ?_ (le_max_left _ _)) (le_max_right _ _)
    refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    exact Finset.le_sup' (fun s : Fin (J + 1) ↦ M_ens i s 0 0)
      (Finset.mem_univ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩)
  · refine max_le ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hmem :
          M_ens i j 0 0 ≤
            Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (j.val + 1) ↦
              M_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩ 0 0) := by
        let g : Fin (j.val + 1) → ℝ := fun k ↦
          M_ens i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt j.isLt)⟩ 0 0
        have hj_eq : M_ens i j 0 0 = g (Fin.last j.val) := rfl
        rw [hj_eq]
        exact Finset.le_sup' g (Finset.mem_univ (Fin.last j.val))
      have hstep : M_ens i j 0 0 ≤ metricIntersect (pref i j) M_obs_const 0 0 := by
        rw [metricIntersect_fin_one_apply (h_pref i j) h_obs 0 0, h_pref_apply i j]
        exact le_trans hmem (le_max_left _ _)
      exact le_trans hstep
        (Finset.le_sup' (fun s : Fin (J + 1) ↦ metricIntersect (pref i s) M_obs_const 0 0)
          (Finset.mem_univ j))
    · refine le_trans ?_
        (Finset.le_sup' (fun s : Fin (J + 1) ↦ metricIntersect (pref i s) M_obs_const 0 0)
          (Finset.mem_univ 0))
      rw [metricIntersect_fin_one_apply (h_pref i 0) h_obs 0 0]
      exact le_max_right _ _

/-- When the observation metric tensor is the identity matrix $I$ and every ensemble forecast
metric tensor satisfies $M^{(i)}(t_j) \succeq I$ (as for arc-length monitor tensors),
`lahMetricTensorNonFlow M_ens 1` reduces directly to the double accumulation across time and
ensemble members. -/
theorem lahMetricTensorNonFlow_one_of_posSemidef_sub_one {d N_se J : ℕ}
    {M_ens : Fin (N_se + 1) → Fin (J + 1) → Matrix (Fin d) (Fin d) ℝ}
    (h_ge_one : ∀ i j, (M_ens i j - 1).PosSemidef) :
    lahMetricTensorNonFlow M_ens 1 =
      accumMetricTensor fun i ↦ accumMetricTensor (M_ens i) := by
  have h_ens : ∀ i j, (M_ens i j).PosDef := fun i j ↦
    add_sub_cancel 1 (M_ens i j) ▸ Matrix.PosDef.one.add_posSemidef (h_ge_one i j)
  rw [lahMetricTensorNonFlow_def]
  congr 1; ext i : 1
  exact metricIntersect_one_right
    (posSemidef_sub_trans (posSemidef_accumMetricTensor_sub (h_ens i) 0) (h_ge_one i 0))

/-! ### Bistable Nagumo Reaction-Diffusion Traveling Wave and Arc-Length Monitor -/

/-- Cubic bistable Nagumo reaction nonlinearity $f(u; a) = u (u - 1) (u - a)$. -/
def nagumoReaction (a u : ℝ) : ℝ :=
  u * (u - 1) * (u - a)

theorem nagumoReaction_def (a u : ℝ) :
    nagumoReaction a u = u * (u - 1) * (u - a) :=
  rfl

/-- Exact Nagumo traveling wave profile
$$\phi_\varepsilon(z) =
  \frac{1}{2}\left(1 + \tanh\!\left(\frac{z}{2\sqrt{2}\,\varepsilon}\right)\right).$$ -/
noncomputable def nagumoWaveProfile (ε z : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.tanh (z / (2 * Real.sqrt 2 * ε)))

theorem nagumoWaveProfile_def (ε z : ℝ) :
    nagumoWaveProfile ε z = (1 / 2) * (1 + Real.tanh (z / (2 * Real.sqrt 2 * ε))) :=
  rfl

/-- Exact Nagumo traveling wave solution $u(x, t) = \phi_\varepsilon(x - c t)$. -/
noncomputable def nagumoTravelingWave (ε c x t : ℝ) : ℝ :=
  nagumoWaveProfile ε (x - c * t)

theorem nagumoTravelingWave_def (ε c x t : ℝ) :
    nagumoTravelingWave ε c x t = nagumoWaveProfile ε (x - c * t) :=
  rfl

/-- Bistable threshold parameter $a = \frac{1}{2} + \frac{c}{\varepsilon \sqrt{2}}$ associated
with wave speed $c$ and diffusion scale $\varepsilon$. -/
noncomputable def nagumoParamOfSpeed (ε c : ℝ) : ℝ :=
  1 / 2 + c / (ε * Real.sqrt 2)

theorem nagumoParamOfSpeed_def (ε c : ℝ) :
    nagumoParamOfSpeed ε c = 1 / 2 + c / (ε * Real.sqrt 2) :=
  rfl

/-- One-dimensional arc-length monitor metric tensor $M(x) = \bigl(1 + (u'(x))^2\bigr)$ viewed as
a $1 \times 1$ real matrix. -/
noncomputable def arcLengthMonitor1D (u : ℝ → ℝ) (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 + (deriv u x) ^ 2

theorem arcLengthMonitor1D_def (u : ℝ → ℝ) (x : ℝ) :
    arcLengthMonitor1D u x = Matrix.of fun _ _ ↦ 1 + (deriv u x) ^ 2 :=
  rfl

@[simp, grind =]
theorem arcLengthMonitor1D_apply (u : ℝ → ℝ) (x : ℝ) (i j : Fin 1) :
    arcLengthMonitor1D u x i j = 1 + (deriv u x) ^ 2 :=
  rfl

/-- Smoothness of `Real.tanh` on $\mathbb{R}$. -/
private theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  have hfun : Real.tanh = fun w ↦ Real.sinh w / Real.cosh w :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun w ↦ (Real.cosh_pos w).ne'

/-- Derivative formula $\frac{d}{dw}\tanh(w) = 1 - \tanh(w)^2$. -/
private theorem hasDerivAt_tanh (w : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh w ^ 2) w := by
  have h : HasDerivAt (fun y ↦ Real.sinh y / Real.cosh y)
      ((Real.cosh w * Real.cosh w - Real.sinh w * Real.sinh w) / Real.cosh w ^ 2) w :=
    (Real.hasDerivAt_sinh w).div (Real.hasDerivAt_cosh w) (Real.cosh_pos w).ne'
  have hfun : (fun y ↦ Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y ↦ (Real.tanh_eq_sinh_div_cosh y).symm
  rw [hfun] at h
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 (Real.cosh_pos w).ne')]
  congr 1
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]

/-- Asymptotic limit $\lim_{w \to +\infty} \tanh(w) = 1$. -/
private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hcongr :
      (fun w : ℝ ↦ (1 - Real.exp (-w) * Real.exp (-w)) /
        (1 + Real.exp (-w) * Real.exp (-w))) = Real.tanh := by
    ext w
    rw [Real.tanh_eq]
    have hexp : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
    rw [Real.exp_neg]
    field_simp [hexp]
  rw [← hcongr]
  have h0 : Tendsto (fun w : ℝ ↦ Real.exp (-w)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hprod : Tendsto (fun w : ℝ ↦ Real.exp (-w) * Real.exp (-w)) atTop (𝓝 0) := by
    simpa using h0.mul h0
  have hnum : Tendsto (fun w : ℝ ↦ 1 - Real.exp (-w) * Real.exp (-w)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hprod
  have hden : Tendsto (fun w : ℝ ↦ 1 + Real.exp (-w) * Real.exp (-w)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hprod
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv

/-- Asymptotic limit $\lim_{w \to -\infty} \tanh(w) = -1$. -/
private theorem tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have hcomp : (fun w : ℝ ↦ -Real.tanh (-w)) = Real.tanh := by
    ext w; simp [Real.tanh_neg]
  rw [← hcomp]
  exact (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg

/-- The Nagumo traveling wave profile $\phi_\varepsilon$ is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem contDiff_nagumoWaveProfile (ε : ℝ) :
    ContDiff ℝ ⊤ (nagumoWaveProfile ε) := by
  unfold nagumoWaveProfile
  have hlin : ContDiff ℝ ⊤ (fun z : ℝ ↦ z / (2 * Real.sqrt 2 * ε)) :=
    contDiff_id.div_const (2 * Real.sqrt 2 * ε)
  exact contDiff_const.mul (contDiff_const.add (contDiff_tanh.comp hlin))

/-- The Nagumo traveling wave $u(x, t) = \phi_\varepsilon(x - c t)$ is jointly $C^\infty$ smooth on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_nagumoTravelingWave (ε c : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ nagumoTravelingWave ε c p.1 p.2) := by
  have harg : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1 - c * p.2) :=
    contDiff_fst.sub (contDiff_const.mul contDiff_snd)
  exact (contDiff_nagumoWaveProfile ε).comp harg

/-- The Nagumo wave profile strictly takes values in the open unit interval $(0, 1)$. -/
theorem nagumoWaveProfile_mem_Ioo (ε z : ℝ) :
    0 < nagumoWaveProfile ε z ∧ nagumoWaveProfile ε z < 1 := by
  rw [nagumoWaveProfile_def]
  have h1 := Real.neg_one_lt_tanh (z / (2 * Real.sqrt 2 * ε))
  have h2 := Real.tanh_lt_one (z / (2 * Real.sqrt 2 * ε))
  constructor <;> linarith

/-- Exact first-order logistic ODE satisfied by the Nagumo wave profile: for $\varepsilon \ne 0$,
$$\phi_\varepsilon'(z) =
  \frac{\phi_\varepsilon(z)\,(1 - \phi_\varepsilon(z))}{\sqrt{2}\,\varepsilon}.$$ -/
theorem hasDerivAt_nagumoWaveProfile {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    HasDerivAt (nagumoWaveProfile ε)
      (nagumoWaveProfile ε z * (1 - nagumoWaveProfile ε z) / (Real.sqrt 2 * ε)) z := by
  let κ : ℝ := 2 * Real.sqrt 2 * ε
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hinner : HasDerivAt (fun y : ℝ ↦ y / κ) (1 * κ⁻¹) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const κ⁻¹
  have htanh : HasDerivAt (fun y ↦ Real.tanh (y / κ))
      ((1 - Real.tanh (z / κ) ^ 2) * (1 * κ⁻¹)) z :=
    HasDerivAt.comp z (h₂ := Real.tanh) (h := fun y : ℝ ↦ y / κ)
      (hasDerivAt_tanh (z / κ)) hinner
  have hprof : HasDerivAt (nagumoWaveProfile ε)
      ((1 / 2 : ℝ) * ((1 - Real.tanh (z / κ) ^ 2) * (1 * κ⁻¹))) z := by
    unfold nagumoWaveProfile
    exact (htanh.const_add (1 : ℝ)).const_mul (1 / 2 : ℝ)
  convert hprof using 1
  rw [nagumoWaveProfile_def]
  dsimp [κ]
  field_simp [hsqrt2, hε]
  ring

/-- Pointwise derivative formula for `nagumoWaveProfile`:
$\phi_\varepsilon'(z) = \phi_\varepsilon(z)(1 - \phi_\varepsilon(z)) / (\sqrt{2}\,\varepsilon)$. -/
theorem deriv_nagumoWaveProfile {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    deriv (nagumoWaveProfile ε) z =
      nagumoWaveProfile ε z * (1 - nagumoWaveProfile ε z) / (Real.sqrt 2 * ε) :=
  (hasDerivAt_nagumoWaveProfile hε z).deriv

/-- For $\varepsilon > 0$, the Nagumo traveling wave profile $\phi_\varepsilon$ is strictly
increasing on $\mathbb{R}$. -/
theorem strictMono_nagumoWaveProfile {ε : ℝ} (hε : 0 < ε) :
    StrictMono (nagumoWaveProfile ε) := by
  refine strictMono_of_deriv_pos fun z ↦ ?_
  rw [deriv_nagumoWaveProfile hε.ne' z]
  obtain ⟨h0, h1⟩ := nagumoWaveProfile_mem_Ioo ε z
  exact div_pos (mul_pos h0 (sub_pos.mpr h1))
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hε)

/-- Left asymptotic boundary limit $\lim_{z \to -\infty} \phi_\varepsilon(z) = 0$ for
$\varepsilon > 0$. -/
theorem tendsto_nagumoWaveProfile_atBot {ε : ℝ} (hε : 0 < ε) :
    Tendsto (nagumoWaveProfile ε) atBot (𝓝 0) := by
  unfold nagumoWaveProfile
  have hc : 0 < (2 * Real.sqrt 2 * ε)⁻¹ :=
    inv_pos.mpr (mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)) hε)
  have hid : Tendsto (fun z : ℝ ↦ z) atBot atBot := tendsto_id
  have hlin : Tendsto (fun z : ℝ ↦ z / (2 * Real.sqrt 2 * ε)) atBot atBot := by
    simpa only [div_eq_mul_inv] using hid.atBot_mul_const hc
  have ht : Tendsto (fun z : ℝ ↦ Real.tanh (z / (2 * Real.sqrt 2 * ε))) atBot (𝓝 (-1)) :=
    tendsto_tanh_atBot.comp hlin
  have hlim : Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) *
      (1 + Real.tanh (z / (2 * Real.sqrt 2 * ε)))) atBot (𝓝 ((1 / 2 : ℝ) * (1 + (-1)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add ht)
  norm_num at hlim
  exact hlim

/-- Right asymptotic boundary limit $\lim_{z \to +\infty} \phi_\varepsilon(z) = 1$ for
$\varepsilon > 0$. -/
theorem tendsto_nagumoWaveProfile_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (nagumoWaveProfile ε) atTop (𝓝 1) := by
  unfold nagumoWaveProfile
  have hc : 0 < (2 * Real.sqrt 2 * ε)⁻¹ :=
    inv_pos.mpr (mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)) hε)
  have hid : Tendsto (fun z : ℝ ↦ z) atTop atTop := tendsto_id
  have hlin : Tendsto (fun z : ℝ ↦ z / (2 * Real.sqrt 2 * ε)) atTop atTop := by
    simpa only [div_eq_mul_inv] using hid.atTop_mul_const hc
  have ht : Tendsto (fun z : ℝ ↦ Real.tanh (z / (2 * Real.sqrt 2 * ε))) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp hlin
  have hlim : Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) *
      (1 + Real.tanh (z / (2 * Real.sqrt 2 * ε)))) atTop (𝓝 ((1 / 2 : ℝ) * (1 + 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add ht)
  norm_num at hlim
  exact hlim

/-- Second derivative of the Nagumo wave profile: for $\varepsilon \ne 0$,
$$\phi_\varepsilon''(z) =
  \frac{\phi_\varepsilon(z)\,(1 - \phi_\varepsilon(z))\,
    (1 - 2\phi_\varepsilon(z))}{2\varepsilon^2}.$$ -/
theorem hasDerivAt_deriv_nagumoWaveProfile {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    HasDerivAt (deriv (nagumoWaveProfile ε))
      (nagumoWaveProfile ε z * (1 - nagumoWaveProfile ε z) *
        (1 - 2 * nagumoWaveProfile ε z) / (2 * ε ^ 2)) z := by
  rw [funext (deriv_nagumoWaveProfile hε)]
  let φ := nagumoWaveProfile ε z
  let φ' := φ * (1 - φ) / (Real.sqrt 2 * ε)
  have hφ : HasDerivAt (nagumoWaveProfile ε) φ' z := hasDerivAt_nagumoWaveProfile hε z
  have h1mφ : HasDerivAt (fun y ↦ 1 - nagumoWaveProfile ε y) (-φ') z := hφ.const_sub 1
  have hprod : HasDerivAt (fun y ↦ nagumoWaveProfile ε y * (1 - nagumoWaveProfile ε y))
      (φ' * (1 - φ) + φ * (-φ')) z := hφ.mul h1mφ
  have hdiv :
      HasDerivAt
        (fun y ↦ nagumoWaveProfile ε y * (1 - nagumoWaveProfile ε y) / (Real.sqrt 2 * ε))
        ((φ' * (1 - φ) + φ * (-φ')) * (Real.sqrt 2 * ε)⁻¹) z := by
    simpa only [div_eq_mul_inv] using hprod.mul_const (Real.sqrt 2 * ε)⁻¹
  convert hdiv using 1
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  dsimp [φ, φ']
  field_simp [hsqrt2, hε]
  rw [hsq]
  ring

/-- Exact PDE theorem for the Nagumo traveling wave: for any $\varepsilon \ne 0$, wave speed
$c \in \mathbb{R}$, and bistable parameter $a = \frac{1}{2} + \frac{c}{\varepsilon\sqrt{2}}$,
the traveling wave $u(x, t) = \phi_\varepsilon(x - c t)$ satisfies the reaction-diffusion PDE
$$u_t(x, t) = \varepsilon^2 u_{xx}(x, t) - f(u(x, t); a)$$
for all $x, t \in \mathbb{R}$. -/
theorem nagumoTravelingWave_pde {ε c a : ℝ} (hε : ε ≠ 0)
    (ha : a = nagumoParamOfSpeed ε c) (x t : ℝ) :
    deriv (fun s ↦ nagumoTravelingWave ε c x s) t =
      ε ^ 2 * deriv (fun y ↦ deriv (fun z ↦ nagumoTravelingWave ε c z t) y) x -
        nagumoReaction a (nagumoTravelingWave ε c x t) := by
  let z₀ : ℝ := x - c * t
  let φ : ℝ := nagumoWaveProfile ε z₀
  have ht_inner : HasDerivAt (fun s : ℝ ↦ x - c * s) (-(c * 1)) t :=
    ((hasDerivAt_id t).const_mul c).const_sub x
  have hut :
      deriv (fun s ↦ nagumoTravelingWave ε c x s) t =
        (φ * (1 - φ) / (Real.sqrt 2 * ε)) * (-(c * 1)) :=
    (HasDerivAt.comp t (h₂ := nagumoWaveProfile ε) (h := fun s : ℝ ↦ x - c * s)
      (hasDerivAt_nagumoWaveProfile hε z₀) ht_inner).deriv
  have hux_fn :
      (fun y ↦ deriv (fun z ↦ nagumoTravelingWave ε c z t) y) =
        fun y ↦ deriv (nagumoWaveProfile ε) (y - c * t) := by
    ext y
    have hcomp : HasDerivAt (fun z ↦ nagumoTravelingWave ε c z t)
        ((nagumoWaveProfile ε (y - c * t) * (1 - nagumoWaveProfile ε (y - c * t)) /
          (Real.sqrt 2 * ε)) * 1) y :=
      HasDerivAt.comp y (h₂ := nagumoWaveProfile ε) (h := fun z : ℝ ↦ z - c * t)
        (hasDerivAt_nagumoWaveProfile hε (y - c * t)) ((hasDerivAt_id y).sub_const (c * t))
    rw [hcomp.deriv, mul_one, deriv_nagumoWaveProfile hε (y - c * t)]
  have huxx :
      deriv (fun y ↦ deriv (fun z ↦ nagumoTravelingWave ε c z t) y) x =
        (φ * (1 - φ) * (1 - 2 * φ) / (2 * ε ^ 2)) * 1 := by
    rw [hux_fn]
    exact (HasDerivAt.comp x (h₂ := deriv (nagumoWaveProfile ε)) (h := fun y : ℝ ↦ y - c * t)
      (hasDerivAt_deriv_nagumoWaveProfile hε z₀) ((hasDerivAt_id x).sub_const (c * t))).deriv
  rw [hut, huxx, ha, nagumoParamOfSpeed_def, nagumoReaction_def]
  change (φ * (1 - φ) / (Real.sqrt 2 * ε)) * (-(c * 1)) =
    ε ^ 2 * ((φ * (1 - φ) * (1 - 2 * φ) / (2 * ε ^ 2)) * 1) -
      φ * (φ - 1) * (φ - (1 / 2 + c / (ε * Real.sqrt 2)))
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [hsqrt2, hε]
  ring

/-- The 1D arc-length monitor metric tensor $M(x) = (1 + u'(x)^2)$ is symmetric positive
definite everywhere. -/
theorem posDef_arcLengthMonitor1D (u : ℝ → ℝ) (x : ℝ) :
    (arcLengthMonitor1D u x).PosDef := by
  rw [posDef_fin_one_iff, arcLengthMonitor1D_apply]
  positivity

/-- The 1D arc-length monitor metric tensor dominates the $1 \times 1$ identity matrix in the
Loewner order: $(M(x) - I)$ is positive semidefinite everywhere. -/
theorem posSemidef_arcLengthMonitor1D_sub_one (u : ℝ → ℝ) (x : ℝ) :
    (arcLengthMonitor1D u x - 1).PosSemidef := by
  have heq :
      arcLengthMonitor1D u x - 1 = Matrix.diagonal (fun _ : Fin 1 ↦ (deriv u x) ^ 2) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [arcLengthMonitor1D_apply]
  rw [heq, Matrix.posSemidef_diagonal_iff]
  intro _
  exact sq_nonneg (deriv u x)

/-- Specialization to an ensemble of 1D arc-length monitor metric tensors with identity
observation metric tensor $M_{\mathrm{obs}} = I$: the non-flowing look-ahead metric tensor equals
the double accumulation across time and ensemble members and evaluates to the $1 \times 1$
matrix of the maximum of $1 + (\partial_x u^{(i)}(x, t_j))^2$. -/
theorem lahMetricTensorNonFlow_arcLengthMonitor1D {N_se J : ℕ}
    (u_ens : Fin (N_se + 1) → Fin (J + 1) → ℝ → ℝ) (x : ℝ) :
    lahMetricTensorNonFlow
        (fun i j ↦ arcLengthMonitor1D (u_ens i j) x) 1 =
      accumMetricTensor (fun i ↦
        accumMetricTensor (fun j ↦ arcLengthMonitor1D (u_ens i j) x)) :=
  lahMetricTensorNonFlow_one_of_posSemidef_sub_one fun i j ↦
    posSemidef_arcLengthMonitor1D_sub_one (u_ens i j) x

end Papers.arxiv_2502_09754
