module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efrain Cruz-Mullisaca, Victor H.
   Patty-Yujra, "Lie algebra rank condition for bilinear control systems on $\mathbb{R}^2$",
   arXiv:2506.02428, https://arxiv.org/abs/2506.02428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_02428/README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lie Algebra Rank Condition for Planar Bilinear Control Systems

This module formalizes the spectral prerequisites, Lie-algebraic definitions, and complete
characterization of the Lie algebra rank condition (LARC) for bilinear control systems
$\dot{x}(t) = (A + u B) x(t)$ on $\mathbb{R}^2 \setminus \{0\}$ from Sections 1 and 2 of
Cruz-Mullisaca and Patty-Yujra (`arXiv:2506.02428v1`), proved under standard Lean axioms:

1. **$2 \times 2$ spectral predicates and rotation-scaling matrix exponential**: the characteristic
   discriminant $\mathrm{tr}(M)^2 - 4 \det(M)$, genuine eigenvalue predicates
   `HasComplexEigenvalue`, `HasUniqueRealEigenvalue`, and `HasTwoDistinctRealEigenvalues` defined
   via `Module.End.HasEigenvalue`, their discriminant characterizations, real similarity to the
   rotation-scaling normal form `rotScaleMatrix`, and the closed-form matrix exponential
   `exp_smul_rotScaleMatrix`.
2. **System Lie algebra and Lie algebra rank condition**: the system Lie subalgebra
   $\mathcal{L}_{\Sigma} = \langle A + u B \mid u \in \mathbb{R} \rangle \subset
   \mathfrak{gl}(2, \mathbb{R})$, its state-evaluation subspaces $\mathcal{L}_{\Sigma}(x)$, and
   the planar Lie algebra rank condition `SatisfiesLARC`.
3. **Adjugate-discriminant LARC characterization and concrete planar systems**: $2 \times 2$
   Cayley–Hamilton, determinant, adjugate, and column-determinant identities; the characterization
   of pointwise linear independence of $A x$ and $B x$ on $\mathbb{R}^2 \setminus \{0\}$ via
   negativity of $\mathrm{tr}(\mathrm{adj}(A) B)^2 - 4 \det(\mathrm{adj}(A) B)$; the main
   characterization of `SatisfiesLARC` via existence of $\tilde{A}, \tilde{B} \in
   \mathcal{L}_{\Sigma}$ with $\mathrm{adj}(\tilde{A}) \tilde{B}$ having a nonreal complex
   eigenvalue; sufficient commutator-determinant criteria; and the three benchmark planar systems.

## Main declarations

- `Papers.arxiv_2506_02428.charDiscriminant`, `Papers.arxiv_2506_02428.HasComplexEigenvalue`,
  `Papers.arxiv_2506_02428.HasUniqueRealEigenvalue`,
  `Papers.arxiv_2506_02428.HasTwoDistinctRealEigenvalues`
- `Papers.arxiv_2506_02428.rotScaleMatrix`,
  `Papers.arxiv_2506_02428.exists_units_conj_rotScaleMatrix`,
  `Papers.arxiv_2506_02428.exp_smul_rotScaleMatrix`
- `Papers.arxiv_2506_02428.systemLieAlgebra`, `Papers.arxiv_2506_02428.lieEvalSubspace`,
  `Papers.arxiv_2506_02428.SatisfiesLARC`
- `Papers.arxiv_2506_02428.forall_linearIndependent_mulVec_iff_adjugate_mul`,
  `Papers.arxiv_2506_02428.forall_linearIndependent_mulVec_iff_hasComplexEigenvalue_adjugate_mul`
- `Papers.arxiv_2506_02428.satisfiesLARC_iff_exists_mem_systemLieAlgebra`,
  `Papers.arxiv_2506_02428.satisfiesLARC_iff_exists_mem_systemLieAlgebra_hasComplexEigenvalue`,
  `Papers.arxiv_2506_02428.satisfiesLARC_of_adjugate_or_det_lie`
- `Papers.arxiv_2506_02428.example21A`, `Papers.arxiv_2506_02428.example21B`,
  `Papers.arxiv_2506_02428.example22A`, `Papers.arxiv_2506_02428.example22B`,
  `Papers.arxiv_2506_02428.example23A`, `Papers.arxiv_2506_02428.example23B`

## Source correspondence

- Section 1 (`\eqref{alglie1}`): `systemLieAlgebra`, `lieEvalSubspace`, `SatisfiesLARC`,
  `satisfiesLARC_iff_eq_top`.
- Section 1, Theorem 1.1: `satisfiesLARC_iff_exists_mem_systemLieAlgebra`,
  `satisfiesLARC_iff_exists_mem_systemLieAlgebra_hasComplexEigenvalue`.
- Section 2, Lemma 2.1 and `\eqref{detf1}`, `\eqref{foradj}`, `\eqref{larc1}`,
  `\eqref{larc2}`: `cayley_hamilton_fin_two`, `det_add_smul_eq`,
  `adjugate_fin_two_eq_trace_smul_sub`, `trace_adjugate_mul_eq`, `det_colPair_mulVec_eq`,
  `det_colPair_sub_eq_trace_adjugate_mul`, `det_mul_det_eq_colPair`,
  `forall_linearIndependent_mulVec_iff_adjugate_mul`,
  `forall_linearIndependent_mulVec_iff_hasComplexEigenvalue_adjugate_mul`.
- Section 2, Observation 2.1: `trace_adjugate_mul_lie_eq_zero`,
  `disc_adjugate_mul_lie_eq`, `forall_linearIndependent_mulVec_lie_iff`,
  `satisfiesLARC_of_adjugate_or_det_lie`.
- Section 2, Examples 2.1–2.3: `example21_satisfiesLARC`, `example22_satisfiesLARC`,
  `example23_not_satisfiesLARC`, `example23_finrank_lieEvalSubspace_e0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_02428

open scoped Matrix

attribute [scoped instance 100] LieRing.ofAssociativeRing

/-! ### 1. $2 \times 2$ spectral predicates and rotation-scaling matrix exponential -/

/-- Characteristic polynomial discriminant $\mathrm{tr}(M)^2 - 4 \det(M)$ of a $2 \times 2$ real
matrix $M$. -/
def charDiscriminant (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M.trace ^ 2 - 4 * M.det

theorem charDiscriminant_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    charDiscriminant M = M.trace ^ 2 - 4 * M.det := rfl

/-- Similarity invariance of `charDiscriminant` under conjugation `U⁻¹ * M * U`. -/
@[grind =]
theorem charDiscriminant_conj_units (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    charDiscriminant (U⁻¹.val * M * U.val) = charDiscriminant M := by
  have htr : (U⁻¹.val * M * U.val).trace = M.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  have hdet : (U⁻¹.val * M * U.val).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (U⁻¹.val.det), mul_assoc, ← Matrix.det_mul,
      Units.inv_mul, Matrix.det_one, mul_one]
  rw [charDiscriminant_def, charDiscriminant_def, htr, hdet]

/-- Similarity invariance of `charDiscriminant` under conjugation `U * M * U⁻¹`. -/
@[grind =]
theorem charDiscriminant_conj_units' (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    charDiscriminant (U.val * M * U⁻¹.val) = charDiscriminant M :=
  charDiscriminant_conj_units U⁻¹ M

/-- A $2 \times 2$ real matrix $M$ has a nonreal complex eigenvalue if its complexification on
$\mathbb{C}^2$ admits an eigenvalue with nonzero imaginary part. -/
def HasComplexEigenvalue (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ z : ℂ, z.im ≠ 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) z

theorem hasComplexEigenvalue_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasComplexEigenvalue M ↔
      ∃ z : ℂ, z.im ≠ 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) z :=
  Iff.rfl

/-- A $2 \times 2$ real matrix $M$ has a unique real eigenvalue if `Matrix.toLin' M` admits
exactly one real eigenvalue. -/
def HasUniqueRealEigenvalue (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃! r : ℝ, Module.End.HasEigenvalue (Matrix.toLin' M) r

theorem hasUniqueRealEigenvalue_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasUniqueRealEigenvalue M ↔ ∃! r : ℝ, Module.End.HasEigenvalue (Matrix.toLin' M) r := Iff.rfl

/-- A $2 \times 2$ real matrix $M$ has two distinct real eigenvalues if `Matrix.toLin' M` admits
two unequal real eigenvalues. -/
def HasTwoDistinctRealEigenvalues (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ Module.End.HasEigenvalue (Matrix.toLin' M) r₁ ∧
    Module.End.HasEigenvalue (Matrix.toLin' M) r₂

theorem hasTwoDistinctRealEigenvalues_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasTwoDistinctRealEigenvalues M ↔
      ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ Module.End.HasEigenvalue (Matrix.toLin' M) r₁ ∧
        Module.End.HasEigenvalue (Matrix.toLin' M) r₂ := Iff.rfl

private lemma hasEigenvalue_toLin'_iff_quad_real (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' M) r ↔ r ^ 2 - M.trace * r + M.det = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', Matrix.charpoly_fin_two]
  simp [Polynomial.IsRoot]

private lemma hasEigenvalue_toLin'_map_ofReal_iff_quad (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) z ↔
      z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', Matrix.charpoly_fin_two]
  have htr : (M.map Complex.ofReal).trace = (M.trace : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : (M.map Complex.ofReal).det = (M.det : ℂ) := by simp [Matrix.det_fin_two]
  simp [Polynomial.IsRoot, htr, hdet]

/-- Equivalence between `Module.End.HasEigenvalue (Matrix.toLin' M) r` and existence of a nonzero
real eigenvector in $\mathbb{R}^2$. -/
theorem hasEigenvalue_toLin'_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ} :
    Module.End.HasEigenvalue (Matrix.toLin' M) r ↔ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = r • v := by
  refine ⟨fun hr ↦ ?_, fun ⟨v, hv_ne, hv_eq⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hv_eq), hv_ne⟩

/-- Extraction of a nonzero eigenvector $v \in \mathbb{R}^2$ satisfying $M v = r v$ from a real
eigenvalue $r$ of $M$. -/
theorem exists_mulVec_eq_smul_of_hasEigenvalue {M : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ}
    (h : Module.End.HasEigenvalue (Matrix.toLin' M) r) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = r • v :=
  hasEigenvalue_toLin'_iff.mp h

/-- Quadratic-formula eigenvalues of a $2 \times 2$ real matrix with nonnegative characteristic
discriminant. -/
theorem hasEigenvalue_of_discriminant_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : 0 ≤ M.trace ^ 2 - 4 * M.det) :
    Module.End.HasEigenvalue (Matrix.toLin' M)
        ((M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2) ∧
      Module.End.HasEigenvalue (Matrix.toLin' M)
        ((M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2) := by
  have hsq : Real.sqrt (M.trace ^ 2 - 4 * M.det) ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt h
  constructor <;> rw [hasEigenvalue_toLin'_iff_quad_real] <;> linear_combination hsq / 4

@[simp, grind =]
theorem hasComplexEigenvalue_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasComplexEigenvalue M ↔ M.trace ^ 2 - 4 * M.det < 0 := by
  rw [hasComplexEigenvalue_def]
  refine ⟨fun ⟨z, hzim, hz⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hasEigenvalue_toLin'_map_ofReal_iff_quad] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, add_zero, Complex.zero_im] at hre him
    have hre_eq : z.re = M.trace / 2 := by
      rcases mul_eq_zero.mp (show (2 * z.re - M.trace) * z.im = 0 by linarith) with h1 | h2
      · linarith
      · exact absurd h2 hzim
    nlinarith [hre, hre_eq, sq_pos_of_ne_zero hzim]
  · let σ : ℝ := M.trace / 2
    let ω : ℝ := Real.sqrt (-(M.trace ^ 2 - 4 * M.det)) / 2
    have hneg_pos : 0 < -(M.trace ^ 2 - 4 * M.det) := neg_pos.mpr h
    have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr hneg_pos) zero_lt_two
    have hω_sq : ω ^ 2 = -(M.trace ^ 2 - 4 * M.det) / 4 := by
      dsimp [ω]; rw [div_pow, Real.sq_sqrt (le_of_lt hneg_pos)]; norm_num
    refine ⟨⟨σ, ω⟩, ne_of_gt hω_pos, (hasEigenvalue_toLin'_map_ofReal_iff_quad M _).mpr ?_⟩
    apply Complex.ext
    · simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
      dsimp [σ]; linear_combination -hω_sq
    · simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]
      dsimp [σ]; ring

@[simp, grind =]
theorem hasUniqueRealEigenvalue_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasUniqueRealEigenvalue M ↔ M.trace ^ 2 - 4 * M.det = 0 := by
  rw [hasUniqueRealEigenvalue_def]
  refine ⟨fun ⟨r₀, hr₀, huniq⟩ ↦ ?_, fun hzero ↦ ⟨M.trace / 2, ?_, fun r hr ↦ ?_⟩⟩
  · dsimp only at hr₀; rw [hasEigenvalue_toLin'_iff_quad_real] at hr₀
    have hnonneg : 0 ≤ M.trace ^ 2 - 4 * M.det := by
      linarith [sq_nonneg (2 * r₀ - M.trace), show (2 * r₀ - M.trace) ^ 2 =
        4 * (r₀ ^ 2 - M.trace * r₀ + M.det) + (M.trace ^ 2 - 4 * M.det) by ring]
    rcases lt_or_eq_of_le hnonneg with hpos | heq
    · have ⟨h₁, h₂⟩ := hasEigenvalue_of_discriminant_nonneg (le_of_lt hpos)
      linarith [huniq _ h₁, huniq _ h₂, Real.sqrt_pos.mpr hpos]
    · exact heq.symm
  · dsimp only; rw [hasEigenvalue_toLin'_iff_quad_real]; linear_combination -hzero / 4
  · dsimp only at hr; rw [hasEigenvalue_toLin'_iff_quad_real] at hr
    linarith [sq_eq_zero_iff.mp (show (r - M.trace / 2) ^ 2 = 0 by
      linear_combination hr + hzero / 4)]

@[simp, grind =]
theorem hasTwoDistinctRealEigenvalues_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    HasTwoDistinctRealEigenvalues M ↔ 0 < M.trace ^ 2 - 4 * M.det := by
  rw [hasTwoDistinctRealEigenvalues_def]
  refine ⟨fun ⟨r₁, r₂, hne, hr₁, hr₂⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · rw [hasEigenvalue_toLin'_iff_quad_real] at hr₁ hr₂
    have htr : M.trace = r₁ + r₂ := by
      rcases mul_eq_zero.mp (show (r₁ - r₂) * (r₁ + r₂ - M.trace) = 0 by
        linear_combination hr₁ - hr₂) with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hne
      · linarith
    have hid : M.trace ^ 2 - 4 * M.det = (r₁ - r₂) ^ 2 := by
      rw [htr] at hr₁ ⊢; linear_combination -4 * hr₁
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  · have ⟨h₁, h₂⟩ := hasEigenvalue_of_discriminant_nonneg (le_of_lt hpos)
    exact ⟨_, _, by linarith [Real.sqrt_pos.mpr hpos], h₁, h₂⟩

/-- Real $2 \times 2$ rotation-scaling normal-form matrix
$\begin{pmatrix} \sigma & -\omega \\ \omega & \sigma \end{pmatrix}$ corresponding to complex
conjugate eigenvalues $\sigma \pm i \omega$. -/
def rotScaleMatrix (σ ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![σ, -ω], ![ω, σ]]

theorem rotScaleMatrix_def (σ ω : ℝ) : rotScaleMatrix σ ω = Matrix.of ![![σ, -ω], ![ω, σ]] := rfl

@[simp, grind =]
theorem trace_rotScaleMatrix (σ ω : ℝ) : (rotScaleMatrix σ ω).trace = 2 * σ := by
  simp [rotScaleMatrix, Matrix.trace, Fin.sum_univ_two]; ring

@[simp, grind =]
theorem det_rotScaleMatrix (σ ω : ℝ) : (rotScaleMatrix σ ω).det = σ ^ 2 + ω ^ 2 := by
  simp [rotScaleMatrix, Matrix.det_fin_two]; ring

@[simp, grind =]
theorem charDiscriminant_rotScaleMatrix (σ ω : ℝ) :
    charDiscriminant (rotScaleMatrix σ ω) = -4 * ω ^ 2 := by simp [charDiscriminant]; ring

/-- Every $2 \times 2$ real matrix $M$ with negative characteristic discriminant is similar over
$\mathrm{GL}(2, \mathbb{R})$ to `rotScaleMatrix` with parameters $\sigma = \mathrm{tr}(M) / 2$ and
$\omega = \sqrt{-(\mathrm{tr}(M)^2 - 4 \det(M))} / 2$. -/
theorem exists_units_conj_rotScaleMatrix {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : M.trace ^ 2 - 4 * M.det < 0) :
    ∃ P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
      P⁻¹.val * M * P.val =
        rotScaleMatrix (M.trace / 2) (Real.sqrt (-(M.trace ^ 2 - 4 * M.det)) / 2) := by
  let σ : ℝ := M.trace / 2
  let ω : ℝ := Real.sqrt (-(M.trace ^ 2 - 4 * M.det)) / 2
  have hdisc_eq : M.trace ^ 2 - 4 * M.det = (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]; ring
  have hc_ne : M 1 0 ≠ 0 := fun hc0 ↦ by
    rw [hc0, mul_zero, add_zero] at hdisc_eq; linarith [sq_nonneg (M 0 0 - M 1 1)]
  have hneg_pos : 0 < -(M.trace ^ 2 - 4 * M.det) := neg_pos.mpr h
  have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr hneg_pos) zero_lt_two
  have hω_sq : ω ^ 2 = -((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) / 4 := by
    dsimp [ω]; rw [div_pow, Real.sq_sqrt (le_of_lt hneg_pos), hdisc_eq]; norm_num
  let Pmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![ω, (M 0 0 - M 1 1) / 2], ![0, M 1 0]]
  have hPdet : Pmat.det ≠ 0 := by
    rw [show Pmat.det = ω * M 1 0 by simp [Pmat, Matrix.det_fin_two]]
    exact mul_ne_zero (ne_of_gt hω_pos) hc_ne
  let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    ((Matrix.isUnit_iff_isUnit_det Pmat).mpr (Ne.isUnit hPdet)).unit
  have hPval : P.val = Pmat := rfl
  have hcomm : M * Pmat = Pmat * rotScaleMatrix σ ω := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pmat, rotScaleMatrix, σ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    · ring
    · linear_combination hω_sq
    · ring
  exact ⟨P, by rw [mul_assoc, hPval, hcomm, ← hPval, ← mul_assoc, Units.inv_mul, one_mul]⟩

/-- Closed-form matrix exponential of a scalar multiple of `rotScaleMatrix σ ω`:
$\exp(t \cdot \mathrm{rotScaleMatrix}(\sigma, \omega)) = e^{\sigma t}
\begin{pmatrix} \cos(\omega t) & -\sin(\omega t) \\ \sin(\omega t) & \cos(\omega t) \end{pmatrix}$.
-/
theorem exp_smul_rotScaleMatrix (σ ω t : ℝ) :
    NormedSpace.exp (t • rotScaleMatrix σ ω) =
      Real.exp (σ * t) •
        Matrix.of ![![Real.cos (ω * t), -Real.sin (ω * t)],
          ![Real.sin (ω * t), Real.cos (ω * t)]] := by
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := rotScaleMatrix σ ω
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    Real.exp (σ * s) •
      Matrix.of ![![Real.cos (ω * s), -Real.sin (ω * s)], ![Real.sin (ω * s), Real.cos (ω * s)]]
  have hG_deriv : ∀ (s : ℝ) (k j : Fin 2),
      HasDerivAt (fun u : ℝ ↦ G u k j) ((R₀ * G s) k j) s := by
    intro s k j
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (σ * u)) (Real.exp (σ * s) * σ) s :=
      (by simpa using (hasDerivAt_id' s).const_mul σ : HasDerivAt _ σ s).exp
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (ω * u)) (-Real.sin (ω * s) * ω) s :=
      (by simpa using (hasDerivAt_id' s).const_mul ω : HasDerivAt _ ω s).cos
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (ω * u)) (Real.cos (ω * s) * ω) s :=
      (by simpa using (hasDerivAt_id' s).const_mul ω : HasDerivAt _ ω s).sin
    fin_cases k <;> fin_cases j
    · exact (hexp.mul hcos).congr_deriv (by
        simp [G, R₀, rotScaleMatrix, Fin.sum_univ_two, Matrix.mul_apply]; ring)
    · exact (hexp.mul hsin.neg).congr_deriv (by
        simp [G, R₀, rotScaleMatrix, Fin.sum_univ_two, Matrix.mul_apply]; ring)
    · exact (hexp.mul hsin).congr_deriv (by
        simp [G, R₀, rotScaleMatrix, Fin.sum_univ_two, Matrix.mul_apply]; ring)
    · exact (hexp.mul hcos).congr_deriv (by
        simp [G, R₀, rotScaleMatrix, Fin.sum_univ_two, Matrix.mul_apply]; ring)
  have hE_deriv : ∀ (s : ℝ) (i k : Fin 2),
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-R₀)) i k)
        ((NormedSpace.exp (s • (-R₀)) * (-R₀)) i k) s := by
    intro s i k
    open scoped Matrix.Norms.Operator in
    have hexpM := hasDerivAt_exp_smul_const (-R₀) s
    let ev : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun X ↦ X i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    open scoped Matrix.Norms.Operator in
    exact ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hexpM
  let H : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ NormedSpace.exp (u • (-R₀)) * G u
  have hH_deriv : ∀ (s : ℝ) (i j : Fin 2), HasDerivAt (fun u ↦ H u i j) 0 s := by
    intro s i j
    have hd := ((hE_deriv s i 0).mul (hG_deriv s 0 j)).add ((hE_deriv s i 1).mul (hG_deriv s 1 j))
    have heq_fn : (fun u ↦ H u i j) =
        fun u ↦ NormedSpace.exp (u • (-R₀)) i 0 * G u 0 j +
          NormedSpace.exp (u • (-R₀)) i 1 * G u 1 j := by
      funext u; simp [H, Matrix.mul_apply, Fin.sum_univ_two]
    have hmat :
        (NormedSpace.exp (s • (-R₀)) * (-R₀)) * G s +
          NormedSpace.exp (s • (-R₀)) * (R₀ * G s) = 0 := by
      rw [mul_neg, neg_mul, ← mul_assoc, neg_add_cancel]
    have hentry :
        ((NormedSpace.exp (s • (-R₀)) * (-R₀)) * G s) i j +
          (NormedSpace.exp (s • (-R₀)) * (R₀ * G s)) i j = 0 := by
      simpa only [Matrix.add_apply, Matrix.zero_apply] using congrFun (congrFun hmat i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hentry
    rw [heq_fn]
    exact hd.congr_deriv (by simp only [Matrix.mul_apply, Fin.sum_univ_two]; linarith)
  have hH_const : H t = H 0 := by
    ext i j
    exact is_const_of_deriv_eq_zero (fun s ↦ (hH_deriv s i j).differentiableAt)
      (fun s ↦ (hH_deriv s i j).deriv) t 0
  have hH0 : H 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, G, NormedSpace.exp_zero]
  have hHt : NormedSpace.exp (t • (-R₀)) * G t = 1 := hH_const.trans hH0
  have hcomm : Commute (t • R₀) (t • (-R₀)) :=
    (Commute.refl R₀).smul_left t |>.neg_right.smul_right t
  calc
    NormedSpace.exp (t • R₀) = NormedSpace.exp (t • R₀) * (NormedSpace.exp (t • (-R₀)) * G t) := by
      rw [hHt, mul_one]
    _ = NormedSpace.exp (t • R₀ + t • (-R₀)) * G t := by
      rw [← mul_assoc, ← Matrix.exp_add_of_commute _ _ hcomm]
    _ = G t := by simp [smul_neg, NormedSpace.exp_zero]

/-! ### 2. System Lie algebra and Lie algebra rank condition -/

/-- The system Lie algebra $\mathcal{L}_{\Sigma} = \langle A + u B \mid u \in \mathbb{R} \rangle
\subset \mathfrak{gl}(2, \mathbb{R})$ generated by the affine family of control matrices
$A + u B$. -/
def systemLieAlgebra (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  LieSubalgebra.lieSpan ℝ (Matrix (Fin 2) (Fin 2) ℝ) {A + u • B | u : ℝ}

theorem systemLieAlgebra_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    systemLieAlgebra A B =
      LieSubalgebra.lieSpan ℝ (Matrix (Fin 2) (Fin 2) ℝ) {A + u • B | u : ℝ} := rfl

theorem mem_systemLieAlgebra_add_smul (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    A + u • B ∈ systemLieAlgebra A B := LieSubalgebra.subset_lieSpan ⟨u, rfl⟩

theorem mem_systemLieAlgebra_left (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    A ∈ systemLieAlgebra A B := by simpa using mem_systemLieAlgebra_add_smul A B 0

theorem mem_systemLieAlgebra_right (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    B ∈ systemLieAlgebra A B := by
  simpa using (systemLieAlgebra A B).sub_mem
    (mem_systemLieAlgebra_add_smul A B 1) (mem_systemLieAlgebra_left A B)

/-- Commutator identity $[A + u B, A + v B] = (v - u) [A, B]$ for pairs of affine control
matrices. -/
theorem lie_add_smul_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) (u v : ℝ) :
    ⁅A + u • B, A + v • B⁆ = (v - u) • ⁅A, B⁆ := by
  simp only [LieRing.of_associative_ring_bracket]
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem mem_systemLieAlgebra_lie (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ⁅A, B⁆ ∈ systemLieAlgebra A B :=
  (systemLieAlgebra A B).lie_mem (mem_systemLieAlgebra_left A B) (mem_systemLieAlgebra_right A B)

/-- The Lie subalgebra generated by $\{A + u B \mid u \in \mathbb{R}\}$ coincides with the Lie
subalgebra generated by the two-element set $\{A, B\}$. -/
theorem systemLieAlgebra_eq_lieSpan_pair (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    systemLieAlgebra A B = LieSubalgebra.lieSpan ℝ (Matrix (Fin 2) (Fin 2) ℝ) {A, B} := by
  refine le_antisymm ?_ (LieSubalgebra.lieSpan_le.mpr fun X hX ↦ ?_)
  · rw [systemLieAlgebra_def, LieSubalgebra.lieSpan_le]
    rintro _ ⟨u, rfl⟩
    let K := LieSubalgebra.lieSpan ℝ (Matrix (Fin 2) (Fin 2) ℝ) {A, B}
    exact K.add_mem (LieSubalgebra.subset_lieSpan (Set.mem_insert A {B}))
      (K.smul_mem u (LieSubalgebra.subset_lieSpan (Set.mem_insert_of_mem A rfl)))
  · rcases Set.mem_insert_iff.mp hX with hXA | hXB
    · rw [hXA]; exact mem_systemLieAlgebra_left A B
    · rw [Set.mem_singleton_iff.mp hXB]; exact mem_systemLieAlgebra_right A B

/-- When $A$ and $B$ commute, the underlying $\mathbb{R}$-submodule of `systemLieAlgebra A B`
reduces to $\mathrm{span}_{\mathbb{R}}\{A, B\}$. -/
theorem toSubmodule_systemLieAlgebra_of_lie_eq_zero {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ⁅A, B⁆ = 0) :
    (systemLieAlgebra A B).toSubmodule = Submodule.span ℝ {A, B} := by
  let S : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Submodule.span ℝ {A, B}
  let K : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    { S with
      lie_mem' := fun {X Y} hX hY ↦ by
        rcases Submodule.mem_span_pair.mp hX with ⟨a₁, b₁, rfl⟩
        rcases Submodule.mem_span_pair.mp hY with ⟨a₂, b₂, rfl⟩
        have hzero : ⁅a₁ • A + b₁ • B, a₂ • A + b₂ • B⁆ = 0 := by
          simp only [LieRing.of_associative_ring_bracket, add_mul, mul_add, smul_mul_assoc,
            mul_smul_comm, sub_eq_zero.mp h]
          ext i j; simp; ring
        rw [hzero]; exact S.zero_mem }
  refine le_antisymm ((systemLieAlgebra_eq_lieSpan_pair A B ▸ LieSubalgebra.lieSpan_le (K := K)).mpr
    fun _ hX ↦ Submodule.subset_span hX) (Submodule.span_le.mpr fun X hX ↦ ?_)
  rcases Set.mem_insert_iff.mp hX with hXA | hXB
  · rw [hXA]; exact mem_systemLieAlgebra_left A B
  · rw [Set.mem_singleton_iff.mp hXB]; exact mem_systemLieAlgebra_right A B

/-- Evaluation linear map $M \mapsto M x$ sending a $2 \times 2$ real matrix to its action on a
fixed vector $x \in \mathbb{R}^2$. -/
def mulVecEvalLinearMap (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.toLin'.flip x

@[simp, grind =]
theorem mulVecEvalLinearMap_apply (x : Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mulVecEvalLinearMap x M = M *ᵥ x := rfl

/-- The Lie-algebraic state evaluation subspace
$\mathcal{L}_{\Sigma}(x) = \{M x \mid M \in \mathcal{L}_{\Sigma}\} \subset \mathbb{R}^2$ at a
state vector $x \in \mathbb{R}^2$. -/
def lieEvalSubspace (A B : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    Submodule ℝ (Fin 2 → ℝ) :=
  Submodule.map (mulVecEvalLinearMap x) (systemLieAlgebra A B).toSubmodule

theorem lieEvalSubspace_def (A B : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    lieEvalSubspace A B x =
      Submodule.map (mulVecEvalLinearMap x) (systemLieAlgebra A B).toSubmodule := rfl

@[simp, grind =]
theorem mem_lieEvalSubspace_iff {A B : Matrix (Fin 2) (Fin 2) ℝ} {x y : Fin 2 → ℝ} :
    y ∈ lieEvalSubspace A B x ↔ ∃ M ∈ systemLieAlgebra A B, M *ᵥ x = y := by simp [lieEvalSubspace]

/-- The Lie algebra rank condition (LARC) on $\mathbb{R}^2 \setminus \{0\}$: for every nonzero
state $x \in \mathbb{R}^2 \setminus \{0\}$, the evaluation subspace $\mathcal{L}_{\Sigma}(x)$ has
dimension $2$. -/
def SatisfiesLARC (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ x : Fin 2 → ℝ, x ≠ 0 → Module.finrank ℝ (lieEvalSubspace A B x) = 2

theorem satisfiesLARC_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    SatisfiesLARC A B ↔
      ∀ x : Fin 2 → ℝ, x ≠ 0 → Module.finrank ℝ (lieEvalSubspace A B x) = 2 := Iff.rfl

/-- `SatisfiesLARC A B` holds if and only if $\mathcal{L}_{\Sigma}(x) = \mathbb{R}^2$ for every
$x \in \mathbb{R}^2 \setminus \{0\}$. -/
theorem satisfiesLARC_iff_eq_top (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    SatisfiesLARC A B ↔ ∀ x : Fin 2 → ℝ, x ≠ 0 → lieEvalSubspace A B x = ⊤ := by
  have hfin2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [satisfiesLARC_def]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans hfin2.symm),
      fun h ↦ by rw [h, finrank_top, hfin2]⟩

/-! ### 3. Section 2 matrix identities and Lemma 2.1 -/

/-- Planar Cayley–Hamilton identity $A^2 = \mathrm{tr}(A) A - \det(A) I_2$ for $2 \times 2$ real
matrices. -/
theorem cayley_hamilton_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A ^ 2 = A.trace • A - A.det • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring

/-- Quadratic expansion $\det(A + r B) = \det(A) + (\mathrm{tr}(A)\mathrm{tr}(B) -
\mathrm{tr}(A B)) r + \det(B) r^2$ for $2 \times 2$ real matrices. -/
theorem det_add_smul_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    (A + r • B).det = A.det + (A.trace * B.trace - (A * B).trace) * r + B.det * r ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring

/-- Classical adjugate formula $\mathrm{adj}(A) = \mathrm{tr}(A) I_2 - A$ on
$\mathfrak{gl}(2, \mathbb{R})$. -/
theorem adjugate_fin_two_eq_trace_smul_sub (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.adjugate = A.trace • 1 - A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two]

/-- Trace identity $\mathrm{tr}(\mathrm{adj}(A) B) = \mathrm{tr}(A)\mathrm{tr}(B) -
\mathrm{tr}(A B)$ on $\mathfrak{gl}(2, \mathbb{R})$. -/
theorem trace_adjugate_mul_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.adjugate * B).trace = A.trace * B.trace - (A * B).trace := by
  rw [adjugate_fin_two_eq_trace_smul_sub, sub_mul, smul_mul_assoc, one_mul, Matrix.trace_sub,
    Matrix.trace_smul, smul_eq_mul]

/-- The $2 \times 2$ matrix $\begin{pmatrix} u & v \end{pmatrix}$ assembled from two column vectors
$u, v \in \mathbb{R}^2$. -/
def colPair (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![u 0, v 0], ![u 1, v 1]]

theorem colPair_def (u v : Fin 2 → ℝ) : colPair u v = Matrix.of ![![u 0, v 0], ![u 1, v 1]] := rfl

@[simp, grind =]
theorem det_colPair (u v : Fin 2 → ℝ) : (colPair u v).det = u 0 * v 1 - v 0 * u 1 := by
  simp [colPair, Matrix.det_fin_two]

/-- Homogeneous quadratic expansion of $\det \begin{pmatrix} A x & B x \end{pmatrix}$ in terms of
the column determinants of $A$ and $B$. -/
theorem det_colPair_mulVec_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    (colPair (A *ᵥ x) (B *ᵥ x)).det =
      x 0 ^ 2 * (colPair (Aᵀ 0) (Bᵀ 0)).det +
        x 0 * x 1 * ((colPair (Aᵀ 0) (Bᵀ 1)).det + (colPair (Aᵀ 1) (Bᵀ 0)).det) +
        x 1 ^ 2 * (colPair (Aᵀ 1) (Bᵀ 1)).det := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Column-determinant difference identity
$\det \begin{pmatrix} A_1 & B_2 \end{pmatrix} - \det \begin{pmatrix} A_2 & B_1 \end{pmatrix} =
\mathrm{tr}(\mathrm{adj}(A) B)$. -/
theorem det_colPair_sub_eq_trace_adjugate_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (colPair (Aᵀ 0) (Bᵀ 1)).det - (colPair (Aᵀ 1) (Bᵀ 0)).det = (A.adjugate * B).trace := by
  rw [trace_adjugate_mul_eq]; simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; ring

/-- Column-determinant product identity
$\det(A)\det(B) = \det \begin{pmatrix} A_1 & B_1 \end{pmatrix}
\det \begin{pmatrix} A_2 & B_2 \end{pmatrix} -
\det \begin{pmatrix} A_1 & B_2 \end{pmatrix}
\det \begin{pmatrix} A_2 & B_1 \end{pmatrix}$. -/
theorem det_mul_det_eq_colPair (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    A.det * B.det =
      (colPair (Aᵀ 0) (Bᵀ 0)).det * (colPair (Aᵀ 1) (Bᵀ 1)).det -
        (colPair (Aᵀ 0) (Bᵀ 1)).det * (colPair (Aᵀ 1) (Bᵀ 0)).det := by
  rw [det_colPair, det_colPair, det_colPair, det_colPair, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.transpose_apply]; ring

/-- Equality between the binary quadratic discriminant of $\det \begin{pmatrix} A x & B x
\end{pmatrix}$ and the characteristic discriminant of $\mathrm{adj}(A) B$. -/
theorem colPair_discriminant_eq_charDiscriminant_adjugate_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ((colPair (Aᵀ 0) (Bᵀ 1)).det + (colPair (Aᵀ 1) (Bᵀ 0)).det) ^ 2 -
        4 * (colPair (Aᵀ 0) (Bᵀ 0)).det * (colPair (Aᵀ 1) (Bᵀ 1)).det =
      (A.adjugate * B).trace ^ 2 - 4 * (A.adjugate * B).det := by
  have h1 := det_colPair_sub_eq_trace_adjugate_mul A B
  have h2 := det_mul_det_eq_colPair A B
  have hdet : (A.adjugate * B).det = A.det * B.det := by
    rw [Matrix.det_mul, Matrix.det_adjugate, Fintype.card_fin]; simp
  rw [hdet, ← h1, h2]; ring

private lemma e0_ne_zero : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)

private lemma linearIndependent_fin_two_iff_det_colPair_ne_zero (u v : Fin 2 → ℝ) :
    LinearIndependent ℝ ![u, v] ↔ (colPair u v).det ≠ 0 := by
  rw [Fintype.linearIndependent_iff, det_colPair]
  refine ⟨fun hli hdet ↦ ?_, fun hdet g hg i ↦ ?_⟩
  · by_cases hu0 : u 0 = 0
    · by_cases hu1 : u 1 = 0
      · have hg : (1 : ℝ) • u + (0 : ℝ) • v = 0 := by ext i; fin_cases i <;> simp [hu0, hu1]
        exact one_ne_zero (hli ![1, 0] (by simpa [Fin.sum_univ_two] using hg) 0)
      · have hv0 : v 0 = 0 :=
          (mul_eq_zero.mp (show v 0 * u 1 = 0 by rw [hu0] at hdet; linarith)).resolve_right hu1
        have hg : v 1 • u + (-u 1) • v = 0 := by
          ext i; fin_cases i
          · simp [hu0, hv0]
          · simp; ring
        exact hu1 (neg_eq_zero.mp (hli ![v 1, -u 1] (by simpa [Fin.sum_univ_two] using hg) 1))
    · have hg : v 0 • u + (-u 0) • v = 0 := by
        ext i; fin_cases i
        · simp; ring
        · simp; linarith
      exact hu0 (neg_eq_zero.mp (hli ![v 0, -u 0] (by simpa [Fin.sum_univ_two] using hg) 1))
  · have hg0 : g 0 * u 0 + g 1 * v 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hg 0
    have hg1 : g 0 * u 1 + g 1 * v 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hg 1
    fin_cases i
    · exact (mul_eq_zero.mp (show g 0 * (u 0 * v 1 - v 0 * u 1) = 0 by
        linear_combination v 1 * hg0 - v 0 * hg1)).resolve_right hdet
    · exact (mul_eq_zero.mp (show g 1 * (u 0 * v 1 - v 0 * u 1) = 0 by
        linear_combination u 0 * hg1 - u 1 * hg0)).resolve_right hdet

/-- For $2 \times 2$ real matrices $A, B$, the vectors $A x$ and $B x$ are linearly independent for
all $x \in \mathbb{R}^2 \setminus \{0\}$ if and only if
$\mathrm{tr}(\mathrm{adj}(A) B)^2 - 4 \det(\mathrm{adj}(A) B) < 0$. -/
theorem forall_linearIndependent_mulVec_iff_adjugate_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x : Fin 2 → ℝ, x ≠ 0 → LinearIndependent ℝ ![A *ᵥ x, B *ᵥ x]) ↔
      (A.adjugate * B).trace ^ 2 - 4 * (A.adjugate * B).det < 0 := by
  let p : ℝ := (colPair (Aᵀ 0) (Bᵀ 0)).det
  let q : ℝ := (colPair (Aᵀ 0) (Bᵀ 1)).det + (colPair (Aᵀ 1) (Bᵀ 0)).det
  let r : ℝ := (colPair (Aᵀ 1) (Bᵀ 1)).det
  rw [← colPair_discriminant_eq_charDiscriminant_adjugate_mul]
  change (∀ x : Fin 2 → ℝ, x ≠ 0 → LinearIndependent ℝ ![A *ᵥ x, B *ᵥ x]) ↔ q ^ 2 - 4 * p * r < 0
  refine ⟨fun h ↦ ?_, fun hdisc x hx ↦ ?_⟩
  · have hp_ne : p ≠ 0 := by
      have hdet := (linearIndependent_fin_two_iff_det_colPair_ne_zero _ _).mp (h ![1, 0] e0_ne_zero)
      rw [det_colPair_mulVec_eq] at hdet; simpa [p] using hdet
    by_contra hnot; push Not at hnot
    let s : ℝ := Real.sqrt (q ^ 2 - 4 * p * r)
    have hs_sq : s ^ 2 = q ^ 2 - 4 * p * r := Real.sq_sqrt hnot
    let x : Fin 2 → ℝ := ![-q + s, 2 * p]
    have hx_ne : x ≠ 0 := fun hx0 ↦ mul_ne_zero two_ne_zero hp_ne (congrFun hx0 1)
    have hdet := (linearIndependent_fin_two_iff_det_colPair_ne_zero _ _).mp (h x hx_ne)
    rw [det_colPair_mulVec_eq] at hdet
    exact hdet (show x 0 ^ 2 * p + x 0 * x 1 * q + x 1 ^ 2 * r = 0 by
      dsimp [x]; linear_combination p * hs_sq)
  · rw [linearIndependent_fin_two_iff_det_colPair_ne_zero, det_colPair_mulVec_eq]
    change x 0 ^ 2 * p + x 0 * x 1 * q + x 1 ^ 2 * r ≠ 0
    have hp_ne : p ≠ 0 := fun hp0 ↦ by
      have hdisc' : q ^ 2 - 4 * p * r < 0 := hdisc
      rw [hp0] at hdisc'; linarith [sq_nonneg q, hdisc']
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> simp [hx0, hx1])
      rw [hx1]; simpa using mul_ne_zero (pow_ne_zero 2 hx0) hp_ne
    · intro hzero
      have hpos : 0 < -(q ^ 2 - 4 * p * r) * x 1 ^ 2 :=
        mul_pos (neg_pos.mpr hdisc) (sq_pos_of_ne_zero hx1)
      have hid : (2 * p * x 0 + q * x 1) ^ 2 + -(q ^ 2 - 4 * p * r) * x 1 ^ 2 = 0 := by
        linear_combination 4 * p * hzero
      linarith [sq_nonneg (2 * p * x 0 + q * x 1)]

/-- Spectral form of the pointwise linear-independence characterization: $A x$ and $B x$ are
linearly independent for all $x \in \mathbb{R}^2 \setminus \{0\}$ if and only if
$\mathrm{adj}(A) B$ has a nonreal complex eigenvalue. -/
theorem forall_linearIndependent_mulVec_iff_hasComplexEigenvalue_adjugate_mul
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x : Fin 2 → ℝ, x ≠ 0 → LinearIndependent ℝ ![A *ᵥ x, B *ᵥ x]) ↔
      HasComplexEigenvalue (A.adjugate * B) := by
  rw [forall_linearIndependent_mulVec_iff_adjugate_mul, hasComplexEigenvalue_iff]

/-! ### 4. Proof of Theorem 1.1 (`satisfiesLARC_iff_exists_mem_systemLieAlgebra`) -/

private def traceMulLeftLinearMap (C : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun X := (C * X).trace
  map_add' X Y := by rw [mul_add, Matrix.trace_add]
  map_smul' r X := by rw [mul_smul_comm, Matrix.trace_smul, RingHom.id_apply]

private lemma finrank_matrix_fin_two_real : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
  rw [Module.finrank_matrix]; norm_num

private lemma ker_traceMulLeftLinearMap_finrank_eq_three {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : C ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (traceMulLeftLinearMap C)) = 3 := by
  have hex : ∃ i j : Fin 2, C i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hC (Matrix.ext hall)
  rcases hex with ⟨i, j, hij⟩
  have hmem : C i j ∈ LinearMap.range (traceMulLeftLinearMap C) :=
    ⟨Matrix.single j i 1, by
      change (C * Matrix.single j i 1).trace = C i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]⟩
  have hrng_pos : 0 < Module.finrank ℝ (LinearMap.range (traceMulLeftLinearMap C)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨C i j, hmem⟩, Subtype.coe_ne_coe.mp hij⟩
  have hrng_le : Module.finrank ℝ (LinearMap.range (traceMulLeftLinearMap C)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (traceMulLeftLinearMap C))
  have hsum := LinearMap.finrank_range_add_finrank_ker (traceMulLeftLinearMap C)
  rw [finrank_matrix_fin_two_real] at hsum; omega

private def rankOneAnnihilator (x v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-v 0 * x 1, v 0 * x 0], ![-v 1 * x 1, v 1 * x 0]]

private lemma rankOneAnnihilator_mulVec_self (x v : Fin 2 → ℝ) :
    rankOneAnnihilator x v *ᵥ x = 0 := by
  ext i; fin_cases i <;> simp [rankOneAnnihilator, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

private lemma trace_mul_rankOneAnnihilator_eq_zero {C : Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2 → ℝ}
    (hx0 : C 1 0 * x 0 - C 0 0 * x 1 = 0) (hx1 : C 1 1 * x 0 - C 0 1 * x 1 = 0) (v : Fin 2 → ℝ) :
    (C * rankOneAnnihilator x v).trace = 0 := by
  simp only [rankOneAnnihilator, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination v 0 * hx0 + v 1 * hx1

private lemma rankOneAnnihilator_injective {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    Function.Injective (rankOneAnnihilator x) := by
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := fun hsq ↦ hx (by
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i; fin_cases i <;> simp [hx0, hx1])
  intro v w hvw
  have h00 : -v 0 * x 1 = -w 0 * x 1 := by
    simpa [rankOneAnnihilator] using congrFun (congrFun hvw 0) 0
  have h01 : v 0 * x 0 = w 0 * x 0 := by
    simpa [rankOneAnnihilator] using congrFun (congrFun hvw 0) 1
  have h10 : -v 1 * x 1 = -w 1 * x 1 := by
    simpa [rankOneAnnihilator] using congrFun (congrFun hvw 1) 0
  have h11 : v 1 * x 0 = w 1 * x 0 := by
    simpa [rankOneAnnihilator] using congrFun (congrFun hvw 1) 1
  ext i; fin_cases i
  · change v 0 = w 0; exact mul_right_cancel₀ hx_sq (by linear_combination x 0 * h01 - x 1 * h00)
  · change v 1 = w 1; exact mul_right_cancel₀ hx_sq (by linear_combination x 0 * h11 - x 1 * h10)

private lemma larc_exists_of_finrank_eq_two {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hLARC : SatisfiesLARC A B)
    (h2 : Module.finrank ℝ (systemLieAlgebra A B).toSubmodule = 2) :
    ∃ A' ∈ systemLieAlgebra A B, ∃ B' ∈ systemLieAlgebra A B,
      (A'.adjugate * B').trace ^ 2 - 4 * (A'.adjugate * B').det < 0 := by
  let L : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := (systemLieAlgebra A B).toSubmodule
  let b : Module.Basis (Fin 2) ℝ L := Module.finBasisOfFinrankEq ℝ L h2
  let A' : Matrix (Fin 2) (Fin 2) ℝ := (b 0).val
  let B' : Matrix (Fin 2) (Fin 2) ℝ := (b 1).val
  refine ⟨A', (b 0).property, B', (b 1).property,
    (forall_linearIndependent_mulVec_iff_adjugate_mul A' B').mp fun x hx ↦ ?_⟩
  have htop : lieEvalSubspace A B x = ⊤ := (satisfiesLARC_iff_eq_top A B).mp hLARC x hx
  have hspan_L : L ≤ Submodule.span ℝ {A', B'} := fun M hM ↦ by
    let m : L := ⟨M, hM⟩
    have hm := (b.sum_repr m).symm; rw [Fin.sum_univ_two] at hm
    rw [show M = b.repr m 0 • A' + b.repr m 1 • B' from congrArg Subtype.val hm,
      Submodule.mem_span_pair]
    exact ⟨b.repr m 0, b.repr m 1, rfl⟩
  have htop_le : (⊤ : Submodule ℝ (Fin 2 → ℝ)) ≤
      Submodule.span ℝ (Set.range ![A' *ᵥ x, B' *ᵥ x]) := by
    rw [← htop, lieEvalSubspace_def]
    refine (Submodule.map_mono hspan_L).trans ?_
    rw [Submodule.map_span]
    refine Submodule.span_mono fun _ ⟨M, hM, hMy⟩ ↦ ?_
    rcases Set.mem_insert_iff.mp hM with hMA | hMB
    · exact ⟨0, by simpa [hMA] using hMy⟩
    · exact ⟨1, by simpa [Set.mem_singleton_iff.mp hMB] using hMy⟩
  exact linearIndependent_of_top_le_span_of_card_eq_finrank htop_le (by simp)

private lemma det_ne_zero_of_larc_eq_ker {A B C : Matrix (Fin 2) (Fin 2) ℝ}
    (hLARC : SatisfiesLARC A B) (h3 : Module.finrank ℝ (systemLieAlgebra A B).toSubmodule = 3)
    (hC_ne : C ≠ 0)
    (hL_eq : (systemLieAlgebra A B).toSubmodule = LinearMap.ker (traceMulLeftLinearMap C)) :
    C.det ≠ 0 := fun hdet0 ↦ by
  let L : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := (systemLieAlgebra A B).toSubmodule
  have hex_x : ∃ x : Fin 2 → ℝ, x ≠ 0 ∧
      C 1 0 * x 0 - C 0 0 * x 1 = 0 ∧ C 1 1 * x 0 - C 0 1 * x 1 = 0 := by
    by_cases hcol0 : C 0 0 = 0 ∧ C 1 0 = 0
    · refine ⟨![C 0 1, C 1 1], fun hx0 ↦ hC_ne ?_, by simp [hcol0.1, hcol0.2], by simp; ring⟩
      ext i j; fin_cases i <;> fin_cases j
      · exact hcol0.1
      · exact congrFun hx0 0
      · exact hcol0.2
      · exact congrFun hx0 1
    · refine ⟨![C 0 0, C 1 0], fun hx0 ↦ hcol0 ⟨congrFun hx0 0, congrFun hx0 1⟩,
        by simp; ring, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [show C 0 0 * C 1 1 - C 0 1 * C 1 0 = 0 by simpa [Matrix.det_fin_two] using hdet0]
  rcases hex_x with ⟨x, hx_ne, hx_eq0, hx_eq1⟩
  let ρ : (Fin 2 → ℝ) →ₗ[ℝ] L :=
    { toFun := fun v ↦ ⟨rankOneAnnihilator x v, by
        dsimp [L]; rw [hL_eq]; exact trace_mul_rankOneAnnihilator_eq_zero hx_eq0 hx_eq1 v⟩
      map_add' := fun _ _ ↦ Subtype.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [rankOneAnnihilator] <;> ring)
      map_smul' := fun _ _ ↦ Subtype.ext (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [rankOneAnnihilator] <;> ring) }
  have hρ_inj : Function.Injective ρ := fun _ _ hvw ↦
    rankOneAnnihilator_injective hx_ne (congrArg Subtype.val hvw)
  let evL : L →ₗ[ℝ] (Fin 2 → ℝ) := (mulVecEvalLinearMap x).domRestrict L
  have hrange_le_ker : LinearMap.range ρ ≤ LinearMap.ker evL := by
    rintro _ ⟨v, rfl⟩; exact rankOneAnnihilator_mulVec_self x v
  have hrng_eq : Module.finrank ℝ (LinearMap.range ρ) = 2 := by
    rw [LinearMap.finrank_range_of_inj hρ_inj]; simp
  have hker_mono := Submodule.finrank_mono hrange_le_ker
  have hsum_ev := LinearMap.finrank_range_add_finrank_ker evL
  have hrng_ev : LinearMap.range evL = lieEvalSubspace A B x := by
    ext y; simp [evL, L, lieEvalSubspace_def]
  rw [hrng_ev, hLARC x hx_ne, h3] at hsum_ev; omega

/-- Main characterization of the Lie algebra rank condition on $\mathbb{R}^2 \setminus \{0\}$:
`SatisfiesLARC A B` holds if and only if there exist $\tilde{A}, \tilde{B} \in \mathcal{L}_{\Sigma}$
such that $\mathrm{tr}(\mathrm{adj}(\tilde{A})\tilde{B})^2 -
4 \det(\mathrm{adj}(\tilde{A})\tilde{B}) < 0$. -/
theorem satisfiesLARC_iff_exists_mem_systemLieAlgebra (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    SatisfiesLARC A B ↔
      ∃ A' ∈ systemLieAlgebra A B, ∃ B' ∈ systemLieAlgebra A B,
        (A'.adjugate * B').trace ^ 2 - 4 * (A'.adjugate * B').det < 0 := by
  refine ⟨fun hLARC ↦ ?_, fun ⟨A', hA', B', hB', hdisc⟩ x hx ↦ ?_⟩
  · let L : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := (systemLieAlgebra A B).toSubmodule
    have hL_le : Module.finrank ℝ L ≤ 4 := by
      simpa [finrank_matrix_fin_two_real] using Submodule.finrank_le L
    have hL_ge : 2 ≤ Module.finrank ℝ L := by
      have h2 := hLARC ![1, 0] e0_ne_zero
      have hmap_le := Submodule.finrank_map_le (mulVecEvalLinearMap ![1, 0]) L
      change Module.finrank ℝ (lieEvalSubspace A B ![1, 0]) ≤ Module.finrank ℝ L at hmap_le; omega
    rcases (show Module.finrank ℝ L = 2 ∨ Module.finrank ℝ L = 3 ∨ Module.finrank ℝ L = 4 by
        omega) with h2 | h3 | h4
    · exact larc_exists_of_finrank_eq_two hLARC h2
    · let b : Module.Basis (Fin 3) ℝ L := Module.finBasisOfFinrankEq ℝ L h3
      let Ψ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Fin 3 → ℝ) :=
        { toFun := fun C k ↦ (C * (b k).val).trace
          map_add' := fun _ _ ↦ by ext k; simp [add_mul, Matrix.trace_add]
          map_smul' := fun _ _ ↦ by ext k; simp [Matrix.trace_smul] }
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Ψ) := by
        have hsum := LinearMap.finrank_range_add_finrank_ker Ψ
        have hrng : Module.finrank ℝ (LinearMap.range Ψ) ≤ 3 := by
          simpa [show Module.finrank ℝ (Fin 3 → ℝ) = 3 by simp] using
            Submodule.finrank_le (LinearMap.range Ψ)
        rw [finrank_matrix_fin_two_real] at hsum; omega
      obtain ⟨⟨C, hC_ker⟩, hC_sub_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
      have hC_ne : C ≠ 0 := Subtype.coe_ne_coe.mpr hC_sub_ne
      have hΨC : Ψ C = 0 := hC_ker
      have hL_le_ker : L ≤ LinearMap.ker (traceMulLeftLinearMap C) := fun M hM ↦ by
        let m : L := ⟨M, hM⟩
        have hm := (b.sum_repr m).symm; rw [Fin.sum_univ_three] at hm
        have hM_eq : M = b.repr m 0 • (b 0).val + b.repr m 1 • (b 1).val +
            b.repr m 2 • (b 2).val := by simpa [add_assoc] using congrArg Subtype.val hm
        change (C * M).trace = 0; rw [hM_eq]
        simp [mul_add, Matrix.trace_add, Matrix.trace_smul,
          show (C * (b 0).val).trace = 0 from congrFun hΨC 0,
          show (C * (b 1).val).trace = 0 from congrFun hΨC 1,
          show (C * (b 2).val).trace = 0 from congrFun hΨC 2]
      have hL_eq_ker : L = LinearMap.ker (traceMulLeftLinearMap C) :=
        Submodule.eq_of_le_of_finrank_eq hL_le_ker
          (h3.trans (ker_traceMulLeftLinearMap_finrank_eq_three hC_ne).symm)
      have hC_det : C.det ≠ 0 := det_ne_zero_of_larc_eq_ker hLARC h3 hC_ne hL_eq_ker
      let E₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
      let E₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
      let A' : Matrix (Fin 2) (Fin 2) ℝ := C.adjugate * E₁
      let B' : Matrix (Fin 2) (Fin 2) ℝ := C.adjugate * E₂
      have hA'_mem : A' ∈ systemLieAlgebra A B := by
        change A' ∈ L; rw [hL_eq_ker]; change (C * (C.adjugate * E₁)).trace = 0
        rw [← mul_assoc, Matrix.mul_adjugate, smul_mul_assoc, one_mul, Matrix.trace_smul]
        simp [E₁, Matrix.trace, Fin.sum_univ_two]
      have hB'_mem : B' ∈ systemLieAlgebra A B := by
        change B' ∈ L; rw [hL_eq_ker]; change (C * (C.adjugate * E₂)).trace = 0
        rw [← mul_assoc, Matrix.mul_adjugate, smul_mul_assoc, one_mul, Matrix.trace_smul]
        simp [E₂, Matrix.trace, Fin.sum_univ_two]
      refine ⟨A', hA'_mem, B', hB'_mem, ?_⟩
      have hdisc_A'B' :
          (A'.adjugate * B').trace ^ 2 - 4 * (A'.adjugate * B').det = -4 * C.det ^ 2 := by
        simp [A', B', E₁, E₂, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
          Fin.sum_univ_two]; ring
      rw [hdisc_A'B']; linarith [sq_pos_of_ne_zero hC_det]
    · have hL_top : L = ⊤ :=
        Submodule.eq_top_of_finrank_eq (h4.trans finrank_matrix_fin_two_real.symm)
      have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ systemLieAlgebra A B := by
        change (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ L; rw [hL_top]; trivial
      have hJ_mem : rotScaleMatrix 0 1 ∈ systemLieAlgebra A B := by
        change rotScaleMatrix 0 1 ∈ L; rw [hL_top]; trivial
      refine ⟨1, h1_mem, rotScaleMatrix 0 1, hJ_mem, ?_⟩
      simp [rotScaleMatrix, Matrix.adjugate_one, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  · have hli := (forall_linearIndependent_mulVec_iff_adjugate_mul A' B').mpr hdisc x hx
    have hspan_le :
        Submodule.span ℝ (Set.range ![A' *ᵥ x, B' *ᵥ x]) ≤ lieEvalSubspace A B x := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      · exact mem_lieEvalSubspace_iff.mpr ⟨A', hA', rfl⟩
      · exact mem_lieEvalSubspace_iff.mpr ⟨B', hB', rfl⟩
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![A' *ᵥ x, B' *ᵥ x])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hmono := Submodule.finrank_mono hspan_le
    have hle : Module.finrank ℝ (lieEvalSubspace A B x) ≤ 2 := by
      simpa [show Module.finrank ℝ (Fin 2 → ℝ) = 2 by simp] using
        Submodule.finrank_le (lieEvalSubspace A B x)
    omega

/-- Spectral characterization of the Lie algebra rank condition on $\mathbb{R}^2 \setminus \{0\}$
(Theorem 1.1, spectral form): `SatisfiesLARC A B` holds if and only if there exist
$\tilde{A}, \tilde{B} \in \mathcal{L}_{\Sigma}$ such that $\mathrm{adj}(\tilde{A})\tilde{B}$
has a nonreal complex eigenvalue. -/
theorem satisfiesLARC_iff_exists_mem_systemLieAlgebra_hasComplexEigenvalue
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    SatisfiesLARC A B ↔
      ∃ A' ∈ systemLieAlgebra A B, ∃ B' ∈ systemLieAlgebra A B,
        HasComplexEigenvalue (A'.adjugate * B') := by
  simp_rw [hasComplexEigenvalue_iff]
  exact satisfiesLARC_iff_exists_mem_systemLieAlgebra A B

/-! ### 5. Observation 2.1: commutator-determinant sufficient conditions -/

/-- Orthogonality identity $\mathrm{tr}(\mathrm{adj}(A) [A, B]) = 0$ on
$\mathfrak{gl}(2, \mathbb{R})$. -/
theorem trace_adjugate_mul_lie_eq_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.adjugate * ⁅A, B⁆).trace = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_sub, Matrix.trace_sub]
  rw [← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul, ← mul_assoc,
    Matrix.trace_mul_comm (A.adjugate * B) A, ← mul_assoc, Matrix.mul_adjugate, smul_mul_assoc,
    one_mul, sub_self]

/-- Characteristic discriminant of $\mathrm{adj}(A)[A, B]$:
$\mathrm{tr}(\mathrm{adj}(A)[A, B])^2 - 4 \det(\mathrm{adj}(A)[A, B]) = -4 \det(A) \det([A, B])$. -/
theorem disc_adjugate_mul_lie_eq (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.adjugate * ⁅A, B⁆).trace ^ 2 - 4 * (A.adjugate * ⁅A, B⁆).det =
      -4 * A.det * ⁅A, B⁆.det := by
  rw [trace_adjugate_mul_lie_eq_zero, Matrix.det_mul, Matrix.det_adjugate, Fintype.card_fin]
  simp; ring

/-- For $2 \times 2$ real matrices $A, B$, the vectors $A x$ and $[A, B] x$ are linearly
independent for all $x \in \mathbb{R}^2 \setminus \{0\}$ if and only if
$0 < \det(A) \det([A, B])$. -/
theorem forall_linearIndependent_mulVec_lie_iff (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x : Fin 2 → ℝ, x ≠ 0 → LinearIndependent ℝ ![A *ᵥ x, ⁅A, B⁆ *ᵥ x]) ↔
      0 < A.det * ⁅A, B⁆.det := by
  rw [forall_linearIndependent_mulVec_iff_adjugate_mul, disc_adjugate_mul_lie_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit sufficient conditions for the planar Lie algebra rank condition: `SatisfiesLARC A B`
holds whenever $\mathrm{tr}(\mathrm{adj}(A) B)^2 - 4 \det(\mathrm{adj}(A) B) < 0$,
$\det(A)\det([A, B]) > 0$, or $\det(B)\det([A, B]) > 0$. -/
theorem satisfiesLARC_of_adjugate_or_det_lie {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h : (A.adjugate * B).trace ^ 2 - 4 * (A.adjugate * B).det < 0 ∨
      (0 < A.det * ⁅A, B⁆.det ∨ 0 < B.det * ⁅A, B⁆.det)) :
    SatisfiesLARC A B := by
  rw [satisfiesLARC_iff_exists_mem_systemLieAlgebra]
  rcases h with hAB | hA | hB
  · exact ⟨A, mem_systemLieAlgebra_left A B, B, mem_systemLieAlgebra_right A B, hAB⟩
  · exact ⟨A, mem_systemLieAlgebra_left A B, ⁅A, B⁆, mem_systemLieAlgebra_lie A B, by
      rw [disc_adjugate_mul_lie_eq]; linarith⟩
  · refine ⟨B, mem_systemLieAlgebra_right A B, ⁅A, B⁆, mem_systemLieAlgebra_lie A B, ?_⟩
    have htr : (B.adjugate * ⁅A, B⁆).trace = 0 := by
      rw [(lie_skew A B).symm, mul_neg, Matrix.trace_neg, trace_adjugate_mul_lie_eq_zero, neg_zero]
    have hdet : (B.adjugate * ⁅A, B⁆).det = B.det * ⁅A, B⁆.det := by
      rw [Matrix.det_mul, Matrix.det_adjugate, Fintype.card_fin]; simp
    rw [htr, hdet]; linarith

/-! ### 6. Concrete planar systems (Examples 2.1, 2.2, and 2.3) -/

/-- Drift matrix $A = \begin{pmatrix} -1 & 1 \\ 0 & 1 \end{pmatrix}$ of the first planar bilinear
benchmark system. -/
def example21A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, 1]]

/-- Control matrix $B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ of the first planar
bilinear benchmark system. -/
def example21B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]

theorem example21_disc_adjugate_mul :
    (example21A.adjugate * example21B).trace ^ 2 - 4 * (example21A.adjugate * example21B).det =
      5 := by
  norm_num [example21A, example21B, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem example21_det_mul_det_lie : example21A.det * ⁅example21A, example21B⁆.det = 5 := by
  norm_num [example21A, example21B, LieRing.of_associative_ring_bracket, Matrix.det_fin_two,
    Matrix.vecMul, dotProduct]

theorem example21_satisfiesLARC : SatisfiesLARC example21A example21B :=
  satisfiesLARC_of_adjugate_or_det_lie
    (Or.inr (Or.inl (by rw [example21_det_mul_det_lie]; norm_num)))

/-- Drift matrix $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ of the second planar bilinear
benchmark system requiring iterated Lie brackets. -/
def example22A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]

/-- Control matrix $B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ of the second planar
bilinear benchmark system requiring iterated Lie brackets. -/
def example22B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]

private lemma eval_disc_example22 {X Y : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (h : charDiscriminant (X.adjugate * Y) = c) :
    (X.adjugate * Y).trace ^ 2 - 4 * (X.adjugate * Y).det = c := h

theorem example22_disc_A_B :
    (example22A.adjugate * example22B).trace ^ 2 - 4 * (example22A.adjugate * example22B).det =
      0 :=
  eval_disc_example22 (by norm_num [charDiscriminant, example22A, example22B,
    Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.vecMul,
    dotProduct])

theorem example22_disc_A_lieAB :
    (example22A.adjugate * ⁅example22A, example22B⁆).trace ^ 2 -
      4 * (example22A.adjugate * ⁅example22A, example22B⁆).det = 0 :=
  eval_disc_example22 (by norm_num [charDiscriminant, example22A, example22B,
    LieRing.of_associative_ring_bracket, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct])

theorem example22_disc_B_lieAB :
    (example22B.adjugate * ⁅example22A, example22B⁆).trace ^ 2 -
      4 * (example22B.adjugate * ⁅example22A, example22B⁆).det = 4 :=
  eval_disc_example22 (by norm_num [charDiscriminant, example22A, example22B,
    LieRing.of_associative_ring_bracket, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct])

theorem example22_disc_A_lieA_lieAB :
    (example22A.adjugate * ⁅example22A, ⁅example22A, example22B⁆⁆).trace ^ 2 -
      4 * (example22A.adjugate * ⁅example22A, ⁅example22A, example22B⁆⁆).det = 0 :=
  eval_disc_example22 (by norm_num [charDiscriminant, example22A, example22B,
    LieRing.of_associative_ring_bracket, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct])

theorem example22_disc_B_lieA_lieAB :
    (example22B.adjugate * ⁅example22A, ⁅example22A, example22B⁆⁆).trace ^ 2 -
      4 * (example22B.adjugate * ⁅example22A, ⁅example22A, example22B⁆⁆).det = 0 :=
  eval_disc_example22 (by norm_num [charDiscriminant, example22A, example22B,
    LieRing.of_associative_ring_bracket, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct])

theorem example22_disc_A_lieB_lieAB :
    (example22A.adjugate * ⁅example22B, ⁅example22A, example22B⁆⁆).trace ^ 2 -
      4 * (example22A.adjugate * ⁅example22B, ⁅example22A, example22B⁆⁆).det = 4 :=
  eval_disc_example22 (by norm_num [charDiscriminant, example22A, example22B,
    LieRing.of_associative_ring_bracket, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct])

theorem example22_disc_B_lieB_lieAB :
    (example22B.adjugate * ⁅example22B, ⁅example22A, example22B⁆⁆).trace ^ 2 -
      4 * (example22B.adjugate * ⁅example22B, ⁅example22A, example22B⁆⁆).det = 16 :=
  eval_disc_example22 (by norm_num [charDiscriminant, example22A, example22B,
    LieRing.of_associative_ring_bracket, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct])

theorem example22_disc_lieAB_lieA_lieAB :
    (⁅example22A, example22B⁆.adjugate * ⁅example22A, ⁅example22A, example22B⁆⁆).trace ^ 2 -
      4 * (⁅example22A, example22B⁆.adjugate * ⁅example22A, ⁅example22A, example22B⁆⁆).det = 4 :=
  eval_disc_example22 (by norm_num [charDiscriminant, example22A, example22B,
    LieRing.of_associative_ring_bracket, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct])

theorem example22_disc_lieAB_lieB_lieAB :
    (⁅example22A, example22B⁆.adjugate * ⁅example22B, ⁅example22A, example22B⁆⁆).trace ^ 2 -
      4 * (⁅example22A, example22B⁆.adjugate * ⁅example22B, ⁅example22A, example22B⁆⁆).det = -16 :=
  eval_disc_example22 (by norm_num [charDiscriminant, example22A, example22B,
    LieRing.of_associative_ring_bracket, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct])

theorem example22_linearIndependent_iterated_lie (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    LinearIndependent ℝ
      ![⁅example22A, example22B⁆ *ᵥ x, ⁅example22B, ⁅example22A, example22B⁆⁆ *ᵥ x] :=
  (forall_linearIndependent_mulVec_iff_adjugate_mul _ _).mpr
    (by rw [example22_disc_lieAB_lieB_lieAB]; norm_num) x hx

theorem example22_satisfiesLARC : SatisfiesLARC example22A example22B := by
  rw [satisfiesLARC_iff_exists_mem_systemLieAlgebra]
  have hAB : ⁅example22A, example22B⁆ ∈ systemLieAlgebra example22A example22B :=
    mem_systemLieAlgebra_lie example22A example22B
  have hBAB : ⁅example22B, ⁅example22A, example22B⁆⁆ ∈ systemLieAlgebra example22A example22B :=
    (systemLieAlgebra example22A example22B).lie_mem
      (mem_systemLieAlgebra_right example22A example22B) hAB
  exact ⟨_, hAB, _, hBAB, by rw [example22_disc_lieAB_lieB_lieAB]; norm_num⟩

/-- Drift matrix $A = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ of the commuting upper
unipotent planar bilinear system failing the Lie algebra rank condition. -/
def example23A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]

/-- Control matrix $B = \begin{pmatrix} 2 & 3 \\ 0 & 2 \end{pmatrix}$ of the commuting upper
unipotent planar bilinear system failing the Lie algebra rank condition. -/
def example23B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3], ![0, 2]]

theorem example23_lie_eq_zero : ⁅example23A, example23B⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [example23A, example23B, Matrix.vecMul,
    dotProduct]

theorem example23_disc_adjugate_mul :
    (example23A.adjugate * example23B).trace ^ 2 - 4 * (example23A.adjugate * example23B).det =
      0 := by
  norm_num [example23A, example23B, Matrix.adjugate_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem example23_finrank_lieEvalSubspace_e0 :
    Module.finrank ℝ (lieEvalSubspace example23A example23B ![1, 0]) = 1 := by
  have heq : lieEvalSubspace example23A example23B ![1, 0] =
      Submodule.span ℝ {(![1, 0] : Fin 2 → ℝ)} := by
    rw [lieEvalSubspace_def, toSubmodule_systemLieAlgebra_of_lie_eq_zero example23_lie_eq_zero,
      Submodule.map_span]
    have hA : mulVecEvalLinearMap (![1, 0] : Fin 2 → ℝ) example23A = ![1, 0] := by
      ext i; fin_cases i <;> simp [example23A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hB : mulVecEvalLinearMap (![1, 0] : Fin 2 → ℝ) example23B =
        (2 : ℝ) • (![1, 0] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp [example23B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨M, hM, hMy⟩ ↦ ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.subset_span ⟨example23A, Set.mem_insert _ _, hA⟩))
    rcases Set.mem_insert_iff.mp hM with hMA | hMB
    · rw [← hMy, hMA, hA]; exact Submodule.subset_span (Set.mem_singleton _)
    · rw [← hMy, Set.mem_singleton_iff.mp hMB, hB]
      exact Submodule.smul_mem _ 2 (Submodule.subset_span (Set.mem_singleton _))
  rw [heq, finrank_span_singleton e0_ne_zero]

theorem example23_not_satisfiesLARC : ¬ SatisfiesLARC example23A example23B := fun hLARC ↦ by
  have h2 := hLARC ![1, 0] e0_ne_zero
  rw [example23_finrank_lieEvalSubspace_e0] at h2; norm_num at h2

end Papers.arxiv_2506_02428
