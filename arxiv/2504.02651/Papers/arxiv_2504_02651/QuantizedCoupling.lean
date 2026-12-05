module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristan Temme, Pawel Wocjan, "Quantized
   Markov Chain Couplings that Prepare Qsamples", arXiv:2504.02651 (v1),
   https://arxiv.org/abs/2504.02651, DOI: https://doi.org/10.22331/q-2025-12-18-1951. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2504_02651.MarkovCoupling
public import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Quantized Markov Chain Couplings, Vectorization, Trace Preservation, and Qsample Fixed Points

This module formalizes Section 3 (Definition 6, Equations 22–28, and Lemmas 7–8) of Kristan Temme
and Pawel Wocjan, *Quantized Markov Chain Couplings that Prepare Qsamples* (`arXiv:2504.02651v1`):
qsample state vectors and density matrices (`qsampleVec`, `qsampleProj`, `qsampleOrthProj`),
all-ones and stationary vectors and projectors (`allOnesVec`, `allOnesProj`, `stationaryVec`,
`stationaryProj`), diagonal stationary scaling matrices (`stationaryDiag`, `stationarySqrtDiag`,
`stationaryInvSqrtDiag`), raw and quantized coupling superoperators (`rawCouplingDual`,
`rawCouplingMap`, `quantizedCouplingDual`, `quantizedCoupling`), Hilbert-Schmidt trace duality,
column-stacking vectorization identities, trace preservation (`quantizedCouplingDual_one`,
`trace_quantizedCoupling`), and the qsample fixed-point theorem (`quantizedCoupling_qsampleProj`).

## Main declarations

- `Papers.«arxiv-2504.02651».qsampleVec`, `Papers.«arxiv-2504.02651».qsampleProj`,
  `Papers.«arxiv-2504.02651».qsampleOrthProj`, `Papers.«arxiv-2504.02651».allOnesVec`,
  `Papers.«arxiv-2504.02651».allOnesProj`, `Papers.«arxiv-2504.02651».stationaryVec`,
  `Papers.«arxiv-2504.02651».stationaryProj`, `Papers.«arxiv-2504.02651».stationaryDiag`,
  `Papers.«arxiv-2504.02651».stationarySqrtDiag`,
  `Papers.«arxiv-2504.02651».stationaryInvSqrtDiag`,
  `Papers.«arxiv-2504.02651».isDensityMatrix_qsampleProj`
- `Papers.«arxiv-2504.02651».rawCouplingDual`, `Papers.«arxiv-2504.02651».rawCouplingMap`,
  `Papers.«arxiv-2504.02651».trace_rawCouplingDual_mul`,
  `Papers.«arxiv-2504.02651».rawCouplingDual_comp`, `Papers.«arxiv-2504.02651».rawCouplingDual_pow`,
  `Papers.«arxiv-2504.02651».rawCouplingMap_pow`,
  `Papers.«arxiv-2504.02651».quantizedCouplingDual`, `Papers.«arxiv-2504.02651».quantizedCoupling`,
  `Papers.«arxiv-2504.02651».trace_quantizedCouplingDual_mul`,
  `Papers.«arxiv-2504.02651».quantizedCouplingDual_pow_apply`,
  `Papers.«arxiv-2504.02651».quantizedCoupling_pow_apply`,
  `Papers.«arxiv-2504.02651».vec_mul_mul`, `Papers.«arxiv-2504.02651».vec_rawCouplingDual`,
  `Papers.«arxiv-2504.02651».vec_quantizedCouplingDual`
- `Papers.«arxiv-2504.02651».rawCouplingDual_stationaryDiag`,
  `Papers.«arxiv-2504.02651».quantizedCouplingDual_one`,
  `Papers.«arxiv-2504.02651».trace_quantizedCoupling`,
  `Papers.«arxiv-2504.02651».rawCouplingMap_allOnesProj`,
  `Papers.«arxiv-2504.02651».quantizedCoupling_qsampleProj`,
  `Papers.«arxiv-2504.02651».quantizedCoupling_pow_qsampleProj`

## Source correspondence

- `quantum_journal_version.tex`:
  - Section 1, Equation 2 (lines 90–100): `qsampleVec`, `qsampleProj`, `qsampleOrthProj`,
    `isDensityMatrix_qsampleProj`.
  - Section 3 (`\label{sec:quantion_couplings}`, Definition 6, Equations 22–28, Lemmas 7–8,
    lines 342–488): `stationaryDiag`, `stationarySqrtDiag`, `stationaryInvSqrtDiag`,
    `rawCouplingDual`, `rawCouplingMap`, `quantizedCouplingDual`, `quantizedCoupling`,
    `vec_mul_mul`, `vec_rawCouplingDual`, `vec_quantizedCouplingDual`,
    `rawCouplingDual_stationaryDiag`, `quantizedCouplingDual_one`, `trace_quantizedCoupling`,
    `rawCouplingMap_allOnesProj`, `quantizedCoupling_qsampleProj`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02651

open Matrix Finset ProbabilityTheory
open scoped BigOperators ComplexOrder Kronecker Matrix

variable {Ω : Type*}

/-! ### 1. Qsample states, projectors, and diagonal stationary scaling matrices -/

/-- The coherent qsample state vector
$|\sqrt{\pi}\rangle = \sum_{x \in \Omega} \sqrt{\pi_x} |x\rangle$
in $\mathbb{C}^\Omega$ associated to $\pi : \Omega \to \mathbb{R}$. -/
noncomputable def qsampleVec (π : Ω → ℝ) : Ω → ℂ := fun x ↦ (√(π x) : ℂ)
/-- Definitional unfolding of `qsampleVec`. -/
lemma qsampleVec_def (π : Ω → ℝ) : qsampleVec π = fun x ↦ (√(π x) : ℂ) := rfl
/-- Coordinate evaluation of `qsampleVec`. -/
@[simp, grind =]
lemma qsampleVec_apply (π : Ω → ℝ) (x : Ω) : qsampleVec π x = (√(π x) : ℂ) := rfl
/-- The qsample state vector has real entries and is invariant under `star`. -/
@[simp, grind =]
lemma star_qsampleVec (π : Ω → ℝ) : star (qsampleVec π) = qsampleVec π := by
  ext x; simp [qsampleVec]

/-- The all-ones vector $|e\rangle = \sum_{x \in \Omega} |x\rangle$ in $\mathbb{C}^\Omega$. -/
def allOnesVec : Ω → ℂ := fun _ ↦ 1
/-- Definitional unfolding of `allOnesVec`. -/
lemma allOnesVec_def : (allOnesVec : Ω → ℂ) = fun _ ↦ 1 := rfl
/-- Coordinate evaluation of `allOnesVec`. -/
@[simp, grind =]
lemma allOnesVec_apply (x : Ω) : (allOnesVec : Ω → ℂ) x = 1 := rfl
/-- The all-ones vector is invariant under `star`. -/
@[simp, grind =]
lemma star_allOnesVec : star (allOnesVec : Ω → ℂ) = allOnesVec := by
  ext x; simp [allOnesVec]

/-- The rank-one qsample projector $Q = |\sqrt{\pi}\rangle\langle\sqrt{\pi}|$. -/
noncomputable def qsampleProj (π : Ω → ℝ) : Matrix Ω Ω ℂ :=
  Matrix.vecMulVec (qsampleVec π) (star (qsampleVec π))
/-- Definitional unfolding of `qsampleProj`. -/
lemma qsampleProj_def (π : Ω → ℝ) :
    qsampleProj π = Matrix.vecMulVec (qsampleVec π) (star (qsampleVec π)) := rfl
/-- Entrywise evaluation of `qsampleProj`: $Q_{x, y} = \sqrt{\pi_x}\sqrt{\pi_y}$. -/
@[simp, grind =]
lemma qsampleProj_apply (π : Ω → ℝ) (x y : Ω) :
    qsampleProj π x y = (√(π x) : ℂ) * (√(π y) : ℂ) := by
  simp [qsampleProj, vecMulVec_apply]

/-- The complementary projector $Q^\perp = I - |\sqrt{\pi}\rangle\langle\sqrt{\pi}|$. -/
noncomputable def qsampleOrthProj [DecidableEq Ω] (π : Ω → ℝ) : Matrix Ω Ω ℂ :=
  1 - qsampleProj π
/-- Definitional unfolding of `qsampleOrthProj`. -/
lemma qsampleOrthProj_def [DecidableEq Ω] (π : Ω → ℝ) :
    qsampleOrthProj π = 1 - qsampleProj π := rfl
/-- Entrywise evaluation of `qsampleOrthProj`. -/
@[simp, grind =]
lemma qsampleOrthProj_apply [DecidableEq Ω] (π : Ω → ℝ) (x y : Ω) :
    qsampleOrthProj π x y = (1 : Matrix Ω Ω ℂ) x y - (√(π x) : ℂ) * (√(π y) : ℂ) := by
  simp [qsampleOrthProj]

/-- The rank-one all-ones matrix $|e\rangle\langle e| \in \mathbb{C}^{\Omega \times \Omega}$. -/
def allOnesProj : Matrix Ω Ω ℂ :=
  Matrix.vecMulVec allOnesVec (star allOnesVec)
/-- Definitional unfolding of `allOnesProj`. -/
lemma allOnesProj_def :
    (allOnesProj : Matrix Ω Ω ℂ) = Matrix.vecMulVec allOnesVec (star allOnesVec) := rfl
/-- Every entry of `allOnesProj` is $1$. -/
@[simp, grind =]
lemma allOnesProj_apply (x y : Ω) : (allOnesProj : Matrix Ω Ω ℂ) x y = 1 := by
  simp [allOnesProj, vecMulVec_apply]

/-- The complex-valued stationary distribution vector
$|\pi\rangle = \sum_{x \in \Omega} \pi_x |x\rangle$. -/
def stationaryVec (π : Ω → ℝ) : Ω → ℂ := fun x ↦ (π x : ℂ)
/-- Definitional unfolding of `stationaryVec`. -/
lemma stationaryVec_def (π : Ω → ℝ) : stationaryVec π = fun x ↦ (π x : ℂ) := rfl
/-- Coordinate evaluation of `stationaryVec`. -/
@[simp, grind =]
lemma stationaryVec_apply (π : Ω → ℝ) (x : Ω) : stationaryVec π x = (π x : ℂ) := rfl
/-- The vector `stationaryVec π` has real entries and is invariant under `star`. -/
@[simp, grind =]
lemma star_stationaryVec (π : Ω → ℝ) : star (stationaryVec π) = stationaryVec π := by
  ext x; simp [stationaryVec]

/-- The outer product $|\pi\rangle\langle\pi| \in \mathbb{C}^{\Omega \times \Omega}$. -/
def stationaryProj (π : Ω → ℝ) : Matrix Ω Ω ℂ :=
  Matrix.vecMulVec (stationaryVec π) (star (stationaryVec π))
/-- Definitional unfolding of `stationaryProj`. -/
lemma stationaryProj_def (π : Ω → ℝ) :
    stationaryProj π = Matrix.vecMulVec (stationaryVec π) (star (stationaryVec π)) := rfl
/-- Entrywise evaluation of `stationaryProj`: $(|\pi\rangle\langle\pi|)_{x, y} = \pi_x \pi_y$. -/
@[simp, grind =]
lemma stationaryProj_apply (π : Ω → ℝ) (x y : Ω) :
    stationaryProj π x y = (π x : ℂ) * (π y : ℂ) := by
  simp [stationaryProj, vecMulVec_apply]

/-- The diagonal matrix $D = \mathrm{diag}(\pi_x : x \in \Omega)$. -/
def stationaryDiag [DecidableEq Ω] (π : Ω → ℝ) : Matrix Ω Ω ℂ :=
  Matrix.diagonal fun x ↦ (π x : ℂ)
/-- Definitional unfolding of `stationaryDiag`. -/
lemma stationaryDiag_def [DecidableEq Ω] (π : Ω → ℝ) :
    stationaryDiag π = Matrix.diagonal fun x ↦ (π x : ℂ) := rfl
/-- Entrywise evaluation of `stationaryDiag`. -/
@[simp, grind =]
lemma stationaryDiag_apply [DecidableEq Ω] (π : Ω → ℝ) (x y : Ω) :
    stationaryDiag π x y = if x = y then (π x : ℂ) else 0 := rfl

/-- The diagonal square-root matrix $D^{1/2} = \mathrm{diag}(\sqrt{\pi_x} : x \in \Omega)$. -/
noncomputable def stationarySqrtDiag [DecidableEq Ω] (π : Ω → ℝ) : Matrix Ω Ω ℂ :=
  Matrix.diagonal fun x ↦ (√(π x) : ℂ)
/-- Definitional unfolding of `stationarySqrtDiag`. -/
lemma stationarySqrtDiag_def [DecidableEq Ω] (π : Ω → ℝ) :
    stationarySqrtDiag π = Matrix.diagonal fun x ↦ (√(π x) : ℂ) := rfl
/-- Entrywise evaluation of `stationarySqrtDiag`. -/
@[simp, grind =]
lemma stationarySqrtDiag_apply [DecidableEq Ω] (π : Ω → ℝ) (x y : Ω) :
    stationarySqrtDiag π x y = if x = y then (√(π x) : ℂ) else 0 := rfl

/-- The diagonal inverse-square-root matrix
$D^{-1/2} = \mathrm{diag}((\sqrt{\pi_x})^{-1} : x \in \Omega)$. -/
noncomputable def stationaryInvSqrtDiag [DecidableEq Ω] (π : Ω → ℝ) : Matrix Ω Ω ℂ :=
  Matrix.diagonal fun x ↦ ((√(π x))⁻¹ : ℂ)
/-- Definitional unfolding of `stationaryInvSqrtDiag`. -/
lemma stationaryInvSqrtDiag_def [DecidableEq Ω] (π : Ω → ℝ) :
    stationaryInvSqrtDiag π = Matrix.diagonal fun x ↦ ((√(π x))⁻¹ : ℂ) := rfl
/-- Entrywise evaluation of `stationaryInvSqrtDiag`. -/
@[simp, grind =]
lemma stationaryInvSqrtDiag_apply [DecidableEq Ω] (π : Ω → ℝ) (x y : Ω) :
    stationaryInvSqrtDiag π x y = if x = y then ((√(π x))⁻¹ : ℂ) else 0 := rfl

/-- The diagonal matrix $D = \mathrm{diag}(\pi)$ is equal to its transpose. -/
@[simp, grind =]
lemma transpose_stationaryDiag [DecidableEq Ω] (π : Ω → ℝ) :
    (stationaryDiag π)ᵀ = stationaryDiag π := diagonal_transpose _
/-- The diagonal matrix $D^{1/2}$ is equal to its transpose. -/
@[simp, grind =]
lemma transpose_stationarySqrtDiag [DecidableEq Ω] (π : Ω → ℝ) :
    (stationarySqrtDiag π)ᵀ = stationarySqrtDiag π := diagonal_transpose _
/-- The diagonal matrix $D^{-1/2}$ is equal to its transpose. -/
@[simp, grind =]
lemma transpose_stationaryInvSqrtDiag [DecidableEq Ω] (π : Ω → ℝ) :
    (stationaryInvSqrtDiag π)ᵀ = stationaryInvSqrtDiag π := diagonal_transpose _

/-- The diagonal matrix $D = \mathrm{diag}(\pi)$ is Hermitian. -/
@[simp, grind =]
lemma conjTranspose_stationaryDiag [DecidableEq Ω] (π : Ω → ℝ) :
    (stationaryDiag π)ᴴ = stationaryDiag π := by
  rw [stationaryDiag, diagonal_conjTranspose]; congr 1; ext x; simp
/-- The diagonal matrix $D^{1/2}$ is Hermitian. -/
@[simp, grind =]
lemma conjTranspose_stationarySqrtDiag [DecidableEq Ω] (π : Ω → ℝ) :
    (stationarySqrtDiag π)ᴴ = stationarySqrtDiag π := by
  rw [stationarySqrtDiag, diagonal_conjTranspose]; congr 1; ext x; simp
/-- The diagonal matrix $D^{-1/2}$ is Hermitian. -/
@[simp, grind =]
lemma conjTranspose_stationaryInvSqrtDiag [DecidableEq Ω] (π : Ω → ℝ) :
    (stationaryInvSqrtDiag π)ᴴ = stationaryInvSqrtDiag π := by
  rw [stationaryInvSqrtDiag, diagonal_conjTranspose]; congr 1; ext x; simp

/-- For a nonnegative vector $\pi$, $D^{1/2} D^{1/2} = D$. -/
lemma stationarySqrtDiag_mul_self [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : ∀ x, 0 ≤ π x) :
    stationarySqrtDiag π * stationarySqrtDiag π = stationaryDiag π := by
  rw [stationarySqrtDiag, diagonal_mul_diagonal, stationaryDiag]
  congr 1; ext x; exact_mod_cast Real.mul_self_sqrt (hπ x)

/-- For a strictly positive probability distribution $\pi$, $D^{1/2} D^{-1/2} = I$. -/
lemma stationarySqrtDiag_mul_invSqrtDiag [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : IsPositiveProbDist π) :
    stationarySqrtDiag π * stationaryInvSqrtDiag π = 1 := by
  rw [stationarySqrtDiag, stationaryInvSqrtDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext x
  have hne : (√(π x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hπ.pos x))
  exact mul_inv_cancel₀ hne

/-- For a strictly positive probability distribution $\pi$, $D^{-1/2} D^{1/2} = I$. -/
lemma stationaryInvSqrtDiag_mul_sqrtDiag [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : IsPositiveProbDist π) :
    stationaryInvSqrtDiag π * stationarySqrtDiag π = 1 := by
  rw [stationaryInvSqrtDiag, stationarySqrtDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext x
  have hne : (√(π x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hπ.pos x))
  exact inv_mul_cancel₀ hne

/-- Acting with $D^{1/2}$ on the all-ones vector $|e\rangle$ produces $|\sqrt{\pi}\rangle$. -/
lemma stationarySqrtDiag_mulVec_allOnesVec [Fintype Ω] [DecidableEq Ω] (π : Ω → ℝ) :
    stationarySqrtDiag π *ᵥ allOnesVec = qsampleVec π := by
  ext x; simp [stationarySqrtDiag, mulVec_diagonal]

/-- Acting with $D^{1/2}$ on $|\sqrt{\pi}\rangle$ produces $|\pi\rangle$ when $\pi \ge 0$. -/
lemma stationarySqrtDiag_mulVec_qsampleVec [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : ∀ x, 0 ≤ π x) :
    stationarySqrtDiag π *ᵥ qsampleVec π = stationaryVec π := by
  ext x
  simp only [stationarySqrtDiag, mulVec_diagonal, qsampleVec_apply, stationaryVec_apply]
  exact_mod_cast Real.mul_self_sqrt (hπ x)

/-- Conjugating $|e\rangle\langle e|$ by $D^{1/2}$ yields the qsample projector
$|\sqrt{\pi}\rangle\langle\sqrt{\pi}|$. -/
lemma stationarySqrtDiag_mul_allOnesProj_mul [Fintype Ω] [DecidableEq Ω] (π : Ω → ℝ) :
    stationarySqrtDiag π * allOnesProj * stationarySqrtDiag π = qsampleProj π := by
  ext x y
  rw [stationarySqrtDiag, Matrix.mul_diagonal, Matrix.diagonal_mul,
    allOnesProj_apply, qsampleProj_apply, mul_one]

/-- Conjugating $|\sqrt{\pi}\rangle\langle\sqrt{\pi}|$ by $D^{-1/2}$ yields $|e\rangle\langle e|$
when $\pi$ is strictly positive. -/
lemma stationaryInvSqrtDiag_mul_qsampleProj_mul [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : IsPositiveProbDist π) :
    stationaryInvSqrtDiag π * qsampleProj π * stationaryInvSqrtDiag π = allOnesProj := by
  rw [← stationarySqrtDiag_mul_allOnesProj_mul π]
  calc
    stationaryInvSqrtDiag π *
        (stationarySqrtDiag π * allOnesProj * stationarySqrtDiag π) *
        stationaryInvSqrtDiag π
        = (stationaryInvSqrtDiag π * stationarySqrtDiag π) * allOnesProj *
          (stationarySqrtDiag π * stationaryInvSqrtDiag π) := by
          simp only [Matrix.mul_assoc]
    _ = allOnesProj := by
          rw [stationaryInvSqrtDiag_mul_sqrtDiag hπ, stationarySqrtDiag_mul_invSqrtDiag hπ,
            Matrix.one_mul, Matrix.mul_one]

/-- Conjugating $|\sqrt{\pi}\rangle\langle\sqrt{\pi}|$ by $D^{1/2}$ yields $|\pi\rangle\langle\pi|$
when $\pi \ge 0$. -/
lemma stationarySqrtDiag_mul_qsampleProj_mul [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : ∀ x, 0 ≤ π x) :
    stationarySqrtDiag π * qsampleProj π * stationarySqrtDiag π = stationaryProj π := by
  ext x y
  rw [stationarySqrtDiag, Matrix.mul_diagonal, Matrix.diagonal_mul,
    qsampleProj_apply, stationaryProj_apply]
  have hx : (√(π x) : ℂ) * (√(π x) : ℂ) = (π x : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hπ x)
  have hy : (√(π y) : ℂ) * (√(π y) : ℂ) = (π y : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hπ y)
  calc
    (√(π x) : ℂ) * ((√(π x) : ℂ) * (√(π y) : ℂ)) * (√(π y) : ℂ)
        = ((√(π x) : ℂ) * (√(π x) : ℂ)) * ((√(π y) : ℂ) * (√(π y) : ℂ)) := by ring
    _ = (π x : ℂ) * (π y : ℂ) := by rw [hx, hy]

/-- For a probability distribution $\pi$, $\langle\sqrt{\pi}|\sqrt{\pi}\rangle = 1$. -/
lemma dotProduct_qsampleVec_self [Fintype Ω] {π : Ω → ℝ} (hπ : IsProbDist π) :
    star (qsampleVec π) ⬝ᵥ qsampleVec π = 1 := by
  rw [star_qsampleVec, dotProduct]
  have hsq : ∀ x : Ω, (√(π x) : ℂ) * (√(π x) : ℂ) = (π x : ℂ) := fun x ↦ by
    exact_mod_cast Real.mul_self_sqrt (hπ.nonneg x)
  simp_rw [qsampleVec_apply, hsq]
  exact_mod_cast hπ.sum_eq_one

/-- For a probability distribution $\pi$, $Q^2 = Q$. -/
lemma qsampleProj_mul_self [Fintype Ω] {π : Ω → ℝ} (hπ : IsProbDist π) :
    qsampleProj π * qsampleProj π = qsampleProj π := by
  ext x y
  simp only [Matrix.mul_apply, qsampleProj_apply]
  have hsum : ∑ z : Ω, (√(π x) : ℂ) * (√(π z) : ℂ) * ((√(π z) : ℂ) * (√(π y) : ℂ)) =
      (√(π x) : ℂ) * (∑ z : Ω, (√(π z) : ℂ) * (√(π z) : ℂ)) * (√(π y) : ℂ) := by
    rw [mul_sum, sum_mul]; refine sum_congr rfl fun z _ ↦ by ring
  have h1 : ∑ z : Ω, (√(π z) : ℂ) * (√(π z) : ℂ) = 1 := by
    simpa [dotProduct] using dotProduct_qsampleVec_self hπ
  rw [hsum, h1, mul_one]

/-- Orthogonality $Q Q^\perp = 0$ for a probability distribution $\pi$. -/
lemma qsampleProj_mul_qsampleOrthProj [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : IsProbDist π) : qsampleProj π * qsampleOrthProj π = 0 := by
  rw [qsampleOrthProj, mul_sub, Matrix.mul_one, qsampleProj_mul_self hπ, sub_self]

/-- Orthogonality $Q^\perp Q = 0$ for a probability distribution $\pi$. -/
lemma qsampleOrthProj_mul_qsampleProj [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : IsProbDist π) : qsampleOrthProj π * qsampleProj π = 0 := by
  rw [qsampleOrthProj, sub_mul, Matrix.one_mul, qsampleProj_mul_self hπ, sub_self]

/-- Idempotence $(Q^\perp)^2 = Q^\perp$ for a probability distribution $\pi$. -/
lemma qsampleOrthProj_mul_self [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : IsProbDist π) : qsampleOrthProj π * qsampleOrthProj π = qsampleOrthProj π := by
  rw [qsampleOrthProj_def, mul_sub, Matrix.mul_one, ← qsampleOrthProj_def,
    qsampleOrthProj_mul_qsampleProj hπ, sub_zero]

/-- The qsample projector $Q = |\sqrt{\pi}\rangle\langle\sqrt{\pi}|$ is Hermitian. -/
lemma isHermitian_qsampleProj [Finite Ω] (π : Ω → ℝ) : (qsampleProj π).IsHermitian :=
  (posSemidef_vecMulVec_self_star (qsampleVec π)).isHermitian

/-- The complementary projector $Q^\perp = I - Q$ is Hermitian. -/
lemma isHermitian_qsampleOrthProj [Finite Ω] [DecidableEq Ω] (π : Ω → ℝ) :
    (qsampleOrthProj π).IsHermitian :=
  isHermitian_one.sub (isHermitian_qsampleProj π)

/-- The qsample projector $Q = |\sqrt{\pi}\rangle\langle\sqrt{\pi}|$ is positive semidefinite. -/
lemma posSemidef_qsampleProj [Finite Ω] (π : Ω → ℝ) : (qsampleProj π).PosSemidef :=
  posSemidef_vecMulVec_self_star (qsampleVec π)

/-- For a probability distribution $\pi$,
$\mathrm{Tr}(|\sqrt{\pi}\rangle\langle\sqrt{\pi}|) = 1$. -/
lemma trace_qsampleProj [Fintype Ω] {π : Ω → ℝ} (hπ : IsProbDist π) :
    (qsampleProj π).trace = 1 := by
  simpa [Matrix.trace, Matrix.diag, dotProduct] using dotProduct_qsampleVec_self hπ

/-- For a probability distribution $\pi$, $|\sqrt{\pi}\rangle\langle\sqrt{\pi}|$ is a density
matrix. -/
lemma isDensityMatrix_qsampleProj [Fintype Ω] {π : Ω → ℝ} (hπ : IsProbDist π) :
    (qsampleProj π).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_qsampleProj π, trace_qsampleProj hπ⟩

/-! ### 2. Raw and quantized coupling maps, trace duality, and vectorization -/

/-- The dual raw coupling superoperator $\mathcal{C}^* : \mathbb{C}^{\Omega \times \Omega} \to
\mathbb{C}^{\Omega \times \Omega}$ defined by
$\mathcal{C}^*(A) = \sum_{x, y, x', y' \in \Omega} c_{(x', y'), (x, y)}
  |x'\rangle\langle x| A |y\rangle\langle y'|$. -/
def rawCouplingDual [Fintype Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) :
    Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ where
  toFun A := Matrix.of fun x' y' ↦ ∑ x : Ω, ∑ y : Ω, (C (x', y') (x, y) : ℂ) * A x y
  map_add' A B := by
    ext x' y'
    rw [Matrix.add_apply, of_apply, of_apply, of_apply, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ ↦ by rw [Matrix.add_apply, mul_add]
  map_smul' c A := by
    ext x' y'
    rw [RingHom.id_apply, Matrix.smul_apply, of_apply, of_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]

/-- Entrywise evaluation of `rawCouplingDual`. -/
@[simp, grind =]
lemma rawCouplingDual_apply [Fintype Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (A : Matrix Ω Ω ℂ)
    (x' y' : Ω) :
    rawCouplingDual C A x' y' = ∑ x : Ω, ∑ y : Ω, (C (x', y') (x, y) : ℂ) * A x y := rfl

/-- Entrywise evaluation of $|x'\rangle\langle x| A |y\rangle\langle y'|$. -/
lemma single_mul_mul_single_apply [Fintype Ω] [DecidableEq Ω] (A : Matrix Ω Ω ℂ)
    (x' x y y' u v : Ω) :
    (Matrix.single x' x (1 : ℂ) * A * Matrix.single y y' (1 : ℂ)) u v =
      if u = x' ∧ v = y' then A x y else 0 := by
  rw [Matrix.mul_apply, sum_eq_single y (fun z _ hzy ↦ by
    rw [Matrix.mul_apply]; simp [Matrix.single, hzy.symm]) (fun hy ↦ absurd (mem_univ y) hy)]
  rw [Matrix.mul_apply, sum_eq_single x (fun z _ hzx ↦ by simp [Matrix.single, hzx.symm])
    (fun hx ↦ absurd (mem_univ x) hx)]
  simp only [Matrix.single, of_apply]
  split_ifs <;> grind

/-- Expansion of $\mathcal{C}^*(A)$ in the matrix unit basis
$|x'\rangle\langle x| A |y\rangle\langle y'|$. -/
theorem rawCouplingDual_eq_sum_single [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (A : Matrix Ω Ω ℂ) :
    rawCouplingDual C A =
      ∑ x : Ω, ∑ y : Ω, ∑ x' : Ω, ∑ y' : Ω,
        (C (x', y') (x, y) : ℂ) •
          (Matrix.single x' x (1 : ℂ) * A * Matrix.single y y' (1 : ℂ)) := by
  ext u v
  rw [rawCouplingDual_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, single_mul_mul_single_apply, smul_eq_mul,
    mul_ite, mul_zero]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [sum_eq_single u (fun x' _ hux' ↦ sum_eq_zero fun y' _ ↦ by simp [hux'.symm])
    (fun hu ↦ absurd (mem_univ u) hu)]
  rw [sum_eq_single v (fun y' _ hvy' ↦ by simp [hvy'.symm])
    (fun hv ↦ absurd (mem_univ v) hv)]
  simp

/-- The Schrödinger-picture raw coupling superoperator
$\mathcal{C}(\rho) = \sum_{x, y, x', y' \in \Omega} c_{(x', y'), (x, y)}
  |y\rangle\langle y'| \rho |x'\rangle\langle x|$. -/
def rawCouplingMap [Fintype Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) :
    Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ where
  toFun ρ := Matrix.of fun y x ↦ ∑ x' : Ω, ∑ y' : Ω, (C (x', y') (x, y) : ℂ) * ρ y' x'
  map_add' ρ σ := by
    ext y x
    rw [Matrix.add_apply, of_apply, of_apply, of_apply, ← sum_add_distrib]
    refine sum_congr rfl fun x' _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y' _ ↦ by rw [Matrix.add_apply, mul_add]
  map_smul' c ρ := by
    ext y x
    rw [RingHom.id_apply, Matrix.smul_apply, of_apply, of_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun x' _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun y' _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]

/-- Entrywise evaluation of `rawCouplingMap`. -/
@[simp, grind =]
lemma rawCouplingMap_apply [Fintype Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (ρ : Matrix Ω Ω ℂ)
    (y x : Ω) :
    rawCouplingMap C ρ y x = ∑ x' : Ω, ∑ y' : Ω, (C (x', y') (x, y) : ℂ) * ρ y' x' := rfl

/-- Under swap symmetry of $C$, $[\mathcal{C}(\rho)]_{x, y} =
\sum_{x', y'} c_{(x', y'), (x, y)} \rho_{x', y'}$. -/
lemma rawCouplingMap_apply_of_symm [Fintype Ω] {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x)) (ρ : Matrix Ω Ω ℂ) (x y : Ω) :
    rawCouplingMap C ρ x y = ∑ x' : Ω, ∑ y' : Ω, (C (x', y') (x, y) : ℂ) * ρ x' y' := by
  rw [rawCouplingMap_apply, sum_comm]
  exact sum_congr rfl fun x' _ ↦ sum_congr rfl fun y' _ ↦ by rw [hC y' x' y x]

/-- Expansion of $\mathcal{C}(\rho)$ in the matrix unit basis
$|y\rangle\langle y'| \rho |x'\rangle\langle x|$. -/
theorem rawCouplingMap_eq_sum_single [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (ρ : Matrix Ω Ω ℂ) :
    rawCouplingMap C ρ =
      ∑ x : Ω, ∑ y : Ω, ∑ x' : Ω, ∑ y' : Ω,
        (C (x', y') (x, y) : ℂ) •
          (Matrix.single y y' (1 : ℂ) * ρ * Matrix.single x' x (1 : ℂ)) := by
  ext u v
  rw [rawCouplingMap_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, single_mul_mul_single_apply, smul_eq_mul,
    mul_ite, mul_zero]
  rw [sum_eq_single v (fun x _ hvx ↦ sum_eq_zero fun y _ ↦ sum_eq_zero fun x' _ ↦
    sum_eq_zero fun y' _ ↦ by simp [hvx.symm]) (fun hv ↦ absurd (mem_univ v) hv)]
  rw [sum_eq_single u (fun y _ huy ↦ sum_eq_zero fun x' _ ↦ sum_eq_zero fun y' _ ↦ by
    simp [huy.symm]) (fun hu ↦ absurd (mem_univ u) hu)]
  simp

/-- Hilbert-Schmidt trace duality
$\mathrm{Tr}(\mathcal{C}^*(A) \rho) = \mathrm{Tr}(A\,\mathcal{C}(\rho))$. -/
theorem trace_rawCouplingDual_mul [Fintype Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ)
    (A ρ : Matrix Ω Ω ℂ) :
    (rawCouplingDual C A * ρ).trace = (A * rawCouplingMap C ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rawCouplingDual_apply,
    rawCouplingMap_apply]
  simp_rw [sum_mul, mul_sum]
  have hswap1 : ∀ x' : Ω,
      (∑ y' : Ω, ∑ x : Ω, ∑ y : Ω, (C (x', y') (x, y) : ℂ) * A x y * ρ y' x') =
      ∑ x : Ω, ∑ y : Ω, ∑ y' : Ω, A x y * ((C (x', y') (x, y) : ℂ) * ρ y' x') := fun x' ↦ by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun y' _ ↦ by ring
  simp_rw [hswap1]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]

/-- Under swap symmetry of $C$, $\mathcal{C}^*(A^\dagger) = (\mathcal{C}^*(A))^\dagger$. -/
lemma rawCouplingDual_conjTranspose [Fintype Ω] {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x)) (A : Matrix Ω Ω ℂ) :
    rawCouplingDual C Aᴴ = (rawCouplingDual C A)ᴴ := by
  ext x' y'
  rw [rawCouplingDual_apply, conjTranspose_apply, rawCouplingDual_apply, star_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [star_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [star_mul', RCLike.star_def, Complex.conj_ofReal, conjTranspose_apply, hC x' y' y x]
  rfl

/-- Under swap symmetry of $C$, $\mathcal{C}(\rho^\dagger) = (\mathcal{C}(\rho))^\dagger$. -/
lemma rawCouplingMap_conjTranspose [Fintype Ω] {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x)) (ρ : Matrix Ω Ω ℂ) :
    rawCouplingMap C ρᴴ = (rawCouplingMap C ρ)ᴴ := by
  ext y x
  rw [rawCouplingMap_apply, conjTranspose_apply, rawCouplingMap_apply, star_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ ↦ ?_
  rw [star_sum]
  refine sum_congr rfl fun y' _ ↦ ?_
  rw [star_mul', RCLike.star_def, Complex.conj_ofReal, conjTranspose_apply, hC y' x' x y]
  rfl

/-- Composition of dual raw coupling maps corresponds to matrix multiplication of couplings. -/
theorem rawCouplingDual_comp [Fintype Ω] (C₁ C₂ : Matrix (Ω × Ω) (Ω × Ω) ℝ) :
    (rawCouplingDual C₁).comp (rawCouplingDual C₂) = rawCouplingDual (C₁ * C₂) := by
  refine LinearMap.ext fun A ↦ Matrix.ext fun x' y' ↦ ?_
  calc
    ((rawCouplingDual C₁).comp (rawCouplingDual C₂)) A x' y'
        = ∑ x : Ω, ∑ y : Ω, (C₁ (x', y') (x, y) : ℂ) *
            ∑ u : Ω, ∑ v : Ω, (C₂ (x, y) (u, v) : ℂ) * A u v := rfl
    _ = ∑ x : Ω, ∑ y : Ω, ∑ u : Ω, ∑ v : Ω,
          (C₁ (x', y') (x, y) : ℂ) * ((C₂ (x, y) (u, v) : ℂ) * A u v) := by
          refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
          rw [mul_sum]; exact sum_congr rfl fun u _ ↦ mul_sum _ _ _
    _ = ∑ u : Ω, ∑ v : Ω, ∑ x : Ω, ∑ y : Ω,
          (C₁ (x', y') (x, y) : ℂ) * ((C₂ (x, y) (u, v) : ℂ) * A u v) := by
          have h1 : ∀ x : Ω,
              (∑ y : Ω, ∑ u : Ω, ∑ v : Ω,
                (C₁ (x', y') (x, y) : ℂ) * ((C₂ (x, y) (u, v) : ℂ) * A u v)) =
              ∑ u : Ω, ∑ v : Ω, ∑ y : Ω,
                (C₁ (x', y') (x, y) : ℂ) * ((C₂ (x, y) (u, v) : ℂ) * A u v) := fun x ↦ by
            rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_; rw [sum_comm]
          simp_rw [h1]
          rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_; rw [sum_comm]
    _ = ∑ u : Ω, ∑ v : Ω,
          (∑ x : Ω, ∑ y : Ω, (C₁ (x', y') (x, y) : ℂ) * (C₂ (x, y) (u, v) : ℂ)) * A u v := by
          refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
          rw [sum_mul]; refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_mul]; exact sum_congr rfl fun y _ ↦ (mul_assoc _ _ _).symm
    _ = rawCouplingDual (C₁ * C₂) A x' y' := by
          rw [rawCouplingDual_apply]
          refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ congrArg (· * A u v) ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Complex.ofReal_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [Complex.ofReal_sum]
          exact sum_congr rfl fun y _ ↦ (Complex.ofReal_mul _ _).symm

/-- The dual raw coupling map of the identity coupling matrix is the identity superoperator. -/
@[simp, grind =]
lemma rawCouplingDual_one [Fintype Ω] [DecidableEq Ω] :
    rawCouplingDual (1 : Matrix (Ω × Ω) (Ω × Ω) ℝ) = LinearMap.id := by
  refine LinearMap.ext fun A ↦ Matrix.ext fun x' y' ↦ ?_
  rw [rawCouplingDual_apply, LinearMap.id_apply]
  rw [sum_eq_single x' (fun x _ hxx' ↦ sum_eq_zero fun y _ ↦ by
    simp [hxx'.symm]) (fun hx ↦ absurd (mem_univ x') hx)]
  rw [sum_eq_single y' (fun y _ hyy' ↦ by simp [hyy'.symm])
    (fun hy ↦ absurd (mem_univ y') hy)]
  simp

/-- Iterating `rawCouplingDual C` $m$ times equals `rawCouplingDual (C ^ m)`. -/
theorem rawCouplingDual_pow [Fintype Ω] [DecidableEq Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ)
    (m : ℕ) : (rawCouplingDual C) ^ m = rawCouplingDual (C ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, rawCouplingDual_one]; rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, ← rawCouplingDual_comp]; rfl

/-- Composition of Schrödinger-picture raw coupling maps reverses multiplication order. -/
theorem rawCouplingMap_comp [Fintype Ω] (C₁ C₂ : Matrix (Ω × Ω) (Ω × Ω) ℝ) :
    (rawCouplingMap C₂).comp (rawCouplingMap C₁) = rawCouplingMap (C₁ * C₂) := by
  refine LinearMap.ext fun ρ ↦ Matrix.ext fun y x ↦ ?_
  calc
    ((rawCouplingMap C₂).comp (rawCouplingMap C₁)) ρ y x
        = ∑ x' : Ω, ∑ y' : Ω, (C₂ (x', y') (x, y) : ℂ) *
            ∑ u : Ω, ∑ v : Ω, (C₁ (u, v) (x', y') : ℂ) * ρ v u := by
          rw [LinearMap.comp_apply, rawCouplingMap_apply]
          simp_rw [rawCouplingMap_apply]
    _ = ∑ x' : Ω, ∑ y' : Ω, ∑ u : Ω, ∑ v : Ω,
          (C₂ (x', y') (x, y) : ℂ) * ((C₁ (u, v) (x', y') : ℂ) * ρ v u) := by
          refine sum_congr rfl fun x' _ ↦ sum_congr rfl fun y' _ ↦ ?_
          rw [mul_sum]; exact sum_congr rfl fun u _ ↦ mul_sum _ _ _
    _ = ∑ u : Ω, ∑ v : Ω, ∑ x' : Ω, ∑ y' : Ω,
          (C₂ (x', y') (x, y) : ℂ) * ((C₁ (u, v) (x', y') : ℂ) * ρ v u) := by
          have h1 : ∀ x' : Ω,
              (∑ y' : Ω, ∑ u : Ω, ∑ v : Ω,
                (C₂ (x', y') (x, y) : ℂ) * ((C₁ (u, v) (x', y') : ℂ) * ρ v u)) =
              ∑ u : Ω, ∑ v : Ω, ∑ y' : Ω,
                (C₂ (x', y') (x, y) : ℂ) * ((C₁ (u, v) (x', y') : ℂ) * ρ v u) := fun x' ↦ by
            rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_; rw [sum_comm]
          simp_rw [h1]
          rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_; rw [sum_comm]
    _ = ∑ u : Ω, ∑ v : Ω,
          (∑ x' : Ω, ∑ y' : Ω, (C₁ (u, v) (x', y') : ℂ) * (C₂ (x', y') (x, y) : ℂ)) * ρ v u := by
          refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
          rw [sum_mul]; refine sum_congr rfl fun x' _ ↦ ?_
          rw [sum_mul]; exact sum_congr rfl fun y' _ ↦ by
            rw [← mul_assoc, mul_comm (C₂ (x', y') (x, y) : ℂ)]
    _ = rawCouplingMap (C₁ * C₂) ρ y x := by
          rw [rawCouplingMap_apply]
          refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ congrArg (· * ρ v u) ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Complex.ofReal_sum]
          refine sum_congr rfl fun x' _ ↦ ?_
          rw [Complex.ofReal_sum]
          exact sum_congr rfl fun y' _ ↦ (Complex.ofReal_mul _ _).symm

/-- The Schrödinger-picture raw coupling map of the identity matrix is the identity map. -/
@[simp, grind =]
lemma rawCouplingMap_one [Fintype Ω] [DecidableEq Ω] :
    rawCouplingMap (1 : Matrix (Ω × Ω) (Ω × Ω) ℝ) = LinearMap.id := by
  refine LinearMap.ext fun ρ ↦ Matrix.ext fun y x ↦ ?_
  rw [rawCouplingMap_apply, LinearMap.id_apply]
  rw [sum_eq_single x (fun x' _ hxx' ↦ sum_eq_zero fun y' _ ↦ by
    simp [hxx']) (fun hx ↦ absurd (mem_univ x) hx)]
  rw [sum_eq_single y (fun y' _ hyy' ↦ by simp [hyy'])
    (fun hy ↦ absurd (mem_univ y) hy)]
  simp

/-- Iterating `rawCouplingMap C` $m$ times equals `rawCouplingMap (C ^ m)`. -/
theorem rawCouplingMap_pow [Fintype Ω] [DecidableEq Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ)
    (m : ℕ) : (rawCouplingMap C) ^ m = rawCouplingMap (C ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, rawCouplingMap_one]; rfl
  | succ k ih =>
    rw [pow_succ', pow_succ, ih, ← rawCouplingMap_comp]; rfl

/-- The dual quantized coupling superoperator
$\mathcal{T}^*(A) = D^{-1/2} \mathcal{C}^*(D^{1/2} A D^{1/2}) D^{-1/2}$. -/
noncomputable def quantizedCouplingDual [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (π : Ω → ℝ) : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ where
  toFun A :=
    stationaryInvSqrtDiag π *
      rawCouplingDual C (stationarySqrtDiag π * A * stationarySqrtDiag π) *
      stationaryInvSqrtDiag π
  map_add' A B := by
    simp only [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

/-- Definitional evaluation of `quantizedCouplingDual`. -/
@[simp, grind =]
lemma quantizedCouplingDual_apply [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (π : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    quantizedCouplingDual C π A =
      stationaryInvSqrtDiag π *
        rawCouplingDual C (stationarySqrtDiag π * A * stationarySqrtDiag π) *
        stationaryInvSqrtDiag π := rfl

/-- The quantized Markov chain coupling superoperator
$\mathcal{T}(\rho) = D^{1/2} \mathcal{C}(D^{-1/2} \rho D^{-1/2}) D^{1/2}$, dual to
$\mathcal{T}^*$ with respect to the Hilbert-Schmidt inner product. -/
noncomputable def quantizedCoupling [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (π : Ω → ℝ) : Matrix Ω Ω ℂ →ₗ[ℂ] Matrix Ω Ω ℂ where
  toFun ρ :=
    stationarySqrtDiag π *
      rawCouplingMap C (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) *
      stationarySqrtDiag π
  map_add' ρ σ := by
    simp only [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

/-- Definitional evaluation of `quantizedCoupling`. -/
@[simp, grind =]
lemma quantizedCoupling_apply [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (π : Ω → ℝ) (ρ : Matrix Ω Ω ℂ) :
    quantizedCoupling C π ρ =
      stationarySqrtDiag π *
        rawCouplingMap C (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) *
        stationarySqrtDiag π := rfl

/-- Hilbert-Schmidt trace duality
$\mathrm{Tr}(\mathcal{T}^*(A) \rho) = \mathrm{Tr}(A\,\mathcal{T}(\rho))$. -/
theorem trace_quantizedCouplingDual_mul [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (π : Ω → ℝ) (A ρ : Matrix Ω Ω ℂ) :
    (quantizedCouplingDual C π A * ρ).trace = (A * quantizedCoupling C π ρ).trace := by
  rw [quantizedCouplingDual_apply, quantizedCoupling_apply]
  have h1 : (stationaryInvSqrtDiag π *
      rawCouplingDual C (stationarySqrtDiag π * A * stationarySqrtDiag π) *
      stationaryInvSqrtDiag π * ρ).trace =
      (rawCouplingDual C (stationarySqrtDiag π * A * stationarySqrtDiag π) *
        (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π)).trace := by
    calc
      (stationaryInvSqrtDiag π *
          rawCouplingDual C (stationarySqrtDiag π * A * stationarySqrtDiag π) *
          stationaryInvSqrtDiag π * ρ).trace
          = (stationaryInvSqrtDiag π *
              (rawCouplingDual C (stationarySqrtDiag π * A * stationarySqrtDiag π) *
                stationaryInvSqrtDiag π) * ρ).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ * stationaryInvSqrtDiag π *
            (rawCouplingDual C (stationarySqrtDiag π * A * stationarySqrtDiag π) *
              stationaryInvSqrtDiag π)).trace := Matrix.trace_mul_cycle _ _ _
      _ = (rawCouplingDual C (stationarySqrtDiag π * A * stationarySqrtDiag π) *
            (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have h2 : (stationarySqrtDiag π * A * stationarySqrtDiag π *
      rawCouplingMap C (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π)).trace =
      (A * (stationarySqrtDiag π *
        rawCouplingMap C (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) *
        stationarySqrtDiag π)).trace := by
    calc
      (stationarySqrtDiag π * A * stationarySqrtDiag π *
          rawCouplingMap C (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π)).trace
          = (stationarySqrtDiag π * (A * stationarySqrtDiag π) *
              rawCouplingMap C (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π)).trace := by
              simp only [Matrix.mul_assoc]
      _ = (rawCouplingMap C (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) *
            stationarySqrtDiag π * (A * stationarySqrtDiag π)).trace :=
            Matrix.trace_mul_cycle _ _ _
      _ = (A * (stationarySqrtDiag π *
            rawCouplingMap C (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) *
            stationarySqrtDiag π)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1, trace_rawCouplingDual_mul, h2]

/-- Under swap symmetry of $C$, $\mathcal{T}^*(A^\dagger) = (\mathcal{T}^*(A))^\dagger$. -/
lemma quantizedCouplingDual_conjTranspose [Fintype Ω] [DecidableEq Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x)) (π : Ω → ℝ)
    (A : Matrix Ω Ω ℂ) :
    quantizedCouplingDual C π Aᴴ = (quantizedCouplingDual C π A)ᴴ := by
  rw [quantizedCouplingDual_apply, quantizedCouplingDual_apply, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_stationaryInvSqrtDiag, ← rawCouplingDual_conjTranspose hC,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_stationarySqrtDiag]
  simp only [Matrix.mul_assoc]

/-- Under swap symmetry of $C$, $\mathcal{T}(\rho^\dagger) = (\mathcal{T}(\rho))^\dagger$. -/
lemma quantizedCoupling_conjTranspose [Fintype Ω] [DecidableEq Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x)) (π : Ω → ℝ)
    (ρ : Matrix Ω Ω ℂ) :
    quantizedCoupling C π ρᴴ = (quantizedCoupling C π ρ)ᴴ := by
  rw [quantizedCoupling_apply, quantizedCoupling_apply, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_stationarySqrtDiag, ← rawCouplingMap_conjTranspose hC,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_stationaryInvSqrtDiag]
  simp only [Matrix.mul_assoc]

/-- Conjugate-linear Hilbert-Schmidt inner-product duality
$\langle \mathcal{T}^*(A), \rho \rangle_{\mathrm{HS}} =
\langle A, \mathcal{T}(\rho) \rangle_{\mathrm{HS}}$ under swap symmetry of $C$. -/
theorem trace_conjTranspose_quantizedCouplingDual_mul [Fintype Ω] [DecidableEq Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x)) (π : Ω → ℝ)
    (A ρ : Matrix Ω Ω ℂ) :
    ((quantizedCouplingDual C π A)ᴴ * ρ).trace = (Aᴴ * quantizedCoupling C π ρ).trace := by
  rw [← quantizedCouplingDual_conjTranspose hC, trace_quantizedCouplingDual_mul]

/-- Power similarity formula for $(\mathcal{T}^*)^m$:
$(\mathcal{T}^*)^m(A) = D^{-1/2} (\mathcal{C}^*)^m(D^{1/2} A D^{1/2}) D^{-1/2}$. -/
theorem quantizedCouplingDual_pow_apply [Fintype Ω] [DecidableEq Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ} (hπ : IsPositiveProbDist π) (m : ℕ)
    (A : Matrix Ω Ω ℂ) :
    ((quantizedCouplingDual C π) ^ m) A =
      stationaryInvSqrtDiag π *
        rawCouplingDual (C ^ m) (stationarySqrtDiag π * A * stationarySqrtDiag π) *
        stationaryInvSqrtDiag π := by
  induction m generalizing A with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, rawCouplingDual_one, LinearMap.id_apply]
    calc
      A = (stationaryInvSqrtDiag π * stationarySqrtDiag π) * A *
          (stationarySqrtDiag π * stationaryInvSqrtDiag π) := by
          rw [stationaryInvSqrtDiag_mul_sqrtDiag hπ, stationarySqrtDiag_mul_invSqrtDiag hπ,
            Matrix.one_mul, Matrix.mul_one]
      _ = stationaryInvSqrtDiag π * (stationarySqrtDiag π * A * stationarySqrtDiag π) *
          stationaryInvSqrtDiag π := by simp only [Matrix.mul_assoc]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, quantizedCouplingDual_apply]
    have hmid : stationarySqrtDiag π *
        (stationaryInvSqrtDiag π *
          rawCouplingDual (C ^ k) (stationarySqrtDiag π * A * stationarySqrtDiag π) *
          stationaryInvSqrtDiag π) *
        stationarySqrtDiag π =
        rawCouplingDual (C ^ k) (stationarySqrtDiag π * A * stationarySqrtDiag π) := by
      calc
        stationarySqrtDiag π *
            (stationaryInvSqrtDiag π *
              rawCouplingDual (C ^ k) (stationarySqrtDiag π * A * stationarySqrtDiag π) *
              stationaryInvSqrtDiag π) *
            stationarySqrtDiag π
            = (stationarySqrtDiag π * stationaryInvSqrtDiag π) *
              rawCouplingDual (C ^ k) (stationarySqrtDiag π * A * stationarySqrtDiag π) *
              (stationaryInvSqrtDiag π * stationarySqrtDiag π) := by
              simp only [Matrix.mul_assoc]
        _ = rawCouplingDual (C ^ k) (stationarySqrtDiag π * A * stationarySqrtDiag π) := by
              rw [stationarySqrtDiag_mul_invSqrtDiag hπ, stationaryInvSqrtDiag_mul_sqrtDiag hπ,
                Matrix.one_mul, Matrix.mul_one]
    rw [hmid, ← LinearMap.comp_apply, rawCouplingDual_comp, ← pow_succ']

/-- Power similarity formula for $\mathcal{T}^m$:
$\mathcal{T}^m(\rho) = D^{1/2} \mathcal{C}^m(D^{-1/2} \rho D^{-1/2}) D^{1/2}$. -/
theorem quantizedCoupling_pow_apply [Fintype Ω] [DecidableEq Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ} (hπ : IsPositiveProbDist π) (m : ℕ)
    (ρ : Matrix Ω Ω ℂ) :
    ((quantizedCoupling C π) ^ m) ρ =
      stationarySqrtDiag π *
        rawCouplingMap (C ^ m) (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) *
        stationarySqrtDiag π := by
  induction m generalizing ρ with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, rawCouplingMap_one, LinearMap.id_apply]
    calc
      ρ = (stationarySqrtDiag π * stationaryInvSqrtDiag π) * ρ *
          (stationaryInvSqrtDiag π * stationarySqrtDiag π) := by
          rw [stationarySqrtDiag_mul_invSqrtDiag hπ, stationaryInvSqrtDiag_mul_sqrtDiag hπ,
            Matrix.one_mul, Matrix.mul_one]
      _ = stationarySqrtDiag π * (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) *
          stationarySqrtDiag π := by simp only [Matrix.mul_assoc]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, quantizedCoupling_apply]
    have hmid : stationaryInvSqrtDiag π *
        (stationarySqrtDiag π *
          rawCouplingMap (C ^ k) (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) *
          stationarySqrtDiag π) *
        stationaryInvSqrtDiag π =
        rawCouplingMap (C ^ k) (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) := by
      calc
        stationaryInvSqrtDiag π *
            (stationarySqrtDiag π *
              rawCouplingMap (C ^ k) (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) *
              stationarySqrtDiag π) *
            stationaryInvSqrtDiag π
            = (stationaryInvSqrtDiag π * stationarySqrtDiag π) *
              rawCouplingMap (C ^ k) (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) *
              (stationarySqrtDiag π * stationaryInvSqrtDiag π) := by
              simp only [Matrix.mul_assoc]
        _ = rawCouplingMap (C ^ k) (stationaryInvSqrtDiag π * ρ * stationaryInvSqrtDiag π) := by
              rw [stationaryInvSqrtDiag_mul_sqrtDiag hπ, stationarySqrtDiag_mul_invSqrtDiag hπ,
                Matrix.one_mul, Matrix.mul_one]
    rw [hmid, ← LinearMap.comp_apply, rawCouplingMap_comp, ← pow_succ]

/-- Column-stacking vectorization identity
$\mathrm{vec}(A M B) = (B^{\mathsf{T}} \otimes A)\,\mathrm{vec}(M)$. -/
theorem vec_mul_mul [Fintype Ω] (A M B : Matrix Ω Ω ℂ) :
    (A * M * B).vec = (Bᵀ ⊗ₖ A) *ᵥ M.vec := by
  simpa only [transpose_transpose] using (Matrix.kronecker_mulVec_vec A M Bᵀ).symm

/-- Under swap symmetry of $C$, the vectorized action of $\mathcal{C}^*$ is multiplication by $C$:
$\mathrm{vec}(\mathcal{C}^*(M)) = C\,\mathrm{vec}(M)$. -/
theorem vec_rawCouplingDual [Fintype Ω] {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x)) (M : Matrix Ω Ω ℂ) :
    (rawCouplingDual C M).vec = (C.map Complex.ofReal) *ᵥ M.vec := by
  ext p
  rcases p with ⟨y', x'⟩
  simp only [Matrix.vec, rawCouplingDual_apply, mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [map_apply, hC x' y' x y]

/-- Under swap symmetry of $C$, the vectorized action of $\mathcal{T}^*$ is the similarity
transform $(D^{-1/2} \otimes D^{-1/2})\,C\,(D^{1/2} \otimes D^{1/2})\,\mathrm{vec}(M)$. -/
theorem vec_quantizedCouplingDual [Fintype Ω] [DecidableEq Ω] {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : ∀ x' y' x y, C (x', y') (x, y) = C (y', x') (y, x)) (π : Ω → ℝ) (M : Matrix Ω Ω ℂ) :
    (quantizedCouplingDual C π M).vec =
      ((stationaryInvSqrtDiag π ⊗ₖ stationaryInvSqrtDiag π) *
        (C.map Complex.ofReal) *
        (stationarySqrtDiag π ⊗ₖ stationarySqrtDiag π)) *ᵥ M.vec := by
  rw [quantizedCouplingDual_apply, vec_mul_mul, transpose_stationaryInvSqrtDiag,
    vec_rawCouplingDual hC, vec_mul_mul, transpose_stationarySqrtDiag, mulVec_mulVec,
    mulVec_mulVec]

/-! ### 3. Trace preservation and qsample fixed-point properties -/

/-- For any Markov chain coupling $C$ of $P$ with stationary distribution $\pi$,
$\mathcal{C}^*(D) = D$ where $D = \mathrm{diag}(\pi)$. -/
theorem rawCouplingDual_stationaryDiag [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hπ : IsColStationary P π) :
    rawCouplingDual C (stationaryDiag π) = stationaryDiag π := by
  ext x' y'
  rw [rawCouplingDual_apply]
  have hdiag : ∀ x : Ω, ∑ y : Ω, (C (x', y') (x, y) : ℂ) * stationaryDiag π x y =
      (C (x', y') (x, x) : ℂ) * (π x : ℂ) := fun x ↦ by
    rw [sum_eq_single x (fun y _ hyx ↦ by simp [stationaryDiag, hyx.symm])
      (fun hx ↦ absurd (mem_univ x) hx)]
    simp [stationaryDiag]
  simp_rw [hdiag]
  rcases eq_or_ne x' y' with rfl | hne
  · simp_rw [hC.diag_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [hπ.apply x']
    simp [stationaryDiag]
  · simp [hC.diag_offDiag_eq_zero x' y' _ hne, stationaryDiag_apply, hne]

/-- The dual quantized coupling $\mathcal{T}^*$ is unital: $\mathcal{T}^*(I) = I$. -/
theorem quantizedCouplingDual_one [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hπ : IsColStationary P π) (hπ_pos : IsPositiveProbDist π) :
    quantizedCouplingDual C π 1 = 1 := by
  rw [quantizedCouplingDual_apply, Matrix.mul_one, stationarySqrtDiag_mul_self hπ_pos.nonneg,
    rawCouplingDual_stationaryDiag hC hπ, ← stationarySqrtDiag_mul_self hπ_pos.nonneg]
  calc
    stationaryInvSqrtDiag π * (stationarySqrtDiag π * stationarySqrtDiag π) *
        stationaryInvSqrtDiag π
        = (stationaryInvSqrtDiag π * stationarySqrtDiag π) *
          (stationarySqrtDiag π * stationaryInvSqrtDiag π) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [stationaryInvSqrtDiag_mul_sqrtDiag hπ_pos,
            stationarySqrtDiag_mul_invSqrtDiag hπ_pos, Matrix.mul_one]

/-- Every iterate $(\mathcal{T}^*)^m$ is unital: $(\mathcal{T}^*)^m(I) = I$. -/
theorem quantizedCouplingDual_pow_one [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hπ : IsColStationary P π) (hπ_pos : IsPositiveProbDist π)
    (m : ℕ) : ((quantizedCouplingDual C π) ^ m) 1 = 1 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, quantizedCouplingDual_one hC hπ hπ_pos]

/-- The quantized coupling $\mathcal{T}$ is trace preserving:
$\mathrm{Tr}(\mathcal{T}(\rho)) = \mathrm{Tr}(\rho)$. -/
theorem trace_quantizedCoupling [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hπ : IsColStationary P π) (hπ_pos : IsPositiveProbDist π)
    (ρ : Matrix Ω Ω ℂ) : (quantizedCoupling C π ρ).trace = ρ.trace := by
  calc
    (quantizedCoupling C π ρ).trace = (1 * quantizedCoupling C π ρ).trace := by
      rw [Matrix.one_mul]
    _ = (quantizedCouplingDual C π 1 * ρ).trace :=
      (trace_quantizedCouplingDual_mul C π 1 ρ).symm
    _ = ρ.trace := by
      rw [quantizedCouplingDual_one hC hπ hπ_pos, Matrix.one_mul]

/-- Every iterate $\mathcal{T}^m$ of the quantized coupling is trace preserving. -/
theorem trace_quantizedCoupling_pow [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hπ : IsColStationary P π) (hπ_pos : IsPositiveProbDist π)
    (m : ℕ) (ρ : Matrix Ω Ω ℂ) : (((quantizedCoupling C π) ^ m) ρ).trace = ρ.trace := by
  induction m generalizing ρ with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, trace_quantizedCoupling hC hπ hπ_pos, ih]

/-- For any Markov chain coupling $C$ of a column-stochastic matrix $P$,
$\mathcal{C}(|e\rangle\langle e|) = |e\rangle\langle e|$. -/
theorem rawCouplingMap_allOnesProj [Fintype Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : IsMarkovCoupling P C) (hP : IsColStochastic P) :
    rawCouplingMap C allOnesProj = allOnesProj := by
  ext y x
  rw [rawCouplingMap_apply, allOnesProj_apply]
  simp_rw [allOnesProj_apply, mul_one, ← Complex.ofReal_sum]
  have hsum : (∑ x' : Ω, ∑ y' : Ω, C (x', y') (x, y)) = 1 := by
    rw [← Fintype.sum_prod_type (f := fun p : Ω × Ω ↦ C p (x, y))]
    exact (hC.isColStochastic hP).col_sum (x, y)
  exact_mod_cast hsum

/-- The qsample density matrix $|\sqrt{\pi}\rangle\langle\sqrt{\pi}|$ is a fixed point of the
quantized coupling $\mathcal{T}$:
$\mathcal{T}(|\sqrt{\pi}\rangle\langle\sqrt{\pi}|) = |\sqrt{\pi}\rangle\langle\sqrt{\pi}|$. -/
theorem quantizedCoupling_qsampleProj [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hP : IsColStochastic P) (hπ_pos : IsPositiveProbDist π) :
    quantizedCoupling C π (qsampleProj π) = qsampleProj π := by
  rw [quantizedCoupling_apply, stationaryInvSqrtDiag_mul_qsampleProj_mul hπ_pos,
    rawCouplingMap_allOnesProj hC hP, stationarySqrtDiag_mul_allOnesProj_mul]

/-- The qsample density matrix $|\sqrt{\pi}\rangle\langle\sqrt{\pi}|$ is fixed by all iterates
$\mathcal{T}^m$. -/
theorem quantizedCoupling_pow_qsampleProj [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} {π : Ω → ℝ}
    (hC : IsMarkovCoupling P C) (hP : IsColStochastic P) (hπ_pos : IsPositiveProbDist π)
    (m : ℕ) : ((quantizedCoupling C π) ^ m) (qsampleProj π) = qsampleProj π := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, quantizedCoupling_qsampleProj hC hP hπ_pos]

end Papers.arxiv_2504_02651
