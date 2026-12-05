module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Cultice, Md. Saif Hassan Onim,
   Annarita Giani, Himanshu Thapliyal, "Quantum-Hybrid Support Vector Machines for Anomaly
   Detection in Industrial Control Systems", arXiv:2506.17824, https://arxiv.org/abs/2506.17824.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Quantum Fidelity Kernels and Exponentiated Kernel Post-Processing

Formalizes the quantum feature-map fidelity kernel definitions and Mercer validity properties
from Sections II-B, II-C, and IV-B of Cultice, Onim, Giani, and Thapliyal (`arXiv:2506.17824`).

## Main definitions

- `featureState`: quantum state `|ϕ(x)⟩ = U(x) |z₀⟩` prepared by a unitary feature map `U`.
- `featureDensity`: pure density matrix `ρ(x) = |ϕ(x)⟩⟨ϕ(x)|` using `Cslib.Quantum.pureState`.
- `fidelityKernel`: compute-uncompute quantum fidelity kernel
  `k(x₁, x₂) = ‖⟨z₀ | U(x₁)† U(x₂) | z₀⟩‖²` (Figure 1, `main.tex:483`).
- `fidelityKernelMatrix`: finite Gram-like matrix `(k(xᵢ, xⱼ))ᵢⱼ` (`main.tex:490`).
- `expPostKernel` and `expPostKernelMatrix`: exponentiated kernel post-processing
  `kₚ(xᵢ, xⱼ) = exp(k(xᵢ, xⱼ))` (`main.tex:613`).
- `zzInteractionPhase`: classical second-order Pauli-Z interaction phase
  `φ(x, y) = (π - x)(π - y)` (`main.tex:639`).

## Main results

- `fidelityKernel_eq_norm_inner_sq`: equivalence of compute-uncompute fidelity and state overlap.
- `fidelityKernel_eq_measureProb`: compute-uncompute fidelity equals zero-state measurement
  probability (`Cslib.Quantum.measureProb`).
- `fidelityKernel_eq_trace_density`: Hilbert-Schmidt inner product identity
  `k(x₁, x₂) = Tr(ρ(x₁)† ρ(x₂))` (`main.tex:490`).
- `fidelityKernel_mem_Icc`: `k(x₁, x₂) ∈ [0, 1]` (`main.tex:490`).
- `fidelityKernelMatrix_posSemidef`: positive semidefiniteness of the fidelity kernel matrix.
- `expPostKernelMatrix_posSemidef`: entrywise exponentiation preserves positive semidefiniteness,
  showing `kₚ(xᵢ, xⱼ) = exp(k(xᵢ, xⱼ))` (`main.tex:613`) defines a valid Mercer kernel.
- `fidelityKernel_kronecker`: tensor-product / separable feature-map factorization.
-/

namespace Papers.arxiv_2506_17824

public section

open scoped ComplexOrder Matrix

section QuantumFeatureMap

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quantum feature state `|ϕ(x)⟩ = U(x) |z₀⟩` prepared by a parameterized unitary feature map
`U : X → Matrix.unitaryGroup ι ℂ` applied to a computational basis state `z₀` (`main.tex:483`). -/
noncomputable def featureState (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x : X) :
    EuclideanSpace ℂ ι :=
  Cslib.Quantum.unitaryEquiv (U x) (Cslib.Quantum.ket z₀)

/-- Pure density matrix `ρ(x) = |ϕ(x)⟩⟨ϕ(x)|` associated with the unitary feature map `U`
(`main.tex:488-490`). -/
noncomputable def featureDensity (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x : X) :
    Matrix ι ι ℂ :=
  Cslib.Quantum.pureState (featureState U z₀ x)

/-- Fidelity quantum kernel defined via the compute-uncompute circuit
`k(x₁, x₂) = ‖⟨z₀ | U(x₁)† U(x₂) | z₀⟩‖²` (Figure 1, `main.tex:483`). -/
noncomputable def fidelityKernel (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x₁ x₂ : X) : ℝ :=
  ‖inner ℂ (Cslib.Quantum.ket z₀)
      (Cslib.Quantum.unitaryEquiv ((U x₁)⁻¹ * U x₂) (Cslib.Quantum.ket z₀))‖ ^ 2

/-- Quantum fidelity kernel matrix `(k(xs i, xs j))ᵢⱼ` on a finite dataset `xs : m → X`
(`main.tex:490`). -/
noncomputable def fidelityKernelMatrix {m : Type*} (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι)
    (xs : m → X) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ fidelityKernel U z₀ (xs i) (xs j)

@[simp]
theorem fidelityKernelMatrix_apply {m : Type*} (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι)
    (xs : m → X) (i j : m) :
    fidelityKernelMatrix U z₀ xs i j = fidelityKernel U z₀ (xs i) (xs j) := by
  rfl

/-- Every unitary feature state `featureState U z₀ x` has unit norm. -/
@[simp]
theorem norm_featureState (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x : X) :
    ‖featureState U z₀ x‖ = 1 := by
  simp [featureState, Cslib.Quantum.norm_ket]

/-- The density matrix `featureDensity U z₀ x` of a unitary feature state is a valid quantum
density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_featureDensity (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x : X) :
    Cslib.Quantum.IsDensityMatrix (featureDensity U z₀ x) :=
  Cslib.Quantum.isDensityMatrix_pureState (norm_featureState U z₀ x)

/-- Equivalence of the compute-uncompute fidelity kernel (Figure 1, `main.tex:483`) and the
squared state overlap `‖⟨ϕ(x₁) | ϕ(x₂)⟩‖²` (`main.tex:488`). -/
theorem fidelityKernel_eq_norm_inner_sq (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι)
    (x₁ x₂ : X) :
    fidelityKernel U z₀ x₁ x₂ = ‖inner ℂ (featureState U z₀ x₁) (featureState U z₀ x₂)‖ ^ 2 := by
  unfold fidelityKernel featureState
  rw [Cslib.Quantum.unitaryEquiv_mul]
  have h_isom :
      inner ℂ (Cslib.Quantum.unitaryEquiv (U x₁) (Cslib.Quantum.ket z₀))
        (Cslib.Quantum.unitaryEquiv (U x₂) (Cslib.Quantum.ket z₀)) =
      inner ℂ (Cslib.Quantum.ket z₀)
        (Cslib.Quantum.unitaryEquiv (U x₁)⁻¹
          (Cslib.Quantum.unitaryEquiv (U x₂) (Cslib.Quantum.ket z₀))) := by
    have h1 := (Cslib.Quantum.unitaryEquiv (U x₁)).inner_map_map
      (Cslib.Quantum.ket z₀)
      (Cslib.Quantum.unitaryEquiv (U x₁)⁻¹
        (Cslib.Quantum.unitaryEquiv (U x₂) (Cslib.Quantum.ket z₀)))
    rw [← Cslib.Quantum.unitaryEquiv_mul, mul_inv_cancel, Cslib.Quantum.unitaryEquiv_one] at h1
    exact h1
  rw [h_isom]

/-- Amplitude of basis state `a` in `featureState U z₀ x = U(x) |z₀⟩` equals matrix entry
`(U x) a z₀`. -/
theorem featureState_apply (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x : X) (a : ι) :
    (featureState U z₀ x).ofLp a = (U x : Matrix ι ι ℂ) a z₀ := by
  simp only [featureState, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
    Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- When `U x₁ = 1`, the quantum fidelity kernel reduces to `‖(U x₂) z₀ z₀‖²`. -/
theorem fidelityKernel_eq_norm_entry_sq_of_one_left (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι)
    {x₁ x₂ : X} (h₁ : U x₁ = 1) :
    fidelityKernel U z₀ x₁ x₂ = ‖(U x₂ : Matrix ι ι ℂ) z₀ z₀‖ ^ 2 := by
  rw [fidelityKernel_eq_norm_inner_sq]
  congr 2
  rw [PiLp.inner_apply]
  have hterm : ∀ a : ι,
      inner ℂ ((featureState U z₀ x₁).ofLp a) ((featureState U z₀ x₂).ofLp a) =
        if a = z₀ then (U x₂ : Matrix ι ι ℂ) z₀ z₀ else 0 := by
    intro a
    rw [featureState_apply, featureState_apply, h₁]
    by_cases ha : a = z₀
    · subst ha
      simp
    · simp [ha]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The compute-uncompute fidelity kernel equals the probability of measuring basis state `z₀`
after applying `U(x₁)† U(x₂)` to `|z₀⟩` (`main.tex:483, 490`). -/
theorem fidelityKernel_eq_measureProb (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x₁ x₂ : X) :
    fidelityKernel U z₀ x₁ x₂ =
      Cslib.Quantum.measureProb
        (Cslib.Quantum.unitaryEquiv ((U x₁)⁻¹ * U x₂) (Cslib.Quantum.ket z₀)) {z₀} := by
  unfold fidelityKernel
  rw [Cslib.Quantum.measureProb, Finset.sum_singleton]
  have hinner :
      inner ℂ (Cslib.Quantum.ket z₀)
        (Cslib.Quantum.unitaryEquiv ((U x₁)⁻¹ * U x₂) (Cslib.Quantum.ket z₀)) =
      (Cslib.Quantum.unitaryEquiv ((U x₁)⁻¹ * U x₂) (Cslib.Quantum.ket z₀)).ofLp z₀ := by
    rw [PiLp.inner_apply]
    simp [Cslib.Quantum.ket_apply]
  rw [hinner]

/-- Hilbert-Schmidt inner product identity (`main.tex:490`): the quantum fidelity kernel equals
`Tr(ρ(x₁)† ρ(x₂))` where `ρ(x) = |ϕ(x)⟩⟨ϕ(x)|` is the pure feature density matrix. -/
theorem fidelityKernel_eq_trace_density (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x₁ x₂ : X) :
    ((fidelityKernel U z₀ x₁ x₂ : ℝ) : ℂ) =
      ((featureDensity U z₀ x₁)ᴴ * featureDensity U z₀ x₂).trace := by
  rw [fidelityKernel_eq_norm_inner_sq]
  have htr :
      ((featureDensity U z₀ x₁)ᴴ * featureDensity U z₀ x₂).trace =
        inner ℂ (featureState U z₀ x₁) (featureState U z₀ x₂) *
          starRingEnd ℂ (inner ℂ (featureState U z₀ x₁) (featureState U z₀ x₂)) := by
    simp only [featureDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply, PiLp.inner_apply,
      RCLike.inner_apply]
    rw [map_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.star_def]
    ring
  rw [htr, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Symmetry of the quantum fidelity kernel: `k(x₁, x₂) = k(x₂, x₁)`. -/
theorem fidelityKernel_comm (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x₁ x₂ : X) :
    fidelityKernel U z₀ x₁ x₂ = fidelityKernel U z₀ x₂ x₁ := by
  rw [fidelityKernel_eq_norm_inner_sq, fidelityKernel_eq_norm_inner_sq, ← inner_conj_symm,
    RCLike.norm_conj]

/-- Diagonal unitarity of the quantum fidelity kernel: `k(x, x) = 1`. -/
@[simp]
theorem fidelityKernel_self (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x : X) :
    fidelityKernel U z₀ x x = 1 := by
  rw [fidelityKernel_eq_norm_inner_sq, inner_self_eq_norm_sq_to_K, norm_featureState]
  norm_num

/-- Nonnegativity of the quantum fidelity kernel: `0 ≤ k(x₁, x₂)`. -/
theorem fidelityKernel_nonneg (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x₁ x₂ : X) :
    0 ≤ fidelityKernel U z₀ x₁ x₂ := by
  rw [fidelityKernel_eq_norm_inner_sq]
  exact sq_nonneg _

/-- Upper bound `k(x₁, x₂) ≤ 1` for the quantum fidelity kernel (`main.tex:490`). -/
theorem fidelityKernel_le_one (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x₁ x₂ : X) :
    fidelityKernel U z₀ x₁ x₂ ≤ 1 := by
  rw [fidelityKernel_eq_norm_inner_sq]
  have hcs : ‖inner ℂ (featureState U z₀ x₁) (featureState U z₀ x₂)‖ ≤ 1 := by
    calc ‖inner ℂ (featureState U z₀ x₁) (featureState U z₀ x₂)‖
        ≤ ‖featureState U z₀ x₁‖ * ‖featureState U z₀ x₂‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [norm_featureState, norm_featureState, mul_one]
  nlinarith [norm_nonneg (inner ℂ (featureState U z₀ x₁) (featureState U z₀ x₂))]

/-- Range bound `k(x₁, x₂) ∈ [0, 1]` explicitly noted in Section II-C (`main.tex:490`). -/
theorem fidelityKernel_mem_Icc (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x₁ x₂ : X) :
    fidelityKernel U z₀ x₁ x₂ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fidelityKernel_nonneg U z₀ x₁ x₂, fidelityKernel_le_one U z₀ x₁ x₂⟩

/-- The quantum fidelity kernel matrix is symmetric. -/
theorem fidelityKernelMatrix_isSymm {m : Type*} (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι)
    (xs : m → X) : (fidelityKernelMatrix U z₀ xs).IsSymm := by
  ext i j
  exact fidelityKernel_comm U z₀ (xs j) (xs i)

/-- The quantum fidelity kernel matrix is positive semidefinite (a valid Mercer kernel matrix),
proved directly from the Hilbert-Schmidt Gram representation
`∑ i j, v i * k(xᵢ, xⱼ) * v j = ∑ a b, ‖∑ i, v i * ρ(xᵢ)_{b,a}‖² ≥ 0`. -/
theorem fidelityKernelMatrix_posSemidef {m : Type*} [Finite m]
    (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (xs : m → X) :
    (fidelityKernelMatrix U z₀ xs).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · change (fidelityKernelMatrix U z₀ xs)ᴴ = fidelityKernelMatrix U z₀ xs
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact fidelityKernelMatrix_isSymm U z₀ xs
  have hcast :
      ((star v ⬝ᵥ (fidelityKernelMatrix U z₀ xs).mulVec v : ℝ) : ℂ) =
        ∑ a : ι, ∑ b : ι,
          (∑ j : m, (v j : ℂ) * featureDensity U z₀ (xs j) b a) *
            starRingEnd ℂ (∑ i : m, (v i : ℂ) * featureDensity U z₀ (xs i) b a) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, fidelityKernelMatrix_apply]
    push_cast
    calc ∑ i : m, (v i : ℂ) * ∑ j : m, ((fidelityKernel U z₀ (xs i) (xs j) : ℝ) : ℂ) * (v j : ℂ)
        = ∑ i : m, ∑ j : m, (v i : ℂ) * (v j : ℂ) *
            ((featureDensity U z₀ (xs i))ᴴ * featureDensity U z₀ (xs j)).trace := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [fidelityKernel_eq_trace_density]
          ring
      _ = ∑ i : m, ∑ j : m, ∑ a : ι, ∑ b : ι,
            ((v j : ℂ) * featureDensity U z₀ (xs j) b a) *
              starRingEnd ℂ ((v i : ℂ) * featureDensity U z₀ (xs i) b a) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Finset.mul_sum, Complex.star_def, map_mul, Complex.conj_ofReal]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
      _ = ∑ a : ι, ∑ b : ι, ∑ i : m, ∑ j : m,
            ((v j : ℂ) * featureDensity U z₀ (xs j) b a) *
              starRingEnd ℂ ((v i : ℂ) * featureDensity U z₀ (xs i) b a) := by
          rw [Finset.sum_comm]
          trans ∑ j : m, ∑ a : ι, ∑ b : ι, ∑ i : m,
              ((v j : ℂ) * featureDensity U z₀ (xs j) b a) *
                starRingEnd ℂ ((v i : ℂ) * featureDensity U z₀ (xs i) b a)
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_comm]
      _ = ∑ a : ι, ∑ b : ι,
            (∑ j : m, (v j : ℂ) * featureDensity U z₀ (xs j) b a) *
              starRingEnd ℂ (∑ i : m, (v i : ℂ) * featureDensity U z₀ (xs i) b a) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
  have hre :
      star v ⬝ᵥ (fidelityKernelMatrix U z₀ xs).mulVec v =
        ∑ a : ι, ∑ b : ι, ‖∑ i : m, (v i : ℂ) * featureDensity U z₀ (xs i) b a‖ ^ 2 := by
    have h0 := congrArg Complex.re hcast
    simp only [Complex.ofReal_re, Complex.re_sum] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hre]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _

/-- Separable / tensor-product factorization of quantum fidelity kernels: if a feature map on a
bipartite Hilbert space `ι₁ × ι₂` acts as a Kronecker product `U₁(x) ⊗ U₂(x)` on `|z₁, z₂⟩`, its
fidelity kernel factors as the product of the local fidelity kernels (`main.tex:488, 626-628`). -/
theorem fidelityKernel_kronecker {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (U₁ : X → Matrix.unitaryGroup ι₁ ℂ) (U₂ : X → Matrix.unitaryGroup ι₂ ℂ)
    (U : X → Matrix.unitaryGroup (ι₁ × ι₂) ℂ)
    (hU : ∀ x, (U x : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) =
      Matrix.kronecker (U₁ x : Matrix ι₁ ι₁ ℂ) (U₂ x : Matrix ι₂ ι₂ ℂ))
    (z₁ : ι₁) (z₂ : ι₂) (x₁ x₂ : X) :
    fidelityKernel U (z₁, z₂) x₁ x₂ =
      fidelityKernel U₁ z₁ x₁ x₂ * fidelityKernel U₂ z₂ x₁ x₂ := by
  rw [fidelityKernel_eq_norm_inner_sq, fidelityKernel_eq_norm_inner_sq,
    fidelityKernel_eq_norm_inner_sq, ← mul_pow]
  congr 1
  rw [← norm_mul]
  congr 1
  simp only [featureState, PiLp.inner_apply, Cslib.Quantum.unitaryEquiv_apply, RCLike.inner_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [hU, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, map_mul]
  ring

end QuantumFeatureMap

section ExpPostProcessing

/-- Post-processed exponentiated kernel `kₚ(x₁, x₂) = exp(k(x₁, x₂))` (`main.tex:613`). -/
noncomputable def expPostKernel {X : Type*} (k : X → X → ℝ) (x₁ x₂ : X) : ℝ :=
  Real.exp (k x₁ x₂)

/-- Entrywise exponentiated kernel matrix `(exp(K i j))ᵢⱼ` (`main.tex:613`). -/
noncomputable def expPostKernelMatrix {m : Type*} (K : Matrix m m ℝ) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ Real.exp (K i j)

@[simp]
theorem expPostKernelMatrix_apply {m : Type*} (K : Matrix m m ℝ) (i j : m) :
    expPostKernelMatrix K i j = Real.exp (K i j) := by
  rfl

/-- Entrywise Hadamard power of a real matrix, defined recursively with `0`-th power the all-ones
matrix `Matrix.of fun _ _ ↦ 1`. -/
private def hadamardPow {m : Type*} (K : Matrix m m ℝ) : ℕ → Matrix m m ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | n + 1 => Matrix.hadamard (hadamardPow K n) K

private theorem hadamardPow_apply {m : Type*} (K : Matrix m m ℝ) (n : ℕ) (i j : m) :
    hadamardPow K n i j = (K i j) ^ n := by
  induction n with
  | zero => simp [hadamardPow]
  | succ n ih =>
    simp [hadamardPow, Matrix.hadamard_apply, ih, pow_succ]

private theorem posSemidef_hadamardPow {m : Type*} [Finite m]
    {K : Matrix m m ℝ} (hK : K.PosSemidef) (n : ℕ) :
    (hadamardPow K n).PosSemidef := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  induction n with
  | zero =>
    have h1 :
        hadamardPow K 0 =
          Matrix.vecMulVec (fun _ : m ↦ (1 : ℝ)) (star fun _ : m ↦ (1 : ℝ)) := by
      ext i j
      simp [hadamardPow, Matrix.vecMulVec_apply]
    rw [h1]
    exact Matrix.posSemidef_vecMulVec_self_star _
  | succ n ih =>
    exact ih.hadamard hK

/-- Entrywise exponentiation preserves positive semidefiniteness of real matrices: if `K` is a
positive semidefinite kernel matrix, then `expPostKernelMatrix K` is also positive semidefinite
(justifying the post-processing `kₚ(xᵢ, xⱼ) = e^{k(xᵢ, xⱼ)}` in Section IV-B, `main.tex:613`). -/
theorem expPostKernelMatrix_posSemidef {m : Type*} [Finite m]
    {K : Matrix m m ℝ} (hK : K.PosSemidef) :
    (expPostKernelMatrix K).PosSemidef := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let S : ℕ → Matrix m m ℝ := fun N ↦
    ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹) • hadamardPow K n
  have hS_psd : ∀ N, (S N).PosSemidef := by
    intro N
    induction N with
    | zero =>
      simpa [S] using Matrix.PosSemidef.zero (n := m) (R := ℝ)
    | succ N ih =>
      rw [show S (N + 1) = S N + ((N.factorial : ℝ)⁻¹) • hadamardPow K N from
        Finset.sum_range_succ _ N]
      exact ih.add ((posSemidef_hadamardPow hK N).smul (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have htend : Filter.Tendsto S Filter.atTop (nhds (expPostKernelMatrix K)) := by
    change Filter.Tendsto (fun N i j ↦ S N i j) Filter.atTop
      (nhds (fun i j ↦ expPostKernelMatrix K i j))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have hexp :
        HasSum (fun n : ℕ ↦ (K i j) ^ n / (n.factorial : ℝ)) (Real.exp (K i j)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (K i j)
    have hlim := hexp.tendsto_sum_nat
    refine hlim.congr fun N ↦ ?_
    simp only [S, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hadamardPow_apply,
      div_eq_inv_mul]
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto htend (Filter.Eventually.of_forall hS_psd)

/-- The exponentiated quantum fidelity kernel matrix is positive semidefinite (`main.tex:613`). -/
theorem expPostKernelMatrix_fidelity_posSemidef {X ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Finite m] (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (xs : m → X) :
    (expPostKernelMatrix (fidelityKernelMatrix U z₀ xs)).PosSemidef :=
  expPostKernelMatrix_posSemidef (fidelityKernelMatrix_posSemidef U z₀ xs)

/-- Range bound `1 ≤ exp(k(x₁, x₂)) ≤ exp(1)` for the exponentiated quantum fidelity kernel
(`main.tex:490, 613`). -/
theorem expPostKernel_fidelity_mem_Icc {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x₁ x₂ : X) :
    expPostKernel (fidelityKernel U z₀) x₁ x₂ ∈ Set.Icc (1 : ℝ) (Real.exp 1) := by
  have hmem := fidelityKernel_mem_Icc U z₀ x₁ x₂
  constructor
  · simpa [expPostKernel] using Real.exp_le_exp.mpr hmem.1
  · exact Real.exp_le_exp.mpr hmem.2

/-- Diagonal value `exp(k(x, x)) = exp(1)` for the exponentiated quantum fidelity kernel. -/
@[simp]
theorem expPostKernel_fidelity_self {X ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : X → Matrix.unitaryGroup ι ℂ) (z₀ : ι) (x : X) :
    expPostKernel (fidelityKernel U z₀) x x = Real.exp 1 := by
  simp [expPostKernel, fidelityKernel_self]

end ExpPostProcessing

section ZZInteraction

/-- Classical second-order Pauli-Z interaction function `φ(x, y) = (π - x)(π - y)` used in the
ZZ Feature Map (Section IV-B, `main.tex:639`). -/
noncomputable def zzInteractionPhase (x y : ℝ) : ℝ :=
  (Real.pi - x) * (Real.pi - y)

/-- Symmetry of the ZZ interaction phase `φ(x, y) = φ(y, x)`. -/
theorem zzInteractionPhase_comm (x y : ℝ) :
    zzInteractionPhase x y = zzInteractionPhase y x :=
  mul_comm _ _

/-- On the scaled feature domain `[-π, π] × [-π, π]` (`main.tex:613, 639`), the ZZ interaction
phase lies in `[0, 4π²]`. -/
theorem zzInteractionPhase_mem_Icc {x y : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : y ∈ Set.Icc (-Real.pi) Real.pi) :
    zzInteractionPhase x y ∈ Set.Icc (0 : ℝ) (4 * Real.pi ^ 2) := by
  unfold zzInteractionPhase
  have hx0 : 0 ≤ Real.pi - x := sub_nonneg.mpr hx.2
  have hy0 : 0 ≤ Real.pi - y := sub_nonneg.mpr hy.2
  have hx2 : Real.pi - x ≤ 2 * Real.pi := by linarith [hx.1]
  have hy2 : Real.pi - y ≤ 2 * Real.pi := by linarith [hy.1]
  constructor
  · exact mul_nonneg hx0 hy0
  · nlinarith [Real.pi_pos]

/-- Lower endpoint sharpness for `zzInteractionPhase`: `φ(π, y) = 0`. -/
@[simp]
theorem zzInteractionPhase_pi_left (y : ℝ) : zzInteractionPhase Real.pi y = 0 := by
  simp [zzInteractionPhase]

/-- Upper endpoint sharpness for `zzInteractionPhase`: `φ(-π, -π) = 4π²`. -/
theorem zzInteractionPhase_neg_pi :
    zzInteractionPhase (-Real.pi) (-Real.pi) = 4 * Real.pi ^ 2 := by
  unfold zzInteractionPhase
  ring

end ZZInteraction

end

end Papers.arxiv_2506_17824
