module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Lin, "Dissipative Preparation of
   Many-Body Quantum States: Towards Practical Quantum Advantage", arXiv:2505.21308,
   https://arxiv.org/abs/2505.21308, DOI: https://doi.org/10.1063/5.0283315. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.CStarAlgebra.Action.Gibbs
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Core Lindblad Dynamics and State-Preparation Primitives (`arXiv:2505.21308`, §§2.1, 2.3)

This module formalizes the core mathematical definitions and baseline properties of continuous-time
Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) master equations, coherent state-preparation success
probabilities, trace-distance mixing times, and finite-dimensional Gibbs density matrices from
Lin Lin, *Dissipative Preparation of Many-Body Quantum States: Towards Practical Quantum
Advantage* (`arXiv:2505.21308`, §§2.1 and 2.3; Equations `(1)`–`(2)`, `(9)`, `(11)`–`(12)`,
`(14)`, `(16)`).

## Main definitions

- `Papers.arxiv_2505_21308.commutator`, `anticommutator`: matrix commutator `[A, B]` and
  anticommutator `{A, B}`.
- `Papers.arxiv_2505_21308.coherentLindbladian`, `dissipator`, `lindbladian`: the coherent part
  `ℒ_G(ρ) = -i[G, ρ]`, single-jump dissipator `ℒ_K(ρ) = K ρ K† - (1/2) {K† K, ρ}`, and full
  GKSL generator `ℒ = ℒ_G + ∑_j ℒ_{K_j}` (`eq:lindblad`, `main.tex:257`).
- `Papers.arxiv_2505_21308.lindbladianDual`: the Heisenberg-picture adjoint generator `ℒ†`.
- `Papers.arxiv_2505_21308.lindbladFlow`: the continuous-time semigroup `e^{t ℒ}` solving
  `d/dt ρ(t) = ℒ(ρ(t))` (`main.tex:261`).
- `Papers.arxiv_2505_21308.lindbladianBlockEncodingNorm`: `‖ℒ‖_be = ‖G‖ + (1/2) ∑_j ‖K_j‖²`
  (`main.tex:309`).
- `Papers.arxiv_2505_21308.coherentPostMeasState`, `coherentSuccessProb`: post-measurement
  unnormalized state and ancilla-`0` success probability (`main.tex:339–343`).
- `Papers.arxiv_2505_21308.mixingTime`: worst-case trace-distance mixing time `τ_mix(η)`
  (`eqn:mixing_tracedistance`, `main.tex:353`).
- `Papers.arxiv_2505_21308.gibbsPartitionFunction`, `gibbsDensityMatrix`: partition function
  `𝒵_β = Tr(e^{-β H})` and Gibbs density matrix `σ_β = e^{-β H} / 𝒵_β` (`eqn:gibbs`,
  `main.tex:380`).

## Main results

- `trace_lindbladian`, `isHermitian_lindbladian`: trace annihilation and Hermiticity preservation
  of GKSL generators.
- `trace_lindbladian_mul`, `trace_conjTranspose_lindbladian_mul`, `lindbladianDual_one`:
  duality between Schrödinger-picture `ℒ` and unital Heisenberg-picture `ℒ†`.
- `hasDerivAt_lindbladFlow`, `lindbladFlow_zero`, `lindbladFlow_add`, `trace_lindbladFlow`,
  `isHermitian_lindbladFlow`: differential equation, semigroup law, trace preservation, and
  Hermiticity preservation of `e^{t ℒ}`.
- `lindbladFlow_eq_self_iff`: fixed-point equivalence `(∀ t, e^{t ℒ}(σ) = σ) ↔ ℒ(σ) = 0`.
- `coherentSuccessProb_eq_trace_postMeasState`, `coherentSuccessProb_nonneg`,
  `coherentSuccessProb_le_one`: basic properties of coherent post-selection probability.
- `isDensityMatrix_gibbsDensityMatrix`, `trace_gibbsDensityMatrix_mul_eq_gibbsState`: positivity,
  unit trace, and exact equivalence with `TauCeti`'s `Matrix.gibbsState`.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2505_21308

/-! ### Commutator, anticommutator, and GKSL Lindbladian (§2.1, Eq. `eq:lindblad`) -/

section Lindbladian

variable {ι : Type*} [Fintype ι]

/-- The matrix commutator `[A, B] = A * B - B * A`. -/
def commutator (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- The matrix anticommutator `{A, B} = A * B + B * A`. -/
def anticommutator (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B + B * A

/-- Explicit formula for `commutator`. -/
theorem commutator_apply (A B : Matrix ι ι ℂ) : commutator A B = A * B - B * A := by
  rfl

/-- Explicit formula for `anticommutator`. -/
theorem anticommutator_apply (A B : Matrix ι ι ℂ) : anticommutator A B = A * B + B * A := by
  rfl

/-- The trace of any commutator vanishes. -/
@[simp]
theorem trace_commutator (A B : Matrix ι ι ℂ) : (commutator A B).trace = 0 := by
  rw [commutator_apply, trace_sub, trace_mul_comm A B, sub_self]

/-- The coherent part `ℒ_G(ρ) = -i [G, ρ]` of a Lindbladian (`main.tex:257`). -/
def coherentLindbladian (G : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := (-Complex.I) • commutator G ρ
  map_add' ρ σ := by
    rw [commutator_apply, commutator_apply, commutator_apply, Matrix.mul_add, Matrix.add_mul,
      ← smul_add]
    congr 1
    abel
  map_smul' c ρ := by
    rw [commutator_apply, commutator_apply, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
      ← smul_sub, smul_comm]

/-- Explicit action of `coherentLindbladian G`. -/
theorem coherentLindbladian_apply (G ρ : Matrix ι ι ℂ) :
    coherentLindbladian G ρ = (-Complex.I) • (G * ρ - ρ * G) := by
  rfl

/-- The single-jump dissipative part `ℒ_K(ρ) = K ρ K† - (1/2) {K† K, ρ}` (`main.tex:257`). -/
def dissipator (K : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := K * ρ * Kᴴ - (2⁻¹ : ℂ) • anticommutator (Kᴴ * K) ρ
  map_add' ρ σ := by
    simp only [anticommutator_apply, Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c ρ := by
    rw [anticommutator_apply, anticommutator_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, ← smul_add, smul_comm (2⁻¹ : ℂ) c,
      ← smul_sub]

/-- Explicit action of `dissipator K`. -/
theorem dissipator_apply (K ρ : Matrix ι ι ℂ) :
    dissipator K ρ = K * ρ * Kᴴ - (2⁻¹ : ℂ) • (Kᴴ * K * ρ + ρ * (Kᴴ * K)) := by
  rfl

/-- The GKSL Lindblad generator `ℒ(ρ) = -i [G, ρ] + ∑_{j ∈ s} ℒ_{K_j}(ρ)` (`eq:lindblad`,
`main.tex:257`). -/
def lindbladian (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  coherentLindbladian G + ∑ j ∈ s, dissipator (K j)

/-- Explicit action of `lindbladian G s K`. -/
theorem lindbladian_apply (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    lindbladian G s K ρ =
      coherentLindbladian G ρ + ∑ j ∈ s, dissipator (K j) ρ := by
  simp [lindbladian]

/-- The Heisenberg-picture (dual) GKSL Lindbladian
`ℒ†(X) = i [G, X] + ∑_{j ∈ s} (K_j† X K_j - (1/2) {K_j† K_j, X})`. -/
def lindbladianDual (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X :=
    Complex.I • commutator G X +
      ∑ j ∈ s, ((K j)ᴴ * X * K j - (2⁻¹ : ℂ) • anticommutator ((K j)ᴴ * K j) X)
  map_add' X Y := by
    have h1 : Complex.I • commutator G (X + Y) =
        Complex.I • commutator G X + Complex.I • commutator G Y := by
      rw [commutator_apply, commutator_apply, commutator_apply, Matrix.mul_add, Matrix.add_mul,
        ← smul_add]
      congr 1
      abel
    have h2 : ∀ j ∈ s,
        (K j)ᴴ * (X + Y) * K j - (2⁻¹ : ℂ) • anticommutator ((K j)ᴴ * K j) (X + Y) =
          ((K j)ᴴ * X * K j - (2⁻¹ : ℂ) • anticommutator ((K j)ᴴ * K j) X) +
            ((K j)ᴴ * Y * K j - (2⁻¹ : ℂ) • anticommutator ((K j)ᴴ * K j) Y) := by
      intro j _
      simp only [anticommutator_apply, Matrix.mul_add, Matrix.add_mul, smul_add]
      abel
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib]
    abel
  map_smul' c X := by
    have h1 : Complex.I • commutator G (c • X) = c • (Complex.I • commutator G X) := by
      rw [commutator_apply, commutator_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
        smul_comm]
    have h2 : ∀ j ∈ s,
        (K j)ᴴ * (c • X) * K j - (2⁻¹ : ℂ) • anticommutator ((K j)ᴴ * K j) (c • X) =
          c • ((K j)ᴴ * X * K j - (2⁻¹ : ℂ) • anticommutator ((K j)ᴴ * K j) X) := by
      intro j _
      rw [anticommutator_apply, anticommutator_apply, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm (2⁻¹ : ℂ) c, ← smul_sub]
    rw [h1, Finset.sum_congr rfl h2, ← Finset.smul_sum, RingHom.id_apply, ← smul_add]

/-- Explicit action of `lindbladianDual G s K`. -/
theorem lindbladianDual_apply (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) :
    lindbladianDual G s K X =
      Complex.I • (G * X - X * G) +
        ∑ j ∈ s, ((K j)ᴴ * X * K j - (2⁻¹ : ℂ) • ((K j)ᴴ * K j * X + X * ((K j)ᴴ * K j))) := by
  rfl

/-- The Heisenberg-picture Lindbladian annihilates the identity matrix (unitality). -/
@[simp]
theorem lindbladianDual_one [DecidableEq ι] (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) :
    lindbladianDual G s K 1 = 0 := by
  rw [lindbladianDual_apply, Matrix.mul_one, Matrix.one_mul, sub_self, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [← two_smul ℂ ((K j)ᴴ * K j), smul_smul]
  norm_num

/-- The coherent Lindbladian is trace-annihilating. -/
@[simp]
theorem trace_coherentLindbladian (G ρ : Matrix ι ι ℂ) :
    (coherentLindbladian G ρ).trace = 0 := by
  rw [coherentLindbladian_apply, trace_smul, trace_sub, trace_mul_comm G ρ, sub_self, smul_zero]

/-- Each single-jump dissipator is trace-annihilating. -/
@[simp]
theorem trace_dissipator (K ρ : Matrix ι ι ℂ) : (dissipator K ρ).trace = 0 := by
  rw [dissipator_apply, trace_sub, trace_smul, trace_add, trace_mul_cycle K ρ Kᴴ,
    trace_mul_comm ρ (Kᴴ * K), ← two_mul, smul_eq_mul]
  ring

/-- Every GKSL Lindbladian is trace-annihilating (`Tr(ℒ(ρ)) = 0`). -/
@[simp]
theorem trace_lindbladian (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : (lindbladian G s K ρ).trace = 0 := by
  rw [lindbladian_apply, trace_add, trace_coherentLindbladian, zero_add, trace_sum]
  exact Finset.sum_eq_zero fun j _ ↦ trace_dissipator (K j) ρ

/-- When `G` is Hermitian, `coherentLindbladian G` preserves Hermiticity. -/
theorem isHermitian_coherentLindbladian {G ρ : Matrix ι ι ℂ}
    (hG : G.IsHermitian) (hρ : ρ.IsHermitian) :
    (coherentLindbladian G ρ).IsHermitian := by
  rw [Matrix.IsHermitian, coherentLindbladian_apply, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_mul, hG.eq, hρ.eq, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg, neg_smul, ← smul_neg, neg_sub]

/-- Every dissipator preserves Hermiticity. -/
theorem isHermitian_dissipator (K : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (dissipator K ρ).IsHermitian := by
  rw [Matrix.IsHermitian, dissipator_apply]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
    conjTranspose_add, hρ.eq, star_inv₀, star_ofNat, Matrix.mul_assoc]
  rw [add_comm (ρ * (Kᴴ * K))]

/-- When `G` is Hermitian, `lindbladian G s K` preserves Hermiticity. -/
theorem isHermitian_lindbladian {G ρ : Matrix ι ι ℂ} {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (hG : G.IsHermitian) (hρ : ρ.IsHermitian) :
    (lindbladian G s K ρ).IsHermitian := by
  rw [lindbladian_apply]
  refine (isHermitian_coherentLindbladian hG hρ).add ?_
  rw [Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (isHermitian_dissipator (K j) hρ).eq

/-- Trace duality `Tr(ℒ(ρ) X) = Tr(ρ ℒ†(X))` between `lindbladian` and `lindbladianDual`. -/
theorem trace_lindbladian_mul (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (ρ X : Matrix ι ι ℂ) :
    (lindbladian G s K ρ * X).trace = (ρ * lindbladianDual G s K X).trace := by
  rw [lindbladian_apply, lindbladianDual_apply, Matrix.add_mul, Matrix.mul_add, trace_add,
    trace_add, Finset.sum_mul, Matrix.mul_sum, trace_sum, trace_sum]
  congr 1
  · rw [coherentLindbladian_apply, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
      Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      trace_mul_comm G (ρ * X), ← Matrix.mul_assoc ρ X G, trace_mul_comm ρ (G * X),
      smul_eq_mul, smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dissipator_apply, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, trace_smul, Matrix.add_mul, Matrix.mul_add, trace_add,
      trace_add]
    have h1 : (K j * ρ * (K j)ᴴ * X).trace = (ρ * ((K j)ᴴ * X * K j)).trace := by
      calc (K j * ρ * (K j)ᴴ * X).trace
          = (K j * (ρ * ((K j)ᴴ * X))).trace := by simp only [Matrix.mul_assoc]
        _ = (ρ * ((K j)ᴴ * X) * K j).trace := trace_mul_comm _ _
        _ = (ρ * ((K j)ᴴ * X * K j)).trace := by simp only [Matrix.mul_assoc]
    have h2 : ((K j)ᴴ * K j * ρ * X).trace = (ρ * (X * ((K j)ᴴ * K j))).trace := by
      calc ((K j)ᴴ * K j * ρ * X).trace
          = ((K j)ᴴ * K j * (ρ * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (ρ * X * ((K j)ᴴ * K j)).trace := trace_mul_comm _ _
        _ = (ρ * (X * ((K j)ᴴ * K j))).trace := by simp only [Matrix.mul_assoc]
    have h3 : (ρ * ((K j)ᴴ * K j) * X).trace = (ρ * ((K j)ᴴ * K j * X)).trace := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, add_comm ((ρ * (X * ((K j)ᴴ * K j))).trace)]

/-- Hilbert–Schmidt adjoint relation `Tr((ℒ(ρ))† X) = Tr(ρ† ℒ†(X))` when `G` is Hermitian. -/
theorem trace_conjTranspose_lindbladian_mul {G : Matrix ι ι ℂ} {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (hG : G.IsHermitian) (ρ X : Matrix ι ι ℂ) :
    ((lindbladian G s K ρ)ᴴ * X).trace = (ρᴴ * lindbladianDual G s K X).trace := by
  have hconj : (lindbladian G s K ρ)ᴴ = lindbladian G s K ρᴴ := by
    rw [lindbladian_apply, lindbladian_apply, conjTranspose_add, conjTranspose_sum]
    congr 1
    · rw [coherentLindbladian_apply, coherentLindbladian_apply, conjTranspose_smul,
        conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hG.eq, star_neg,
        Complex.star_def, Complex.conj_I, neg_neg, neg_smul, ← smul_neg, neg_sub]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dissipator_apply, dissipator_apply]
      simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_smul, conjTranspose_add, star_inv₀, star_ofNat, Matrix.mul_assoc]
      rw [add_comm (ρᴴ * ((K j)ᴴ * K j))]
  rw [hconj, trace_lindbladian_mul]

/-- If `K |ψ⟩ = 0`, then the dissipator `ℒ_K` annihilates the pure state `|ψ⟩⟨ψ|`
(`eqn:annihilation_cond`, `main.tex:435`). -/
theorem dissipator_pureState_eq_zero_of_mulVec_eq_zero (K : Matrix ι ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hKψ : K *ᵥ ψ.ofLp = 0) :
    dissipator K (Cslib.Quantum.pureState ψ) = 0 := by
  have hKρ : K * Cslib.Quantum.pureState ψ = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.zero_apply]
    have hmul : ∑ x : ι, K i x * (ψ.ofLp x * star (ψ.ofLp j)) =
        (∑ x : ι, K i x * ψ.ofLp x) * star (ψ.ofLp j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
    rw [hmul]
    have hi : ∑ x : ι, K i x * ψ.ofLp x = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hKψ i
    rw [hi, zero_mul]
  have hρK : Cslib.Quantum.pureState ψ * Kᴴ = 0 := by
    have hself : (Cslib.Quantum.pureState ψ)ᴴ = Cslib.Quantum.pureState ψ :=
      (Cslib.Quantum.posSemidef_pureState ψ).isHermitian.eq
    calc Cslib.Quantum.pureState ψ * Kᴴ
        = (Cslib.Quantum.pureState ψ)ᴴ * Kᴴ := by rw [hself]
      _ = (K * Cslib.Quantum.pureState ψ)ᴴ := (conjTranspose_mul _ _).symm
      _ = 0 := by rw [hKρ, conjTranspose_zero]
  rw [dissipator_apply, hKρ, Matrix.zero_mul, Matrix.mul_assoc Kᴴ K, hKρ, Matrix.mul_zero,
    ← Matrix.mul_assoc (Cslib.Quantum.pureState ψ) Kᴴ K, hρK, Matrix.zero_mul, add_zero,
    smul_zero, sub_self]

/-- If `G` is Hermitian and `|ψ⟩` is an eigenstate of `G` with real eigenvalue `E`, then the
coherent part `-i [G, |ψ⟩⟨ψ|]` vanishes. -/
theorem coherentLindbladian_pureState_eq_zero_of_eigenvector {G : Matrix ι ι ℂ}
    (hG : G.IsHermitian) {ψ : EuclideanSpace ℂ ι} {E : ℝ}
    (hE : G *ᵥ ψ.ofLp = (E : ℂ) • ψ.ofLp) :
    coherentLindbladian G (Cslib.Quantum.pureState ψ) = 0 := by
  have hGρ : G * Cslib.Quantum.pureState ψ = (E : ℂ) • Cslib.Quantum.pureState ψ := by
    ext i j
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.smul_apply, smul_eq_mul]
    have hmul : ∑ x : ι, G i x * (ψ.ofLp x * star (ψ.ofLp j)) =
        (∑ x : ι, G i x * ψ.ofLp x) * star (ψ.ofLp j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
    rw [hmul]
    have hi : ∑ x : ι, G i x * ψ.ofLp x = (E : ℂ) * ψ.ofLp i := by
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congr_fun hE i
    rw [hi, mul_assoc]
  have hρG : Cslib.Quantum.pureState ψ * G = (E : ℂ) • Cslib.Quantum.pureState ψ := by
    have hself : (Cslib.Quantum.pureState ψ)ᴴ = Cslib.Quantum.pureState ψ :=
      (Cslib.Quantum.posSemidef_pureState ψ).isHermitian.eq
    calc Cslib.Quantum.pureState ψ * G
        = (Cslib.Quantum.pureState ψ)ᴴ * Gᴴ := by rw [hself, hG.eq]
      _ = (G * Cslib.Quantum.pureState ψ)ᴴ := (conjTranspose_mul _ _).symm
      _ = ((E : ℂ) • Cslib.Quantum.pureState ψ)ᴴ := by rw [hGρ]
      _ = (E : ℂ) • Cslib.Quantum.pureState ψ := by
        rw [conjTranspose_smul, hself, Complex.star_def, Complex.conj_ofReal]
  rw [coherentLindbladian_apply, hGρ, hρG, sub_self, smul_zero]

/-- The block-encoding norm `‖ℒ‖_be := ‖G‖ + (1/2) ∑_{j ∈ s} ‖K_j‖²` (`main.tex:309`), using the
canonical `ℓ²` operator norm on matrices. -/
def lindbladianBlockEncodingNorm [DecidableEq ι] (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) : ℝ :=
  ‖G‖ + (2 : ℝ)⁻¹ * ∑ j ∈ s, ‖K j‖ ^ 2

/-- The block-encoding norm `‖ℒ‖_be` is nonnegative. -/
theorem lindbladianBlockEncodingNorm_nonneg [DecidableEq ι] (G : Matrix ι ι ℂ) {α : Type*}
    (s : Finset α) (K : α → Matrix ι ι ℂ) : 0 ≤ lindbladianBlockEncodingNorm G s K := by
  unfold lindbladianBlockEncodingNorm
  exact add_nonneg (norm_nonneg G)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))

end Lindbladian

/-! ### Lindblad semigroup `e^{t ℒ}` (§2.1, Eq. `(2)`, and §2.3, Eq. `(9)`) -/

section LindbladFlow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuous-time Lindblad evolution `e^{t ℒ}` as a continuous linear operator on
`Matrix ι ι ℂ` (`main.tex:261`). -/
def lindbladFlow (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  NormedSpace.exp ((t : ℂ) • (lindbladian G s K).toContinuousLinearMap)

/-- Exponential formula for `lindbladFlow`. -/
theorem lindbladFlow_eq_exp (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ)
    (t : ℝ) :
    lindbladFlow G s K t =
      NormedSpace.exp ((t : ℂ) • (lindbladian G s K).toContinuousLinearMap) := by
  rfl

/-- At `t = 0`, the Lindblad semigroup is the identity map. -/
@[simp]
theorem lindbladFlow_zero (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ) :
    lindbladFlow G s K 0 = ContinuousLinearMap.id ℂ (Matrix ι ι ℂ) := by
  simp only [lindbladFlow, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  rfl

/-- Semigroup law `e^{(t₁ + t₂) ℒ} = e^{t₁ ℒ} ∘ e^{t₂ ℒ}`. -/
theorem lindbladFlow_add (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ)
    (t₁ t₂ : ℝ) :
    lindbladFlow G s K (t₁ + t₂) =
      (lindbladFlow G s K t₁).comp (lindbladFlow G s K t₂) := by
  unfold lindbladFlow
  rw [Complex.ofReal_add]
  exact ContinuousLinearMap.exp_add_smul _ (t₁ : ℂ) (t₂ : ℂ)

/-- Semigroup action on a matrix `ρ`. -/
theorem lindbladFlow_add_apply (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (t₁ t₂ : ℝ) (ρ : Matrix ι ι ℂ) :
    lindbladFlow G s K (t₁ + t₂) ρ = lindbladFlow G s K t₁ (lindbladFlow G s K t₂ ρ) := by
  rw [lindbladFlow_add, ContinuousLinearMap.comp_apply]

/-- Iterating a time-`Δt` Lindblad flow `r` times gives evolution for time `r * Δt`. -/
theorem lindbladFlow_iterate (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (dt : ℝ) (r : ℕ) (ρ : Matrix ι ι ℂ) :
    (lindbladFlow G s K dt)^[r] ρ = lindbladFlow G s K ((r : ℝ) * dt) ρ := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← lindbladFlow_add_apply]
    congr 2
    push_cast
    ring

/-- The Lindblad flow solves the GKSL master equation `d/dt (e^{t ℒ}(ρ)) = ℒ(e^{t ℒ}(ρ))`
(`eq:lindblad`, `main.tex:257–261`). -/
theorem hasDerivAt_lindbladFlow (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ lindbladFlow G s K u ρ)
      (lindbladian G s K (lindbladFlow G s K t ρ)) t := by
  let L : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := (lindbladian G s K).toContinuousLinearMap
  have hcomm : NormedSpace.exp ((t : ℂ) • L) * L = L * NormedSpace.exp ((t : ℂ) • L) :=
    (Commute.smul_left (Commute.refl L) (t : ℂ)).exp_left.eq
  have h1 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • L))
      (L * NormedSpace.exp ((t : ℂ) • L)) (t : ℂ) := by
    rw [← hcomm]
    exact hasDerivAt_exp_smul_const L (t : ℂ)
  have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • L))
      (L * NormedSpace.exp ((t : ℂ) • L)) t := by
    have hcomp := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      Complex.ofRealCLM.hasDerivAt
    simpa [Function.comp_def] using hcomp
  have hev : HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp ((u : ℂ) • L)) ρ)
      ((L * NormedSpace.exp ((t : ℂ) • L)) ρ) t := by
    have hcomp :=
      ((ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) ρ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        t h2
    simpa [Function.comp_def] using hcomp
  simpa [lindbladFlow, L] using hev

/-- If `ℒ(σ) = 0`, then `σ` is a fixed point of `e^{t ℒ}` for all `t : ℝ` (`main.tex:330`). -/
theorem lindbladFlow_eq_self_of_lindbladian_eq_zero (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) {σ : Matrix ι ι ℂ} (hσ : lindbladian G s K σ = 0) (t : ℝ) :
    lindbladFlow G s K t σ = σ := by
  unfold lindbladFlow
  have hsmul : ((t : ℂ) • (lindbladian G s K).toContinuousLinearMap) σ = 0 := by
    simp [hσ]
  exact ContinuousLinearMap.exp_apply_of_apply_eq_zero hsmul

/-- Conversely, if `e^{t ℒ}(σ) = σ` for all `t : ℝ`, then `ℒ(σ) = 0` (`main.tex:330`). -/
theorem lindbladian_eq_zero_of_forall_lindbladFlow_eq_self (G : Matrix ι ι ℂ) {α : Type*}
    (s : Finset α) (K : α → Matrix ι ι ℂ) {σ : Matrix ι ι ℂ}
    (hσ : ∀ t : ℝ, lindbladFlow G s K t σ = σ) :
    lindbladian G s K σ = 0 := by
  have hd1 := hasDerivAt_lindbladFlow G s K σ 0
  rw [lindbladFlow_zero, ContinuousLinearMap.id_apply] at hd1
  have hfun : (fun u : ℝ ↦ lindbladFlow G s K u σ) = fun _ ↦ σ := funext hσ
  rw [hfun] at hd1
  exact hd1.unique (hasDerivAt_const (0 : ℝ) σ)

/-- Fixed-point characterization `e^{t ℒ}(σ) = σ` for all `t` iff `ℒ(σ) = 0` (`main.tex:330`). -/
theorem lindbladFlow_eq_self_iff (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (σ : Matrix ι ι ℂ) :
    (∀ t : ℝ, lindbladFlow G s K t σ = σ) ↔ lindbladian G s K σ = 0 :=
  ⟨lindbladian_eq_zero_of_forall_lindbladFlow_eq_self G s K,
    lindbladFlow_eq_self_of_lindbladian_eq_zero G s K⟩

/-- Continuous-time Lindblad evolution preserves the trace of every matrix. -/
theorem trace_lindbladFlow (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (t : ℝ) (ρ : Matrix ι ι ℂ) :
    (lindbladFlow G s K t ρ).trace = ρ.trace := by
  let trCLM : Matrix ι ι ℂ →L[ℂ] ℂ := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ trCLM (lindbladFlow G s K v ρ)) 0 u := by
    intro u
    have h := (trCLM.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u
      (hasDerivAt_lindbladFlow G s K ρ u)
    have hzero : (trCLM.restrictScalars ℝ) (lindbladian G s K (lindbladFlow G s K u ρ)) = 0 := by
      simp [trCLM, trace_lindbladian]
    simpa only [Function.comp_def, hzero] using h
  have hconst : trCLM (lindbladFlow G s K t ρ) = trCLM (lindbladFlow G s K 0 ρ) :=
    is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) t 0
  simpa [trCLM] using hconst

/-- When `G` is Hermitian, continuous-time Lindblad evolution preserves Hermiticity. -/
theorem isHermitian_lindbladFlow {G ρ : Matrix ι ι ℂ} {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (hG : G.IsHermitian) (hρ : ρ.IsHermitian) (t : ℝ) :
    (lindbladFlow G s K t ρ).IsHermitian := by
  let L : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := (lindbladian G s K).toContinuousLinearMap
  have hpow : ∀ n : ℕ, (((t : ℂ) • L) ^ n) ρ |>.IsHermitian := by
    intro n
    induction n with
    | zero => simpa using hρ
    | succ n ih =>
      rw [pow_succ']
      change ((t : ℂ) • L ((((t : ℂ) • L) ^ n) ρ)).IsHermitian
      have hL : (L ((((t : ℂ) • L) ^ n) ρ)).IsHermitian :=
        isHermitian_lindbladian s K hG ih
      rw [Matrix.IsHermitian, conjTranspose_smul, hL.eq, Complex.star_def, Complex.conj_ofReal]
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • ((((t : ℂ) • L) ^ n) ρ))
      (lindbladFlow G s K t ρ) := by
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • L)
    let ev := ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) ρ
    have hev := hs.map ev.toLinearMap.toAddMonoidHom ev.continuous
    exact hev.congr_fun fun _ ↦ rfl
  have hconj_sum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • ((((t : ℂ) • L) ^ n) ρ))
      (lindbladFlow G s K t ρ)ᴴ := by
    have hc : Continuous (fun M : Matrix ι ι ℂ ↦ Mᴴ) := continuous_star
    have hs := hsum.map (starAddEquiv (R := Matrix ι ι ℂ)).toAddMonoidHom hc
    refine hs.congr_fun fun n ↦ ?_
    change _ = ((n.factorial : ℂ)⁻¹ • ((((t : ℂ) • L) ^ n) ρ))ᴴ
    rw [conjTranspose_smul, (hpow n).eq]
    simp
  exact hconj_sum.unique hsum

/-- Continuous-time Lindblad evolution preserves any linear subspace invariant under `ℒ`. -/
theorem lindbladFlow_mem_of_invariant (G : Matrix ι ι ℂ) {α : Type*} (s : Finset α)
    (K : α → Matrix ι ι ℂ) (W : Submodule ℂ (Matrix ι ι ℂ))
    (hW : ∀ ρ ∈ W, lindbladian G s K ρ ∈ W) {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ W) (t : ℝ) :
    lindbladFlow G s K t ρ ∈ W := by
  let L : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ := (lindbladian G s K).toContinuousLinearMap
  have hpow : ∀ n : ℕ, (((t : ℂ) • L) ^ n) ρ ∈ W := by
    intro n
    induction n with
    | zero => simpa using hρ
    | succ n ih =>
      rw [pow_succ']
      change (t : ℂ) • L ((((t : ℂ) • L) ^ n) ρ) ∈ W
      exact W.smul_mem (t : ℂ) (hW _ ih)
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • ((((t : ℂ) • L) ^ n) ρ))
      (lindbladFlow G s K t ρ) := by
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • L)
    let ev := ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) ρ
    have hev := hs.map ev.toLinearMap.toAddMonoidHom ev.continuous
    exact hev.congr_fun fun _ ↦ rfl
  have hclosed : IsClosed (W : Set (Matrix ι ι ℂ)) := W.isClosed_of_finiteDimensional
  have hpart : ∀ N : Finset ℕ,
      (∑ n ∈ N, (n.factorial : ℂ)⁻¹ • ((((t : ℂ) • L) ^ n) ρ)) ∈ (W : Set (Matrix ι ι ℂ)) := by
    intro N
    exact W.sum_mem fun n _ ↦ W.smul_mem _ (hpow n)
  exact hclosed.mem_of_tendsto hsum (Filter.Eventually.of_forall hpart)

end LindbladFlow

/-! ### Coherent post-selection, mixing time, and Gibbs density matrix (§2.3) -/

section Ancilla

variable {α : Type*} [DecidableEq α]

/-- Computational basis ancilla state `|a₀⟩` in `EuclideanSpace ℂ α`. -/
def ancillaKet (a₀ : α) : EuclideanSpace ℂ α :=
  EuclideanSpace.single a₀ (1 : ℂ)

/-- The ancilla pure state `|a₀⟩⟨a₀|`. -/
def ancillaProj (a₀ : α) : Matrix α α ℂ :=
  Cslib.Quantum.pureState (ancillaKet a₀)

@[simp]
theorem ancillaProj_apply (a₀ i j : α) :
    ancillaProj a₀ i j = if i = a₀ ∧ j = a₀ then 1 else 0 := by
  simp only [ancillaProj, ancillaKet, Cslib.Quantum.pureState_apply, EuclideanSpace.single,
    PiLp.single_apply]
  by_cases hi : i = a₀ <;> by_cases hj : j = a₀ <;> simp [hi, hj]

/-- The ancilla projector `|a₀⟩⟨a₀|` is a density matrix. -/
theorem isDensityMatrix_ancillaProj [Fintype α] (a₀ : α) :
    Cslib.Quantum.IsDensityMatrix (ancillaProj a₀) := by
  apply Cslib.Quantum.isDensityMatrix_pureState
  simp [ancillaKet, EuclideanSpace.single, PiLp.norm_single]

end Ancilla

section CoherentPreparation

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- The unnormalized post-measurement state `(⟨a₀| ⊗ I) U (|a₀⟩⟨a₀| ⊗ ρ₀) U† (|a₀⟩ ⊗ I)` in
coherent state preparation (`main.tex:343`). -/
def coherentPostMeasState (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α) (ρ₀ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (U * (ancillaProj a₀ ⊗ₖ ρ₀) * Uᴴ).submatrix (fun i ↦ (a₀, i)) (fun j ↦ (a₀, j))

/-- The success probability `p_succ = Tr[(|a₀⟩⟨a₀| ⊗ I) U (|a₀⟩⟨a₀| ⊗ ρ₀) U†]` of observing the
ancilla register in state `|a₀⟩` (`main.tex:339`). -/
def coherentSuccessProb [DecidableEq ι] (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α)
    (ρ₀ : Matrix ι ι ℂ) : ℝ :=
  (((ancillaProj a₀ ⊗ₖ (1 : Matrix ι ι ℂ)) *
    (U * (ancillaProj a₀ ⊗ₖ ρ₀) * Uᴴ)).trace).re

/-- The coherent post-measurement state is positive semidefinite whenever `ρ₀` is. -/
theorem posSemidef_coherentPostMeasState (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α)
    {ρ₀ : Matrix ι ι ℂ} (hρ₀ : ρ₀.PosSemidef) :
    (coherentPostMeasState U a₀ ρ₀).PosSemidef := by
  have hk : (ancillaProj a₀ ⊗ₖ ρ₀).PosSemidef :=
    (isDensityMatrix_ancillaProj a₀).posSemidef.kronecker hρ₀
  have hconj : (U * (ancillaProj a₀ ⊗ₖ ρ₀) * Uᴴ).PosSemidef := hk.mul_mul_conjTranspose_same U
  exact hconj.submatrix (fun i ↦ (a₀, i))

/-- The coherent success probability equals the real trace of the post-measurement state. -/
theorem coherentSuccessProb_eq_trace_postMeasState [DecidableEq ι] (U : Matrix (α × ι) (α × ι) ℂ)
    (a₀ : α) (ρ₀ : Matrix ι ι ℂ) :
    coherentSuccessProb U a₀ ρ₀ = (coherentPostMeasState U a₀ ρ₀).trace.re := by
  unfold coherentSuccessProb coherentPostMeasState
  set M : Matrix (α × ι) (α × ι) ℂ := U * (ancillaProj a₀ ⊗ₖ ρ₀) * Uᴴ
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, ancillaProj_apply, Matrix.one_apply, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ x : α, ∑ y : α, ∑ z : ι,
        ((if x = a₀ ∧ y = a₀ then (1 : ℂ) else 0) * if i = z then 1 else 0) * M (y, z) (x, i)
      = ∑ x : α, ∑ y : α,
          (if x = a₀ ∧ y = a₀ then (1 : ℂ) else 0) * M (y, i) (x, i) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        simp
    _ = M (a₀, i) (a₀, i) := by
        simp [ite_and]

/-- The coherent success probability is nonnegative for every positive semidefinite `ρ₀`. -/
theorem coherentSuccessProb_nonneg [DecidableEq ι] (U : Matrix (α × ι) (α × ι) ℂ) (a₀ : α)
    {ρ₀ : Matrix ι ι ℂ} (hρ₀ : ρ₀.PosSemidef) :
    0 ≤ coherentSuccessProb U a₀ ρ₀ := by
  rw [coherentSuccessProb_eq_trace_postMeasState]
  exact (Complex.nonneg_iff.mp (posSemidef_coherentPostMeasState U a₀ hρ₀).trace_nonneg).1

/-- For unitary `U` and a density matrix `ρ₀`, the coherent success probability is at most `1`. -/
theorem coherentSuccessProb_le_one [DecidableEq ι] {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (α × ι) ℂ) (a₀ : α) {ρ₀ : Matrix ι ι ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀) :
    coherentSuccessProb U a₀ ρ₀ ≤ 1 := by
  rw [coherentSuccessProb_eq_trace_postMeasState]
  let M : Matrix (α × ι) (α × ι) ℂ := U * (ancillaProj a₀ ⊗ₖ ρ₀) * Uᴴ
  have hM_psd : M.PosSemidef :=
    ((isDensityMatrix_ancillaProj a₀).posSemidef.kronecker
      hρ₀.posSemidef).mul_mul_conjTranspose_same U
  have hM_tr : M.trace = 1 := by
    have hU' : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    calc M.trace
        = (U * (ancillaProj a₀ ⊗ₖ ρ₀) * Uᴴ).trace := rfl
      _ = (Uᴴ * (U * (ancillaProj a₀ ⊗ₖ ρ₀))).trace := trace_mul_comm _ _
      _ = ((Uᴴ * U) * (ancillaProj a₀ ⊗ₖ ρ₀)).trace := by rw [Matrix.mul_assoc]
      _ = (ancillaProj a₀ ⊗ₖ ρ₀).trace := by rw [hU', Matrix.one_mul]
      _ = (ancillaProj a₀).trace * ρ₀.trace := trace_kronecker _ _
      _ = 1 := by rw [(isDensityMatrix_ancillaProj a₀).trace_eq_one, hρ₀.trace_eq_one, mul_one]
  have hdiag_nn : ∀ p : α × ι, 0 ≤ (M p p).re := fun p ↦
    (Complex.nonneg_iff.mp (hM_psd.diag_nonneg)).1
  have hle : (coherentPostMeasState U a₀ ρ₀).trace.re ≤ M.trace.re := by
    simp only [coherentPostMeasState, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
      Complex.re_sum, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun a : α ↦ ∑ i : ι, (M (a, i) (a, i)).re)
      (fun a _ ↦ Finset.sum_nonneg fun i _ ↦ hdiag_nn (a, i)) (Finset.mem_univ a₀)
  rw [hM_tr, Complex.one_re] at hle
  exact hle

end CoherentPreparation

section MixingAndGibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Worst-case trace-distance mixing time `τ_mix(η)` for Lindblad dynamics with target state `σ`
(`eqn:mixing_tracedistance`, `main.tex:353`). -/
def mixingTime (G : Matrix ι ι ℂ) {β : Type*} (s : Finset β) (K : β → Matrix ι ι ℂ)
    (σ : Matrix ι ι ℂ) (η : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ ρ : Matrix ι ι ℂ, Cslib.Quantum.IsDensityMatrix ρ →
    (lindbladFlow G s K t ρ - σ).traceNorm ≤ η}

/-- The mixing time is always nonnegative. -/
theorem mixingTime_nonneg (G : Matrix ι ι ℂ) {β : Type*} (s : Finset β) (K : β → Matrix ι ι ℂ)
    (σ : Matrix ι ι ℂ) (η : ℝ) : 0 ≤ mixingTime G s K σ η :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-- Tighter precision `η₁ ≤ η₂` requires at least as large a mixing time, provided the dynamics
reaches precision `η₁` in finite time. -/
theorem mixingTime_antitone (G : Matrix ι ι ℂ) {β : Type*} (s : Finset β) (K : β → Matrix ι ι ℂ)
    (σ : Matrix ι ι ℂ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (hne : ∃ t ≥ 0, ∀ ρ : Matrix ι ι ℂ, Cslib.Quantum.IsDensityMatrix ρ →
      (lindbladFlow G s K t ρ - σ).traceNorm ≤ η₁) :
    mixingTime G s K σ η₂ ≤ mixingTime G s K σ η₁ := by
  apply csInf_le_csInf
  · exact ⟨0, fun _ ht ↦ ht.1⟩
  · exact hne
  · intro t ht
    exact ⟨ht.1, fun ρ hρ ↦ (ht.2 ρ hρ).trans hη⟩

/-- For any density matrix `σ` and tolerance `η ≥ 2`, the mixing time is `0`, since any two
density matrices have trace norm difference at most `2`. -/
theorem mixingTime_eq_zero_of_two_le (G : Matrix ι ι ℂ) {β : Type*} (s : Finset β)
    (K : β → Matrix ι ι ℂ) {σ : Matrix ι ι ℂ} (hσ : Cslib.Quantum.IsDensityMatrix σ)
    {η : ℝ} (hη : 2 ≤ η) :
    mixingTime G s K σ η = 0 := by
  apply le_antisymm _ (mixingTime_nonneg G s K σ η)
  refine csInf_le ⟨0, fun t (ht : 0 ≤ t ∧ _) ↦ ht.1⟩ ⟨le_rfl, fun ρ hρ ↦ ?_⟩
  rw [lindbladFlow_zero, ContinuousLinearMap.id_apply]
  have hd : Cslib.Quantum.traceDistance ρ σ ≤ 1 := Cslib.Quantum.traceDistance_le_one hρ hσ
  unfold Cslib.Quantum.traceDistance at hd
  linarith

/-- The partition function `𝒵_β = Tr(e^{-β H})` (`eqn:gibbs`, `main.tex:380`). -/
def gibbsPartitionFunction (H : Matrix ι ι ℂ) (β : ℝ) : ℂ :=
  (NormedSpace.exp (-(β • H))).trace

/-- Trace formula for `gibbsPartitionFunction`. -/
theorem gibbsPartitionFunction_eq_trace (H : Matrix ι ι ℂ) (β : ℝ) :
    gibbsPartitionFunction H β = (NormedSpace.exp (-(β • H))).trace := by rfl

/-- The Gibbs density matrix `σ_β = e^{-β H} / 𝒵_β` (`eqn:gibbs`, `main.tex:380`). -/
def gibbsDensityMatrix (H : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ :=
  (gibbsPartitionFunction H β)⁻¹ • NormedSpace.exp (-(β • H))

/-- Scaled-exponential formula for `gibbsDensityMatrix`. -/
theorem gibbsDensityMatrix_eq_smul (H : Matrix ι ι ℂ) (β : ℝ) :
    gibbsDensityMatrix H β = (gibbsPartitionFunction H β)⁻¹ • NormedSpace.exp (-(β • H)) := by rfl

/-- For Hermitian `H` on a nonempty Hilbert space, `𝒵_β` is strictly positive (real). -/
theorem gibbsPartitionFunction_pos [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < gibbsPartitionFunction H β := by
  have hHβ : (-(β • H)).IsHermitian := (hH.smul (IsSelfAdjoint.all β)).neg
  exact hHβ.trace_exp_pos

/-- For Hermitian `H`, `exp (-β H)` is positive definite. -/
theorem posDef_exp_neg_smul {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (-(β • H))).PosDef := by
  let A : Matrix ι ι ℂ := NormedSpace.exp ((1 / 2 : ℝ) • (-(β • H)))
  have hHβ : (-(β • H)).IsHermitian := (hH.smul (IsSelfAdjoint.all β)).neg
  have hA_herm : A.IsHermitian := (hHβ.smul (IsSelfAdjoint.all _)).exp
  have hfac : NormedSpace.exp (-(β • H)) = Aᴴ * A := by
    rw [hA_herm.eq]
    exact Matrix.exp_eq_mul_exp_half (-(β • H))
  rw [hfac, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose], ?_⟩
  intro x hx
  have hAx_ne : A *ᵥ x ≠ 0 := by
    intro hzero
    have hinv : NormedSpace.exp (-((1 / 2 : ℝ) • (-(β • H)))) * A = 1 :=
      Matrix.exp_neg_mul_exp _
    have hx0 : x = 0 := by
      calc x = (1 : Matrix ι ι ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (NormedSpace.exp (-((1 / 2 : ℝ) • (-(β • H)))) * A) *ᵥ x := by rw [hinv]
        _ = NormedSpace.exp (-((1 / 2 : ℝ) • (-(β • H)))) *ᵥ (A *ᵥ x) := by
          rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    exact hx hx0
  have hdot : star x ⬝ᵥ (Aᴴ * A) *ᵥ x = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star]
  rw [hdot]
  exact Matrix.dotProduct_star_self_pos_iff.mpr hAx_ne

/-- For Hermitian `H` on a nonempty Hilbert space, the Gibbs matrix `σ_β` is positive definite. -/
theorem posDef_gibbsDensityMatrix [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsDensityMatrix H β).PosDef := by
  unfold gibbsDensityMatrix
  have hZ : 0 < gibbsPartitionFunction H β := gibbsPartitionFunction_pos hH β
  have hZre : 0 < (gibbsPartitionFunction H β).re := (Complex.pos_iff.mp hZ).1
  have hZim : (gibbsPartitionFunction H β).im = 0 := (Complex.pos_iff.mp hZ).2.symm
  have hZeq : gibbsPartitionFunction H β = ((gibbsPartitionFunction H β).re : ℂ) :=
    Complex.ext rfl (by simp [hZim])
  have hsmul : (gibbsPartitionFunction H β)⁻¹ • NormedSpace.exp (-(β • H)) =
      ((gibbsPartitionFunction H β).re⁻¹ : ℝ) • NormedSpace.exp (-(β • H)) := by
    rw [hZeq, ← Complex.ofReal_inv]
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact (posDef_exp_neg_smul hH β).smul (inv_pos.mpr hZre)

/-- For Hermitian `H` on a nonempty Hilbert space, `σ_β` is a valid density matrix. -/
theorem isDensityMatrix_gibbsDensityMatrix [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (β : ℝ) :
    Cslib.Quantum.IsDensityMatrix (gibbsDensityMatrix H β) where
  posSemidef := (posDef_gibbsDensityMatrix hH β).posSemidef
  trace_eq_one := by
    unfold gibbsDensityMatrix gibbsPartitionFunction
    rw [trace_smul, smul_eq_mul]
    have hZ : (NormedSpace.exp (-(β • H))).trace ≠ 0 := (gibbsPartitionFunction_pos hH β).ne'
    exact inv_mul_cancel₀ hZ

/-- The Gibbs density matrix commutes with the Hamiltonian `H`. -/
theorem gibbsDensityMatrix_commute (H : Matrix ι ι ℂ) (β : ℝ) :
    Commute (gibbsDensityMatrix H β) H := by
  unfold gibbsDensityMatrix
  refine Commute.smul_left ?_ _
  have hc : Commute (-(β • H)) H := ((Commute.refl H).smul_left β).neg_left
  exact hc.exp_left

/-- Exact bridge between the matrix Gibbs density matrix `σ_β` (`eqn:gibbs`, `main.tex:380`) and
`TauCeti`'s C⋆-algebraic Gibbs state `Matrix.gibbsState H hH β`. -/
theorem trace_gibbsDensityMatrix_mul_eq_gibbsState [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (β : ℝ) (X : Matrix ι ι ℂ) :
    (gibbsDensityMatrix H β * X).trace = Matrix.gibbsState H hH β X := by
  rw [hH.gibbsState_apply, gibbsDensityMatrix, gibbsPartitionFunction, Matrix.smul_mul, trace_smul,
    smul_eq_mul, div_eq_inv_mul]

end MixingAndGibbs

end Papers.arxiv_2505_21308
