module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Pauli
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Noisy Nonlocal Games (`arXiv:2509.20350`)

This module defines the mathematical objects underlying Fu, Qin, Xu, and Yao,
"Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity"
(`arXiv:2509.20350`), Sections 1–4.

## Main definitions

* Normalized trace (`normTrace`), normalized Hilbert–Schmidt inner product (`hsInner`),
  normalized Frobenius norm (`normFrob`), commutator (`matComm`), and anti-commutator
  (`matAnticomm`).
* Multi-register tensor products (`tensorProd`, `embedAt`, `bipartiteTensorPower`),
  separable bipartite states (`IsSeparableState`), EPR states (`eprState`, `twoEprState`).
* Standard orthonormal bases of Hermitian matrices (`StandardONB`), concrete single- and
  two-qubit Pauli bases (`pauliBasis`, `pauliConjBasis`, `twoQubitPauliBasis`,
  `twoQubitPauliConjBasis`), Pauli coefficients (`StandardONB.pauliCoeff`), and noisy
  observables (`StandardONB.noisyObs`).
* Quantum maximal correlation (`quantumMaximalCorrelation`), correlation matrices
  (`corrMatrix`, `corrMatrixPower`), depolarizing channels (`depolarizingChannel`,
  `depolarizedEpr`, `depolarizedTwoEpr`), and the CHSH noise model (`ChshNoiseModel`).
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Normalized trace, Frobenius norm, observables, and commutators -/

section BasicMatrix

variable {ι κ : Type*}

/-- The normalized trace `Tr(A) / |ι|` of a complex square matrix. -/
noncomputable def normTrace [Fintype ι] (A : Matrix ι ι ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * A.trace

/-- The normalized Hilbert–Schmidt inner product `⟨A, B⟩ = Tr(Aᴴ B) / |ι|`. -/
noncomputable def hsInner [Fintype ι] (A B : Matrix ι ι ℂ) : ℂ :=
  normTrace (Aᴴ * B)

/-- The normalized Frobenius norm `‖A‖_F / √|ι| = √(Re(Tr(Aᴴ A) / |ι|))`. -/
noncomputable def normFrob [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (hsInner A A).re

/-- The matrix commutator `[A, B] = A B - B A`. -/
def matComm [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B - B * A

/-- The matrix anti-commutator `{A, B} = A B + B A`. -/
def matAnticomm [Fintype ι] (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B + B * A

/-- A Hermitian contraction (`Aᴴ = A` and `A² ≤ 1`), i.e., a `[-1, 1]`-valued observable. -/
structure IsObservable [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop where
  /-- The observable is Hermitian. -/
  isHermitian : A.IsHermitian
  /-- The square is bounded above by the identity (`1 - A² ≥ 0`). -/
  posSemidef_one_sub_sq : (1 - A * A).PosSemidef

/-- A binary (`±1`-valued) observable: Hermitian and squaring to the identity. -/
structure IsBinaryObservable [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop where
  /-- The observable is Hermitian. -/
  isHermitian : A.IsHermitian
  /-- The observable squares to the identity. -/
  mul_self : A * A = 1

/-- A traceless binary observable (`Aᴴ = A`, `A² = 1`, `Tr(A) = 0`). -/
structure IsTracelessBinary [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop where
  /-- The observable is a binary observable. -/
  isBinary : IsBinaryObservable A
  /-- The observable has trace zero. -/
  trace_eq_zero : A.trace = 0

/-- An orthogonal projector (`Pᴴ = P` and `P² = P`). -/
structure IsProjector [Fintype ι] (P : Matrix ι ι ℂ) : Prop where
  /-- The projector is Hermitian. -/
  isHermitian : P.IsHermitian
  /-- The projector is idempotent. -/
  mul_self : P * P = P

theorem normTrace_eq [Fintype ι] (A : Matrix ι ι ℂ) :
    normTrace A = (Fintype.card ι : ℂ)⁻¹ * A.trace := by rfl

theorem hsInner_eq [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsInner A B = normTrace (Aᴴ * B) := by rfl

theorem matComm_eq [Fintype ι] (A B : Matrix ι ι ℂ) :
    matComm A B = A * B - B * A := by rfl

theorem matAnticomm_eq [Fintype ι] (A B : Matrix ι ι ℂ) :
    matAnticomm A B = A * B + B * A := by rfl

theorem normTrace_add [Fintype ι] (A B : Matrix ι ι ℂ) :
    normTrace (A + B) = normTrace A + normTrace B := by
  simp only [normTrace, trace_add, mul_add]

theorem normTrace_sub [Fintype ι] (A B : Matrix ι ι ℂ) :
    normTrace (A - B) = normTrace A - normTrace B := by
  simp only [normTrace, trace_sub, mul_sub]

theorem normTrace_neg [Fintype ι] (A : Matrix ι ι ℂ) :
    normTrace (-A) = -normTrace A := by
  simp only [normTrace, trace_neg, mul_neg]

theorem normTrace_smul [Fintype ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    normTrace (c • A) = c * normTrace A := by
  simp only [normTrace, trace_smul, smul_eq_mul]
  ring

theorem normTrace_zero [Fintype ι] : normTrace (0 : Matrix ι ι ℂ) = 0 := by
  simp only [normTrace, trace_zero, mul_zero]

theorem normTrace_one [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    normTrace (1 : Matrix ι ι ℂ) = 1 := by
  simp only [normTrace, trace_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem normTrace_sum [Fintype ι] {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) :
    normTrace (∑ a ∈ s, f a) = ∑ a ∈ s, normTrace (f a) := by
  simp only [normTrace, trace_sum, mul_sum]

theorem normTrace_mul_comm [Fintype ι] (A B : Matrix ι ι ℂ) :
    normTrace (A * B) = normTrace (B * A) := by
  rw [normTrace, normTrace, trace_mul_comm]

theorem normTrace_transpose [Fintype ι] (A : Matrix ι ι ℂ) :
    normTrace Aᵀ = normTrace A := by
  simp only [normTrace, trace_transpose]

theorem normTrace_conjTranspose [Fintype ι] (A : Matrix ι ι ℂ) :
    normTrace Aᴴ = star (normTrace A) := by
  simp only [normTrace, trace_conjTranspose, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_natCast, mul_comm]

theorem normTrace_conj_unitary [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    normTrace (U * A * Uᴴ) = normTrace A := by
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  simp only [normTrace]
  rw [trace_mul_cycle, hUU, Matrix.one_mul]

theorem normTrace_kronecker [Fintype ι] [Fintype κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    normTrace (A ⊗ₖ B) = normTrace A * normTrace B := by
  simp only [normTrace, trace_kronecker, Fintype.card_prod, Nat.cast_mul, mul_inv]
  ring

theorem normTrace_posSemidef_nonneg [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ normTrace A := by
  have htr : 0 ≤ A.trace := hA.trace_nonneg
  have hc : (0 : ℂ) ≤ ((Fintype.card ι : ℝ)⁻¹ : ℂ) := by
    rw [Complex.nonneg_iff]
    exact ⟨by simp [inv_nonneg], by simp⟩
  simpa only [normTrace, Complex.ofReal_inv, Complex.ofReal_natCast] using mul_nonneg hc htr

theorem normTrace_re_nonneg_of_posSemidef [Fintype ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ (normTrace A).re :=
  (Complex.nonneg_iff.mp (normTrace_posSemidef_nonneg hA)).1

theorem normTrace_im_eq_zero_of_isHermitian [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (normTrace A).im = 0 := by
  have h := normTrace_conjTranspose A
  rw [hA.eq, Complex.star_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

theorem ofReal_normTrace_re_of_isHermitian [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : ((normTrace A).re : ℂ) = normTrace A :=
  Complex.ext (Complex.ofReal_re _)
    (by rw [Complex.ofReal_im, normTrace_im_eq_zero_of_isHermitian hA])

theorem normFrob_nonneg [Fintype ι] (A : Matrix ι ι ℂ) : 0 ≤ normFrob A :=
  Real.sqrt_nonneg _

theorem normFrob_sq [Fintype ι] (A : Matrix ι ι ℂ) :
    normFrob A ^ 2 = (hsInner A A).re :=
  Real.sq_sqrt (normTrace_re_nonneg_of_posSemidef (posSemidef_conjTranspose_mul_self A))

theorem normFrob_sq_eq_sum_norm_sq [Fintype ι] (A : Matrix ι ι ℂ) :
    normFrob A ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [normFrob_sq, hsInner, normTrace]
  have hcard : ((Fintype.card ι : ℂ)⁻¹ * (Aᴴ * A).trace).re =
      (Fintype.card ι : ℝ)⁻¹ * (Aᴴ * A).trace.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hcard]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Vectorization of a matrix into `EuclideanSpace ℂ (ι × ι)` for Frobenius-norm geometry. -/
private noncomputable def matVecEuc (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p : ι × ι => A p.1 p.2

private theorem normFrob_eq_norm_matVecEuc_div [Fintype ι] (A : Matrix ι ι ℂ) :
    normFrob A = ‖matVecEuc A‖ / Real.sqrt (Fintype.card ι) := by
  rw [← sq_eq_sq₀ (normFrob_nonneg A) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
    normFrob_sq_eq_sum_norm_sq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, div_eq_inv_mul]
  rfl

theorem normFrob_eq_zero_iff [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℂ) :
    normFrob A = 0 ↔ A = 0 := by
  rw [← sq_eq_zero_iff, normFrob_sq_eq_sum_norm_sq, mul_eq_zero]
  have hne : (Fintype.card ι : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [hne, false_or]
  constructor
  · intro h
    ext i j
    have h1 : ∀ a ∈ (Finset.univ : Finset ι), ∑ b : ι, ‖A a b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _).mp h
    have h2 : ∀ b ∈ (Finset.univ : Finset ι), ‖A i b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp (h1 i (Finset.mem_univ i))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j)))
  · intro h
    subst h
    simp

theorem normFrob_zero [Fintype ι] : normFrob (0 : Matrix ι ι ℂ) = 0 := by
  simp [normFrob, hsInner, normTrace_zero]

theorem normFrob_one [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    normFrob (1 : Matrix ι ι ℂ) = 1 := by
  rw [normFrob, hsInner, conjTranspose_one, Matrix.one_mul, normTrace_one, Complex.one_re,
    Real.sqrt_one]

theorem normFrob_neg [Fintype ι] (A : Matrix ι ι ℂ) : normFrob (-A) = normFrob A := by
  simp [normFrob, hsInner]

theorem normFrob_sub_comm [Fintype ι] (A B : Matrix ι ι ℂ) :
    normFrob (A - B) = normFrob (B - A) := by
  rw [← neg_sub, normFrob_neg]

theorem normFrob_smul [Fintype ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    normFrob (c • A) = ‖c‖ * normFrob A := by
  rw [normFrob_eq_norm_matVecEuc_div, normFrob_eq_norm_matVecEuc_div]
  have h : matVecEuc (c • A) = c • matVecEuc A := rfl
  rw [h, norm_smul, mul_div_assoc]

theorem normFrob_add_le [Fintype ι] (A B : Matrix ι ι ℂ) :
    normFrob (A + B) ≤ normFrob A + normFrob B := by
  rw [normFrob_eq_norm_matVecEuc_div, normFrob_eq_norm_matVecEuc_div,
    normFrob_eq_norm_matVecEuc_div, ← add_div]
  have h : matVecEuc (A + B) = matVecEuc A + matVecEuc B := rfl
  rw [h]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem normFrob_sub_le [Fintype ι] (A B C : Matrix ι ι ℂ) :
    normFrob (A - C) ≤ normFrob (A - B) + normFrob (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact normFrob_add_le _ _

theorem normFrob_conjTranspose [Fintype ι] (A : Matrix ι ι ℂ) :
    normFrob Aᴴ = normFrob A := by
  simp only [normFrob, hsInner, conjTranspose_conjTranspose, normTrace_mul_comm]

theorem normFrob_transpose [Fintype ι] (A : Matrix ι ι ℂ) :
    normFrob Aᵀ = normFrob A := by
  rw [← sq_eq_sq₀ (normFrob_nonneg _) (normFrob_nonneg _), normFrob_sq_eq_sum_norm_sq,
    normFrob_sq_eq_sum_norm_sq, Finset.sum_comm]
  rfl

theorem normFrob_map_conj [Fintype ι] (A : Matrix ι ι ℂ) :
    normFrob (A.map star) = normFrob A := by
  rw [← normFrob_transpose]
  exact normFrob_conjTranspose A

theorem normFrob_unitary_mul [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    normFrob (U * A) = normFrob A := by
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  simp only [normFrob, hsInner, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]

theorem normFrob_mul_unitary [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    normFrob (A * U) = normFrob A := by
  have hU' : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU
  rw [← normFrob_conjTranspose, conjTranspose_mul, normFrob_unitary_mul hU', normFrob_conjTranspose]

theorem normFrob_conj_unitary [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    normFrob (U * A * Uᴴ) = normFrob A := by
  have hU' : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU
  rw [normFrob_mul_unitary hU', normFrob_unitary_mul hU]

theorem normFrob_kronecker [Fintype ι] [Fintype κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    normFrob (A ⊗ₖ B) = normFrob A * normFrob B := by
  simp only [normFrob, hsInner]
  rw [← Real.sqrt_mul (normTrace_re_nonneg_of_posSemidef (posSemidef_conjTranspose_mul_self A))]
  congr 1
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, normTrace_kronecker]
  have hA := normTrace_im_eq_zero_of_isHermitian (posSemidef_conjTranspose_mul_self A).isHermitian
  have hB := normTrace_im_eq_zero_of_isHermitian (posSemidef_conjTranspose_mul_self B).isHermitian
  simp only [Complex.mul_re, hA, hB, mul_zero, sub_zero]

theorem IsBinaryObservable.isObservable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (h : IsBinaryObservable A) : IsObservable A :=
  ⟨h.isHermitian, by rw [h.mul_self, sub_self]; exact PosSemidef.zero⟩

theorem IsObservable.normTrace_sq_le_one [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (h : IsObservable A) :
    (normTrace (A * A)).re ≤ 1 := by
  have hnn := normTrace_re_nonneg_of_posSemidef h.posSemidef_one_sub_sq
  rw [normTrace_sub, normTrace_one, Complex.sub_re, Complex.one_re] at hnn
  linarith

theorem IsObservable.normFrob_le_one [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (h : IsObservable A) :
    normFrob A ≤ 1 := by
  rw [normFrob, hsInner, h.isHermitian.eq]
  exact Real.sqrt_le_one.mpr h.normTrace_sq_le_one

theorem POVM.isObservable_observable [Fintype ι] [DecidableEq ι] (M : POVM Bool ι) :
    IsObservable M.observable :=
  ⟨M.isHermitian_observable, M.posSemidef_one_sub_observable_mul_self⟩

end BasicMatrix

/-! ### Multi-register tensor products and EPR states -/

section TensorProducts

variable {ι κ : Type*}

/-- The `n`-fold tensor product `⨂_{t : Fin n} A t` on `Fin n → ι`. -/
def tensorProd {n : ℕ} (A : Fin n → Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun u v => ∏ t, A t (u t) (v t)

/-- Embedding a single-register matrix `M` at register `k : Fin n`, tensored with `1` elsewhere. -/
def embedAt {n : ℕ} [DecidableEq ι] (k : Fin n) (M : Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  tensorProd (Function.update (fun _ => (1 : Matrix ι ι ℂ)) k M)

/-- The `n`-fold bipartite tensor power `Ψ^{⊗ n}` on `(Fin n → ι) × (Fin n → ι)`. -/
def bipartiteTensorPower (n : ℕ) (Ψ : Matrix (ι × ι) (ι × ι) ℂ) :
    Matrix ((Fin n → ι) × (Fin n → ι)) ((Fin n → ι) × (Fin n → ι)) ℂ :=
  fun p q => ∏ t, Ψ (p.1 t, p.2 t) (q.1 t, q.2 t)

/-- A bipartite density matrix is separable if it is a finite convex combination of product
density matrices. -/
def IsSeparableState [Fintype ι] [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (σ : Fin m → Matrix ι ι ℂ) (τ : Fin m → Matrix κ κ ℂ),
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
    (∀ k, IsDensityMatrix (σ k)) ∧ (∀ k, IsDensityMatrix (τ k)) ∧
    ρ = ∑ k, (p k : ℂ) • (σ k ⊗ₖ τ k)

/-- The single EPR pair `Φ = |Φ⁺⟩⟨Φ⁺|` on `Fin 2 × Fin 2`. -/
noncomputable def eprState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pureState (maxEntangled (Fin 2))

/-- Two EPR pairs `Φ^{⊗ 2}` on `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)`. -/
noncomputable def twoEprState :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  pureState (maxEntangled (Fin 2 × Fin 2))

@[simp]
theorem tensorProd_apply {n : ℕ} (A : Fin n → Matrix ι ι ℂ) (u v : Fin n → ι) :
    tensorProd A u v = ∏ t, A t (u t) (v t) := by
  rfl

theorem embedAt_eq {n : ℕ} [DecidableEq ι] (k : Fin n) (M : Matrix ι ι ℂ) :
    embedAt k M = tensorProd (Function.update (fun _ => (1 : Matrix ι ι ℂ)) k M) := by rfl

theorem bipartiteTensorPower_apply (n : ℕ) (Ψ : Matrix (ι × ι) (ι × ι) ℂ)
    (p q : (Fin n → ι) × (Fin n → ι)) :
    bipartiteTensorPower n Ψ p q = ∏ t, Ψ (p.1 t, p.2 t) (q.1 t, q.2 t) := by rfl

theorem eprState_eq : eprState = pureState (maxEntangled (Fin 2)) := by rfl

theorem twoEprState_eq : twoEprState = pureState (maxEntangled (Fin 2 × Fin 2)) := by rfl

theorem isSeparableState_iff [Fintype ι] [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    IsSeparableState ρ ↔
      ∃ (m : ℕ) (p : Fin m → ℝ) (σ : Fin m → Matrix ι ι ℂ) (τ : Fin m → Matrix κ κ ℂ),
        (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
        (∀ k, IsDensityMatrix (σ k)) ∧ (∀ k, IsDensityMatrix (τ k)) ∧
        ρ = ∑ k, (p k : ℂ) • (σ k ⊗ₖ τ k) := Iff.rfl

theorem tensorProd_one {n : ℕ} [DecidableEq ι] :
    tensorProd (fun _ : Fin n => (1 : Matrix ι ι ℂ)) = 1 := by
  ext u v
  simp only [tensorProd_apply, Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
    obtain ⟨t, ht⟩ : ∃ t, u t ≠ v t := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right_iff.mpr fun h' => absurd h' ht)

theorem tensorProd_mul {n : ℕ} [Fintype ι] (A B : Fin n → Matrix ι ι ℂ) :
    tensorProd A * tensorProd B = tensorProd (fun t => A t * B t) := by
  ext u v
  simp only [Matrix.mul_apply, tensorProd_apply]
  have h1 : ∀ w : Fin n → ι,
      (∏ t, A t (u t) (w t)) * (∏ t, B t (w t) (v t)) = ∏ t, A t (u t) (w t) * B t (w t) (v t) :=
    fun w => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum fun t k => A t (u t) k * B t k (v t)).symm

theorem tensorProd_conjTranspose {n : ℕ} (A : Fin n → Matrix ι ι ℂ) :
    (tensorProd A)ᴴ = tensorProd (fun t => (A t)ᴴ) := by
  ext u v
  simp only [conjTranspose_apply, tensorProd_apply, star_prod]

theorem tensorProd_transpose {n : ℕ} (A : Fin n → Matrix ι ι ℂ) :
    (tensorProd A)ᵀ = tensorProd (fun t => (A t)ᵀ) := by
  ext u v
  simp only [transpose_apply, tensorProd_apply]

theorem tensorProd_map_star {n : ℕ} (A : Fin n → Matrix ι ι ℂ) :
    (tensorProd A).map star = tensorProd (fun t => (A t).map star) := by
  ext u v
  simp only [Matrix.map_apply, tensorProd_apply, star_prod]

theorem tensorProd_isHermitian {n : ℕ} {A : Fin n → Matrix ι ι ℂ}
    (hA : ∀ t, (A t).IsHermitian) : (tensorProd A).IsHermitian := by
  change (tensorProd A)ᴴ = tensorProd A
  rw [tensorProd_conjTranspose]
  congr 1; funext t; exact (hA t).eq

theorem tensorProd_mem_unitaryGroup {n : ℕ} [Fintype ι] [DecidableEq ι]
    {U : Fin n → Matrix ι ι ℂ} (hU : ∀ t, U t ∈ unitaryGroup ι ℂ) :
    tensorProd U ∈ unitaryGroup (Fin n → ι) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, tensorProd_conjTranspose, tensorProd_mul]
  have h : (fun t => (U t)ᴴ * U t) = fun _ => 1 := funext fun t => (mem_unitaryGroup_iff').mp (hU t)
  rw [h, tensorProd_one]

theorem trace_tensorProd {n : ℕ} [Fintype ι] (A : Fin n → Matrix ι ι ℂ) :
    (tensorProd A).trace = ∏ t, (A t).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorProd_apply]
  exact (Fintype.prod_sum fun t i => A t i i).symm

theorem normTrace_tensorProd {n : ℕ} [Fintype ι] (A : Fin n → Matrix ι ι ℂ) :
    normTrace (tensorProd A) = ∏ t, normTrace (A t) := by
  simp only [normTrace, trace_tensorProd, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    inv_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem embedAt_one {n : ℕ} [DecidableEq ι] (k : Fin n) :
    embedAt k (1 : Matrix ι ι ℂ) = 1 := by
  simp only [embedAt, Function.update_eq_self, tensorProd_one]

theorem embedAt_mul_same {n : ℕ} [Fintype ι] [DecidableEq ι] (k : Fin n) (A B : Matrix ι ι ℂ) :
    embedAt k A * embedAt k B = embedAt k (A * B) := by
  simp only [embedAt, tensorProd_mul]
  congr 1; funext t
  by_cases h : t = k
  · subst h; simp
  · simp [h]

theorem embedAt_mul_comm {n : ℕ} [Fintype ι] [DecidableEq ι] {j k : Fin n} (hjk : j ≠ k)
    (A B : Matrix ι ι ℂ) :
    embedAt j A * embedAt k B = embedAt k B * embedAt j A := by
  simp only [embedAt, tensorProd_mul]
  congr 1; funext t
  by_cases h1 : t = j
  · subst h1; simp [hjk]
  · by_cases h2 : t = k
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem embedAt_conjTranspose {n : ℕ} [DecidableEq ι] (k : Fin n) (A : Matrix ι ι ℂ) :
    (embedAt k A)ᴴ = embedAt k Aᴴ := by
  simp only [embedAt, tensorProd_conjTranspose]
  congr 1; funext t
  by_cases h : t = k
  · subst h; simp
  · simp [h]

theorem embedAt_transpose {n : ℕ} [DecidableEq ι] (k : Fin n) (A : Matrix ι ι ℂ) :
    (embedAt k A)ᵀ = embedAt k Aᵀ := by
  simp only [embedAt, tensorProd_transpose]
  congr 1; funext t
  by_cases h : t = k
  · subst h; simp
  · simp [h]

theorem embedAt_map_star {n : ℕ} [DecidableEq ι] (k : Fin n) (A : Matrix ι ι ℂ) :
    (embedAt k A).map star = embedAt k (A.map star) := by
  simp only [embedAt, tensorProd_map_star]
  congr 1; funext t
  by_cases h : t = k
  · subst h; simp
  · simp only [Function.update_of_ne h]
    ext a b
    simp [Matrix.one_apply]

theorem embedAt_isHermitian {n : ℕ} [DecidableEq ι] (k : Fin n) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) : (embedAt k A).IsHermitian := by
  change (embedAt k A)ᴴ = embedAt k A
  rw [embedAt_conjTranspose, hA.eq]

theorem embedAt_mem_unitaryGroup {n : ℕ} [Fintype ι] [DecidableEq ι] (k : Fin n)
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    embedAt k U ∈ unitaryGroup (Fin n → ι) ℂ := by
  refine tensorProd_mem_unitaryGroup fun t => ?_
  by_cases h : t = k
  · subst h; simpa using hU
  · simp [h, one_mem]

private theorem embedAt_apply_eq {n : ℕ} [DecidableEq ι] (k : Fin n) (M : Matrix ι ι ℂ)
    (u v : Fin n → ι) :
    embedAt k M u v = M (u k) (v k) *
      ∏ x ∈ Finset.univ.erase k, (1 : Matrix ι ι ℂ) (u x) (v x) := by
  simp only [embedAt, tensorProd_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]

theorem embedAt_add {n : ℕ} [DecidableEq ι] (k : Fin n) (A B : Matrix ι ι ℂ) :
    embedAt k (A + B) = embedAt k A + embedAt k B := by
  ext u v
  simp only [Matrix.add_apply, embedAt_apply_eq, add_mul]

theorem embedAt_sub {n : ℕ} [DecidableEq ι] (k : Fin n) (A B : Matrix ι ι ℂ) :
    embedAt k (A - B) = embedAt k A - embedAt k B := by
  ext u v
  simp only [Matrix.sub_apply, embedAt_apply_eq, sub_mul]

theorem embedAt_smul {n : ℕ} [DecidableEq ι] (k : Fin n) (c : ℂ) (A : Matrix ι ι ℂ) :
    embedAt k (c • A) = c • embedAt k A := by
  ext u v
  simp only [Matrix.smul_apply, smul_eq_mul, embedAt_apply_eq, mul_assoc]

theorem normTrace_embedAt {n : ℕ} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k : Fin n) (A : Matrix ι ι ℂ) :
    normTrace (embedAt k A) = normTrace A := by
  rw [embedAt, normTrace_tensorProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  have h1 : ∏ t ∈ Finset.univ.erase k,
      normTrace (Function.update (fun _ : Fin n => (1 : Matrix ι ι ℂ)) k A t) = 1 :=
    Finset.prod_eq_one fun t ht => by simp [(Finset.mem_erase.mp ht).1, normTrace_one]
  rw [h1, mul_one]

theorem normFrob_embedAt {n : ℕ} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k : Fin n) (A : Matrix ι ι ℂ) :
    normFrob (embedAt k A) = normFrob A := by
  simp only [normFrob, hsInner, embedAt_conjTranspose, embedAt_mul_same, normTrace_embedAt]

theorem trace_kronecker_tensorProd_bipartiteTensorPower {n : ℕ} [Fintype ι]
    (A B : Fin n → Matrix ι ι ℂ) (Ψ : Matrix (ι × ι) (ι × ι) ℂ) :
    ((tensorProd A ⊗ₖ tensorProd B) * bipartiteTensorPower n Ψ).trace =
      ∏ t, ((A t ⊗ₖ B t) * Ψ).trace := by
  let e : (Fin n → ι) × (Fin n → ι) ≃ (Fin n → ι × ι) :=
    ⟨fun p t => (p.1 t, p.2 t), fun f => (fun t => (f t).1, fun t => (f t).2),
      fun _ => rfl, fun _ => rfl⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, tensorProd_apply, bipartiteTensorPower]
  have h1 (u v : Fin n → ι) :
      ∑ x : Fin n → ι, ∑ y : Fin n → ι,
        (∏ t, A t (u t) (x t)) * (∏ t, B t (v t) (y t)) * (∏ t, Ψ (x t, y t) (u t, v t)) =
      ∏ t, ∑ a : ι, ∑ b : ι, A t (u t) a * B t (v t) b * Ψ (a, b) (u t, v t) := by
    have hprod (x y : Fin n → ι) :
        (∏ t, A t (u t) (x t)) * (∏ t, B t (v t) (y t)) * (∏ t, Ψ (x t, y t) (u t, v t)) =
        ∏ t, A t (u t) (x t) * B t (v t) (y t) * Ψ (x t, y t) (u t, v t) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.sum_prod_type (f := fun p : (Fin n → ι) × (Fin n → ι) =>
      ∏ t, A t (u t) (p.1 t) * B t (v t) (p.2 t) * Ψ (p.1 t, p.2 t) (u t, v t))]
    have hreidx : ∑ p : (Fin n → ι) × (Fin n → ι),
        ∏ t, A t (u t) (p.1 t) * B t (v t) (p.2 t) * Ψ (p.1 t, p.2 t) (u t, v t) =
      ∑ f : Fin n → ι × ι,
        ∏ t, A t (u t) (f t).1 * B t (v t) (f t).2 * Ψ ((f t).1, (f t).2) (u t, v t) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hreidx, ← Fintype.prod_sum fun t (p : ι × ι) =>
      A t (u t) p.1 * B t (v t) p.2 * Ψ (p.1, p.2) (u t, v t)]
    refine Finset.prod_congr rfl fun t _ => Fintype.sum_prod_type _
  simp_rw [h1]
  rw [← Fintype.sum_prod_type (f := fun p : (Fin n → ι) × (Fin n → ι) =>
    ∏ t, ∑ a : ι, ∑ b : ι, A t (p.1 t) a * B t (p.2 t) b * Ψ (a, b) (p.1 t, p.2 t))]
  have hreidx2 : ∑ p : (Fin n → ι) × (Fin n → ι),
      ∏ t, ∑ a : ι, ∑ b : ι, A t (p.1 t) a * B t (p.2 t) b * Ψ (a, b) (p.1 t, p.2 t) =
    ∑ f : Fin n → ι × ι,
      ∏ t, ∑ a : ι, ∑ b : ι, A t (f t).1 a * B t (f t).2 b * Ψ (a, b) ((f t).1, (f t).2) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hreidx2, ← Fintype.prod_sum fun t (q : ι × ι) =>
    ∑ a : ι, ∑ b : ι, A t q.1 a * B t q.2 b * Ψ (a, b) (q.1, q.2)]
  refine Finset.prod_congr rfl fun t _ => Fintype.sum_prod_type _

theorem partialTraceLeft_bipartiteTensorPower {n : ℕ} [Fintype ι]
    (Ψ : Matrix (ι × ι) (ι × ι) ℂ) :
    partialTraceLeft (bipartiteTensorPower n Ψ) = tensorProd (fun _ => partialTraceLeft Ψ) := by
  ext u v
  simp only [partialTraceLeft_apply, bipartiteTensorPower, tensorProd_apply]
  exact (Fintype.prod_sum fun t i => Ψ (i, u t) (i, v t)).symm

theorem partialTraceRight_bipartiteTensorPower {n : ℕ} [Fintype ι]
    (Ψ : Matrix (ι × ι) (ι × ι) ℂ) :
    partialTraceRight (bipartiteTensorPower n Ψ) = tensorProd (fun _ => partialTraceRight Ψ) := by
  ext u v
  simp only [partialTraceRight_apply, bipartiteTensorPower, tensorProd_apply]
  exact (Fintype.prod_sum fun t k => Ψ (u t, k) (v t, k)).symm

theorem bipartiteTensorPower_pureState_maxEntangled {n : ℕ} [Fintype ι] [DecidableEq ι] :
    bipartiteTensorPower n (pureState (maxEntangled ι)) =
      pureState (maxEntangled (Fin n → ι)) := by
  have hsq (k : ℕ) :
      (((Real.sqrt (k : ℝ))⁻¹ : ℝ) : ℂ) * star (((Real.sqrt (k : ℝ))⁻¹ : ℝ) : ℂ) =
        (k : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [bipartiteTensorPower, pureState_apply, maxEntangled_apply]
  by_cases h1 : u₁ = u₂
  · subst h1
    by_cases h2 : v₁ = v₂
    · subst h2
      simp only [ite_true, hsq, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      rw [Nat.cast_pow, inv_pow]
    · simp only [ite_true, ite_eq_right_iff.mpr fun h' => absurd h' h2, star_zero, mul_zero]
      obtain ⟨t, ht⟩ : ∃ t, v₁ t ≠ v₂ t := Function.ne_iff.mp h2
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      simp [ht]
  · simp only [ite_eq_right_iff.mpr fun h' => absurd h' h1, zero_mul]
    obtain ⟨t, ht⟩ : ∃ t, u₁ t ≠ u₂ t := Function.ne_iff.mp h1
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    simp [ht]

theorem isDensityMatrix_bipartiteTensorPower {n : ℕ} [Fintype ι]
    {Ψ : Matrix (ι × ι) (ι × ι) ℂ} (hΨ : IsDensityMatrix Ψ) :
    IsDensityMatrix (bipartiteTensorPower n Ψ) := by
  classical
  constructor
  · have hspec := hΨ.posSemidef.isHermitian.spectral_theorem
    have heig := hΨ.posSemidef.eigenvalues_nonneg
    set U : Matrix (ι × ι) (ι × ι) ℂ := ↑hΨ.posSemidef.isHermitian.eigenvectorUnitary
    set lam : ι × ι → ℝ := hΨ.posSemidef.isHermitian.eigenvalues
    have hΨ_sum : Ψ = ∑ k : ι × ι, (lam k : ℂ) •
        vecMulVec (fun p => U p k) (star fun p => U p k) := by
      ext p q
      conv_lhs => rw [hspec]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
        Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
        smul_eq_mul, star_eq_conjTranspose, conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change U p k * (lam k : ℂ) * star (U q k) = (lam k : ℂ) * (U p k * star (U q k))
      ring
    have hpow : bipartiteTensorPower n Ψ =
        ∑ f : Fin n → ι × ι, ((∏ t, lam (f t) : ℝ) : ℂ) •
          vecMulVec (fun p : (Fin n → ι) × (Fin n → ι) => ∏ t, U (p.1 t, p.2 t) (f t))
            (star fun p : (Fin n → ι) × (Fin n → ι) => ∏ t, U (p.1 t, p.2 t) (f t)) := by
      ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
      simp only [bipartiteTensorPower, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, star_prod]
      have hterm (t : Fin n) : Ψ (u₁ t, u₂ t) (v₁ t, v₂ t) =
          ∑ k : ι × ι, (lam k : ℂ) * (U (u₁ t, u₂ t) k * star (U (v₁ t, v₂ t) k)) := by
        conv_lhs => rw [hΨ_sum]
        simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
          smul_eq_mul]
      simp_rw [hterm]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hpow]
    refine posSemidef_sum Finset.univ fun f _ => ?_
    have hnn : (0 : ℂ) ≤ ((∏ t, lam (f t) : ℝ) : ℂ) := by
      rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨Finset.prod_nonneg fun t _ => heig (f t), rfl⟩
    exact (posSemidef_vecMulVec_self_star _).smul hnn
  · have htr := trace_kronecker_tensorProd_bipartiteTensorPower
      (fun _ : Fin n => (1 : Matrix ι ι ℂ)) (fun _ : Fin n => (1 : Matrix ι ι ℂ)) Ψ
    simp only [tensorProd_one, one_kronecker_one, Matrix.one_mul, hΨ.trace_eq_one,
      Finset.prod_const_one] at htr
    exact htr

end TensorProducts

/-! ### Standard orthonormal bases, Pauli analysis, and noise models -/

section PauliAnalysis

variable {ι : Type*}

/-- A standard orthonormal basis of the real Hilbert space `ℋ_ι` of Hermitian matrices on `ι`:
orthonormal under the normalized Hilbert–Schmidt inner product, with `elem 0 = 1`. -/
@[ext]
structure StandardONB (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] where
  /-- The basis elements indexed by `Fin (|ι|²)`. -/
  elem : Fin (Fintype.card ι ^ 2) → Matrix ι ι ℂ
  /-- Every basis element is Hermitian. -/
  isHermitian : ∀ i, (elem i).IsHermitian
  /-- The zeroth basis element is the identity matrix. -/
  elem_zero : elem ⟨0, sq_pos_of_pos Fintype.card_pos⟩ = 1
  /-- Orthonormality under the normalized Hilbert–Schmidt inner product. -/
  orthonormal : ∀ i j, normTrace (elem i * elem j) = if i = j then 1 else 0

namespace StandardONB

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The zero index `0 : Fin (|ι|²)`. -/
def zeroIdx : Fin (Fintype.card ι ^ 2) := ⟨0, sq_pos_of_pos Fintype.card_pos⟩

theorem elem_zeroIdx (B : StandardONB ι) : B.elem (zeroIdx (ι := ι)) = 1 :=
  B.elem_zero

/-- Every non-identity element of a standard orthonormal basis is traceless. -/
theorem trace_elem_of_ne_zero (B : StandardONB ι) {i : Fin (Fintype.card ι ^ 2)}
    (hi : i ≠ zeroIdx) : (B.elem i).trace = 0 := by
  have h := B.orthonormal zeroIdx i
  rw [B.elem_zeroIdx, Matrix.one_mul, ite_eq_right_iff.mpr fun h' => absurd h' (Ne.symm hi)] at h
  simp only [normTrace, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero,
    false_or] at h
  exact h

/-- Multi-register tensor basis element `B_x = ⨂_t B_{x_t}`. -/
def tensorElem {n : ℕ} (B : StandardONB ι) (x : Fin n → Fin (Fintype.card ι ^ 2)) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  tensorProd fun t => B.elem (x t)

/-- The real Pauli coefficient `P̂(x) = Re(Tr(B_x P) / |ι|^n)`. -/
noncomputable def pauliCoeff {n : ℕ} (B : StandardONB ι)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) (x : Fin n → Fin (Fintype.card ι ^ 2)) : ℝ :=
  (normTrace (B.tensorElem x * P)).re

/-- Number of coordinates where `x` equals `j`. -/
def coordCount {n k : ℕ} (x : Fin n → Fin k) (j : Fin k) : ℕ :=
  (Finset.univ.filter fun t => x t = j).card

/-- Pauli degree `|x| = #{t | x_t ≠ 0}`. -/
def pauliDeg {n k : ℕ} (x : Fin n → Fin k) : ℕ :=
  (Finset.univ.filter fun t => (x t).val ≠ 0).card

/-- Associated noisy observable `P' = ∑_x (∏_j c_j^{w_j(x)}) P̂(x) B_x`. -/
noncomputable def noisyObs {n : ℕ} (B : StandardONB ι) (c : Fin (Fintype.card ι ^ 2) → ℝ)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  ∑ x : Fin n → Fin (Fintype.card ι ^ 2),
    (((∏ j, c j ^ coordCount x j) * B.pauliCoeff P x : ℝ) : ℂ) • B.tensorElem x

/-- The degree-one truncation `∑_{|x| = 1} P̂(x) B_x` of an observable. -/
noncomputable def degOneTrunc {n : ℕ} (B : StandardONB ι)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin (Fintype.card ι ^ 2) => pauliDeg x = 1),
    ((B.pauliCoeff P x : ℝ) : ℂ) • B.tensorElem x

theorem tensorElem_isHermitian {n : ℕ} (B : StandardONB ι)
    (x : Fin n → Fin (Fintype.card ι ^ 2)) : (B.tensorElem x).IsHermitian :=
  tensorProd_isHermitian fun t => B.isHermitian (x t)

theorem tensorElem_zero {n : ℕ} (B : StandardONB ι) :
    B.tensorElem (fun _ : Fin n => zeroIdx) = 1 := by
  simp only [tensorElem, elem_zeroIdx, tensorProd_one]

theorem tensorElem_orthonormal {n : ℕ} (B : StandardONB ι)
    (x y : Fin n → Fin (Fintype.card ι ^ 2)) :
    normTrace (B.tensorElem x * B.tensorElem y) = if x = y then 1 else 0 := by
  rw [tensorElem, tensorElem, tensorProd_mul, normTrace_tensorProd]
  simp_rw [B.orthonormal]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
    obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right_iff.mpr fun h' => absurd h' ht)

theorem tensorElem_eq {n : ℕ} (B : StandardONB ι) (x : Fin n → Fin (Fintype.card ι ^ 2)) :
    B.tensorElem x = tensorProd fun t => B.elem (x t) := by rfl

theorem pauliCoeff_eq {n : ℕ} (B : StandardONB ι)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) (x : Fin n → Fin (Fintype.card ι ^ 2)) :
    B.pauliCoeff P x = (normTrace (B.tensorElem x * P)).re := by rfl

theorem coordCount_eq {n k : ℕ} (x : Fin n → Fin k) (j : Fin k) :
    coordCount x j = (Finset.univ.filter fun t => x t = j).card := by rfl

theorem pauliDeg_eq {n k : ℕ} (x : Fin n → Fin k) :
    pauliDeg x = (Finset.univ.filter fun t => (x t).val ≠ 0).card := by rfl

theorem noisyObs_eq {n : ℕ} (B : StandardONB ι) (c : Fin (Fintype.card ι ^ 2) → ℝ)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    B.noisyObs c P = ∑ x : Fin n → Fin (Fintype.card ι ^ 2),
      (((∏ j, c j ^ coordCount x j) * B.pauliCoeff P x : ℝ) : ℂ) • B.tensorElem x := by rfl

theorem degOneTrunc_eq {n : ℕ} (B : StandardONB ι)
    (P : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    B.degOneTrunc P =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin (Fintype.card ι ^ 2) => pauliDeg x = 1),
        ((B.pauliCoeff P x : ℝ) : ℂ) • B.tensorElem x := by rfl

omit [DecidableEq ι] in
theorem zeroIdx_val : (zeroIdx (ι := ι)).val = 0 := by rfl

end StandardONB

/-- Single-qubit Pauli matrices indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
noncomputable def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => TauCeti.pauli ![1, 0, 0]
  | ⟨2, _⟩ => TauCeti.pauli ![0, 1, 0]
  | ⟨3, _⟩ => TauCeti.pauli ![0, 0, 1]

/-- Pauli X matrix on `Fin 2`. -/
noncomputable def pauliX₂ : Matrix (Fin 2) (Fin 2) ℂ := pauliMat 1

/-- Pauli Y matrix on `Fin 2`. -/
noncomputable def pauliY₂ : Matrix (Fin 2) (Fin 2) ℂ := pauliMat 2

/-- Pauli Z matrix on `Fin 2`. -/
noncomputable def pauliZ₂ : Matrix (Fin 2) (Fin 2) ℂ := pauliMat 3

private theorem pauliMat_isHermitian (i : Fin 4) : (pauliMat i).IsHermitian := by
  fin_cases i
  · exact isHermitian_one
  · exact TauCeti.isHermitian_pauli _
  · exact TauCeti.isHermitian_pauli _
  · exact TauCeti.isHermitian_pauli _

private theorem pauliMat_orthonormal (i j : Fin 4) :
    normTrace (pauliMat i * pauliMat j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [pauliMat, normTrace, Fintype.card_fin, Matrix.one_mul, Matrix.mul_one,
      TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli, trace_one,
      Fin.mk.injEq, ite_true, mul_zero] <;>
    norm_num [dotProduct, Fin.sum_univ_three]

/-- The standard Pauli orthonormal basis `{I, X, Y, Z}` of `ℋ_2`. -/
noncomputable def pauliBasis : StandardONB (Fin 2) where
  elem := pauliMat
  isHermitian := pauliMat_isHermitian
  elem_zero := rfl
  orthonormal := pauliMat_orthonormal

/-- The entrywise complex conjugate Pauli basis `{I, X, Ȳ = -Y, Z}` of `ℋ_2`. -/
noncomputable def pauliConjBasis : StandardONB (Fin 2) where
  elem i := (pauliMat i).map star
  isHermitian i := by
    ext a b
    simp only [conjTranspose_apply, Matrix.map_apply, star_star]
    have h := congrFun (congrFun (pauliMat_isHermitian i).eq b) a
    simpa only [conjTranspose_apply] using h.symm
  elem_zero := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1
    ext a b
    simp [Matrix.one_apply]
  orthonormal i j := by
    have h :
        (pauliMat i).map star * (pauliMat j).map star = (pauliMat i * pauliMat j).map star := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, star_add, star_mul']
    rw [h]
    have htr : ((pauliMat i * pauliMat j).map star).trace =
        star (pauliMat i * pauliMat j).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Fin.sum_univ_two, star_add]
    have hnt : normTrace ((pauliMat i * pauliMat j).map star) =
        star (normTrace (pauliMat i * pauliMat j)) := by
      rw [normTrace, htr, normTrace, star_mul', star_inv₀, Complex.star_def,
        Complex.conj_natCast, mul_comm]
    rw [hnt]
    have horth : normTrace (pauliMat i * pauliMat j) = if i = j then 1 else 0 :=
      pauliBasis.orthonormal i j
    rw [horth]
    split_ifs <;> simp

/-- Product of two standard orthonormal bases on `ι × κ`. -/
noncomputable def StandardONB.kronecker {κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : StandardONB ι) (B : StandardONB κ) : StandardONB (ι × κ) where
  elem idx :=
    let q := idx.val / Fintype.card κ ^ 2
    let r := idx.val % Fintype.card κ ^ 2
    have hq : q < Fintype.card ι ^ 2 := by
      have hlt : idx.val < Fintype.card ι ^ 2 * Fintype.card κ ^ 2 := by
        simpa only [Fintype.card_prod, mul_pow] using idx.isLt
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : r < Fintype.card κ ^ 2 := Nat.mod_lt _ (sq_pos_of_pos Fintype.card_pos)
    A.elem ⟨q, hq⟩ ⊗ₖ B.elem ⟨r, hr⟩
  isHermitian idx := by
    change (_ ⊗ₖ _)ᴴ = _ ⊗ₖ _
    rw [conjTranspose_kronecker, (A.isHermitian _).eq, (B.isHermitian _).eq]
  elem_zero := by
    simp only [Nat.zero_div, Nat.zero_mod, A.elem_zero, B.elem_zero, one_kronecker_one]
  orthonormal i j := by
    rw [← mul_kronecker_mul, normTrace_kronecker, A.orthonormal, B.orthonormal]
    have hdiv : (i.val / Fintype.card κ ^ 2 = j.val / Fintype.card κ ^ 2 ∧
        i.val % Fintype.card κ ^ 2 = j.val % Fintype.card κ ^ 2) ↔ i = j := by
      constructor
      · rintro ⟨hq, hr⟩
        ext
        rw [← Nat.div_add_mod i.val (Fintype.card κ ^ 2),
          ← Nat.div_add_mod j.val (Fintype.card κ ^ 2), hq, hr]
      · rintro rfl; exact ⟨rfl, rfl⟩
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
      by_cases hq : i.val / Fintype.card κ ^ 2 = j.val / Fintype.card κ ^ 2
      · have hr : i.val % Fintype.card κ ^ 2 ≠ j.val % Fintype.card κ ^ 2 :=
          fun hr => h (hdiv.mp ⟨hq, hr⟩)
        simp [Fin.ext_iff, hq, hr]
      · simp [Fin.ext_iff, hq]

/-- Two-qubit Pauli basis `𝒜^{⊗ 2}` on `Fin 2 × Fin 2`. -/
noncomputable def twoQubitPauliBasis : StandardONB (Fin 2 × Fin 2) :=
  pauliBasis.kronecker pauliBasis

/-- Two-qubit conjugate Pauli basis `ℬ^{⊗ 2}` on `Fin 2 × Fin 2`. -/
noncomputable def twoQubitPauliConjBasis : StandardONB (Fin 2 × Fin 2) :=
  pauliConjBasis.kronecker pauliConjBasis

/-- A bipartite state has maximally mixed marginals (`Ψ_A = Ψ_B = I / d`). -/
structure HasMaxMixedMarginals [Fintype ι] [DecidableEq ι]
    (Ψ : Matrix (ι × ι) (ι × ι) ℂ) : Prop where
  /-- Alice's marginal `Tr_B(Ψ)` is maximally mixed. -/
  partialTraceRight_eq : partialTraceRight Ψ = (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
  /-- Bob's marginal `Tr_A(Ψ)` is maximally mixed. -/
  partialTraceLeft_eq : partialTraceLeft Ψ = (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)

@[simp] theorem pauliMat_zero : pauliMat 0 = 1 := by rfl
@[simp] theorem pauliMat_one : pauliMat 1 = TauCeti.pauli ![1, 0, 0] := by rfl
@[simp] theorem pauliMat_two : pauliMat 2 = TauCeti.pauli ![0, 1, 0] := by rfl
@[simp] theorem pauliMat_three : pauliMat 3 = TauCeti.pauli ![0, 0, 1] := by rfl

theorem pauliX₂_eq : pauliX₂ = TauCeti.pauli ![1, 0, 0] := by rfl
theorem pauliY₂_eq : pauliY₂ = TauCeti.pauli ![0, 1, 0] := by rfl
theorem pauliZ₂_eq : pauliZ₂ = TauCeti.pauli ![0, 0, 1] := by rfl

@[simp] theorem pauliBasis_elem (i : Fin 4) : pauliBasis.elem i = pauliMat i := by rfl
@[simp] theorem pauliConjBasis_elem (i : Fin 4) :
    pauliConjBasis.elem i = (pauliMat i).map star := by rfl

theorem twoQubitPauliBasis_eq : twoQubitPauliBasis = pauliBasis.kronecker pauliBasis := by rfl
theorem twoQubitPauliConjBasis_eq :
    twoQubitPauliConjBasis = pauliConjBasis.kronecker pauliConjBasis := by rfl

theorem StandardONB.kronecker_elem {κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : StandardONB ι) (B : StandardONB κ)
    (i : Fin (Fintype.card ι ^ 2)) (j : Fin (Fintype.card κ ^ 2))
    (idx : Fin (Fintype.card (ι × κ) ^ 2))
    (hidx : idx.val = i.val * Fintype.card κ ^ 2 + j.val) :
    (A.kronecker B).elem idx = A.elem i ⊗ₖ B.elem j := by
  have hk_pos : 0 < Fintype.card κ ^ 2 := sq_pos_of_pos Fintype.card_pos
  have hq : idx.val / Fintype.card κ ^ 2 = i.val := by
    rw [hidx, mul_comm i.val, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hr : idx.val % Fintype.card κ ^ 2 = j.val := by
    rw [hidx, mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  change A.elem ⟨idx.val / Fintype.card κ ^ 2, _⟩ ⊗ₖ B.elem ⟨idx.val % Fintype.card κ ^ 2, _⟩ = _
  congr 1 <;> congr 1 <;> ext <;> [exact hq; exact hr]

/-- Quantum maximal correlation of a bipartite state with maximally mixed marginals
(`def:maximalcorrelation`, Beigi 2013). -/
noncomputable def quantumMaximalCorrelation [Fintype ι] (Ψ : Matrix (ι × ι) (ι × ι) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ P Q : Matrix ι ι ℂ,
    P.IsHermitian ∧ Q.IsHermitian ∧ P.trace = 0 ∧ Q.trace = 0 ∧
    (normTrace (P * P)).re = 1 ∧ (normTrace (Q * Q)).re = 1 ∧
    r = |((P ⊗ₖ Q) * Ψ).trace.re| }

/-- The correlation matrix `Corr(φ, 𝒜, ℬ)_{i,j} = Re(Tr(φ (𝒜_i ⊗ ℬ_j)))` (Qin–Yao 2021). -/
noncomputable def corrMatrix [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : Matrix (ι × ι) (ι × ι) ℂ) (A B : StandardONB ι) :
    Matrix (Fin (Fintype.card ι ^ 2)) (Fin (Fintype.card ι ^ 2)) ℝ :=
  fun i j => (φ * (A.elem i ⊗ₖ B.elem j)).trace.re

/-- The correlation matrix of the `n`-fold tensor power `φ^{⊗ n}`. -/
noncomputable def corrMatrixPower [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (φ : Matrix (ι × ι) (ι × ι) ℂ) (A B : StandardONB ι) :
    Matrix (Fin n → Fin (Fintype.card ι ^ 2)) (Fin n → Fin (Fintype.card ι ^ 2)) ℝ :=
  fun x y => (bipartiteTensorPower n φ * (A.tensorElem x ⊗ₖ B.tensorElem y)).trace.re

/-- The `m`-dimensional depolarizing channel `Δ_ρ(M) = ρ M + (1 - ρ) (Tr(M) / m) I_m`. -/
noncomputable def depolarizingChannel [Fintype ι] [DecidableEq ι] (ρ : ℝ)
    (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (ρ : ℂ) • M + ((1 - ρ : ℝ) : ℂ) • (normTrace M • (1 : Matrix ι ι ℂ))

/-- The depolarized EPR pair `Φ_ρ = Δ_ρ^{(4)}(Φ) = ρ Φ + (1 - ρ) I / 4`. -/
noncomputable def depolarizedEpr (ρ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  depolarizingChannel ρ eprState

/-- The depolarized two-EPR-pair state `Φ_ρ^{(2)} = Δ_ρ^{(16)}(Φ^{⊗ 2})`. -/
noncomputable def depolarizedTwoEpr (ρ : ℝ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  depolarizingChannel ρ twoEprState

/-- Noise model for the CHSH game (`def:chsh` and `share-state-assumption`): a two-qubit
bipartite density matrix with maximally mixed marginals and quantum maximal correlation `≤ ρ`
for `ρ ∈ (0, 1)`. -/
structure ChshNoiseModel (ρ : ℝ) (Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop where
  /-- Positivity of the correlation parameter `ρ`. -/
  rho_pos : 0 < ρ
  /-- Strict upper bound `ρ < 1`. -/
  rho_lt_one : ρ < 1
  /-- `Ψ` is a valid bipartite density matrix. -/
  isDensity : IsDensityMatrix Ψ
  /-- Both local marginals of `Ψ` are maximally mixed (`I / 2`). -/
  maxMixed : HasMaxMixedMarginals Ψ
  /-- The quantum maximal correlation of `Ψ` is at most `ρ`. -/
  maxCorr_le : quantumMaximalCorrelation Ψ ≤ ρ

theorem quantumMaximalCorrelation_eq [Fintype ι] (Ψ : Matrix (ι × ι) (ι × ι) ℂ) :
    quantumMaximalCorrelation Ψ =
      sSup { r : ℝ | ∃ P Q : Matrix ι ι ℂ,
        P.IsHermitian ∧ Q.IsHermitian ∧ P.trace = 0 ∧ Q.trace = 0 ∧
        (normTrace (P * P)).re = 1 ∧ (normTrace (Q * Q)).re = 1 ∧
        r = |((P ⊗ₖ Q) * Ψ).trace.re| } := by rfl

theorem corrMatrix_apply [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : Matrix (ι × ι) (ι × ι) ℂ) (A B : StandardONB ι) (i j : Fin (Fintype.card ι ^ 2)) :
    corrMatrix φ A B i j = (φ * (A.elem i ⊗ₖ B.elem j)).trace.re := by rfl

theorem corrMatrixPower_apply [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ℕ) (φ : Matrix (ι × ι) (ι × ι) ℂ) (A B : StandardONB ι)
    (x y : Fin n → Fin (Fintype.card ι ^ 2)) :
    corrMatrixPower n φ A B x y =
      (bipartiteTensorPower n φ * (A.tensorElem x ⊗ₖ B.tensorElem y)).trace.re := by rfl

theorem depolarizingChannel_eq [Fintype ι] [DecidableEq ι] (ρ : ℝ) (M : Matrix ι ι ℂ) :
    depolarizingChannel ρ M =
      (ρ : ℂ) • M + ((1 - ρ : ℝ) : ℂ) • (normTrace M • (1 : Matrix ι ι ℂ)) := by rfl

theorem depolarizedEpr_eq (ρ : ℝ) : depolarizedEpr ρ = depolarizingChannel ρ eprState := by rfl

theorem depolarizedTwoEpr_eq (ρ : ℝ) :
    depolarizedTwoEpr ρ = depolarizingChannel ρ twoEprState := by rfl

end PauliAnalysis

end Papers.arxiv_2509_20350
