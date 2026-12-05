module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han-Hsuan Lin, Ronald de Wolf, "Getting
   almost all the bits from a quantum random access code", arXiv:2506.01903,
   https://arxiv.org/abs/2506.01903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefKernel
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Core Definitions for "Getting Almost All the Bits from a Quantum Random Access Code"

This module defines the mathematical objects studied in Han-Hsuan Lin and Ronald de Wolf,
*Getting almost all the bits from a quantum random access code* (`arXiv:2506.01903`), building
directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers (`Cslib.Quantum.POVM`,
`Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.vonNeumannEntropy`, `Cslib.Quantum.SupportLE`,
`Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.mutualInfo`, `hammingDist`, and
`Real.binEntropy`).

## Main definitions

* `Papers.arxiv_2506_01903.QRAC`: an `(n, m, p)`-quantum random access code (Definition 1,
  `main.tex:143-148`).
* `Papers.arxiv_2506_01903.ClassicalRAC`: a classical `(n, m, p)`-random access code with
  deterministic bit decoders, together with its embedding `ClassicalRAC.toQRAC` as a diagonal QRAC.
* `Papers.arxiv_2506_01903.binaryEntropyBits`: binary entropy `H(p)` in bits.
* `Papers.arxiv_2506_01903.ensembleAvg`, `invSqrtPosSemidef`, `suppProj`, `ensembleSuccessProb`,
  `maxSuccessProb`: Pretty Good Measurement (PGM) quantities (`main.tex:232-261`).
* `Papers.arxiv_2506_01903.cqState`, `vonNeumannEntropy`, `condVonNeumannEntropy`,
  `quantumMutualInfo`, `condQuantumMutualInfo`: quantum information measures (Definitions 2–4,
  `main.tex:211, 277-311`).
* `Papers.arxiv_2506_01903.maxRelEntropyReal`, `maxRelEntropy`, `maxInfo`, `CPTPMap`:
  max-relative entropy, max-information, and finite-dimensional CPTP channels (Definitions 5–6,
  `main.tex:324-338, 365-368`).
* `Papers.arxiv_2506_01903.ClassicalChannel`, `shannonCapacity`, `maxChannelCapacity`,
  `OneWayProtocol`: classical channels, capacities, and one-way protocols (Definitions 7–8,
  `main.tex:424-460`).
* `Papers.arxiv_2506_01903.expectedHammingDist`, `expectedHammingDistAt`,
  `QRACWorstCaseBitConjecture`: average-case and worst-case expected Hamming distance and
  Conjecture 1 (`main.tex:518-587, 795-802`).
-/

public section

universe u v

namespace Papers.arxiv_2506_01903

open Matrix Finset
open Cslib.Quantum
open Cslib.Probability.PMF
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Quantum and classical random access codes -/

/-- An `(n, m, p)`-quantum random access code (QRAC): a map assigning to each `n`-bit string `x`
an `m`-qubit density matrix `encode x` such that for each coordinate `i : Fin n`, some 2-outcome
POVM recovers `x i` with probability at least `p` for every `x` (`main.tex:143-148`). -/
@[ext]
structure QRAC (n m : ℕ) (p : ℝ) where
  /-- The encoding map sending an `n`-bit string to an `m`-qubit density matrix. -/
  encode : (Fin n → Bool) → Matrix (Fin m → Bool) (Fin m → Bool) ℂ
  /-- Every encoded state is a density matrix (positive semidefinite with trace 1). -/
  isDensityMatrix : ∀ x, IsDensityMatrix (encode x)
  /-- For each bit position `i`, there is a 2-outcome POVM recovering `x i` with probability
  at least `p` on every input `x`. -/
  decodable : ∀ i : Fin n, ∃ M : POVM Bool (Fin m → Bool),
    ∀ x : Fin n → Bool, p ≤ M.densityProb (encode x) (x i)

/-- A classical `(n, m, p)`-random access code (RAC): a randomized encoder mapping each `n`-bit
string to a distribution on `m`-bit strings, together with deterministic decoders recovering each
bit `x i` with probability at least `p` (`main.tex:175, 203, 667-669`). -/
@[ext]
structure ClassicalRAC (n m : ℕ) (p : ℝ) where
  /-- The randomized classical encoding map sending an `n`-bit string to a distribution over
  `m`-bit strings. -/
  encode : (Fin n → Bool) → PMF (Fin m → Bool)
  /-- For each bit position `i`, there is a deterministic decoder recovering `x i` with
  probability at least `p` on every input `x`. -/
  decodable : ∀ i : Fin n, ∃ D : (Fin m → Bool) → Bool,
    ∀ x : Fin n → Bool, p ≤ ((encode x).map D (x i)).toReal

/-- Any `(n, m, p)`-QRAC with `n ≥ 1` has success probability `p ≤ 1`. -/
theorem QRAC.prob_le_one {n m : ℕ} {p : ℝ} (C : QRAC n m p) (hn : 0 < n) : p ≤ 1 := by
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨M, hM⟩ := C.decodable i0
  let x0 : Fin n → Bool := fun _ ↦ false
  have h1 : p ≤ M.densityProb (C.encode x0) (x0 i0) := hM x0
  have h2 : M.densityProb (C.encode x0) (x0 i0) ≤ ∑ b : Bool, M.densityProb (C.encode x0) b :=
    Finset.single_le_sum (fun b _ ↦ M.densityProb_nonneg (C.isDensityMatrix x0).posSemidef b)
      (Finset.mem_univ (x0 i0))
  have h3 : ∑ b : Bool, M.densityProb (C.encode x0) b = 1 := by
    rw [M.sum_densityProb, (C.isDensityMatrix x0).trace_eq_one, Complex.one_re]
  linarith

/-- The diagonal density matrix associated to a finite probability distribution `μ`. -/
@[expose] noncomputable def diagonalDensityMatrix {α : Type*} [DecidableEq α]
    (μ : PMF α) : Matrix α α ℂ :=
  Matrix.diagonal fun a ↦ ((μ a).toReal : ℂ)

/-- Diagonal characterization of `diagonalDensityMatrix`. -/
theorem diagonalDensityMatrix_eq_diagonal {α : Type*} [DecidableEq α] (μ : PMF α) :
    diagonalDensityMatrix μ = Matrix.diagonal fun a ↦ ((μ a).toReal : ℂ) :=
  rfl

/-- The diagonal matrix of a `PMF` is a density matrix. -/
theorem isDensityMatrix_diagonalDensityMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF α) : IsDensityMatrix (diagonalDensityMatrix μ) := by
  constructor
  · rw [diagonalDensityMatrix, Matrix.posSemidef_diagonal_iff]
    intro a
    exact Complex.zero_le_real.mpr ENNReal.toReal_nonneg
  · rw [diagonalDensityMatrix, Matrix.trace_diagonal]
    exact_mod_cast Cslib.Probability.PMF.sum_toReal μ

/-- The diagonal 2-outcome POVM corresponding to a deterministic Boolean decoder `D`. -/
@[expose] noncomputable def diagonalDecoderPOVM {α : Type*} [Fintype α] [DecidableEq α]
    (D : α → Bool) : POVM Bool α where
  effect b := Matrix.diagonal fun a ↦ if D a = b then (1 : ℂ) else 0
  posSemidef b := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro a
    split_ifs <;> simp
  sum_effect := by
    ext a a'
    rw [Matrix.sum_apply, Fintype.sum_bool]
    by_cases h : a = a'
    · subst h
      cases hD : D a <;> simp [hD]
    · simp [h]

/-- Effect operator of `diagonalDecoderPOVM`. -/
theorem diagonalDecoderPOVM_effect {α : Type*} [Fintype α] [DecidableEq α]
    (D : α → Bool) (b : Bool) :
    (diagonalDecoderPOVM D).effect b = Matrix.diagonal fun a ↦ if D a = b then (1 : ℂ) else 0 :=
  rfl

/-- Measurement probability of a diagonal decoder POVM on a diagonal density matrix equals the
pushforward probability under `D`. -/
theorem diagonalDecoderPOVM_densityProb {α : Type*} [Fintype α] [DecidableEq α]
    (D : α → Bool) (μ : PMF α) (b : Bool) :
    (diagonalDecoderPOVM D).densityProb (diagonalDensityMatrix μ) b = ((μ.map D) b).toReal := by
  rw [POVM.densityProb, diagonalDecoderPOVM, diagonalDensityMatrix]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : b = D a
  · subst h
    simp
  · have h' : D a ≠ b := Ne.symm h
    simp [h, h']

/-- Every classical `(n, m, p)`-RAC embeds as a diagonal `(n, m, p)`-QRAC (`main.tex:175, 203`). -/
noncomputable def ClassicalRAC.toQRAC {n m : ℕ} {p : ℝ} (C : ClassicalRAC n m p) :
    QRAC n m p where
  encode x := diagonalDensityMatrix (C.encode x)
  isDensityMatrix x := isDensityMatrix_diagonalDensityMatrix (C.encode x)
  decodable i := by
    obtain ⟨D, hD⟩ := C.decodable i
    refine ⟨diagonalDecoderPOVM D, fun x ↦ ?_⟩
    rw [diagonalDecoderPOVM_densityProb]
    exact hD x

/-! ### Binary entropy in bits -/

/-- Binary entropy in bits: `H(p) = -p log₂ p - (1 - p) log₂ (1 - p)` (`main.tex:175`). -/
@[expose] noncomputable def binaryEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Expression of `binaryEntropyBits` in terms of `Real.binEntropy` and `Real.log 2`. -/
theorem binaryEntropyBits_eq_div_log (p : ℝ) :
    binaryEntropyBits p = Real.binEntropy p / Real.log 2 :=
  rfl

@[simp]
theorem binaryEntropyBits_zero : binaryEntropyBits 0 = 0 := by
  simp [binaryEntropyBits]

@[simp]
theorem binaryEntropyBits_one : binaryEntropyBits 1 = 0 := by
  simp [binaryEntropyBits]

@[simp]
theorem binaryEntropyBits_two_inv : binaryEntropyBits 2⁻¹ = 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binaryEntropyBits, Real.binEntropy_two_inv, div_self hlog]

theorem binaryEntropyBits_half : binaryEntropyBits (1 / 2) = 1 := by
  rw [one_div, binaryEntropyBits_two_inv]

theorem binaryEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_nonneg (by norm_num))

theorem binaryEntropyBits_le_one (p : ℝ) : binaryEntropyBits p ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binaryEntropyBits, div_le_one hlog]
  exact Real.binEntropy_le_log_two

theorem binaryEntropyBits_strictMonoOn :
    StrictMonoOn binaryEntropyBits (Set.Icc 0 (1 / 2)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro x hx y hy hxy
  rw [one_div] at hx hy
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn hx hy hxy) hlog

theorem binaryEntropyBits_monoOn :
    MonotoneOn binaryEntropyBits (Set.Icc 0 (1 / 2)) :=
  binaryEntropyBits_strictMonoOn.monotoneOn

theorem concaveOn_binaryEntropyBits :
    ConcaveOn ℝ (Set.Icc 0 1) binaryEntropyBits := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : ConcaveOn ℝ (Set.Icc 0 1) (fun x ↦ (Real.log 2)⁻¹ * Real.binEntropy x) :=
    Real.strictConcave_binEntropy.concaveOn.smul (inv_nonneg.mpr hlog.le)
  have hEq : (fun x ↦ (Real.log 2)⁻¹ * Real.binEntropy x) = binaryEntropyBits := by
    funext x
    rw [binaryEntropyBits, div_eq_inv_mul]
  rwa [hEq] at h

/-! ### Pretty Good Measurement (PGM) quantities -/

section PGMDefs

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- The average density matrix `ρ = ∑_x P_x ρ_x` of an ensemble `{(P_x, ρ_x)}`
(`main.tex:242`). -/
@[expose] noncomputable def ensembleAvg (P : PMF X) (ρ : X → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ x, (P x).toReal • ρ x

omit [Fintype ι] in
/-- Sum expansion of `ensembleAvg`. -/
theorem ensembleAvg_eq_sum (P : PMF X) (ρ : X → Matrix ι ι ℂ) :
    ensembleAvg P ρ = ∑ x, (P x).toReal • ρ x :=
  rfl

/-- The average state of an ensemble of density matrices is a density matrix. -/
theorem isDensityMatrix_ensembleAvg (P : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) : IsDensityMatrix (ensembleAvg P ρ) :=
  Cslib.Quantum.isDensityMatrix_pmf_sum P ρ hρ

variable [DecidableEq ι]

/-- The pseudoinverse square root `ρ^{-1/2}` defined via Hermitian functional calculus, taking
value `0` on `ker(ρ)` (`main.tex:244-246`). -/
@[expose] noncomputable def invSqrtPosSemidef (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) ρ

/-- Functional-calculus characterization of `invSqrtPosSemidef`. -/
theorem invSqrtPosSemidef_eq_cfc (ρ : Matrix ι ι ℂ) :
    invSqrtPosSemidef ρ = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) ρ :=
  rfl

/-- The orthogonal support projection `Π_ρ` onto `supp(ρ) = (ker ρ)⊥` via functional calculus. -/
@[expose] noncomputable def suppProj (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1) ρ

/-- Functional-calculus characterization of `suppProj`. -/
theorem suppProj_eq_cfc (ρ : Matrix ι ι ℂ) :
    suppProj ρ = cfc (fun t : ℝ ↦ if t = 0 then (0 : ℝ) else 1) ρ :=
  rfl

/-- Average-case success probability `∑_x P_x Tr(Q_x ρ_x)` of a POVM `Q` on an ensemble
`{(P_x, ρ_x)}` (`main.tex:235`). -/
@[expose] noncomputable def ensembleSuccessProb (P : PMF X) (ρ : X → Matrix ι ι ℂ)
    (Q : POVM X ι) : ℝ :=
  ∑ x, (P x).toReal * Q.densityProb (ρ x) x

/-- Sum expansion of `ensembleSuccessProb`. -/
theorem ensembleSuccessProb_eq_sum (P : PMF X) (ρ : X → Matrix ι ι ℂ) (Q : POVM X ι) :
    ensembleSuccessProb P ρ Q = ∑ x, (P x).toReal * Q.densityProb (ρ x) x :=
  rfl

/-- Optimal average-case identification probability `p_max = sup_Q ∑_x P_x Tr(Q_x ρ_x)`
(`main.tex:238`). -/
@[expose] noncomputable def maxSuccessProb (P : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  sSup (Set.range (ensembleSuccessProb P ρ))

/-- Supremum characterization of `maxSuccessProb`. -/
theorem maxSuccessProb_eq_sSup (P : PMF X) (ρ : X → Matrix ι ι ℂ) :
    maxSuccessProb P ρ = sSup (Set.range (ensembleSuccessProb P ρ)) :=
  rfl

end PGMDefs

/-! ### Expected Hamming distance and Conjecture 1 -/

section HammingExpectation

/-- Expected Hamming distance `E_{y ~ Tr(Q_y ρ_x)} [d_H(x, y)]` for a fixed input `x`
(`main.tex:584`). -/
@[expose] noncomputable def expectedHammingDistAt {n m : ℕ} {p : ℝ} (C : QRAC n m p)
    (Q : POVM (Fin n → Bool) (Fin m → Bool)) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, Q.densityProb (C.encode x) y * (hammingDist x y : ℝ)

/-- Sum expansion of `expectedHammingDistAt`. -/
theorem expectedHammingDistAt_eq_sum {n m : ℕ} {p : ℝ} (C : QRAC n m p)
    (Q : POVM (Fin n → Bool) (Fin m → Bool)) (x : Fin n → Bool) :
    expectedHammingDistAt C Q x =
      ∑ y : Fin n → Bool, Q.densityProb (C.encode x) y * (hammingDist x y : ℝ) :=
  rfl

/-- Average-case expected Hamming distance `E_{x ~ P_X, y ~ Tr(Q_y ρ_x)} [d_H(x, y)]`
(`main.tex:522`). -/
@[expose] noncomputable def expectedHammingDist {n m : ℕ} {p : ℝ} (C : QRAC n m p)
    (P : PMF (Fin n → Bool)) (Q : POVM (Fin n → Bool) (Fin m → Bool)) : ℝ :=
  ∑ x : Fin n → Bool, (P x).toReal * expectedHammingDistAt C Q x

/-- Sum expansion of `expectedHammingDist`. -/
theorem expectedHammingDist_eq_sum {n m : ℕ} {p : ℝ} (C : QRAC n m p)
    (P : PMF (Fin n → Bool)) (Q : POVM (Fin n → Bool) (Fin m → Bool)) :
    expectedHammingDist C P Q = ∑ x : Fin n → Bool, (P x).toReal * expectedHammingDistAt C Q x :=
  rfl

/-- **Conjecture 1** (`main.tex:795-802`): for every
`(n, m, p)`-QRAC with `1/2 ≤ p`, there exists a POVM `{Q_y}` such that for every input
`x ∈ {0, 1}^n` and every bit index `i ∈ [n]`, `Pr_{y ~ Tr(Q_y ρ_x)}[x_i ≠ y_i] ≤ 2 p (1 - p)`. -/
@[expose] def QRACWorstCaseBitConjecture : Prop :=
  ∀ {n m : ℕ} {p : ℝ}, 1 / 2 ≤ p → ∀ (C : QRAC n m p),
    ∃ Q : POVM (Fin n → Bool) (Fin m → Bool),
      ∀ (x : Fin n → Bool) (i : Fin n),
        (∑ y : Fin n → Bool, if y i ≠ x i then Q.densityProb (C.encode x) y else 0) ≤
          2 * p * (1 - p)

end HammingExpectation

/-! ### Information-theoretic definitions (`main.tex:211, 277-338, 424-460`) -/

section QuantumInfoDefs

/-- Classical-quantum state `ρ_{XA} = ∑_x p_x |x⟩⟨x| ⊗ ρ_A^x` (`main.tex:211`). -/
@[expose] noncomputable def cqState {X ι : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) : Matrix (X × ι) (X × ι) ℂ :=
  ∑ x : X, (p x).toReal • (Matrix.single x x (1 : ℂ) ⊗ₖ ρ x)

/-- Sum expansion of a classical-quantum state. -/
theorem cqState_eq_sum {X ι : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    cqState p ρ = ∑ x : X, (p x).toReal • (Matrix.single x x (1 : ℂ) ⊗ₖ ρ x) :=
  rfl

/-- Entrywise formula for a classical-quantum state. -/
theorem cqState_apply {X ι : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) (a b : X × ι) :
    cqState p ρ a b = if a.1 = b.1 then ((p a.1).toReal : ℂ) * ρ a.1 a.2 b.2 else 0 := by
  rw [cqState, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Complex.real_smul]
  by_cases h : a.1 = b.1
  · rw [ite_eq_left h, Finset.sum_eq_single a.1]
    · simp [h]
    · intro x _ hx
      simp [hx]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x = a.1
    · subst hx
      simp [h]
    · simp [hx]

/-- The classical marginal `Tr_A(ρ_{XA})` is the diagonal matrix of `p`. -/
theorem partialTraceRight_cqState {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    partialTraceRight (cqState p ρ) = diagonalDensityMatrix p := by
  ext x y
  rw [partialTraceRight_apply, diagonalDensityMatrix]
  by_cases h : x = y
  · subst h
    simp only [cqState_apply, ite_true, Matrix.diagonal_apply_eq, ← Finset.mul_sum]
    change ((p x).toReal : ℂ) * (ρ x).trace = _
    rw [(hρ x).trace_eq_one, mul_one]
  · simp [cqState_apply, h]

/-- The quantum marginal `Tr_X(ρ_{XA})` is the ensemble average `∑_x p_x ρ_x`. -/
theorem partialTraceLeft_cqState {X ι : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    partialTraceLeft (cqState p ρ) = ensembleAvg p ρ := by
  ext i j
  rw [partialTraceLeft_apply, ensembleAvg, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [cqState_apply, Complex.real_smul]

/-- A classical-quantum state formed from density matrices is a density matrix. -/
theorem isDensityMatrix_cqState {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    IsDensityMatrix (cqState p ρ) := by
  constructor
  · rw [cqState]
    refine Matrix.posSemidef_sum Finset.univ fun x _ ↦ ?_
    refine Matrix.PosSemidef.smul ?_ ENNReal.toReal_nonneg
    have hsingle : (Matrix.single x x (1 : ℂ)).PosSemidef := by
      have hdiag : Matrix.single x x (1 : ℂ) =
          Matrix.diagonal (fun y : X ↦ if y = x then 1 else 0) := by
        ext a b
        by_cases hab : a = b
        · subst hab; by_cases hax : a = x <;> simp [Matrix.single_apply, hax, eq_comm]
        · simp only [Matrix.single_apply, Matrix.diagonal_apply_ne _ hab]
          split_ifs with h1
          · exact False.elim (hab (h1.1.symm.trans h1.2))
          · rfl
      rw [hdiag, Matrix.posSemidef_diagonal_iff]
      intro y; split_ifs <;> simp
    exact hsingle.kronecker (hρ x).posSemidef
  · rw [← trace_partialTraceRight, partialTraceRight_cqState p hρ,
      (isDensityMatrix_diagonalDensityMatrix p).trace_eq_one]

/-- **Definition 2** (von Neumann entropy, `main.tex:277-282`):
`H(ρ) = -Tr(ρ log₂ ρ)`, directly reusing `Cslib.Quantum.vonNeumannEntropy`. -/
noncomputable abbrev vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy ρ

/-- **Definition 3** (Conditional quantum entropy, `main.tex:286-292`):
`H(A | B)_ρ = H(ρ_{AB}) - H(ρ_B)`. -/
noncomputable def condVonNeumannEntropy {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  vonNeumannEntropy ρ - vonNeumannEntropy (partialTraceLeft ρ)

/-- **Definition 4a** (Quantum mutual information, `main.tex:301-307`):
`I(A : B)_ρ = H(ρ_A) + H(ρ_B) - H(ρ_{AB})`. -/
noncomputable def quantumMutualInfo {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  vonNeumannEntropy (partialTraceRight ρ) + vonNeumannEntropy (partialTraceLeft ρ) -
    vonNeumannEntropy ρ

/-- **Definition 4b** (Conditional quantum mutual information, `main.tex:309`): `I(A : B | C)_ρ
= I(A : BC)_ρ - I(A : C)_ρ`. -/
noncomputable def condQuantumMutualInfo {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (ρ : Matrix (α × (β × γ)) (α × (β × γ)) ℂ) : ℝ :=
  let ρAC : Matrix (α × γ) (α × γ) ℂ :=
    Matrix.of fun (a, c) (a', c') ↦ ∑ b : β, ρ (a, (b, c)) (a', (b, c'))
  quantumMutualInfo ρ - quantumMutualInfo ρAC

/-- Real-valued max-relative entropy `D_max(ρ ‖ σ) = inf {r ∈ ℝ | ρ ≤ 2^r σ}` when
`supp(ρ) ⊆ supp(σ)` (Definition 5, `main.tex:324-328`). -/
@[expose] noncomputable def maxRelEntropyReal {ι : Type*} (ρ σ : Matrix ι ι ℂ) : ℝ :=
  sInf {r : ℝ | ρ ≤ ((2 : ℝ) ^ r) • σ}

/-- Extended max-relative entropy `D_max(ρ ‖ σ) ∈ WithTop ℝ`, returning `⊤` when
`¬ SupportLE ρ σ` (Definition 5, `main.tex:324-328`). -/
@[expose] noncomputable def maxRelEntropy {ι : Type*} [Fintype ι]
    (ρ σ : Matrix ι ι ℂ) : WithTop ℝ := by
  classical
  exact if SupportLE ρ σ then (maxRelEntropyReal ρ σ : WithTop ℝ) else ⊤

/-- **Definition 6** (Max-information, `main.tex:331-338`):
`I_max(A : B)_ρ = inf_{σ_B ∈ D(H_B)} D_max(ρ_{AB} ‖ ρ_A ⊗ σ_B)`. -/
@[expose] noncomputable def maxInfo {α β : Type*} [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf {r : ℝ | ∃ σ : Matrix β β ℂ,
    IsDensityMatrix σ ∧ ρ ≤ ((2 : ℝ) ^ r) • (partialTraceRight ρ ⊗ₖ σ)}

/-- Infimum characterization of `maxInfo`. -/
theorem maxInfo_eq_sInf {α β : Type*} [Fintype β] (ρ : Matrix (α × β) (α × β) ℂ) :
    maxInfo ρ = sInf {r : ℝ | ∃ σ : Matrix β β ℂ,
      IsDensityMatrix σ ∧ ρ ≤ ((2 : ℝ) ^ r) • (partialTraceRight ρ ⊗ₖ σ)} :=
  rfl

/-- Apply `id_k ⊗ Φ` to a block matrix on `Fin k × ι`. -/
@[expose] def tensorIdApply {ι κ : Type*} (k : ℕ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (M : Matrix (Fin k × ι) (Fin k × ι) ℂ) : Matrix (Fin k × κ) (Fin k × κ) ℂ :=
  Matrix.of fun a b ↦ Φ (Matrix.of fun i j ↦ M (a.1, i) (b.1, j)) a.2 b.2

/-- Entrywise formula for `tensorIdApply`. -/
theorem tensorIdApply_apply {ι κ : Type*} (k : ℕ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (M : Matrix (Fin k × ι) (Fin k × ι) ℂ) (a b : Fin k × κ) :
    tensorIdApply k Φ M a b = Φ (Matrix.of fun i j ↦ M (a.1, i) (b.1, j)) a.2 b.2 :=
  rfl

/-- A completely positive, trace-preserving (CPTP) linear map `L(H_A) → L(H_B)`
(`main.tex:365-368`). -/
@[ext]
structure CPTPMap (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] where
  /-- The underlying `ℂ`-linear superoperator. -/
  toLinearMap : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ
  /-- Complete positivity on all finite-dimensional ancilla systems `Fin k`. -/
  completelyPositive : ∀ (k : ℕ) (M : Matrix (Fin k × ι) (Fin k × ι) ℂ),
    M.PosSemidef → (tensorIdApply k toLinearMap M).PosSemidef
  /-- Trace preservation: `Tr(Φ(M)) = Tr(M)`. -/
  tracePreserving : ∀ M : Matrix ι ι ℂ, (toLinearMap M).trace = M.trace

/-- Action of `id_X ⊗ Φ` on a bipartite matrix on `X × ι`. -/
@[expose] def CPTPMap.tensorLeft {X ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Φ : CPTPMap ι κ) (M : Matrix (X × ι) (X × ι) ℂ) : Matrix (X × κ) (X × κ) ℂ :=
  Matrix.of fun a b ↦ Φ.toLinearMap (Matrix.of fun i j ↦ M (a.1, i) (b.1, j)) a.2 b.2

/-- A CPTP map preserves positive semidefiniteness. -/
theorem CPTPMap.posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Φ : CPTPMap ι κ) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (Φ.toLinearMap M).PosSemidef := by
  let M' : Matrix (Fin 1 × ι) (Fin 1 × ι) ℂ := Matrix.of fun a b ↦ M a.2 b.2
  have hM' : M'.PosSemidef := by
    have hsub : M' = M.submatrix Prod.snd Prod.snd := rfl
    rw [hsub]
    exact hM.submatrix Prod.snd
  have hcp := Φ.completelyPositive 1 M' hM'
  have hres : Φ.toLinearMap M = (tensorIdApply 1 Φ.toLinearMap M').submatrix (fun i ↦ (0, i))
      (fun j ↦ (0, j)) := by
    ext i j
    rfl
  rw [hres]
  exact hcp.submatrix _

/-- A CPTP map preserves Loewner order `A ≤ B`. -/
theorem CPTPMap.mono {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Φ : CPTPMap ι κ) {A B : Matrix ι ι ℂ} (hAB : A ≤ B) :
    Φ.toLinearMap A ≤ Φ.toLinearMap B := by
  rw [Matrix.le_iff, ← map_sub]
  exact Φ.posSemidef (Matrix.le_iff.mp hAB)

/-- A CPTP map sends density matrices to density matrices. -/
theorem CPTPMap.isDensityMatrix {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Φ : CPTPMap ι κ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ.toLinearMap ρ) :=
  ⟨Φ.posSemidef hρ.posSemidef, by rw [Φ.tracePreserving, hρ.trace_eq_one]⟩

/-- Applying `id_X ⊗ Φ` to a classical-quantum state applies `Φ` to each conditional state. -/
theorem CPTPMap.tensorLeft_cqState {X ι κ : Type*} [Fintype X] [DecidableEq X]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Φ : CPTPMap ι κ) (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    Φ.tensorLeft (cqState p ρ) = cqState p (fun x ↦ Φ.toLinearMap (ρ x)) := by
  ext ⟨x₁, k₁⟩ ⟨x₂, k₂⟩
  rw [CPTPMap.tensorLeft, Matrix.of_apply, cqState_apply]
  by_cases h : x₁ = x₂
  · subst h
    have hblk : (Matrix.of fun i j ↦ cqState p ρ (x₁, i) (x₁, j)) =
        ((p x₁).toReal : ℂ) • ρ x₁ := by
      ext i j
      simp [cqState_apply]
    rw [hblk, map_smul, ite_eq_left rfl, Matrix.smul_apply, smul_eq_mul]
  · have hblk : (Matrix.of fun i j ↦ cqState p ρ (x₁, i) (x₂, j)) = 0 := by
      ext i j
      simp [cqState_apply, h]
    rw [hblk, map_zero, ite_eq_right h, Matrix.zero_apply]

/-! ### Classical channels, capacities, and one-way protocols (`main.tex:424-460`) -/

/-- A classical channel from finite input alphabet `X` to finite output alphabet `Y`
(Definition 7, `main.tex:424-428`). -/
abbrev ClassicalChannel (X Y : Type*) := X → PMF Y

/-- The joint input-output `PMF` of a classical channel `E` on input distribution `P_X`
(`main.tex:429`). -/
@[expose] noncomputable def channelJointPMF {X Y : Type*} (E : ClassicalChannel X Y) (P : PMF X) :
    PMF (X × Y) :=
  P.bind fun x ↦ (E x).map (x, ·)

/-- The classical joint density matrix `∑_x P_x |x⟩⟨x| ⊗ diag(E(x))` of a channel `E` on input
distribution `P_X` (`main.tex:442`). -/
@[expose] noncomputable def channelCQState {X Y : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq Y] (E : ClassicalChannel X Y) (P : PMF X) :
    Matrix (X × Y) (X × Y) ℂ :=
  cqState P (fun x ↦ diagonalDensityMatrix (E x))

/-- Expansion of `channelCQState` as a classical-quantum state of diagonal output matrices. -/
theorem channelCQState_eq_cqState {X Y : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq Y] (E : ClassicalChannel X Y) (P : PMF X) :
    channelCQState E P = cqState P (fun x ↦ diagonalDensityMatrix (E x)) :=
  rfl

/-- **Definition 7a** (Shannon channel capacity, `main.tex:431-434`):
`C(E) = sup_{P_X} I(X : Y)`. -/
@[expose] noncomputable def shannonCapacity {X Y : Type*} [Finite X] [Finite Y]
    (E : ClassicalChannel X Y) : ℝ :=
  sSup (Set.range fun P : PMF X ↦ mutualInfo (channelJointPMF E P))

/-- **Definition 7b** (Max channel capacity, `main.tex:435-438`):
`C_max(E) = sup_{P_X} I_max(X : Y)`. -/
@[expose] noncomputable def maxChannelCapacity {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (E : ClassicalChannel X Y) : ℝ :=
  sSup (Set.range fun P : PMF X ↦ maxInfo (channelCQState E P))

/-- **Definition 8** (One-way communication protocol, `main.tex:451-460`):
Alice and Bob share randomness `R`, hold private randomness `R_A` and `R_B`, Alice sends a
bitstring message `M(x, R, R_A)`, and Bob outputs `y(M, R, R_B)`. -/
structure OneWayProtocol (X : Type u) (Y : Type v) where
  /-- Sample space for shared randomness `R`. -/
  SharedRand : Type (max u v)
  /-- Finite enumeration of shared randomness. -/
  [instFintypeShared : Fintype SharedRand]
  /-- Distribution of the shared random string `R`. -/
  sharedDist : PMF SharedRand
  /-- Sample space for Alice's private randomness `R_A`. -/
  AliceRand : Type (max u v)
  /-- Finite enumeration of Alice's private randomness. -/
  [instFintypeAlice : Fintype AliceRand]
  /-- Distribution of Alice's private random string `R_A`. -/
  aliceDist : PMF AliceRand
  /-- Sample space for Bob's private randomness `R_B`. -/
  BobRand : Type (max u v)
  /-- Finite enumeration of Bob's private randomness. -/
  [instFintypeBob : Fintype BobRand]
  /-- Distribution of Bob's private random string `R_B`. -/
  bobDist : PMF BobRand
  /-- Alice's message function `M(x, R, R_A)` producing a bitstring. -/
  message : X → SharedRand → AliceRand → List Bool
  /-- Bob's output function `y(M, R, R_B)`. -/
  decode : List Bool → SharedRand → BobRand → Y

instance instFintypeOneWayShared {X : Type u} {Y : Type v} (proto : OneWayProtocol X Y) :
    Fintype proto.SharedRand :=
  proto.instFintypeShared

instance instFintypeOneWayAlice {X : Type u} {Y : Type v} (proto : OneWayProtocol X Y) :
    Fintype proto.AliceRand :=
  proto.instFintypeAlice

instance instFintypeOneWayBob {X : Type u} {Y : Type v} (proto : OneWayProtocol X Y) :
    Fintype proto.BobRand :=
  proto.instFintypeBob

/-- The random output distribution `Π(x)` produced by Bob on input `x` (`main.tex:457-458`). -/
@[expose] noncomputable def OneWayProtocol.output {X : Type u} {Y : Type v}
    (proto : OneWayProtocol X Y) (x : X) : PMF Y :=
  proto.sharedDist.bind fun r ↦
    proto.aliceDist.bind fun rA ↦
      proto.bobDist.map fun rB ↦ proto.decode (proto.message x r rA) r rB

/-- Bind expansion of `OneWayProtocol.output`. -/
theorem OneWayProtocol.output_eq_bind {X : Type u} {Y : Type v}
    (proto : OneWayProtocol X Y) (x : X) :
    proto.output x =
      proto.sharedDist.bind fun r ↦
        proto.aliceDist.bind fun rA ↦
          proto.bobDist.map fun rB ↦ proto.decode (proto.message x r rA) r rB :=
  rfl

/-- Worst-case message length (in bits) transmitted by Alice on input `x` (`main.tex:458-459`). -/
@[expose] def OneWayProtocol.worstCaseMsgLen {X : Type u} {Y : Type v}
    (proto : OneWayProtocol X Y) (x : X) : ℕ :=
  Finset.univ.sup fun p : proto.SharedRand × proto.AliceRand ↦ (proto.message x p.1 p.2).length

/-- Maximum worst-case message length `max_{x ∈ X} T*_Π(x)` across all inputs `x`
(`main.tex:459, 474`). -/
@[expose] def OneWayProtocol.maxWorstCaseMsgLen {X : Type u} {Y : Type v} [Fintype X]
    (proto : OneWayProtocol X Y) : ℕ :=
  Finset.univ.sup proto.worstCaseMsgLen

theorem OneWayProtocol.maxWorstCaseMsgLen_le_iff {X : Type u} {Y : Type v} [Fintype X]
    (proto : OneWayProtocol X Y) (k : ℕ) :
    proto.maxWorstCaseMsgLen ≤ k ↔ ∀ x r rA, (proto.message x r rA).length ≤ k := by
  simp [OneWayProtocol.maxWorstCaseMsgLen, OneWayProtocol.worstCaseMsgLen, Finset.sup_le_iff]

end QuantumInfoDefs

end Papers.arxiv_2506_01903
