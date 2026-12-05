module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew M. Lin, Bing-Ze Lu, "Optimizing
   Mixed Quantum Channels via Projected Gradient Dynamics", arXiv:2506.21830,
   https://arxiv.org/abs/2506.21830, DOI: https://doi.org/10.1007/s11128-025-04995-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Shared Definitions for Mixed Quantum Channel Optimization and Projected Gradient Flow

This file establishes the canonical carriers, objective functions, Wirtinger/Euclidean gradient
components, projected descent vector field, and trajectory predicates used across the formalization
of *Optimizing Mixed Quantum Channels via Projected Gradient Dynamics* (`arXiv:2506.21830`).

## Main declarations

* `Papers.arxiv_2506_21830.realFrobInner`: the real Frobenius pairing `Re ⟪A, B⟫_ℂ` on complex
  matrices, together with bilinearity, symmetry, trace, and Hermitian/skew-Hermitian orthogonality
  lemmas.
* `Papers.arxiv_2506_21830.skewPart`: the skew-Hermitian part `(1 / 2) • (A - Aᴴ)`.
* `Papers.arxiv_2506_21830.mixedUnitaryChannel` and `mixedUnitaryChannelSimplex`: mixed-unitary
  quantum channels `ρ ↦ ∑ k, p_k U_k ρ U_k^*`.
* `Papers.arxiv_2506_21830.channelObj`, `multiChannelObj`, and `unitarySurrogateObj`: the
  single-pair and multi-pair Frobenius channel-matching objectives and the unitary surrogate
  splitting off `k`.
* `Papers.arxiv_2506_21830.paperGradU` and `paperGradP`: the gradient expressions in
  `\label{thm:gradient}`.
* `Papers.arxiv_2506_21830.flowFieldU`, `flowFieldP`, `flowField`, `IsDescentFlowSolution`, and
  `IsEquilibrium`: the continuous-time projected gradient flow on the simplex hyperplane and
  unitary group product.

## Source correspondence

* `\label{eq:optimization}`--`\label{eq:simplex}` (`main0303.tex:79-90`): `mixedUnitaryChannel`,
  `mixedUnitaryChannelSimplex`, `channelObj`, `channelObjSimplex`.
* `\label{eq:objfun}`, `\label{eq:objdec}` (`main0303.tex:117-153`):
  `channelRemainder`, `unitarySurrogateObj`, `paperGradU`, `paperGradUReal`, `paperGradUImag`,
  `paperGradP`.
* `\label{eq:sdf}`, `\label{eq:dyflow}` (`main0303.tex:248-265`): `skewPart`, `flowFieldU`,
  `flowFieldP`, `flowField`, `IsDescentFlowSolution`, `IsEquilibrium`.
* `\label{eq:example1multi}` (`main0303.tex:700-706`): `multiChannelObj`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21830

open Complex Finset Matrix
open scoped Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace

/-! ### Real Frobenius inner product and skew-Hermitian projection -/

section RealFrob

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Real-valued Frobenius inner product `Re ⟪A, B⟫_ℂ = Re (Tr (Aᴴ * B))` on complex matrices. -/
def realFrobInner (A B : Matrix m n ℂ) : ℝ :=
  Complex.re ⟪A, B⟫_ℂ

/-- Definitional formula for `realFrobInner`. -/
theorem realFrobInner_def (A B : Matrix m n ℂ) :
    realFrobInner A B = Complex.re ⟪A, B⟫_ℂ := by rfl

/-- `realFrobInner A B` equals `Re (Tr (Aᴴ * B))`. -/
theorem realFrobInner_eq_re_trace_conjTranspose_mul (A B : Matrix m n ℂ) :
    realFrobInner A B = ((Aᴴ * B).trace).re := by
  rw [realFrobInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- `realFrobInner A B` equals `Re (Tr (A * Bᴴ))`, matching the conjugate convention
`⟨X, Y⟩ = ∑ x_{ij} conj(y_{ij})`. -/
theorem realFrobInner_eq_re_trace_mul_conjTranspose (A B : Matrix m n ℂ) :
    realFrobInner A B = ((A * Bᴴ).trace).re := by
  rw [realFrobInner_eq_re_trace_conjTranspose_mul]
  have h2 : (Aᴴ * B).conjTranspose = Bᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h3 : star (Aᴴ * B).trace = (Bᴴ * A).trace := by
    rw [← h2, Matrix.trace_conjTranspose]
  rw [← Complex.conj_re (Aᴴ * B).trace, starRingEnd_apply, h3, Matrix.trace_mul_comm Bᴴ A]

/-- `realFrobInner A B` as the entrywise real-part sum `∑ i j, Re (A i j * conj (B i j))`. -/
theorem realFrobInner_eq_sum_re_mul_conj (A B : Matrix m n ℂ) :
    realFrobInner A B = ∑ i, ∑ j, (A i j * conj (B i j)).re := by
  rw [realFrobInner_def, Matrix.frobenius_inner_eq_sum_conj_mul]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.conj_re, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- `realFrobInner` is symmetric. -/
theorem realFrobInner_comm (A B : Matrix m n ℂ) :
    realFrobInner A B = realFrobInner B A := by
  rw [realFrobInner_def, realFrobInner_def, ← inner_conj_symm B A, Complex.conj_re]

/-- `realFrobInner A A` equals the squared Frobenius norm `‖A‖ ^ 2`. -/
@[simp]
theorem realFrobInner_self (A : Matrix m n ℂ) :
    realFrobInner A A = ‖A‖ ^ 2 := by
  rw [realFrobInner_def, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- `realFrobInner` is nonnegative on identical arguments. -/
theorem realFrobInner_self_nonneg (A : Matrix m n ℂ) : 0 ≤ realFrobInner A A := by
  rw [realFrobInner_self]; positivity

@[simp]
theorem realFrobInner_zero_left (B : Matrix m n ℂ) : realFrobInner 0 B = 0 := by
  rw [realFrobInner_def, inner_zero_left, Complex.zero_re]

@[simp]
theorem realFrobInner_zero_right (A : Matrix m n ℂ) : realFrobInner A 0 = 0 := by
  rw [realFrobInner_def, inner_zero_right, Complex.zero_re]

@[simp]
theorem realFrobInner_neg_left (A B : Matrix m n ℂ) :
    realFrobInner (-A) B = -realFrobInner A B := by
  rw [realFrobInner_def, realFrobInner_def, inner_neg_left, Complex.neg_re]

@[simp]
theorem realFrobInner_neg_right (A B : Matrix m n ℂ) :
    realFrobInner A (-B) = -realFrobInner A B := by
  rw [realFrobInner_def, realFrobInner_def, inner_neg_right, Complex.neg_re]

theorem realFrobInner_add_left (A₁ A₂ B : Matrix m n ℂ) :
    realFrobInner (A₁ + A₂) B = realFrobInner A₁ B + realFrobInner A₂ B := by
  simp only [realFrobInner_def, inner_add_left, Complex.add_re]

theorem realFrobInner_add_right (A B₁ B₂ : Matrix m n ℂ) :
    realFrobInner A (B₁ + B₂) = realFrobInner A B₁ + realFrobInner A B₂ := by
  simp only [realFrobInner_def, inner_add_right, Complex.add_re]

theorem realFrobInner_sub_left (A₁ A₂ B : Matrix m n ℂ) :
    realFrobInner (A₁ - A₂) B = realFrobInner A₁ B - realFrobInner A₂ B := by
  simp only [realFrobInner_def, inner_sub_left, Complex.sub_re]

theorem realFrobInner_sub_right (A B₁ B₂ : Matrix m n ℂ) :
    realFrobInner A (B₁ - B₂) = realFrobInner A B₁ - realFrobInner A B₂ := by
  simp only [realFrobInner_def, inner_sub_right, Complex.sub_re]

@[simp]
theorem realFrobInner_smul_real_left (c : ℝ) (A B : Matrix m n ℂ) :
    realFrobInner (c • A) B = c * realFrobInner A B := by
  rw [← Complex.coe_smul]
  simp only [realFrobInner_def, Matrix.frobenius_inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul]

@[simp]
theorem realFrobInner_smul_real_right (c : ℝ) (A B : Matrix m n ℂ) :
    realFrobInner A (c • B) = c * realFrobInner A B := by
  rw [realFrobInner_comm, realFrobInner_smul_real_left, realFrobInner_comm]

theorem realFrobInner_ofReal_smul_left (c : ℝ) (A B : Matrix m n ℂ) :
    realFrobInner ((c : ℂ) • A) B = c * realFrobInner A B := by
  rw [Complex.coe_smul, realFrobInner_smul_real_left]

theorem realFrobInner_ofReal_smul_right (c : ℝ) (A B : Matrix m n ℂ) :
    realFrobInner A ((c : ℂ) • B) = c * realFrobInner A B := by
  rw [Complex.coe_smul, realFrobInner_smul_real_right]

theorem realFrobInner_conjTranspose (A B : Matrix m n ℂ) :
    realFrobInner Aᴴ Bᴴ = realFrobInner A B := by
  rw [realFrobInner_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    realFrobInner_eq_re_trace_mul_conjTranspose]

theorem frobenius_norm_sq_sub (A B : Matrix m n ℂ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * realFrobInner A B + ‖B‖ ^ 2 := by
  rw [← realFrobInner_self, realFrobInner_sub_left, realFrobInner_sub_right,
    realFrobInner_sub_right, realFrobInner_self, realFrobInner_self, realFrobInner_comm B A]
  ring

/-- Moving a matrix to the opposite side via conjugate transpose under `realFrobInner`. -/
theorem realFrobInner_mul_left {p : Type*} [Fintype p]
    (C : Matrix m p ℂ) (A : Matrix p n ℂ) (B : Matrix m n ℂ) :
    realFrobInner (C * A) B = realFrobInner A (Cᴴ * B) := by
  rw [realFrobInner_eq_re_trace_conjTranspose_mul, realFrobInner_eq_re_trace_conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Moving a right matrix factor via conjugate transpose under `realFrobInner`. -/
theorem realFrobInner_mul_right {p : Type*} [Fintype p]
    (A : Matrix m p ℂ) (C : Matrix p n ℂ) (B : Matrix m n ℂ) :
    realFrobInner (A * C) B = realFrobInner A (B * Cᴴ) := by
  rw [realFrobInner_eq_re_trace_mul_conjTranspose, realFrobInner_eq_re_trace_mul_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end RealFrob

/-! ### Skew-Hermitian projection and unitary-invariance of Frobenius norm -/

section SkewPart

variable {n : Type*}

/-- Skew-Hermitian part `skew(A) = (1 / 2) (A - Aᴴ)` of a square complex matrix `A`. -/
def skewPart (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (A - Aᴴ)

/-- Definitional formula for `skewPart`. -/
theorem skewPart_def (A : Matrix n n ℂ) :
    skewPart A = (1 / 2 : ℂ) • (A - Aᴴ) := by rfl

@[simp]
theorem skewPart_apply (A : Matrix n n ℂ) (i j : n) :
    skewPart A i j = (1 / 2 : ℂ) * (A i j - star (A j i)) := by
  rw [skewPart_def]; rfl

@[simp]
theorem skewPart_conjTranspose (A : Matrix n n ℂ) :
    (skewPart A)ᴴ = -skewPart A := by
  rw [skewPart_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, ← smul_neg, neg_sub]
  congr 1
  simp

@[simp]
theorem skewPart_zero : skewPart (0 : Matrix n n ℂ) = 0 := by
  rw [skewPart_def, Matrix.conjTranspose_zero, sub_zero, smul_zero]

@[simp]
theorem skewPart_neg (A : Matrix n n ℂ) : skewPart (-A) = -skewPart A := by
  rw [skewPart_def, skewPart_def, Matrix.conjTranspose_neg, ← smul_neg]
  congr 1
  ext i j
  simp
  ring

theorem skewPart_add (A B : Matrix n n ℂ) : skewPart (A + B) = skewPart A + skewPart B := by
  rw [skewPart_def, skewPart_def, skewPart_def, Matrix.conjTranspose_add, ← smul_add]
  congr 1; abel

theorem skewPart_sub (A B : Matrix n n ℂ) : skewPart (A - B) = skewPart A - skewPart B := by
  rw [sub_eq_add_neg, skewPart_add, skewPart_neg, ← sub_eq_add_neg]

theorem skewPart_smul_real (c : ℝ) (A : Matrix n n ℂ) :
    skewPart ((c : ℂ) • A) = (c : ℂ) • skewPart A := by
  rw [skewPart_def, skewPart_def, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, ← smul_sub, smul_comm]

theorem skewPart_eq_zero_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    skewPart A = 0 := by
  rw [skewPart_def, hA.eq, sub_self, smul_zero]

theorem skewPart_eq_zero_iff_isHermitian (A : Matrix n n ℂ) :
    skewPart A = 0 ↔ A.IsHermitian := by
  constructor
  · intro h
    rw [skewPart_def] at h
    have hsub : A - Aᴴ = 0 := by
      have := congrArg ((2 : ℂ) • ·) h
      simpa [smul_smul] using this
    exact (sub_eq_zero.1 hsub).symm
  · exact skewPart_eq_zero_of_isHermitian

/-- Any Hermitian matrix is orthogonal to any skew-Hermitian matrix under `realFrobInner`. -/
theorem realFrobInner_hermitian_skewHermitian [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : Bᴴ = -B) : realFrobInner A B = 0 := by
  have h1 : realFrobInner A B = realFrobInner Aᴴ Bᴴ := (realFrobInner_conjTranspose A B).symm
  rw [hA.eq, hB, realFrobInner_neg_right] at h1
  linarith

/-- For any square complex matrix `A`, `realFrobInner A (skewPart A) = ‖skewPart A‖ ^ 2`. -/
theorem realFrobInner_self_skewPart [Fintype n] (A : Matrix n n ℂ) :
    realFrobInner A (skewPart A) = ‖skewPart A‖ ^ 2 := by
  let H : Matrix n n ℂ := (1 / 2 : ℂ) • (A + Aᴴ)
  have hH : H.IsHermitian := by
    change Hᴴ = H
    simp [H, Matrix.conjTranspose_smul, add_comm]
  have hsplit : A = H + skewPart A := by
    ext i j
    simp [H, skewPart_apply]
    ring
  nth_rw 1 [hsplit]
  rw [realFrobInner_add_left,
    realFrobInner_hermitian_skewHermitian hH (skewPart_conjTranspose A), zero_add,
    realFrobInner_self]

/-- Left unitary multiplication preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_unitary_mul [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← realFrobInner_self, ← realFrobInner_self, realFrobInner_mul_left, ← Matrix.mul_assoc]
  have hU' : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  rw [hU', Matrix.one_mul]

/-- Right unitary multiplication preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_mul_unitary [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖A * U‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [← realFrobInner_self, ← realFrobInner_self, realFrobInner_mul_right, Matrix.mul_assoc]
  have hU' : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  rw [hU', Matrix.mul_one]

/-- Conjugation by a unitary matrix preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_conj_unitary_left [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖U * A * Uᴴ‖ ^ 2 = ‖A‖ ^ 2 := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  rw [frobenius_norm_sq_mul_unitary hU', frobenius_norm_sq_unitary_mul hU]

end SkewPart

/-! ### Mixed unitary quantum channels, objectives, and gradients -/

section ChannelsAndObjectives

/-- Mixed-unitary quantum channel `Φ(ρ) = ∑ k, p_k U_k ρ U_k^*`. -/
def mixedUnitaryChannel {n r : ℕ} (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ k, (p k : ℂ) • (U k * ρ * (U k)ᴴ)

theorem mixedUnitaryChannel_def {n r : ℕ} (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    mixedUnitaryChannel p U ρ = ∑ k, (p k : ℂ) • (U k * ρ * (U k)ᴴ) := by rfl

@[simp]
theorem mixedUnitaryChannel_apply {n r : ℕ} (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    mixedUnitaryChannel p U ρ i j = ∑ k, (p k : ℂ) * (U k * ρ * (U k)ᴴ) i j := by
  rw [mixedUnitaryChannel_def, Matrix.sum_apply]
  rfl

/-- Mixed-unitary channel parameterized directly by the standard probability simplex
`Convexity.StdSimplex ℝ (Fin r)` and the unitary group `Matrix.unitaryGroup (Fin n) ℂ`. -/
def mixedUnitaryChannelSimplex {n r : ℕ} (p : Convexity.StdSimplex ℝ (Fin r))
    (U : Fin r → Matrix.unitaryGroup (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  mixedUnitaryChannel (fun k ↦ p.weights k) (fun k ↦ (U k : Matrix (Fin n) (Fin n) ℂ)) ρ

theorem mixedUnitaryChannelSimplex_def {n r : ℕ} (p : Convexity.StdSimplex ℝ (Fin r))
    (U : Fin r → Matrix.unitaryGroup (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    mixedUnitaryChannelSimplex p U ρ =
      mixedUnitaryChannel (fun k ↦ p.weights k) (fun k ↦ (U k : Matrix (Fin n) (Fin n) ℂ)) ρ := by
  rfl

/-- Partial channel remainder `\mathcal{A}_k = ∑_{j ≠ k} p_j U_j ρ U_j^*` omitting index `k`. -/
def channelRemainder {n r : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j ∈ Finset.univ.erase k, (p j : ℂ) • (U j * ρ * (U j)ᴴ)

theorem channelRemainder_def {n r : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    channelRemainder ρ p U k =
      ∑ j ∈ Finset.univ.erase k, (p j : ℂ) • (U j * ρ * (U j)ᴴ) := by rfl

/-- Splitting `mixedUnitaryChannel p U ρ` into the `k`-th term and `channelRemainder ρ p U k`. -/
theorem channelRemainder_add_term {n r : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    channelRemainder ρ p U k + (p k : ℂ) • (U k * ρ * (U k)ᴴ) =
      mixedUnitaryChannel p U ρ := by
  rw [channelRemainder_def, mixedUnitaryChannel_def, add_comm]
  exact Finset.add_sum_erase Finset.univ (fun j ↦ (p j : ℂ) • (U j * ρ * (U j)ᴴ))
    (Finset.mem_univ k)

/-- If `ρ` is Hermitian, `channelRemainder ρ p U k` is Hermitian. -/
theorem channelRemainder_isHermitian {n r : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    (channelRemainder ρ p U k).IsHermitian := by
  change (channelRemainder ρ p U k)ᴴ = channelRemainder ρ p U k
  rw [channelRemainder_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hρ.eq, Matrix.mul_assoc]

/-- If `ρ` is Hermitian, `mixedUnitaryChannel p U ρ` is Hermitian. -/
theorem mixedUnitaryChannel_isHermitian {n r : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    (mixedUnitaryChannel p U ρ).IsHermitian := by
  change (mixedUnitaryChannel p U ρ)ᴴ = mixedUnitaryChannel p U ρ
  rw [mixedUnitaryChannel_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hρ.eq, Matrix.mul_assoc]

/-- Single-pair Frobenius objective `f(p, U) = (1 / 2) ‖σ - ∑ k, p_k U_k ρ U_k^*‖_F^2`. -/
def channelObj {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (1 / 2 : ℝ) * ‖σ - mixedUnitaryChannel p U ρ‖ ^ 2

theorem channelObj_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    channelObj ρ σ p U = (1 / 2 : ℝ) * ‖σ - mixedUnitaryChannel p U ρ‖ ^ 2 := by rfl

theorem channelObj_nonneg {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) : 0 ≤ channelObj ρ σ p U := by
  rw [channelObj_def]; positivity

/-- Simplex/unitary restriction of the single-pair objective `channelObj`. -/
def channelObjSimplex {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (p : Convexity.StdSimplex ℝ (Fin r)) (U : Fin r → Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  channelObj ρ σ (fun k ↦ p.weights k) (fun k ↦ (U k : Matrix (Fin n) (Fin n) ℂ))

theorem channelObjSimplex_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (p : Convexity.StdSimplex ℝ (Fin r)) (U : Fin r → Matrix.unitaryGroup (Fin n) ℂ) :
    channelObjSimplex ρ σ p U =
      channelObj ρ σ (fun k ↦ p.weights k) (fun k ↦ (U k : Matrix (Fin n) (Fin n) ℂ)) := by
  rfl

/-- Multi-pair Frobenius objective `(1 / 2) ∑ j, ‖σ_j - ∑ k, p_k U_k ρ_j U_k^*‖_F^2`. -/
def multiChannelObj {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, ‖σs j - mixedUnitaryChannel p U (ρs j)‖ ^ 2

theorem multiChannelObj_def {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    multiChannelObj ρs σs p U =
      (1 / 2 : ℝ) * ∑ j, ‖σs j - mixedUnitaryChannel p U (ρs j)‖ ^ 2 := by rfl

/-- Unitary-reduced objective expression obtained by isolating index `k` and
replacing `‖U_k ρ U_k^*‖_F^2` with `‖ρ‖_F^2`. -/
def unitarySurrogateObj {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : ℝ :=
  (1 / 2 : ℝ) *
    (realFrobInner (σ - channelRemainder ρ p U k) (-((p k : ℂ) • (U k * ρ * (U k)ᴴ))) +
     realFrobInner (-((p k : ℂ) • (U k * ρ * (U k)ᴴ))) (σ - channelRemainder ρ p U k) +
     ‖σ - channelRemainder ρ p U k‖ ^ 2 + p k ^ 2 * ‖ρ‖ ^ 2)

theorem unitarySurrogateObj_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    unitarySurrogateObj ρ σ p U k = (1 / 2 : ℝ) *
      (realFrobInner (σ - channelRemainder ρ p U k) (-((p k : ℂ) • (U k * ρ * (U k)ᴴ))) +
       realFrobInner (-((p k : ℂ) • (U k * ρ * (U k)ᴴ))) (σ - channelRemainder ρ p U k) +
       ‖σ - channelRemainder ρ p U k‖ ^ 2 + p k ^ 2 * ‖ρ‖ ^ 2) := by rfl

/-- Matrix gradient component `2 p_k (𝒜_k - σ) U_k ρ` from `\label{eq:par2}`. -/
def paperGradU {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : Matrix (Fin n) (Fin n) ℂ :=
  (2 : ℂ) • ((p k : ℂ) • ((channelRemainder ρ p U k - σ) * U k * ρ))

theorem paperGradU_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    paperGradU ρ σ p U k =
      (2 : ℂ) • ((p k : ℂ) • ((channelRemainder ρ p U k - σ) * U k * ρ)) := by rfl

@[simp]
theorem paperGradU_apply {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) (i j : Fin n) :
    paperGradU ρ σ p U k i j =
      2 * (p k : ℂ) * ((channelRemainder ρ p U k - σ) * U k * ρ) i j := by
  rw [paperGradU_def]; simp [smul_eq_mul, mul_assoc]

/-- Real part `2 Re(p_k (𝒜_k - σ) U_k ρ)` of `paperGradU`. -/
def paperGradUReal {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (paperGradU ρ σ p U k i j).re

theorem paperGradUReal_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    paperGradUReal ρ σ p U k = Matrix.of fun i j ↦ (paperGradU ρ σ p U k i j).re := by rfl

@[simp]
theorem paperGradUReal_apply {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) (i j : Fin n) :
    paperGradUReal ρ σ p U k i j = (paperGradU ρ σ p U k i j).re := by rfl

/-- Imaginary part `2 Im(p_k (𝒜_k - σ) U_k ρ)` of `paperGradU`. -/
def paperGradUImag {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (paperGradU ρ σ p U k i j).im

theorem paperGradUImag_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    paperGradUImag ρ σ p U k = Matrix.of fun i j ↦ (paperGradU ρ σ p U k i j).im := by rfl

@[simp]
theorem paperGradUImag_apply {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) (i j : Fin n) :
    paperGradUImag ρ σ p U k i j = (paperGradU ρ σ p U k i j).im := by rfl

/-- Scalar gradient component `Re ⟨𝒜_k - σ, U_k ρ U_k^*⟩ + p_k ‖ρ‖_F^2` from `\label{eq:par2}`. -/
def paperGradP {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : ℝ :=
  realFrobInner (channelRemainder ρ p U k - σ) (U k * ρ * (U k)ᴴ) + p k * ‖ρ‖ ^ 2

theorem paperGradP_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    paperGradP ρ σ p U k =
      realFrobInner (channelRemainder ρ p U k - σ) (U k * ρ * (U k)ᴴ) + p k * ‖ρ‖ ^ 2 := by
  rfl

end ChannelsAndObjectives

/-! ### Projected gradient flow vector field and solution predicate -/

section FlowField

/-- Unitary manifold component `-U_k skew(U_k^* ∂f/∂U_k)` of `\label{eq:dyflow}`. -/
def flowFieldU {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : Matrix (Fin n) (Fin n) ℂ :=
  -U k * skewPart ((U k)ᴴ * paperGradU ρ σ p U k)

theorem flowFieldU_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    flowFieldU ρ σ p U k = -U k * skewPart ((U k)ᴴ * paperGradU ρ σ p U k) := by rfl

/-- Simplex hyperplane component `-∂f/∂p_k + (1 / r) ∑ ℓ, ∂f/∂p_ℓ` of `\label{eq:dyflow}`. -/
def flowFieldP {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : ℝ :=
  -paperGradP ρ σ p U k + (r : ℝ)⁻¹ * ∑ ℓ, paperGradP ρ σ p U ℓ

theorem flowFieldP_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    flowFieldP ρ σ p U k =
      -paperGradP ρ σ p U k + (r : ℝ)⁻¹ * ∑ ℓ, paperGradP ρ σ p U ℓ := by rfl

/-- The sum of `flowFieldP` across all components vanishes identically
(`r ≥ 1`). -/
theorem sum_flowFieldP_eq_zero {n r : ℕ} (hr : 0 < r) (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    ∑ k : Fin r, flowFieldP ρ σ p U k = 0 := by
  simp only [flowFieldP_def, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul, neg_add_cancel]

/-- Combined projected gradient vector field `(flowFieldP, flowFieldU)` on
`(Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)`. -/
def flowField {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) :=
  (flowFieldP ρ σ x.1 x.2, flowFieldU ρ σ x.1 x.2)

theorem flowField_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    flowField ρ σ x = (flowFieldP ρ σ x.1 x.2, flowFieldU ρ σ x.1 x.2) := by rfl

@[simp]
theorem flowField_fst {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    (flowField ρ σ x).1 = flowFieldP ρ σ x.1 x.2 := by rfl

@[simp]
theorem flowField_snd {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    (flowField ρ σ x).2 = flowFieldU ρ σ x.1 x.2 := by rfl

/-- Predicate expressing that `γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)`
is a continuous-time solution of `\label{eq:dyflow}` on the time set `S : Set ℝ`. -/
def IsDescentFlowSolution {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ)
    (γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt γ (flowField ρ σ (γ t)) S t

theorem isDescentFlowSolution_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ)
    (γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    IsDescentFlowSolution ρ σ S γ =
      ∀ t ∈ S, HasDerivWithinAt γ (flowField ρ σ (γ t)) S t := by rfl

/-- Componentwise characterization of `IsDescentFlowSolution`. -/
theorem isDescentFlowSolution_iff_components {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (S : Set ℝ) (γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    IsDescentFlowSolution ρ σ S γ ↔
      ∀ t ∈ S, (∀ k : Fin r,
          HasDerivWithinAt (fun s ↦ (γ s).1 k) (flowFieldP ρ σ (γ t).1 (γ t).2 k) S t) ∧
        (∀ k : Fin r,
          HasDerivWithinAt (fun s ↦ (γ s).2 k) (flowFieldU ρ σ (γ t).1 (γ t).2 k) S t) := by
  rw [isDescentFlowSolution_def]
  refine forall₂_congr fun t _ ↦ ?_
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · exact (hasDerivWithinAt_pi.1 h.fst) k
    · exact (hasDerivWithinAt_pi.1 h.snd) k
  · rintro ⟨hp, hU⟩
    exact (hasDerivWithinAt_pi.2 hp).prodMk (hasDerivWithinAt_pi.2 hU)

/-- Equilibrium points of the projected gradient vector field `\label{eq:dyflow}`. -/
def IsEquilibrium {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  flowField ρ σ x = 0

theorem isEquilibrium_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    IsEquilibrium ρ σ x = (flowField ρ σ x = 0) := by rfl

theorem isEquilibrium_iff {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    {x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)} :
    IsEquilibrium ρ σ x ↔
      (∀ k : Fin r, flowFieldP ρ σ x.1 x.2 k = 0) ∧
      (∀ k : Fin r, flowFieldU ρ σ x.1 x.2 k = 0) := by
  rw [isEquilibrium_def, flowField_def, Prod.ext_iff]
  simp [funext_iff]

end FlowField

end Papers.arxiv_2506_21830
