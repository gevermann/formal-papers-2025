module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, "Stark
   Energy Shifts due to Quantum Gravity in RGUP Algebra", arXiv:2505.12985 (v1),
   https://arxiv.org/abs/2505.12985. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis

/-!
# KMM and Stetsko–Tkachuk Algebras and Minimal-Length Bounds

This module formalizes Section 2.1 (`\label{back}`, lines 80–117) of
`GS_St.tex` (`arXiv:2505.12985v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Standard Heisenberg and KMM $D$-Dimensional Algebra (`GS_St.tex:83-85`)**: canonical
   realizations `stdPosOp`, `stdMomOp`, `stdMomSq` in `WeylAlgebra ℂ (Fin D)`, exact KMM
   deformed operators `kmmPosOp` and `kmmMomOp`, and proofs of all three exact $D$-dimensional
   KMM commutation relations (`\label{d1}` and `[x^i, x^j]`, `[p^i, p^j]`).
2. **Stetsko–Tkachuk First-Order Operators and Eq. (105) Erratum (`GS_St.tex:97-116`)**:
   first-order deformed operators `stPosOp` and `stMomOp`, exact commutators with factored
   quadratic remainders, exact specialization at `α₂ = 2 * α₁` with the repaired `[x^i, p^j]`
   relation, and a polynomial-representation disproof (`not_eq_stPosOp_stMomOp_comm_paper_105`)
   of the swapped coefficients in `GS_St.tex:105` together with a `D = 3` witness.
3. **Schrödinger–Robertson and KMM Minimal Length (`GS_St.tex:89-93`)**: Robertson–Schrödinger
   variance uncertainty (`kmm_robertson_schrodinger_variance`), minimal position
   uncertainty `ħ * Real.sqrt (D * α₁ + α₂) ≤ stdDev (X i) ψ` under isotropic momentum second
   moments, tightness at `stdDev (P i) ψ = (D * α₁ + α₂) ^ (-(1 / 2 : ℝ))` with a concrete
   realization, and a concrete `EuclideanSpace ℂ (Fin 2)` witness showing strict reduction below
   `ħ * Real.sqrt (D * α₁ + α₂)` when isotropy is dropped for `2 ≤ D`.

(The Minkowski RGUP algebra and dispersion asymptotics from `GS_St.tex:119-172` reside in the
companion `MinkowskiRGUP` module.)
-/

public section

namespace Papers.arxiv_2505_12985

noncomputable section

section RingCommutators

private lemma ring_lie_self {A : Type*} [Ring A] (a : A) : ⁅a, a⁆ = 0 := by
  rw [Ring.lie_def, sub_self]

private lemma ring_lie_skew {A : Type*} [Ring A] (a b : A) : ⁅a, b⁆ = -⁅b, a⁆ := by
  rw [Ring.lie_def, Ring.lie_def, neg_sub]

private lemma ring_lie_add_left {A : Type*} [Ring A] (a b c : A) :
    ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private lemma ring_lie_add_right {A : Type*} [Ring A] (a b c : A) :
    ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private lemma ring_lie_smul_left {A : Type*} [Ring A] [Algebra ℂ A] (r : ℂ) (a b : A) :
    ⁅r • a, b⁆ = r • ⁅a, b⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma ring_lie_smul_right {A : Type*} [Ring A] [Algebra ℂ A] (r : ℂ) (a b : A) :
    ⁅a, r • b⁆ = r • ⁅a, b⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma ring_lie_mul_right {A : Type*} [Ring A] (a b c : A) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel]

private lemma ring_lie_mul_left {A : Type*} [Ring A] (a b c : A) :
    ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

private lemma ring_lie_sum_right {A ι : Type*} [Ring A] (s : Finset ι) (a : A) (f : ι → A) :
    ⁅a, ∑ k ∈ s, f k⁆ = ∑ k ∈ s, ⁅a, f k⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

private lemma ring_lie_sum_left {A ι : Type*} [Ring A] (s : Finset ι) (f : ι → A) (a : A) :
    ⁅∑ k ∈ s, f k, a⁆ = ∑ k ∈ s, ⁅f k, a⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

end RingCommutators

section HeisenbergOperators

variable {D : ℕ}

/-- Standard $D$-dimensional quantum position operator $x_0^i$ in `WeylAlgebra ℂ (Fin D)`. -/
def stdPosOp (i : Fin D) : WeylAlgebra ℂ (Fin D) := WeylAlgebra.X ℂ i

/-- Definitional formula for `stdPosOp`. -/
theorem stdPosOp_def :
    (stdPosOp : Fin D → WeylAlgebra ℂ (Fin D)) = fun i ↦ WeylAlgebra.X ℂ i := by
  funext i; rw [stdPosOp]

/-- Evaluation formula for `stdPosOp`. -/
@[simp]
theorem stdPosOp_apply (i : Fin D) :
    (stdPosOp i : WeylAlgebra ℂ (Fin D)) = WeylAlgebra.X ℂ i := by
  rw [stdPosOp]

/-- Standard $D$-dimensional momentum operator $p_0^i = -i\hbar\partial_i$. -/
def stdMomOp (ħ : ℂ) (i : Fin D) : WeylAlgebra ℂ (Fin D) :=
  (-Complex.I * ħ) • WeylAlgebra.D ℂ i

/-- Definitional formula for `stdMomOp`. -/
theorem stdMomOp_def (ħ : ℂ) :
    (stdMomOp ħ : Fin D → WeylAlgebra ℂ (Fin D)) =
      fun i ↦ (-Complex.I * ħ) • WeylAlgebra.D ℂ i := by
  funext i; rw [stdMomOp]

/-- Evaluation formula for `stdMomOp`. -/
@[simp]
theorem stdMomOp_apply (ħ : ℂ) (i : Fin D) :
    (stdMomOp ħ i : WeylAlgebra ℂ (Fin D)) = (-Complex.I * ħ) • WeylAlgebra.D ℂ i := by
  rw [stdMomOp]

/-- Standard $D$-dimensional squared momentum operator $p_0^2 = \sum_k (p_0^k)^2$. -/
def stdMomSq (ħ : ℂ) : WeylAlgebra ℂ (Fin D) := ∑ k : Fin D, stdMomOp ħ k ^ 2

/-- Definitional formula for `stdMomSq`. -/
theorem stdMomSq_def (ħ : ℂ) :
    (stdMomSq ħ : WeylAlgebra ℂ (Fin D)) = ∑ k : Fin D, stdMomOp ħ k ^ 2 := by
  rw [stdMomSq]

/-- Standard position operators pairwise commute in `WeylAlgebra ℂ (Fin D)`. -/
theorem stdPosOp_comm (i j : Fin D) :
    ⁅(stdPosOp i : WeylAlgebra ℂ (Fin D)), stdPosOp j⁆ = 0 := by
  rw [Ring.lie_def, stdPosOp_apply, stdPosOp_apply, WeylAlgebra.X_mul_X, sub_self]

/-- Standard position operators pairwise commute as a product identity. -/
theorem stdPosOp_mul_comm (i j : Fin D) :
    (stdPosOp i : WeylAlgebra ℂ (Fin D)) * stdPosOp j = stdPosOp j * stdPosOp i := by
  have h := stdPosOp_comm i j; rwa [Ring.lie_def, sub_eq_zero] at h

/-- Standard momentum operators pairwise commute in `WeylAlgebra ℂ (Fin D)`. -/
theorem stdMomOp_comm (ħ : ℂ) (i j : Fin D) :
    ⁅(stdMomOp ħ i : WeylAlgebra ℂ (Fin D)), stdMomOp ħ j⁆ = 0 := by
  rw [Ring.lie_def, stdMomOp_apply, stdMomOp_apply, smul_mul_smul_comm, smul_mul_smul_comm,
    WeylAlgebra.D_mul_D j i, sub_self]

/-- Standard momentum operators pairwise commute as a product identity. -/
theorem stdMomOp_mul_comm (ħ : ℂ) (i j : Fin D) :
    (stdMomOp ħ i : WeylAlgebra ℂ (Fin D)) * stdMomOp ħ j = stdMomOp ħ j * stdMomOp ħ i := by
  have h := stdMomOp_comm ħ i j; rwa [Ring.lie_def, sub_eq_zero] at h

/-- Standard momentum components commute with `stdMomSq ħ`. -/
theorem stdMomOp_stdMomSq_comm (ħ : ℂ) (i : Fin D) :
    ⁅(stdMomOp ħ i : WeylAlgebra ℂ (Fin D)), (stdMomSq ħ : WeylAlgebra ℂ (Fin D))⁆ = 0 := by
  rw [stdMomSq_def, ring_lie_sum_right]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [sq, ring_lie_mul_right, stdMomOp_comm ħ i k, zero_mul, mul_zero, add_zero]

/-- Product commutativity of `stdMomOp ħ i` and `stdMomSq ħ`. -/
theorem stdMomOp_mul_stdMomSq (ħ : ℂ) (i : Fin D) :
    (stdMomOp ħ i : WeylAlgebra ℂ (Fin D)) * stdMomSq ħ = stdMomSq ħ * stdMomOp ħ i := by
  have h := stdMomOp_stdMomSq_comm ħ i; rwa [Ring.lie_def, sub_eq_zero] at h

/-- Canonical Heisenberg commutation relation $[x_0^i, p_0^j] = i\hbar \delta^{ij}$. -/
theorem stdPosOp_stdMomOp_comm (ħ : ℂ) (i j : Fin D) :
    ⁅(stdPosOp i : WeylAlgebra ℂ (Fin D)), stdMomOp ħ j⁆ =
      if i = j then (Complex.I * ħ) • (1 : WeylAlgebra ℂ (Fin D)) else 0 := by
  rw [Ring.lie_def, stdPosOp_apply, stdMomOp_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      show WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i - WeylAlgebra.D ℂ i * WeylAlgebra.X ℂ i =
        -(1 : WeylAlgebra ℂ (Fin D)) by rw [WeylAlgebra.D_mul_X_self]; abel, smul_neg,
      ← neg_smul]
    congr 1; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      WeylAlgebra.D_mul_X_of_ne (k := ℂ) hij.symm, sub_self, smul_zero]

/-- Reordering identity `stdPosOp i * stdMomOp ħ j`. -/
theorem stdPosOp_mul_stdMomOp (ħ : ℂ) (i j : Fin D) :
    (stdPosOp i : WeylAlgebra ℂ (Fin D)) * stdMomOp ħ j =
      stdMomOp ħ j * stdPosOp i +
        if i = j then (Complex.I * ħ) • (1 : WeylAlgebra ℂ (Fin D)) else 0 := by
  have h := stdPosOp_stdMomOp_comm ħ i j
  rwa [Ring.lie_def, sub_eq_iff_eq_add, add_comm] at h

/-- Commutator of standard position with squared momentum: $[x_0^i, p_0^2] = 2i\hbar p_0^i$. -/
theorem stdPosOp_stdMomSq_comm (ħ : ℂ) (i : Fin D) :
    ⁅(stdPosOp i : WeylAlgebra ℂ (Fin D)), (stdMomSq ħ : WeylAlgebra ℂ (Fin D))⁆ =
      (2 * Complex.I * ħ) • stdMomOp ħ i := by
  rw [stdMomSq_def, ring_lie_sum_right]
  have hterm (k : Fin D) :
      ⁅(stdPosOp i : WeylAlgebra ℂ (Fin D)), stdMomOp ħ k ^ 2⁆ =
        if k = i then (2 * Complex.I * ħ) • stdMomOp ħ i else 0 := by
    rw [sq, ring_lie_mul_right, stdPosOp_stdMomOp_comm]
    rcases eq_or_ne k i with rfl | hki
    · simp only [ite_true, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]; module
    · simp [hki, hki.symm]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Product reordering identity for `stdPosOp i * stdMomSq ħ`. -/
theorem stdPosOp_mul_stdMomSq (ħ : ℂ) (i : Fin D) :
    (stdPosOp i : WeylAlgebra ℂ (Fin D)) * stdMomSq ħ =
      stdMomSq ħ * stdPosOp i + (2 * Complex.I * ħ) • stdMomOp ħ i := by
  have h := stdPosOp_stdMomSq_comm ħ i
  rwa [Ring.lie_def, sub_eq_iff_eq_add, add_comm] at h

/-- Product reordering identity for `stdMomSq ħ * stdPosOp i`. -/
theorem stdMomSq_mul_stdPosOp (ħ : ℂ) (i : Fin D) :
    (stdMomSq ħ : WeylAlgebra ℂ (Fin D)) * stdPosOp i =
      stdPosOp i * stdMomSq ħ - (2 * Complex.I * ħ) • stdMomOp ħ i := by
  rw [stdPosOp_mul_stdMomSq]; abel

end HeisenbergOperators

section KMMAlgebra

variable {D : ℕ}

private def stdVirialSum (ħ : ℂ) : WeylAlgebra ℂ (Fin D) :=
  ∑ k : Fin D, stdMomOp ħ k * stdPosOp k

private lemma stdVirialSum_comm_stdMomOp (ħ : ℂ) (j : Fin D) :
    ⁅(stdVirialSum (D := D) ħ : WeylAlgebra ℂ (Fin D)), stdMomOp ħ j⁆ =
      (Complex.I * ħ) • stdMomOp ħ j := by
  rw [stdVirialSum, ring_lie_sum_left]
  have hterm (k : Fin D) :
      ⁅stdMomOp ħ k * stdPosOp k, stdMomOp ħ j⁆ =
        if k = j then (Complex.I * ħ) • stdMomOp ħ j else 0 := by
    rw [ring_lie_mul_left, stdMomOp_comm ħ k j, zero_mul, add_zero, stdPosOp_stdMomOp_comm]
    rcases eq_or_ne k j with rfl | hkj
    · simp only [ite_true, mul_smul_comm, mul_one]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj), mul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma stdVirialSum_comm_stdPosOp (ħ : ℂ) (j : Fin D) :
    ⁅(stdVirialSum (D := D) ħ : WeylAlgebra ℂ (Fin D)), stdPosOp j⁆ =
      -(Complex.I * ħ) • stdPosOp j := by
  rw [stdVirialSum, ring_lie_sum_left]
  have hterm (k : Fin D) :
      ⁅stdMomOp ħ k * stdPosOp k, stdPosOp j⁆ =
        if k = j then -(Complex.I * ħ) • stdPosOp j else 0 := by
    rw [ring_lie_mul_left, stdPosOp_comm k j, mul_zero, zero_add, ring_lie_skew,
      stdPosOp_stdMomOp_comm]
    rcases eq_or_ne k j with rfl | hkj
    · simp only [ite_true, neg_smul, smul_mul_assoc, neg_mul, one_mul]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkj), neg_zero, zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma stdVirialSum_comm_stdMomSq (ħ : ℂ) :
    ⁅(stdVirialSum (D := D) ħ : WeylAlgebra ℂ (Fin D)),
        (stdMomSq ħ : WeylAlgebra ℂ (Fin D))⁆ =
      (2 * Complex.I * ħ) • stdMomSq ħ := by
  rw [stdMomSq_def, ring_lie_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sq, ring_lie_mul_right, stdVirialSum_comm_stdMomOp, smul_mul_assoc, mul_smul_comm, ← sq]
  module

/-- Exact $D$-dimensional KMM deformed position operator (`GS_St.tex:83-85`):
$x^i = x_0^i + \alpha_1 p_0^2 x_0^i + \alpha_2 p_0^i \sum_k p_0^k x_0^k$. -/
def kmmPosOp (ħ α₁ α₂ : ℂ) (i : Fin D) : WeylAlgebra ℂ (Fin D) :=
  stdPosOp i + α₁ • (stdMomSq ħ * stdPosOp i) +
    α₂ • (stdMomOp ħ i * ∑ k : Fin D, stdMomOp ħ k * stdPosOp k)

/-- Definitional formula for `kmmPosOp`. -/
theorem kmmPosOp_def (ħ α₁ α₂ : ℂ) :
    (kmmPosOp ħ α₁ α₂ : Fin D → WeylAlgebra ℂ (Fin D)) =
      fun i ↦ stdPosOp i + α₁ • (stdMomSq ħ * stdPosOp i) +
        α₂ • (stdMomOp ħ i * ∑ k : Fin D, stdMomOp ħ k * stdPosOp k) := by
  funext i; rw [kmmPosOp]

/-- Evaluation formula for `kmmPosOp`. -/
@[simp]
theorem kmmPosOp_apply (ħ α₁ α₂ : ℂ) (i : Fin D) :
    (kmmPosOp ħ α₁ α₂ i : WeylAlgebra ℂ (Fin D)) =
      stdPosOp i + α₁ • (stdMomSq ħ * stdPosOp i) +
        α₂ • (stdMomOp ħ i * ∑ k : Fin D, stdMomOp ħ k * stdPosOp k) := by
  rw [kmmPosOp]

/-- Exact $D$-dimensional KMM momentum operator (`GS_St.tex:83-85`): $p^i = p_0^i$. -/
def kmmMomOp (ħ : ℂ) (i : Fin D) : WeylAlgebra ℂ (Fin D) := stdMomOp ħ i

/-- Definitional formula for `kmmMomOp`. -/
theorem kmmMomOp_def (ħ : ℂ) :
    (kmmMomOp ħ : Fin D → WeylAlgebra ℂ (Fin D)) = fun i ↦ stdMomOp ħ i := by
  funext i; rw [kmmMomOp]

/-- Evaluation formula for `kmmMomOp`. -/
@[simp]
theorem kmmMomOp_apply (ħ : ℂ) (i : Fin D) :
    (kmmMomOp ħ i : WeylAlgebra ℂ (Fin D)) = stdMomOp ħ i := by
  rw [kmmMomOp]

/-- Exact KMM momentum operators pairwise commute (`GS_St.tex:85`). -/
theorem kmmMomOp_comm (ħ : ℂ) (i j : Fin D) :
    ⁅(kmmMomOp ħ i : WeylAlgebra ℂ (Fin D)), kmmMomOp ħ j⁆ = 0 := by
  rw [kmmMomOp_apply, kmmMomOp_apply, stdMomOp_comm]

/-- Exact KMM position–momentum commutator (`GS_St.tex:83`, `\label{d1}`):
$[x^i, p^j] = i\hbar ((1 + \alpha_1 p^2)\delta^{ij} + \alpha_2 p^i p^j)$. -/
theorem kmmPosOp_kmmMomOp_comm (ħ α₁ α₂ : ℂ) (i j : Fin D) :
    ⁅(kmmPosOp ħ α₁ α₂ i : WeylAlgebra ℂ (Fin D)), kmmMomOp ħ j⁆ =
      (Complex.I * ħ) •
        ((if i = j then 1 + α₁ • stdMomSq ħ else 0) +
          α₂ • (stdMomOp ħ i * stdMomOp ħ j)) := by
  rw [kmmPosOp_apply, kmmMomOp_apply]
  change ⁅stdPosOp i + α₁ • (stdMomSq ħ * stdPosOp i) +
      α₂ • (stdMomOp ħ i * stdVirialSum ħ), stdMomOp ħ j⁆ = _
  rw [ring_lie_add_left, ring_lie_add_left, ring_lie_smul_left, ring_lie_smul_left,
    ring_lie_mul_left, ring_lie_mul_left, ring_lie_skew (stdMomSq ħ) (stdMomOp ħ j),
    stdMomOp_stdMomSq_comm, neg_zero, zero_mul, add_zero, stdMomOp_comm ħ i j, zero_mul,
    add_zero, stdVirialSum_comm_stdMomOp, stdPosOp_stdMomOp_comm]
  rcases eq_or_ne i j with rfl | hij
  · simp only [ite_true, mul_smul_comm, mul_one]; module
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero, zero_add, mul_smul_comm]
    module

private lemma lie_momSqPos_momSqPos (ħ : ℂ) (i j : Fin D) :
    ⁅(stdMomSq ħ : WeylAlgebra ℂ (Fin D)) * stdPosOp i, stdMomSq ħ * stdPosOp j⁆ =
      (2 * Complex.I * ħ) •
        (stdMomSq ħ * (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i)) := by
  rw [ring_lie_mul_right, ring_lie_mul_left, ring_lie_mul_left, ring_lie_self, zero_mul, add_zero,
    ring_lie_skew (stdMomSq ħ) (stdPosOp j), stdPosOp_stdMomSq_comm, stdPosOp_stdMomSq_comm,
    stdPosOp_comm i j, mul_zero, zero_add]
  simp only [mul_assoc, neg_mul, mul_neg, mul_smul_comm, smul_mul_assoc, mul_sub]
  module

private lemma lie_momSqPos_momVirial_antisym (ħ : ℂ) (i j : Fin D) :
    ⁅(stdMomSq ħ : WeylAlgebra ℂ (Fin D)) * stdPosOp i, stdMomOp ħ j * stdVirialSum ħ⁆ -
      ⁅(stdMomSq ħ : WeylAlgebra ℂ (Fin D)) * stdPosOp j, stdMomOp ħ i * stdVirialSum ħ⁆ =
      (Complex.I * ħ) •
        (stdMomSq ħ * (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i)) := by
  have h1 (a b : Fin D) :
      ⁅(stdMomSq ħ : WeylAlgebra ℂ (Fin D)) * stdPosOp a, stdMomOp ħ b * stdVirialSum ħ⁆ =
        (if a = b then (Complex.I * ħ) • (stdMomSq ħ * stdVirialSum ħ) else 0) -
          (Complex.I * ħ) • (stdMomSq ħ * (stdMomOp ħ b * stdPosOp a)) := by
    rw [ring_lie_mul_left, ring_lie_mul_right, ring_lie_mul_right,
      ring_lie_skew (stdMomSq ħ) (stdMomOp ħ b), stdMomOp_stdMomSq_comm, neg_zero, zero_mul,
      zero_add, ring_lie_skew (stdMomSq ħ) (stdVirialSum ħ), stdVirialSum_comm_stdMomSq,
      stdPosOp_stdMomOp_comm, ring_lie_skew (stdPosOp a) (stdVirialSum ħ),
      stdVirialSum_comm_stdPosOp, neg_smul, neg_neg]
    rcases eq_or_ne a b with rfl | hab
    · simp only [ite_true, mul_add, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, one_mul,
        stdMomOp_mul_stdMomSq ħ a, mul_assoc]
      module
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), zero_mul, zero_add,
        mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, stdMomOp_mul_stdMomSq ħ b, mul_assoc]
      module
  rw [h1 i j, h1 j i]
  rcases eq_or_ne i j with rfl | hij
  · simp [sub_self]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij.symm), zero_sub, mul_sub]
    module

private lemma lie_momVirial_self (ħ : ℂ) (i j : Fin D) :
    ⁅(stdMomOp ħ i * stdVirialSum (D := D) ħ : WeylAlgebra ℂ (Fin D)),
      stdMomOp ħ j * stdVirialSum ħ⁆ = 0 := by
  rw [ring_lie_mul_right, ring_lie_mul_left, ring_lie_mul_left, stdMomOp_comm ħ i j, zero_mul,
    add_zero, stdVirialSum_comm_stdMomOp, ring_lie_skew (stdMomOp ħ i) (stdVirialSum ħ),
    stdVirialSum_comm_stdMomOp, ring_lie_self, mul_zero, zero_add]
  simp only [neg_mul, mul_neg, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    stdMomOp_mul_comm ħ i j]
  module

private lemma lie_pos_momVirial_antisym (ħ : ℂ) (i j : Fin D) :
    ⁅(stdPosOp i : WeylAlgebra ℂ (Fin D)), stdMomOp ħ j * stdVirialSum ħ⁆ -
      ⁅stdPosOp j, stdMomOp ħ i * stdVirialSum ħ⁆ =
      -(Complex.I * ħ) • (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i) := by
  have h1 (a b : Fin D) :
      ⁅(stdPosOp a : WeylAlgebra ℂ (Fin D)), stdMomOp ħ b * stdVirialSum ħ⁆ =
        (if a = b then (Complex.I * ħ) • stdVirialSum ħ else 0) +
          (Complex.I * ħ) • (stdMomOp ħ b * stdPosOp a) := by
    rw [ring_lie_mul_right, stdPosOp_stdMomOp_comm, ring_lie_skew (stdPosOp a) (stdVirialSum ħ),
      stdVirialSum_comm_stdPosOp, neg_smul, neg_neg]
    rcases eq_or_ne a b with rfl | hab
    · simp only [ite_true, smul_mul_assoc, one_mul, mul_smul_comm]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), zero_mul, mul_smul_comm]
  rw [h1 i j, h1 j i]
  rcases eq_or_ne i j with rfl | hij
  · simp [sub_self]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hij.symm), zero_add]
    module

/-- Intermediate exact KMM position commutator in terms of `stdPosOp` and `stdMomOp`. -/
theorem kmmPosOp_comm_std (ħ α₁ α₂ : ℂ) (i j : Fin D) :
    ⁅(kmmPosOp ħ α₁ α₂ i : WeylAlgebra ℂ (Fin D)), kmmPosOp ħ α₁ α₂ j⁆ =
      (Complex.I * ħ) •
        (((2 * α₁ - α₂) • (1 : WeylAlgebra ℂ (Fin D)) +
          ((2 * α₁ + α₂) * α₁) • stdMomSq ħ) *
          (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i)) := by
  rw [kmmPosOp_apply, kmmPosOp_apply]
  change ⁅stdPosOp i + α₁ • (stdMomSq ħ * stdPosOp i) +
      α₂ • (stdMomOp ħ i * stdVirialSum ħ),
      stdPosOp j + α₁ • (stdMomSq ħ * stdPosOp j) +
      α₂ • (stdMomOp ħ j * stdVirialSum ħ)⁆ = _
  have h10 : ⁅stdMomSq ħ * stdPosOp i, stdPosOp j⁆ +
      ⁅stdPosOp i, stdMomSq ħ * stdPosOp j⁆ =
      (2 * Complex.I * ħ) • (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i) := by
    rw [ring_lie_mul_left, stdPosOp_comm i j, mul_zero, zero_add,
      ring_lie_skew (stdMomSq ħ) (stdPosOp j), stdPosOp_stdMomSq_comm, ring_lie_mul_right,
      stdPosOp_comm i j, mul_zero, add_zero, stdPosOp_stdMomSq_comm]
    simp only [neg_mul, smul_mul_assoc]
    module
  have h20 : ⁅stdMomOp ħ i * stdVirialSum ħ, stdPosOp j⁆ +
      ⁅stdPosOp i, stdMomOp ħ j * stdVirialSum ħ⁆ =
      -(Complex.I * ħ) • (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i) := by
    rw [ring_lie_skew (stdMomOp ħ i * stdVirialSum ħ) (stdPosOp j), add_comm, ← sub_eq_add_neg]
    exact lie_pos_momVirial_antisym ħ i j
  have h12 : ⁅stdMomSq ħ * stdPosOp i, stdMomOp ħ j * stdVirialSum ħ⁆ +
      ⁅stdMomOp ħ i * stdVirialSum ħ, stdMomSq ħ * stdPosOp j⁆ =
      (Complex.I * ħ) •
        (stdMomSq ħ * (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i)) := by
    rw [ring_lie_skew (stdMomOp ħ i * stdVirialSum ħ) (stdMomSq ħ * stdPosOp j),
      ← sub_eq_add_neg]
    exact lie_momSqPos_momVirial_antisym ħ i j
  simp only [ring_lie_add_left, ring_lie_add_right, ring_lie_smul_left, ring_lie_smul_right,
    stdPosOp_comm, zero_add, lie_momVirial_self, smul_zero, add_zero]
  rw [lie_momSqPos_momSqPos]
  trans (α₁ • (⁅stdMomSq ħ * stdPosOp i, stdPosOp j⁆ + ⁅stdPosOp i, stdMomSq ħ * stdPosOp j⁆) +
      α₂ • (⁅stdMomOp ħ i * stdVirialSum ħ, stdPosOp j⁆ +
        ⁅stdPosOp i, stdMomOp ħ j * stdVirialSum ħ⁆) +
      (α₁ * α₁) • ((2 * Complex.I * ħ) •
        (stdMomSq ħ * (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i))) +
      (α₁ * α₂) • (⁅stdMomSq ħ * stdPosOp i, stdMomOp ħ j * stdVirialSum ħ⁆ +
        ⁅stdMomOp ħ i * stdVirialSum ħ, stdMomSq ħ * stdPosOp j⁆))
  · module
  · rw [h10, h20, h12]; simp only [add_mul, smul_mul_assoc, one_mul]; module

/-- Exact KMM position–position commutator (`GS_St.tex:84`):
$(1 + \alpha_1 p^2)[x^i, x^j] =
  i\hbar ((2\alpha_1 - \alpha_2) + (2\alpha_1 + \alpha_2)\alpha_1 p^2)(p^i x^j - p^j x^i)$. -/
theorem kmmPosOp_comm (ħ α₁ α₂ : ℂ) (i j : Fin D) :
    (1 + α₁ • stdMomSq ħ) *
        ⁅(kmmPosOp ħ α₁ α₂ i : WeylAlgebra ℂ (Fin D)), kmmPosOp ħ α₁ α₂ j⁆ =
      (Complex.I * ħ) •
        (((2 * α₁ - α₂) • (1 : WeylAlgebra ℂ (Fin D)) +
          ((2 * α₁ + α₂) * α₁) • stdMomSq ħ) *
          (kmmMomOp ħ i * kmmPosOp ħ α₁ α₂ j - kmmMomOp ħ j * kmmPosOp ħ α₁ α₂ i)) := by
  have hxp :
      kmmMomOp ħ i * kmmPosOp ħ α₁ α₂ j - kmmMomOp ħ j * kmmPosOp ħ α₁ α₂ i =
        (1 + α₁ • stdMomSq ħ) * (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i) := by
    rw [kmmMomOp_apply, kmmMomOp_apply, kmmPosOp_apply, kmmPosOp_apply]
    simp only [mul_add, add_mul, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
    rw [stdMomOp_mul_stdMomSq ħ i, stdMomOp_mul_stdMomSq ħ j, stdMomOp_mul_comm ħ j i]
    simp only [mul_sub, mul_assoc]; module
  rw [hxp, kmmPosOp_comm_std, mul_smul_comm, ← mul_assoc, ← mul_assoc]
  congr 2
  simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc]; module

end KMMAlgebra

section StetskoTkachuk

variable {D : ℕ}

/-- Stetsko–Tkachuk deformed position operator to first order in `(α₁, α₂)`. -/
def stPosOp (ħ α₁ α₂ : ℂ) (i : Fin D) : WeylAlgebra ℂ (Fin D) :=
  stdPosOp i +
    ((2 * α₁ - α₂) / 4) • (stdMomSq ħ * stdPosOp i + stdPosOp i * stdMomSq ħ)

/-- Definitional formula for `stPosOp`. -/
theorem stPosOp_def (ħ α₁ α₂ : ℂ) :
    (stPosOp ħ α₁ α₂ : Fin D → WeylAlgebra ℂ (Fin D)) =
      fun i ↦ stdPosOp i +
        ((2 * α₁ - α₂) / 4) • (stdMomSq ħ * stdPosOp i + stdPosOp i * stdMomSq ħ) := by
  funext i; rw [stPosOp]

/-- Evaluation formula for `stPosOp`. -/
@[simp]
theorem stPosOp_apply (ħ α₁ α₂ : ℂ) (i : Fin D) :
    (stPosOp ħ α₁ α₂ i : WeylAlgebra ℂ (Fin D)) =
      stdPosOp i +
        ((2 * α₁ - α₂) / 4) • (stdMomSq ħ * stdPosOp i + stdPosOp i * stdMomSq ħ) := by
  rw [stPosOp]

/-- Stetsko–Tkachuk deformed momentum operator to first order in `α₂`. -/
def stMomOp (ħ α₂ : ℂ) (i : Fin D) : WeylAlgebra ℂ (Fin D) :=
  stdMomOp ħ i * (1 + (α₂ / 2) • stdMomSq ħ)

/-- Definitional formula for `stMomOp`. -/
theorem stMomOp_def (ħ α₂ : ℂ) :
    (stMomOp ħ α₂ : Fin D → WeylAlgebra ℂ (Fin D)) =
      fun i ↦ stdMomOp ħ i * (1 + (α₂ / 2) • stdMomSq ħ) := by
  funext i; rw [stMomOp]

/-- Evaluation formula for `stMomOp`. -/
@[simp]
theorem stMomOp_apply (ħ α₂ : ℂ) (i : Fin D) :
    (stMomOp ħ α₂ i : WeylAlgebra ℂ (Fin D)) =
      stdMomOp ħ i * (1 + (α₂ / 2) • stdMomSq ħ) := by
  rw [stMomOp]

/-- Deformed Stetsko–Tkachuk momentum operators pairwise commute for all `α₂`. -/
theorem stMomOp_comm (ħ α₂ : ℂ) (i j : Fin D) :
    ⁅(stMomOp ħ α₂ i : WeylAlgebra ℂ (Fin D)), stMomOp ħ α₂ j⁆ = 0 := by
  rw [stMomOp_apply, stMomOp_apply]
  simp only [mul_add, mul_one, mul_smul_comm, ring_lie_add_left, ring_lie_add_right,
    ring_lie_smul_left, ring_lie_smul_right, ring_lie_mul_left, ring_lie_mul_right,
    stdMomOp_comm, stdMomOp_stdMomSq_comm, ring_lie_skew (stdMomSq ħ) (stdMomOp ħ j),
    ring_lie_self, smul_zero, zero_mul, mul_zero, neg_zero, add_zero]

/-- Exact Stetsko–Tkachuk position–momentum commutator decomposed into the `O(1) + O(α)` KMM
term plus the explicit `O(α²)` remainder proportional to `α₂ * (2 * α₁ - α₂)`. -/
theorem stPosOp_stMomOp_comm (ħ α₁ α₂ : ℂ) (i j : Fin D) :
    ⁅(stPosOp ħ α₁ α₂ i : WeylAlgebra ℂ (Fin D)), stMomOp ħ α₂ j⁆ =
      (Complex.I * ħ) •
        ((if i = j then 1 + α₁ • stdMomSq ħ else 0) +
          α₂ • (stdMomOp ħ i * stdMomOp ħ j)) +
      (Complex.I * ħ * (α₂ * (2 * α₁ - α₂) / 4)) •
        ((if i = j then stdMomSq ħ ^ 2 else 0) +
          (2 : ℂ) • (stdMomOp ħ i * stdMomOp ħ j * stdMomSq ħ)) := by
  set S : WeylAlgebra ℂ (Fin D) := stdMomSq ħ * stdPosOp i + stdPosOp i * stdMomSq ħ
  have h1 : ⁅(stdPosOp i : WeylAlgebra ℂ (Fin D)), stdMomOp ħ j * stdMomSq ħ⁆ =
      (if i = j then (Complex.I * ħ) • stdMomSq ħ else 0) +
        (2 * Complex.I * ħ) • (stdMomOp ħ i * stdMomOp ħ j) := by
    rw [ring_lie_mul_right, stdPosOp_stdMomOp_comm, stdPosOp_stdMomSq_comm,
      mul_smul_comm, stdMomOp_mul_comm ħ j i]
    rcases eq_or_ne i j with rfl | hij
    · simp only [ite_true, smul_mul_assoc, one_mul]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_mul, zero_add]
  have h2 : ⁅S, stdMomOp ħ j⁆ = if i = j then (2 * Complex.I * ħ) • stdMomSq ħ else 0 := by
    rw [show S = stdMomSq ħ * stdPosOp i + stdPosOp i * stdMomSq ħ from rfl,
      ring_lie_add_left, ring_lie_mul_left, ring_lie_mul_left,
      ring_lie_skew (stdMomSq ħ) (stdMomOp ħ j), stdMomOp_stdMomSq_comm, neg_zero, zero_mul,
      mul_zero, add_zero, zero_add, stdPosOp_stdMomOp_comm]
    rcases eq_or_ne i j with rfl | hij
    · simp only [ite_true, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; module
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero, zero_mul, add_zero]
  have hcomm2 : ⁅(stdMomSq ħ : WeylAlgebra ℂ (Fin D)), stdMomOp ħ j * stdMomSq ħ⁆ = 0 := by
    rw [ring_lie_mul_right, ring_lie_skew (stdMomSq ħ) (stdMomOp ħ j), stdMomOp_stdMomSq_comm,
      ring_lie_self, mul_zero, neg_zero, zero_mul, add_zero]
  have h3 : ⁅S, stdMomOp ħ j * stdMomSq ħ⁆ =
      (if i = j then (2 * Complex.I * ħ) • stdMomSq ħ ^ 2 else 0) +
        (4 * Complex.I * ħ) • (stdMomOp ħ i * stdMomOp ħ j * stdMomSq ħ) := by
    rw [show S = stdMomSq ħ * stdPosOp i + stdPosOp i * stdMomSq ħ from rfl,
      ring_lie_add_left, ring_lie_mul_left, ring_lie_mul_left, hcomm2, mul_zero, zero_mul,
      add_zero, zero_add, h1]
    have hcomm : stdMomSq ħ * (stdMomOp ħ i * stdMomOp ħ j) =
        stdMomOp ħ i * stdMomOp ħ j * stdMomSq ħ := by
      rw [← mul_assoc, ← stdMomOp_mul_stdMomSq ħ i, mul_assoc, ← stdMomOp_mul_stdMomSq ħ j,
        ← mul_assoc]
    rcases eq_or_ne i j with rfl | hij
    · simp only [ite_true, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hcomm]
      rw [← sq]; module
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_add, mul_smul_comm,
        smul_mul_assoc, hcomm]
      module
  rw [stPosOp_apply, stMomOp_apply]
  change ⁅stdPosOp i + ((2 * α₁ - α₂) / 4) • S,
      stdMomOp ħ j * (1 + (α₂ / 2) • stdMomSq ħ)⁆ = _
  simp only [mul_add, mul_one, mul_smul_comm, ring_lie_add_left, ring_lie_add_right,
    ring_lie_smul_left, ring_lie_smul_right]
  rw [stdPosOp_stdMomOp_comm, h1, h2, h3]
  rcases eq_or_ne i j with rfl | hij
  · simp only [ite_true]; module
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_add, add_zero, smul_zero]; module

/-- Exact Stetsko–Tkachuk position–position commutator decomposed into its linear
`(2 * α₁ - α₂)` part plus the explicit `O((2 * α₁ - α₂)²)` remainder. -/
theorem stPosOp_comm (ħ α₁ α₂ : ℂ) (i j : Fin D) :
    ⁅(stPosOp ħ α₁ α₂ i : WeylAlgebra ℂ (Fin D)), stPosOp ħ α₁ α₂ j⁆ =
      (Complex.I * ħ * (2 * α₁ - α₂)) •
        (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i) +
      (Complex.I * ħ * ((2 * α₁ - α₂) ^ 2 / 2)) •
        (stdMomSq ħ * (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i)) := by
  set Si : WeylAlgebra ℂ (Fin D) := stdMomSq ħ * stdPosOp i + stdPosOp i * stdMomSq ħ
  set Sj : WeylAlgebra ℂ (Fin D) := stdMomSq ħ * stdPosOp j + stdPosOp j * stdMomSq ħ
  have hsym (k : Fin D) :
      stdMomSq ħ * stdPosOp k + stdPosOp k * stdMomSq ħ =
        (2 : ℂ) • (stdMomSq ħ * stdPosOp k) + (2 * Complex.I * ħ) • stdMomOp ħ k := by
    rw [stdPosOp_mul_stdMomSq]; module
  have hlin : ⁅stdPosOp i, Sj⁆ + ⁅Si, stdPosOp j⁆ =
      (4 * Complex.I * ħ) • (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i) := by
    rw [show Si = stdMomSq ħ * stdPosOp i + stdPosOp i * stdMomSq ħ from rfl,
      show Sj = stdMomSq ħ * stdPosOp j + stdPosOp j * stdMomSq ħ from rfl, hsym i, hsym j]
    simp only [ring_lie_add_left, ring_lie_add_right, ring_lie_smul_left, ring_lie_smul_right,
      ring_lie_mul_right, ring_lie_mul_left, stdPosOp_comm i j, mul_zero, add_zero, zero_add,
      ring_lie_skew (stdMomSq ħ) (stdPosOp j), stdPosOp_stdMomSq_comm,
      ring_lie_skew (stdMomOp ħ i) (stdPosOp j), stdPosOp_stdMomOp_comm]
    rcases eq_or_ne i j with rfl | hij
    · simp only [ite_true, neg_mul, smul_neg, smul_mul_assoc]; module
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij.symm), smul_zero, neg_zero, add_zero,
        neg_mul, smul_mul_assoc]
      module
  have hquad : ⁅Si, Sj⁆ =
      (8 * Complex.I * ħ) •
        (stdMomSq ħ * (stdMomOp ħ i * stdPosOp j - stdMomOp ħ j * stdPosOp i)) := by
    rw [show Si = stdMomSq ħ * stdPosOp i + stdPosOp i * stdMomSq ħ from rfl,
      show Sj = stdMomSq ħ * stdPosOp j + stdPosOp j * stdMomSq ħ from rfl, hsym i, hsym j]
    simp only [ring_lie_add_left, ring_lie_add_right, ring_lie_smul_left, ring_lie_smul_right,
      stdMomOp_comm ħ i j, smul_zero, add_zero]
    rw [lie_momSqPos_momSqPos, ring_lie_mul_left, ring_lie_skew (stdMomSq ħ) (stdMomOp ħ j),
      stdMomOp_stdMomSq_comm, neg_zero, zero_mul, add_zero, stdPosOp_stdMomOp_comm,
      ring_lie_skew (stdMomOp ħ i) (stdMomSq ħ * stdPosOp j), ring_lie_mul_left,
      ring_lie_skew (stdMomSq ħ) (stdMomOp ħ i), stdMomOp_stdMomSq_comm, neg_zero, zero_mul,
      add_zero, stdPosOp_stdMomOp_comm]
    rcases eq_or_ne i j with rfl | hij
    · simp only [ite_true, mul_smul_comm, mul_one]; module
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij.symm), mul_zero, neg_zero, smul_zero, add_zero]
      module
  rw [stPosOp_apply, stPosOp_apply]
  change ⁅stdPosOp i + ((2 * α₁ - α₂) / 4) • Si, stdPosOp j + ((2 * α₁ - α₂) / 4) • Sj⁆ = _
  simp only [ring_lie_add_left, ring_lie_add_right, ring_lie_smul_left, ring_lie_smul_right,
    stdPosOp_comm, zero_add]
  trans (((2 * α₁ - α₂) / 4) • (⁅stdPosOp i, Sj⁆ + ⁅Si, stdPosOp j⁆) +
      (((2 * α₁ - α₂) / 4) * ((2 * α₁ - α₂) / 4)) • ⁅Si, Sj⁆)
  · module
  · rw [hlin, hquad]; module

/-- For `α₂ = 2 * α₁`, `stPosOp` reduces to `stdPosOp i` (`GS_St.tex:113`). -/
theorem stPosOp_two_mul (ħ α₁ : ℂ) (i : Fin D) :
    stPosOp ħ α₁ (2 * α₁) i = stdPosOp i := by
  rw [stPosOp_apply, sub_self, zero_div, zero_smul, add_zero]

/-- For `α₂ = 2 * α₁`, `stMomOp` equals $p_0^i (1 + \alpha_1 p_0^2)$ (`GS_St.tex:114`). -/
theorem stMomOp_two_mul (ħ α₁ : ℂ) (i : Fin D) :
    stMomOp ħ (2 * α₁) i = stdMomOp ħ i * (1 + α₁ • stdMomSq ħ) := by
  rw [stMomOp_apply, show (2 * α₁) / 2 = α₁ by ring]

/-- For `α₂ = 2 * α₁`, Stetsko–Tkachuk position operators pairwise commute (`GS_St.tex:106`). -/
theorem stPosOp_two_mul_comm (ħ α₁ : ℂ) (i j : Fin D) :
    ⁅(stPosOp ħ α₁ (2 * α₁) i : WeylAlgebra ℂ (Fin D)), stPosOp ħ α₁ (2 * α₁) j⁆ = 0 := by
  rw [stPosOp_two_mul, stPosOp_two_mul, stdPosOp_comm]

/-- For `α₂ = 2 * α₁`, Stetsko–Tkachuk momentum operators pairwise commute (`GS_St.tex:107`). -/
theorem stMomOp_two_mul_comm (ħ α₁ : ℂ) (i j : Fin D) :
    ⁅(stMomOp ħ (2 * α₁) i : WeylAlgebra ℂ (Fin D)), stMomOp ħ (2 * α₁) j⁆ = 0 :=
  stMomOp_comm ħ (2 * α₁) i j

/-- Repaired Eq. (105) (`GS_St.tex:105`): for `α₂ = 2 * α₁`, the exact commutator in terms
of `stdMomOp` is $i\hbar((1 + \alpha_1 p_0^2)\delta^{ij} + 2\alpha_1 p_0^i p_0^j)$. -/
theorem stPosOp_stMomOp_two_mul_comm (ħ α₁ : ℂ) (i j : Fin D) :
    ⁅(stPosOp ħ α₁ (2 * α₁) i : WeylAlgebra ℂ (Fin D)), stMomOp ħ (2 * α₁) j⁆ =
      (Complex.I * ħ) •
        ((if i = j then 1 + α₁ • stdMomSq ħ else 0) +
          (2 * α₁) • (stdMomOp ħ i * stdMomOp ħ j)) := by
  rw [stPosOp_stMomOp_comm]
  simp only [sub_self, mul_zero, zero_div, zero_smul, add_zero]

private lemma one_add_smul_comm_stdMomOp (ħ α₁ : ℂ) (k : Fin D) :
    (1 + α₁ • stdMomSq ħ) * stdMomOp ħ k = stdMomOp ħ k * (1 + α₁ • stdMomSq ħ) := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    stdMomOp_mul_stdMomSq]

private lemma stMomOp_two_mul_mul (ħ α₁ : ℂ) (i j : Fin D) :
    stMomOp ħ (2 * α₁) i * stMomOp ħ (2 * α₁) j =
      stdMomOp ħ i * stdMomOp ħ j * (1 + α₁ • stdMomSq ħ) ^ 2 := by
  rw [stMomOp_two_mul, stMomOp_two_mul, mul_assoc, ← mul_assoc (1 + α₁ • stdMomSq ħ),
    one_add_smul_comm_stdMomOp, mul_assoc, ← mul_assoc (stdMomOp ħ i), ← sq]

private lemma one_add_smul_sq_comm_stdMomOp_mul (ħ α₁ : ℂ) (i j : Fin D) :
    stdMomOp ħ i * stdMomOp ħ j * (1 + α₁ • stdMomSq ħ) ^ 2 =
      (1 + α₁ • stdMomSq ħ) ^ 2 * (stdMomOp ħ i * stdMomOp ħ j) :=
  (Commute.mul_left (one_add_smul_comm_stdMomOp ħ α₁ i).symm
    (one_add_smul_comm_stdMomOp ħ α₁ j).symm).pow_right 2

/-- Repaired Eq. (105) expressed in terms of `stMomOp ħ (2 * α₁)` plus its exact `O(α₁²)`
remainder. -/
theorem stPosOp_stMomOp_two_mul_comm_stMomOp (ħ α₁ : ℂ) (i j : Fin D) :
    ⁅(stPosOp ħ α₁ (2 * α₁) i : WeylAlgebra ℂ (Fin D)), stMomOp ħ (2 * α₁) j⁆ =
      (Complex.I * ħ) •
        ((if i = j then 1 + α₁ • (∑ k : Fin D, stMomOp ħ (2 * α₁) k ^ 2) else 0) +
          (2 * α₁) • (stMomOp ħ (2 * α₁) i * stMomOp ħ (2 * α₁) j)) -
      (Complex.I * ħ * α₁ ^ 2) •
        (((if i = j then stdMomSq ħ ^ 2 else 0) +
          (2 : ℂ) • (stdMomOp ħ i * stdMomOp ħ j * stdMomSq ħ)) *
          ((2 : WeylAlgebra ℂ (Fin D)) + α₁ • stdMomSq ħ)) := by
  have hsum :
      ∑ k : Fin D, stMomOp ħ (2 * α₁) k ^ 2 = stdMomSq ħ * (1 + α₁ • stdMomSq ħ) ^ 2 := by
    simp_rw [sq, stMomOp_two_mul_mul, ← sq, ← Finset.sum_mul, ← stdMomSq_def]
  have hpoly : (1 + α₁ • stdMomSq (D := D) ħ) ^ 2 - 1 =
      α₁ • (stdMomSq ħ * ((2 : WeylAlgebra ℂ (Fin D)) + α₁ • stdMomSq ħ)) := by
    rw [sq, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      show (2 : WeylAlgebra ℂ (Fin D)) = 1 + 1 by norm_num, mul_add, mul_add, mul_one]
    simp only [mul_smul_comm, smul_mul_assoc, smul_add, smul_smul]
    module
  have hdiff :
      (if i = j then 1 + α₁ • (stdMomSq ħ * (1 + α₁ • stdMomSq ħ) ^ 2) else 0) +
          (2 * α₁) • (stdMomOp ħ i * stdMomOp ħ j * (1 + α₁ • stdMomSq ħ) ^ 2) -
        ((if i = j then 1 + α₁ • stdMomSq ħ else 0) +
          (2 * α₁) • (stdMomOp ħ i * stdMomOp ħ j)) =
      α₁ ^ 2 • (((if i = j then stdMomSq ħ ^ 2 else 0) +
          (2 : ℂ) • (stdMomOp ħ i * stdMomOp ħ j * stdMomSq ħ)) *
          ((2 : WeylAlgebra ℂ (Fin D)) + α₁ • stdMomSq ħ)) := by
    have ha : stdMomSq (D := D) ħ * (1 + α₁ • stdMomSq ħ) ^ 2 - stdMomSq ħ =
        stdMomSq (D := D) ħ * ((1 + α₁ • stdMomSq ħ) ^ 2 - 1) := by rw [mul_sub, mul_one]
    have hb : stdMomOp ħ i * stdMomOp ħ j * (1 + α₁ • stdMomSq ħ) ^ 2 -
        stdMomOp ħ i * stdMomOp ħ j =
        stdMomOp ħ i * stdMomOp ħ j * ((1 + α₁ • stdMomSq ħ) ^ 2 - 1) := by rw [mul_sub, mul_one]
    rcases eq_or_ne i j with rfl | hne
    · simp only [ite_true]
      have h1 : 1 + α₁ • (stdMomSq ħ * (1 + α₁ • stdMomSq ħ) ^ 2) +
          (2 * α₁) • (stdMomOp ħ i * stdMomOp ħ i * (1 + α₁ • stdMomSq ħ) ^ 2) -
          (1 + α₁ • stdMomSq ħ + (2 * α₁) • (stdMomOp ħ i * stdMomOp ħ i)) =
          α₁ • (stdMomSq ħ * (1 + α₁ • stdMomSq ħ) ^ 2 - stdMomSq ħ) +
          (2 * α₁) • (stdMomOp ħ i * stdMomOp ħ i * (1 + α₁ • stdMomSq ħ) ^ 2 -
            stdMomOp ħ i * stdMomOp ħ i) := by module
      rw [h1, ha, hb, hpoly]
      simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← sq, add_mul]; module
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add, ← smul_sub, hb, hpoly,
        mul_smul_comm, ← mul_assoc, smul_mul_assoc]
      module
  have hdiff' := congrArg ((Complex.I * ħ) • ·) hdiff
  rw [smul_sub, smul_smul] at hdiff'
  rw [stPosOp_stMomOp_two_mul_comm, hsum, stMomOp_two_mul_mul]
  exact eq_sub_of_add_eq (by rw [add_comm, ← hdiff']; abel)

private lemma isWeylPair_weylMulX_weylPderiv (D : ℕ) :
    IsWeylPair (MvPolynomial.weylMulX ℂ (σ := Fin D)) (MvPolynomial.weylPderiv ℂ) :=
  ⟨MvPolynomial.weylMulX_comm ℂ, MvPolynomial.weylPderiv_comm ℂ,
    fun _ _ hij ↦ MvPolynomial.weylPderiv_mul_weylMulX_of_ne ℂ hij,
    MvPolynomial.weylPderiv_mul_weylMulX_self ℂ⟩

private def polyRep (D : ℕ) :
    WeylAlgebra ℂ (Fin D) →ₐ[ℂ] Module.End ℂ (MvPolynomial (Fin D) ℂ) :=
  WeylAlgebra.lift ℂ ⟨(MvPolynomial.weylMulX ℂ, MvPolynomial.weylPderiv ℂ),
    isWeylPair_weylMulX_weylPderiv D⟩

private lemma polyRep_stdMomOp_apply (D : ℕ) (ħ : ℂ) (m : Fin D)
    (p : MvPolynomial (Fin D) ℂ) :
    polyRep D (stdMomOp ħ m) p = (-Complex.I * ħ) • MvPolynomial.pderiv m p := by
  rw [stdMomOp_apply, map_smul]
  simp only [polyRep, WeylAlgebra.lift_D, LinearMap.smul_apply, MvPolynomial.weylPderiv_apply]

private lemma polyRep_stdMomSq_C (D : ℕ) (ħ c : ℂ) :
    polyRep D (stdMomSq ħ) (MvPolynomial.C c) = 0 := by
  rw [stdMomSq_def, map_sum (polyRep D), LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [sq, map_mul (polyRep D), mul_apply_eq_comp, polyRep_stdMomOp_apply,
    polyRep_stdMomOp_apply, MvPolynomial.pderiv_C, smul_zero, map_zero, smul_zero]

private lemma polyRep_one_add_sq_C (D : ℕ) (ħ α₁ c : ℂ) :
    polyRep D ((1 + α₁ • stdMomSq ħ) ^ 2) (MvPolynomial.C c) = MvPolynomial.C c := by
  have h1 : polyRep D (1 + α₁ • stdMomSq ħ) (MvPolynomial.C c) = MvPolynomial.C c := by
    rw [map_add, map_one, map_smul, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.smul_apply, polyRep_stdMomSq_C, smul_zero, add_zero]
  rw [sq, map_mul (polyRep D), mul_apply_eq_comp, h1, h1]

private lemma polyRep_stdMomSq_X_sq (D : ℕ) (ħ : ℂ) (k : Fin D) :
    polyRep D (stdMomSq ħ) (MvPolynomial.X k ^ 2) = MvPolynomial.C (-2 * ħ ^ 2) := by
  rw [stdMomSq_def, map_sum (polyRep D), LinearMap.sum_apply]
  have hterm (m : Fin D) :
      polyRep D (stdMomOp ħ m ^ 2) (MvPolynomial.X k ^ 2) =
        if m = k then MvPolynomial.C (-2 * ħ ^ 2) else 0 := by
    rw [sq, map_mul (polyRep D), mul_apply_eq_comp, polyRep_stdMomOp_apply,
      polyRep_stdMomOp_apply, Derivation.map_smul, smul_smul, MvPolynomial.pderiv_pow,
      Nat.cast_ofNat, pow_one]
    rcases eq_or_ne m k with rfl | hmk
    · rw [MvPolynomial.pderiv_X_self, mul_one,
        show (2 : MvPolynomial (Fin D) ℂ) * MvPolynomial.X m = (2 : ℂ) • MvPolynomial.X m by
          rw [Algebra.smul_def, map_ofNat],
        Derivation.map_smul, MvPolynomial.pderiv_X_self,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_smul,
        Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
      congr 1
      calc ((-Complex.I * ħ) * (-Complex.I * ħ) * 2 : ℂ)
        _ = (2 * (Complex.I * Complex.I)) * ħ ^ 2 := by ring
        _ = -2 * ħ ^ 2 := by rw [Complex.I_mul_I]; ring
    · rw [MvPolynomial.pderiv_X_of_ne hmk.symm, mul_zero, map_zero, smul_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmk)]
  simp_rw [hterm]; simp

private lemma polyRep_stdMomOp_X_sq_of_ne (D : ℕ) (ħ : ℂ) {i k : Fin D} (hik : k ≠ i) :
    polyRep D (stdMomOp ħ i) (MvPolynomial.X k ^ 2) = 0 := by
  rw [polyRep_stdMomOp_apply, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hik,
    mul_zero, smul_zero]

private lemma polyRep_stdMomOp_sq_X_sq_of_ne (D : ℕ) (ħ : ℂ) {i k : Fin D} (hik : k ≠ i) :
    polyRep D (stdMomOp ħ i * stdMomOp ħ i) (MvPolynomial.X k ^ 2) = 0 := by
  rw [map_mul, mul_apply_eq_comp, polyRep_stdMomOp_X_sq_of_ne D ħ hik, map_zero]

private lemma polyRep_stMomOp_X_sq_of_ne (D : ℕ) (ħ α₁ : ℂ) {i k : Fin D} (hik : k ≠ i) :
    polyRep D (stMomOp ħ (2 * α₁) i) (MvPolynomial.X k ^ 2) = 0 := by
  rw [stMomOp_two_mul, ← one_add_smul_comm_stdMomOp, map_mul (polyRep D), mul_apply_eq_comp,
    polyRep_stdMomOp_X_sq_of_ne D ħ hik, map_zero]

private lemma polyRep_stMomOp_sq_X_sq_of_ne (D : ℕ) (ħ α₁ : ℂ) {i k : Fin D} (hik : k ≠ i) :
    polyRep D (stMomOp ħ (2 * α₁) i * stMomOp ħ (2 * α₁) i) (MvPolynomial.X k ^ 2) = 0 := by
  rw [map_mul, mul_apply_eq_comp, polyRep_stMomOp_X_sq_of_ne D ħ α₁ hik, map_zero]

private lemma polyRep_sum_stMomOp_sq_X_sq (D : ℕ) (ħ α₁ : ℂ) (k : Fin D) :
    polyRep D (∑ m : Fin D, stMomOp ħ (2 * α₁) m ^ 2) (MvPolynomial.X k ^ 2) =
      MvPolynomial.C (-2 * ħ ^ 2) := by
  have hterm (m : Fin D) :
      stMomOp ħ (2 * α₁) m ^ 2 = (1 + α₁ • stdMomSq ħ) ^ 2 * stdMomOp ħ m ^ 2 := by
    rw [sq, stMomOp_two_mul_mul, one_add_smul_sq_comm_stdMomOp_mul, ← sq]
  simp_rw [hterm, ← Finset.mul_sum, ← stdMomSq_def]
  rw [map_mul, mul_apply_eq_comp, polyRep_stdMomSq_X_sq, polyRep_one_add_sq_C]

private lemma polyRep_stdMomOp_X_mul_X (D : ℕ) (ħ : ℂ) {i j : Fin D} (hij : i ≠ j) :
    polyRep D (stdMomOp ħ i * stdMomOp ħ j) (MvPolynomial.X i * MvPolynomial.X j) =
      MvPolynomial.C (-ħ ^ 2) := by
  rw [map_mul (polyRep D), mul_apply_eq_comp, polyRep_stdMomOp_apply, polyRep_stdMomOp_apply,
    Derivation.map_smul, smul_smul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hij,
    MvPolynomial.pderiv_X_self, zero_mul, mul_one, zero_add, MvPolynomial.pderiv_X_self,
    Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
  congr 1
  calc (-Complex.I * ħ) * (-Complex.I * ħ) = (Complex.I * Complex.I) * ħ ^ 2 := by ring
    _ = -ħ ^ 2 := by rw [Complex.I_mul_I]; ring

private lemma polyRep_stMomOp_X_mul_X (D : ℕ) (ħ α₁ : ℂ) {i j : Fin D} (hij : i ≠ j) :
    polyRep D (stMomOp ħ (2 * α₁) i * stMomOp ħ (2 * α₁) j)
        (MvPolynomial.X i * MvPolynomial.X j) =
      MvPolynomial.C (-ħ ^ 2) := by
  rw [stMomOp_two_mul_mul, one_add_smul_sq_comm_stdMomOp_mul, map_mul (polyRep D),
    mul_apply_eq_comp, polyRep_stdMomOp_X_mul_X D ħ hij, polyRep_one_add_sq_C]

/-- Formal disproof of literal Eq. (105) (`GS_St.tex:105`) on the diagonal (`i = j`) for
`2 ≤ D`, `ħ ≠ 0`, and `α₁ ≠ 0`: both the `stMomOp` and `O(α₁)` `stdMomOp` forms fail. -/
theorem not_eq_stPosOp_stMomOp_comm_paper_105 {D : ℕ} (hD : 2 ≤ D)
    {ħ α₁ : ℂ} (hħ : ħ ≠ 0) (hα₁ : α₁ ≠ 0) (i : Fin D) :
    ⁅(stPosOp ħ α₁ (2 * α₁) i : WeylAlgebra ℂ (Fin D)), stMomOp ħ (2 * α₁) i⁆ ≠
      (Complex.I * ħ) •
        ((1 + (2 * α₁) • (∑ k : Fin D, stMomOp ħ (2 * α₁) k ^ 2)) +
          α₁ • (stMomOp ħ (2 * α₁) i * stMomOp ħ (2 * α₁) i)) ∧
    ⁅(stPosOp ħ α₁ (2 * α₁) i : WeylAlgebra ℂ (Fin D)), stMomOp ħ (2 * α₁) i⁆ ≠
      (Complex.I * ħ) •
        ((1 + (2 * α₁) • stdMomSq ħ) + α₁ • (stdMomOp ħ i * stdMomOp ħ i)) := by
  let k : Fin D := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hki : k ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [k] at hv; split_ifs at hv <;> omega
  have hLHS :
      MvPolynomial.constantCoeff
          (polyRep D ⁅(stPosOp ħ α₁ (2 * α₁) i : WeylAlgebra ℂ (Fin D)),
            stMomOp ħ (2 * α₁) i⁆ (MvPolynomial.X k ^ 2)) =
        -2 * Complex.I * α₁ * ħ ^ 3 := by
    rw [stPosOp_stMomOp_two_mul_comm]
    simp only [ite_true, map_smul, map_add, map_one, LinearMap.smul_apply, LinearMap.add_apply,
      one_apply_eq_self, polyRep_stdMomSq_X_sq, polyRep_stdMomOp_sq_X_sq_of_ne D ħ hki,
      smul_zero, add_zero]
    simp only [MvPolynomial.constantCoeff_smul, map_add, MvPolynomial.constantCoeff_C, map_pow,
      MvPolynomial.constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, smul_eq_mul]
    ring
  have hne_coeff : (-2 : ℂ) * Complex.I * α₁ * ħ ^ 3 ≠ -4 * Complex.I * α₁ * ħ ^ 3 := by
    intro heq
    have hzero : (2 : ℂ) * Complex.I * α₁ * ħ ^ 3 = 0 := by
      calc (2 : ℂ) * Complex.I * α₁ * ħ ^ 3
        _ = (-2 : ℂ) * Complex.I * α₁ * ħ ^ 3 - (-4 * Complex.I * α₁ * ħ ^ 3) := by ring
        _ = 0 := by rw [heq, sub_self]
    simp [Complex.I_ne_zero, hα₁, pow_ne_zero 3 hħ] at hzero
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hc := congrArg (fun T ↦
        MvPolynomial.constantCoeff (polyRep D T (MvPolynomial.X k ^ 2))) heq
    rw [hLHS] at hc
    simp only [map_smul, map_add, map_one, LinearMap.smul_apply, LinearMap.add_apply,
      one_apply_eq_self, polyRep_sum_stMomOp_sq_X_sq, polyRep_stMomOp_sq_X_sq_of_ne D ħ α₁ hki,
      smul_zero, add_zero] at hc
    simp only [MvPolynomial.constantCoeff_smul, map_add, MvPolynomial.constantCoeff_C, map_pow,
      MvPolynomial.constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, smul_eq_mul] at hc
    rw [show (Complex.I * ħ) * ((2 * α₁) * (-2 * ħ ^ 2)) = -4 * Complex.I * α₁ * ħ ^ 3 by ring]
      at hc
    exact hne_coeff hc
  · have hc := congrArg (fun T ↦
        MvPolynomial.constantCoeff (polyRep D T (MvPolynomial.X k ^ 2))) heq
    rw [hLHS] at hc
    simp only [map_smul, map_add, map_one, LinearMap.smul_apply, LinearMap.add_apply,
      one_apply_eq_self, polyRep_stdMomSq_X_sq, polyRep_stdMomOp_sq_X_sq_of_ne D ħ hki,
      smul_zero, add_zero] at hc
    simp only [MvPolynomial.constantCoeff_smul, map_add, MvPolynomial.constantCoeff_C, map_pow,
      MvPolynomial.constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, smul_eq_mul] at hc
    rw [show (Complex.I * ħ) * ((2 * α₁) * (-2 * ħ ^ 2)) = -4 * Complex.I * α₁ * ħ ^ 3 by ring]
      at hc
    exact hne_coeff hc

/-- Formal disproof of literal Eq. (105) (`GS_St.tex:105`) off the diagonal (`i ≠ j`). -/
theorem not_eq_stPosOp_stMomOp_comm_paper_105_of_ne {D : ℕ}
    {ħ α₁ : ℂ} (hħ : ħ ≠ 0) (hα₁ : α₁ ≠ 0) {i j : Fin D} (hij : i ≠ j) :
    ⁅(stPosOp ħ α₁ (2 * α₁) i : WeylAlgebra ℂ (Fin D)), stMomOp ħ (2 * α₁) j⁆ ≠
      (Complex.I * ħ) • (α₁ • (stMomOp ħ (2 * α₁) i * stMomOp ħ (2 * α₁) j)) ∧
    ⁅(stPosOp ħ α₁ (2 * α₁) i : WeylAlgebra ℂ (Fin D)), stMomOp ħ (2 * α₁) j⁆ ≠
      (Complex.I * ħ) • (α₁ • (stdMomOp ħ i * stdMomOp ħ j)) := by
  have hLHS :
      MvPolynomial.constantCoeff
          (polyRep D ⁅(stPosOp ħ α₁ (2 * α₁) i : WeylAlgebra ℂ (Fin D)),
            stMomOp ħ (2 * α₁) j⁆ (MvPolynomial.X i * MvPolynomial.X j)) =
        -2 * Complex.I * α₁ * ħ ^ 3 := by
    rw [stPosOp_stMomOp_two_mul_comm, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_add]
    simp only [map_smul, LinearMap.smul_apply, polyRep_stdMomOp_X_mul_X D ħ hij,
      MvPolynomial.constantCoeff_smul, MvPolynomial.constantCoeff_C, smul_eq_mul]
    ring
  have hne_coeff : (-2 : ℂ) * Complex.I * α₁ * ħ ^ 3 ≠ -Complex.I * α₁ * ħ ^ 3 := by
    intro heq
    have hzero : Complex.I * α₁ * ħ ^ 3 = 0 := by
      calc Complex.I * α₁ * ħ ^ 3
        _ = (-Complex.I * α₁ * ħ ^ 3) - ((-2 : ℂ) * Complex.I * α₁ * ħ ^ 3) := by ring
        _ = 0 := by rw [heq, sub_self]
    simp [Complex.I_ne_zero, hα₁, pow_ne_zero 3 hħ] at hzero
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hc := congrArg (fun T ↦
        MvPolynomial.constantCoeff (polyRep D T (MvPolynomial.X i * MvPolynomial.X j))) heq
    rw [hLHS] at hc
    simp only [map_smul, LinearMap.smul_apply, polyRep_stMomOp_X_mul_X D ħ α₁ hij,
      MvPolynomial.constantCoeff_smul, MvPolynomial.constantCoeff_C, smul_eq_mul] at hc
    rw [show (Complex.I * ħ) * (α₁ * (-ħ ^ 2)) = -Complex.I * α₁ * ħ ^ 3 by ring] at hc
    exact hne_coeff hc
  · have hc := congrArg (fun T ↦
        MvPolynomial.constantCoeff (polyRep D T (MvPolynomial.X i * MvPolynomial.X j))) heq
    rw [hLHS] at hc
    simp only [map_smul, LinearMap.smul_apply, polyRep_stdMomOp_X_mul_X D ħ hij,
      MvPolynomial.constantCoeff_smul, MvPolynomial.constantCoeff_C, smul_eq_mul] at hc
    rw [show (Complex.I * ħ) * (α₁ * (-ħ ^ 2)) = -Complex.I * α₁ * ħ ^ 3 by ring] at hc
    exact hne_coeff hc

/-- Non-vacuity witness for `not_eq_stPosOp_stMomOp_comm_paper_105` at `D = 3`, `ħ = 1`,
`α₁ = 1`. -/
theorem nonvacuity_stPosOp_stMomOp_comm_paper_105 :
    (2 ≤ (3 : ℕ)) ∧ ((1 : ℂ) ≠ 0) ∧
      ⁅(stPosOp (D := 3) 1 1 2 (0 : Fin 3) : WeylAlgebra ℂ (Fin 3)),
        stMomOp (D := 3) 1 2 0⁆ ≠
        (Complex.I * 1) •
          ((1 + (2 : ℂ) • (∑ k : Fin 3, stMomOp (D := 3) 1 2 k ^ 2)) +
            (1 : ℂ) • (stMomOp (D := 3) 1 2 0 * stMomOp (D := 3) 1 2 0)) ∧
      ⁅(stPosOp (D := 3) 1 1 2 (0 : Fin 3) : WeylAlgebra ℂ (Fin 3)),
        stMomOp (D := 3) 1 2 1⁆ ≠
        (Complex.I * 1) • ((1 : ℂ) • (stMomOp (D := 3) 1 2 0 * stMomOp (D := 3) 1 2 1)) := by
  have hdiag := not_eq_stPosOp_stMomOp_comm_paper_105 (D := 3) (by decide)
    (one_ne_zero : (1 : ℂ) ≠ 0) (one_ne_zero : (1 : ℂ) ≠ 0) 0
  have hoff := not_eq_stPosOp_stMomOp_comm_paper_105_of_ne (D := 3)
    (one_ne_zero : (1 : ℂ) ≠ 0) (one_ne_zero : (1 : ℂ) ≠ 0) (by decide : (0 : Fin 3) ≠ 1)
  have h2 : (2 : ℂ) = 2 * 1 := by ring
  rw [← h2] at hdiag hoff
  exact ⟨by decide, one_ne_zero, hdiag.1, hoff.1⟩

end StetskoTkachuk

section KMMMinimalLength

open scoped InnerProductSpace

private lemma isSymmetric_comp_self {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    (A ∘ₗ A).IsSymmetric := by
  intro x y; rw [LinearMap.comp_apply, LinearMap.comp_apply, hA (A x) y, hA x (A y)]

private lemma isSymmetric_ofReal_smul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (r : ℝ) {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    ((r : ℂ) • A).IsSymmetric := by
  intro x y
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hA x y]

private lemma expectationValue_comp_self_nonneg {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (ψ : H) :
    0 ≤ QuantumInformation.expectationValue (A ∘ₗ A) ψ := by
  rw [QuantumInformation.expectationValue_apply, LinearMap.comp_apply, ← hA ψ (A ψ)]
  exact inner_self_nonneg (𝕜 := ℂ) (x := A ψ)

/-- Variance lower bound implies second-moment lower bound for symmetric operators. -/
theorem isotropic_secondMoment_of_variance_le {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : ℕ} (i : Fin D) {ψ : H}
    (hψ : QuantumInformation.IsNormalizedState ψ) {P : Fin D → (H →ₗ[ℂ] H)}
    (hP : ∀ k : Fin D, (P k).IsSymmetric)
    (hvar : ∀ k : Fin D,
      QuantumInformation.variance (P i) ψ ≤ QuantumInformation.variance (P k) ψ) :
    ∀ k : Fin D,
      QuantumInformation.variance (P i) ψ ≤
        QuantumInformation.expectationValue (P k ∘ₗ P k) ψ := by
  intro k
  have hvk := hψ.variance_eq_expectationValue_comp_self_sub_sq (hP k)
  linarith [hvar k, sq_nonneg (QuantumInformation.expectationValue (P k) ψ)]

/-- Zero-mean equal-variance momentum operators have second moment equal to `variance (P i) ψ`. -/
theorem isotropic_secondMoment_of_zero_mean_eq_variance {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : ℕ} (i : Fin D) {ψ : H}
    (hψ : QuantumInformation.IsNormalizedState ψ) {P : Fin D → (H →ₗ[ℂ] H)}
    (hP : ∀ k : Fin D, (P k).IsSymmetric)
    (hiso : ∀ k : Fin D,
      QuantumInformation.expectationValue (P k) ψ = 0 ∧
        QuantumInformation.variance (P k) ψ = QuantumInformation.variance (P i) ψ) :
    ∀ k : Fin D,
      QuantumInformation.expectationValue (P k ∘ₗ P k) ψ =
        QuantumInformation.variance (P i) ψ := by
  intro k
  have hvk := hψ.variance_eq_expectationValue_comp_self_sub_sq (hP k)
  rcases hiso k with ⟨hmean, hvar⟩
  rw [hmean, hvar, sq, mul_zero, sub_zero] at hvk
  exact hvk.symm

private lemma kmm_commutator_norm_eq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : ℕ} (i : Fin D) {ψ : H}
    (hψ : QuantumInformation.IsNormalizedState ψ) {X P : Fin D → (H →ₗ[ℂ] H)}
    (hP : ∀ k : Fin D, (P k).IsSymmetric) {ħ α₁ α₂ : ℝ} (hħ : 0 ≤ ħ) (hα₁ : 0 ≤ α₁)
    (hα₂ : 0 ≤ α₂)
    (hcomm : QuantumInformation.commutatorOp (X i) (P i) ψ =
      (Complex.I * (ħ : ℂ)) •
        (ψ + (α₁ : ℂ) • (∑ k : Fin D, (P k ∘ₗ P k) ψ) + (α₂ : ℂ) • ((P i ∘ₗ P i) ψ))) :
    ‖⟪ψ, QuantumInformation.commutatorOp (X i) (P i) ψ⟫_ℂ‖ =
      ħ * (1 + α₁ * (∑ k : Fin D, QuantumInformation.expectationValue (P k ∘ₗ P k) ψ) +
        α₂ * QuantumInformation.expectationValue (P i ∘ₗ P i) ψ) := by
  have hinner_pk (k : Fin D) :
      ⟪ψ, (P k ∘ₗ P k) ψ⟫_ℂ = (QuantumInformation.expectationValue (P k ∘ₗ P k) ψ : ℂ) :=
    (QuantumInformation.coe_expectationValue_of_isSymmetric (isSymmetric_comp_self (hP k)) ψ).symm
  have hinner :
      ⟪ψ, QuantumInformation.commutatorOp (X i) (P i) ψ⟫_ℂ =
        Complex.I * ((ħ * (1 +
          α₁ * (∑ k : Fin D, QuantumInformation.expectationValue (P k ∘ₗ P k) ψ) +
          α₂ * QuantumInformation.expectationValue (P i ∘ₗ P i) ψ) : ℝ) : ℂ) := by
    rw [hcomm, inner_smul_right, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, hψ.inner_self_eq_one, inner_sum]
    simp_rw [hinner_pk]; push_cast; ring
  have hpos_rhs :
      0 ≤ ħ * (1 + α₁ * (∑ k : Fin D, QuantumInformation.expectationValue (P k ∘ₗ P k) ψ) +
        α₂ * QuantumInformation.expectationValue (P i ∘ₗ P i) ψ) :=
    mul_nonneg hħ (add_nonneg (add_nonneg zero_le_one (mul_nonneg hα₁
      (Finset.sum_nonneg fun k _ ↦ expectationValue_comp_self_nonneg (hP k) ψ)))
      (mul_nonneg hα₂ (expectationValue_comp_self_nonneg (hP i) ψ)))
  rw [hinner, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hpos_rhs]

/-- **Robertson–Schrödinger Variance Uncertainty (`GS_St.tex:89`)**:
exposes `QuantumInformation.heisenberg_variance_uncertainty` in the form
$(\Delta_\psi x)^2 (\Delta_\psi p)^2 \ge \frac{1}{4}|\langle \psi, [x, p]\psi \rangle|^2$. -/
theorem kmm_robertson_schrodinger_variance {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x p : H →ₗ[ℂ] H) (ψ : H) (hx : x.IsSymmetric)
    (hp : p.IsSymmetric) :
    (1 / 4 : ℝ) * ‖⟪ψ, QuantumInformation.commutatorOp x p ψ⟫_ℂ‖ ^ 2 ≤
      QuantumInformation.variance x ψ * QuantumInformation.variance p ψ :=
  QuantumInformation.heisenberg_variance_uncertainty hx hp

/-- **KMM Minimal Position Uncertainty (`GS_St.tex:89-93`)**:
under the KMM commutator on a normalized state `ψ` with isotropic momentum second moments,
$\sigma_\psi(x^i) \ge \hbar \sqrt{D\alpha_1 + \alpha_2}$. -/
theorem kmm_minimal_length {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : ℕ} (i : Fin D) {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    {X P : Fin D → (H →ₗ[ℂ] H)} (hX : (X i).IsSymmetric) (hP : ∀ k : Fin D, (P k).IsSymmetric)
    {ħ α₁ α₂ : ℝ} (hħ : 0 < ħ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hpos : 0 < (D : ℝ) * α₁ + α₂)
    (hcomm : QuantumInformation.commutatorOp (X i) (P i) ψ =
      (Complex.I * (ħ : ℂ)) •
        (ψ + (α₁ : ℂ) • (∑ k : Fin D, (P k ∘ₗ P k) ψ) + (α₂ : ℂ) • ((P i ∘ₗ P i) ψ)))
    (hiso : ∀ k : Fin D,
      QuantumInformation.variance (P i) ψ ≤
        QuantumInformation.expectationValue (P k ∘ₗ P k) ψ) :
    ħ * Real.sqrt ((D : ℝ) * α₁ + α₂) ≤ QuantumInformation.stdDev (X i) ψ := by
  have hnorm := kmm_commutator_norm_eq i hψ hP hħ.le hα₁ hα₂ hcomm
  have hsum : (D : ℝ) * QuantumInformation.variance (P i) ψ ≤
      ∑ k : Fin D, QuantumInformation.expectationValue (P k ∘ₗ P k) ψ := by
    calc (D : ℝ) * QuantumInformation.variance (P i) ψ
      _ = ∑ _k : Fin D, QuantumInformation.variance (P i) ψ := by simp [nsmul_eq_mul]
      _ ≤ ∑ k : Fin D, QuantumInformation.expectationValue (P k ∘ₗ P k) ψ :=
        Finset.sum_le_sum fun k _ ↦ hiso k
  have h1 : (D : ℝ) * α₁ * QuantumInformation.variance (P i) ψ ≤
      α₁ * ∑ k : Fin D, QuantumInformation.expectationValue (P k ∘ₗ P k) ψ := by
    calc (D : ℝ) * α₁ * QuantumInformation.variance (P i) ψ
      _ = α₁ * ((D : ℝ) * QuantumInformation.variance (P i) ψ) := by ring
      _ ≤ α₁ * ∑ k : Fin D, QuantumInformation.expectationValue (P k ∘ₗ P k) ψ :=
        mul_le_mul_of_nonneg_left hsum hα₁
  have h2 : α₂ * QuantumInformation.variance (P i) ψ ≤
      α₂ * QuantumInformation.expectationValue (P i ∘ₗ P i) ψ :=
    mul_le_mul_of_nonneg_left (hiso i) hα₂
  have hcomm_lb :
      ħ * (1 + ((D : ℝ) * α₁ + α₂) * QuantumInformation.stdDev (P i) ψ ^ 2) ≤
        ‖⟪ψ, QuantumInformation.commutatorOp (X i) (P i) ψ⟫_ℂ‖ := by
    rw [hnorm, QuantumInformation.stdDev_sq (P i) ψ]
    exact mul_le_mul_of_nonneg_left (by linarith) hħ.le
  have hheis := QuantumInformation.heisenberg_stdDev_uncertainty (ψ := ψ) hX (hP i)
  set σx := QuantumInformation.stdDev (X i) ψ
  set σp := QuantumInformation.stdDev (P i) ψ
  set a := (D : ℝ) * α₁ + α₂
  have hprod : (ħ / 2) * (1 + a * σp ^ 2) ≤ σx * σp := by linarith
  have hσp_pos : 0 < σp := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (QuantumInformation.stdDev_nonneg (P i) ψ)] at hprod
    nlinarith
  have hamgm : 2 * Real.sqrt a * σp ≤ 1 + a * σp ^ 2 := by
    have hsq : 0 ≤ (1 - Real.sqrt a * σp) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt a ^ 2 = a := Real.sq_sqrt hpos.le
    nlinarith
  exact le_of_mul_le_mul_right (by nlinarith) hσp_pos

/-- Corollary of `kmm_minimal_length` under zero-mean isotropic momentum variances. -/
theorem kmm_minimal_length_of_zero_mean_isotropic {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : ℕ} (i : Fin D) {ψ : H}
    (hψ : QuantumInformation.IsNormalizedState ψ) {X P : Fin D → (H →ₗ[ℂ] H)}
    (hX : (X i).IsSymmetric) (hP : ∀ k : Fin D, (P k).IsSymmetric)
    {ħ α₁ α₂ : ℝ} (hħ : 0 < ħ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hpos : 0 < (D : ℝ) * α₁ + α₂)
    (hcomm : QuantumInformation.commutatorOp (X i) (P i) ψ =
      (Complex.I * (ħ : ℂ)) •
        (ψ + (α₁ : ℂ) • (∑ k : Fin D, (P k ∘ₗ P k) ψ) + (α₂ : ℂ) • ((P i ∘ₗ P i) ψ)))
    (hiso : ∀ k : Fin D,
      QuantumInformation.expectationValue (P k) ψ = 0 ∧
        QuantumInformation.variance (P k) ψ = QuantumInformation.variance (P i) ψ) :
    ħ * Real.sqrt ((D : ℝ) * α₁ + α₂) ≤ QuantumInformation.stdDev (X i) ψ :=
  kmm_minimal_length i hψ hX hP hħ hα₁ hα₂ hpos hcomm
    (fun k ↦ (isotropic_secondMoment_of_zero_mean_eq_variance i hψ hP hiso k).ge)

/-- **Tightness of KMM Minimal Length (`GS_St.tex:93`)**:
when isotropy and the Heisenberg inequality are equalities and
$\sigma_\psi(p^i) = (D\alpha_1 + \alpha_2)^{-1/2}$,
$\sigma_\psi(x^i) = \hbar\sqrt{D\alpha_1+\alpha_2}$. -/
theorem kmm_minimal_length_tight {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : ℕ} (i : Fin D) {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ)
    {X P : Fin D → (H →ₗ[ℂ] H)} (hP : ∀ k : Fin D, (P k).IsSymmetric)
    {ħ α₁ α₂ : ℝ} (hħ : 0 < ħ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hpos : 0 < (D : ℝ) * α₁ + α₂)
    (hcomm : QuantumInformation.commutatorOp (X i) (P i) ψ =
      (Complex.I * (ħ : ℂ)) •
        (ψ + (α₁ : ℂ) • (∑ k : Fin D, (P k ∘ₗ P k) ψ) + (α₂ : ℂ) • ((P i ∘ₗ P i) ψ)))
    (hiso_eq : ∀ k : Fin D,
      QuantumInformation.expectationValue (P k ∘ₗ P k) ψ = QuantumInformation.variance (P i) ψ)
    (hheis_eq : QuantumInformation.stdDev (X i) ψ * QuantumInformation.stdDev (P i) ψ =
      (1 / 2 : ℝ) * ‖⟪ψ, QuantumInformation.commutatorOp (X i) (P i) ψ⟫_ℂ‖)
    (hstdP : QuantumInformation.stdDev (P i) ψ = ((D : ℝ) * α₁ + α₂) ^ (-(1 / 2 : ℝ))) :
    QuantumInformation.stdDev (X i) ψ = ħ * Real.sqrt ((D : ℝ) * α₁ + α₂) := by
  set a := (D : ℝ) * α₁ + α₂
  have hnorm := kmm_commutator_norm_eq i hψ hP hħ.le hα₁ hα₂ hcomm
  have hsum : ∑ k : Fin D, QuantumInformation.expectationValue (P k ∘ₗ P k) ψ =
      (D : ℝ) * QuantumInformation.variance (P i) ψ := by
    simp_rw [hiso_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar : QuantumInformation.variance (P i) ψ = a⁻¹ := by
    rw [← QuantumInformation.stdDev_sq, hstdP, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num; rw [Real.rpow_neg_one]
  have hnorm_val : ‖⟪ψ, QuantumInformation.commutatorOp (X i) (P i) ψ⟫_ℂ‖ = 2 * ħ := by
    rw [hnorm, hsum, hiso_eq i, hvar]
    calc ħ * (1 + α₁ * ((D : ℝ) * a⁻¹) + α₂ * a⁻¹) = ħ * (1 + a * a⁻¹) := by ring
      _ = 2 * ħ := by rw [mul_inv_cancel₀ hpos.ne']; ring
  have hstdP_inv : QuantumInformation.stdDev (P i) ψ = (Real.sqrt a)⁻¹ := by
    rw [hstdP, Real.sqrt_eq_rpow, Real.rpow_neg hpos.le]
  rw [hnorm_val, hstdP_inv] at hheis_eq
  calc QuantumInformation.stdDev (X i) ψ
    _ = (QuantumInformation.stdDev (X i) ψ * (Real.sqrt a)⁻¹) * Real.sqrt a := by
      rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', mul_one]
    _ = ((1 / 2 : ℝ) * (2 * ħ)) * Real.sqrt a := by rw [hheis_eq]
    _ = ħ * Real.sqrt a := by ring

private def pauliX2 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun ψ := WithLp.toLp 2 fun i ↦ if i = 0 then ψ 1 else ψ 0
  map_add' x y := by ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c x := by
    ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

private def pauliY2 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun ψ := WithLp.toLp 2 fun i ↦ if i = 0 then -Complex.I * ψ 1 else Complex.I * ψ 0
  map_add' x y := by ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

private lemma pauliX2_apply (ψ : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (pauliX2 ψ).ofLp i = if i = 0 then ψ.ofLp 1 else ψ.ofLp 0 := rfl

private lemma pauliY2_apply (ψ : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (pauliY2 ψ).ofLp i = if i = 0 then -Complex.I * ψ.ofLp 1 else Complex.I * ψ.ofLp 0 := rfl

private lemma pauliX2_isSymmetric : pauliX2.IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, pauliX2_apply,
    Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  ring

private lemma pauliY2_isSymmetric : pauliY2.IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, pauliY2_apply,
    Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, map_mul, map_neg, Complex.conj_I,
    neg_neg]
  ring

private noncomputable def ket0 : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℂ)

private lemma ket0_apply (i : Fin 2) : ket0 i = if i = 0 then 1 else 0 := by
  simp [ket0]

private lemma pauliX2_sq_ket0 : (pauliX2 ∘ₗ pauliX2) ket0 = ket0 := by
  ext i; fin_cases i <;> simp [pauliX2]

private lemma commutatorOp_smul_smul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c d : ℂ) (A B : H →ₗ[ℂ] H) (ψ : H) :
    QuantumInformation.commutatorOp (c • A) (d • B) ψ =
      (c * d) • QuantumInformation.commutatorOp A B ψ := by
  simp only [QuantumInformation.commutatorOp_apply, LinearMap.smul_apply, map_smul, smul_smul,
    mul_comm d c, smul_sub]

private lemma commutatorOp_pauliY2_pauliX2_ket0 :
    QuantumInformation.commutatorOp pauliY2 pauliX2 ket0 = ((-2 : ℂ) * Complex.I) • ket0 := by
  ext i
  fin_cases i <;> simp [QuantumInformation.commutatorOp_apply, pauliY2, pauliX2, ket0_apply]
  ring

private lemma stdDev_smul_pauliX2_ket0 (r : ℝ) :
    QuantumInformation.stdDev ((r : ℂ) • pauliX2) ket0 = |r| := by
  have hexp : QuantumInformation.expectationValue pauliX2 ket0 = 0 := by
    rw [QuantumInformation.expectationValue_apply, ket0, EuclideanSpace.inner_single_left,
      map_one, one_mul]
    simp [pauliX2]
  have hnorm : ‖pauliX2 ket0‖ = 1 := by
    have hsq : ‖pauliX2 ket0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [pauliX2, ket0_apply]
    nlinarith [norm_nonneg (pauliX2 ket0)]
  rw [QuantumInformation.stdDev_real_smul, QuantumInformation.stdDev_apply,
    QuantumInformation.deviationOp_apply, hexp, Complex.ofReal_zero, zero_smul, sub_zero,
    hnorm, mul_one]

private lemma stdDev_smul_pauliY2_ket0 (r : ℝ) :
    QuantumInformation.stdDev ((r : ℂ) • pauliY2) ket0 = |r| := by
  have hexp : QuantumInformation.expectationValue pauliY2 ket0 = 0 := by
    rw [QuantumInformation.expectationValue_apply, ket0, EuclideanSpace.inner_single_left,
      map_one, one_mul]
    simp [pauliY2]
  have hnorm : ‖pauliY2 ket0‖ = 1 := by
    have hsq : ‖pauliY2 ket0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [pauliY2, ket0_apply]
    nlinarith [norm_nonneg (pauliY2 ket0)]
  rw [QuantumInformation.stdDev_real_smul, QuantumInformation.stdDev_apply,
    QuantumInformation.deviationOp_apply, hexp, Complex.ofReal_zero, zero_smul, sub_zero,
    hnorm, mul_one]

/-- Concrete realization of `kmm_minimal_length_tight` in `EuclideanSpace ℂ (Fin 2)` for every
`D ≥ 1`, `ħ > 0`, and `α₁, α₂ : ℝ` with `D * α₁ + α₂ > 0` (in particular `α₁ ≥ 0, α₂ ≥ 0`). -/
theorem exists_kmm_minimal_length_tight {D : ℕ} (i : Fin D) {ħ α₁ α₂ : ℝ} (hħ : 0 < ħ)
    (hpos : 0 < (D : ℝ) * α₁ + α₂) :
    ∃ (ψ : EuclideanSpace ℂ (Fin 2))
      (X P : Fin D → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))),
      QuantumInformation.IsNormalizedState ψ ∧
      (∀ k : Fin D, (X k).IsSymmetric ∧ (P k).IsSymmetric) ∧
      (∀ k : Fin D, QuantumInformation.commutatorOp (X k) (P k) ψ =
        (Complex.I * (ħ : ℂ)) •
          (ψ + (α₁ : ℂ) • (∑ m : Fin D, (P m ∘ₗ P m) ψ) + (α₂ : ℂ) • ((P k ∘ₗ P k) ψ))) ∧
      (∀ k : Fin D, QuantumInformation.expectationValue (P k) ψ = 0 ∧
        QuantumInformation.variance (P k) ψ = QuantumInformation.variance (P i) ψ) ∧
      QuantumInformation.stdDev (P i) ψ = ((D : ℝ) * α₁ + α₂) ^ (-(1 / 2 : ℝ)) ∧
      QuantumInformation.stdDev (X i) ψ = ħ * Real.sqrt ((D : ℝ) * α₁ + α₂) := by
  set a := (D : ℝ) * α₁ + α₂
  set p := a ^ (-(1 / 2 : ℝ))
  set x := -(ħ * Real.sqrt a)
  refine ⟨ket0, fun _ ↦ (x : ℂ) • pauliY2, fun _ ↦ (p : ℂ) • pauliX2,
    QuantumInformation.isNormalizedState_single_one_fin_two, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨isSymmetric_ofReal_smul x pauliY2_isSymmetric,
      isSymmetric_ofReal_smul p pauliX2_isSymmetric⟩
  · intro k
    have hp_sq : (p : ℂ) * (p : ℂ) = ((a⁻¹ : ℝ) : ℂ) := by
      have hp2 : p ^ 2 = a⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num; rw [Real.rpow_neg_one]
      rw [← sq, ← Complex.ofReal_pow, hp2]
    have hcomp :
        (((p : ℂ) • pauliX2) ∘ₗ ((p : ℂ) • pauliX2)) ket0 = ((a⁻¹ : ℝ) : ℂ) • ket0 := by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
      rw [← LinearMap.comp_apply, pauliX2_sq_ket0, hp_sq]
    have hxp : (x : ℂ) * (p : ℂ) * (-2 * Complex.I) = ((2 * ħ : ℝ) : ℂ) * Complex.I := by
      have hsqrt : Real.sqrt a * p = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]; norm_num
      have hxpr : x * p = -ħ := by dsimp [x]; rw [neg_mul, mul_assoc, hsqrt, mul_one]
      rw [show (x : ℂ) * (p : ℂ) * (-2 * Complex.I) = ((x * p : ℝ) : ℂ) * (-2 * Complex.I) by
        push_cast; rfl, hxpr]
      push_cast; ring
    have hcomm_lhs :
        QuantumInformation.commutatorOp ((x : ℂ) • pauliY2) ((p : ℂ) • pauliX2) ket0 =
          (((2 * ħ : ℝ) : ℂ) * Complex.I) • ket0 := by
      rw [commutatorOp_smul_smul, commutatorOp_pauliY2_pauliX2_ket0, smul_smul, hxp]
    rw [hcomm_lhs]; dsimp only; simp_rw [hcomp]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    simp only [smul_add, smul_smul]
    have hc : (((2 * ħ : ℝ) : ℂ) * Complex.I) = Complex.I * (ħ : ℂ) +
        Complex.I * (ħ : ℂ) * ((α₁ : ℂ) * ((D : ℂ) * ((a⁻¹ : ℝ) : ℂ))) +
        Complex.I * (ħ : ℂ) * ((α₂ : ℂ) * ((a⁻¹ : ℝ) : ℂ)) := by
      have hr : (1 : ℝ) + α₁ * ((D : ℝ) * a⁻¹) + α₂ * a⁻¹ = 2 := by
        rw [show (1 : ℝ) + α₁ * ((D : ℝ) * a⁻¹) + α₂ * a⁻¹ = 1 + a * a⁻¹ by ring,
          mul_inv_cancel₀ hpos.ne']; norm_num
      have h2 : (2 : ℂ) = 1 + (α₁ : ℂ) * ((D : ℂ) * ((a⁻¹ : ℝ) : ℂ)) +
          (α₂ : ℂ) * ((a⁻¹ : ℝ) : ℂ) := by exact_mod_cast hr.symm
      rw [show (((2 * ħ : ℝ) : ℂ) * Complex.I) = (Complex.I * (ħ : ℂ)) * 2 by push_cast; ring, h2]
      ring
    rw [hc]; module
  · intro k; refine ⟨?_, rfl⟩
    rw [QuantumInformation.expectationValue_real_smul, QuantumInformation.expectationValue_apply,
      ket0, EuclideanSpace.inner_single_left, map_one, one_mul]
    simp [pauliX2]
  · rw [stdDev_smul_pauliX2_ket0, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  · rw [stdDev_smul_pauliY2_ket0, abs_neg, abs_of_pos (mul_pos hħ (Real.sqrt_pos.mpr hpos))]

/-- Concrete 2D witness (`EuclideanSpace ℂ (Fin 2)`) showing that when isotropy is dropped for
`2 ≤ D` (`0 < ħ`, `0 < α₁`, `0 ≤ α₂`), the KMM commutator holds for all `k : Fin D` and
`[P k, P m] = 0` while `stdDev (X i) ψ < ħ * Real.sqrt (D * α₁ + α₂)`. -/
theorem exists_kmm_strict_reduction_of_nonisotropic {D : ℕ} (hD : 2 ≤ D) (i : Fin D)
    {ħ α₁ α₂ : ℝ} (hħ : 0 < ħ) (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) :
    ∃ (ψ : EuclideanSpace ℂ (Fin 2))
      (X P : Fin D → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))),
      QuantumInformation.IsNormalizedState ψ ∧
      (∀ k : Fin D, (X k).IsSymmetric ∧ (P k).IsSymmetric) ∧
      (∀ k : Fin D, QuantumInformation.commutatorOp (X k) (P k) ψ =
        (Complex.I * (ħ : ℂ)) •
          (ψ + (α₁ : ℂ) • (∑ m : Fin D, (P m ∘ₗ P m) ψ) + (α₂ : ℂ) • ((P k ∘ₗ P k) ψ))) ∧
      (∀ k m : Fin D, QuantumInformation.commutatorOp (P k) (P m) = 0) ∧
      QuantumInformation.stdDev (X i) ψ < ħ * Real.sqrt ((D : ℝ) * α₁ + α₂) := by
  have hD0 : 0 < D := lt_of_lt_of_le (by decide : 0 < 2) hD
  set a' := α₁ + α₂
  have ha' : 0 < a' := add_pos_of_pos_of_nonneg hα₁ hα₂
  set a := (D : ℝ) * α₁ + α₂
  have hD_gt_one : (1 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hD)
  have ha_gt : a' < a := by nlinarith
  have ha : 0 < a := lt_trans ha' ha_gt
  set r := a / a'
  have hr_gt : 1 < r := (one_lt_div ha').mpr ha_gt
  have hsqrt_r : 1 < Real.sqrt r := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hr_gt
  set u0 := a'⁻¹
  set u1 := (Real.sqrt r - 1) / (((D : ℝ) - 1) * α₁)
  have hu0 : 0 < u0 := inv_pos.mpr ha'
  have hDm1 : 0 < (D : ℝ) - 1 := by linarith
  have hu1 : 0 < u1 := div_pos (sub_pos.mpr hsqrt_r) (mul_pos hDm1 hα₁)
  let pVal (k : Fin D) : ℝ := if k = i then Real.sqrt u0 else Real.sqrt u1
  let S : ℝ := 1 + α₁ * (u0 + ((D : ℝ) - 1) * u1)
  let xVal (k : Fin D) : ℝ := -(ħ * (S + α₂ * (if k = i then u0 else u1)) / (2 * pVal k))
  let P : Fin D → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun k ↦ (pVal k : ℂ) • pauliX2
  let X : Fin D → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun k ↦ (xVal k : ℂ) • pauliY2
  refine ⟨ket0, X, P, QuantumInformation.isNormalizedState_single_one_fin_two, ?_, ?_, ?_, ?_⟩
  · intro k; exact ⟨isSymmetric_ofReal_smul (xVal k) pauliY2_isSymmetric,
      isSymmetric_ofReal_smul (pVal k) pauliX2_isSymmetric⟩
  · intro k
    have hpVal_sq (m : Fin D) : (pVal m : ℂ) * (pVal m : ℂ) =
        ((if m = i then u0 else u1 : ℝ) : ℂ) := by
      dsimp [pVal]; split_ifs
      · rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt hu0.le]
      · rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt hu1.le]
    have hcomp (m : Fin D) :
        (P m ∘ₗ P m) ket0 = ((if m = i then u0 else u1 : ℝ) : ℂ) • ket0 := by
      change (((pVal m : ℂ) • pauliX2) ∘ₗ ((pVal m : ℂ) • pauliX2)) ket0 = _
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul,
        ← LinearMap.comp_apply, pauliX2_sq_ket0, hpVal_sq]
    have hsum_real : (∑ m : Fin D, if m = i then u0 else u1) = u0 + ((D : ℝ) - 1) * u1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Finset.sum_congr rfl fun m hm ↦
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hm)),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hD0, Nat.cast_one]
    have hpVal_pos : 0 < pVal k := by
      dsimp [pVal]; split_ifs; exacts [Real.sqrt_pos.mpr hu0, Real.sqrt_pos.mpr hu1]
    have hxp : (xVal k : ℂ) * (pVal k : ℂ) * (-2 * Complex.I) =
        ((ħ * (S + α₂ * (if k = i then u0 else u1)) : ℝ) : ℂ) * Complex.I := by
      have hxpr : xVal k * pVal k * (-2) = ħ * (S + α₂ * (if k = i then u0 else u1)) := by
        dsimp [xVal]; field_simp [hpVal_pos.ne']
      calc (xVal k : ℂ) * (pVal k : ℂ) * (-2 * Complex.I)
        _ = ((xVal k * pVal k * (-2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = _ := by rw [hxpr]
    have hcomm_lhs : QuantumInformation.commutatorOp (X k) (P k) ket0 =
        (((ħ * (S + α₂ * (if k = i then u0 else u1)) : ℝ) : ℂ) * Complex.I) • ket0 := by
      change QuantumInformation.commutatorOp ((xVal k : ℂ) • pauliY2)
          ((pVal k : ℂ) • pauliX2) ket0 = _
      rw [commutatorOp_smul_smul, commutatorOp_pauliY2_pauliX2_ket0, smul_smul, hxp]
    rw [hcomm_lhs]
    simp_rw [hcomp, ← Finset.sum_smul]
    rw [← Complex.ofReal_sum, hsum_real]
    simp only [smul_add, smul_smul]
    rw [show (((ħ * (S + α₂ * if k = i then u0 else u1) : ℝ) : ℂ) * Complex.I) =
        Complex.I * (ħ : ℂ) +
          Complex.I * (ħ : ℂ) * ((α₁ : ℂ) * ((u0 + ((D : ℝ) - 1) * u1 : ℝ) : ℂ)) +
          Complex.I * (ħ : ℂ) * ((α₂ : ℂ) * ((if k = i then u0 else u1 : ℝ) : ℂ)) by
      dsimp [S]; push_cast; ring]
    module
  · intro k m; ext v
    simp only [QuantumInformation.commutatorOp_apply, LinearMap.zero_apply, P,
      LinearMap.smul_apply, map_smul]
    rw [smul_smul, smul_smul, mul_comm (pVal k : ℂ) (pVal m : ℂ), sub_self]
  · have hstd : QuantumInformation.stdDev (X i) ket0 = |xVal i| :=
      stdDev_smul_pauliY2_ket0 (xVal i)
    have hx0_neg : xVal i < 0 := by
      dsimp [xVal, S, pVal]
      have hnum : 0 < ħ * (1 + α₁ * (u0 + ((D : ℝ) - 1) * u1) + α₂ * u0) := by positivity
      simpa using neg_neg_of_pos (div_pos hnum (mul_pos two_pos (Real.sqrt_pos.mpr hu0)))
    have hval : |xVal i| = ħ * Real.sqrt a' * ((Real.sqrt r + 1) / 2) := by
      rw [abs_of_neg hx0_neg]; dsimp [xVal, S, pVal]; simp only [ite_true, neg_neg]
      have hS0 : 1 + α₁ * (u0 + ((D : ℝ) - 1) * u1) + α₂ * u0 = Real.sqrt r + 1 := by
        have h1 : (α₁ + α₂) * u0 = 1 := mul_inv_cancel₀ ha'.ne'
        have h2 : ((D : ℝ) - 1) * α₁ * u1 = Real.sqrt r - 1 := by
          dsimp [u1]; exact mul_div_cancel₀ _ (mul_pos hDm1 hα₁).ne'
        linarith
      have hinv_sqrt : (Real.sqrt u0)⁻¹ = Real.sqrt a' := by
        dsimp [u0]; rw [Real.sqrt_inv, inv_inv]
      rw [hS0, div_eq_mul_inv, mul_inv, hinv_sqrt]; ring
    have hprod_lt : ħ * Real.sqrt a' * ((Real.sqrt r + 1) / 2) < ħ * Real.sqrt a' * Real.sqrt r :=
      mul_lt_mul_of_pos_left (by linarith) (mul_pos hħ (Real.sqrt_pos.mpr ha'))
    have hsqrt_prod : Real.sqrt a' * Real.sqrt r = Real.sqrt a := by
      rw [← Real.sqrt_mul ha'.le]; congr 1; dsimp [r]; exact mul_div_cancel₀ a ha'.ne'
    rw [hstd, hval]
    calc ħ * Real.sqrt a' * ((Real.sqrt r + 1) / 2)
      _ < ħ * Real.sqrt a' * Real.sqrt r := hprod_lt
      _ = ħ * Real.sqrt a := by rw [mul_assoc, hsqrt_prod]

/-- Concrete 2D specialization (`D = 2`, `ħ = 1`, `α₁ = 1`, `α₂ = 0`) showing
`stdDev (X 0) ψ = 9 / 8 < Real.sqrt 2` when isotropy is dropped. -/
theorem exists_kmm_strict_reduction_dim_two :
    ∃ (ψ : EuclideanSpace ℂ (Fin 2))
      (X P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))),
      QuantumInformation.IsNormalizedState ψ ∧
      (∀ k : Fin 2, (X k).IsSymmetric ∧ (P k).IsSymmetric) ∧
      (∀ k : Fin 2, QuantumInformation.commutatorOp (X k) (P k) ψ =
        Complex.I • (ψ + (∑ m : Fin 2, (P m ∘ₗ P m) ψ))) ∧
      (∀ k m : Fin 2, QuantumInformation.commutatorOp (P k) (P m) = 0) ∧
      QuantumInformation.stdDev (X 0) ψ = (9 / 8 : ℝ) ∧
      QuantumInformation.stdDev (X 0) ψ < Real.sqrt 2 := by
  let P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun k ↦ if k = 0 then pauliX2 else ((1 / 2 : ℝ) : ℂ) • pauliX2
  let X : Fin 2 → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun k ↦ if k = 0 then ((-(9 / 8 : ℝ) : ℝ) : ℂ) • pauliY2
      else ((-(9 / 4 : ℝ) : ℝ) : ℂ) • pauliY2
  refine ⟨ket0, X, P, QuantumInformation.isNormalizedState_single_one_fin_two, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · exact ⟨isSymmetric_ofReal_smul (-(9 / 8)) pauliY2_isSymmetric, pauliX2_isSymmetric⟩
    · exact ⟨isSymmetric_ofReal_smul (-(9 / 4)) pauliY2_isSymmetric,
        isSymmetric_ofReal_smul (1 / 2) pauliX2_isSymmetric⟩
  · intro k
    have hP0 : (P 0 ∘ₗ P 0) ket0 = ket0 := pauliX2_sq_ket0
    have hP1 : (P 1 ∘ₗ P 1) ket0 = ((1 / 4 : ℝ) : ℂ) • ket0 := by
      change ((((1 / 2 : ℝ) : ℂ) • pauliX2) ∘ₗ (((1 / 2 : ℝ) : ℂ) • pauliX2)) ket0 = _
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
      rw [← LinearMap.comp_apply, pauliX2_sq_ket0]; congr 1; norm_num
    have hsum : ket0 + ∑ m : Fin 2, (P m ∘ₗ P m) ket0 = ((9 / 4 : ℝ) : ℂ) • ket0 := by
      rw [Fin.sum_univ_two, hP0, hP1]; push_cast; module
    rw [hsum, smul_smul]
    fin_cases k
    · change QuantumInformation.commutatorOp (((-(9 / 8 : ℝ) : ℝ) : ℂ) • pauliY2)
          pauliX2 ket0 = _
      rw [← one_smul ℂ pauliX2, commutatorOp_smul_smul, commutatorOp_pauliY2_pauliX2_ket0,
        smul_smul]
      congr 1; push_cast; ring
    · change QuantumInformation.commutatorOp (((-(9 / 4 : ℝ) : ℝ) : ℂ) • pauliY2)
          (((1 / 2 : ℝ) : ℂ) • pauliX2) ket0 = _
      rw [commutatorOp_smul_smul, commutatorOp_pauliY2_pauliX2_ket0, smul_smul]
      congr 1; push_cast; ring
  · intro k m; ext v; fin_cases k <;> fin_cases m <;> simp [P]
  · change QuantumInformation.stdDev (((-(9 / 8 : ℝ) : ℝ) : ℂ) • pauliY2) ket0 = (9 / 8 : ℝ)
    rw [stdDev_smul_pauliY2_ket0]; norm_num
  · change QuantumInformation.stdDev (((-(9 / 8 : ℝ) : ℝ) : ℂ) • pauliY2) ket0 < Real.sqrt 2
    rw [stdDev_smul_pauliY2_ket0]
    have hlt : ((9 / 8 : ℝ) ^ 2) < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]

end KMMMinimalLength

end

end Papers.arxiv_2505_12985

end
