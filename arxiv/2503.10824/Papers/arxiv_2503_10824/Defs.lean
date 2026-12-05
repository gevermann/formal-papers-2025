module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Igor Pontes Duff, Pawan
   Goyal, Peter Benner, "On the representation of energy-preserving quadratic operators with
   application to Operator Inference", arXiv:2503.10824, https://arxiv.org/abs/2503.10824.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Energy-Preserving Quadratic Operators

This module establishes the foundational definitions and entry-level characterizations for
finite-dimensional quadratic operators `H : Matrix (Fin n) (Fin n × Fin n) R` (representing
`H ∈ R^{n × n²}` partitioned into `n` sub-matrices `[H₁, …, Hₙ]` with `(j, k)`-entry of `Hᵢ`
given by `H j (i, k)`).

## Main declarations

- `subMatrix`: the `i`-th `n × n` sub-matrix `Hᵢ` of `H : Matrix (Fin n) (Fin n × Fin n) R`.
- `quadApply`: evaluation of the quadratic term `H (x ⊗ x)` on `x : Fin n → R`, together with
  `quadApply_eq_kronecker` identifying it with matrix multiplication by `col x ⊗ₖ col x`.
- `IsEnergyPreserving` and `IsCyclicSumZero`: energy preservation `xᵀ H (x ⊗ x) = 0` for all
  `x` and its six-term cyclic symmetry characterization `isEnergyPreserving_iff_isCyclicSumZero`.
- `IsQuadEquiv`: quadratic equivalence `H (x ⊗ x) = H' (x ⊗ x)` for all `x` and its
  dual-permutation characterization `isQuadEquiv_iff_dualPerm`.
- `HasSkewSymmetricBlocks` and `HasRowSkewSymmetricBlocks`: block skew-symmetry `Hᵢᵀ = -Hᵢ` and
  row-wise skew-symmetry `h_{i_{k,j}} = -h_{k_{i,j}}`, both implying `IsEnergyPreserving`.
- `FreeTriple`: strictly increasing index triples `i < j < k` in `Fin n` parameterizing the
  `Nat.choose n 3 = (n³ - 3n² + 2n) / 6` free entries of a skew-symmetric representation.

## Source correspondence

- `example.tex` (`arXiv:2503.10824`), Section 2:
  sub-matrix decomposition `\eqref{sub-matrices}`, cyclic energy-preservation condition
  `\eqref{energy}`, kinetic energy preservation `\eqref{energy_pres}`, quadratic equivalence
  `\eqref{equiv}`–`\eqref{dualperm}`, block skew-symmetry `\eqref{skew}`–`\eqref{skew1}`,
  row-wise skew-symmetry `\eqref{fact2}`, and free parameter count `n³/6 - n²/2 + n/3`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2503_10824

section SubMatrixAndQuadApply

variable {n : ℕ} {R : Type*}

/-- The `i`-th `n × n` sub-matrix `Hᵢ` of `H : Matrix (Fin n) (Fin n × Fin n) R`, with
`(j, k)`-entry `H j (i, k)` corresponding to `h_{i_{j,k}}` in `\eqref{sub-matrices}`. -/
@[expose] def subMatrix (H : Matrix (Fin n) (Fin n × Fin n) R) (i : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k ↦ H j (i, k)

/-- Definitional unfolding of `subMatrix`. -/
theorem subMatrix_def (H : Matrix (Fin n) (Fin n × Fin n) R) (i : Fin n) :
    subMatrix H i = Matrix.of fun j k ↦ H j (i, k) := rfl

/-- Entry access for `subMatrix H i`. -/
@[simp]
theorem subMatrix_apply (H : Matrix (Fin n) (Fin n × Fin n) R) (i j k : Fin n) :
    subMatrix H i j k = H j (i, k) := rfl

/-- Evaluation of the quadratic operator `H : Matrix (Fin n) (Fin n × Fin n) R` on `x ⊗ x`,
whose `j`-th component is `∑ i, ∑ k, H j (i, k) * (x i * x k)`. -/
@[expose] def quadApply [Mul R] [AddCommMonoid R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) (x : Fin n → R) : Fin n → R :=
  fun j ↦ ∑ i : Fin n, ∑ k : Fin n, H j (i, k) * (x i * x k)

/-- Definitional unfolding of `quadApply`. -/
theorem quadApply_def [Mul R] [AddCommMonoid R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) (x : Fin n → R) :
    quadApply H x = fun j ↦ ∑ i : Fin n, ∑ k : Fin n, H j (i, k) * (x i * x k) := rfl

/-- Componentwise formula for `quadApply H x`. -/
@[simp]
theorem quadApply_apply [Mul R] [AddCommMonoid R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) (x : Fin n → R) (j : Fin n) :
    quadApply H x j = ∑ i : Fin n, ∑ k : Fin n, H j (i, k) * (x i * x k) := rfl

/-- `quadApply H x` coincides with matrix multiplication of `H` by the Kronecker product
`(Matrix.replicateCol (Fin 1) x) ⊗ₖ (Matrix.replicateCol (Fin 1) x)`. -/
theorem quadApply_eq_kronecker [NonUnitalNonAssocSemiring R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) (x : Fin n → R) (j : Fin n) :
    quadApply H x j =
      (H * (Matrix.replicateCol (Fin 1) x ⊗ₖ Matrix.replicateCol (Fin 1) x)) j (0, 0) := by
  simp [quadApply_apply, Matrix.mul_apply, Fintype.sum_prod_type]

end SubMatrixAndQuadApply

section EnergyPreservation

variable {n : ℕ} {R : Type*}

/-- A quadratic operator `H` is *energy-preserving* (`\eqref{energy_pres}`) if
`xᵀ H (x ⊗ x) = 0` for every state vector `x : Fin n → R`. -/
def IsEnergyPreserving [Mul R] [AddCommMonoid R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) : Prop :=
  ∀ x : Fin n → R, ∑ j : Fin n, x j * quadApply H x j = 0

/-- Definitional unfolding of `IsEnergyPreserving`. -/
theorem isEnergyPreserving_def [Mul R] [AddCommMonoid R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) :
    IsEnergyPreserving H ↔ ∀ x : Fin n → R, ∑ j : Fin n, x j * quadApply H x j = 0 :=
  Iff.rfl

/-- Six-term cyclic sum symmetry `\eqref{energy}` on the entries `h_{i_{j,k}} = H j (i, k)`. -/
def IsCyclicSumZero [AddCommMonoid R] (H : Matrix (Fin n) (Fin n × Fin n) R) : Prop :=
  ∀ i j k : Fin n,
    H j (i, k) + H k (i, j) + H i (j, k) + H k (j, i) + H i (k, j) + H j (k, i) = 0

/-- Definitional unfolding of `IsCyclicSumZero`. -/
theorem isCyclicSumZero_def [AddCommMonoid R] (H : Matrix (Fin n) (Fin n × Fin n) R) :
    IsCyclicSumZero H ↔
      ∀ i j k : Fin n,
        H j (i, k) + H k (i, j) + H i (j, k) + H k (j, i) + H i (k, j) + H j (k, i) = 0 :=
  Iff.rfl

private def basisVec [Zero R] [One R] (i : Fin n) : Fin n → R :=
  Pi.single i 1

private lemma basisVec_apply_self [Zero R] [One R] (i : Fin n) :
    basisVec (R := R) i i = 1 := by
  simp [basisVec]

private lemma basisVec_apply_ne [Zero R] [One R] {i a : Fin n} (h : a ≠ i) :
    basisVec (R := R) i a = 0 := by
  simp [basisVec, h]

private lemma energy_cubic_sum [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (x : Fin n → R) :
    (∑ j : Fin n, x j * quadApply H x j) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, H b (a, c) * (x a * x b * x c) := by
  simp only [quadApply_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  ring

private lemma trilinear_polarization [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (u v w : Fin n → R) :
    let P : (Fin n → R) → R := fun x ↦ ∑ j : Fin n, x j * quadApply H x j
    P (u + v + w) - P (u + v) - P (u + w) - P (v + w) + P u + P v + P w =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        H b (a, c) * (u a * v b * w c + u a * w b * v c + v a * u b * w c +
          v a * w b * u c + w a * u b * v c + w a * v b * u c) := by
  intro P
  simp only [P, energy_cubic_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp [Pi.add_apply]
  ring

private lemma single_triple_sum [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (p q r : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      H b (a, c) * (basisVec p a * basisVec q b * basisVec r c)) = H q (p, r) := by
  have hc : ∀ a b : Fin n,
      (∑ c : Fin n, H b (a, c) * (basisVec p a * basisVec q b * basisVec r c)) =
        H b (a, r) * (basisVec p a * basisVec q b) := by
    intro a b
    rw [Finset.sum_eq_single r]
    · rw [basisVec_apply_self, mul_one]
    · intro c _ hcr
      rw [basisVec_apply_ne hcr, mul_zero, mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp_rw [hc]
  have hb : ∀ a : Fin n,
      (∑ b : Fin n, H b (a, r) * (basisVec p a * basisVec q b)) = H q (a, r) * basisVec p a := by
    intro a
    rw [Finset.sum_eq_single q]
    · rw [basisVec_apply_self, mul_one]
    · intro b _ hbq
      rw [basisVec_apply_ne hbq, mul_zero, mul_zero]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  simp_rw [hb]
  rw [Finset.sum_eq_single p]
  · rw [basisVec_apply_self, mul_one]
  · intro a _ hap
    rw [basisVec_apply_ne hap, mul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma basis_polarization_eq_cyclic [CommRing R]
    (H : Matrix (Fin n) (Fin n × Fin n) R) (i j k : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      H b (a, c) *
        (basisVec i a * basisVec j b * basisVec k c +
         basisVec i a * basisVec k b * basisVec j c +
         basisVec j a * basisVec i b * basisVec k c +
         basisVec j a * basisVec k b * basisVec i c +
         basisVec k a * basisVec i b * basisVec j c +
         basisVec k a * basisVec j b * basisVec i c)) =
      H j (i, k) + H k (i, j) + H i (j, k) + H k (j, i) + H i (k, j) + H j (k, i) := by
  simp_rw [mul_add, Finset.sum_add_distrib, single_triple_sum]

/-- Energy preservation `\eqref{energy_pres}` implies six-term cyclic sum symmetry
`\eqref{energy}` over any commutative ring via cubic polarization. -/
theorem IsEnergyPreserving.isCyclicSumZero [CommRing R]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : IsEnergyPreserving H) :
    IsCyclicSumZero H := by
  intro i j k
  have hpol := trilinear_polarization H (basisVec i) (basisVec j) (basisVec k)
  rw [basis_polarization_eq_cyclic] at hpol
  dsimp only at hpol
  rw [hH _, hH _, hH _, hH _, hH _, hH _, hH _] at hpol
  simpa using hpol.symm

/-- Six-term cyclic sum symmetry `\eqref{energy}` implies energy preservation
`\eqref{energy_pres}` over any commutative domain with `6 ≠ 0` (in particular over `ℝ`). -/
theorem IsCyclicSumZero.isEnergyPreserving [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : IsCyclicSumZero H) :
    IsEnergyPreserving H := by
  intro x
  let S : R := ∑ j : Fin n, x j * quadApply H x j
  have h1 :
      S = ∑ t : Fin n × Fin n × Fin n, H t.2.1 (t.1, t.2.2) * (x t.1 * x t.2.1 * x t.2.2) := by
    rw [show S = ∑ j : Fin n, x j * quadApply H x j from rfl, energy_cubic_sum]
    simp only [Fintype.sum_prod_type]
  let s12 : Fin n × Fin n × Fin n ≃ Fin n × Fin n × Fin n :=
    ⟨fun t ↦ (t.2.1, t.1, t.2.2), fun t ↦ (t.2.1, t.1, t.2.2),
     fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  let s23 : Fin n × Fin n × Fin n ≃ Fin n × Fin n × Fin n :=
    ⟨fun t ↦ (t.1, t.2.2, t.2.1), fun t ↦ (t.1, t.2.2, t.2.1),
     fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have h2 :
      S = ∑ t : Fin n × Fin n × Fin n, H t.2.2 (t.1, t.2.1) * (x t.1 * x t.2.1 * x t.2.2) := by
    rw [h1, ← Fintype.sum_equiv s23 _ (fun t ↦ H t.2.2 (t.1, t.2.1) * (x t.1 * x t.2.1 * x t.2.2))]
    intro ⟨i, j, k⟩; dsimp [s23]; ring
  have h3 :
      S = ∑ t : Fin n × Fin n × Fin n, H t.1 (t.2.1, t.2.2) * (x t.1 * x t.2.1 * x t.2.2) := by
    rw [h1, ← Fintype.sum_equiv s12 _ (fun t ↦ H t.1 (t.2.1, t.2.2) * (x t.1 * x t.2.1 * x t.2.2))]
    intro ⟨i, j, k⟩; dsimp [s12]; ring
  have h4 :
      S = ∑ t : Fin n × Fin n × Fin n, H t.2.2 (t.2.1, t.1) * (x t.1 * x t.2.1 * x t.2.2) := by
    rw [h2, ← Fintype.sum_equiv s12 _ (fun t ↦ H t.2.2 (t.2.1, t.1) * (x t.1 * x t.2.1 * x t.2.2))]
    intro ⟨i, j, k⟩; dsimp [s12]; ring
  have h5 :
      S = ∑ t : Fin n × Fin n × Fin n, H t.1 (t.2.2, t.2.1) * (x t.1 * x t.2.1 * x t.2.2) := by
    rw [h3, ← Fintype.sum_equiv s23 _ (fun t ↦ H t.1 (t.2.2, t.2.1) * (x t.1 * x t.2.1 * x t.2.2))]
    intro ⟨i, j, k⟩; dsimp [s23]; ring
  have h6 :
      S = ∑ t : Fin n × Fin n × Fin n, H t.2.1 (t.2.2, t.1) * (x t.1 * x t.2.1 * x t.2.2) := by
    rw [h4, ← Fintype.sum_equiv s23 _ (fun t ↦ H t.2.1 (t.2.2, t.1) * (x t.1 * x t.2.1 * x t.2.2))]
    intro ⟨i, j, k⟩; dsimp [s23]; ring
  have hsum : (6 : R) * S = 0 := by
    have hadd : S + S + S + S + S + S =
        ∑ t : Fin n × Fin n × Fin n,
          (H t.2.1 (t.1, t.2.2) + H t.2.2 (t.1, t.2.1) + H t.1 (t.2.1, t.2.2) +
           H t.2.2 (t.2.1, t.1) + H t.1 (t.2.2, t.2.1) + H t.2.1 (t.2.2, t.1)) *
            (x t.1 * x t.2.1 * x t.2.2) := by
      have hlhs : S + S + S + S + S + S =
          (∑ t : Fin n × Fin n × Fin n, H t.2.1 (t.1, t.2.2) * (x t.1 * x t.2.1 * x t.2.2)) +
          (∑ t : Fin n × Fin n × Fin n, H t.2.2 (t.1, t.2.1) * (x t.1 * x t.2.1 * x t.2.2)) +
          (∑ t : Fin n × Fin n × Fin n, H t.1 (t.2.1, t.2.2) * (x t.1 * x t.2.1 * x t.2.2)) +
          (∑ t : Fin n × Fin n × Fin n, H t.2.2 (t.2.1, t.1) * (x t.1 * x t.2.1 * x t.2.2)) +
          (∑ t : Fin n × Fin n × Fin n, H t.1 (t.2.2, t.2.1) * (x t.1 * x t.2.1 * x t.2.2)) +
          (∑ t : Fin n × Fin n × Fin n, H t.2.1 (t.2.2, t.1) * (x t.1 * x t.2.1 * x t.2.2)) := by
        rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
      rw [hlhs]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    calc (6 : R) * S = S + S + S + S + S + S := by ring
      _ = _ := hadd
      _ = 0 := by simp [hH _ _ _]
  exact (mul_eq_zero.mp hsum).resolve_left (NeZero.ne 6)

/-- Equivalence between `IsEnergyPreserving H` (`\eqref{energy_pres}`) and `IsCyclicSumZero H`
(`\eqref{energy}`) over any commutative domain with `6 ≠ 0`. -/
@[simp]
theorem isEnergyPreserving_iff_isCyclicSumZero [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H : Matrix (Fin n) (Fin n × Fin n) R} :
    IsEnergyPreserving H ↔ IsCyclicSumZero H :=
  ⟨IsEnergyPreserving.isCyclicSumZero, IsCyclicSumZero.isEnergyPreserving⟩

end EnergyPreservation

section QuadraticEquivalence

variable {n : ℕ} {R : Type*}

/-- Two quadratic operators `H` and `H'` are *quadratically equivalent* (`\eqref{equiv}`) if
`H (x ⊗ x) = H' (x ⊗ x)` for every `x : Fin n → R`. -/
def IsQuadEquiv [Mul R] [AddCommMonoid R]
    (H H' : Matrix (Fin n) (Fin n × Fin n) R) : Prop :=
  ∀ x : Fin n → R, quadApply H x = quadApply H' x

/-- Definitional unfolding of `IsQuadEquiv`. -/
theorem isQuadEquiv_def [Mul R] [AddCommMonoid R]
    (H H' : Matrix (Fin n) (Fin n × Fin n) R) :
    IsQuadEquiv H H' ↔ ∀ x : Fin n → R, quadApply H x = quadApply H' x :=
  Iff.rfl

private lemma quadratic_polarization [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (u v : Fin n → R) (k : Fin n) :
    quadApply H (u + v) k - quadApply H u k - quadApply H v k =
      ∑ a : Fin n, ∑ b : Fin n, H k (a, b) * (u a * v b + v a * u b) := by
  simp only [quadApply_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  dsimp [Pi.add_apply]
  ring

private lemma single_pair_sum [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (k p q : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, H k (a, b) * (basisVec p a * basisVec q b)) = H k (p, q) := by
  have hb : ∀ a : Fin n,
      (∑ b : Fin n, H k (a, b) * (basisVec p a * basisVec q b)) = H k (a, q) * basisVec p a := by
    intro a
    rw [Finset.sum_eq_single q]
    · rw [basisVec_apply_self, mul_one]
    · intro b _ hbq
      rw [basisVec_apply_ne hbq, mul_zero, mul_zero]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  simp_rw [hb]
  rw [Finset.sum_eq_single p]
  · rw [basisVec_apply_self, mul_one]
  · intro a _ hap
    rw [basisVec_apply_ne hap, mul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma basis_quad_polarization [CommRing R] (H : Matrix (Fin n) (Fin n × Fin n) R)
    (i j k : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n,
      H k (a, b) * (basisVec i a * basisVec j b + basisVec j a * basisVec i b)) =
      H k (i, j) + H k (j, i) := by
  simp_rw [mul_add, Finset.sum_add_distrib, single_pair_sum]

/-- Equivalence between `IsQuadEquiv H H'` (`\eqref{equiv}`) and the dual-permutation entry
identity `\eqref{dualperm}` `h'_{i_{k,j}} + h'_{j_{k,i}} = h_{i_{k,j}} + h_{j_{k,i}}` over any
commutative domain with `2 ≠ 0`. -/
@[simp]
theorem isQuadEquiv_iff_dualPerm [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {H H' : Matrix (Fin n) (Fin n × Fin n) R} :
    IsQuadEquiv H H' ↔ ∀ i j k : Fin n, H' k (i, j) + H' k (j, i) = H k (i, j) + H k (j, i) := by
  constructor
  · intro heq i j k
    have h1 := quadratic_polarization H (basisVec i) (basisVec j) k
    have h2 := quadratic_polarization H' (basisVec i) (basisVec j) k
    rw [basis_quad_polarization] at h1 h2
    have he1 : quadApply H (basisVec i + basisVec j) k =
        quadApply H' (basisVec i + basisVec j) k := congr_fun (heq _) k
    have he2 : quadApply H (basisVec i) k = quadApply H' (basisVec i) k := congr_fun (heq _) k
    have he3 : quadApply H (basisVec j) k = quadApply H' (basisVec j) k := congr_fun (heq _) k
    rw [he1, he2, he3] at h1
    rw [← h1, h2]
  · intro hperm x
    funext k
    have hsw : ∀ M : Matrix (Fin n) (Fin n × Fin n) R,
        quadApply M x k = ∑ i : Fin n, ∑ j : Fin n, M k (j, i) * (x i * x j) := by
      intro M
      dsimp [quadApply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (2 : R) * quadApply H x k = (2 : R) * quadApply H' x k := by
      calc (2 : R) * quadApply H x k
          = quadApply H x k + quadApply H x k := by ring
        _ = ∑ i : Fin n, ∑ j : Fin n, (H k (i, j) + H k (j, i)) * (x i * x j) := by
            conv_lhs => lhs; rw [quadApply_apply]
            conv_lhs => rhs; rw [hsw H]
            simp_rw [← Finset.sum_add_distrib, add_mul]
        _ = ∑ i : Fin n, ∑ j : Fin n, (H' k (i, j) + H' k (j, i)) * (x i * x j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hperm i j k]
        _ = quadApply H' x k + quadApply H' x k := by
            conv_rhs => lhs; rw [quadApply_apply]
            conv_rhs => rhs; rw [hsw H']
            simp_rw [← Finset.sum_add_distrib, add_mul]
        _ = (2 : R) * quadApply H' x k := by ring
    exact mul_left_cancel₀ (NeZero.ne 2) h2

/-- Substituting a quadratically equivalent operator `H'` for `H` leaves the quadratic system
vector field `A x + H (x ⊗ x) + B u + c` (`\eqref{quad}`) identically unchanged. -/
theorem IsQuadEquiv.quadSystem_rhs_eq [CommRing R] {k : ℕ}
    {H H' : Matrix (Fin n) (Fin n × Fin n) R} (heq : IsQuadEquiv H H')
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin k) R)
    (c : Fin n → R) (x : Fin n → R) (u : Fin k → R) :
    A *ᵥ x + quadApply H x + B *ᵥ u + c = A *ᵥ x + quadApply H' x + B *ᵥ u + c := by
  rw [heq x]

end QuadraticEquivalence

section SkewSymmetricBlocks

variable {n : ℕ} {R : Type*}

/-- Block skew-symmetry `\eqref{skew}`: every sub-matrix `Hᵢ` is skew-symmetric (`Hᵢᵀ = -Hᵢ`). -/
def HasSkewSymmetricBlocks [Neg R] (H : Matrix (Fin n) (Fin n × Fin n) R) : Prop :=
  ∀ i : Fin n, (subMatrix H i)ᵀ = -subMatrix H i

/-- Definitional unfolding of `HasSkewSymmetricBlocks`. -/
theorem hasSkewSymmetricBlocks_def [Neg R] (H : Matrix (Fin n) (Fin n × Fin n) R) :
    HasSkewSymmetricBlocks H ↔ ∀ i : Fin n, (subMatrix H i)ᵀ = -subMatrix H i :=
  Iff.rfl

/-- Entrywise characterization `\eqref{skew1}` of `HasSkewSymmetricBlocks`:
`h_{i_{k,j}} = -h_{i_{j,k}}`. -/
@[simp]
theorem hasSkewSymmetricBlocks_iff [Neg R] {H : Matrix (Fin n) (Fin n × Fin n) R} :
    HasSkewSymmetricBlocks H ↔ ∀ i j k : Fin n, H k (i, j) = -H j (i, k) := by
  constructor
  · intro h i j k
    simpa using congr_fun (congr_fun (h i) j) k
  · intro h i
    ext j k
    simpa using h i j k

/-- Block skew-symmetry implies `IsCyclicSumZero` (`\eqref{energy}`). -/
theorem HasSkewSymmetricBlocks.isCyclicSumZero [AddCommGroup R]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : HasSkewSymmetricBlocks H) :
    IsCyclicSumZero H := by
  rw [hasSkewSymmetricBlocks_iff] at hH
  intro i j k
  rw [hH i j k, hH j i k, hH k i j]
  abel

/-- Block skew-symmetry guarantees energy preservation `\eqref{energy_pres}` over any
commutative domain with `6 ≠ 0`. -/
theorem HasSkewSymmetricBlocks.isEnergyPreserving [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : HasSkewSymmetricBlocks H) :
    IsEnergyPreserving H :=
  hH.isCyclicSumZero.isEnergyPreserving

/-- Alternative row-wise skew-symmetry `\eqref{fact2}`: `h_{i_{k,j}} = -h_{k_{i,j}}`. -/
def HasRowSkewSymmetricBlocks [Neg R] (H : Matrix (Fin n) (Fin n × Fin n) R) : Prop :=
  ∀ i j k : Fin n, H k (i, j) = -H i (k, j)

/-- Definitional unfolding of `HasRowSkewSymmetricBlocks`. -/
theorem hasRowSkewSymmetricBlocks_def [Neg R] (H : Matrix (Fin n) (Fin n × Fin n) R) :
    HasRowSkewSymmetricBlocks H ↔ ∀ i j k : Fin n, H k (i, j) = -H i (k, j) :=
  Iff.rfl

/-- Row-wise skew-symmetry `\eqref{fact2}` implies `IsCyclicSumZero` (`\eqref{energy}`). -/
theorem HasRowSkewSymmetricBlocks.isCyclicSumZero [AddCommGroup R]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : HasRowSkewSymmetricBlocks H) :
    IsCyclicSumZero H := by
  intro i j k
  rw [hH i k j, hH i j k, hH j i k]
  abel

/-- Row-wise skew-symmetry guarantees energy preservation `\eqref{energy_pres}` over any
commutative domain with `6 ≠ 0`. -/
theorem HasRowSkewSymmetricBlocks.isEnergyPreserving [CommRing R] [IsDomain R] [NeZero (6 : R)]
    {H : Matrix (Fin n) (Fin n × Fin n) R} (hH : HasRowSkewSymmetricBlocks H) :
    IsEnergyPreserving H :=
  hH.isCyclicSumZero.isEnergyPreserving

end SkewSymmetricBlocks

section FreeParameters

/-- Index type of strictly increasing triples `i < j < k` in `Fin n`, parameterizing the
free entries of a skew-symmetric-block representation (`\eqref{theor1}`). -/
abbrev FreeTriple (n : ℕ) :=
  {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- The number of free entries in `FreeTriple n` equals `Nat.choose n 3`. -/
@[simp]
theorem card_freeTriple (n : ℕ) : Fintype.card (FreeTriple n) = Nat.choose n 3 := by
  have hbij : Fintype.card (FreeTriple n) =
      (Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun t : FreeTriple n ↦
      (⟨{t.1.1, t.1.2.1, t.1.2.2}, by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ne_of_lt t.2.2]
        · simp [ne_of_lt t.2.1, ne_of_lt (lt_trans t.2.1 t.2.2)]⟩ :
        ↥(Finset.univ.powersetCard 3 : Finset (Finset (Fin n))))) ⟨?_, ?_⟩
    · intro a b hab
      have hset : ({a.1.1, a.1.2.1, a.1.2.2} : Finset (Fin n)) = {b.1.1, b.1.2.1, b.1.2.2} :=
        congr_arg Subtype.val hab
      have hmin : a.1.1 = b.1.1 := by
        have h1 : a.1.1 ∈ ({b.1.1, b.1.2.1, b.1.2.2} : Finset (Fin n)) := hset ▸ by simp
        have h2 : b.1.1 ∈ ({a.1.1, a.1.2.1, a.1.2.2} : Finset (Fin n)) := hset.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          first | exact h1 | omega
      have hmax : a.1.2.2 = b.1.2.2 := by
        have h1 : a.1.2.2 ∈ ({b.1.1, b.1.2.1, b.1.2.2} : Finset (Fin n)) := hset ▸ by simp
        have h2 : b.1.2.2 ∈ ({a.1.1, a.1.2.1, a.1.2.2} : Finset (Fin n)) := hset.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          first | exact h1 | omega
      have hmid : a.1.2.1 = b.1.2.1 := by
        have h1 : a.1.2.1 ∈ ({b.1.1, b.1.2.1, b.1.2.2} : Finset (Fin n)) := hset ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1 | h1 <;> first | exact h1 | omega
      exact Subtype.ext (Prod.ext hmin (Prod.ext hmid hmax))
    · rintro ⟨s, hs⟩
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_three.mp hs.2 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      have hsort : ∃ a b c : Fin n, a < b ∧ b < c ∧
          ({x, y, z} : Finset (Fin n)) = {a, b, c} := by
        rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
        rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
        rcases lt_or_gt_of_ne hyz with h3 | h3
        · exact ⟨x, y, z, h1, h3, rfl⟩
        · exact ⟨x, z, y, h2, h3, by ext w; simp [or_comm]⟩
        · exfalso; exact lt_irrefl _ (lt_trans h1 (lt_trans h3 h2))
        · exact ⟨z, x, y, h2, h1, by ext w; simp [or_left_comm, or_comm]⟩
        · exact ⟨y, x, z, h1, h2, by ext w; simp [or_left_comm]⟩
        · exfalso; exact lt_irrefl _ (lt_trans h2 (lt_trans h3 h1))
        · exact ⟨y, z, x, h3, h2, by ext w; simp [or_left_comm, or_comm]⟩
        · exact ⟨z, y, x, h3, h1, by ext w; simp [or_left_comm, or_comm]⟩
      rcases hsort with ⟨a, b, c, hab, hbc, heq⟩
      refine ⟨⟨(a, b, c), hab, hbc⟩, Subtype.ext ?_⟩
      exact heq.symm
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

/-- Polynomial identity relating `Nat.choose n 3` to `n³/6 - n²/2 + n/3`. -/
theorem six_mul_choose_three (n : ℕ) :
    6 * Nat.choose n 3 + 3 * n ^ 2 = n ^ 3 + 2 * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    have h2 := two_mul_choose_two k
    linarith

end FreeParameters

end Papers.arxiv_2503_10824
