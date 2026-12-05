module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Bermudez, "Metric Signature as an
   Auxiliary Order Parameter: A Causal Viability Criterion", arXiv:2510.07891 (v1),
   https://arxiv.org/abs/2510.07891v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2510_07891.BranchwiseAuxiliary
public import Papers.arxiv_2510_07891.SignatureAction
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential Hessian, Gauge-Orbit Splitting, and Topological Degeneracy Wall

Formalizes the Hessian, gauge/auxiliary splitting, and $\det H = 0$ topological obstruction from
Section 2.2 ("Branchwise separation of variables") of Miguel Bermudez, *Metric Signature as an
Auxiliary Order Parameter: A Causal Viability Criterion* (`arXiv:2510.07891v1`).

## Main declarations

* `Papers.arxiv_2510_07891.anticommutator`, `Papers.arxiv_2510_07891.hessianForm`,
  `Papers.arxiv_2510_07891.second_deriv_quarticPotential_signatureRep`: quadratic Hessian
  $\propto \mathrm{Tr}(\{H_{p,q}, \delta H\}^2)$ around $H_{p,q}$.
* `Papers.arxiv_2510_07891.orbitTangentSubspace`,
  `Papers.arxiv_2510_07891.transverseSubspace`,
  `Papers.arxiv_2510_07891.orbitTangentMap`,
  `Papers.arxiv_2510_07891.finrank_ker_orbitTangentMap`,
  `Papers.arxiv_2510_07891.isCompl_orbitTangent_transverse`,
  `Papers.arxiv_2510_07891.hessianForm_pos_on_transverse`: infinitesimal $O(n)$ orbit map
  with kernel $\mathfrak{o}(p) \oplus \mathfrak{o}(q)$ and direct-sum splitting inside
  `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` into $pq$ null gauge directions and
  $\frac{p(p+1)}{2} + \frac{q(q+1)}{2} = 10 - pq$ strictly positive-definite transverse auxiliary
  directions in $4$ dimensions.
* `Papers.arxiv_2510_07891.exists_det_eq_zero_on_signature_change_path`,
  `Papers.arxiv_2510_07891.exists_zero_eigenvalue_on_signature_change_path`: topological
  obstruction showing any continuous symmetric path changing inertia must encounter $\det H = 0$,
  a zero eigenvalue, degenerate composite metric $g$, and strictly positive potential $V(H) > 0$.

## Source correspondence

* Section 2.2 (`signature_order_parameter_note.tex`, lines 216–244), Equations `(15)`–`(17)`
  (`eq:hessian`, $\dim O(4)-\dim O(p)-\dim O(q)=pq$, `eq:auxiliary-count`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07891

open Filter Topology
open scoped Finset Matrix

/-! ### 1. Potential Hessian at $H_{p,q}$ and Gauge-Orbit / Auxiliary Splitting -/

section HessianAndSplitting

private lemma trace_sq_eq_sum_sq_of_isSymm_hw {m : Type*} [Fintype m] {A : Matrix m m ℝ}
    (hA : A.IsSymm) : (A * A).trace = ∑ i : m, ∑ j : m, A i j ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A j i = A i j := congrFun (congrFun hA.eq i) j
  rw [hij, sq]

private lemma trace_sq_eq_zero_iff_of_isSymm_hw {m : Type*} [Fintype m] {A : Matrix m m ℝ}
    (hA : A.IsSymm) : (A * A).trace = 0 ↔ A = 0 := by
  rw [trace_sq_eq_sum_sq_of_isSymm_hw hA]
  constructor
  · intro h
    ext i j
    have hle : A i j ^ 2 ≤ ∑ r : m, ∑ s : m, A r s ^ 2 :=
      le_trans (Finset.single_le_sum (fun s _ ↦ sq_nonneg (A i s)) (Finset.mem_univ j))
        (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg (A r s))
          (Finset.mem_univ i))
    have hsq0 : A i j ^ 2 = 0 := le_antisymm (hle.trans_eq h) (sq_nonneg _)
    simpa only [sq_eq_zero_iff, Matrix.zero_apply] using hsq0
  · rintro rfl
    simp

/-- Matrix anticommutator `{A, B} = A * B + B * A`. -/
def anticommutator {n : Type*} [Fintype n] (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  A * B + B * A

/-- Unfolding formula for `anticommutator`. -/
theorem anticommutator_def {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    anticommutator A B = A * B + B * A := by rfl

/-- Entrywise expansion of `anticommutator`. -/
@[simp]
theorem anticommutator_apply {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (i j : n) :
    anticommutator A B i j = (A * B) i j + (B * A) i j := by
  rw [anticommutator_def, Matrix.add_apply]

/-- Quadratic Hessian trace form `Tr({H_{p,q}, δH}²)` at `signatureRep n p`. -/
def hessianForm (n p : ℕ) (δH : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (anticommutator (signatureRep n p) δH * anticommutator (signatureRep n p) δH).trace

/-- Unfolding formula for `hessianForm`. -/
theorem hessianForm_def (n p : ℕ) (δH : Matrix (Fin n) (Fin n) ℝ) :
    hessianForm n p δH =
      (anticommutator (signatureRep n p) δH * anticommutator (signatureRep n p) δH).trace := by
  rfl

/-- Exact quartic polynomial expansion of `quarticPotential lam (H_{p,q} + t • δH)`. -/
theorem quarticPotential_signatureRep_add_smul (lam : ℝ) (n p : ℕ) (t : ℝ)
    (δH : Matrix (Fin n) (Fin n) ℝ) :
    quarticPotential lam (signatureRep n p + t • δH) =
      (lam / 4) * hessianForm n p δH * t ^ 2 +
        (lam / 2) * (anticommutator (signatureRep n p) δH * (δH * δH)).trace * t ^ 3 +
        (lam / 4) * ((δH * δH) * (δH * δH)).trace * t ^ 4 := by
  set H₀ := signatureRep n p
  set A := anticommutator H₀ δH
  set B := δH * δH
  have hsub : (H₀ + t • δH) * (H₀ + t • δH) - 1 = t • A + (t ^ 2) • B := by
    have hH₀sq : H₀ * H₀ = 1 := signatureRep_mul_self n p
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hH₀sq, A, B, anticommutator_def, smul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  have hcyc : (B * A).trace = (A * B).trace := Matrix.trace_mul_comm B A
  have hsq : ((t • A + (t ^ 2) • B) * (t • A + (t ^ 2) • B)).trace =
      t ^ 2 * (A * A).trace + 2 * t ^ 3 * (A * B).trace + t ^ 4 * (B * B).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hcyc]
    ring
  rw [quarticPotential_def, hsub, hsq, hessianForm_def]
  ring

/-- First directional derivative of `t ↦ quarticPotential lam (H_{p,q} + t • δH)` at every
`t : ℝ`. -/
theorem hasDerivAt_quarticPotential_signatureRep_line (lam : ℝ) (n p : ℕ) (t : ℝ)
    (δH : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun s : ℝ ↦ quarticPotential lam (signatureRep n p + s • δH))
      ((lam / 2) * hessianForm n p δH * t +
        (3 * lam / 2) * (anticommutator (signatureRep n p) δH * (δH * δH)).trace * t ^ 2 +
        lam * ((δH * δH) * (δH * δH)).trace * t ^ 3) t := by
  have hfun : (fun s : ℝ ↦ quarticPotential lam (signatureRep n p + s • δH)) =
      fun s : ℝ ↦
        (lam / 4) * hessianForm n p δH * s ^ 2 +
          (lam / 2) * (anticommutator (signatureRep n p) δH * (δH * δH)).trace * s ^ 3 +
          (lam / 4) * ((δH * δH) * (δH * δH)).trace * s ^ 4 := by
    funext s
    exact quarticPotential_signatureRep_add_smul lam n p s δH
  rw [hfun]
  have hd2 := ((hasDerivAt_pow 2 t).const_mul ((lam / 4) * hessianForm n p δH))
  have hd3 := ((hasDerivAt_pow 3 t).const_mul
    ((lam / 2) * (anticommutator (signatureRep n p) δH * (δH * δH)).trace))
  have hd4 := ((hasDerivAt_pow 4 t).const_mul ((lam / 4) * ((δH * δH) * (δH * δH)).trace))
  convert (hd2.add hd3).add hd4 using 1
  ring

/-- **Hessian of the quartic potential at `signatureRep n p`.** The second
directional derivative along `t ↦ H_{p,q} + t • δH` at `t = 0` equals
`(lam / 2) * Tr({H_{p,q}, δH}²)`. -/
theorem second_deriv_quarticPotential_signatureRep (lam : ℝ) (n p : ℕ)
    (δH : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ deriv (fun s : ℝ ↦ quarticPotential lam (signatureRep n p + s • δH)) t)
      ((lam / 2) * hessianForm n p δH) 0 ∧
    deriv (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ quarticPotential lam (signatureRep n p + s • δH)) t) 0 =
      (lam / 2) * hessianForm n p δH := by
  have hderiv_eq : (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ quarticPotential lam (signatureRep n p + s • δH)) t) =
      fun t : ℝ ↦
        (lam / 2) * hessianForm n p δH * t +
          (3 * lam / 2) * (anticommutator (signatureRep n p) δH * (δH * δH)).trace * t ^ 2 +
          lam * ((δH * δH) * (δH * δH)).trace * t ^ 3 := by
    funext t
    exact (hasDerivAt_quarticPotential_signatureRep_line lam n p t δH).deriv
  have hd : HasDerivAt
      (fun t : ℝ ↦
        (lam / 2) * hessianForm n p δH * t +
          (3 * lam / 2) * (anticommutator (signatureRep n p) δH * (δH * δH)).trace * t ^ 2 +
          lam * ((δH * δH) * (δH * δH)).trace * t ^ 3)
      ((lam / 2) * hessianForm n p δH) 0 := by
    have hd1 := (hasDerivAt_id (0 : ℝ)).const_mul ((lam / 2) * hessianForm n p δH)
    have hd2 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul
      ((3 * lam / 2) * (anticommutator (signatureRep n p) δH * (δH * δH)).trace))
    have hd3 := ((hasDerivAt_pow 3 (0 : ℝ)).const_mul
      (lam * ((δH * δH) * (δH * δH)).trace))
    convert (hd1.add hd2).add hd3 using 1
    · ext t; simp
    · simp
  rw [← hderiv_eq] at hd
  exact ⟨hd, hd.deriv⟩

private lemma isSymm_anticommutator_signatureRep {n p : ℕ} {δH : Matrix (Fin n) (Fin n) ℝ}
    (hδH : δH.IsSymm) : (anticommutator (signatureRep n p) δH).IsSymm := by
  rw [Matrix.IsSymm, anticommutator_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, (signatureRep_isSymm n p).eq, hδH.eq, add_comm]

/-- For symmetric perturbations `δH`, `hessianForm n p δH` is nonnegative. -/
theorem hessianForm_nonneg (n p : ℕ) {δH : Matrix (Fin n) (Fin n) ℝ} (hδH : δH.IsSymm) :
    0 ≤ hessianForm n p δH := by
  rw [hessianForm_def, trace_sq_eq_sum_sq_of_isSymm_hw (isSymm_anticommutator_signatureRep hδH)]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- For symmetric perturbations `δH`, the null directions of `hessianForm n p` are precisely
those anticommuting with `signatureRep n p`. -/
theorem hessianForm_eq_zero_iff (n p : ℕ) {δH : Matrix (Fin n) (Fin n) ℝ} (hδH : δH.IsSymm) :
    hessianForm n p δH = 0 ↔ anticommutator (signatureRep n p) δH = 0 := by
  rw [hessianForm_def]
  exact trace_sq_eq_zero_iff_of_isSymm_hw (isSymm_anticommutator_signatureRep hδH)

private lemma mem_selfAdjointSubmodule_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↔ A.IsSymm := by
  change IsSelfAdjoint A ↔ A.IsSymm
  rw [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Subspace of symmetric perturbations tangent to the $O(n)$-orbit at `H_{p,q}`
(null directions of the Hessian, `{H_{p,q}, δH} = 0`). -/
def orbitTangentSubspace (n p : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {δH : Matrix (Fin n) (Fin n) ℝ |
    δH.IsSymm ∧ anticommutator (signatureRep n p) δH = 0}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp [anticommutator_def]⟩
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, by
    rw [anticommutator_def, Matrix.mul_add, Matrix.add_mul]
    calc
      signatureRep n p * A + signatureRep n p * B + (A * signatureRep n p + B * signatureRep n p)
        = anticommutator (signatureRep n p) A + anticommutator (signatureRep n p) B := by
          rw [anticommutator_def, anticommutator_def]; abel
      _ = 0 := by rw [hA.2, hB.2, add_zero]⟩
  smul_mem' c {A} hA := ⟨hA.1.smul c, by
    rw [anticommutator_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← anticommutator_def,
      hA.2, smul_zero]⟩

/-- Membership characterization for `orbitTangentSubspace`. -/
@[simp]
theorem mem_orbitTangentSubspace_iff {n p : ℕ} {δH : Matrix (Fin n) (Fin n) ℝ} :
    δH ∈ orbitTangentSubspace n p ↔ δH.IsSymm ∧ anticommutator (signatureRep n p) δH = 0 :=
  Iff.rfl

/-- Subspace of symmetric perturbations transverse to the $O(n)$-orbit at `H_{p,q}`
(commuting directions, `H_{p,q} * δH = δH * H_{p,q}`). -/
def transverseSubspace (n p : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {δH : Matrix (Fin n) (Fin n) ℝ |
    δH.IsSymm ∧ signatureRep n p * δH = δH * signatureRep n p}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
  add_mem' {A B} hA hB := ⟨hA.1.add hB.1, by
    rw [Matrix.mul_add, Matrix.add_mul, hA.2, hB.2]⟩
  smul_mem' c {A} hA := ⟨hA.1.smul c, by
    rw [Matrix.mul_smul, Matrix.smul_mul, hA.2]⟩

/-- Membership characterization for `transverseSubspace`. -/
@[simp]
theorem mem_transverseSubspace_iff {n p : ℕ} {δH : Matrix (Fin n) (Fin n) ℝ} :
    δH ∈ transverseSubspace n p ↔
      δH.IsSymm ∧ signatureRep n p * δH = δH * signatureRep n p := Iff.rfl

/-- `orbitTangentSubspace n p` lies inside
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
theorem orbitTangentSubspace_le_selfAdjoint (n p : ℕ) :
    orbitTangentSubspace n p ≤ selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  fun _ h ↦ mem_selfAdjointSubmodule_iff.mpr h.1

/-- `transverseSubspace n p` lies inside
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
theorem transverseSubspace_le_selfAdjoint (n p : ℕ) :
    transverseSubspace n p ≤ selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  fun _ h ↦ mem_selfAdjointSubmodule_iff.mpr h.1

/-- **Infinitesimal $O(n)$ orbit characterization.** A symmetric matrix `δH` lies in the null
subspace `orbitTangentSubspace n p` (`{H_{p,q}, δH} = 0`) if and only if it is an infinitesimal
$O(n)$ variation `X * H_{p,q} - H_{p,q} * X` for some `X ∈ 𝔬(n)`. -/
theorem mem_orbitTangentSubspace_iff_exists_lie {n p : ℕ} {δH : Matrix (Fin n) (Fin n) ℝ} :
    δH ∈ orbitTangentSubspace n p ↔
      ∃ X ∈ Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin n)),
        δH = X * signatureRep n p - signatureRep n p * X := by
  rw [mem_orbitTangentSubspace_iff]
  set H₀ := signatureRep n p
  have hH₀_symm : H₀.IsSymm := signatureRep_isSymm n p
  have hH₀_sq : H₀ * H₀ = 1 := signatureRep_mul_self n p
  constructor
  · rintro ⟨hδH, hanti⟩
    have hanticomm' : H₀ * δH = - (δH * H₀) := by
      rw [anticommutator_def] at hanti
      exact eq_neg_of_add_eq_zero_left hanti
    let X : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (δH * H₀)
    have hX_skew : Xᵀ + X = 0 := by
      rw [Matrix.transpose_smul, Matrix.transpose_mul, hH₀_symm.eq, hδH.eq, hanticomm']
      simp only [X, smul_neg]
      exact neg_add_cancel _
    refine ⟨X, Matrix.mem_matrixLieSubmodule_orthogonal_iff.mpr hX_skew, ?_⟩
    have hprod : H₀ * δH * H₀ = - δH := by
      rw [hanticomm', Matrix.neg_mul, Matrix.mul_assoc, hH₀_sq, Matrix.mul_one]
    calc
      δH = (1 / 2 : ℝ) • δH + (1 / 2 : ℝ) • δH := by
          rw [← add_smul]; norm_num
      _ = (1 / 2 : ℝ) • (δH * (H₀ * H₀)) - (1 / 2 : ℝ) • (H₀ * δH * H₀) := by
          rw [hH₀_sq, Matrix.mul_one, hprod, smul_neg, sub_neg_eq_add]
      _ = X * H₀ - H₀ * X := by
          simp only [X, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · rintro ⟨X, hX, rfl⟩
    have hskew : Xᵀ = -X :=
      eq_neg_of_add_eq_zero_left (Matrix.mem_matrixLieSubmodule_orthogonal_iff.mp hX)
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        hH₀_symm.eq, hskew, Matrix.neg_mul, Matrix.mul_neg]
      abel
    · rw [anticommutator_def, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc, hH₀_sq, Matrix.mul_one]
      have hmid : H₀ * (X * H₀) = (H₀ * X) * H₀ := (Matrix.mul_assoc H₀ X H₀).symm
      rw [hmid, sub_add_sub_cancel', ← Matrix.mul_assoc, hH₀_sq, Matrix.one_mul, sub_self]

/-- Any symmetric matrix splits as the sum of an orbit-tangent part and a transverse part. -/
theorem orbitTangentSubspace_sup_transverseSubspace (n p : ℕ) :
    orbitTangentSubspace n p ⊔ transverseSubspace n p =
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) := by
  refine le_antisymm (sup_le (orbitTangentSubspace_le_selfAdjoint n p)
    (transverseSubspace_le_selfAdjoint n p)) fun δH hδH ↦ ?_
  rw [mem_selfAdjointSubmodule_iff] at hδH
  set H₀ := signatureRep n p
  have hH₀_symm : H₀.IsSymm := signatureRep_isSymm n p
  have hH₀_sq : H₀ * H₀ = 1 := signatureRep_mul_self n p
  let A_tan : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (δH - H₀ * δH * H₀)
  let A_tr : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (δH + H₀ * δH * H₀)
  have hconj_symm : (H₀ * δH * H₀).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hH₀_symm.eq, hδH.eq,
      Matrix.mul_assoc]
  have hL : H₀ * (H₀ * δH * H₀) = δH * H₀ := by
    calc
      H₀ * (H₀ * δH * H₀) = (H₀ * H₀) * (δH * H₀) := by simp only [Matrix.mul_assoc]
      _ = δH * H₀ := by rw [hH₀_sq, Matrix.one_mul]
  have hR : (H₀ * δH * H₀) * H₀ = H₀ * δH := by
    calc
      (H₀ * δH * H₀) * H₀ = H₀ * δH * (H₀ * H₀) := Matrix.mul_assoc _ _ _
      _ = H₀ * δH := by rw [hH₀_sq, Matrix.mul_one]
  have htan : A_tan ∈ orbitTangentSubspace n p := by
    refine ⟨(hδH.sub hconj_symm).smul _, ?_⟩
    rw [anticommutator_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_sub,
      Matrix.sub_mul, hL, hR]
    have hzero : H₀ * δH - δH * H₀ + (δH * H₀ - H₀ * δH) = 0 := by abel
    rw [hzero, smul_zero]
  have htr : A_tr ∈ transverseSubspace n p := by
    refine ⟨(hδH.add hconj_symm).smul _, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, hL, hR, add_comm]
  have hsum : A_tan + A_tr = δH := by
    dsimp only [A_tan, A_tr]
    rw [← smul_add]
    have h2 : δH - H₀ * δH * H₀ + (δH + H₀ * δH * H₀) = (2 : ℝ) • δH := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h2, smul_smul]
    norm_num
  exact hsum ▸ Submodule.add_mem_sup htan htr

/-- The orbit-tangent subspace and transverse subspace intersect trivially. -/
theorem disjoint_orbitTangentSubspace_transverseSubspace (n p : ℕ) :
    Disjoint (orbitTangentSubspace n p) (transverseSubspace n p) := by
  rw [Submodule.disjoint_def]
  intro δH htan htr
  have hanti : signatureRep n p * δH + δH * signatureRep n p = 0 :=
    (mem_orbitTangentSubspace_iff.mp htan).2
  have hcomm : signatureRep n p * δH = δH * signatureRep n p :=
    (mem_transverseSubspace_iff.mp htr).2
  rw [← hcomm] at hanti
  have hzero : signatureRep n p * δH = 0 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hanti
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij
    simp only [Matrix.zero_apply]
    linarith
  calc
    δH = (signatureRep n p * signatureRep n p) * δH := by
        rw [signatureRep_mul_self, Matrix.one_mul]
    _ = signatureRep n p * (signatureRep n p * δH) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hzero, Matrix.mul_zero]

/-- **Direct-sum splitting inside `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`.**
Every symmetric perturbation decomposes uniquely into an $O(n)$-orbit tangent direction and a
transverse auxiliary direction. -/
theorem isCompl_orbitTangent_transverse (n p : ℕ) :
    IsCompl
      ((orbitTangentSubspace n p).comap
        (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)).subtype)
      ((transverseSubspace n p).comap
        (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)).subtype) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro δH htan htr
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp
      (disjoint_orbitTangentSubspace_transverseSubspace n p)) δH.1
      (Submodule.mem_comap.mp htan) (Submodule.mem_comap.mp htr)
  · rw [codisjoint_iff_le_sup]
    intro δH _
    have hmem : δH.1 ∈ orbitTangentSubspace n p ⊔ transverseSubspace n p := by
      rw [orbitTangentSubspace_sup_transverseSubspace]
      exact δH.2
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
    let u' : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
      ⟨u, orbitTangentSubspace_le_selfAdjoint n p hu⟩
    let v' : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
      ⟨v, transverseSubspace_le_selfAdjoint n p hv⟩
    have huv' : u' + v' = δH := Subtype.ext huv
    exact huv' ▸ Submodule.add_mem_sup (Submodule.mem_comap.mpr hu) (Submodule.mem_comap.mpr hv)

/-- On transverse perturbations `δH ∈ transverseSubspace n p`, `hessianForm n p δH` simplifies
to `4 * Tr(δH²)`. -/
theorem hessianForm_eq_on_transverse {n p : ℕ} {δH : Matrix (Fin n) (Fin n) ℝ}
    (hδH : δH ∈ transverseSubspace n p) :
    hessianForm n p δH = 4 * (δH * δH).trace := by
  have hcomm : signatureRep n p * δH = δH * signatureRep n p :=
    (mem_transverseSubspace_iff.mp hδH).2
  have hanti : anticommutator (signatureRep n p) δH = (2 : ℝ) • (signatureRep n p * δH) := by
    rw [anticommutator_def, ← hcomm, two_smul]
  have hsq : anticommutator (signatureRep n p) δH * anticommutator (signatureRep n p) δH =
      (4 : ℝ) • (δH * δH) := by
    rw [hanti, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : (signatureRep n p * δH) * (signatureRep n p * δH) = δH * δH := by
      calc
        (signatureRep n p * δH) * (signatureRep n p * δH)
          = signatureRep n p * (δH * signatureRep n p) * δH := by simp only [Matrix.mul_assoc]
        _ = (signatureRep n p * signatureRep n p) * (δH * δH) := by
            rw [← hcomm]; simp only [Matrix.mul_assoc]
        _ = δH * δH := by rw [signatureRep_mul_self, Matrix.one_mul]
    rw [hmul]
    norm_num
  rw [hessianForm_def, hsq, Matrix.trace_smul, smul_eq_mul]

/-- **Strict positivity on transverse directions.** Every nonzero perturbation in
`transverseSubspace n p` has strictly positive Hessian form `0 < hessianForm n p δH` (so all
transverse components are auxiliary modes with positive mass when `0 < lam`). -/
theorem hessianForm_pos_on_transverse {n p : ℕ} {δH : Matrix (Fin n) (Fin n) ℝ}
    (hδH : δH ∈ transverseSubspace n p) (hne : δH ≠ 0) :
    0 < hessianForm n p δH := by
  rw [hessianForm_eq_on_transverse hδH]
  have hsymm : δH.IsSymm := (mem_transverseSubspace_iff.mp hδH).1
  have hge : 0 ≤ (δH * δH).trace := by
    rw [trace_sq_eq_sum_sq_of_isSymm_hw hsymm]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hne0 : (δH * δH).trace ≠ 0 := by
    rwa [ne_eq, trace_sq_eq_zero_iff_of_isSymm_hw hsymm]
  exact mul_pos (by norm_num) (lt_of_le_of_ne hge hne0.symm)

private lemma card_upper_lt (m : ℕ) :
    Fintype.card {q : Fin m × Fin m // q.1 < q.2} = m * (m - 1) / 2 := by
  rw [Fintype.card_subtype]
  have hsplit : Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2) =
      Finset.image (fun x : (_ : Fin m) × Fin m ↦ (x.2, x.1))
        (Finset.univ.sigma fun j : Fin m ↦ Finset.univ.filter (fun i : Fin m ↦ i < j)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_sigma, Prod.mk.injEq, Sigma.exists]
    exact ⟨fun hij ↦ ⟨j, i, hij, rfl, rfl⟩, fun ⟨j', i', hij, hi, hj⟩ ↦ hi ▸ hj ▸ hij⟩
  rw [hsplit, Finset.card_image_of_injective _ (fun a b h ↦ by
    cases a; cases b; simp only [Prod.mk.injEq] at h; rw [h.1, h.2]),
    Finset.card_sigma]
  have hfib : ∀ j : Fin m, (Finset.univ.filter (fun i : Fin m ↦ i < j)).card = j.val := by
    intro j
    have himg : Finset.univ.filter (fun i : Fin m ↦ i < j) =
        (Finset.range j.val).attach.image fun x ↦
          ⟨x.1, lt_trans (Finset.mem_range.mp x.2) j.isLt⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff, Fin.lt_def]
      exact ⟨fun h ↦ ⟨i.val, h, rfl⟩, fun ⟨k, hk, hkeq⟩ ↦ hkeq ▸ hk⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h))]
    simp
  simp only [hfib]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m]
  exact Finset.sum_range_id m

/-- Dimension of the real orthogonal Lie algebra `𝔬(n)` is `n * (n - 1) / 2`. -/
theorem finrank_orthogonalLieAlgebra (n : ℕ) :
    Module.finrank ℝ (Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin n))) =
      n * (n - 1) / 2 := by
  let e : Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin n)) ≃ₗ[ℝ]
      ({q : Fin n × Fin n // q.1 < q.2} → ℝ) :=
    { toFun := fun X q ↦ X.1 q.1.1 q.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨Matrix.of fun i j ↦
            if h : i < j then f ⟨(i, j), h⟩
            else if h' : j < i then -f ⟨(j, i), h'⟩ else 0,
          by
            rw [Matrix.mem_matrixLieSubmodule_orthogonal_iff]
            ext i j
            simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
            rcases lt_trichotomy i j with h | rfl | h
            · simp [h, asymm h]
            · simp
            · simp [h, asymm h]⟩
      left_inv := fun X ↦ by
        apply Subtype.ext
        ext i j
        have hskew := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
          (Matrix.mem_matrixLieSubmodule_orthogonal_iff.mp X.2)
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hskew
        simp only [Matrix.of_apply]
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simp only [lt_self_iff_false, ↓reduceDIte]; linarith
        · simp only [asymm h, ↓reduceDIte, h]
          linarith
      right_inv := fun f ↦ by
        ext ⟨⟨i, j⟩, hij⟩
        simp [hij] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, card_upper_lt]

private lemma splitFinEquiv_inl_lt {n p q : ℕ} (hpq : p + q = n) (i : Fin p) :
    (splitFinEquiv hpq (Sum.inl i)).val < p := by
  simp

private lemma splitFinEquiv_inr_not_lt {n p q : ℕ} (hpq : p + q = n) (j : Fin q) :
    ¬ (splitFinEquiv hpq (Sum.inr j)).val < p := by
  simp

private lemma submatrix_add_apply {n m : Type*} (A B : Matrix n n ℝ) (e : m → n) :
    (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl

private lemma submatrix_mul_equiv_same {n m : Type*} [Fintype n] [Fintype m]
    (A B : Matrix n n ℝ) (e : m ≃ n) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e :=
  (Matrix.submatrix_mul_equiv A B e e e).symm

private lemma submatrix_zero_apply {n m : Type*} (e : m → n) :
    (0 : Matrix n n ℝ).submatrix e e = 0 := rfl

private lemma signatureRep_submatrix_splitFinEquiv {n p q : ℕ} (hpq : p + q = n) :
    (signatureRep n p).submatrix (splitFinEquiv hpq) (splitFinEquiv hpq) =
      Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (1 : Matrix (Fin q) (Fin q) ℝ) := by
  ext r s
  rcases r with i | i <;> rcases s with j | j
  · have hlt := splitFinEquiv_inl_lt hpq i
    simp only [Matrix.submatrix_apply, signatureRep_apply, hlt, ↓reduceIte,
      Equiv.apply_eq_iff_eq, Sum.inl.injEq, Matrix.fromBlocks_apply₁₁, Matrix.neg_apply,
      Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  · have hne : Fin.castAdd q i ≠ Fin.natAdd p j := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp [Matrix.submatrix_apply, signatureRep_apply, hne]
  · have hne : Fin.natAdd p i ≠ Fin.castAdd q j := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp [Matrix.submatrix_apply, signatureRep_apply, hne]
  · have hnlt := splitFinEquiv_inr_not_lt hpq i
    simp only [Matrix.submatrix_apply, signatureRep_apply, hnlt, ↓reduceIte,
      Equiv.apply_eq_iff_eq, Sum.inr.injEq, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-- Dimension of the $O(n)$-orbit tangent subspace at `signatureRep n p` is `p * q` for
`p + q = n`. -/
theorem finrank_orbitTangentSubspace {n p q : ℕ} (hpq : p + q = n) :
    Module.finrank ℝ (orbitTangentSubspace n p) = p * q := by
  let eSplit := splitFinEquiv hpq
  have hdiag : (signatureRep n p).submatrix eSplit eSplit =
      Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (1 : Matrix (Fin q) (Fin q) ℝ) :=
    signatureRep_submatrix_splitFinEquiv hpq
  let e : orbitTangentSubspace n p ≃ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ :=
    { toFun := fun δH i j ↦ δH.1 (eSplit (Sum.inl i)) (eSplit (Sum.inr j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun B ↦
        ⟨Matrix.reindex eSplit eSplit (Matrix.fromBlocks 0 B Bᵀ 0), by
          rw [mem_orbitTangentSubspace_iff]
          refine ⟨?_, ?_⟩
          · simp only [Matrix.IsSymm, Matrix.reindex_apply, Matrix.transpose_submatrix,
              Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_transpose]
          · apply Matrix.submatrix_injective eSplit.surjective eSplit.surjective
            dsimp only
            rw [anticommutator_def, submatrix_zero_apply, submatrix_add_apply,
              submatrix_mul_equiv_same _ _ eSplit, submatrix_mul_equiv_same _ _ eSplit]
            simp only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
              Matrix.submatrix_id_id, hdiag, Matrix.fromBlocks_multiply, Matrix.neg_mul,
              Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
              add_zero, zero_add]
            ext (i | i) (j | j) <;> simp⟩
      left_inv := fun δH ↦ by
        apply Subtype.ext
        have hmem := mem_orbitTangentSubspace_iff.mp δH.2
        have hsym := hmem.1
        have hanti := hmem.2
        let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
          δH.1.submatrix eSplit eSplit
        have hM_anti : Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 * M +
            M * Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 = 0 := by
          calc
            Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 * M +
                M * Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1
              = (signatureRep n p).submatrix eSplit eSplit * M +
                  M * (signatureRep n p).submatrix eSplit eSplit := by rw [← hdiag]
            _ = (anticommutator (signatureRep n p) δH.1).submatrix eSplit eSplit := by
                rw [anticommutator_def, submatrix_add_apply,
                  ← submatrix_mul_equiv_same _ _ eSplit,
                  ← submatrix_mul_equiv_same _ _ eSplit]
            _ = 0 := by rw [hanti, submatrix_zero_apply]
        have h00 : ∀ i j : Fin p, M (Sum.inl i) (Sum.inl j) = 0 := fun i j ↦ by
          have hij := congrArg (fun X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
            X (Sum.inl i) (Sum.inl j)) hM_anti
          simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, neg_mul, one_mul, mul_neg,
            mul_one, zero_mul, mul_zero, ite_mul, mul_ite, Finset.sum_neg_distrib,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Finset.sum_const_zero, add_zero] at hij
          linarith
        have h11 : ∀ i j : Fin q, M (Sum.inr i) (Sum.inr j) = 0 := fun i j ↦ by
          have hij := congrArg (fun X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
            X (Sum.inr i) (Sum.inr j)) hM_anti
          simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, Matrix.one_apply, one_mul, mul_one, zero_mul, mul_zero, ite_mul,
            mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Finset.sum_const_zero, zero_add] at hij
          linarith
        have hM_eq : M = Matrix.fromBlocks 0 (fun i j ↦ δH.1 (eSplit (Sum.inl i))
            (eSplit (Sum.inr j))) (fun i j ↦ δH.1 (eSplit (Sum.inl i))
            (eSplit (Sum.inr j)))ᵀ 0 := by
          ext (i | i) (j | j)
          · rw [h00 i j]; rfl
          · rfl
          · have hsym' := congrFun (congrFun hsym.eq (eSplit (Sum.inr i))) (eSplit (Sum.inl j))
            simp only [Matrix.transpose_apply] at hsym' ⊢
            exact hsym'.symm
          · rw [h11 i j]; rfl
        calc
          Matrix.reindex eSplit eSplit (Matrix.fromBlocks 0 _ _ 0)
            = Matrix.reindex eSplit eSplit M := by rw [← hM_eq]
          _ = δH.1 := by
              simp only [M, Matrix.reindex_apply, Matrix.submatrix_submatrix,
                Equiv.self_comp_symm, Matrix.submatrix_id_id]
      right_inv := fun B ↦ by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₂] }
  rw [e.finrank_eq, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_self, mul_one]

/-- Dimension of the transverse auxiliary subspace at `signatureRep n p` is
`p * (p + 1) / 2 + q * (q + 1) / 2` for `p + q = n`. -/
theorem finrank_transverseSubspace {n p q : ℕ} (hpq : p + q = n) :
    Module.finrank ℝ (transverseSubspace n p) = p * (p + 1) / 2 + q * (q + 1) / 2 := by
  let eSplit := splitFinEquiv hpq
  have hdiag : (signatureRep n p).submatrix eSplit eSplit =
      Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (1 : Matrix (Fin q) (Fin q) ℝ) :=
    signatureRep_submatrix_splitFinEquiv hpq
  let e : transverseSubspace n p ≃ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
        selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ) :=
    { toFun := fun δH ↦
        (⟨Matrix.of fun i j ↦ δH.1 (eSplit (Sum.inl i)) (eSplit (Sum.inl j)), by
            rw [mem_selfAdjointSubmodule_iff]
            ext i j
            have hsym := congrFun (congrFun (mem_transverseSubspace_iff.mp δH.2).1.eq
              (eSplit (Sum.inl i))) (eSplit (Sum.inl j))
            simpa only [Matrix.transpose_apply, Matrix.of_apply] using hsym⟩,
         ⟨Matrix.of fun i j ↦ δH.1 (eSplit (Sum.inr i)) (eSplit (Sum.inr j)), by
            rw [mem_selfAdjointSubmodule_iff]
            ext i j
            have hsym := congrFun (congrFun (mem_transverseSubspace_iff.mp δH.2).1.eq
              (eSplit (Sum.inr i))) (eSplit (Sum.inr j))
            simpa only [Matrix.transpose_apply, Matrix.of_apply] using hsym⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨A, B⟩ ↦
        ⟨Matrix.reindex eSplit eSplit (Matrix.fromBlocks A.1 0 0 B.1), by
          rw [mem_transverseSubspace_iff]
          refine ⟨?_, ?_⟩
          · simp only [Matrix.IsSymm, Matrix.reindex_apply, Matrix.transpose_submatrix,
              Matrix.fromBlocks_transpose, Matrix.transpose_zero,
              (mem_selfAdjointSubmodule_iff.mp A.2).eq,
              (mem_selfAdjointSubmodule_iff.mp B.2).eq]
          · apply Matrix.submatrix_injective eSplit.surjective eSplit.surjective
            dsimp only
            rw [submatrix_mul_equiv_same _ _ eSplit, submatrix_mul_equiv_same _ _ eSplit]
            simp only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
              Matrix.submatrix_id_id, hdiag, Matrix.fromBlocks_multiply, Matrix.neg_mul,
              Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
              neg_zero, add_zero, zero_add]⟩
      left_inv := fun δH ↦ by
        apply Subtype.ext
        have hcomm := (mem_transverseSubspace_iff.mp δH.2).2
        let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
          δH.1.submatrix eSplit eSplit
        have hM_comm : Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 * M =
            M * Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 := by
          calc
            Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 * M
              = (signatureRep n p).submatrix eSplit eSplit * M := by rw [← hdiag]
            _ = (signatureRep n p * δH.1).submatrix eSplit eSplit :=
                (submatrix_mul_equiv_same _ _ eSplit).symm
            _ = (δH.1 * signatureRep n p).submatrix eSplit eSplit := by rw [hcomm]
            _ = M * (signatureRep n p).submatrix eSplit eSplit :=
                submatrix_mul_equiv_same _ _ eSplit
            _ = M * Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 := by rw [hdiag]
        have h01 : ∀ i : Fin p, ∀ j : Fin q, M (Sum.inl i) (Sum.inr j) = 0 := fun i j ↦ by
          have hij := congrArg (fun X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
            X (Sum.inl i) (Sum.inr j)) hM_comm
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            Matrix.neg_apply, Matrix.one_apply, neg_mul, one_mul, mul_one, zero_mul, mul_zero,
            ite_mul, mul_ite, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add] at hij
          linarith
        have h10 : ∀ i : Fin q, ∀ j : Fin p, M (Sum.inr i) (Sum.inl j) = 0 := fun i j ↦ by
          have hij := congrArg (fun X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
            X (Sum.inr i) (Sum.inl j)) hM_comm
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            Matrix.neg_apply, Matrix.one_apply, one_mul, mul_neg, mul_one, zero_mul, mul_zero,
            ite_mul, mul_ite, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add] at hij
          linarith
        have hM_eq : M = Matrix.fromBlocks
            (Matrix.of fun i j ↦ δH.1 (eSplit (Sum.inl i)) (eSplit (Sum.inl j))) 0 0
            (Matrix.of fun i j ↦ δH.1 (eSplit (Sum.inr i)) (eSplit (Sum.inr j))) := by
          ext (i | i) (j | j)
          · rfl
          · simp [h01 i j]
          · simp [h10 i j]
          · rfl
        calc
          Matrix.reindex eSplit eSplit (Matrix.fromBlocks _ 0 0 _)
            = Matrix.reindex eSplit eSplit M := by rw [← hM_eq]
          _ = δH.1 := by
              simp only [M, Matrix.reindex_apply, Matrix.submatrix_submatrix,
                Equiv.self_comp_symm, Matrix.submatrix_id_id]
      right_inv := fun ⟨A, B⟩ ↦ by
        apply Prod.ext <;> apply Subtype.ext <;> ext i j <;>
          simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂] }
  rw [e.finrank_eq, Module.finrank_prod, TauCeti.finrank_symmetricMatrix,
    TauCeti.finrank_symmetricMatrix]

/-- In four dimensions (`p + q = 4`), the transverse auxiliary subspace has dimension
`10 - p * q`, complementing the `p * q` orbit-tangent directions inside
`selfAdjoint.submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ)`. -/
theorem finrank_transverseSubspace_four {p q : ℕ} (hpq : p + q = 4) :
    Module.finrank ℝ (transverseSubspace 4 p) = 10 - p * q ∧
      Module.finrank ℝ (orbitTangentSubspace 4 p) +
        Module.finrank ℝ (transverseSubspace 4 p) = 10 := by
  rw [finrank_orbitTangentSubspace hpq, finrank_transverseSubspace hpq]
  rcases p with _ | _ | _ | _ | _ | p <;> rcases q with _ | _ | _ | _ | _ | q <;> omega

/-- **Gauge-orbit dimension identity.** For `p + q = n`,
`dim 𝔬(n) - dim 𝔬(p) - dim 𝔬(q) = p * q`, matching the dimension of the orbit-tangent subspace
`orbitTangentSubspace n p`. -/
theorem finrank_orthogonalLieAlgebra_coset {n p q : ℕ} (hpq : p + q = n) :
    Module.finrank ℝ (Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin n))) -
      Module.finrank ℝ (Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin p))) -
      Module.finrank ℝ (Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin q))) =
      p * q := by
  rw [finrank_orthogonalLieAlgebra n, finrank_orthogonalLieAlgebra p,
    finrank_orthogonalLieAlgebra q]
  have h2m : ∀ m : ℕ, 2 * (m * (m - 1) / 2) = m * (m - 1) := fun m ↦ by
    have hsum := Finset.sum_range_id_mul_two m
    rw [Finset.sum_range_id] at hsum
    omega
  have h_id : n * (n - 1) = p * (p - 1) + q * (q - 1) + 2 * (p * q) := by
    subst hpq
    rcases p with _ | p
    · simp
    · rcases q with _ | q
      · simp
      · have hsub : p + 1 + (q + 1) - 1 = p + q + 1 := by omega
        simp only [Nat.add_sub_cancel, hsub]
        ring
  have h_div : n * (n - 1) / 2 = p * (p - 1) / 2 + q * (q - 1) / 2 + p * q := by
    have h2n := h2m n
    have h2p := h2m p
    have h2q := h2m q
    omega
  omega

/-- Linear map `X ↦ X * H_{p,q} - H_{p,q} * X` generating the infinitesimal $O(n)$-orbit
directions at `signatureRep n p` from `X ∈ 𝔬(n)`. -/
def orbitTangentMap (n p : ℕ) :
    Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin n)) →ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  toFun X :=
    ⟨X.1 * signatureRep n p - signatureRep n p * X.1, by
      rw [mem_selfAdjointSubmodule_iff]
      have hskew : X.1ᵀ = -X.1 :=
        eq_neg_of_add_eq_zero_left (Matrix.mem_matrixLieSubmodule_orthogonal_iff.mp X.2)
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        (signatureRep_isSymm n p).eq, hskew, Matrix.neg_mul, Matrix.mul_neg]
      abel⟩
  map_add' X Y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' c X := by
    apply Subtype.ext
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- Evaluation formula for `orbitTangentMap`. -/
@[simp]
theorem coe_orbitTangentMap_apply (n p : ℕ)
    (X : Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin n))) :
    ((orbitTangentMap n p X :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ) =
      X.1 * signatureRep n p - signatureRep n p * X.1 := by rfl

/-- The range of `orbitTangentMap n p` inside
`selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` equals the null Hessian subspace
`orbitTangentSubspace n p`. -/
theorem range_orbitTangentMap (n p : ℕ) :
    LinearMap.range (orbitTangentMap n p) =
      (orbitTangentSubspace n p).comap
        (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)).subtype := by
  ext ⟨δH, hδH⟩
  rw [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype,
    mem_orbitTangentSubspace_iff_exists_lie]
  constructor
  · rintro ⟨⟨X, hX⟩, hEq⟩
    have hEq' := congrArg Subtype.val hEq
    exact ⟨X, hX, hEq'.symm⟩
  · rintro ⟨X, hX, hEq⟩
    exact ⟨⟨X, hX⟩, Subtype.ext hEq.symm⟩

/-- The kernel of `orbitTangentMap n p` consists precisely of skew-symmetric matrices commuting with
`signatureRep n p` (the stabilizer Lie algebra `𝔬(p) ⊕ 𝔬(q)`). -/
theorem mem_ker_orbitTangentMap_iff (n p : ℕ)
    (X : Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin n))) :
    X ∈ LinearMap.ker (orbitTangentMap n p) ↔
      X.1 * signatureRep n p = signatureRep n p * X.1 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, coe_orbitTangentMap_apply, Submodule.coe_zero,
    sub_eq_zero]

/-- Linear isomorphism `ker (orbitTangentMap n p) ≃ₗ[ℝ] 𝔬(p) × 𝔬(q)` when `p + q = n`. -/
def kerOrbitTangentMapEquiv {n p q : ℕ} (hpq : p + q = n) :
    LinearMap.ker (orbitTangentMap n p) ≃ₗ[ℝ]
      Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin p)) ×
        Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin q)) :=
  let eSplit := splitFinEquiv hpq
  have hdiag : (signatureRep n p).submatrix eSplit eSplit =
      Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (1 : Matrix (Fin q) (Fin q) ℝ) :=
    signatureRep_submatrix_splitFinEquiv hpq
  { toFun := fun X ↦
      (⟨Matrix.of fun i j ↦ X.1.1 (eSplit (Sum.inl i)) (eSplit (Sum.inl j)), by
          rw [Matrix.mem_matrixLieSubmodule_orthogonal_iff]
          have hskew := Matrix.mem_matrixLieSubmodule_orthogonal_iff.mp X.1.2
          ext i j
          have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
            M (eSplit (Sum.inl i)) (eSplit (Sum.inl j))) hskew
          simpa only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.zero_apply] using hij⟩,
       ⟨Matrix.of fun i j ↦ X.1.1 (eSplit (Sum.inr i)) (eSplit (Sum.inr j)), by
          rw [Matrix.mem_matrixLieSubmodule_orthogonal_iff]
          have hskew := Matrix.mem_matrixLieSubmodule_orthogonal_iff.mp X.1.2
          ext i j
          have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
            M (eSplit (Sum.inr i)) (eSplit (Sum.inr j))) hskew
          simpa only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
            Matrix.zero_apply] using hij⟩)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun ⟨A, B⟩ ↦
      ⟨⟨Matrix.reindex eSplit eSplit (Matrix.fromBlocks A.1 0 0 B.1), by
          rw [Matrix.mem_matrixLieSubmodule_orthogonal_iff]
          have hA := Matrix.mem_matrixLieSubmodule_orthogonal_iff.mp A.2
          have hB := Matrix.mem_matrixLieSubmodule_orthogonal_iff.mp B.2
          have hsum : (Matrix.fromBlocks A.1 0 0 B.1)ᵀ + Matrix.fromBlocks A.1 0 0 B.1 = 0 := by
            simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_add,
              hA, hB, add_zero, Matrix.fromBlocks_zero]
          ext i j
          simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Matrix.zero_apply]
          have hij := congrArg (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
            M (eSplit.symm i) (eSplit.symm j)) hsum
          simpa only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] using hij⟩,
        by
          rw [mem_ker_orbitTangentMap_iff]
          apply Matrix.submatrix_injective eSplit.surjective eSplit.surjective
          dsimp only
          rw [submatrix_mul_equiv_same _ _ eSplit, submatrix_mul_equiv_same _ _ eSplit]
          simp only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
            Matrix.submatrix_id_id, hdiag, Matrix.fromBlocks_multiply, Matrix.neg_mul,
            Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
            neg_zero, add_zero, zero_add]⟩
    left_inv := fun X ↦ by
      apply Subtype.ext; apply Subtype.ext
      have hcomm := (mem_ker_orbitTangentMap_iff n p X.1).mp X.2
      let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := X.1.1.submatrix eSplit eSplit
      have hM_comm : Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 * M =
          M * Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 := by
        calc
          Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 * M
            = (signatureRep n p).submatrix eSplit eSplit * M := by rw [← hdiag]
          _ = (signatureRep n p * X.1.1).submatrix eSplit eSplit :=
              (submatrix_mul_equiv_same _ _ eSplit).symm
          _ = (X.1.1 * signatureRep n p).submatrix eSplit eSplit := by rw [← hcomm]
          _ = M * (signatureRep n p).submatrix eSplit eSplit :=
              submatrix_mul_equiv_same _ _ eSplit
          _ = M * Matrix.fromBlocks (-1 : Matrix (Fin p) (Fin p) ℝ) 0 0 1 := by rw [hdiag]
      have h01 : ∀ i : Fin p, ∀ j : Fin q, M (Sum.inl i) (Sum.inr j) = 0 := fun i j ↦ by
        have hij := congrArg (fun Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
          Y (Sum.inl i) (Sum.inr j)) hM_comm
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          Matrix.neg_apply, Matrix.one_apply, neg_mul, one_mul, mul_one, zero_mul, mul_zero,
          ite_mul, mul_ite, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add] at hij
        linarith
      have h10 : ∀ i : Fin q, ∀ j : Fin p, M (Sum.inr i) (Sum.inl j) = 0 := fun i j ↦ by
        have hij := congrArg (fun Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ↦
          Y (Sum.inr i) (Sum.inl j)) hM_comm
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          Matrix.neg_apply, Matrix.one_apply, one_mul, mul_neg, mul_one, zero_mul, mul_zero,
          ite_mul, mul_ite, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add] at hij
        linarith
      have hM_eq : M = Matrix.fromBlocks
          (Matrix.of fun i j ↦ X.1.1 (eSplit (Sum.inl i)) (eSplit (Sum.inl j))) 0 0
          (Matrix.of fun i j ↦ X.1.1 (eSplit (Sum.inr i)) (eSplit (Sum.inr j))) := by
        ext (i | i) (j | j)
        · rfl
        · simp [h01 i j]
        · simp [h10 i j]
        · rfl
      calc
        Matrix.reindex eSplit eSplit (Matrix.fromBlocks _ 0 0 _)
          = Matrix.reindex eSplit eSplit M := by rw [← hM_eq]
        _ = X.1.1 := by
            simp only [M, Matrix.reindex_apply, Matrix.submatrix_submatrix,
              Equiv.self_comp_symm, Matrix.submatrix_id_id]
    right_inv := fun ⟨A, B⟩ ↦ by
      apply Prod.ext <;> apply Subtype.ext <;> ext i j <;>
        simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂] }

/-- Underlying matrix of `(kerOrbitTangentMapEquiv hpq).symm (A, B)`. -/
@[simp] theorem coe_kerOrbitTangentMapEquiv_symm_apply {n p q : ℕ} (hpq : p + q = n)
    (A : Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin p)))
    (B : Matrix.matrixLieSubmodule (Matrix.orthogonalMatrixSubgroup (Fin q))) :
    (((kerOrbitTangentMapEquiv hpq).symm (A, B) : LinearMap.ker (orbitTangentMap n p)) :
      Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex (splitFinEquiv hpq) (splitFinEquiv hpq) (Matrix.fromBlocks A.1 0 0 B.1) := by
  unfold kerOrbitTangentMapEquiv; rfl

/-- Dimension of `ker (orbitTangentMap n p)` is `p*(p-1)/2 + q*(q-1)/2` (`dim 𝔬(p) + dim 𝔬(q)`),
recovering `finrank (range (orbitTangentMap n p)) = p * q` via rank–nullity. -/
theorem finrank_ker_orbitTangentMap {n p q : ℕ} (hpq : p + q = n) :
    Module.finrank ℝ (LinearMap.ker (orbitTangentMap n p)) =
      p * (p - 1) / 2 + q * (q - 1) / 2 := by
  rw [(kerOrbitTangentMapEquiv hpq).finrank_eq, Module.finrank_prod,
    finrank_orthogonalLieAlgebra p, finrank_orthogonalLieAlgebra q]

end HessianAndSplitting

/-! ### 2. Topological Obstruction / Degeneracy Wall (`det H = 0`) -/

section DegeneracyWall

/-- **Topological obstruction to signature change.** Any continuous path
`γ : [0, 1] → Matrix (Fin n) (Fin n) ℝ` of real symmetric matrices whose negative inertia
differs between `t = 0` and `t = 1` must encounter a degenerate matrix `(γ t).det = 0`. -/
theorem exists_det_eq_zero_on_signature_change_path {n : ℕ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hherm : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsHermitian (γ t))
    (hne : Matrix.IsHermitian.negInertia (hherm 0 (Set.left_mem_Icc.mpr zero_le_one)) ≠
      Matrix.IsHermitian.negInertia (hherm 1 (Set.right_mem_Icc.mpr zero_le_one))) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (γ t).det = 0 := by
  by_contra hno
  push Not at hno
  have hunit : ∀ H ∈ γ '' Set.Icc (0 : ℝ) 1, IsUnit H.det := by
    rintro H ⟨t, ht, rfl⟩
    exact isUnit_iff_ne_zero.mpr (hno t ht)
  have hherm' : ∀ H ∈ γ '' Set.Icc (0 : ℝ) 1, Matrix.IsHermitian H := by
    rintro H ⟨t, ht, rfl⟩
    exact hherm t ht
  have heq := negInertia_eq_of_isPreconnected (isPreconnected_Icc.image γ hcont) hherm' hunit
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩ ⟨1, Set.right_mem_Icc.mpr zero_le_one, rfl⟩
  exact hne heq

/-- **Zero-eigenvalue and potential barrier on signature-change paths.** On any continuous
symmetric path `γ : [0, 1] → Matrix (Fin n) (Fin n) ℝ` changing negative inertia, there is a time
`t ∈ [0, 1]` where `(γ t).det = 0`, at least one eigenvalue vanishes, every composite metric
`compositeMetric e (γ t)` is degenerate, and `0 < quarticPotential lam (γ t)` when `0 < lam`. -/
theorem exists_zero_eigenvalue_on_signature_change_path {n : ℕ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hherm : ∀ t ∈ Set.Icc (0 : ℝ) 1, Matrix.IsHermitian (γ t))
    (hne : Matrix.IsHermitian.negInertia (hherm 0 (Set.left_mem_Icc.mpr zero_le_one)) ≠
      Matrix.IsHermitian.negInertia (hherm 1 (Set.right_mem_Icc.mpr zero_le_one))) :
    ∃ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      (γ t).det = 0 ∧
      (∃ i : Fin n, Matrix.IsHermitian.eigenvalues (hherm t ht) i = 0) ∧
      (∀ e : Matrix (Fin n) (Fin n) ℝ, (compositeMetric e (γ t)).det = 0) ∧
      (∀ {lam : ℝ}, 0 < lam → 0 < quarticPotential lam (γ t)) := by
  obtain ⟨t, ht, hdet⟩ := exists_det_eq_zero_on_signature_change_path hcont hherm hne
  have htHerm := hherm t ht
  have hsymm : (γ t).IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using htHerm
  have hnull : 0 < (γ t).nullity := by
    by_contra h0
    have h0' : (γ t).nullity = 0 := by omega
    exact ((Matrix.nullity_eq_zero_iff_det_ne_zero (γ t)).mp h0') hdet
  have hcard_pos : 0 < #{i : Fin n | htHerm.eigenvalues i = 0} := by
    rwa [Matrix.IsHermitian.card_eigenvalues_eq_zero htHerm]
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
  have heig : htHerm.eigenvalues i = 0 := (Finset.mem_filter.mp hi).2
  refine ⟨t, ht, hdet, ⟨i, heig⟩, fun e ↦ by rw [compositeMetric_det, hdet, mul_zero], ?_⟩
  intro lam hlam
  have hge := quarticPotential_nonneg hlam.le hsymm
  have hne_sq : γ t * γ t ≠ 1 := by
    intro hsq
    have hdet_sq : (γ t).det * (γ t).det = 1 := by
      rw [← Matrix.det_mul, hsq, Matrix.det_one]
    rw [hdet, zero_mul] at hdet_sq
    norm_num at hdet_sq
  have hne0 : quarticPotential lam (γ t) ≠ 0 := by
    rwa [ne_eq, quarticPotential_eq_zero_iff hlam hsymm]
  exact lt_of_le_of_ne hge hne0.symm

end DegeneracyWall

end Papers.arxiv_2510_07891
