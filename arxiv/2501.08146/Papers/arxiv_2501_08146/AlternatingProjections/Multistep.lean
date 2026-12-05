module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Papers.arxiv_2501_08146.Defs
public import Papers.arxiv_2501_08146.AlternatingProjections.Spectral

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.GelfandRadius
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Multi-Step Alternating Projections, Companion Matrix, and Lemma 7.1

Formalizes the general `τ`-step alternating projections recurrence, block companion system,
Schur-complement determinant identity, and spectral convergence rate (Lemma 7.1) from Section 7
("Acceleration of alternating projections") of Yushen Huang and Yifan Sun, *Proximal Flow Inspired
Multi-Step Methods* (`arXiv:2501.08146v1`), on `EuclideanSpace ℝ (Fin n)` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `altProjSeq`, `altProjSeq_init`, `altProjSeq_succ`, `altProjSeq_tau_eq`,
  `altProjSeq_eq_of_mem_inf`: multi-step alternating projection sequence reusing `multistepMix`.
* `altProjOpMatrix`, `companionBlockMatrix`, `altProjCompanionMatrix`, `altProjCompanionState`,
  `altProjCompanionState_eq_pow`: lifted `τ n × τ n` companion state recurrence.
* `det_companionBlockMatrix_sub_smul_one`, `det_companionBlockMatrix_sub_smul_one_laurent`,
  `altProjCompanionMatrix_det_sub_smul_one`: exact algebraic and Laurent Schur-complement
  determinant factorizations.
* `scalarCompanionMatrix`, `mem_spectrum_scalarCompanionMatrix_iff`, `scalarSeq`: `τ × τ` scalar
  companion matrix and scalar mode sequence.
* `lemma7_1_multistep_spectral_convergence`, `lemma7_1_multistep_exp_decay`: non-asymptotic and
  exponential multi-step residual convergence bounds when all characteristic roots satisfy
  `‖η‖ < r`.
* `counterexample_lemma7_1_reversed_coeff_order`, `counterexample_lemma7_1_rate_exp_neg_eta`:
  refutations of preprint typos in Lemma 7.1.

## Source correspondence

Anchored to `altproj_proof.tex` (`arXiv:2501.08146v1`, compiled
lines 33--168).

## Formalization Notes

* Lines 39 & 156--158: characteristic polynomial uses `(ξ_τ, ..., ξ_1)` vs `(ξ_2, ..., ξ_τ, ξ_1)`
  (`counterexample_lemma7_1_reversed_coeff_order`).
* Line 34: rate `O(exp(-η k))` vs `O(η^k) = O(exp((log η) k))`
  (`counterexample_lemma7_1_rate_exp_neg_eta`).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2501_08146

/-! ### Multi-Step Recurrence, Companion Matrix, and Lemma 7.1 -/

section MultiStepAltProj

/-- Multi-step alternating projection sequence: initialized at `x₀` for `k < τ`, and generated
by `x (k + 1) = altProjOp C₁ C₂ (multistepMix ξ x k)` for `k ≥ τ - 1`. -/
noncomputable def altProjSeq {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ξ : Fin τ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if k < τ then x₀
  else altProjOp C₁ C₂ (∑ i : Fin τ, ξ i • altProjSeq C₁ C₂ ξ x₀ (k - τ + i.1))
termination_by k
decreasing_by have := i.isLt; omega

/-- Initial constant segment `altProjSeq C₁ C₂ ξ x₀ k = x₀` for `k < τ`. -/
theorem altProjSeq_init {n τ : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (ξ : Fin τ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k < τ) :
    altProjSeq C₁ C₂ ξ x₀ k = x₀ := by rw [altProjSeq, ite_eq_left hk]

/-- Recurrence relation `altProjSeq C₁ C₂ ξ x₀ (k + 1) = altProjOp C₁ C₂ (multistepMix ξ x k)`
for `k ≥ τ - 1`. -/
theorem altProjSeq_succ {n τ : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (ξ : Fin τ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (hτ : 1 ≤ τ) {k : ℕ} (hk : τ - 1 ≤ k) :
    altProjSeq C₁ C₂ ξ x₀ (k + 1) =
      altProjOp C₁ C₂ (multistepMix ξ (altProjSeq C₁ C₂ ξ x₀) k) := by
  rw [altProjSeq, ite_eq_right (by omega : ¬ k + 1 < τ), multistepMix_def]

/-- Every iterate `altProjSeq C₁ C₂ ξ x₀ k` with `k ≥ τ` lies in `C₁`. -/
theorem altProjSeq_mem_left {n τ : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (ξ : Fin τ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (hτ : 1 ≤ τ) {k : ℕ} (hk : τ ≤ k) :
    altProjSeq C₁ C₂ ξ x₀ k ∈ C₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le hτ hk))
  rw [altProjSeq_succ C₁ C₂ ξ x₀ hτ (Nat.le_of_lt_succ (by simpa [Nat.succ_eq_add_one] using hk))]
  exact altProjOp_mem_left C₁ C₂ _

/-- First nontrivial multi-step iterate at index `τ` equals `altProjOp C₁ C₂ x₀` when weights
sum to `1`. -/
theorem altProjSeq_tau_eq {n τ : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (ξ : Fin τ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (hτ : 1 ≤ τ) (hξ : ∑ i, ξ i = 1) :
    altProjSeq C₁ C₂ ξ x₀ τ = altProjOp C₁ C₂ x₀ := by
  have hsucc := altProjSeq_succ C₁ C₂ ξ x₀ hτ (le_refl (τ - 1))
  rw [show τ - 1 + 1 = τ by omega, multistepMix_def] at hsucc
  rw [hsucc, show ∑ i : Fin τ, ξ i • altProjSeq C₁ C₂ ξ x₀ (τ - 1 + 1 - τ + i.1) = x₀ by
    calc _ = ∑ i : Fin τ, ξ i • x₀ := Finset.sum_congr rfl fun i _ ↦ by
            have := i.isLt; rw [altProjSeq_init C₁ C₂ ξ x₀ (by omega)]
      _ = (∑ i : Fin τ, ξ i) • x₀ := Finset.sum_smul.symm
      _ = x₀ := by rw [hξ, one_smul]]

/-- Fixed-point preservation: starting in `C₁ ⊓ C₂` leaves `altProjSeq` constant when `∑ ξ = 1`. -/
theorem altProjSeq_eq_of_mem_inf {n τ : ℕ} {C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {ξ : Fin τ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hτ : 1 ≤ τ) (hξ : ∑ i, ξ i = 1)
    (hx₀ : x₀ ∈ C₁ ⊓ C₂) (k : ℕ) : altProjSeq C₁ C₂ ξ x₀ k = x₀ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k τ with hk | hk
    · exact altProjSeq_init C₁ C₂ ξ x₀ hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le hτ hk))
      have hm : τ ≤ m + 1 := by simpa [Nat.succ_eq_add_one] using hk
      rw [altProjSeq_succ C₁ C₂ ξ x₀ hτ (by omega), multistepMix_def]
      rw [show ∑ i : Fin τ, ξ i • altProjSeq C₁ C₂ ξ x₀ (m + 1 - τ + i.1) = x₀ by
        calc _ = ∑ i : Fin τ, ξ i • x₀ :=
              Finset.sum_congr rfl fun i _ ↦ by have := i.isLt; rw [ih _ (by omega)]
          _ = (∑ i : Fin τ, ξ i) • x₀ := Finset.sum_smul.symm
          _ = x₀ := by rw [hξ, one_smul], altProjOp_eq_self_of_mem_inf hx₀]

/-- Matrix representation of `altProjOp C₁ C₂` in the standard orthonormal basis. -/
noncomputable def altProjOpMatrix {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ altProjOp C₁ C₂ (EuclideanSpace.single b 1) a

/-- Action of `altProjOpMatrix C₁ C₂` by matrix-vector multiplication equals `altProjOp C₁ C₂`. -/
lemma altProjOpMatrix_mulVec {n : ℕ} (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    (altProjOpMatrix C₁ C₂ *ᵥ (x : Fin n → ℝ)) a = altProjOp C₁ C₂ x a := by
  have hx : x = ∑ b : Fin n, (x b) • EuclideanSpace.single b (1 : ℝ) := by
    ext j; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.single]
    rw [Finset.sum_eq_single j]
    · simp
    · exact fun b _ hb ↦ by simp [hb.symm]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  conv_rhs => rw [hx, map_sum]
  simp only [Matrix.mulVec, dotProduct, altProjOpMatrix, Matrix.of_apply, map_smul,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- General `τ × τ` block companion matrix with `n × n` block matrix `P` and weights `ξ`. -/
def companionBlockMatrix {R : Type*} [CommRing R] {τ n : ℕ}
    (P : Matrix (Fin n) (Fin n) R) (ξ : Fin τ → R) :
    Matrix (Fin τ × Fin n) (Fin τ × Fin n) R :=
  Matrix.of fun (r, a) (j, b) ↦
    if r.1 = 0 then ξ j.rev * P a b else if r.1 = j.1 + 1 then (if a = b then 1 else 0) else 0

/-- Block companion matrix `A` for multi-step alternating projections with weights `ξ`. -/
noncomputable def altProjCompanionMatrix {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ξ : Fin τ → ℝ) :
    Matrix (Fin τ × Fin n) (Fin τ × Fin n) ℝ := companionBlockMatrix (altProjOpMatrix C₁ C₂) ξ

/-- Lifted companion state vector `z^{(k)} = [x^{(k + τ - 1)}; ...; x^{(k)}]` in `ℝ^{τ n}`. -/
noncomputable def altProjCompanionState {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ξ : Fin τ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Fin τ × Fin n → ℝ :=
  fun (r, a) ↦ altProjSeq C₁ C₂ ξ x₀ (k + τ - 1 - r.1) a

/-- Initial lifted companion state at `k = 0` repeats `x₀` across all `τ` blocks. -/
theorem altProjCompanionState_zero {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ξ : Fin τ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    altProjCompanionState C₁ C₂ ξ x₀ 0 = fun p ↦ x₀ p.2 := by
  ext ⟨r, a⟩; have := r.pos; simp only [altProjCompanionState, zero_add]
  rw [altProjSeq_init C₁ C₂ ξ x₀ (by omega)]

/-- One-step lifted companion evolution `z^{(k+1)} = A z^{(k)}`. -/
theorem altProjCompanionState_succ {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ξ : Fin τ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hτ : 1 ≤ τ) (k : ℕ) :
    altProjCompanionState C₁ C₂ ξ x₀ (k + 1) =
      altProjCompanionMatrix C₁ C₂ ξ *ᵥ altProjCompanionState C₁ C₂ ξ x₀ k := by
  ext ⟨r, a⟩; have hr_lt := r.isLt; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  by_cases hr0 : r.1 = 0
  · simp only [altProjCompanionState, hr0, Nat.sub_zero, altProjCompanionMatrix,
      companionBlockMatrix, Matrix.of_apply, ↓reduceIte]
    rw [show k + 1 + τ - 1 = (k + τ - 1) + 1 by omega,
      altProjSeq_succ C₁ C₂ ξ x₀ hτ (by omega), multistepMix_def, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]; rw [← Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; have hj_lt := j.isLt
    change ξ (Fin.revPerm j) * altProjOp C₁ C₂ (altProjSeq C₁ C₂ ξ x₀
      (k + τ - 1 + 1 - τ + (Fin.revPerm j).1)) a = _
    rw [show k + τ - 1 + 1 - τ + (Fin.revPerm j).1 = k + τ - 1 - j.1 by
        simp only [Fin.revPerm_apply, Fin.val_rev]; omega,
      ← altProjOpMatrix_mulVec C₁ C₂ _ a, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by
      change ξ j.rev * (altProjOpMatrix C₁ C₂ a b * _) = (ξ j.rev * altProjOpMatrix C₁ C₂ a b) * _
      ring
  · have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero hr0; let rprev : Fin τ := ⟨r.1 - 1, by omega⟩
    simp only [altProjCompanionState, altProjCompanionMatrix, companionBlockMatrix,
      Matrix.of_apply, hr0, ↓reduceIte]; rw [Finset.sum_eq_single rprev]
    · rw [Finset.sum_eq_single a]
      · simp [show r.1 = rprev.1 + 1 by dsimp [rprev]; omega, Nat.sub_add_eq, Nat.sub_right_comm]
      · exact fun b _ hb ↦ by simp [hb.symm]
      · exact fun ha ↦ absurd (Finset.mem_univ a) ha
    · exact fun j _ hj ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [show r.1 ≠ j.1 + 1 from fun heq ↦ hj (Fin.ext (by simp [rprev]; omega))]
    · exact fun hrp ↦ absurd (Finset.mem_univ rprev) hrp

/-- Matrix power representation `z^{(k)} = A^k z^{(0)}` of the companion state. -/
theorem altProjCompanionState_eq_pow {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ξ : Fin τ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hτ : 1 ≤ τ) (k : ℕ) :
    altProjCompanionState C₁ C₂ ξ x₀ k =
      (altProjCompanionMatrix C₁ C₂ ξ ^ k) *ᵥ altProjCompanionState C₁ C₂ ξ x₀ 0 := by
  induction k with | zero => simp | succ k ih =>
    rw [altProjCompanionState_succ C₁ C₂ ξ x₀ hτ k, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Extraction of the alternating projection residual `r(x^{(k)})` from the bottom block of
`altProjCompanionState`. -/
theorem altProjResidual_altProjSeq_from_state {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ξ : Fin τ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hτ : 1 ≤ τ) (k : ℕ) (a : Fin n) :
    altProjResidual C₁ C₂ (altProjSeq C₁ C₂ ξ x₀ k) a =
      ((1 - altProjOpMatrix C₁ C₂) *ᵥ
        fun b ↦ altProjCompanionState C₁ C₂ ξ x₀ k (⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩, b)) a := by
  have hbot : (fun b ↦ altProjCompanionState C₁ C₂ ξ x₀ k
      (⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩, b)) = (altProjSeq C₁ C₂ ξ x₀ k : Fin n → ℝ) := by
    ext b; simp only [altProjCompanionState]; rw [show k + τ - 1 - (τ - 1) = k by omega]
  rw [hbot, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, altProjOpMatrix_mulVec,
    altProjResidual_def]; rfl

private def companionUpperTri {R : Type*} [CommRing R] {τ n : ℕ} (η : R) :
    Matrix (Fin τ × Fin n) (Fin τ × Fin n) R :=
  Matrix.of fun (i, a) (j, b) ↦ if i.1 ≤ j.1 ∧ a = b then η ^ (j.1 - i.1) else 0

private lemma det_companionUpperTri {R : Type*} [CommRing R] {τ n : ℕ} (η : R) :
    (companionUpperTri (τ := τ) (n := n) η).det = 1 := by
  have hbt : (companionUpperTri (τ := τ) (n := n) η).BlockTriangular Prod.fst := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij; simp only [companionUpperTri, Matrix.of_apply]
    split_ifs with h <;> [exact absurd h.1 (not_le_of_gt hij); rfl]
  rw [hbt.det_fintype]; refine Finset.prod_eq_one fun r _ ↦ ?_
  have hsq : (companionUpperTri (τ := τ) (n := n) η).toSquareBlock Prod.fst r = 1 := by
    ext ⟨⟨i, a⟩, hi⟩ ⟨⟨j, b⟩, hj⟩
    have hi' : i = r := hi; have hj' : j = r := hj; subst hi' hj'
    simp only [Matrix.toSquareBlock_def, companionUpperTri, Matrix.of_apply, le_refl,
      Nat.sub_self, pow_zero, true_and, Matrix.one_apply]
    by_cases hab : a = b <;> [subst hab; simp [hab]]; simp
  rw [hsq, Matrix.det_one]

/-- Exact Schur-complement polynomial determinant identity for `companionBlockMatrix P ξ`:
`det (A - η I) = (-1)^((τ - 1) n) det ((∑ s, ξ_s η^s) P - η^τ I)`. -/
theorem det_companionBlockMatrix_sub_smul_one {R : Type*} [CommRing R] {τ n : ℕ}
    (hτ : 1 ≤ τ) (P : Matrix (Fin n) (Fin n) R) (ξ : Fin τ → R) (η : R) :
    (companionBlockMatrix P ξ - η • (1 : Matrix (Fin τ × Fin n) (Fin τ × Fin n) R)).det =
      (-1 : R) ^ ((τ - 1) * n) *
        ((∑ s : Fin τ, ξ s * η ^ s.1) • P - η ^ τ • (1 : Matrix (Fin n) (Fin n) R)).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hτ); rw [Nat.succ_sub_one]
  let A := companionBlockMatrix P ξ; let U := companionUpperTri (τ := m + 1) (n := n) η
  let M := (A - η • 1) * U
  have hdet_M : M.det = (A - η • 1).det := by rw [Matrix.det_mul, det_companionUpperTri, mul_one]
  let σ : Equiv.Perm (Fin (m + 1)) := (Fin.cycleRange (Fin.last m)).symm
  let π : Equiv.Perm (Fin (m + 1) × Fin n) := Equiv.prodCongrLeft (fun _ ↦ σ)
  have hsign : (Equiv.Perm.sign π : R) = (-1 : R) ^ (m * n) := by
    rw [Equiv.Perm.sign_prodCongrLeft (fun _ ↦ σ), show Equiv.Perm.sign σ = (-1 : ℤˣ) ^ m by
      simp [σ]]; simp [Finset.prod_const, Units.val_pow_eq_pow_val, pow_mul]
  let N : Matrix (Fin (m + 1) × Fin n) (Fin (m + 1) × Fin n) R := M.submatrix id π
  have hdet_N : N.det = (-1 : R) ^ (m * n) * (A - η • 1).det := by
    rw [← Matrix.det_transpose N, show (Nᵀ).det = (Mᵀ.submatrix π id).det from rfl,
      Matrix.det_permute, Matrix.det_transpose, hdet_M, hsign]
  have hσ_zero : σ 0 = Fin.last m := (Equiv.symm_apply_eq _).2 (by simp [Fin.cycleRange_last])
  have hσ_succ : ∀ j : Fin (m + 1), j.1 ≠ 0 → (σ j).1 = j.1 - 1 := fun j hj0 ↦ by
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0; let j0 : Fin (m + 1) := ⟨j', by omega⟩
    have hlt : j0 < Fin.last m := by simp [Fin.lt_def, j0, Fin.last]; omega
    nth_rw 1 [show j = Fin.cycleRange (Fin.last m) j0 from
      Fin.ext (by rw [Fin.coe_cycleRange_of_lt hlt]; exact hj')]
    rw [show σ (Fin.cycleRange (Fin.last m) j0) = j0 from Equiv.symm_apply_apply _ _]
    dsimp [j0]; omega
  have hM_row0 : ∀ a b : Fin n, M (0, a) (Fin.last m, b) =
      ((∑ s : Fin (m + 1), ξ s * η ^ s.1) • P - η ^ (m + 1) • 1) a b := fun a b ↦ by
    simp only [M, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_boole, A, U, companionBlockMatrix, companionUpperTri,
      Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_last]
    have hsum_c : ∀ k : Fin (m + 1), (∑ c : Fin n,
        (ξ k.rev * P a c - (if (0, a) = (k, c) then η else 0)) *
          if k.1 ≤ m ∧ c = b then η ^ (m - k.1) else 0) =
        (ξ k.rev * P a b - (if k.1 = 0 ∧ a = b then η else 0)) * η ^ (m - k.1) := fun k ↦ by
      have hk_le : k.1 ≤ m := Nat.lt_succ_iff.1 k.isLt; rw [Finset.sum_eq_single b]
      · rw [show (if k.1 ≤ m ∧ b = b then η ^ (m - k.1) else 0) = η ^ (m - k.1) by simp [hk_le]]
        congr 2; by_cases hk0 : k.1 = 0 <;> by_cases hab : a = b
        · have hk' : k = 0 := Fin.ext hk0; subst hk' hab; simp
        · simp [hk0, hab]
        · simp [hk0, show (0 : Fin (m + 1)) ≠ k from fun h ↦ hk0 (congrArg Fin.val h).symm]
        · simp [hk0, hab]
      · exact fun c _ hcb ↦ by simp [hcb]
      · exact fun hb ↦ absurd (Finset.mem_univ b) hb
    simp_rw [hsum_c, sub_mul, Finset.sum_sub_distrib]
    rw [show (∑ k : Fin (m + 1), ξ k.rev * P a b * η ^ (m - k.1)) =
        (∑ s : Fin (m + 1), ξ s * η ^ s.1) * P a b by
      rw [← Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; have := k.isLt
      simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
      rw [show m - (m + 1 - (k.1 + 1)) = k.1 by omega]; ring,
      show (∑ k : Fin (m + 1), (if k.1 = 0 ∧ a = b then η else 0) * η ^ (m - k.1)) =
        if a = b then η ^ (m + 1) else 0 by
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · by_cases hab : a = b <;> simp [hab, pow_succ']
      · exact fun k _ hk0 ↦ by simp [show k.1 ≠ 0 from fun h ↦ hk0 (Fin.ext h)]
      · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0]
  have hM_row_succ : ∀ (r : Fin (m + 1)) (hr : r.1 ≠ 0) (a : Fin n) (j : Fin (m + 1))
      (b : Fin n), M (r, a) (j, b) = if r.1 - 1 = j.1 ∧ a = b then 1 else 0 := fun r hr a j b ↦ by
    simp only [M, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_boole, A, U, companionBlockMatrix, companionUpperTri,
      Matrix.of_apply, hr, ↓reduceIte]
    have hinner : ∀ k : Fin (m + 1), (∑ c : Fin n, ((if r.1 = k.1 + 1 then
        if a = c then (1 : R) else 0 else 0) - (if (r, a) = (k, c) then η else 0)) *
          if k.1 ≤ j.1 ∧ c = b then η ^ (j.1 - k.1) else 0) =
        ((if r.1 = k.1 + 1 then if a = b then (1 : R) else 0 else 0) -
          (if r = k ∧ a = b then η else 0)) * (if k.1 ≤ j.1 then η ^ (j.1 - k.1) else 0) :=
      fun k ↦ by
      rw [Finset.sum_eq_single b]; · simp [Prod.mk.injEq]
      · exact fun c _ hcb ↦ by simp [hcb]
      · exact fun hb ↦ absurd (Finset.mem_univ b) hb
    simp_rw [hinner, sub_mul, Finset.sum_sub_distrib]
    let rprev : Fin (m + 1) := ⟨r.1 - 1, by omega⟩
    have ht1 : (∑ k : Fin (m + 1), (if r.1 = k.1 + 1 then if a = b then (1 : R) else 0 else 0) *
        (if k.1 ≤ j.1 then η ^ (j.1 - k.1) else 0)) =
        if rprev.1 ≤ j.1 ∧ a = b then η ^ (j.1 - rprev.1) else 0 := by
      rw [Finset.sum_eq_single rprev]
      · rw [ite_eq_left (by simp [rprev]; omega : r.1 = rprev.1 + 1)]
        by_cases hle : rprev.1 ≤ j.1 <;> by_cases hab : a = b <;> simp [hle, hab]
      · exact fun k _ hk ↦ by
          simp [show r.1 ≠ k.1 + 1 from fun h ↦ hk (Fin.ext (by simp [rprev]; omega))]
      · exact fun hrp ↦ absurd (Finset.mem_univ rprev) hrp
    have ht2 : (∑ k : Fin (m + 1), (if r = k ∧ a = b then η else 0) *
        (if k.1 ≤ j.1 then η ^ (j.1 - k.1) else 0)) =
        if r.1 ≤ j.1 ∧ a = b then η * η ^ (j.1 - r.1) else 0 := by
      rw [Finset.sum_eq_single r]
      · by_cases hle : r.1 ≤ j.1 <;> by_cases hab : a = b <;> simp [hle, hab]
      · exact fun k _ hk ↦ by simp [hk.symm]
      · exact fun hr' ↦ absurd (Finset.mem_univ r) hr'
    rw [ht1, ht2]; by_cases hab : a = b
    · by_cases h1 : r.1 - 1 = j.1
      · simp [rprev, hab, h1, show ¬ r.1 ≤ j.1 by omega]
      · by_cases hle : r.1 ≤ j.1
        · simp [rprev, hab, h1, hle, show rprev.1 ≤ j.1 by simp [rprev]; omega,
            show j.1 - rprev.1 = (j.1 - r.1) + 1 by simp [rprev]; omega, pow_succ']
        · simp [rprev, hab, h1, hle, show ¬ rprev.1 ≤ j.1 by simp [rprev]; omega]
    · simp [hab]
  let p : Fin (m + 1) × Fin n → Prop := fun q ↦ q.1.1 = 0
  have hN_bot : ∀ i, ¬ p i → ∀ j, p j → N i j = 0 := by
    rintro ⟨r, a⟩ hr ⟨j, b⟩ hj; change M (r, a) (σ j, b) = 0
    rw [hM_row_succ r hr a (σ j) b, show j = 0 from Fin.ext hj, hσ_zero, Fin.val_last]
    by_cases h_eq : r.1 - 1 = m ∧ a = b <;> [exact absurd r.isLt (by omega); simp [h_eq]]
  rw [Matrix.twoBlockTriangular_det N p hN_bot] at hdet_N
  let e₀ : Fin n ≃ {q : Fin (m + 1) × Fin n // p q} :=
    { toFun a := ⟨(0, a), rfl⟩, invFun q := q.1.2, left_inv _ := rfl,
      right_inv q := Subtype.ext (Prod.ext (Fin.ext q.2.symm) rfl) }
  have hblock1 : (N.toSquareBlockProp p).reindex e₀.symm e₀.symm =
      (∑ s : Fin (m + 1), ξ s * η ^ s.1) • P - η ^ (m + 1) • 1 := by
    ext a b; simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.toSquareBlockProp_def, e₀, Equiv.coe_fn_mk, N, id_eq]
    change M (0, a) (σ 0, b) = _; rw [hσ_zero, hM_row0]
  have hblock2 : N.toSquareBlockProp (fun q ↦ ¬ p q) = 1 := by
    ext ⟨⟨r, a⟩, hr⟩ ⟨⟨j, b⟩, hj⟩
    have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero hr; have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
    simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, N, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]; change M (r, a) (σ j, b) = _; rw [hM_row_succ r hr a (σ j) b, hσ_succ j hj]
    by_cases h1 : r.1 - 1 = j.1 - 1 ∧ a = b
    · have hrj : r = j := Fin.ext (by omega); have hab : a = b := h1.2; subst hrj hab; simp
    · have h2 : ¬ (⟨(r, a), hr⟩ : {q : Fin (m + 1) × Fin n // ¬ p q}) = ⟨(j, b), hj⟩ := fun h ↦
        h1 (by have hp := congrArg Subtype.val h; simp only [Prod.ext_iff] at hp
               exact ⟨by have := congrArg Fin.val hp.1; omega, hp.2⟩)
      simp [h1, h2]
  rw [show (N.toSquareBlockProp p).det =
      ((∑ s : Fin (m + 1), ξ s * η ^ s.1) • P - η ^ (m + 1) • 1).det by
    rw [← hblock1, Matrix.det_reindex_self], hblock2, Matrix.det_one, mul_one] at hdet_N
  have hres := congrArg ((-1 : R) ^ (m * n) * ·) hdet_N
  rw [← mul_assoc, show (-1 : R) ^ (m * n) * (-1 : R) ^ (m * n) = 1 by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow], one_mul] at hres; exact hres.symm

/-- Laurent Schur-complement determinant identity for `η ≠ 0`:
`det (A - η I) = (-η)^((τ - 1) n) det ((∑ s, ξ_s η^(s + 1 - τ)) P - η I)`. -/
theorem det_companionBlockMatrix_sub_smul_one_laurent {τ n : ℕ} (hτ : 1 ≤ τ)
    (P : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin τ → ℂ) {η : ℂ} (hη : η ≠ 0) :
    (companionBlockMatrix P ξ - η • (1 : Matrix (Fin τ × Fin n) (Fin τ × Fin n) ℂ)).det =
      (-η) ^ ((τ - 1) * n) *
        ((∑ s : Fin τ, ξ s * η ^ ((s.1 : ℤ) + 1 - (τ : ℤ))) • P -
          η • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
  rw [det_companionBlockMatrix_sub_smul_one hτ P ξ η]
  have hfac : ((∑ s : Fin τ, ξ s * η ^ s.1) • P - η ^ τ • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      η ^ (τ - 1) • ((∑ s : Fin τ, ξ s * η ^ ((s.1 : ℤ) + 1 - (τ : ℤ))) • P - η • 1) := by
    rw [smul_sub, smul_smul, smul_smul, Finset.mul_sum]; congr 1
    · congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_left_comm, ← zpow_natCast η (τ - 1), ← zpow_add₀ hη,
        show ((τ - 1 : ℕ) : ℤ) + ((s.1 : ℤ) + 1 - (τ : ℤ)) = (s.1 : ℤ) by omega, zpow_natCast]
    · congr 1; rw [← pow_succ, Nat.sub_add_cancel hτ]
  rw [hfac, Matrix.det_smul, Fintype.card_fin, ← mul_assoc,
    show (-1 : ℂ) ^ ((τ - 1) * n) * (η ^ (τ - 1)) ^ n = (-η) ^ ((τ - 1) * n) by
      rw [← pow_mul, mul_comm (τ - 1) n, pow_mul, pow_mul, ← mul_pow ((-1 : ℂ) ^ n) (η ^ n) (τ - 1),
        ← mul_pow (-1 : ℂ) η n, neg_one_mul, ← pow_mul, mul_comm n (τ - 1)]]

/-- Characteristic determinant factorization for `altProjCompanionMatrix C₁ C₂ ξ` over `ℂ`. -/
theorem altProjCompanionMatrix_det_sub_smul_one {n τ : ℕ} (hτ : 1 ≤ τ)
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (ξ : Fin τ → ℝ) (η : ℂ) :
    ((altProjCompanionMatrix C₁ C₂ ξ).map (algebraMap ℝ ℂ) -
        η • (1 : Matrix (Fin τ × Fin n) (Fin τ × Fin n) ℂ)).det =
      (-1 : ℂ) ^ ((τ - 1) * n) *
        ((∑ s : Fin τ, (ξ s : ℂ) * η ^ s.1) • ((altProjOpMatrix C₁ C₂).map (algebraMap ℝ ℂ)) -
          η ^ τ • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
  have hmap : (altProjCompanionMatrix C₁ C₂ ξ).map (algebraMap ℝ ℂ) =
      companionBlockMatrix ((altProjOpMatrix C₁ C₂).map (algebraMap ℝ ℂ)) (fun s ↦ (ξ s : ℂ)) := by
    ext ⟨r, a⟩ ⟨j, b⟩
    simp only [Matrix.map_apply, altProjCompanionMatrix, companionBlockMatrix, Matrix.of_apply]
    split_ifs <;> simp
  rw [hmap]; exact det_companionBlockMatrix_sub_smul_one hτ _ _ η

/-- `τ × τ` scalar companion matrix associated with scalar mode `μ` and weights `ξ`. -/
def scalarCompanionMatrix {R : Type*} [CommRing R] (τ : ℕ) (ξ : Fin τ → R) (μ : R) :
    Matrix (Fin τ) (Fin τ) R :=
  Matrix.of fun r j ↦ if r.1 = 0 then ξ j.rev * μ else if r.1 = j.1 + 1 then 1 else 0

/-- Characteristic determinant of `scalarCompanionMatrix τ ξ μ`. -/
theorem det_scalarCompanionMatrix_sub_smul_one {R : Type*} [CommRing R] {τ : ℕ} (hτ : 1 ≤ τ)
    (ξ : Fin τ → R) (μ η : R) :
    (scalarCompanionMatrix τ ξ μ - η • (1 : Matrix (Fin τ) (Fin τ) R)).det =
      (-1 : R) ^ (τ - 1) * ((∑ s : Fin τ, ξ s * η ^ s.1) * μ - η ^ τ) := by
  let e : Fin τ × Fin 1 ≃ Fin τ := Equiv.prodUnique (Fin τ) (Fin 1)
  let P : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ μ
  have hes : ∀ x : Fin τ, e.symm x = (x, 0) := fun _ ↦ rfl
  have hre : (companionBlockMatrix P ξ -
      η • (1 : Matrix (Fin τ × Fin 1) (Fin τ × Fin 1) R)).reindex e e =
      scalarCompanionMatrix τ ξ μ - η • 1 := by
    ext r j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, companionBlockMatrix, scalarCompanionMatrix,
      P, Matrix.of_apply, hes]; simp [Prod.mk.injEq]
  rw [← hre, Matrix.det_reindex_self, det_companionBlockMatrix_sub_smul_one hτ P ξ η, mul_one,
    Matrix.det_fin_one]; simp [P]

/-- Exact spectrum characterization of `scalarCompanionMatrix τ ξ μ` over `ℂ`. -/
theorem mem_spectrum_scalarCompanionMatrix_iff {τ : ℕ} (hτ : 1 ≤ τ)
    (ξ : Fin τ → ℂ) (μ η : ℂ) :
    η ∈ spectrum ℂ (scalarCompanionMatrix τ ξ μ) ↔
      (∑ s : Fin τ, ξ s * η ^ s.1) * μ = η ^ τ := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, show η • (1 : Matrix (Fin τ) (Fin τ) ℂ) -
      scalarCompanionMatrix τ ξ μ = -(scalarCompanionMatrix τ ξ μ - η • 1) by abel,
    Matrix.det_neg, Fintype.card_fin, det_scalarCompanionMatrix_sub_smul_one hτ, mul_eq_zero,
    mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num)),
    or_iff_right (pow_ne_zero _ (by norm_num)), sub_eq_zero]

/-- Scalar `τ`-step sequence generated by `s_k = 1` for `k < τ` and
`s_{k+1} = μ ∑_{j=0}^{τ-1} ξ_j s_{k+1-τ+j}` for `k ≥ τ - 1`. -/
noncomputable def scalarSeq {τ : ℕ} (ξ : Fin τ → ℝ) (μ : ℝ) (k : ℕ) : ℝ :=
  if k < τ then 1 else μ * ∑ s : Fin τ, ξ s * scalarSeq ξ μ (k - τ + s.1)
termination_by k
decreasing_by have := s.isLt; omega

/-- Initial constant values `scalarSeq ξ μ k = 1` for `k < τ`. -/
theorem scalarSeq_init {τ : ℕ} (ξ : Fin τ → ℝ) (μ : ℝ) {k : ℕ} (hk : k < τ) :
    scalarSeq ξ μ k = 1 := by rw [scalarSeq, ite_eq_left hk]

/-- Recurrence relation for `scalarSeq ξ μ (k + 1)` when `τ - 1 ≤ k`. -/
theorem scalarSeq_succ {τ : ℕ} (hτ : 1 ≤ τ) (ξ : Fin τ → ℝ) (μ : ℝ) {k : ℕ} (hk : τ - 1 ≤ k) :
    scalarSeq ξ μ (k + 1) = μ * ∑ s : Fin τ, ξ s * scalarSeq ξ μ (k + 1 - τ + s.1) := by
  rw [scalarSeq, ite_eq_right (by omega : ¬ k + 1 < τ)]

/-- Eigenvalue `μ = 1` leaves `scalarSeq ξ 1 k = 1` invariant whenever `∑ s, ξ s = 1`. -/
theorem scalarSeq_one {τ : ℕ} (hτ : 1 ≤ τ) {ξ : Fin τ → ℝ} (hξ : ∑ s, ξ s = 1) (k : ℕ) :
    scalarSeq ξ 1 k = 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k τ with hk | hk
    · exact scalarSeq_init ξ 1 hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le hτ hk))
      rw [scalarSeq_succ hτ ξ 1 (Nat.le_of_lt_succ (by simpa [Nat.succ_eq_add_one] using hk)),
        one_mul]
      calc ∑ s : Fin τ, ξ s * scalarSeq ξ 1 (m + 1 - τ + s.1)
          = ∑ s : Fin τ, ξ s * 1 :=
            Finset.sum_congr rfl fun s _ ↦ by have := s.isLt; rw [ih _ (by omega)]
        _ = 1 := by simp [hξ]

private lemma scalarCompanionMatrix_pow_mulVec {τ : ℕ} (hτ : 1 ≤ τ) (ξ : Fin τ → ℝ) (μ : ℝ)
    (k : ℕ) (r : Fin τ) :
    ((scalarCompanionMatrix τ (fun s ↦ (ξ s : ℂ)) (μ : ℂ) ^ k) *ᵥ fun _ ↦ (1 : ℂ)) r =
      (scalarSeq ξ μ (k + τ - 1 - r.1) : ℂ) := by
  induction k generalizing r with
  | zero =>
    have := r.isLt
    rw [pow_zero, Matrix.one_mulVec, scalarSeq_init ξ μ (by omega : 0 + τ - 1 - r.1 < τ)]; simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    have hr := r.isLt; by_cases hr0 : r.1 = 0
    · rw [← Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)]
      have hsum : (∑ x : Fin τ, scalarCompanionMatrix τ (fun s ↦ (ξ s : ℂ)) (μ : ℂ) r
          (Fin.revPerm x) * ((scalarCompanionMatrix τ (fun s ↦ (ξ s : ℂ)) (μ : ℂ) ^ k) *ᵥ
            fun _ ↦ (1 : ℂ)) (Fin.revPerm x)) =
          ((μ * ∑ s : Fin τ, ξ s * scalarSeq ξ μ (k + s.1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_; have hs := s.isLt
        have hent : scalarCompanionMatrix τ (fun s ↦ (ξ s : ℂ)) (μ : ℂ) r (Fin.revPerm s) =
            (ξ s : ℂ) * (μ : ℂ) := by simp [scalarCompanionMatrix, hr0]
        rw [hent, show Fin.revPerm s = s.rev from rfl, ih s.rev, Fin.val_rev,
          show k + τ - 1 - (τ - (s.1 + 1)) = k + s.1 by omega, Complex.ofReal_mul]; ring
      rw [hsum, show μ * ∑ s : Fin τ, ξ s * scalarSeq ξ μ (k + s.1) = scalarSeq ξ μ (k + τ) by
        rw [show k + τ = (k + τ - 1) + 1 by omega, scalarSeq_succ hτ ξ μ (by omega)]
        congr 2; ext s; congr 2; omega]; congr 2; omega
    · let rprev : Fin τ := ⟨r.1 - 1, by omega⟩; rw [Finset.sum_eq_single rprev]
      · have hent : scalarCompanionMatrix τ (fun s ↦ (ξ s : ℂ)) (μ : ℂ) r rprev = 1 := by
          simp [scalarCompanionMatrix, show r.1 = rprev.1 + 1 by dsimp [rprev]; omega]
        rw [hent, one_mul, ih rprev,
          show k + τ - 1 - rprev.1 = k + 1 + τ - 1 - r.1 by dsimp [rprev]; omega]
      · intro j _ hj; simp [scalarCompanionMatrix, hr0,
          show r.1 ≠ j.1 + 1 from fun h ↦ hj (Fin.ext (by simp [rprev]; omega))]
      · exact fun h ↦ absurd (Finset.mem_univ rprev) h

private lemma scalarSeq_bound_of_gelfand {τ : ℕ} (hτ : 1 ≤ τ) (ξ : Fin τ → ℝ) (μ : ℝ)
    {r : ℝ} (hr : 0 < r)
    (hspec : ∀ η : ℂ, (∑ s : Fin τ, (ξ s : ℂ) * η ^ s.1) * (μ : ℂ) = η ^ τ → ‖η‖ < r) :
    ∃ C > 0, ∀ k : ℕ, |scalarSeq ξ μ k| ≤ C * r ^ k := by
  open scoped Matrix.Norms.Operator in
  let Mℂ : Matrix (Fin τ) (Fin τ) ℂ := scalarCompanionMatrix τ (fun s ↦ (ξ s : ℂ)) (μ : ℂ)
  have : Nonempty (Fin τ) := ⟨⟨0, hτ⟩⟩; let r0 : ℝ≥0 := ⟨r, hr.le⟩
  open scoped Matrix.Norms.Operator in
  have hspec_rad : spectralRadius ℂ Mℂ < r0 := spectrum.spectralRadius_lt_of_forall_lt Mℂ
    fun η hη ↦ show ‖η‖₊ < r0 from
      NNReal.coe_lt_coe.1 (hspec η ((mem_spectrum_scalarCompanionMatrix_iff hτ _ _ η).1 hη))
  open scoped Matrix.Norms.Operator in
  have hgelf : gelfandRadius Mℂ < r := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal] at hspec_rad
    exact (ENNReal.ofReal_lt_ofReal_iff hr).1 hspec_rad
  open scoped Matrix.Norms.Operator in
  obtain ⟨C, hCpos, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Mℂ hgelf
  refine ⟨C, hCpos, fun k ↦ ?_⟩
  have hcast : ((scalarSeq ξ μ k : ℝ) : ℂ) =
      ((Mℂ ^ k) *ᵥ fun _ ↦ (1 : ℂ)) ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩ := by
    rw [scalarCompanionMatrix_pow_mulVec hτ ξ μ k ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩,
      show k + τ - 1 - (τ - 1) = k by omega]
  open scoped Matrix.Norms.Operator in
  calc |scalarSeq ξ μ k| = ‖((scalarSeq ξ μ k : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
    _ ≤ ‖(Mℂ ^ k) *ᵥ fun _ ↦ (1 : ℂ)‖ := by rw [hcast]; exact norm_le_pi_norm _ _
    _ ≤ ‖Mℂ ^ k‖ * ‖fun _ : Fin τ ↦ (1 : ℂ)‖ := Matrix.linfty_opNorm_mulVec _ _
    _ = ‖Mℂ ^ k‖ := by simp [pi_norm_const]
    _ ≤ C * r ^ k := hC k

private lemma altProjOp_altProjSeq_comm {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hτ : 1 ≤ τ) (ξ : Fin τ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    altProjOp C₁ C₂ (altProjSeq C₁ C₂ ξ x₀ k) = altProjSeq C₁ C₂ ξ (altProjOp C₁ C₂ x₀) k := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    rcases lt_or_ge k τ with hk | hk
    · rw [altProjSeq_init C₁ C₂ ξ x₀ hk, altProjSeq_init C₁ C₂ ξ _ hk]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le hτ hk))
      rw [altProjSeq_succ C₁ C₂ ξ x₀ hτ
          (Nat.le_of_lt_succ (by simpa [Nat.succ_eq_add_one] using hk)),
        altProjSeq_succ C₁ C₂ ξ _ hτ
          (Nat.le_of_lt_succ (by simpa [Nat.succ_eq_add_one] using hk)),
        multistepMix_def, multistepMix_def]; congr 1; rw [map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by have := s.isLt; rw [map_smul, ih _ (by omega)]

private lemma altProjSeq_mem_left_expand {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hτ : 1 ≤ τ) (ξ : Fin τ → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ C₁) (k : ℕ) :
    altProjSeq C₁ C₂ ξ y k =
      ∑ i, (scalarSeq ξ (altProjEigenvalues C₁ C₂ i) k *
        (altProjEigenBasis C₁ C₂).repr ⟨y, hy⟩ i) • altProjEigenVec C₁ C₂ i := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    rcases lt_or_ge k τ with hk | hk
    · rw [altProjSeq_init C₁ C₂ ξ y hk]
      have hy_repr := congrArg Subtype.val ((altProjEigenBasis C₁ C₂).sum_repr ⟨y, hy⟩)
      rw [Submodule.coe_sum] at hy_repr
      exact hy_repr.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
        rw [scalarSeq_init ξ _ hk, one_mul, altProjEigenVec_def, Submodule.coe_smul])
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le hτ hk))
      have hm : τ - 1 ≤ m := Nat.le_of_lt_succ (by simpa [Nat.succ_eq_add_one] using hk)
      rw [altProjSeq_succ C₁ C₂ ξ y hτ hm, multistepMix_def, map_sum]
      have hterm : ∀ s : Fin τ, altProjOp C₁ C₂ (ξ s • altProjSeq C₁ C₂ ξ y (m + 1 - τ + s.1)) =
          ∑ i, (ξ s * altProjEigenvalues C₁ C₂ i * scalarSeq ξ (altProjEigenvalues C₁ C₂ i)
            (m + 1 - τ + s.1) * (altProjEigenBasis C₁ C₂).repr ⟨y, hy⟩ i) •
            altProjEigenVec C₁ C₂ i := fun s ↦ by
        have := s.isLt; rw [map_smul, ih _ (by omega), map_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, altProjOp_apply_eigenVec, smul_smul, smul_smul]; congr 1; ring
      simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [scalarSeq_succ hτ ξ _ hm, ← Finset.sum_smul, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Spectral eigenbasis expansion of the alternating projection residual `r(x^{(k)})` for
`k ≥ τ`. -/
lemma altProjResidual_altProjSeq_expand {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hτ : 1 ≤ τ) (ξ : Fin τ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : τ ≤ k) :
    let y₁ := altProjOp C₁ C₂ x₀; let hy₁ := altProjOp_mem_left C₁ C₂ x₀
    altProjResidual C₁ C₂ (altProjSeq C₁ C₂ ξ x₀ k) =
      ∑ i, ((1 - altProjEigenvalues C₁ C₂ i) *
        (∑ s : Fin τ, ξ s * scalarSeq ξ (altProjEigenvalues C₁ C₂ i) (k - τ + s.1)) *
        (altProjEigenBasis C₁ C₂).repr ⟨y₁, hy₁⟩ i) • altProjEigenVec C₁ C₂ i := by
  intro y₁ hy₁; dsimp only [y₁]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le hτ hk))
  have hm : τ - 1 ≤ m := Nat.le_of_lt_succ (by simpa [Nat.succ_eq_add_one] using hk)
  rw [altProjResidual_def, altProjOp_altProjSeq_comm C₁ C₂ hτ ξ x₀ (m + 1)]
  nth_rw 1 [altProjSeq_succ C₁ C₂ ξ x₀ hτ hm, multistepMix_def]; rw [map_sum]
  rw [Finset.sum_congr rfl (fun s _ ↦ by rw [map_smul, altProjOp_altProjSeq_comm C₁ C₂ hτ ξ]),
    altProjSeq_mem_left_expand C₁ C₂ hτ ξ hy₁ (m + 1)]
  have hs : ∀ s : Fin τ, ξ s • altProjSeq C₁ C₂ ξ (altProjOp C₁ C₂ x₀) (m + 1 - τ + s.1) =
      ∑ i, (ξ s * scalarSeq ξ (altProjEigenvalues C₁ C₂ i) (m + 1 - τ + s.1) *
        (altProjEigenBasis C₁ C₂).repr ⟨altProjOp C₁ C₂ x₀, hy₁⟩ i) •
        altProjEigenVec C₁ C₂ i := fun s ↦ by
    rw [altProjSeq_mem_left_expand C₁ C₂ hτ ξ hy₁, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; ring_nf
  simp_rw [hs]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul, ← sub_smul, scalarSeq_succ hτ ξ _ hm]; congr 1
  rw [show m.succ = m + 1 from rfl, ← Finset.sum_mul]; ring

/-- Parseval norm bound for a weighted eigenmode sum along `altProjEigenVec C₁ C₂` when
`|c i| ≤ B` on all `λ_i < 1`. -/
lemma altProjResidual_weighted_sq_le {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n))
    (c : Fin (Module.finrank ℝ C₁) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, altProjEigenvalues C₁ C₂ i < 1 → |c i| ≤ B) :
    ‖∑ i, ((1 - altProjEigenvalues C₁ C₂ i) * c i *
      (altProjEigenBasis C₁ C₂).repr ⟨altProjOp C₁ C₂ x₀,
        altProjOp_mem_left C₁ C₂ x₀⟩ i) • altProjEigenVec C₁ C₂ i‖ ≤ B * ‖x₀‖ := by
  let y₁ := altProjOp C₁ C₂ x₀; have hy₁ := altProjOp_mem_left C₁ C₂ x₀
  have hy_norm : ‖y₁‖ ^ 2 = ∑ i, ((altProjEigenBasis C₁ C₂).repr ⟨y₁, hy₁⟩ i) ^ 2 := by
    rw [show ‖y₁‖ = ‖(⟨y₁, hy₁⟩ : C₁)‖ from rfl,
      ((altProjEigenBasis C₁ C₂).repr.norm_map _).symm, EuclideanSpace.real_norm_sq_eq]
  have hysq : ∑ i, ((altProjEigenBasis C₁ C₂).repr ⟨y₁, hy₁⟩ i) ^ 2 ≤ ‖x₀‖ ^ 2 := by
    have := norm_altProjOp_apply_le C₁ C₂ x₀
    rw [← hy_norm]; nlinarith [norm_nonneg y₁, norm_nonneg x₀]
  have hterm : ∀ i, ((1 - altProjEigenvalues C₁ C₂ i) * c i) ^ 2 ≤ B ^ 2 := fun i ↦ by
    have hIcc := altProjEigenvalues_mem_Icc C₁ C₂ i
    rcases eq_or_lt_of_le hIcc.2 with heq | hlt
    · rw [heq, sub_self, zero_mul, zero_pow two_ne_zero]; positivity
    · rw [← sq_abs ((1 - altProjEigenvalues C₁ C₂ i) * c i), abs_mul,
        abs_of_nonneg (sub_nonneg.2 hIcc.2)]
      exact pow_le_pow_left₀ (by positivity) ((mul_le_mul (by linarith [hIcc.1]) (hc i hlt)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) 2
  have hsq : ‖∑ i, ((1 - altProjEigenvalues C₁ C₂ i) * c i *
      (altProjEigenBasis C₁ C₂).repr ⟨y₁, hy₁⟩ i) • altProjEigenVec C₁ C₂ i‖ ^ 2 ≤
      (B * ‖x₀‖) ^ 2 := by
    rw [norm_sq_sum_smul_altProjEigenVec]
    calc ∑ i, ((1 - altProjEigenvalues C₁ C₂ i) * c i *
            (altProjEigenBasis C₁ C₂).repr ⟨y₁, hy₁⟩ i) ^ 2
        ≤ ∑ i, B ^ 2 * ((altProjEigenBasis C₁ C₂).repr ⟨y₁, hy₁⟩ i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hterm i) (sq_nonneg _)
      _ = B ^ 2 * ∑ i, ((altProjEigenBasis C₁ C₂).repr ⟨y₁, hy₁⟩ i) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (B * ‖x₀‖) ^ 2 := by nlinarith [sq_nonneg B]
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2

/-- Multi-step alternating-projections spectral convergence:
if for every eigenvalue `μ < 1` of `(Π₁ Π₂)|_{C₁}`, all nonzero complex roots `η` of
`(∑ s, ξ_s η^(s + 1 - τ)) μ = η` satisfy `‖η‖ < r` (`0 < r`),
then `‖r(x^{(k)})‖ ≤ C r^k ‖x₀‖`. -/
theorem lemma7_1_multistep_spectral_convergence {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hτ : 1 ≤ τ)
    (ξ : Fin τ → ℝ) {r : ℝ} (hr : 0 < r)
    (hroots : ∀ μ ∈ Set.range (altProjEigenvalues C₁ C₂), μ < 1 → ∀ η : ℂ, η ≠ 0 →
      (∑ s : Fin τ, (ξ s : ℂ) * η ^ ((s.1 : ℤ) + 1 - (τ : ℤ))) * (μ : ℂ) = η → ‖η‖ < r) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
      ‖altProjResidual C₁ C₂ (altProjSeq C₁ C₂ ξ x₀ k)‖ ≤ C * r ^ k * ‖x₀‖ := by
  classical
  have hmode : ∀ i : Fin (Module.finrank ℝ C₁), altProjEigenvalues C₁ C₂ i < 1 →
      ∃ Ci > 0, ∀ k : ℕ, |scalarSeq ξ (altProjEigenvalues C₁ C₂ i) k| ≤ Ci * r ^ k := fun i hi ↦
    scalarSeq_bound_of_gelfand hτ ξ (altProjEigenvalues C₁ C₂ i) hr fun η hη ↦ by
      by_cases hη0 : η = 0
      · simpa [hη0] using hr
      · refine hroots _ ⟨i, rfl⟩ hi η hη0 (mul_right_cancel₀ (pow_ne_zero (τ - 1) hη0) ?_)
        have hlhs : (∑ s : Fin τ, (ξ s : ℂ) * η ^ ((s.1 : ℤ) + 1 - (τ : ℤ))) *
            (altProjEigenvalues C₁ C₂ i : ℂ) * η ^ (τ - 1) =
            (∑ s : Fin τ, (ξ s : ℂ) * η ^ s.1) * (altProjEigenvalues C₁ C₂ i : ℂ) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [show (ξ s : ℂ) * η ^ ((s.1 : ℤ) + 1 - (τ : ℤ)) * (altProjEigenvalues C₁ C₂ i : ℂ) *
              η ^ (τ - 1) = (ξ s : ℂ) * (η ^ ((s.1 : ℤ) + 1 - (τ : ℤ)) * η ^ (τ - 1)) *
              (altProjEigenvalues C₁ C₂ i : ℂ) by ring, ← zpow_natCast η (τ - 1), ← zpow_add₀ hη0,
            show ((s.1 : ℤ) + 1 - (τ : ℤ)) + ((τ - 1 : ℕ) : ℤ) = (s.1 : ℤ) by omega, zpow_natCast]
        rw [hlhs, hη, ← pow_succ', Nat.sub_add_cancel hτ]
  choose Ci hCi_pos hCi_bd using fun (i : {i : Fin (Module.finrank ℝ C₁) //
      altProjEigenvalues C₁ C₂ i < 1}) ↦ hmode i.1 i.2
  let Cmod : ℝ :=
    1 + ∑ i : {i : Fin (Module.finrank ℝ C₁) // altProjEigenvalues C₁ C₂ i < 1}, Ci i
  have hCmod_pos : 0 < Cmod := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hCi_pos i).le]
  have hCi_le : ∀ i (hi : altProjEigenvalues C₁ C₂ i < 1), Ci ⟨i, hi⟩ ≤ Cmod := fun i hi ↦ by
    linarith [Finset.single_le_sum (fun j _ ↦ (hCi_pos j).le)
      (Finset.mem_univ (⟨i, hi⟩ : {j // altProjEigenvalues C₁ C₂ j < 1}))]
  let M_xi : ℝ := ∑ s : Fin τ, |ξ s|; let S_shift : ℝ := ∑ s : Fin τ, r ^ s.1 * (r ^ τ)⁻¹
  let C_tail : ℝ := M_xi * Cmod * (1 + S_shift); let C_init : ℝ := 2 * (1 + r⁻¹ ^ τ)
  refine ⟨max C_tail C_init, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun x₀ k ↦ ?_⟩
  rcases lt_or_ge k τ with hk | hk
  · rw [altProjSeq_init C₁ C₂ ξ x₀ hk]
    have hr_inv : 1 ≤ (1 + r⁻¹ ^ τ) * r ^ k := by
      rcases le_or_gt 1 r with hr1 | hr1
      · nlinarith [one_le_pow₀ hr1 (n := k), pow_nonneg (inv_nonneg.2 hr.le) τ]
      · have := pow_le_pow_of_le_one hr.le hr1.le hk.le
        have h1 : 1 = r⁻¹ ^ τ * r ^ τ := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
        nlinarith [pow_nonneg (inv_nonneg.2 hr.le) τ, pow_nonneg hr.le k]
    calc ‖altProjResidual C₁ C₂ x₀‖ ≤ 2 * ‖x₀‖ := norm_altProjResidual_le_two_mul C₁ C₂ x₀
      _ ≤ C_init * r ^ k * ‖x₀‖ := by simp only [C_init]; nlinarith [norm_nonneg x₀]
      _ ≤ max C_tail C_init * r ^ k * ‖x₀‖ := by gcongr; exact le_max_right _ _
  · rw [altProjResidual_altProjSeq_expand C₁ C₂ hτ ξ x₀ hk]
    have hbd : ∀ i, altProjEigenvalues C₁ C₂ i < 1 →
        |∑ s : Fin τ, ξ s * scalarSeq ξ (altProjEigenvalues C₁ C₂ i) (k - τ + s.1)| ≤
          C_tail * r ^ k := fun i hlt ↦ by
      calc |∑ s : Fin τ, ξ s * scalarSeq ξ (altProjEigenvalues C₁ C₂ i) (k - τ + s.1)|
          ≤ ∑ s : Fin τ, |ξ s| * (Cmod * r ^ (k - τ + s.1)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hCi_bd ⟨i, hlt⟩ _).trans
                (mul_le_mul_of_nonneg_right (hCi_le i hlt) (pow_nonneg hr.le _))) (abs_nonneg _))
        _ ≤ ∑ s : Fin τ, |ξ s| * (Cmod * ((1 + S_shift) * r ^ k)) :=
            Finset.sum_le_sum fun s _ ↦ by
              have hrr : r ^ (k - τ + s.1) = (r ^ s.1 * (r ^ τ)⁻¹) * r ^ k := by
                have : r ^ k = r ^ (k - τ) * r ^ τ := by rw [← pow_add, Nat.sub_add_cancel hk]
                rw [pow_add, this]; field_simp [pow_ne_zero _ hr.ne']
              have hle := Finset.single_le_sum (f := fun t : Fin τ ↦ r ^ t.1 * (r ^ τ)⁻¹)
                (fun _ _ ↦ by positivity) (Finset.mem_univ s)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by
                rw [hrr]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le zero_le_one hle)
                  (pow_nonneg hr.le k)) hCmod_pos.le) (abs_nonneg _)
        _ = C_tail * r ^ k := by rw [← Finset.sum_mul]; simp only [C_tail, M_xi]; ring
    exact (altProjResidual_weighted_sq_le C₁ C₂ x₀ _ (by positivity) hbd).trans
      (by gcongr; exact le_max_left _ _)

/-- Exponential decay corollary of multi-step alternating-projections convergence when `0 < r`:
`r ^ k = exp ((Real.log r) * k)`. -/
theorem lemma7_1_multistep_exp_decay {n τ : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hτ : 1 ≤ τ)
    (ξ : Fin τ → ℝ) {r : ℝ} (hr : 0 < r)
    (hroots : ∀ μ ∈ Set.range (altProjEigenvalues C₁ C₂), μ < 1 → ∀ η : ℂ, η ≠ 0 →
      (∑ s : Fin τ, (ξ s : ℂ) * η ^ ((s.1 : ℤ) + 1 - (τ : ℤ))) * (μ : ℂ) = η → ‖η‖ < r) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
      ‖altProjResidual C₁ C₂ (altProjSeq C₁ C₂ ξ x₀ k)‖ ≤
        C * Real.exp ((Real.log r) * k) * ‖x₀‖ := by
  obtain ⟨C, hCpos, hC⟩ := lemma7_1_multistep_spectral_convergence C₁ C₂ hτ ξ hr hroots
  refine ⟨C, hCpos, fun x₀ k ↦ (hC x₀ k).trans ?_⟩
  rw [show r ^ k = Real.exp ((Real.log r) * k) by rw [mul_comm, Real.exp_nat_mul, Real.exp_log hr]]

section MultiStepErrata

/-- Counterexample showing cyclically permuting weights `(ξ₂, ..., ξ_τ, ξ₁)` gives the wrong
characteristic root for BDF3 weights `![2/11, -9/11, 18/11]`. -/
theorem counterexample_lemma7_1_reversed_coeff_order :
    let ξ : Fin 3 → ℝ := ![2 / 11, -9 / 11, 18 / 11]
    (∑ s : Fin 3, (ξ s : ℂ) * (1 : ℂ) ^ s.1) * (1 : ℂ) - (1 : ℂ) ^ 3 = 0 ∧
      ((ξ 1 : ℂ) * (2 : ℂ) ^ 0 + (ξ 2 : ℂ) * (2 : ℂ) ^ 1 + (ξ 0 : ℂ) * (2 : ℂ) ^ 2) *
        (1 : ℂ) ≠ (2 : ℂ) ^ 3 ∧
      ((ξ 1 : ℂ) * (1 / 2 : ℂ) ^ 0 + (ξ 2 : ℂ) * (1 / 2 : ℂ) ^ 1 + (ξ 0 : ℂ) * (1 / 2 : ℂ) ^ 2) ≠
        (∑ s : Fin 3, (ξ s : ℂ) * (1 / 2 : ℂ) ^ s.1) := by
  intro ξ; norm_num [ξ, Fin.sum_univ_three]

/-- Counterexample showing `O(exp(-η k))` for root modulus `η` fails at `τ = 1`, `ξ = ![1]`,
where `‖r(x^{(k)})‖ = (9/10)^k > C exp(-(9/10) k)` for large `k`. -/
theorem counterexample_lemma7_1_rate_exp_neg_eta :
    ∀ C : ℝ, ∃ k : ℕ, (9 / 10 : ℝ) ^ k > C * Real.exp (-(9 / 10 : ℝ) * k) := by
  intro C
  have hratio : (1 : ℝ) < (9 / 10 : ℝ) * Real.exp (9 / 10 : ℝ) := by
    have := Real.add_one_lt_exp (show (9 / 10 : ℝ) ≠ 0 by norm_num)
    linarith [mul_lt_mul_of_pos_left this (by norm_num : (0 : ℝ) < 9 / 10)]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max C 1) hratio; refine ⟨k, ?_⟩
  have he : (9 / 10 : ℝ) ^ k * Real.exp (9 / 10 * k) =
      ((9 / 10 : ℝ) * Real.exp (9 / 10 : ℝ)) ^ k := by
    rw [mul_pow, mul_comm (9 / 10 : ℝ) k, Real.exp_nat_mul]
  calc C * Real.exp (-(9 / 10 : ℝ) * k)
      < ((9 / 10 : ℝ) ^ k * Real.exp (9 / 10 * k)) * Real.exp (-(9 / 10 : ℝ) * k) :=
        mul_lt_mul_of_pos_right (by rw [he]; exact lt_of_le_of_lt (le_max_left C 1) hk)
          (Real.exp_pos _)
    _ = (9 / 10 : ℝ) ^ k := by
        rw [mul_assoc, ← Real.exp_add, show (9 / 10 : ℝ) * k + -(9 / 10 : ℝ) * k = 0 by ring,
          Real.exp_zero, mul_one]

end MultiStepErrata

end MultiStepAltProj

end Papers.arxiv_2501_08146
