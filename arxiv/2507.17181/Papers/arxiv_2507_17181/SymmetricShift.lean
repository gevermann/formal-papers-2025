module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiance Tian, Penghui Wang, Zeyou Zhu, "The norms for symmetric and antisymmetric tensor products of
the weighted shift operators", arXiv:2507.17181 (Canadian Journal of Mathematics, 2026-01-26,
DOI: https://doi.org/10.4153/s0008414x26101990), https://arxiv.org/abs/2507.17181.
Original paper copyright (c) 2026 Xiance Tian, Penghui Wang, and Zeyou Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.PiTensorHilbert.Symmetry
public import Papers.arxiv_2507_17181.SymCombinatorics

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Symmetric Tensor Products of Weighted Shift Operators

Section 2 (Lemma 2.1) and Section 3.1 (`(1) ⇔ (2)` of Theorem 1.1) for symmetric tensor products
of weighted shift operators in
*The norms for symmetric and antisymmetric tensor products of the weighted shift operators*
(`Norms_of_symmetric_tensor_of_operators-final-version.tex`).

## Main declarations

* Symmetric basis tensors: `symBasisVec`, `symRepVec`, `symExtBasisVec`,
  `inner_symRepVec_eq_zero_of_ne`, `norm_symRepVec_sq`, `norm_symBasisVec_le_mul_card_permFixing`.
* Lemma 2.1: `symTensorOp_smul_family`, `symTensorOp_weightedShiftPow_basis`,
  `symTensorOp_weightedShiftPow_basis_valid`.
* Section 3.1 `(1) ⇒ (2)`: `symTensorOp_weightedShiftPow_opNorm_eq_pow_of_isRegularWeight`,
  `symTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight`.
* Section 3.1 `(2) ⇒ (1)` & shared contraction:
  `opNorm_symAvgOp_weightedShift_id_lt_of_not_isRegularWeight`,
  `symAvgOp_shift_id_opNorm_lt_of_invSubspace`,
  `opNorm_symTensorOp_weightedShift_id_lt_of_not_isRegularWeight`,
  `isRegularWeight_of_symTensorOp_weightedShift_id_eq`, `isRegularWeight_of_symTensorOp_eq_prod`.

## Source correspondence

* Section 2: `symTensorOp_weightedShiftPow_basis`,
  `symTensorOp_weightedShiftPow_basis_valid`.
* Section 3.1 (`\label{thm1.1}` `(1) ⇒ (2)`):
  `symTensorOp_weightedShiftPow_opNorm_eq_pow_of_isRegularWeight`,
  `symTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight`.
* Section 3.1 (`\label{thm1.1}` `(2) ⇒ (1)`):
  `opNorm_symAvgOp_weightedShift_id_lt_of_not_isRegularWeight`,
  `opNorm_symTensorOp_weightedShift_id_lt_of_not_isRegularWeight`,
  `isRegularWeight_of_symTensorOp_eq_prod`.

## Formalization Notes

* In Section 3.1 (`(2) ⇒ (1)`, lines 814–821, `\eqref{eq2.34}`), the printed argument claims
  `‖S_α^K ⊙ S_α^K‖ < ‖S_α^K‖ · ‖S_α^K‖ = 1` for some `K ≥ 2`. However, for any operator `T` on
  `H`, `‖T ⊙ T‖ = ‖T‖^2` holds identically (see `Papers/arxiv_2507_17181/Counterexamples.lean` and
  `README.md#formalization-notes`). Here `(2) ⇒ (1)` is proved unconditionally using unequal
  exponents `(l_1, l_2) = (1, 0)` (`‖S_α ⊙ I‖ < ‖S_α‖`).
-/

public section

noncomputable section

open Filter
open scoped Finset InnerProduct InnerProductSpace Nat Topology

namespace Papers.arxiv_2507_17181

/-! ### Symmetric orthonormal-basis tensor vectors -/

section SymBasisVectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Symmetric pure tensor formed from basis vectors `e (i r)`. -/
def symBasisVec (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    InnerProductSpace.SymTensorHilbert ℂ H n :=
  InnerProductSpace.symTprod ℂ fun r ↦ e (i r)

theorem symBasisVec_def (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    symBasisVec e i = InnerProductSpace.symTprod ℂ fun r ↦ e (i r) := by rfl

/-- Symmetric pure tensor associated to the canonical monotone representative of `s : Sym ℕ n`. -/
def symRepVec (e : HilbertBasis ℕ ℂ H) {n : ℕ} (s : Sym ℕ n) :
    InnerProductSpace.SymTensorHilbert ℂ H n :=
  symBasisVec e (symRep s)

theorem symRepVec_def (e : HilbertBasis ℕ ℂ H) {n : ℕ} (s : Sym ℕ n) :
    symRepVec e s = symBasisVec e (symRep s) := by rfl

/-- Symmetric pure tensor formed from zero-extended basis vectors `extBasis e (z r)`. -/
def symExtBasisVec (e : HilbertBasis ℕ ℂ H) {n : ℕ} (z : Fin n → ℤ) :
    InnerProductSpace.SymTensorHilbert ℂ H n :=
  InnerProductSpace.symTprod ℂ fun r ↦ extBasis e (z r)

theorem symExtBasisVec_def (e : HilbertBasis ℕ ℂ H) {n : ℕ} (z : Fin n → ℤ) :
    symExtBasisVec e z = InnerProductSpace.symTprod ℂ fun r ↦ extBasis e (z r) := by rfl

theorem symBasisVec_comp_perm (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) : symBasisVec e (i ∘ π) = symBasisVec e i :=
  InnerProductSpace.symTprod_comp_perm (fun r ↦ e (i r)) π

theorem symBasisVec_eq_symRepVec (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    symBasisVec e i = symRepVec e (mkSymNat i) := by
  obtain ⟨π, hπ⟩ := mkSymNat_eq_iff.mp (mkSymNat_symRep (mkSymNat i))
  rw [symRepVec_def, hπ, symBasisVec_comp_perm]

theorem inner_symRepVec_eq_zero_of_ne (e : HilbertBasis ℕ ℂ H) {n : ℕ} {s₁ s₂ : Sym ℕ n}
    (h : s₁ ≠ s₂) : ⟪symRepVec e s₁, symRepVec e s₂⟫_ℂ = 0 := by
  classical
  rw [symRepVec_def, symRepVec_def, symBasisVec_def, symBasisVec_def,
    InnerProductSpace.inner_symTprod_orthonormal e.orthonormal]
  have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
      ∀ r, symRep s₁ r = symRep s₂ (σ r)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun σ hσ ↦ h <| by
      have hfun : symRep s₁ = symRep s₂ ∘ σ := funext (Finset.mem_filter.mp hσ).2
      rw [← mkSymNat_symRep s₁, ← mkSymNat_symRep s₂, hfun, mkSymNat_comp_perm]
  rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]

theorem norm_symBasisVec_sq (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    ‖symBasisVec e i‖ ^ 2 = (tupleStabCard i : ℝ) / (n ! : ℝ) := by
  classical
  rw [symBasisVec_def, InnerProductSpace.norm_symTprod_orthonormal_sq e.orthonormal i,
    tupleStabCard_def, div_eq_inv_mul]
  congr 3; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ funext fun r ↦ (h r).symm, fun h r ↦ (congrFun h r).symm⟩

theorem norm_symRepVec_sq (e : HilbertBasis ℕ ℂ H) {n : ℕ} (s : Sym ℕ n) :
    ‖symRepVec e s‖ ^ 2 = (tupleStabCard (symRep s) : ℝ) / (n ! : ℝ) :=
  norm_symBasisVec_sq e (symRep s)

theorem norm_symBasisVec_pos (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    0 < ‖symBasisVec e i‖ := by
  have hsq : 0 < ‖symBasisVec e i‖ ^ 2 := by
    rw [norm_symBasisVec_sq]
    exact div_pos (Nat.cast_pos.mpr (tupleStabCard_pos i)) (by positivity)
  exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hsq))

theorem norm_symRepVec_pos (e : HilbertBasis ℕ ℂ H) {n : ℕ} (s : Sym ℕ n) :
    0 < ‖symRepVec e s‖ := norm_symBasisVec_pos e (symRep s)

theorem norm_symRepVec_of_injective (e : HilbertBasis ℕ ℂ H) {n : ℕ} {s : Sym ℕ n}
    (hs : Function.Injective (symRep s)) : ‖symRepVec e s‖ = (Real.sqrt (n ! : ℝ))⁻¹ :=
  InnerProductSpace.norm_symTprod_orthonormal_injective e.orthonormal hs

theorem norm_symBasisVec_le_mul_card_permFixing (e : HilbertBasis ℕ ℂ H) {n : ℕ}
    {l : Fin n → ℤ} {j i : Fin n → ℕ} (hj : Function.Injective j)
    (hi : mkSymNat i ∈ symPreimage l (mkSymNat j)) :
    ‖symBasisVec e i‖ ≤ ((#(permFixing l j i) : ℝ) * (shiftOrbitCard l : ℝ)) /
      ((n ! : ℝ) * Real.sqrt (n ! : ℝ)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_symBasisVec_sq]
  exact sqrt_tupleStabCard_div_factorial_le hj hi

@[simp]
theorem symExtBasisVec_ofNat (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    symExtBasisVec e (fun r ↦ (i r : ℤ)) = symBasisVec e i := by
  rw [symExtBasisVec_def, symBasisVec_def]; simp only [extBasis_ofNat]

theorem symExtBasisVec_eq_zero_of_neg (e : HilbertBasis ℕ ℂ H) {n : ℕ} {z : Fin n → ℤ}
    (hz : ∃ r, z r < 0) : symExtBasisVec e z = 0 := by
  obtain ⟨r, hr⟩ := hz; exact InnerProductSpace.symTprod_coord_zero _ r (extBasis_neg e hr)

theorem symExtBasisVec_eq_of_nonneg (e : HilbertBasis ℕ ℂ H) {n : ℕ} {z : Fin n → ℤ}
    (hz : ∀ r, 0 ≤ z r) : symExtBasisVec e z = symBasisVec e (fun r ↦ (z r).toNat) := by
  rw [symExtBasisVec_def, symBasisVec_def]
  congr 1; ext r; rw [← extBasis_ofNat e (z r).toNat, Int.toNat_of_nonneg (hz r)]

end SymBasisVectors

/-! ### Lemma 2.1 and tensor operator scaling -/

section LemmaTwoOne

private lemma symTprod_smul {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {n : ℕ} (c : Fin n → 𝕜) (v : Fin n → H) :
    InnerProductSpace.symTprod 𝕜 (fun r ↦ c r • v r) =
      (∏ r : Fin n, c r) • InnerProductSpace.symTprod 𝕜 v := by
  have hsub : ∀ s : Finset (Fin n),
      InnerProductSpace.symTprod 𝕜 (fun r ↦ if r ∈ s then c r • v r else v r) =
        (∏ r ∈ s, c r) • InnerProductSpace.symTprod 𝕜 v := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hupd : (fun r ↦ if r ∈ insert a s then c r • v r else v r) =
          Function.update (fun r ↦ if r ∈ s then c r • v r else v r) a (c a • v a) := by
        ext r; by_cases hr : r = a <;> simp [Finset.mem_insert, hr]
      have hupd0 : Function.update (fun r ↦ if r ∈ s then c r • v r else v r) a (v a) =
          fun r ↦ if r ∈ s then c r • v r else v r := by
        ext r; by_cases hr : r = a <;> simp [hr, ha]
      rw [hupd, InnerProductSpace.symTprod_update_smul, hupd0, ih, smul_smul,
        Finset.prod_insert ha]
  simpa using hsub Finset.univ

/-- Scaling each factor of `InnerProductSpace.symTensorOp` multiplies by `∏ r, c r`. -/
theorem symTensorOp_smul_family {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] {n : ℕ}
    (c : Fin n → 𝕜) (A : Fin n → (H →L[𝕜] K)) :
    InnerProductSpace.symTensorOp (fun r ↦ c r • A r) =
      (∏ r : Fin n, c r) • InnerProductSpace.symTensorOp A := by
  refine InnerProductSpace.sym_hom_ext fun x ↦ ?_
  rw [InnerProductSpace.symTensorOp_symTprod, smul_apply,
    InnerProductSpace.symTensorOp_symTprod, smul_comm]
  congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [show (fun r ↦ (c (π r) • A (π r)) (x r)) = fun r ↦ c (π r) • A (π r) (x r) from rfl,
    symTprod_smul, Fintype.prod_equiv π (fun r ↦ c (π r)) c fun _ ↦ rfl]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Action of `symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))` on a symmetric basis tensor
`symBasisVec e i`. -/
theorem symTensorOp_weightedShiftPow_basis (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ) :
    InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r)) (symBasisVec e i) =
      ((n ! : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n),
        (∏ r : Fin n, shiftBeta α (i r) (l (π r))) •
          symExtBasisVec e (fun r ↦ (i r : ℤ) + l (π r)) := by
  rw [symBasisVec_def, InnerProductSpace.symTensorOp_symTprod]; congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp_rw [weightedShiftPow_basis]; rw [symTprod_smul, symExtBasisVec_def]

/-- Restriction of the symmetric basis-tensor action to valid permutations `validSymPerms l i`. -/
theorem symTensorOp_weightedShiftPow_basis_valid (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ) :
    InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r)) (symBasisVec e i) =
      ((n ! : ℂ)⁻¹) • ∑ π ∈ validSymPerms l i,
        (∏ r : Fin n, shiftBeta α (i r) (l (π r))) •
          symBasisVec e (fun r ↦ ((i r : ℤ) + l (π r)).toNat) := by
  rw [symTensorOp_weightedShiftPow_basis]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (validSymPerms l i))]
  · refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [symExtBasisVec_eq_of_nonneg e (mem_validSymPerms_iff.mp hπ)]
  · intro π _ hπ; rw [mem_validSymPerms_iff] at hπ; push Not at hπ
    rw [symExtBasisVec_eq_zero_of_neg e hπ, smul_zero]

end LemmaTwoOne

/-! ### Direction `(1) ⇒ (2)` -/

section ForwardDirection

private lemma norm_sum_sq_of_pairwise_orthogonal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (f : ι → E)
    (horth : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ⟪f x, f y⟫_ℂ = 0) :
    ‖∑ x ∈ s, f x‖ ^ 2 = ∑ x ∈ s, ‖f x‖ ^ 2 := by
  classical
  have hinner : ⟪∑ x ∈ s, f x, ∑ y ∈ s, f y⟫_ℂ = ∑ x ∈ s, ⟪f x, f x⟫_ℂ := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [inner_sum, Finset.sum_eq_single x (fun y hy hne ↦ horth x hx y hy hne.symm)
      (fun hnx ↦ absurd hx hnx)]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ inner_self_eq_norm_sq (f x)

private lemma nontrivial_symTensorHilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    Nontrivial (InnerProductSpace.SymTensorHilbert ℂ H n) := by
  refine ⟨⟨symBasisVec e (fun _ ↦ 0), 0, fun h ↦ ?_⟩⟩
  have hnorm : ‖symBasisVec e (fun _ : Fin n ↦ 0)‖ = 1 := by
    rw [symBasisVec_def, InnerProductSpace.norm_symTprod_const, e.orthonormal.norm_eq_one,
      one_pow]
  rw [h, norm_zero] at hnorm; norm_num at hnorm

section TestVectorAndCases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def symTestVec (e : HilbertBasis ℕ ℂ H) (k n : ℕ) :
    InnerProductSpace.SymTensorHilbert ℂ H n :=
  Complex.ofReal (Real.sqrt (Combinatorics.boundedPartCount k n : ℝ)⁻¹) •
    ∑ s ∈ symNatLayer k n, Complex.ofReal (‖symRepVec e s‖⁻¹) • symRepVec e s

private lemma norm_sum_unit_symRepVec_sq (e : HilbertBasis ℕ ℂ H) {n : ℕ} (S : Finset (Sym ℕ n)) :
    ‖∑ s ∈ S, Complex.ofReal (‖symRepVec e s‖⁻¹) • symRepVec e s‖ ^ 2 = #S := by
  rw [norm_sum_sq_of_pairwise_orthogonal _ _ fun s₁ _ s₂ _ hne ↦ by
    simp only [inner_smul_left, inner_smul_right, inner_symRepVec_eq_zero_of_ne e hne, mul_zero]]
  calc ∑ s ∈ S, ‖Complex.ofReal (‖symRepVec e s‖⁻¹) • symRepVec e s‖ ^ 2
      = ∑ _s ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun s _ ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_symRepVec_pos e s).ne', one_pow]
    _ = #S := by simp

private lemma norm_symTestVec_eq_one (e : HilbertBasis ℕ ℂ H) {k n : ℕ} (hn : 1 ≤ n) :
    ‖symTestVec e k n‖ = 1 := by
  have hpos : (0 : ℝ) < Combinatorics.boundedPartCount k n :=
    Nat.cast_pos.mpr (Combinatorics.boundedPartCount_pos k hn)
  have hsq : ‖symTestVec e k n‖ ^ 2 = 1 := by
    rw [symTestVec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (inv_nonneg.mpr hpos.le), norm_sum_unit_symRepVec_sq,
      card_symNatLayer, inv_mul_cancel₀ hpos.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

end TestVectorAndCases

section ForwardMain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma prod_nonneg_real_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ a ∈ s, 0 ≤ (f a).re ∧ (f a).im = 0) :
    0 ≤ (∏ a ∈ s, f a).re ∧ (∏ a ∈ s, f a).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact ⟨by simpa [Complex.mul_re, ha'.2, ih'.2] using mul_nonneg ha'.1 ih'.1,
      by simp [Complex.mul_im, ha'.2, ih'.2]⟩

private lemma shiftBeta_nonneg_real_of_nonneg {α : ℕ → ℂ}
    (hnn : ∀ m, 0 ≤ (α m).re ∧ (α m).im = 0) (i : ℕ) (t : ℤ) :
    0 ≤ (shiftBeta α i t).re ∧ (shiftBeta α i t).im = 0 := by
  rw [shiftBeta_def]; split_ifs
  · exact prod_nonneg_real_of_nonneg _ _ fun m _ ↦ hnn _
  · refine prod_nonneg_real_of_nonneg _ _ fun m _ ↦ ?_
    rw [extWeight_def]; split_ifs
    · simpa [Complex.conj_re, Complex.conj_im] using hnn ((i : ℤ) - 1 - m).toNat
    · simp

private lemma complex_eq_ofReal_norm_of_nonneg {z : ℂ} (hz : 0 ≤ z.re ∧ z.im = 0) :
    z = (‖z‖ : ℂ) := by
  have hnorm : ‖z‖ = z.re := by
    rw [Complex.norm_def, Complex.normSq_apply, hz.2, mul_zero, add_zero, Real.sqrt_mul_self hz.1]
  rw [hnorm]; exact Complex.ext rfl hz.2

private lemma norm_shiftBeta_ge_one_sub_of_ge {α : ℕ → ℂ} {N : ℕ} {ε : ℝ} (hε : ε ≤ 1)
    (hN : ∀ m ≥ N, 1 - ε < ‖α m‖) {i : ℕ} {t : ℤ} (hi : N + t.natAbs ≤ i) :
    (1 - ε) ^ t.natAbs ≤ ‖shiftBeta α i t‖ := by
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε
  by_cases ht : 0 ≤ t
  · rw [shiftBeta_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), norm_prod,
      ← show t.toNat = t.natAbs by omega]
    calc (1 - ε) ^ t.toNat = ∏ _m ∈ Finset.range t.toNat, (1 - ε) := by simp
      _ ≤ ∏ m ∈ Finset.range t.toNat, ‖α (i + m)‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ h1ε) fun m _ ↦ (hN (i + m) (by omega)).le
  · rw [shiftBeta_neg_of_le α (le_of_not_ge ht) (by omega), norm_prod,
      ← show (-t).toNat = t.natAbs by omega]
    calc (1 - ε) ^ (-t).toNat = ∏ _m ∈ Finset.range (-t).toNat, (1 - ε) := by simp
      _ ≤ ∏ m ∈ Finset.range (-t).toNat, ‖star (α (i - 1 - m))‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ h1ε) fun m hm ↦ by
          rw [Finset.mem_range] at hm; rw [norm_star]; exact (hN (i - 1 - m) (by omega)).le

private lemma opNorm_symTensorOp_ge_one_of_const_shift (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (htend : Tendsto α atTop (𝓝 1))
    {n : ℕ} (l : Fin n → ℤ) (hl : ∀ r s : Fin n, l r = l s) :
    1 ≤ ‖InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ := by
  let A := InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))
  change 1 ≤ ‖A‖
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let v : InnerProductSpace.SymTensorHilbert ℂ H 0 := symBasisVec e Fin.elim0
    have hv_eq : v = InnerProductSpace.symTprod ℂ (fun _ : Fin 0 ↦ e 0) := by
      dsimp [v]; rw [symBasisVec_def]; congr 1; exact funext fun r ↦ Fin.elim0 r
    have hAv : A v = v := by
      rw [hv_eq, InnerProductSpace.symTensorOp_symTprod_const]; congr 1; ext r; exact Fin.elim0 r
    have hle := ContinuousLinearMap.le_opNorm A v
    rwa [hAv, hv_eq, InnerProductSpace.norm_symTprod_const, pow_zero, mul_one] at hle
  · let t : ℤ := l ⟨0, hn⟩
    have hlt : ∀ r, l r = t := fun r ↦ hl r ⟨0, hn⟩
    by_cases ht0 : t = 0
    · have hid : A = ContinuousLinearMap.id ℂ (InnerProductSpace.SymTensorHilbert ℂ H n) := by
        have hfam : (fun r ↦ weightedShiftPow e α hα (l r)) =
            fun _ : Fin n ↦ ContinuousLinearMap.id ℂ H := by
          ext r x; rw [hlt r, ht0, weightedShiftPow_zero]; rfl
        dsimp [A]; rw [hfam, InnerProductSpace.symTensorOp_id]
      have := nontrivial_symTensorHilbert e n; rw [hid, ContinuousLinearMap.norm_id]
    · have hpow_le : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (1 - ε) ^ (n * t.natAbs) ≤ ‖A‖ := fun ε hε ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          ((by simpa using htend.norm : Tendsto (fun k ↦ ‖α k‖) atTop (𝓝 1)).eventually
            (Ioi_mem_nhds (sub_lt_self (1 : ℝ) hε.1)))
        let i : Fin n → ℕ := fun r ↦ N + t.natAbs + r.val
        let j : Fin n → ℕ := fun r ↦ ((i r : ℤ) + t).toNat
        have hi_inj : Function.Injective i := fun _ _ h ↦ Fin.ext (by dsimp [i] at h; omega)
        have hj_inj : Function.Injective j := fun _ _ h ↦ Fin.ext (by dsimp [j, i] at h; omega)
        have hAi : A (symBasisVec e i) =
            (∏ r : Fin n, shiftBeta α (i r) t) • symBasisVec e j := by
          dsimp [A]; rw [symTensorOp_weightedShiftPow_basis]
          have hterm : ∀ π : Equiv.Perm (Fin n),
              (∏ r : Fin n, shiftBeta α (i r) (l (π r))) •
                symExtBasisVec e (fun r ↦ (i r : ℤ) + l (π r)) =
              (∏ r : Fin n, shiftBeta α (i r) t) • symBasisVec e j := fun π ↦ by
            simp_rw [hlt (π _)]; rw [symExtBasisVec_eq_of_nonneg e fun r ↦ by dsimp [i]; omega]
          rw [Finset.sum_congr rfl fun π _ ↦ hterm π, Finset.sum_const, Finset.card_univ,
            Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
        have hnorm_eq : ‖symBasisVec e j‖ = ‖symBasisVec e i‖ := by
          rw [symBasisVec_def, symBasisVec_def,
            InnerProductSpace.norm_symTprod_orthonormal_injective e.orthonormal hi_inj,
            InnerProductSpace.norm_symTprod_orthonormal_injective e.orthonormal hj_inj]
        have hbeta : (1 - ε) ^ (n * t.natAbs) ≤ ∏ r : Fin n, ‖shiftBeta α (i r) t‖ := by
          rw [show (1 - ε) ^ (n * t.natAbs) = ∏ _r : Fin n, (1 - ε) ^ t.natAbs by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (sub_nonneg.mpr hε.2.le) _)
            fun r _ ↦ norm_shiftBeta_ge_one_sub_of_ge hε.2.le hN (by dsimp [i]; omega)
        have hpos_i := norm_symBasisVec_pos e i
        have hle := ContinuousLinearMap.le_opNorm A (symBasisVec e i)
        rw [hAi, norm_smul, norm_prod, hnorm_eq] at hle
        exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_right hbeta hpos_i.le).trans hle)
          hpos_i
      have hlim : Tendsto (fun m : ℕ ↦ (1 - ((m + 2 : ℝ)⁻¹)) ^ (n * t.natAbs)) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))).pow
          (n * t.natAbs)
      exact le_of_tendsto hlim (Filter.Eventually.of_forall fun m ↦
        hpow_le ((m + 2 : ℝ)⁻¹) ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩)

private lemma symTensorOp_symTestVec_decomp (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {n : ℕ} (l : Fin n → ℤ) (k : ℕ) :
    let rk : ℤ := (k : ℤ) + shiftSum l
    let S_all : Finset (Sym ℕ n) := (Finset.Icc 1 (shiftOrbitCard l)).biUnion (symFiber l rk)
    let coeff : Sym ℕ n → ℂ := fun s' ↦
      Complex.ofReal (Real.sqrt (Combinatorics.boundedPartCount k n : ℝ)⁻¹) * ((n ! : ℂ)⁻¹) *
        ∑ s ∈ symNatLayer k n, Complex.ofReal (‖symRepVec e s‖⁻¹) *
          ∑ π ∈ permFixing l (symRep s') (symRep s), ∏ r, shiftBeta α (symRep s r) (l (π r))
    InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r)) (symTestVec e k n) =
      ∑ s' ∈ S_all, coeff s' • symRepVec e s' := by
  intro rk S_all coeff
  let A := InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))
  have hterm : ∀ s ∈ symNatLayer k n, A (symRepVec e s) = ((n ! : ℂ)⁻¹) •
      ∑ s' ∈ S_all, (∑ π ∈ permFixing l (symRep s') (symRep s),
        ∏ r, shiftBeta α (symRep s r) (l (π r))) • symRepVec e s' := fun s hs ↦ by
    have hwt : (∑ r, (symRep s r : ℤ)) + shiftSum l = rk := by
      have h1 : ∑ r, symRep s r = k := by rw [sum_symRep]; exact mem_symNatLayer_iff.mp hs
      rw [show (∑ r, (symRep s r : ℤ)) = (k : ℤ) by exact_mod_cast h1]
    rw [symRepVec_def, symTensorOp_weightedShiftPow_basis_valid, sum_validSymPerms, hwt]
    congr 1; rw [Finset.sum_biUnion (pairwiseDisjoint_symFiber l rk _)]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun π hπ ↦ ?_
    congr 1; rw [symBasisVec_eq_symRepVec]; congr 1
    rw [permFixing_symRep, Finset.mem_filter] at hπ
    have hπ2 : mkSymZ (fun r ↦ (symRep s r : ℤ) + l (π r)) =
        mkSymZ (fun r ↦ (symRep s' r : ℤ)) := by
      rw [← symNatToZ_mkSymNat, mkSymNat_symRep]; exact hπ.2
    have hnn : ∀ r, 0 ≤ (symRep s r : ℤ) + l (π r) := by
      obtain ⟨ρ, hρ⟩ := mkSymZ_eq_iff.mp hπ2; intro r
      simp [Function.comp_apply, congrFun hρ r]
    refine symNatToZ_injective ?_
    rw [symNatToZ_mkSymNat, ← hπ.2]; congr 1; ext r; exact Int.toNat_of_nonneg (hnn r)
  rw [symTestVec, map_smul, map_sum, Finset.smul_sum]
  calc ∑ s ∈ symNatLayer k n,
        Complex.ofReal (Real.sqrt (Combinatorics.boundedPartCount k n : ℝ)⁻¹) •
          A (Complex.ofReal (‖symRepVec e s‖⁻¹) • symRepVec e s)
      = ∑ s ∈ symNatLayer k n, ∑ s' ∈ S_all,
          (Complex.ofReal (Real.sqrt (Combinatorics.boundedPartCount k n : ℝ)⁻¹) * ((n ! : ℂ)⁻¹) *
            Complex.ofReal (‖symRepVec e s‖⁻¹) *
            ∑ π ∈ permFixing l (symRep s') (symRep s),
              ∏ r, shiftBeta α (symRep s r) (l (π r))) • symRepVec e s' := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [map_smul, hterm s hs, smul_smul, smul_smul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun s' _ ↦ by rw [smul_smul]; congr 1; ring
    _ = ∑ s' ∈ S_all, coeff s' • symRepVec e s' := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [← Finset.sum_smul]; congr 1; dsimp [coeff]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma symGood_lower_sq_of_nonneg (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (hnn : ∀ m, 0 ≤ (α m).re ∧ (α m).im = 0)
    {n : ℕ} (hn : 1 ≤ n) (l : Fin n → ℤ) (hl : ∃ a b : Fin n, l a ≠ l b)
    {ε : ℝ} (hε1 : ε ≤ 1) (k : ℕ) :
    (#(symGood l α ((k : ℤ) + shiftSum l) ε) : ℝ) / (Combinatorics.boundedPartCount k n : ℝ) *
        ((1 - ε) ^ ∑ r : Fin n, (l r).natAbs) ^ 2 ≤
      ‖InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))
        (symTestVec e k n)‖ ^ 2 := by
  let L : ℕ := ∑ r : Fin n, (l r).natAbs
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  let rk : ℤ := (k : ℤ) + shiftSum l
  let S_all : Finset (Sym ℕ n) := (Finset.Icc 1 (shiftOrbitCard l)).biUnion (symFiber l rk)
  let coeff : Sym ℕ n → ℂ := fun s' ↦
    Complex.ofReal (Real.sqrt (Combinatorics.boundedPartCount k n : ℝ)⁻¹) * ((n ! : ℂ)⁻¹) *
      ∑ s ∈ symNatLayer k n, Complex.ofReal (‖symRepVec e s‖⁻¹) *
        ∑ π ∈ permFixing l (symRep s') (symRep s), ∏ r, shiftBeta α (symRep s r) (l (π r))
  have hnorm_sq :
      ‖InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))
          (symTestVec e k n)‖ ^ 2 = ∑ s' ∈ S_all, ‖coeff s'‖ ^ 2 * ‖symRepVec e s'‖ ^ 2 := by
    rw [symTensorOp_symTestVec_decomp e α hα l k,
      norm_sum_sq_of_pairwise_orthogonal _ _ fun s₁ _ s₂ _ hne ↦ by
        simp only [inner_smul_left, inner_smul_right, inner_symRepVec_eq_zero_of_ne e hne,
          mul_zero]]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [norm_smul, mul_pow]
  have hsub : symGood l α rk ε ⊆ S_all := fun s' hs' ↦
    Finset.mem_biUnion.mpr ⟨shiftOrbitCard l, Finset.mem_Icc.mpr ⟨shiftOrbitCard_pos l, le_rfl⟩,
      symGood_subset_symFiber l α rk ε hs'⟩
  have hPpos : (0 : ℝ) < Combinatorics.boundedPartCount k n :=
    Nat.cast_pos.mpr (Combinatorics.boundedPartCount_pos k hn)
  have hgood_term : ∀ s' ∈ symGood l α rk ε,
      (Combinatorics.boundedPartCount k n : ℝ)⁻¹ * ((1 - ε) ^ L) ^ 2 ≤
        ‖coeff s'‖ ^ 2 * ‖symRepVec e s'‖ ^ 2 := fun s' hs' ↦ by
    have hfib : s' ∈ symFiber l rk (shiftOrbitCard l) := symGood_subset_symFiber l α rk ε hs'
    have hs'_inj : Function.Injective (symRep s') := injective_symRep_of_mem_symFiber_max hl hfib
    have hpre_sub : symPreimage l s' ⊆ symNatLayer k n := fun s hs ↦ by
      obtain ⟨π, hπ⟩ := mem_symPreimage_iff.mp hs
      have hsum := sum_add_shiftSum_eq_of_mem_permFixing
        (by rw [permFixing_symRep, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hπ⟩)
      rw [← Nat.cast_sum, sum_symRep] at hsum
      have hwt_s' := (mem_symFiber_iff.mp hfib).1; rw [mem_symNatLayer_iff]; omega
    let innerReal (s : Sym ℕ n) : ℝ :=
      (n ! : ℝ)⁻¹ * (‖symRepVec e s‖⁻¹) * ∑ π ∈ permFixing l (symRep s') (symRep s),
        ∏ r, ‖shiftBeta α (symRep s r) (l (π r))‖
    have hcoeff_eq : coeff s' = Complex.ofReal
        (Real.sqrt (Combinatorics.boundedPartCount k n : ℝ)⁻¹ *
          ∑ s ∈ symNatLayer k n, innerReal s) := by
      dsimp [coeff, innerReal]; push_cast; rw [mul_assoc, Finset.mul_sum]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
      have hre : ∀ π : Equiv.Perm (Fin n), ∏ r, shiftBeta α (symRep s r) (l (π r)) =
          ((∏ r, ‖shiftBeta α (symRep s r) (l (π r))‖ : ℝ) : ℂ) := fun π ↦ by
        rw [complex_eq_ofReal_norm_of_nonneg (prod_nonneg_real_of_nonneg Finset.univ _
          fun r _ ↦ shiftBeta_nonneg_real_of_nonneg hnn _ _), norm_prod]
      simp_rw [hre]; push_cast; ring
    have hinner_nn : ∀ s, 0 ≤ innerReal s := fun s ↦ mul_nonneg
      (mul_nonneg (by positivity) (inv_nonneg.mpr (norm_nonneg _)))
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hterm_ge : ∀ s ∈ symPreimage l s',
        (Real.sqrt (n ! : ℝ) / (shiftOrbitCard l : ℝ)) * (1 - ε) ^ L ≤ innerReal s := fun s hs ↦ by
      have hsum_ge : (#(permFixing l (symRep s') (symRep s)) : ℝ) * (1 - ε) ^ L ≤
          ∑ π ∈ permFixing l (symRep s') (symRep s),
            ∏ r, ‖shiftBeta α (symRep s r) (l (π r))‖ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun π hπ ↦ ?_
        rw [show L = ∑ r : Fin n, (l (π r)).natAbs from (Fintype.sum_equiv π
          (fun r ↦ (l (π r)).natAbs) (fun r ↦ (l r).natAbs) fun _ ↦ rfl).symm,
          ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg h1ε _) fun r _ ↦
          one_sub_pow_le_norm_shiftBeta_of_mem_symGood hε1 hs' hπ r
      have hcard_ge : Real.sqrt (n ! : ℝ) / (shiftOrbitCard l : ℝ) ≤
          (#(permFixing l (symRep s') (symRep s)) : ℝ) / ((n ! : ℝ) * ‖symRepVec e s‖) := by
        have hs_pre : mkSymNat (symRep s) ∈ symPreimage l (mkSymNat (symRep s')) := by
          rw [mkSymNat_symRep, mkSymNat_symRep]; exact hs
        have hnorm_le := norm_symBasisVec_le_mul_card_permFixing e hs'_inj hs_pre
        rw [← symRepVec_def] at hnorm_le
        have hpos_s := norm_symRepVec_pos e s
        have horb_pos : (0 : ℝ) < shiftOrbitCard l := Nat.cast_pos.mpr (shiftOrbitCard_pos l)
        have hfac_pos : (0 : ℝ) < n ! := by positivity
        rw [div_le_div_iff₀ horb_pos (mul_pos hfac_pos hpos_s)]
        have h1 := (le_div_iff₀ (mul_pos hfac_pos (Real.sqrt_pos.mpr hfac_pos))).mp hnorm_le
        nlinarith [Real.sq_sqrt hfac_pos.le]
      calc (Real.sqrt (n ! : ℝ) / (shiftOrbitCard l : ℝ)) * (1 - ε) ^ L
          ≤ ((#(permFixing l (symRep s') (symRep s)) : ℝ) / ((n ! : ℝ) * ‖symRepVec e s‖)) *
              (1 - ε) ^ L := mul_le_mul_of_nonneg_right hcard_ge (pow_nonneg h1ε L)
        _ = (n ! : ℝ)⁻¹ * (‖symRepVec e s‖⁻¹) *
              ((#(permFixing l (symRep s') (symRep s)) : ℝ) * (1 - ε) ^ L) := by ring
        _ ≤ innerReal s := mul_le_mul_of_nonneg_left hsum_ge
              (mul_nonneg (by positivity) (inv_nonneg.mpr (norm_nonneg _)))
    have hsum_inner : Real.sqrt (n ! : ℝ) * (1 - ε) ^ L ≤ ∑ s ∈ symNatLayer k n, innerReal s := by
      have horb_ne : (shiftOrbitCard l : ℝ) ≠ 0 := (Nat.cast_pos.mpr (shiftOrbitCard_pos l)).ne'
      calc Real.sqrt (n ! : ℝ) * (1 - ε) ^ L
          = ∑ _s ∈ symPreimage l s',
              (Real.sqrt (n ! : ℝ) / (shiftOrbitCard l : ℝ)) * (1 - ε) ^ L := by
            rw [Finset.sum_const, nsmul_eq_mul, (mem_symFiber_iff.mp hfib).2]
            field_simp [horb_ne]
        _ ≤ ∑ s ∈ symPreimage l s', innerReal s := Finset.sum_le_sum hterm_ge
        _ ≤ ∑ s ∈ symNatLayer k n, innerReal s :=
            Finset.sum_le_sum_of_subset_of_nonneg hpre_sub fun s _ _ ↦ hinner_nn s
    have hcoeff_ge : Real.sqrt (Combinatorics.boundedPartCount k n : ℝ)⁻¹ * Real.sqrt (n ! : ℝ) *
        (1 - ε) ^ L ≤ ‖coeff s'‖ := by
      rw [hcoeff_eq, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun s _ ↦ hinner_nn s)), mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_inner (Real.sqrt_nonneg _)
    have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    calc (Combinatorics.boundedPartCount k n : ℝ)⁻¹ * ((1 - ε) ^ L) ^ 2
        = (Real.sqrt (Combinatorics.boundedPartCount k n : ℝ)⁻¹ * Real.sqrt (n ! : ℝ) *
            (1 - ε) ^ L) ^ 2 * ((Real.sqrt (n ! : ℝ))⁻¹) ^ 2 := by
          rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (inv_nonneg.mpr hPpos.le),
            Real.sq_sqrt (Nat.cast_nonneg _)]; field_simp [hfac_ne]
      _ ≤ ‖coeff s'‖ ^ 2 * ‖symRepVec e s'‖ ^ 2 := by
          rw [norm_symRepVec_of_injective e hs'_inj]
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hcoeff_ge) (sq_nonneg _)
  calc (#(symGood l α rk ε) : ℝ) / (Combinatorics.boundedPartCount k n : ℝ) * ((1 - ε) ^ L) ^ 2
      = ∑ _s' ∈ symGood l α rk ε,
          (Combinatorics.boundedPartCount k n : ℝ)⁻¹ * ((1 - ε) ^ L) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ s' ∈ symGood l α rk ε, ‖coeff s'‖ ^ 2 * ‖symRepVec e s'‖ ^ 2 :=
        Finset.sum_le_sum hgood_term
    _ ≤ ∑ s' ∈ S_all, ‖coeff s'‖ ^ 2 * ‖symRepVec e s'‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = _ := hnorm_sq.symm

private lemma eventually_le_norm_symTensorOp_symTestVec_of_nonneg (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (htend : Tendsto α atTop (𝓝 1))
    (hnn : ∀ m, 0 ≤ (α m).re ∧ (α m).im = 0) {n : ℕ} (hn : 1 ≤ n) (l : Fin n → ℤ)
    (hl : ∃ a b : Fin n, l a ≠ l b) {r : ℝ} (hr : r < 1) :
    ∀ᶠ k : ℕ in atTop,
      r ≤ ‖InnerProductSpace.symTensorOp (fun m ↦ weightedShiftPow e α hα (l m))
        (symTestVec e k n)‖ := by
  let L : ℕ := ∑ m : Fin n, (l m).natAbs
  have htend_pow : Tendsto (fun ε : ℝ ↦ (1 - ε) ^ L) (𝓝 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))).pow L
  obtain ⟨ε, hε0, hε1, hε_pow⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ max r 0 < (1 - ε) ^ L := by
    obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend_pow (1 - max r 0)
      (sub_pos.mpr (max_lt hr zero_lt_one))
    let ε : ℝ := min (δ / 2) (1 / 2)
    refine ⟨ε, by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
    have hdist := hδ (x := ε) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos))
    rw [Real.dist_eq, abs_lt] at hdist; linarith [hdist.1]
  have h1ε_pos : 0 < (1 - ε) ^ L := pow_pos (sub_pos.mpr hε1) L
  have hlim_prod : Tendsto (fun k : ℕ ↦
      (#(symGood l α ((k : ℤ) + shiftSum l) ε) : ℝ) /
        (Combinatorics.boundedPartCount k n : ℝ) * ((1 - ε) ^ L) ^ 2)
      atTop (𝓝 (((1 - ε) ^ L) ^ 2)) := by
    simpa using (tendsto_card_symGood_div_boundedPartCount hn l
      (by simpa using htend.norm) hε0).mul_const (((1 - ε) ^ L) ^ 2)
  filter_upwards [hlim_prod.eventually (Ioi_mem_nhds
    ((sq_lt_sq₀ (le_max_right _ _) h1ε_pos.le).mpr hε_pow))] with k hk
  have hsq : (max r 0) ^ 2 ≤
      ‖InnerProductSpace.symTensorOp (fun m ↦ weightedShiftPow e α hα (l m))
        (symTestVec e k n)‖ ^ 2 :=
    (le_of_lt hk).trans (symGood_lower_sq_of_nonneg e hα hnn hn l hl hε1.le k)
  exact (le_max_left r 0).trans ((sq_le_sq₀ (le_max_right _ _) (norm_nonneg _)).mp hsq)

private lemma card_symNatLayer_filter_first_lt_le {n : ℕ} (hn : 2 ≤ n) (d k : ℕ) :
    (#((symNatLayer k n).filter fun s ↦ symRep s ⟨0, by omega⟩ < d) : ℝ) ≤
      d * (k + 1 : ℝ) ^ (n - 2) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let R := {t : Fin n // t ≠ i₀ ∧ t ≠ i₁}
  let target : Finset (ℕ × (R → ℕ)) :=
    Finset.range d ×ˢ Fintype.piFinset fun _ : R ↦ Finset.range (k + 1)
  have hcard : #((symNatLayer k n).filter fun s ↦ symRep s i₀ < d) ≤ #target := by
    refine Finset.card_le_card_of_injOn (fun s ↦ (symRep s i₀, fun t : R ↦ symRep s t.1)) ?_ ?_
    · intro s hs; rw [Finset.mem_coe, Finset.mem_filter, mem_symNatLayer_iff] at hs
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hs.2,
        Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩)
      rw [← hs.1, ← sum_symRep]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t.1)
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, mem_symNatLayer_iff] at hs₁ hs₂
      have h0 : symRep s₁ i₀ = symRep s₂ i₀ := congrArg Prod.fst heq
      have hrest : ∀ t : R, symRep s₁ t.1 = symRep s₂ t.1 := congrFun (congrArg Prod.snd heq)
      have hsum_eq : ∀ s : Sym ℕ n, ∑ t : Fin n, symRep s t = k →
          symRep s i₀ + symRep s i₁ + ∑ t ∈ (Finset.univ.erase i₀).erase i₁, symRep s t = k :=
        fun s hs ↦ by
          rw [add_assoc, Finset.add_sum_erase _ (symRep s)
            (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩),
            Finset.add_sum_erase _ (symRep s) (Finset.mem_univ i₀), hs]
      have hsum1 := hsum_eq s₁ (by rw [sum_symRep]; exact hs₁.1)
      have hsum2 := hsum_eq s₂ (by rw [sum_symRep]; exact hs₂.1)
      have hrest_sum : ∑ t ∈ (Finset.univ.erase i₀).erase i₁, symRep s₁ t =
          ∑ t ∈ (Finset.univ.erase i₀).erase i₁, symRep s₂ t :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at ht; exact hrest ⟨t, ht.2.1, ht.1⟩
      have h1 : symRep s₁ i₁ = symRep s₂ i₁ := by omega
      refine symRep_injective (funext fun r ↦ ?_)
      by_cases hr0 : r = i₀
      · subst hr0; exact h0
      · by_cases hr1 : r = i₁
        · subst hr1; exact h1
        · exact hrest ⟨r, hr0, hr1⟩
  have hR_card : Fintype.card R = n - 2 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun t : Fin n ↦
      t ∉ ({i₀, i₁} : Finset (Fin n))) fun t ↦ by simp [not_or]),
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hi01]
  have htarget_card : #target = d * (k + 1) ^ (n - 2) := by
    rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Finset.card_range, hR_card]
  exact_mod_cast hcard.trans_eq htarget_card

private lemma tendsto_norm_symTestVec_sub_tailProj (e : HilbertBasis ℕ ℂ H) {n : ℕ} (hn : 2 ≤ n)
    (d : ℕ) :
    Tendsto (fun k : ℕ ↦
      ‖symTestVec e k n -
        InnerProductSpace.symTensorOp (fun _ : Fin n ↦ tailProj e d) (symTestVec e k n)‖)
      atTop (𝓝 0) := by
  let P := InnerProductSpace.symTensorOp (fun _ : Fin n ↦ tailProj e d)
  let i₀ : Fin n := ⟨0, by omega⟩
  have hP_ge : ∀ s : Sym ℕ n, d ≤ symRep s i₀ → P (symRepVec e s) = symRepVec e s := fun s hs ↦ by
    rw [symRepVec_def, symBasisVec_def, InnerProductSpace.symTensorOp_symTprod]
    have hterm : ∀ π : Equiv.Perm (Fin n),
        InnerProductSpace.symTprod ℂ (fun r ↦ tailProj e d (e (symRep s r))) =
          InnerProductSpace.symTprod ℂ (fun r ↦ e (symRep s r)) := fun _ ↦ by
      congr 1; ext r; rw [tailProj_basis, ite_eq_left_iff.mpr]
      exact fun hlt ↦ absurd (hs.trans (monotone_symRep s (Fin.le_def.mpr (Nat.zero_le _)))) hlt
    rw [Finset.sum_congr rfl fun π _ ↦ hterm π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
  have hP_lt : ∀ s : Sym ℕ n, symRep s i₀ < d → P (symRepVec e s) = 0 := fun s hs ↦ by
    rw [symRepVec_def, symBasisVec_def, InnerProductSpace.symTensorOp_symTprod]
    have hterm : ∀ π : Equiv.Perm (Fin n),
        InnerProductSpace.symTprod ℂ (fun r ↦ tailProj e d (e (symRep s r))) = 0 := fun _ ↦
      InnerProductSpace.symTprod_coord_zero _ i₀
        (by rw [tailProj_basis, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hs))])
    rw [Finset.sum_congr rfl fun π _ ↦ hterm π, Finset.sum_const_zero, smul_zero]
  have hdiff_sq : ∀ k : ℕ,
      ‖symTestVec e k n - P (symTestVec e k n)‖ ^ 2 =
        (#((symNatLayer k n).filter fun s ↦ symRep s i₀ < d) : ℝ) /
          (Combinatorics.boundedPartCount k n : ℝ) := fun k ↦ by
    have hdiff : symTestVec e k n - P (symTestVec e k n) =
        Complex.ofReal (Real.sqrt (Combinatorics.boundedPartCount k n : ℝ)⁻¹) •
          ∑ s ∈ (symNatLayer k n).filter fun s ↦ symRep s i₀ < d,
            Complex.ofReal (‖symRepVec e s‖⁻¹) • symRepVec e s := by
      rw [symTestVec, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib]; congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (symNatLayer k n) (fun s ↦ symRep s i₀ < d)]
      rw [Finset.sum_eq_zero (s := (symNatLayer k n).filter fun s ↦ ¬ symRep s i₀ < d)
        fun s hs ↦ by rw [Finset.mem_filter, not_lt] at hs; rw [map_smul, hP_ge s hs.2, sub_self],
        add_zero]
      exact Finset.sum_congr rfl fun s hs ↦ by
        rw [Finset.mem_filter] at hs; rw [map_smul, hP_lt s hs.2, smul_zero, sub_zero]
    have hpos : (0 : ℝ) < Combinatorics.boundedPartCount k n :=
      Nat.cast_pos.mpr (Combinatorics.boundedPartCount_pos k (by omega))
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr hpos.le), norm_sum_unit_symRepVec_sq, div_eq_inv_mul, mul_comm]
  obtain ⟨c, hcpos, hc⟩ :=
    Combinatorics.eventually_pos_mul_pow_le_boundedPartCount (n := n) (by omega)
  have hsq_tend :
      Tendsto (fun k : ℕ ↦ ‖symTestVec e k n - P (symTestVec e k n)‖ ^ 2) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k : ℕ ↦ (d * 2 ^ (n - 2) / c) * (k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (d : ℝ) * 2 ^ (n - 2) / c)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hc, eventually_ge_atTop 1] with k hck hk
    rw [hdiff_sq]
    have hkpos : (0 : ℝ) < k := by positivity
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hnum : (#((symNatLayer k n).filter fun s ↦ symRep s i₀ < d) : ℝ) ≤
        (d : ℝ) * 2 ^ (n - 2) * (k : ℝ) ^ (n - 2) :=
      (card_symNatLayer_filter_first_lt_le hn d k).trans <| by
        calc d * (k + 1 : ℝ) ^ (n - 2) ≤ d * (2 * (k : ℝ)) ^ (n - 2) := by gcongr; linarith
          _ = (d : ℝ) * 2 ^ (n - 2) * (k : ℝ) ^ (n - 2) := by rw [mul_pow]; ring
    have hpow : (k : ℝ) ^ (n - 1) = (k : ℝ) ^ (n - 2) * (k : ℝ) := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    have hpow_ne : (k : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ hkpos.ne'
    calc (#((symNatLayer k n).filter fun s ↦ symRep s i₀ < d) : ℝ) /
            (Combinatorics.boundedPartCount k n : ℝ)
        ≤ ((d : ℝ) * 2 ^ (n - 2) * (k : ℝ) ^ (n - 2)) / (c * (k : ℝ) ^ (n - 1)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hck
      _ = (d * 2 ^ (n - 2) / c) * (k : ℝ)⁻¹ := by rw [hpow]; field_simp [hkpos.ne', hpow_ne]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_tend.sqrt

private lemma opNorm_symTensorOp_ge_one_of_tendsto_one (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (htend : Tendsto α atTop (𝓝 1))
    (hreg : IsRegularWeight α) {n : ℕ} (l : Fin n → ℤ) :
    1 ≤ ‖InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ := by
  by_cases hconst : ∀ r s : Fin n, l r = l s
  · exact opNorm_symTensorOp_ge_one_of_const_shift e hα htend l hconst
  · push Not at hconst; obtain ⟨a, b, hab⟩ := hconst
    have hn2 : 2 ≤ n := by
      by_contra hlt; have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
      exact hab (congrArg l (Subsingleton.elim a b))
    have hn_pos : (0 : ℝ) < n := by positivity
    let A_op := InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))
    let U_op := InnerProductSpace.symTensorOp (fun r ↦ unilateralShiftPow e (l r))
    have hU_le : ‖U_op‖ ≤ 1 :=
      (InnerProductSpace.norm_symTensorOp_le _).trans_eq (by simp [norm_unilateralShiftPow])
    have hA_fac : ∀ r, ‖weightedShiftPow e α hα (l r)‖ ≤ 1 := fun r ↦ by
      rw [norm_weightedShiftPow_of_isRegularWeight e hα htend hreg (l r)]; simp
    have hδ_bound : ∀ δ : ℝ, 0 < δ → 1 - δ ≤ ‖A_op‖ := fun δ hδ ↦ by
      obtain ⟨d, hd⟩ := (Filter.eventually_all.mpr fun r : Fin n ↦
        (tendsto_opNorm_weightedShiftPow_sub_unilateralShiftPow_comp_tailProj e hα htend
          (l r)).eventually (Iio_mem_nhds (show (0 : ℝ) < δ / (3 * n) by positivity))).exists
      let P_d := InnerProductSpace.symTensorOp (fun _ : Fin n ↦ tailProj e d)
      have hP_proj : ‖tailProj e d‖ ≤ 1 := by
        rw [tailProj_def]; exact Submodule.starProjection_norm_le (tailSubspace e d)
      have hP_le : ‖P_d‖ ≤ 1 := (InnerProductSpace.norm_symTensorOp_le _).trans <|
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hP_proj).trans_eq (by simp)
      have hdiff_op : ‖U_op ∘L P_d - A_op ∘L P_d‖ ≤ δ / 3 := by
        rw [← InnerProductSpace.symTensorOp_comp_const,
          ← InnerProductSpace.symTensorOp_comp_const]
        refine (InnerProductSpace.norm_symTensorOp_sub_symTensorOp_le _ _).trans ?_
        calc ∑ r : Fin n, ‖unilateralShiftPow e (l r) ∘L tailProj e d -
                weightedShiftPow e α hα (l r) ∘L tailProj e d‖ *
              ∏ j ∈ Finset.univ.erase r, max ‖unilateralShiftPow e (l j) ∘L tailProj e d‖
                ‖weightedShiftPow e α hα (l j) ∘L tailProj e d‖
            ≤ ∑ _r : Fin n, (δ / (3 * n)) * 1 := by
              refine Finset.sum_le_sum fun r _ ↦ mul_le_mul ?_ ?_ (by positivity) (by positivity)
              · rw [norm_sub_rev, ← ContinuousLinearMap.sub_comp]; exact (hd r).le
              · refine (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ))
                    (fun _ _ ↦ le_trans (norm_nonneg _) (le_max_left _ _)) fun j _ ↦
                      max_le ?_ ?_).trans_eq (by simp)
                · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (by rw [norm_unilateralShiftPow, one_mul]; exact hP_proj)
                · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    ((mul_le_mul_of_nonneg_right (hA_fac j) (norm_nonneg _)).trans
                      (by simpa using hP_proj))
          _ = δ / 3 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_pos.ne']
      have hU_ev := eventually_le_norm_symTensorOp_symTestVec_of_nonneg e
        (bddAbove_range_norm_const 1) tendsto_const_nhds (fun _ ↦ ⟨zero_le_one, rfl⟩)
        (by omega) l ⟨a, b, hab⟩ (r := 1 - δ / 3) (by linarith)
      have hP_ev : ∀ᶠ k : ℕ in atTop,
          ‖symTestVec e k n - P_d (symTestVec e k n)‖ < δ / 3 :=
        (tendsto_norm_symTestVec_sub_tailProj e hn2 d).eventually (Iio_mem_nhds (by positivity))
      obtain ⟨k, hkU, hkP⟩ := (hU_ev.and hP_ev).exists
      have hnorm_uk : ‖symTestVec e k n‖ = 1 := norm_symTestVec_eq_one e (by omega)
      have h1 : ‖U_op (symTestVec e k n - P_d (symTestVec e k n))‖ ≤ δ / 3 :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hU_le).trans hkP.le)
      have h2 : ‖(U_op ∘L P_d - A_op ∘L P_d) (symTestVec e k n)‖ ≤ δ / 3 :=
        (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hnorm_uk, mul_one]; exact hdiff_op)
      have h3 : ‖A_op (P_d (symTestVec e k n))‖ ≤ ‖A_op‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_of_le_one_right (norm_nonneg _) <|
          (ContinuousLinearMap.le_opNorm P_d _).trans (by rw [hnorm_uk, mul_one]; exact hP_le)
      have hid : U_op (symTestVec e k n) =
          U_op (symTestVec e k n - P_d (symTestVec e k n)) +
            (U_op ∘L P_d - A_op ∘L P_d) (symTestVec e k n) + A_op (P_d (symTestVec e k n)) := by
        simp only [map_sub, sub_apply, ContinuousLinearMap.comp_apply]; abel
      have htri : ‖U_op (symTestVec e k n)‖ ≤ δ / 3 + δ / 3 + ‖A_op‖ := by
        rw [hid]; grw [norm_add_le, norm_add_le, h1, h2, h3]
      change 1 - δ / 3 ≤ ‖U_op (symTestVec e k n)‖ at hkU; linarith
    by_contra hlt; have hgap : 0 < 1 - ‖A_op‖ := sub_pos.mpr (not_le.mp hlt)
    linarith [hδ_bound ((1 - ‖A_op‖) / 2) (half_pos hgap)]

/-- If `α` is a regular weight converging to `μ`, then
`‖symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ = ‖μ‖ ^ ∑ r, (l r).natAbs`. -/
theorem symTensorOp_weightedShiftPow_opNorm_eq_pow_of_isRegularWeight (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Tendsto α atTop (𝓝 μ)) (hreg : IsRegularWeight α) {n : ℕ} (l : Fin n → ℤ) :
    ‖InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ =
      ‖μ‖ ^ ∑ r : Fin n, (l r).natAbs := by
  have hupper : ‖InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ ≤
      ‖μ‖ ^ ∑ r : Fin n, (l r).natAbs := by
    refine (InnerProductSpace.norm_symTensorOp_le _).trans_eq ?_
    simp_rw [norm_weightedShiftPow_of_isRegularWeight e hα htend hreg, Finset.prod_pow_eq_pow_sum]
  by_cases hμ : μ = 0
  · subst hμ; by_cases hl0 : ∀ r : Fin n, l r = 0
    · have hid : InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r)) =
          ContinuousLinearMap.id ℂ (InnerProductSpace.SymTensorHilbert ℂ H n) := by
        have hfam : (fun r ↦ weightedShiftPow e α hα (l r)) =
            fun _ : Fin n ↦ ContinuousLinearMap.id ℂ H := by
          ext r x; rw [hl0 r, weightedShiftPow_zero]; rfl
        rw [hfam, InnerProductSpace.symTensorOp_id]
      have := nontrivial_symTensorHilbert e n; rw [hid, ContinuousLinearMap.norm_id]; simp [hl0]
    · push Not at hl0; obtain ⟨r, hr⟩ := hl0
      have hpos : 0 < ∑ s : Fin n, (l s).natAbs :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨r, Finset.mem_univ _, Int.natAbs_pos.mpr hr⟩
      rw [norm_zero, zero_pow hpos.ne'] at hupper ⊢; exact le_antisymm hupper (norm_nonneg _)
  · let α' : ℕ → ℂ := μ⁻¹ • α
    have hα' : BddAbove (Set.range fun k ↦ ‖α' k‖) := bddAbove_range_norm_smul μ⁻¹ hα
    have htend' : Tendsto α' atTop (𝓝 1) := by
      change Tendsto (fun k ↦ μ⁻¹ * α k) atTop (𝓝 1)
      simpa [inv_mul_cancel₀ hμ] using (tendsto_const_nhds (x := μ⁻¹)).mul htend
    have hαeq : α = μ • α' := by ext m; simp [α', ← mul_assoc, mul_inv_cancel₀ hμ]
    let c : Fin n → ℂ := fun r ↦ (if 0 ≤ l r then μ else star μ) ^ (l r).natAbs
    have hsmul_fam : (fun r ↦ weightedShiftPow e α hα (l r)) =
        fun r ↦ c r • weightedShiftPow e α' hα' (l r) := by
      ext r x
      have hα's : BddAbove (Set.range fun k ↦ ‖(μ • α') k‖) := by rwa [← hαeq]
      rw [show weightedShiftPow e α hα (l r) = weightedShiftPow e (μ • α') hα's (l r) by congr 1,
        weightedShiftPow_smul e μ α' hα' hα's (l r)]
    have hc_prod : ‖∏ r : Fin n, c r‖ = ‖μ‖ ^ ∑ r : Fin n, (l r).natAbs := by
      rw [norm_prod]
      have hfac : ∀ r : Fin n, ‖c r‖ = ‖μ‖ ^ (l r).natAbs := fun r ↦ by
        dsimp [c]; rw [norm_pow]; split_ifs <;> simp
      simp_rw [hfac, Finset.prod_pow_eq_pow_sum]
    have hlower : ‖μ‖ ^ ∑ r : Fin n, (l r).natAbs ≤
        ‖InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ := by
      rw [hsmul_fam, symTensorOp_smul_family, norm_smul, hc_prod]
      exact le_mul_of_one_le_right (by positivity)
        (opNorm_symTensorOp_ge_one_of_tendsto_one e hα' htend' (isRegularWeight_smul hreg μ⁻¹) l)
    exact le_antisymm hupper hlower

/-- Multiplicativity of the operator norm for symmetric tensor products of signed powers of a
regular weighted shift:
`‖symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ = ∏ r, ‖weightedShiftPow e α hα (l r)‖`.
-/
theorem symTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Tendsto α atTop (𝓝 μ)) (hreg : IsRegularWeight α) {n : ℕ} (l : Fin n → ℤ) :
    ‖InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ =
      ∏ r : Fin n, ‖weightedShiftPow e α hα (l r)‖ := by
  rw [symTensorOp_weightedShiftPow_opNorm_eq_pow_of_isRegularWeight e hα htend hreg l]
  simp_rw [norm_weightedShiftPow_of_isRegularWeight e hα htend hreg, Finset.prod_pow_eq_pow_sum]

end ForwardMain

end ForwardDirection

/-! ### Direction `(2) ⇒ (1)` and shared tensor-shift contraction -/

section ReverseDirection

private def pairEquiv : ℕ × ℕ ≃ (Fin 2 → ℕ) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := by ext r; fin_cases r <;> rfl

private def tensorCoord {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H)
    (z : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) (i j : ℕ) : ℂ :=
  ⟪InnerProductSpace.CompletedPiTensorHilbert.tprod ℂ ![e i, e j], z⟫_ℂ

private lemma hasSum_norm_sq_tensorCoord {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H)
    (z : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) :
    HasSum (fun p : ℕ × ℕ ↦ ‖tensorCoord e z p.1 p.2‖ ^ 2) (‖z‖ ^ 2) := by
  let b := InnerProductSpace.CompletedPiTensorHilbert.hilbertBasis (𝕜 := ℂ)
    (H := fun _ : Fin 2 ↦ H) (fun _ ↦ e)
  have hb : ∀ p : ℕ × ℕ, b (pairEquiv p) =
      InnerProductSpace.CompletedPiTensorHilbert.tprod ℂ ![e p.1, e p.2] := fun p ↦ by
    rw [InnerProductSpace.CompletedPiTensorHilbert.hilbertBasis_apply]; congr 1
    ext r; fin_cases r <;> rfl
  have h0 := _root_.HilbertBasis.hasSum_norm_sq_inner b z
  rw [← Equiv.hasSum_iff pairEquiv] at h0
  simpa [Function.comp_def, hb, tensorCoord] using h0

private lemma tensorCoord_tprod_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (a b i j : ℕ) :
    tensorCoord e (InnerProductSpace.CompletedPiTensorHilbert.tprod ℂ ![e a, e b]) i j =
      if i = a ∧ j = b then 1 else 0 := by
  rw [tensorCoord, InnerProductSpace.CompletedPiTensorHilbert.inner_tprod_tprod, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    orthonormal_iff_ite.mp e.orthonormal]
  by_cases hia : i = a <;> by_cases hjb : j = b <;> simp [hia, hjb]

private lemma symAvgOp_fin2_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ) (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) :
    let S := weightedShift e α hα
    InnerProductSpace.symAvgOp ![S, ContinuousLinearMap.id ℂ H] = (2⁻¹ : ℂ) •
      (InnerProductSpace.CompletedPiTensorHilbert.mapL ![S, ContinuousLinearMap.id ℂ H] +
        InnerProductSpace.CompletedPiTensorHilbert.mapL ![ContinuousLinearMap.id ℂ H, S]) := by
  intro S
  refine InnerProductSpace.CompletedPiTensorHilbert.hom_ext fun x ↦ ?_
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have h0' : (fun r : Fin 2 ↦
      (![S, ContinuousLinearMap.id ℂ H] ((1 : Equiv.Perm (Fin 2)) r)) (x r)) =
      fun r ↦ (![S, ContinuousLinearMap.id ℂ H] r) (x r) := by ext r; fin_cases r <;> rfl
  have h1' : (fun r : Fin 2 ↦
      (![S, ContinuousLinearMap.id ℂ H] (Equiv.swap 0 1 r)) (x r)) =
      fun r ↦ (![ContinuousLinearMap.id ℂ H, S] r) (x r) := by ext r; fin_cases r <;> rfl
  rw [InnerProductSpace.symAvgOp_tprod, huniv, Finset.sum_pair hne, smul_apply, add_apply,
    InnerProductSpace.CompletedPiTensorHilbert.mapL_tprod,
    InnerProductSpace.CompletedPiTensorHilbert.mapL_tprod, h0', h1']
  simp only [Nat.factorial_two, Nat.cast_ofNat]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tensorCoord_mapL_shift_id_zero (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖))
    (z : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) (j : ℕ) :
    tensorCoord e (InnerProductSpace.CompletedPiTensorHilbert.mapL
      ![weightedShift e α hα, ContinuousLinearMap.id ℂ H] z) 0 j = 0 := by
  rw [tensorCoord, (ContinuousLinearMap.adjoint_inner_left _ _ _).symm,
    InnerProductSpace.CompletedPiTensorHilbert.adjoint_mapL,
    InnerProductSpace.CompletedPiTensorHilbert.mapL_tprod,
    InnerProductSpace.CompletedPiTensorHilbert.tprod_coord_zero _ 0
      (by simp [weightedShift_adjoint_basis_zero]), inner_zero_left]

private lemma tensorCoord_mapL_shift_id_succ (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖))
    (z : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) (i j : ℕ) :
    tensorCoord e (InnerProductSpace.CompletedPiTensorHilbert.mapL
      ![weightedShift e α hα, ContinuousLinearMap.id ℂ H] z) (i + 1) j =
      α i * tensorCoord e z i j := by
  rw [tensorCoord, (ContinuousLinearMap.adjoint_inner_left _ _ _).symm,
    InnerProductSpace.CompletedPiTensorHilbert.adjoint_mapL,
    InnerProductSpace.CompletedPiTensorHilbert.mapL_tprod,
    show (fun r : Fin 2 ↦ ContinuousLinearMap.adjoint
          (![weightedShift e α hα, ContinuousLinearMap.id ℂ H] r) (![e (i + 1), e j] r)) =
        Function.update ![e i, e j] 0 (star (α i) • (![e i, e j] 0)) by
      ext r; fin_cases r <;>
        simp [weightedShift_adjoint_basis_succ, ContinuousLinearMap.adjoint_id],
    InnerProductSpace.CompletedPiTensorHilbert.tprod_smul_coord, inner_smul_left,
    starRingEnd_apply, star_star, tensorCoord]

private lemma tensorCoord_mapL_id_shift_zero (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖))
    (z : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) (i : ℕ) :
    tensorCoord e (InnerProductSpace.CompletedPiTensorHilbert.mapL
      ![ContinuousLinearMap.id ℂ H, weightedShift e α hα] z) i 0 = 0 := by
  rw [tensorCoord, (ContinuousLinearMap.adjoint_inner_left _ _ _).symm,
    InnerProductSpace.CompletedPiTensorHilbert.adjoint_mapL,
    InnerProductSpace.CompletedPiTensorHilbert.mapL_tprod,
    InnerProductSpace.CompletedPiTensorHilbert.tprod_coord_zero _ 1
      (by simp [weightedShift_adjoint_basis_zero]), inner_zero_left]

private lemma tensorCoord_mapL_id_shift_succ (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖))
    (z : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) (i j : ℕ) :
    tensorCoord e (InnerProductSpace.CompletedPiTensorHilbert.mapL
      ![ContinuousLinearMap.id ℂ H, weightedShift e α hα] z) i (j + 1) =
      α j * tensorCoord e z i j := by
  rw [tensorCoord, (ContinuousLinearMap.adjoint_inner_left _ _ _).symm,
    InnerProductSpace.CompletedPiTensorHilbert.adjoint_mapL,
    InnerProductSpace.CompletedPiTensorHilbert.mapL_tprod,
    show (fun r : Fin 2 ↦ ContinuousLinearMap.adjoint
          (![ContinuousLinearMap.id ℂ H, weightedShift e α hα] r) (![e i, e (j + 1)] r)) =
        Function.update ![e i, e j] 1 (star (α j) • (![e i, e j] 1)) by
      ext r; fin_cases r <;>
        simp [weightedShift_adjoint_basis_succ, ContinuousLinearMap.adjoint_id],
    InnerProductSpace.CompletedPiTensorHilbert.tprod_smul_coord, inner_smul_left,
    starRingEnd_apply, star_star, tensorCoord]

private lemma hasSum_one_sub_norm_sq_fst (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖))
    (z : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) :
    let T₁ := InnerProductSpace.CompletedPiTensorHilbert.mapL
      ![weightedShift e α hα, ContinuousLinearMap.id ℂ H]
    HasSum (fun p : ℕ × ℕ ↦ (1 - ‖α p.1‖ ^ 2) * ‖tensorCoord e z p.1 p.2‖ ^ 2)
      (‖z‖ ^ 2 - ‖T₁ z‖ ^ 2) := by
  intro T₁
  have hT₁ : HasSum (fun p : ℕ × ℕ ↦ ‖α p.1‖ ^ 2 * ‖tensorCoord e z p.1 p.2‖ ^ 2)
      (‖T₁ z‖ ^ 2) := by
    rw [show (fun p : ℕ × ℕ ↦ ‖α p.1‖ ^ 2 * ‖tensorCoord e z p.1 p.2‖ ^ 2) =
        (fun p : ℕ × ℕ ↦ ‖tensorCoord e (T₁ z) p.1 p.2‖ ^ 2) ∘ fun p : ℕ × ℕ ↦ (p.1 + 1, p.2) from
      funext fun p ↦ by
        simp only [Function.comp_apply, T₁, tensorCoord_mapL_shift_id_succ, norm_mul, mul_pow]]
    refine (Function.Injective.hasSum_iff (g := fun p : ℕ × ℕ ↦ (p.1 + 1, p.2))
      (fun _ _ h ↦ Prod.ext (Nat.succ.inj (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2) ?_).mpr
      (hasSum_norm_sq_tensorCoord e (T₁ z))
    rintro ⟨_ | a, b⟩ hq
    · rw [tensorCoord_mapL_shift_id_zero, norm_zero, sq_eq_zero_iff]
    · exact absurd ⟨(a, b), rfl⟩ hq
  simpa only [one_sub_mul] using (hasSum_norm_sq_tensorCoord e z).sub hT₁

private lemma hasSum_one_sub_norm_sq_snd (e : HilbertBasis ℕ ℂ H) (α : ℕ → ℂ)
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖))
    (z : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) :
    let T₂ := InnerProductSpace.CompletedPiTensorHilbert.mapL
      ![ContinuousLinearMap.id ℂ H, weightedShift e α hα]
    HasSum (fun p : ℕ × ℕ ↦ (1 - ‖α p.2‖ ^ 2) * ‖tensorCoord e z p.1 p.2‖ ^ 2)
      (‖z‖ ^ 2 - ‖T₂ z‖ ^ 2) := by
  intro T₂
  have hT₂ : HasSum (fun p : ℕ × ℕ ↦ ‖α p.2‖ ^ 2 * ‖tensorCoord e z p.1 p.2‖ ^ 2)
      (‖T₂ z‖ ^ 2) := by
    rw [show (fun p : ℕ × ℕ ↦ ‖α p.2‖ ^ 2 * ‖tensorCoord e z p.1 p.2‖ ^ 2) =
        (fun p : ℕ × ℕ ↦ ‖tensorCoord e (T₂ z) p.1 p.2‖ ^ 2) ∘ fun p : ℕ × ℕ ↦ (p.1, p.2 + 1) from
      funext fun p ↦ by
        simp only [Function.comp_apply, T₂, tensorCoord_mapL_id_shift_succ, norm_mul, mul_pow]]
    refine (Function.Injective.hasSum_iff (g := fun p : ℕ × ℕ ↦ (p.1, p.2 + 1))
      (fun _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).1 (Nat.succ.inj (Prod.ext_iff.mp h).2)) ?_).mpr
      (hasSum_norm_sq_tensorCoord e (T₂ z))
    rintro ⟨a, _ | b⟩ hq
    · rw [tensorCoord_mapL_id_shift_zero, norm_zero, sq_eq_zero_iff]
    · exact absurd ⟨(a, b), rfl⟩ hq
  simpa only [one_sub_mul] using (hasSum_norm_sq_tensorCoord e z).sub hT₂

private lemma tail_norm_sq_le_of_one_sub (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) (hle : ∀ k, ‖α k‖ ≤ 1)
    {N : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀_le : ∀ k ≥ N, c₀ ≤ 1 - ‖α k‖ ^ 2)
    (z : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) :
    let F := Finset.range N ×ˢ Finset.range N
    let w := ∑ p ∈ F, tensorCoord e z p.1 p.2 •
      InnerProductSpace.CompletedPiTensorHilbert.tprod ℂ ![e p.1, e p.2]
    let T₁ := InnerProductSpace.CompletedPiTensorHilbert.mapL
      ![weightedShift e α hα, ContinuousLinearMap.id ℂ H]
    let T₂ := InnerProductSpace.CompletedPiTensorHilbert.mapL
      ![ContinuousLinearMap.id ℂ H, weightedShift e α hα]
    ‖z - w‖ ^ 2 ≤ c₀⁻¹ * ((‖z‖ ^ 2 - ‖T₁ z‖ ^ 2) + (‖z‖ ^ 2 - ‖T₂ z‖ ^ 2)) := by
  intro F w T₁ T₂
  have hdiff_coord : ∀ i j,
      tensorCoord e (z - w) i j = if (i, j) ∈ F then 0 else tensorCoord e z i j := fun i j ↦ by
    have hw_coord : tensorCoord e w i j = if (i, j) ∈ F then tensorCoord e z i j else 0 := by
      dsimp [w]; rw [tensorCoord, inner_sum]; simp_rw [inner_smul_right]
      have hterm : ∀ p : ℕ × ℕ, tensorCoord e z p.1 p.2 *
            ⟪InnerProductSpace.CompletedPiTensorHilbert.tprod ℂ ![e i, e j],
              InnerProductSpace.CompletedPiTensorHilbert.tprod ℂ ![e p.1, e p.2]⟫_ℂ =
          if p = (i, j) then tensorCoord e z i j else 0 := fun p ↦ by
        have htb := tensorCoord_tprod_basis e p.1 p.2 i j; rw [tensorCoord] at htb; rw [htb]
        by_cases hp : p = (i, j)
        · subst hp; simp
        · have hne : ¬ (i = p.1 ∧ j = p.2) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
          simp [hp, hne]
      simp_rw [hterm, Finset.sum_ite_eq']
    rw [tensorCoord, inner_sub_right]
    change tensorCoord e z i j - tensorCoord e w i j = _
    rw [hw_coord]; split_ifs <;> ring
  have hsum_add := (hasSum_one_sub_norm_sq_fst e α hα z).add (hasSum_one_sub_norm_sq_snd e α hα z)
  have hterm_nn1 : ∀ k : ℕ, 0 ≤ 1 - ‖α k‖ ^ 2 := fun k ↦
    sub_nonneg.mpr ((sq_le_one_iff₀ (norm_nonneg _)).mpr (hle k))
  rw [← (hasSum_norm_sq_tensorCoord e (z - w)).tsum_eq]
  refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun U ↦ ?_
  rw [← mul_le_mul_iff_right₀ hc₀, ← mul_assoc, mul_inv_cancel₀ hc₀.ne', one_mul]
  have hsplit : ∑ p ∈ U, c₀ * ‖tensorCoord e (z - w) p.1 p.2‖ ^ 2 =
      ∑ p ∈ U \ F, c₀ * ‖tensorCoord e z p.1 p.2‖ ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := U) (s₂ := F))]
    have hzero : ∑ p ∈ U ∩ F, c₀ * ‖tensorCoord e (z - w) p.1 p.2‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hpF := (Finset.mem_inter.mp hp).2
        rw [hdiff_coord p.1 p.2, ite_eq_left_iff.mpr (fun h ↦ absurd hpF h),
          norm_zero, zero_pow two_ne_zero, mul_zero]
    rw [Finset.sdiff_inter_self_left, hzero, add_zero]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [hdiff_coord p.1 p.2, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hp).2]
  have hpoint : ∀ p ∈ U \ F, c₀ * ‖tensorCoord e z p.1 p.2‖ ^ 2 ≤
      (1 - ‖α p.1‖ ^ 2) * ‖tensorCoord e z p.1 p.2‖ ^ 2 +
        (1 - ‖α p.2‖ ^ 2) * ‖tensorCoord e z p.1 p.2‖ ^ 2 := fun p hp ↦ by
    have hge : N ≤ p.1 ∨ N ≤ p.2 := by
      by_contra hnot; push Not at hnot
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hnot.1, Finset.mem_range.mpr hnot.2⟩)
    have hc_le : c₀ ≤ (1 - ‖α p.1‖ ^ 2) + (1 - ‖α p.2‖ ^ 2) := by
      rcases hge with h1 | h2 <;> linarith [hc₀_le _ ‹_›, hterm_nn1 p.1, hterm_nn1 p.2]
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
  calc c₀ * ∑ p ∈ U, ‖tensorCoord e (z - w) p.1 p.2‖ ^ 2
      = ∑ p ∈ U, c₀ * ‖tensorCoord e (z - w) p.1 p.2‖ ^ 2 := Finset.mul_sum _ _ _
    _ = ∑ p ∈ U \ F, c₀ * ‖tensorCoord e z p.1 p.2‖ ^ 2 := hsplit
    _ ≤ ∑ p ∈ U \ F, ((1 - ‖α p.1‖ ^ 2) * ‖tensorCoord e z p.1 p.2‖ ^ 2 +
          (1 - ‖α p.2‖ ^ 2) * ‖tensorCoord e z p.1 p.2‖ ^ 2) := Finset.sum_le_sum hpoint
    _ ≤ (‖z‖ ^ 2 - ‖T₁ z‖ ^ 2) + (‖z‖ ^ 2 - ‖T₂ z‖ ^ 2) := by
        rw [← hsum_add.tsum_eq]
        exact hsum_add.summable.sum_le_tsum (U \ F) fun p _ ↦ add_nonneg
          (mul_nonneg (hterm_nn1 p.1) (sq_nonneg _)) (mul_nonneg (hterm_nn1 p.2) (sq_nonneg _))

private lemma opNorm_symAvgOp_shift_id_lt_one_of_norm_le_one (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Tendsto α atTop (𝓝 μ)) (hμ : ‖μ‖ < 1) (hle : ∀ k, ‖α k‖ ≤ 1) :
    ‖InnerProductSpace.symAvgOp ![weightedShift e α hα, ContinuousLinearMap.id ℂ H]‖ < 1 := by
  let S := weightedShift e α hα
  let T := InnerProductSpace.symAvgOp ![S, ContinuousLinearMap.id ℂ H]
  let T₁ := InnerProductSpace.CompletedPiTensorHilbert.mapL ![S, ContinuousLinearMap.id ℂ H]
  let T₂ := InnerProductSpace.CompletedPiTensorHilbert.mapL ![ContinuousLinearMap.id ℂ H, S]
  have hS_le : ‖S‖ ≤ 1 := by
    rw [show S = weightedShift e α hα from rfl, norm_weightedShift]
    exact Real.iSup_le hle zero_le_one
  have hT₁_le : ‖T₁‖ ≤ 1 :=
    (InnerProductSpace.CompletedPiTensorHilbert.norm_mapL_le _).trans <| by
      rw [Fin.prod_univ_two]
      exact (mul_le_mul_of_nonneg_right hS_le (norm_nonneg _)).trans
        (by simpa using ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H))
  have hT₂_le : ‖T₂‖ ≤ 1 :=
    (InnerProductSpace.CompletedPiTensorHilbert.norm_mapL_le _).trans <| by
      rw [Fin.prod_univ_two]
      exact (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans
        (by simpa using hS_le)
  have hT_eq : T = (2⁻¹ : ℂ) • (T₁ + T₂) := symAvgOp_fin2_eq e α hα
  have hnorm_sq_le : ∀ (L : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H) →L[ℂ]
      InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) (u : _),
      ‖L‖ ≤ 1 → ‖u‖ = 1 → ‖L u‖ ^ 2 ≤ 1 := fun L u hL hu ↦ by
    simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr
      ((ContinuousLinearMap.le_opNorm L u).trans (by rw [hu, mul_one]; exact hL))
  by_contra hnot_lt; have h1_le : 1 ≤ ‖T‖ := not_lt.mp hnot_lt
  have hex : ∀ m : ℕ, ∃ z : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H),
      ‖z‖ = 1 ∧ 1 - (m + 1 : ℝ)⁻¹ < ‖T z‖ := fun m ↦ by
    have hlt : 1 - (m + 1 : ℝ)⁻¹ < ‖T‖ := by linarith [show (0 : ℝ) < (m + 1 : ℝ)⁻¹ by positivity]
    have hex' : ∃ x, (1 - (m + 1 : ℝ)⁻¹) * ‖x‖ < ‖T x‖ := by
      by_contra hall; push Not at hall
      have hle_op := ContinuousLinearMap.opNorm_le_bound T (le_max_left 0 (1 - (m + 1 : ℝ)⁻¹))
        fun x ↦ (hall x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      rcases le_max_iff.mp hle_op with h0 | h1 <;> linarith
    obtain ⟨x, hx⟩ := hex'
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ by subst hx0; simp at hx
    refine ⟨Complex.ofReal ‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le),
        inv_mul_cancel₀ hnx_pos.ne']
    · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le),
        mul_comm, ← div_eq_mul_inv, lt_div_iff₀ hnx_pos]; exact hx
  choose z hz_norm hz_gt using hex
  have hT_le : ‖T‖ ≤ 1 := by
    rw [hT_eq, norm_smul, norm_inv, Complex.norm_ofNat]; nlinarith [norm_add_le T₁ T₂]
  have hTz_tend : Tendsto (fun m : ℕ ↦ ‖T (z m)‖) atTop (𝓝 1) := by
    have hlow : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (m + 1 : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (Filter.Eventually.of_forall fun m ↦ (hz_gt m).le) (Filter.Eventually.of_forall fun m ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm T (z m)).trans (by rw [hz_norm m, mul_one]; exact hT_le)
  let δ : ℝ := (‖μ‖ + 1) / 2
  have hμ_lt : ‖μ‖ < δ := by dsimp [δ]; linarith
  have hδ_nn : 0 ≤ δ := le_trans (norm_nonneg _) hμ_lt.le
  let c₀ : ℝ := 1 - δ ^ 2
  have hc₀ : 0 < c₀ := by dsimp [c₀, δ]; nlinarith [norm_nonneg μ]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.norm.eventually (Iio_mem_nhds hμ_lt))
  have hc₀_le : ∀ k ≥ N, c₀ ≤ 1 - ‖α k‖ ^ 2 := fun k hk ↦ by
    have hsq : ‖α k‖ ^ 2 ≤ δ ^ 2 := (sq_le_sq₀ (norm_nonneg _) hδ_nn).mpr (hN k hk).le
    dsimp [c₀]; linarith
  let F : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
  let w : ℕ → InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H) := fun m ↦
    ∑ p ∈ F, tensorCoord e (z m) p.1 p.2 •
      InnerProductSpace.CompletedPiTensorHilbert.tprod ℂ ![e p.1, e p.2]
  have hzw_tend : Tendsto (fun m : ℕ ↦ z m - w m) atTop (𝓝 0) := by
    have hsq_bound : ∀ m : ℕ, ‖z m - w m‖ ^ 2 ≤ c₀⁻¹ * (4 * (1 - ‖T (z m)‖ ^ 2)) := fun m ↦ by
      have htail := tail_norm_sq_le_of_one_sub e hα hle hc₀ hc₀_le (z m)
      have hpar := parallelogram_law_with_norm ℂ (T₁ (z m)) (T₂ (z m))
      have hT_sq : ‖T₁ (z m) + T₂ (z m)‖ ^ 2 = 4 * ‖T (z m)‖ ^ 2 := by
        have hTm : T (z m) = (2⁻¹ : ℂ) • (T₁ (z m) + T₂ (z m)) := by
          rw [hT_eq, smul_apply, add_apply]
        rw [hTm, norm_smul, norm_inv, Complex.norm_ofNat, mul_pow]; ring
      have h12 : (‖z m‖ ^ 2 - ‖T₁ (z m)‖ ^ 2) + (‖z m‖ ^ 2 - ‖T₂ (z m)‖ ^ 2) ≤
          4 * (1 - ‖T (z m)‖ ^ 2) := by
        rw [hz_norm m, one_pow]
        linarith [hnorm_sq_le T₁ (z m) hT₁_le (hz_norm m),
          hnorm_sq_le T₂ (z m) hT₂_le (hz_norm m), sq_nonneg ‖T₁ (z m) - T₂ (z m)‖]
      exact htail.trans (mul_le_mul_of_nonneg_left h12 (inv_nonneg.mpr hc₀.le))
    have hrhs : Tendsto (fun m : ℕ ↦ c₀⁻¹ * (4 * (1 - ‖T (z m)‖ ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c₀⁻¹)).mul ((tendsto_const_nhds (x := (4 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hTz_tend.pow 2)))
    have hsq_tend : Tendsto (fun m : ℕ ↦ ‖z m - w m‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hsq_bound)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using hsq_tend.sqrt)
  let v : ℕ → (Fin N × Fin N → ℂ) := fun m p ↦ tensorCoord e (z m) p.1.1 p.2.1
  have hv_mem : ∀ m : ℕ, v m ∈ Metric.closedBall (0 : Fin N × Fin N → ℂ) 1 := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro p; refine (norm_inner_le_norm _ _).trans ?_
    rw [InnerProductSpace.CompletedPiTensorHilbert.norm_tprod, Fin.prod_univ_two, hz_norm m]
    simp [e.orthonormal.norm_eq_one]
  obtain ⟨v₀, _, subseq, hsub_mono, hsub_tend⟩ :=
    (isCompact_closedBall (0 : Fin N × Fin N → ℂ) 1).tendsto_subseq hv_mem
  let w₀ : InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H) :=
    ∑ p : Fin N × Fin N, v₀ p •
      InnerProductSpace.CompletedPiTensorHilbert.tprod ℂ ![e p.1.1, e p.2.1]
  have hw_eq : ∀ m : ℕ, w m = ∑ p : Fin N × Fin N, v m p •
      InnerProductSpace.CompletedPiTensorHilbert.tprod ℂ ![e p.1.1, e p.2.1] := fun m ↦ by
    dsimp [w, F, v]; rw [Finset.sum_product, Fintype.sum_prod_type]
    simp_rw [← Fin.sum_univ_eq_sum_range]
  have hw_tend : Tendsto (fun m : ℕ ↦ w (subseq m)) atTop (𝓝 w₀) := by
    simp_rw [hw_eq]
    exact tendsto_finsetSum Finset.univ fun p _ ↦
      ((continuous_apply p).tendsto v₀ |>.comp hsub_tend).smul tendsto_const_nhds
  have hz_tend : Tendsto (fun m : ℕ ↦ z (subseq m)) atTop (𝓝 w₀) := by
    rw [show (fun m : ℕ ↦ z (subseq m)) = fun m ↦ w (subseq m) + (z (subseq m) - w (subseq m))
      from funext fun m ↦ by abel]
    simpa using hw_tend.add (hzw_tend.comp hsub_mono.tendsto_atTop)
  have hw₀_norm : ‖w₀‖ = 1 := tendsto_nhds_unique hz_tend.norm (by simp [hz_norm])
  have hTw₀_norm : ‖T w₀‖ = 1 := tendsto_nhds_unique
    ((T.continuous.tendsto w₀ |>.comp hz_tend).norm) (hTz_tend.comp hsub_mono.tendsto_atTop)
  have hpar0 := parallelogram_law_with_norm ℂ (T₁ w₀) (T₂ w₀)
  have hTw₀_sq : ‖T₁ w₀ + T₂ w₀‖ ^ 2 = 4 := by
    have h4 : ‖T w₀‖ ^ 2 = 1 := by rw [hTw₀_norm, one_pow]
    rw [show T w₀ = (2⁻¹ : ℂ) • (T₁ w₀ + T₂ w₀) from by rw [hT_eq, smul_apply, add_apply],
      norm_smul, norm_inv, Complex.norm_ofNat, mul_pow] at h4
    linarith
  have hT₁w₀ := hnorm_sq_le T₁ w₀ hT₁_le hw₀_norm
  have hT₂w₀ := hnorm_sq_le T₂ w₀ hT₂_le hw₀_norm
  have hT₁_eq : ‖T₁ w₀‖ ^ 2 = 1 := by linarith [sq_nonneg ‖T₁ w₀ - T₂ w₀‖]
  have hdiff_eq : T₁ w₀ = T₂ w₀ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith [sq_nonneg ‖T₁ w₀ - T₂ w₀‖])))
  have hsum_zero := hasSum_one_sub_norm_sq_fst e α hα w₀
  dsimp only at hsum_zero; rw [hw₀_norm, one_pow, hT₁_eq, sub_self] at hsum_zero
  have hcoord_lt : ∀ i j : ℕ, ‖α i‖ < 1 → tensorCoord e w₀ i j = 0 := fun i j hlt ↦ by
    have hle0 : (1 - ‖α i‖ ^ 2) * ‖tensorCoord e w₀ i j‖ ^ 2 ≤ 0 := by
      simpa [hsum_zero.tsum_eq] using hsum_zero.summable.sum_le_tsum {(i, j)} fun p _ ↦
        mul_nonneg (sub_nonneg.mpr ((sq_le_one_iff₀ (norm_nonneg _)).mpr (hle p.1))) (sq_nonneg _)
    have hpos_coeff : 0 < 1 - ‖α i‖ ^ 2 := by nlinarith [norm_nonneg (α i)]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖tensorCoord e w₀ i j‖]))
  have hall_zero : ∀ j i : ℕ, tensorCoord e w₀ i j = 0 := by
    have hne : ∀ i : ℕ, ¬ ‖α i‖ < 1 → α i ≠ 0 := fun i hlt h0 ↦
      hlt (by rw [h0, norm_zero]; exact zero_lt_one)
    intro j; induction j with
    | zero =>
      intro i; by_cases hlt : ‖α i‖ < 1
      · exact hcoord_lt i 0 hlt
      · have hEq := congrArg (fun z ↦ tensorCoord e z (i + 1) 0) hdiff_eq
        rw [tensorCoord_mapL_shift_id_succ, tensorCoord_mapL_id_shift_zero] at hEq
        exact (mul_eq_zero.mp hEq).resolve_left (hne i hlt)
    | succ j ih =>
      intro i; by_cases hlt : ‖α i‖ < 1
      · exact hcoord_lt i (j + 1) hlt
      · have hEq := congrArg (fun z ↦ tensorCoord e z (i + 1) (j + 1)) hdiff_eq
        rw [tensorCoord_mapL_shift_id_succ, tensorCoord_mapL_id_shift_succ, ih (i + 1),
          mul_zero] at hEq
        exact (mul_eq_zero.mp hEq).resolve_left (hne i hlt)
  have hnorm0 : ‖w₀‖ ^ 2 = 0 := by
    rw [← (hasSum_norm_sq_tensorCoord e w₀).tsum_eq]; simp [hall_zero]
  rw [hw₀_norm, one_pow] at hnorm0; norm_num at hnorm0

/-- Shared `CompletedPiTensorHilbert` contraction lemma: if `α` converges to `μ` and fails
`IsRegularWeight α`, then `symAvgOp ![weightedShift e α hα, id]` has strictly smaller operator
norm than `weightedShift e α hα`. -/
theorem opNorm_symAvgOp_weightedShift_id_lt_of_not_isRegularWeight (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Tendsto α atTop (𝓝 μ)) (hnot : ¬ IsRegularWeight α) :
    ‖InnerProductSpace.symAvgOp ![weightedShift e α hα, ContinuousLinearMap.id ℂ H]‖ <
      ‖weightedShift e α hα‖ := by
  have hnot_le : ¬ ∀ m : ℕ, ‖α m‖ ≤ ‖μ‖ := (isRegularWeight_iff_norm_le htend).not.mp hnot
  push Not at hnot_le; obtain ⟨m₀, hm₀⟩ := hnot_le
  let M : ℝ := ‖weightedShift e α hα‖
  have hα_le_M : ∀ k : ℕ, ‖α k‖ ≤ M := fun k ↦ by
    rw [show M = ⨆ j : ℕ, ‖α j‖ from norm_weightedShift e α hα]; exact le_ciSup hα k
  have hM_pos : 0 < M := lt_of_le_of_lt (norm_nonneg μ) (lt_of_lt_of_le hm₀ (hα_le_M m₀))
  let c : ℂ := Complex.ofReal M⁻¹
  let α' : ℕ → ℂ := c • α
  have hα' : BddAbove (Set.range fun k ↦ ‖α' k‖) := bddAbove_range_norm_smul c hα
  have htend' : Tendsto α' atTop (𝓝 (c * μ)) := tendsto_const_nhds.mul htend
  have hμ' : ‖c * μ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    exact (inv_mul_lt_one₀ hM_pos).mpr (lt_of_lt_of_le hm₀ (hα_le_M m₀))
  have hle' : ∀ k : ℕ, ‖α' k‖ ≤ 1 := fun k ↦ by
    change ‖c * α k‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    exact (inv_mul_le_one₀ hM_pos).mpr (hα_le_M k)
  have hlt1 := opNorm_symAvgOp_shift_id_lt_one_of_norm_le_one e hα' htend' hμ' hle'
  have hS' : weightedShift e α' hα' = c • weightedShift e α hα := by
    have h1 := weightedShiftPow_smul e c α hα hα' ((1 : ℕ) : ℤ)
    rw [weightedShiftPow_ofNat, weightedShiftPow_ofNat, pow_one, pow_one] at h1
    simpa [Int.natCast_nonneg] using h1
  have hmap_smul : ∀ (k : Fin 2) (A B : Fin 2 → (H →L[ℂ] H)),
      (∀ r, B r = if r = k then c • A r else A r) →
      InnerProductSpace.CompletedPiTensorHilbert.mapL B =
        c • InnerProductSpace.CompletedPiTensorHilbert.mapL A := fun k A B hB ↦ by
    refine InnerProductSpace.CompletedPiTensorHilbert.hom_ext fun x ↦ ?_
    rw [smul_apply, InnerProductSpace.CompletedPiTensorHilbert.mapL_tprod,
      InnerProductSpace.CompletedPiTensorHilbert.mapL_tprod,
      ← InnerProductSpace.CompletedPiTensorHilbert.tprod_smul_coord _ k c]
    congr 1; ext r; rw [hB r]; split_ifs with hr <;> simp [hr]
  have havg_smul : InnerProductSpace.symAvgOp
        ![weightedShift e α' hα', ContinuousLinearMap.id ℂ H] =
      c • InnerProductSpace.symAvgOp ![weightedShift e α hα, ContinuousLinearMap.id ℂ H] := by
    rw [symAvgOp_fin2_eq e α' hα', symAvgOp_fin2_eq e α hα, hS',
      hmap_smul 0 ![weightedShift e α hα, ContinuousLinearMap.id ℂ H]
        ![c • weightedShift e α hα, ContinuousLinearMap.id ℂ H] (fun r ↦ by fin_cases r <;> rfl),
      hmap_smul 1 ![ContinuousLinearMap.id ℂ H, weightedShift e α hα]
        ![ContinuousLinearMap.id ℂ H, c • weightedShift e α hα] (fun r ↦ by fin_cases r <;> rfl),
      ← smul_add, smul_comm]
  rw [havg_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)] at hlt1
  exact (inv_mul_lt_one₀ hM_pos).mp hlt1

/-- Shared subspace contraction helper on `CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)`:
for any `K` invariant under `symAvgOp ![weightedShift e α hα, id]` (e.g. `symSubspace ℂ H 2` or
`altSubspace ℂ H 2`), the restricted operator has norm strictly less than `‖weightedShift e α hα‖`
whenever `α` is convergent and not regular. -/
theorem symAvgOp_shift_id_opNorm_lt_of_invSubspace (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ} (htend : Tendsto α atTop (𝓝 μ))
    (hnot : ¬ IsRegularWeight α)
    (K : Submodule ℂ (InnerProductSpace.CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)))
    (hK : ∀ z ∈ K, InnerProductSpace.symAvgOp
      ![weightedShift e α hα, ContinuousLinearMap.id ℂ H] z ∈ K) :
    ‖((InnerProductSpace.symAvgOp
        ![weightedShift e α hα, ContinuousLinearMap.id ℂ H] ∘L K.subtypeL).codRestrict K
        fun z ↦ hK z z.2)‖ < ‖weightedShift e α hα‖ := by
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_).trans_lt
    (opNorm_symAvgOp_weightedShift_id_lt_of_not_isRegularWeight e hα htend hnot)
  exact (InnerProductSpace.symAvgOp
    ![weightedShift e α hα, ContinuousLinearMap.id ℂ H]).le_opNorm (z : _)

/-- Strict inequality `‖symTensorOp ![weightedShift e α hα, id]‖ < ‖weightedShift e α hα‖` when
`α` converges to `μ` and is not regular. -/
theorem opNorm_symTensorOp_weightedShift_id_lt_of_not_isRegularWeight (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Tendsto α atTop (𝓝 μ)) (hnot : ¬ IsRegularWeight α) :
    ‖InnerProductSpace.symTensorOp ![weightedShift e α hα, ContinuousLinearMap.id ℂ H]‖ <
      ‖weightedShift e α hα‖ := by
  rw [InnerProductSpace.symTensorOp_def]
  exact symAvgOp_shift_id_opNorm_lt_of_invSubspace e hα htend hnot
    (InnerProductSpace.symSubspace ℂ H 2) fun z hz ↦
      InnerProductSpace.symAvgOp_mem_symSubspace _ ⟨z, hz⟩

/-- If `‖symTensorOp ![weightedShift e α hα, id]‖ = ‖weightedShift e α hα‖`, then
`IsRegularWeight α`. -/
theorem isRegularWeight_of_symTensorOp_weightedShift_id_eq (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ} (htend : Tendsto α atTop (𝓝 μ))
    (heq : ‖InnerProductSpace.symTensorOp ![weightedShift e α hα, ContinuousLinearMap.id ℂ H]‖ =
      ‖weightedShift e α hα‖) : IsRegularWeight α := by
  by_contra hnot
  exact (opNorm_symTensorOp_weightedShift_id_lt_of_not_isRegularWeight e hα htend hnot).ne heq

/-- If `‖symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖` equals
`∏ r, ‖weightedShiftPow e α hα (l r)‖` for every `n ≥ 2` and `l : Fin n → ℤ`, then the convergent
weight `α` satisfies `IsRegularWeight α`. -/
theorem isRegularWeight_of_symTensorOp_eq_prod (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ} (htend : Tendsto α atTop (𝓝 μ))
    (hprod : ∀ (n : ℕ), 2 ≤ n → ∀ l : Fin n → ℤ,
      ‖InnerProductSpace.symTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ =
        ∏ r : Fin n, ‖weightedShiftPow e α hα (l r)‖) :
    IsRegularWeight α := by
  have heq := hprod 2 le_rfl ![1, 0]
  have hfam : (fun r : Fin 2 ↦ weightedShiftPow e α hα (![(1 : ℤ), 0] r)) =
      ![weightedShift e α hα, ContinuousLinearMap.id ℂ H] := by
    ext r x; fin_cases r
    · dsimp; rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, weightedShiftPow_ofNat, pow_one]
    · simp
  have : Nontrivial H := ⟨⟨e 0, 0, e.orthonormal.ne_zero 0⟩⟩
  rw [hfam, Fin.prod_univ_two] at heq
  change ‖InnerProductSpace.symTensorOp ![weightedShift e α hα, ContinuousLinearMap.id ℂ H]‖ =
    ‖weightedShift e α hα‖ * ‖ContinuousLinearMap.id ℂ H‖ at heq
  rw [ContinuousLinearMap.norm_id, mul_one] at heq
  exact isRegularWeight_of_symTensorOp_weightedShift_id_eq e hα htend heq

end ReverseDirection

end Papers.arxiv_2507_17181
