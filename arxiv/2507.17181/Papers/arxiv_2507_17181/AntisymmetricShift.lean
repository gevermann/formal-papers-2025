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
public import Papers.arxiv_2507_17181.AntisymCombinatorics

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Antisymmetric Tensor Products of Weighted Shift Operators

Formalization of Section 3.2 and Theorem 1.3 `(1) ⇔ (3)` of `arXiv:2507.17181` under standard
Lean axioms.

## Main declarations

* Antisymmetric basis tensors and orthogonality:
  `altBasisVec`, `altExtBasisVec`, `altUnitBasisVec`, `norm_altBasisVec_of_injective`,
  `inner_altBasisVec_antisymGapLayer_ne`.
* Basis action: `altTensorOp_weightedShiftPow_basis`,
  `altTensorOp_weightedShiftPow_basis_valid`.
* Forward direction `(1) ⇒ (3)`:
  `altTensorOp_unilateralShiftPow_comp_tailProj_norm_ge_one`,
  `altTensorOp_weightedShiftPow_opNorm_eq_pow`,
  `altTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight`.
* Converse `(3) ⇒ (1)` and equivalence `(1) ⇔ (3)`:
  `opNorm_altTensorOp_weightedShift_id_lt_of_not_isRegularWeight`,
  `isRegularWeight_of_altTensorOp_eq_prod`, `isRegularWeight_iff_altTensorOp_eq_prod`.

## Source correspondence

* Section 3.2: `altTensorOp_weightedShiftPow_basis`,
  `altTensorOp_weightedShiftPow_basis_valid`.
* Section 3.2: `inner_altBasisVec_antisymGapLayer_ne`.
* Section 3.2 (`\label{eqA20case}`, `\label{thm1.1}`
  `(1) ⇔ (3)`): `altTensorOp_unilateralShiftPow_comp_tailProj_norm_ge_one`,
  `altTensorOp_weightedShiftPow_opNorm_eq_pow`,
  `altTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight`,
  `opNorm_altTensorOp_weightedShift_id_lt_of_not_isRegularWeight`,
  `isRegularWeight_of_altTensorOp_eq_prod`, `isRegularWeight_iff_altTensorOp_eq_prod`.

## Formalization Notes

* In `\label{eqA20case}` (line 1105), the subscript displays `H_{d-1} \odot \cdots \odot H_{d-1}`
  in place of `H_{d-1} \wedge \cdots \wedge H_{d-1}`; formalized on the antisymmetric tensor power
  via `altTensorOp (fun r ↦ unilateralShiftPow e (l r) ∘L tailProj e d)`.
* For `(3) ⇒ (1)` (claimed at line 1101 to parallel `(2) ⇒ (1)`), `(l_1, l_2) = (1, 0)` gives the
  strict contraction `‖S_α ∧ I‖ < ‖S_α‖`
  (`opNorm_altTensorOp_weightedShift_id_lt_of_not_isRegularWeight`), whereas `S_α^K ∧ S_α^K = 0`
  for all `K` by antisymmetry.
-/

public section

open Filter InnerProductSpace
open scoped ComplexConjugate Finset InnerProduct InnerProductSpace Nat Topology

namespace Papers.arxiv_2507_17181

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Antisymmetric basis tensors and Lemma 3.2 orthogonality -/

section AltBasis

/-- Antisymmetric pure tensor `e_{i_1} ∧ ... ∧ e_{i_n}` in `AltTensorHilbert ℂ H n`. -/
noncomputable def altBasisVec (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    AltTensorHilbert ℂ H n := InnerProductSpace.altTprod ℂ fun r ↦ e (i r)

/-- Unfolding identity for `altBasisVec`. -/
theorem altBasisVec_def (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    altBasisVec e i = InnerProductSpace.altTprod ℂ fun r ↦ e (i r) := by rfl

/-- Zero-extended antisymmetric pure tensor `e_{z_1} ∧ ... ∧ e_{z_n}`. -/
noncomputable def altExtBasisVec (e : HilbertBasis ℕ ℂ H) {n : ℕ} (z : Fin n → ℤ) :
    AltTensorHilbert ℂ H n := InnerProductSpace.altTprod ℂ fun r ↦ extBasis e (z r)

/-- Unfolding identity for `altExtBasisVec`. -/
theorem altExtBasisVec_def (e : HilbertBasis ℕ ℂ H) {n : ℕ} (z : Fin n → ℤ) :
    altExtBasisVec e z = InnerProductSpace.altTprod ℂ fun r ↦ extBasis e (z r) := by rfl

/-- Normalized antisymmetric basis vector `√(n!) • (e_{i_1} ∧ ... ∧ e_{i_n})`. -/
noncomputable def altUnitBasisVec (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    AltTensorHilbert ℂ H n := ((Real.sqrt (n.factorial : ℝ) : ℂ)) • altBasisVec e i

/-- Unfolding identity for `altUnitBasisVec`. -/
theorem altUnitBasisVec_def (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    altUnitBasisVec e i = ((Real.sqrt (n.factorial : ℝ) : ℂ)) • altBasisVec e i := by rfl

theorem altExtBasisVec_ofNat (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ) :
    altExtBasisVec e (fun r ↦ (i r : ℤ)) = altBasisVec e i := by
  rw [altExtBasisVec_def, altBasisVec_def]; simp only [extBasis_ofNat]

theorem altExtBasisVec_eq_zero_of_exists_neg (e : HilbertBasis ℕ ℂ H) {n : ℕ} {z : Fin n → ℤ}
    (hz : ∃ r, z r < 0) : altExtBasisVec e z = 0 := by
  obtain ⟨r, hr⟩ := hz; exact InnerProductSpace.altTprod_coord_zero _ r (extBasis_neg e hr)

theorem altBasisVec_comp_perm (e : HilbertBasis ℕ ℂ H) {n : ℕ} (i : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    altBasisVec e (i ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • altBasisVec e i := by
  exact InnerProductSpace.altTprod_comp_perm (fun r ↦ e (i r)) σ

theorem altBasisVec_eq_zero_of_not_injective (e : HilbertBasis ℕ ℂ H) {n : ℕ} {i : Fin n → ℕ}
    (hi : ¬ Function.Injective i) : altBasisVec e i = 0 := by
  obtain ⟨a, b, hab, heq⟩ : ∃ a b : Fin n, a ≠ b ∧ i a = i b := by
    by_contra hcon; push Not at hcon; exact hi fun a b hab ↦ by_contra fun hne ↦ hcon a b hne hab
  exact InnerProductSpace.altTprod_eq_zero_of_ne _ hab (by rw [heq])

theorem norm_altBasisVec_of_injective (e : HilbertBasis ℕ ℂ H) {n : ℕ} {i : Fin n → ℕ}
    (hi : Function.Injective i) : ‖altBasisVec e i‖ = (Real.sqrt (n.factorial : ℝ))⁻¹ := by
  exact InnerProductSpace.norm_altTprod_orthonormal_injective e.orthonormal hi

theorem norm_altUnitBasisVec_of_injective (e : HilbertBasis ℕ ℂ H) {n : ℕ} {i : Fin n → ℕ}
    (hi : Function.Injective i) : ‖altUnitBasisVec e i‖ = 1 := by
  rw [altUnitBasisVec_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_altBasisVec_of_injective e hi]
  exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))

theorem inner_altBasisVec_eq_zero_of_mkSymNat_ne (e : HilbertBasis ℕ ℂ H) {n : ℕ}
    {i j : Fin n → ℕ} (hne : mkSymNat i ≠ mkSymNat j) :
    ⟪altBasisVec e i, altBasisVec e j⟫_ℂ = 0 := by
  classical
  rw [altBasisVec_def, altBasisVec_def, inner_altTprod_orthonormal e.orthonormal]
  have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ r, i r = j (σ r)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun σ hσ ↦ hne <| mkSymNat_eq_iff.mpr
      ⟨σ, funext fun r ↦ (Finset.mem_filter.mp hσ).2 r⟩
  simp [hemp]

theorem inner_altBasisVec_ne_zero_of_strictMono (e : HilbertBasis ℕ ℂ H) {n : ℕ}
    {i j : Fin n → ℕ} (hi : StrictMono i) (hj : StrictMono j) (hne : i ≠ j) :
    ⟪altBasisVec e i, altBasisVec e j⟫_ℂ = 0 :=
  inner_altBasisVec_eq_zero_of_mkSymNat_ne e fun heq ↦
    hne (eq_of_mkSymNat_eq_of_strictMono hi hj heq)

theorem inner_altBasisVec_antisymStrictLayer (e : HilbertBasis ℕ ℂ H) {n d k : ℕ}
    {i j : Fin n → ℕ} (hi : i ∈ antisymStrictLayer n d k) (hj : j ∈ antisymStrictLayer n d k)
    (hne : i ≠ j) : ⟪altBasisVec e i, altBasisVec e j⟫_ℂ = 0 :=
  inner_altBasisVec_ne_zero_of_strictMono e (mem_antisymStrictLayer_iff.mp hi).2.1
    (mem_antisymStrictLayer_iff.mp hj).2.1 hne

/-- Antisymmetric basis vectors indexed by `j' ∈ antisymGapLayer n d l r₁` and
`j ∈ antisymNbhdLayer n d l r₂ \ antisymGapLayer n d l r₂` are orthogonal (without assuming
`r₁ = r₂`). -/
theorem inner_altBasisVec_antisymGapLayer_ne (e : HilbertBasis ℕ ℂ H) {n d r₁ r₂ : ℕ}
    {l : Fin n → ℤ} {j' j : Fin n → ℕ} (hj' : j' ∈ antisymGapLayer n d l r₁)
    (hj : j ∈ antisymNbhdLayer n d l r₂ \ antisymGapLayer n d l r₂) :
    ⟪altBasisVec e j', altBasisVec e j⟫_ℂ = 0 := by
  obtain ⟨hnbhd, hnot⟩ := Finset.mem_sdiff.mp hj
  exact inner_altBasisVec_eq_zero_of_mkSymNat_ne e
    (mkSymNat_ne_of_mem_antisymGapLayer_of_not_mem hj' hnbhd hnot)

theorem altBasisVec_eq_of_mem_antisymPermFixing (e : HilbertBasis ℕ ℂ H) {n d k : ℕ}
    {l : Fin n → ℤ} {i j : Fin n → ℕ} (hi : i ∈ antisymStrictLayer n d k)
    (hj : j ∈ antisymGapLayer n d l ((k : ℤ) + shiftSum l).toNat)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ antisymPermFixing l j i) :
    altBasisVec e (fun a ↦ ((i a : ℤ) + l (π a)).toNat) = altBasisVec e j := by
  obtain ⟨_, himono, hid⟩ := mem_antisymStrictLayer_iff.mp hi
  rw [((mem_antisymPermFixing_iff_eq_of_mem_antisymGapLayer himono hid hj).mp hπ).2]

theorem orthonormal_altUnitBasisVec_of_strictMono (e : HilbertBasis ℕ ℂ H) {n : ℕ}
    {S : Finset (Fin n → ℕ)} (hS : ∀ i ∈ S, StrictMono i) :
    Orthonormal ℂ (fun i : S ↦ altUnitBasisVec e i.1) := by
  rw [orthonormal_iff_ite]; intro i j
  by_cases hij : i = j
  · subst hij
    rw [inner_self_eq_norm_sq_to_K, norm_altUnitBasisVec_of_injective e (hS i.1 i.2).injective]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, altUnitBasisVec_def, altUnitBasisVec_def,
      inner_smul_left, inner_smul_right, inner_altBasisVec_ne_zero_of_strictMono e
        (hS i.1 i.2) (hS j.1 j.2) (fun h ↦ hij (Subtype.ext h)), mul_zero, mul_zero]

private lemma altTprod_smul_family {n : ℕ} (c : Fin n → ℂ) (x : Fin n → H) :
    InnerProductSpace.altTprod ℂ (fun r ↦ c r • x r) =
      (∏ r : Fin n, c r) • InnerProductSpace.altTprod ℂ x := by
  classical
  have h : ∀ s : Finset (Fin n),
      InnerProductSpace.altTprod ℂ (fun r ↦ (if r ∈ s then c r else 1) • x r) =
        (∏ r ∈ s, c r) • InnerProductSpace.altTprod ℂ x := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have hupd : (fun r ↦ (if r ∈ insert a s then c r else 1) • x r) =
            Function.update (fun r ↦ (if r ∈ s then c r else 1) • x r) a (c a • x a) := by
          ext r; by_cases hr : r = a <;> simp [hr, ha]
        have hupd1 : (fun r ↦ (if r ∈ s then c r else 1) • x r) =
            Function.update (fun r ↦ (if r ∈ s then c r else 1) • x r) a (x a) := by
          ext r; by_cases hr : r = a <;> simp [hr, ha]
        rw [hupd, InnerProductSpace.altTprod_update_smul, ← hupd1, ih, Finset.prod_insert ha,
          smul_smul]
  simpa using h Finset.univ

private lemma finTwo_upd0 {α : Type*} (a a' b : α) :
    Function.update (![a, b]) 0 a' = ![a', b] := by ext r; fin_cases r <;> rfl

private lemma finTwo_upd1 {α : Type*} (a b b' : α) :
    Function.update (![a, b]) 1 b' = ![a, b'] := by ext r; fin_cases r <;> rfl

private lemma tprod_finTwo_smul_left (c : ℂ) (u v : H) :
    CompletedPiTensorHilbert.tprod ℂ ![c • u, v] =
      c • CompletedPiTensorHilbert.tprod ℂ ![u, v] := by
  rw [← finTwo_upd0 u (c • u) v, CompletedPiTensorHilbert.tprod_update_smul, finTwo_upd0]

private lemma tprod_finTwo_smul_right (c : ℂ) (u v : H) :
    CompletedPiTensorHilbert.tprod ℂ ![u, c • v] =
      c • CompletedPiTensorHilbert.tprod ℂ ![u, v] := by
  rw [← finTwo_upd1 u v (c • v), CompletedPiTensorHilbert.tprod_update_smul, finTwo_upd1]

private lemma tprod_finTwo_add_left (u₁ u₂ v : H) :
    CompletedPiTensorHilbert.tprod ℂ ![u₁ + u₂, v] =
      CompletedPiTensorHilbert.tprod ℂ ![u₁, v] + CompletedPiTensorHilbert.tprod ℂ ![u₂, v] := by
  rw [← finTwo_upd0 u₁ (u₁ + u₂) v, CompletedPiTensorHilbert.tprod_update_add, finTwo_upd0,
    finTwo_upd0]

private lemma tprod_finTwo_add_right (u v₁ v₂ : H) :
    CompletedPiTensorHilbert.tprod ℂ ![u, v₁ + v₂] =
      CompletedPiTensorHilbert.tprod ℂ ![u, v₁] + CompletedPiTensorHilbert.tprod ℂ ![u, v₂] := by
  rw [← finTwo_upd1 u v₁ (v₁ + v₂), CompletedPiTensorHilbert.tprod_update_add, finTwo_upd1,
    finTwo_upd1]

private lemma tprod_finTwo_mem_span_of_mem_span {S₁ S₂ : Finset H} {u v : H}
    (hu : u ∈ Submodule.span ℂ (S₁ : Set H)) (hv : v ∈ Submodule.span ℂ (S₂ : Set H)) :
    CompletedPiTensorHilbert.tprod ℂ ![u, v] ∈
      Submodule.span ℂ ((fun p : H × H ↦ CompletedPiTensorHilbert.tprod ℂ ![p.1, p.2]) ''
        ((S₁ : Set H) ×ˢ (S₂ : Set H))) := by
  let B : Set (CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) :=
    (fun p : H × H ↦ CompletedPiTensorHilbert.tprod ℂ ![p.1, p.2]) ''
      ((S₁ : Set H) ×ˢ (S₂ : Set H))
  have hu_step : ∀ y ∈ S₂, CompletedPiTensorHilbert.tprod ℂ ![u, y] ∈ Submodule.span ℂ B :=
    fun y hy ↦ Submodule.span_induction
      (fun x hx ↦ Submodule.subset_span ⟨(x, y), Set.mk_mem_prod hx hy, rfl⟩)
      (by rw [CompletedPiTensorHilbert.tprod_coord_zero _ 0 rfl]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [tprod_finTwo_add_left]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ by rw [tprod_finTwo_smul_left]; exact Submodule.smul_mem _ c ha) hu
  exact Submodule.span_induction (fun y hy ↦ hu_step y hy)
    (by rw [CompletedPiTensorHilbert.tprod_coord_zero _ 1 rfl]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [tprod_finTwo_add_right]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [tprod_finTwo_smul_right]; exact Submodule.smul_mem _ c ha) hv

private lemma mapL_finTwo_mem_span_image {Q : H →L[ℂ] H} {B_H : Finset H}
    (hQ : ∀ u : H, Q u ∈ Submodule.span ℂ (B_H : Set H))
    (z : CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) :
    CompletedPiTensorHilbert.mapL ![Q, Q] z ∈
      Submodule.span ℂ ((fun p : H × H ↦ CompletedPiTensorHilbert.tprod ℂ ![p.1, p.2]) ''
        ((B_H : Set H) ×ˢ (B_H : Set H))) := by
  let V : Submodule ℂ (CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) :=
    Submodule.span ℂ ((fun p : H × H ↦ CompletedPiTensorHilbert.tprod ℂ ![p.1, p.2]) ''
      ((B_H : Set H) ×ˢ (B_H : Set H)))
  have : Module.Finite ℂ V := FiniteDimensional.span_of_finite ℂ
    (((Finset.finite_toSet B_H).prod (Finset.finite_toSet B_H)).image _)
  have hsub : CompletedPiTensorHilbert.mapL ![Q, Q] ''
      (Submodule.span ℂ
        (Set.range (CompletedPiTensorHilbert.tprod ℂ (H := fun _ : Fin 2 ↦ H))) :
        Set (CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H))) ⊆ (V : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.span_induction (fun _ ⟨y, hy⟩ ↦ ?_) (by rw [map_zero]; exact V.zero_mem)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact V.add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact V.smul_mem c ha) hw
    subst hy; rw [CompletedPiTensorHilbert.mapL_tprod]
    have hfun : (fun r : Fin 2 ↦ (![Q, Q] r) (y r)) = ![Q (y 0), Q (y 1)] := by
      ext r; fin_cases r <;> rfl
    rw [hfun]; exact tprod_finTwo_mem_span_of_mem_span (hQ (y 0)) (hQ (y 1))
  exact closure_minimal hsub (Submodule.isClosed_of_finiteDimensional V)
    (image_closure_subset_closure_image (CompletedPiTensorHilbert.mapL ![Q, Q]).continuous
      ⟨z, CompletedPiTensorHilbert.dense_span_tprod z, rfl⟩)

end AltBasis

/-! ### Basis action of antisymmetric weighted-shift products (Lemma 3.1) -/

section BasisAction

variable [CompleteSpace H]

/-- Action of `altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))` on `altBasisVec e i`. -/
theorem altTensorOp_weightedShiftPow_basis (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ) :
    InnerProductSpace.altTensorOp (fun r ↦ weightedShiftPow e α hα (l r)) (altBasisVec e i) =
      ((n.factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n),
        (∏ r : Fin n, shiftBeta α (i r) (l (π r))) •
          altExtBasisVec e (fun r ↦ (i r : ℤ) + l (π r)) := by
  rw [altBasisVec_def, InnerProductSpace.altTensorOp_altTprod]; congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp_rw [weightedShiftPow_basis]; rw [altTprod_smul_family, altExtBasisVec_def]

/-- Restriction of the basis action of `altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))` to
`validAntisymPerms l i`. -/
theorem altTensorOp_weightedShiftPow_basis_valid (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {n : ℕ} (l : Fin n → ℤ) (i : Fin n → ℕ) :
    InnerProductSpace.altTensorOp (fun r ↦ weightedShiftPow e α hα (l r)) (altBasisVec e i) =
      ((n.factorial : ℂ)⁻¹) • ∑ π ∈ validAntisymPerms l i,
        (∏ r : Fin n, shiftBeta α (i r) (l (π r))) •
          altBasisVec e (fun r ↦ ((i r : ℤ) + l (π r)).toNat) := by
  rw [altTensorOp_weightedShiftPow_basis]; congr 1
  have hcongr : ∑ π ∈ validAntisymPerms l i,
      (∏ r : Fin n, shiftBeta α (i r) (l (π r))) •
        altBasisVec e (fun r ↦ ((i r : ℤ) + l (π r)).toNat) =
      ∑ π ∈ validAntisymPerms l i,
        (∏ r : Fin n, shiftBeta α (i r) (l (π r))) •
          altExtBasisVec e (fun r ↦ (i r : ℤ) + l (π r)) :=
    Finset.sum_congr rfl fun π hπ ↦ by
      have hnn := (mem_validAntisymPerms_iff.mp hπ).1
      have hcast : (fun a ↦ (i a : ℤ) + l (π a)) =
          fun a ↦ (((i a : ℤ) + l (π a)).toNat : ℤ) :=
        funext fun a ↦ (Int.toNat_of_nonneg (hnn a)).symm
      rw [hcast, altExtBasisVec_ofNat]
  rw [hcongr]; symm
  refine Finset.sum_subset (Finset.subset_univ (validAntisymPerms l i)) fun π _ hnot ↦ ?_
  by_cases hnn : ∀ a, 0 ≤ (i a : ℤ) + l (π a)
  · have hinj : ¬ Function.Injective (fun a ↦ ((i a : ℤ) + l (π a)).toNat) := fun h ↦
      hnot (mem_validAntisymPerms_iff.mpr ⟨hnn, h⟩)
    have hcast : (fun a ↦ (i a : ℤ) + l (π a)) =
        fun a ↦ (((i a : ℤ) + l (π a)).toNat : ℤ) :=
      funext fun a ↦ (Int.toNat_of_nonneg (hnn a)).symm
    rw [hcast, altExtBasisVec_ofNat, altBasisVec_eq_zero_of_not_injective e hinj, smul_zero]
  · push Not at hnn
    rw [altExtBasisVec_eq_zero_of_exists_neg e (z := fun r ↦ (i r : ℤ) + l (π r)) hnn, smul_zero]

end BasisAction

/-! ### Direction `(1) ⇒ (3)` of Theorem 1.1 -/

section ForwardDirection

variable [CompleteSpace H]

/-- Multilinear scalar extraction for `InnerProductSpace.altTensorOp`. -/
theorem altTensorOp_smul_family {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] {n : ℕ} (c : Fin n → ℂ)
    (A : Fin n → (K →L[ℂ] L)) :
    InnerProductSpace.altTensorOp (fun r ↦ c r • A r) =
      (∏ r : Fin n, c r) • InnerProductSpace.altTensorOp A := by
  refine InnerProductSpace.alt_hom_ext fun x ↦ ?_
  rw [InnerProductSpace.altTensorOp_altTprod, smul_apply, InnerProductSpace.altTensorOp_altTprod,
    smul_smul, mul_comm, ← smul_smul]
  refine congrArg (fun u : AltTensorHilbert ℂ L n ↦ ((n.factorial : ℂ)⁻¹) • u) ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [smul_apply]; rw [altTprod_smul_family]
  congr 1; exact Fintype.prod_equiv π (fun r ↦ c (π r)) c fun _ ↦ rfl

private lemma norm_add_sq_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v : E} (huv : ⟪u, v⟫_ℂ = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v huv

private lemma sum_sq_norm_inner_le_sq_of_orthonormal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E} (hv : Orthonormal ℂ v) (y : E) :
    ∑ i : ι, ‖⟪v i, y⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 :=
  hv.sum_inner_products_le (s := Finset.univ) y

private lemma norm_tailProj_le_one (e : HilbertBasis ℕ ℂ H) (d : ℕ) : ‖tailProj e d‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [tailProj_def, one_mul]; exact (tailSubspace e d).norm_starProjection_apply_le v

private lemma altTensorOp_tailProj_altBasisVec (e : HilbertBasis ℕ ℂ H) {n : ℕ} (d : ℕ)
    (i : Fin n → ℕ) :
    InnerProductSpace.altTensorOp (fun _ : Fin n ↦ tailProj e d) (altBasisVec e i) =
      if ∀ r, d ≤ i r then altBasisVec e i else 0 := by
  rw [altBasisVec_def, InnerProductSpace.altTensorOp_altTprod]; simp_rw [tailProj_basis]
  split_ifs with hd
  · have hfun : ∀ π : Equiv.Perm (Fin n),
        InnerProductSpace.altTprod ℂ (fun r ↦ if d ≤ i r then e (i r) else 0) =
          InnerProductSpace.altTprod ℂ (fun r ↦ e (i r)) := fun _ ↦ by
      congr 1; ext r; exact ite_eq_left_iff.mpr fun h ↦ absurd (hd r) h
    rw [Finset.sum_congr rfl fun π _ ↦ hfun π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← mul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
  · push Not at hd; obtain ⟨r₀, hr₀⟩ := hd
    rw [Finset.sum_eq_zero fun _ _ ↦ InnerProductSpace.altTprod_coord_zero _ r₀
      (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr₀)), smul_zero]

private lemma nonempty_antisymStrictLayer_of_pos {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, (antisymStrictLayer n d k).Nonempty := by
  let base : ℕ := ∑ r ∈ Finset.range (n - 1), (d + r)
  refine ⟨base + d + n, fun k hk ↦ ?_⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let i : Fin n → ℕ := fun r ↦ if r.1 + 1 < n then d + r.1 else k - base
  have hsum_init : ∑ r ∈ Finset.univ.erase last, i r = base := by
    have heq : (Finset.univ.erase last).image (fun r : Fin n ↦ r.1) = Finset.range (n - 1) := by
      ext m; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_range]
      refine ⟨fun ⟨r, hr, hrm⟩ ↦ ?_, fun hm ↦ ⟨⟨m, by omega⟩, by simp [last]; omega, rfl⟩⟩
      subst hrm; have : r.1 ≠ n - 1 := fun h ↦ hr (Fin.ext h); omega
    calc ∑ r ∈ Finset.univ.erase last, i r
        = ∑ r ∈ Finset.univ.erase last, (d + r.1) := Finset.sum_congr rfl fun r hr ↦ by
            have : r.1 ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
            exact ite_eq_left_iff.mpr fun _ ↦ by omega
      _ = ∑ m ∈ (Finset.univ.erase last).image (fun r : Fin n ↦ r.1), (d + m) :=
            (Finset.sum_image fun _ _ _ _ h ↦ Fin.ext h).symm
      _ = base := by rw [heq]
  refine ⟨i, mem_antisymStrictLayer_iff.mpr ⟨?_,
    fun _ _ hab ↦ by dsimp only [i]; split_ifs <;> omega,
    fun _ ↦ by dsimp only [i]; split_ifs <;> omega⟩⟩
  rw [← Finset.add_sum_erase Finset.univ i (Finset.mem_univ last), hsum_init,
    show i last = k - base from ite_eq_right_iff.mpr fun h ↦ by dsimp [last] at h; omega]; omega

/-- Tail lower bound for the unilateral shift: for every `n d : ℕ` and `l : Fin n → ℤ`,
`1 ≤ ‖altTensorOp (fun r ↦ unilateralShiftPow e (l r) ∘L tailProj e d)‖`. -/
theorem altTensorOp_unilateralShiftPow_comp_tailProj_norm_ge_one (e : HilbertBasis ℕ ℂ H)
    {n : ℕ} (l : Fin n → ℤ) (d : ℕ) :
    1 ≤ ‖InnerProductSpace.altTensorOp (fun r ↦ unilateralShiftPow e (l r) ∘L tailProj e d)‖ := by
  by_cases hn0 : n = 0
  · subst hn0; let u0 : AltTensorHilbert ℂ H 0 := altBasisVec e Fin.elim0
    have hu0_norm : ‖u0‖ = 1 := by
      simpa [u0] using norm_altBasisVec_of_injective e (fun a : Fin 0 ↦ Fin.elim0 a)
    have happ : InnerProductSpace.altTensorOp
        (fun r : Fin 0 ↦ unilateralShiftPow e (l r) ∘L tailProj e d) u0 = u0 := by
      simp only [u0, altBasisVec_def, InnerProductSpace.altTensorOp_altTprod, Nat.factorial_zero,
        Nat.cast_one, inv_one, one_smul, Finset.univ_unique, Finset.sum_singleton]
      congr 1; ext r; exact Fin.elim0 r
    have hle := ContinuousLinearMap.le_opNorm
      (InnerProductSpace.altTensorOp (fun r : Fin 0 ↦ unilateralShiftPow e (l r) ∘L tailProj e d))
      u0
    rwa [happ, hu0_norm, mul_one] at hle
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let T : AltTensorHilbert ℂ H n →L[ℂ] AltTensorHilbert ℂ H n :=
      InnerProductSpace.altTensorOp (fun r ↦ unilateralShiftPow e (l r) ∘L tailProj e d)
    let U : AltTensorHilbert ℂ H n →L[ℂ] AltTensorHilbert ℂ H n :=
      InnerProductSpace.altTensorOp (fun r ↦ unilateralShiftPow e (l r))
    have hT_eq : T = U ∘L InnerProductSpace.altTensorOp (fun _ : Fin n ↦ tailProj e d) :=
      InnerProductSpace.altTensorOp_comp_const _ _
    have hratio := tendsto_card_antisymGoodGap_div_antisymStrictLayer hn1 d l
      (α := fun _ : ℕ ↦ (1 : ℂ)) (by simp) (ε := 1 / 2) (by norm_num)
    obtain ⟨K₀, hK₀⟩ := nonempty_antisymStrictLayer_of_pos hn1 d
    suffices h_ev : ∀ᶠ k : ℕ in Filter.atTop,
        (#(antisymGoodGap d l (fun _ : ℕ ↦ (1 : ℂ)) ((k : ℤ) + shiftSum l) (1 / 2)) : ℝ) /
          (#(antisymStrictLayer n d k) : ℝ) ≤ ‖T‖ ^ 2 by
      have hlim := le_of_tendsto hratio h_ev; nlinarith [norm_nonneg T]
    filter_upwards [eventually_ge_atTop (max K₀ ((shiftSum l).natAbs + 1))] with k hk
    have hkK₀ : K₀ ≤ k := le_trans (le_max_left _ _) hk
    have hkS : (shiftSum l).natAbs + 1 ≤ k := le_trans (le_max_right _ _) hk
    let W := antisymStrictLayer n d k
    let G := antisymGoodGap d l (fun _ : ℕ ↦ (1 : ℂ)) ((k : ℤ) + shiftSum l) (1 / 2)
    have hW_pos : (0 : ℝ) < (#W : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hK₀ k hkK₀))
    let w : AltTensorHilbert ℂ H n :=
      (((Real.sqrt (#W : ℝ))⁻¹ : ℝ) : ℂ) • ∑ i ∈ W, altUnitBasisVec e i
    have hw_orth : Orthonormal ℂ (fun i : W ↦ altUnitBasisVec e i.1) :=
      orthonormal_altUnitBasisVec_of_strictMono e
        fun i hi ↦ (mem_antisymStrictLayer_iff.mp hi).2.1
    have hsum_norm_sq : ‖∑ i ∈ W, altUnitBasisVec e i‖ ^ 2 = (#W : ℝ) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
      refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [(orthonormal_iff_ite.mp hw_orth ⟨i, hi⟩ ⟨i, hi⟩).trans
          (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)]; simp
      · intro j hj hji
        exact (orthonormal_iff_ite.mp hw_orth ⟨i, hi⟩ ⟨j, hj⟩).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h).symm hji)
      · intro hni; exact absurd hi hni
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]; rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine (sq_eq_sq₀ (by positivity) zero_le_one).mp ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt hW_pos.le, hsum_norm_sq, inv_mul_cancel₀ hW_pos.ne',
        one_pow]
    have hproj_w : InnerProductSpace.altTensorOp (fun _ : Fin n ↦ tailProj e d) w = w := by
      dsimp only [w]; rw [map_smul, map_sum]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [altUnitBasisVec_def, map_smul, altTensorOp_tailProj_altBasisVec e d i,
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_antisymStrictLayer_iff.mp hi).2.2 h]
    have hTw : T w = U w := by rw [hT_eq, ContinuousLinearMap.comp_apply, hproj_w]
    have hG_orth : Orthonormal ℂ (fun j : G ↦ altUnitBasisVec e j.1) :=
      orthonormal_altUnitBasisVec_of_strictMono e fun j hj ↦
        (mem_antisymStrictLayer_iff.mp (antisymGapLayer_subset_antisymStrictLayer n d l _
          (mem_antisymGapFiber_iff.mp
            (antisymGoodGap_subset_antisymGapFiber d l _ _ _ hj)).2.1)).2.1
    have hbessel : ∑ j ∈ G, ‖⟪altUnitBasisVec e j, U w⟫_ℂ‖ ^ 2 ≤ ‖U w‖ ^ 2 :=
      (Finset.sum_attach G fun j ↦ ‖⟪altUnitBasisVec e j, U w⟫_ℂ‖ ^ 2).symm.trans_le
        (sum_sq_norm_inner_le_sq_of_orthonormal hG_orth (U w))
    have hterm : ∀ j ∈ G, (Real.sqrt (#W : ℝ))⁻¹ ≤ ‖⟪altUnitBasisVec e j, U w⟫_ℂ‖ := by
      intro j hj
      have hj_fiber := mem_antisymGapFiber_iff.mp
        (antisymGoodGap_subset_antisymGapFiber d l _ _ _ hj)
      have hj_gap : j ∈ antisymGapLayer n d l ((k : ℤ) + shiftSum l).toNat := hj_fiber.2.1
      have hinner_single : ∀ i ∈ W,
          ⟪altUnitBasisVec e j, U (altUnitBasisVec e i)⟫_ℂ =
            (((#(antisymPermFixing l j i) : ℝ) / (n.factorial : ℝ)) : ℂ) := by
        intro i hi; dsimp only [U]
        rw [altUnitBasisVec_def, altUnitBasisVec_def, map_smul, inner_smul_left,
          inner_smul_right]
        simp_rw [unilateralShiftPow_def]
        rw [altTensorOp_weightedShiftPow_basis_valid, inner_smul_right,
          sum_validAntisymPerms hi, inner_add_right]
        have hbad_zero :
            ⟪altBasisVec e j, ∑ π ∈ validAntisymBadPerms d l i,
              (∏ r : Fin n, shiftBeta (fun _ : ℕ ↦ (1 : ℂ)) (i r) (l (π r))) •
                altBasisVec e (fun r ↦ ((i r : ℤ) + l (π r)).toNat)⟫_ℂ = 0 := by
          rw [inner_sum]; refine Finset.sum_eq_zero fun π hπ ↦ ?_
          rw [inner_smul_right, inner_altBasisVec_antisymGapLayer_ne e hj_gap
            (shifted_mem_antisymNbhdLayer_sdiff_gapLayer_of_mem_validAntisymBadPerms hi hπ),
            mul_zero]
        rw [hbad_zero, zero_add, inner_sum]
        have horth_j : ∀ {j' : Fin n → ℕ},
            j' ∈ antisymGapLayer n d l ((k : ℤ) + shiftSum l).toNat → j' ≠ j →
            ⟪altBasisVec e j, ∑ π ∈ antisymPermFixing l j' i,
              (∏ r : Fin n, shiftBeta (fun _ : ℕ ↦ (1 : ℂ)) (i r) (l (π r))) •
                altBasisVec e (fun r ↦ ((i r : ℤ) + l (π r)).toNat)⟫_ℂ = 0 := by
          intro j' hj'_gap hne; rw [inner_sum]; refine Finset.sum_eq_zero fun π hπ ↦ ?_
          rw [inner_smul_right, altBasisVec_eq_of_mem_antisymPermFixing e hi hj'_gap hπ,
            inner_altBasisVec_ne_zero_of_strictMono e
              (mem_antisymStrictLayer_iff.mp
                (antisymGapLayer_subset_antisymStrictLayer n d l _ hj_gap)).2.1
              (mem_antisymStrictLayer_iff.mp
                (antisymGapLayer_subset_antisymStrictLayer n d l _ hj'_gap)).2.1 hne.symm,
            mul_zero]
        have hfib_sum :
            ∑ t ∈ Finset.Icc 1 (shiftOrbitCard l),
              ⟪altBasisVec e j, ∑ j' ∈ antisymGapFiber d l ((k : ℤ) + shiftSum l) t,
                ∑ π ∈ antisymPermFixing l j' i,
                  (∏ r : Fin n, shiftBeta (fun _ : ℕ ↦ (1 : ℂ)) (i r) (l (π r))) •
                    altBasisVec e (fun r ↦ ((i r : ℤ) + l (π r)).toNat)⟫_ℂ =
            ∑ π ∈ antisymPermFixing l j i,
              (∏ r : Fin n, shiftBeta (fun _ : ℕ ↦ (1 : ℂ)) (i r) (l (π r))) *
                ⟪altBasisVec e j, altBasisVec e j⟫_ℂ := by
          rw [Finset.sum_eq_single (shiftOrbitCard l)]
          · rw [inner_sum, Finset.sum_eq_single j]
            · rw [inner_sum]; refine Finset.sum_congr rfl fun π hπ ↦ ?_
              rw [inner_smul_right, altBasisVec_eq_of_mem_antisymPermFixing e hi hj_gap hπ]
            · intro j' hj' hne; exact horth_j (mem_antisymGapFiber_iff.mp hj').2.1 hne
            · intro hnot; exact absurd (mem_antisymGapFiber_iff.mpr hj_fiber) hnot
          · intro t _ htne; rw [inner_sum]; refine Finset.sum_eq_zero fun j' hj' ↦ ?_
            exact horth_j (mem_antisymGapFiber_iff.mp hj').2.1 fun heq ↦ htne <| by
              have h1 := (mem_antisymGapFiber_iff.mp hj').2.2
              have h2 := hj_fiber.2.2; rw [heq] at h1; exact h1.symm.trans h2
          · intro hnot; exact absurd (Finset.mem_Icc.mpr
              ⟨Finset.card_pos.mpr ⟨l, mem_shiftOrbit_iff.mpr ⟨1, rfl⟩⟩, le_rfl⟩) hnot
        have hbeta : ∀ π ∈ antisymPermFixing l j i,
            (∏ r : Fin n, shiftBeta (fun _ : ℕ ↦ (1 : ℂ)) (i r) (l (π r))) = 1 := fun π hπ ↦
          Finset.prod_eq_one fun r _ ↦ by
            rw [shiftBeta_const_one,
              ite_eq_left_iff.mpr fun h ↦ absurd ((mem_antisymPermFixing_iff.mp hπ).1 r) h]
        have hself : ⟪altBasisVec e j, altBasisVec e j⟫_ℂ = ((n.factorial : ℂ)⁻¹) := by
          rw [altBasisVec_def]
          exact InnerProductSpace.inner_altTprod_orthonormal_injective e.orthonormal
            (mem_antisymStrictLayer_iff.mp
              (antisymGapLayer_subset_antisymStrictLayer n d l _ hj_gap)).2.1.injective
        rw [hfib_sum, Finset.sum_congr rfl fun π hπ ↦ by rw [hbeta π hπ, one_mul, hself],
          Finset.sum_const, nsmul_eq_mul]
        have hsqrt_sq : starRingEnd ℂ ((Real.sqrt (n.factorial : ℝ) : ℂ)) *
            ((Real.sqrt (n.factorial : ℝ) : ℂ)) = (n.factorial : ℂ) := by
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
            Complex.ofReal_natCast]
        rw [← mul_assoc, ← mul_assoc, hsqrt_sq,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul,
          ← div_eq_mul_inv]; push_cast; rfl
      have hUw : ⟪altUnitBasisVec e j, U w⟫_ℂ = (((Real.sqrt (#W : ℝ))⁻¹ *
          ∑ i ∈ W, (#(antisymPermFixing l j i) : ℝ) / (n.factorial : ℝ)) : ℂ) := by
        dsimp only [w]; rw [map_smul, map_sum, inner_smul_right, inner_sum,
          Finset.sum_congr rfl fun i hi ↦ hinner_single i hi]; push_cast; rfl
      rw [hUw, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      have hpre_sub : antisymPreimage d l j ⊆ W := fun i hi ↦ by
        obtain ⟨himono, hid, π, hnn, heq⟩ := mem_antisymPreimage_iff.mp hi
        have hz : (∑ a, (((i a : ℤ) + l (π a)).toNat : ℤ)) = (∑ a, (j a : ℤ)) := by
          exact_mod_cast sum_eq_of_evenPermEq heq
        have hjz : (∑ a, (j a : ℤ)) = (((k : ℤ) + shiftSum l).toNat : ℤ) := by
          exact_mod_cast (mem_antisymStrictLayer_iff.mp
            (antisymGapLayer_subset_antisymStrictLayer n d l _ hj_gap)).1
        have hnn_sum : (∑ a, (((i a : ℤ) + l (π a)).toNat : ℤ)) =
            (∑ a, (i a : ℤ)) + shiftSum l := by
          simp_rw [fun a ↦ Int.toNat_of_nonneg (hnn a), Finset.sum_add_distrib, shiftSum_def]
          congr 1; exact Fintype.sum_equiv π (fun a ↦ l (π a)) l fun _ ↦ rfl
        have hpos_r : 0 ≤ (k : ℤ) + shiftSum l := by
          have := natAbs_shiftSum_le_shiftAbsSum l; omega
        refine mem_antisymStrictLayer_iff.mpr ⟨?_, himono, hid⟩
        exact_mod_cast (show (∑ a, (i a : ℤ)) = (k : ℤ) by omega)
      have hge1 : (1 : ℝ) ≤ ∑ i ∈ W, (#(antisymPermFixing l j i) : ℝ) / (n.factorial : ℝ) := by
        have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
        have hlow_pre := Finset.sum_le_sum (s := antisymPreimage d l j)
          fun i hi ↦ div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (shiftStabCard_le_card_antisymPermFixing hi)) hfac_pos.le
        have horb : (shiftOrbitCard l : ℝ) * (shiftStabCard l : ℝ) = (n.factorial : ℝ) := by
          exact_mod_cast shiftOrbitCard_mul_shiftStabCard l
        rw [Finset.sum_const, hj_fiber.2.2, nsmul_eq_mul, ← mul_div_assoc, horb,
          div_self hfac_pos.ne'] at hlow_pre
        exact hlow_pre.trans
          (Finset.sum_le_sum_of_subset_of_nonneg hpre_sub fun _ _ _ ↦ by positivity)
      exact (mul_one _).symm.trans_le
        (mul_le_mul_of_nonneg_left hge1 (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    have hsum_ge : (#G : ℝ) / (#W : ℝ) ≤ ∑ j ∈ G, ‖⟪altUnitBasisVec e j, U w⟫_ℂ‖ ^ 2 := by
      have h1 := Finset.sum_le_sum (s := G) fun j hj ↦ sq_le_sq'
        (by linarith [hterm j hj, norm_nonneg (⟪altUnitBasisVec e j, U w⟫_ℂ),
          inv_nonneg.mpr (Real.sqrt_nonneg (#W : ℝ))]) (hterm j hj)
      rwa [Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt hW_pos.le,
        ← div_eq_mul_inv] at h1
    have hnorm_le : ‖U w‖ ^ 2 ≤ ‖T‖ ^ 2 := by
      rw [← hTw]; have hle := ContinuousLinearMap.le_opNorm T w; rw [hw_norm, mul_one] at hle
      exact sq_le_sq' (by linarith [norm_nonneg (T w), norm_nonneg T]) hle
    exact hsum_ge.trans (hbessel.trans hnorm_le)

private lemma altTensorOp_weightedShiftPow_opNorm_ge_one_of_tendsto_one (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖))
    (htend : Filter.Tendsto α Filter.atTop (𝓝 1)) {n : ℕ} (l : Fin n → ℤ) :
    1 ≤ ‖InnerProductSpace.altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ := by
  let S_op := InnerProductSpace.altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))
  let C_max : ℝ := ∏ s : Fin n, max ‖weightedShiftPow e α hα (l s)‖ 1
  let err : ℕ → ℝ := fun d ↦
    (∑ r : Fin n, ‖weightedShiftPow e α hα (l r) ∘L tailProj e d -
      unilateralShiftPow e (l r) ∘L tailProj e d‖) * C_max
  have herr_tend : Filter.Tendsto err Filter.atTop (𝓝 0) := by
    have hsum_s : ∀ s : Finset (Fin n), Filter.Tendsto (fun d : ℕ ↦
        ∑ r ∈ s, ‖weightedShiftPow e α hα (l r) ∘L tailProj e d -
          unilateralShiftPow e (l r) ∘L tailProj e d‖) Filter.atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]; simpa using
            (tendsto_opNorm_weightedShiftPow_sub_unilateralShiftPow_comp_tailProj
              e hα htend (l a)).add ih
    simpa [err] using (hsum_s Finset.univ).mul tendsto_const_nhds
  suffices h_bound : ∀ d : ℕ, 1 ≤ ‖S_op‖ + err d by
    simpa using ge_of_tendsto' (tendsto_const_nhds.add herr_tend) h_bound
  intro d
  let A_d : Fin n → (H →L[ℂ] H) := fun r ↦ weightedShiftPow e α hα (l r) ∘L tailProj e d
  let B_d : Fin n → (H →L[ℂ] H) := fun r ↦ unilateralShiftPow e (l r) ∘L tailProj e d
  have hPd : ‖InnerProductSpace.altTensorOp (fun _ : Fin n ↦ tailProj e d)‖ ≤ 1 := by
    refine (InnerProductSpace.norm_altTensorOp_le _).trans ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact (mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans
          (by simpa using norm_tailProj_le_one e d)
  have hAd_le : ‖InnerProductSpace.altTensorOp A_d‖ ≤ ‖S_op‖ := by
    rw [show InnerProductSpace.altTensorOp A_d =
        S_op ∘L InnerProductSpace.altTensorOp (fun _ : Fin n ↦ tailProj e d) from
      InnerProductSpace.altTensorOp_comp_const _ _]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hPd)
  have hdiff_le : ‖InnerProductSpace.altTensorOp A_d - InnerProductSpace.altTensorOp B_d‖ ≤
      err d := by
    refine (InnerProductSpace.norm_altTensorOp_sub_altTensorOp_le A_d B_d).trans ?_
    dsimp only [err]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun r _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hprod_le : ∏ j ∈ Finset.univ.erase r, max ‖A_d j‖ ‖B_d j‖ ≤
        ∏ j ∈ Finset.univ.erase r, max ‖weightedShiftPow e α hα (l j)‖ 1 := by
      induction (Finset.univ.erase r) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.prod_insert hj]
          exact mul_le_mul (max_le_max
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_of_le_one_right (norm_nonneg _) (norm_tailProj_le_one e d)))
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              ((mul_le_mul_of_nonneg_left (norm_tailProj_le_one e d) (norm_nonneg _)).trans
                (by rw [mul_one, norm_unilateralShiftPow])))) ih
            (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    dsimp only [C_max]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    exact hprod_le.trans (le_mul_of_one_le_left
      (Finset.prod_nonneg fun _ _ ↦ by positivity) (le_max_right _ _))
  calc (1 : ℝ) ≤ ‖InnerProductSpace.altTensorOp B_d‖ :=
        altTensorOp_unilateralShiftPow_comp_tailProj_norm_ge_one e l d
    _ ≤ ‖InnerProductSpace.altTensorOp A_d‖ +
          ‖InnerProductSpace.altTensorOp A_d - InnerProductSpace.altTensorOp B_d‖ := by
        have htri := norm_add_le (InnerProductSpace.altTensorOp A_d)
          (InnerProductSpace.altTensorOp B_d - InnerProductSpace.altTensorOp A_d)
        rwa [add_sub_cancel, norm_sub_rev] at htri
    _ ≤ ‖S_op‖ + err d := add_le_add hAd_le hdiff_le

/-- Exact operator norm formula for antisymmetric tensor products of signed powers of a regular
weighted shift: `‖altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ =
‖μ‖ ^ ∑ r, (l r).natAbs`. -/
theorem altTensorOp_weightedShiftPow_opNorm_eq_pow (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) (hreg : IsRegularWeight α)
    {n : ℕ} (l : Fin n → ℤ) :
    ‖InnerProductSpace.altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ =
      ‖μ‖ ^ ∑ r : Fin n, (l r).natAbs := by
  refine le_antisymm ((InnerProductSpace.norm_altTensorOp_le _).trans (by
    simp_rw [norm_weightedShiftPow_of_isRegularWeight e hα htend hreg]
    exact (Finset.prod_pow_eq_pow_sum Finset.univ (fun r : Fin n ↦ (l r).natAbs) ‖μ‖).le)) ?_
  by_cases hμ : μ = 0
  · subst hμ; rw [norm_zero]
    by_cases hsum : ∑ r : Fin n, (l r).natAbs = 0
    · rw [hsum, pow_zero]
      have hl0 : ∀ r : Fin n, l r = 0 := fun r ↦ Int.natAbs_eq_zero.mp
        ((Finset.sum_eq_zero_iff.mp hsum) r (Finset.mem_univ r))
      have hfun : (fun r : Fin n ↦ weightedShiftPow e α hα (l r)) =
          fun _ : Fin n ↦ ContinuousLinearMap.id ℂ H :=
        funext fun r ↦ by rw [hl0 r, weightedShiftPow_zero]; rfl
      rw [hfun, InnerProductSpace.altTensorOp_id]
      let u1 : AltTensorHilbert ℂ H n := altUnitBasisVec e fun r : Fin n ↦ r.1
      have hu1 : ‖u1‖ = 1 := norm_altUnitBasisVec_of_injective e fun _ _ h ↦ Fin.ext h
      simpa [hu1] using ContinuousLinearMap.le_opNorm
        (ContinuousLinearMap.id ℂ (AltTensorHilbert ℂ H n)) u1
    · rw [zero_pow hsum]; exact norm_nonneg _
  · let β : ℕ → ℂ := μ⁻¹ • α
    have hβ : BddAbove (Set.range fun k ↦ ‖β k‖) := bddAbove_range_norm_smul μ⁻¹ hα
    have hβ_tend : Filter.Tendsto β Filter.atTop (𝓝 1) := by
      have hm := (tendsto_const_nhds (x := μ⁻¹)).mul htend; rwa [inv_mul_cancel₀ hμ] at hm
    have hα_eq : μ • β = α := by ext k; simp [β, smul_eq_mul, mul_inv_cancel_left₀ hμ]
    let c : Fin n → ℂ := fun r ↦ (if 0 ≤ l r then μ else star μ) ^ (l r).natAbs
    have hop_eq : InnerProductSpace.altTensorOp (fun r ↦ weightedShiftPow e α hα (l r)) =
        (∏ r : Fin n, c r) •
          InnerProductSpace.altTensorOp (fun r ↦ weightedShiftPow e β hβ (l r)) := by
      rw [← altTensorOp_smul_family]; congr 1; refine funext fun r ↦ ?_
      simpa [hα_eq, c] using weightedShiftPow_smul e μ β hβ (hα_eq.symm ▸ hα) (l r)
    rw [hop_eq, norm_smul, norm_prod]
    simp_rw [show ∀ r : Fin n, ‖c r‖ = ‖μ‖ ^ (l r).natAbs from fun r ↦ by
      dsimp only [c]; split_ifs <;> simp [norm_pow]]
    rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun r : Fin n ↦ (l r).natAbs) ‖μ‖]
    exact le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _)
      (altTensorOp_weightedShiftPow_opNorm_ge_one_of_tendsto_one e hβ hβ_tend l)

/-- Multiplicativity of the operator norm for antisymmetric tensor products of signed powers of a
regular weighted shift. -/
theorem altTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) (hreg : IsRegularWeight α)
    {n : ℕ} (l : Fin n → ℤ) :
    ‖InnerProductSpace.altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ =
      ∏ r : Fin n, ‖weightedShiftPow e α hα (l r)‖ := by
  rw [altTensorOp_weightedShiftPow_opNorm_eq_pow e hα htend hreg l]
  simp_rw [norm_weightedShiftPow_of_isRegularWeight e hα htend hreg]
  exact (Finset.prod_pow_eq_pow_sum Finset.univ (fun r : Fin n ↦ (l r).natAbs) ‖μ‖).symm

end ForwardDirection

/-! ### Direction `(3) ⇒ (1)` and equivalence `(1) ⇔ (3)` of Theorem 1.1 -/

section ConverseDirection
variable [CompleteSpace H]

omit [CompleteSpace H] in
private lemma clm_ext_basis (e : HilbertBasis ℕ ℂ H) {S T : H →L[ℂ] H}
    (h : ∀ k : ℕ, S (e k) = T (e k)) : S = T := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change S.toLinearMap v = T.toLinearMap v
  rw [← ((e.hasSum_repr v).map S.toLinearMap S.continuous).tsum_eq,
    ← ((e.hasSum_repr v).map T.toLinearMap T.continuous).tsum_eq]
  exact tsum_congr fun k ↦ by simp [h k]

private lemma adjoint_tailProj (e : HilbertBasis ℕ ℂ H) (d : ℕ) :
    ContinuousLinearMap.adjoint (tailProj e d) = tailProj e d := by
  rw [tailProj_def]; exact (isSelfAdjoint_starProjection (tailSubspace e d)).adjoint_eq

private lemma norm_weightedShift_comp_tailProj_le (e : HilbertBasis ℕ ℂ H) {β : ℕ → ℂ}
    (hβ : BddAbove (Set.range fun k ↦ ‖β k‖)) {N₀ : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ k ≥ N₀, ‖β k‖ ≤ δ) : ‖weightedShift e β hβ ∘L tailProj e N₀‖ ≤ δ := by
  let β' : ℕ → ℂ := fun k ↦ if N₀ ≤ k then β k else 0
  have hβ' : BddAbove (Set.range fun k ↦ ‖β' k‖) :=
    bddAbove_range_norm_of_bddAbove_le hβ fun k ↦ by dsimp only [β']; split_ifs <;> simp
  have heq : weightedShift e β hβ ∘L tailProj e N₀ = weightedShift e β' hβ' := by
    refine clm_ext_basis e fun k ↦ ?_
    rw [ContinuousLinearMap.comp_apply, tailProj_basis, weightedShift_basis]
    dsimp only [β']; split_ifs with hk
    · rw [weightedShift_basis]
    · rw [map_zero, zero_smul]
  rw [heq, norm_weightedShift]
  refine ciSup_le fun k ↦ ?_; dsimp only [β']; split_ifs with hk
  · exact hδ k hk
  · simpa using hδ0

private lemma parallelogram_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
  parallelogram_law_with_norm (𝕜 := ℂ) u v

private lemma tendsto_zero_of_sq_le_one_sub_div {f g : ℕ → ℝ} {c : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (𝓝 1)) (hle : ∀ m : ℕ, f m ^ 2 ≤ (1 - g m ^ 2) / c) :
    Filter.Tendsto (fun m : ℕ ↦ |f m|) Filter.atTop (𝓝 0) := by
  have hsq : Filter.Tendsto (fun m : ℕ ↦ f m ^ 2) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun m : ℕ ↦ (1 - g m ^ 2) / c) ?_
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hle)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hg.pow 2)).div_const c
  simpa using (hsq.sqrt).congr fun m ↦ Real.sqrt_sq_eq_abs (f m)

private lemma tendsto_norm_sub_tailProj_comp_two (e : HilbertBasis ℕ ℂ H)
    {β : ℕ → ℂ} (hβ : BddAbove (Set.range fun k ↦ ‖β k‖))
    (hS_norm : ‖weightedShift e β hβ‖ = 1) {N₀ : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hδ : ∀ k ≥ N₀, ‖β k‖ ≤ δ) (x : ℕ → AltTensorHilbert ℂ H 2)
    (hx_norm : ∀ m : ℕ, ‖x m‖ = 1)
    (hT₁_tend : Filter.Tendsto (fun m : ℕ ↦ ‖CompletedPiTensorHilbert.mapL
      ![weightedShift e β hβ, ContinuousLinearMap.id ℂ H] (x m : CompletedPiTensorHilbert ℂ
        (fun _ : Fin 2 ↦ H))‖) Filter.atTop (𝓝 1)) :
    Filter.Tendsto (fun m : ℕ ↦ ‖(x m : CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)) -
      CompletedPiTensorHilbert.mapL ![ContinuousLinearMap.id ℂ H - tailProj e N₀,
        ContinuousLinearMap.id ℂ H - tailProj e N₀]
        (x m : CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H))‖) Filter.atTop (𝓝 0) := by
  let E₂ := CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)
  let S : H →L[ℂ] H := weightedShift e β hβ
  let I : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
  let T₁ : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![S, I]
  have hS_le : ‖S‖ ≤ 1 := by change ‖weightedShift e β hβ‖ ≤ 1; rw [hS_norm]
  have hT₁_le : ‖T₁‖ ≤ 1 := by
    refine (CompletedPiTensorHilbert.norm_mapL_le _).trans ?_
    rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans
      (by simpa using hS_le)
  let P : H →L[ℂ] H := tailProj e N₀; let Q : H →L[ℂ] H := I - P
  let P' : H →L[ℂ] H := tailProj e (N₀ + 1); let Q' : H →L[ℂ] H := I - P'
  have hproj_props : ∀ d : ℕ,
      let Pd := tailProj e d; let Qd := I - Pd
      Pd ∘L Pd = Pd ∧ Pd† = Pd ∧ Qd† = Qd ∧ Qd ∘L Pd = 0 := by
    intro d Pd Qd
    have hPd : Pd ∘L Pd = Pd := by
      dsimp only [Pd]; rw [tailProj_def]; exact (tailSubspace e d).isIdempotentElem_starProjection
    refine ⟨hPd, adjoint_tailProj e d, ?_, ?_⟩
    · dsimp only [Qd, I]; rw [map_sub, ContinuousLinearMap.adjoint_id, adjoint_tailProj e d]
    · dsimp only [Qd, I]; simp [ContinuousLinearMap.sub_comp, hPd]
  obtain ⟨hP_idem, hP_sa, hQ_sa, hQP⟩ := hproj_props N₀
  obtain ⟨-, hP'_sa, hQ'_sa, hQ'P'⟩ := hproj_props (N₀ + 1)
  have hQ'SP : Q' ∘L S ∘L P = 0 := clm_ext_basis e fun k ↦ by
    simp only [ContinuousLinearMap.comp_apply, zero_apply]; dsimp only [P, Q', I, S]
    rw [tailProj_basis]; split_ifs with hk
    · rw [weightedShift_basis, sub_apply, ContinuousLinearMap.id_apply, map_smul, tailProj_basis,
        ite_eq_left_iff.mpr (fun h ↦ by omega), sub_self]
    · simp
  have hP'SQ : P' ∘L S ∘L Q = 0 := clm_ext_basis e fun k ↦ by
    simp only [ContinuousLinearMap.comp_apply, zero_apply]; dsimp only [Q, P', I, S]
    rw [sub_apply, ContinuousLinearMap.id_apply, tailProj_basis]; split_ifs with hk
    · simp
    · rw [sub_zero, weightedShift_basis, map_smul, tailProj_basis,
        ite_eq_right_iff.mpr (fun h ↦ by omega), smul_zero]
  have hSQ : S ∘L Q = Q' ∘L S ∘L Q := by
    calc S ∘L Q = (Q' + P') ∘L S ∘L Q := by rw [sub_add_cancel I P', ContinuousLinearMap.id_comp]
      _ = Q' ∘L S ∘L Q := by rw [ContinuousLinearMap.add_comp, hP'SQ, add_zero]
  have hSP : S ∘L P = P' ∘L S ∘L P := by
    calc S ∘L P = (Q' + P') ∘L S ∘L P := by rw [sub_add_cancel I P', ContinuousLinearMap.id_comp]
      _ = P' ∘L S ∘L P := by rw [ContinuousLinearMap.add_comp, hQ'SP, zero_add]
  have hSP_norm : ‖S ∘L P‖ ≤ δ := norm_weightedShift_comp_tailProj_le e hβ hδ0 hδ
  let P_I : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![P, I]
  let Q_I : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![Q, I]
  let P_QQ : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![Q, Q]
  let Q_P : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![Q, P]
  let P_Q : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![P, Q]
  let P_P : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![P, P]
  have hmap2 : ∀ (A₀ A₁ B₀ B₁ : H →L[ℂ] H) (w : E₂),
      CompletedPiTensorHilbert.mapL ![A₀, A₁] (CompletedPiTensorHilbert.mapL ![B₀, B₁] w) =
        CompletedPiTensorHilbert.mapL ![A₀ ∘L B₀, A₁ ∘L B₁] w := fun A₀ A₁ B₀ B₁ w ↦ by
    rw [← ContinuousLinearMap.comp_apply, ← CompletedPiTensorHilbert.mapL_comp]
    exact congrArg (fun f : Fin 2 → (H →L[ℂ] H) ↦ CompletedPiTensorHilbert.mapL f w)
      (funext fun r ↦ by fin_cases r <;> rfl)
  have hfn2 : ∀ (A B : H →L[ℂ] H) (y : Fin 2 → H),
      (fun r : Fin 2 ↦ (![A, B] r) (y r)) = ![A (y 0), B (y 1)] := fun _ _ _ ↦ by
    ext r; fin_cases r <;> rfl
  have hadd_left : ∀ (A₀ A₁ B : H →L[ℂ] H) (z : E₂),
      CompletedPiTensorHilbert.mapL ![A₀, B] z + CompletedPiTensorHilbert.mapL ![A₁, B] z =
        CompletedPiTensorHilbert.mapL ![A₀ + A₁, B] z := fun A₀ A₁ B ↦
    DFunLike.congr_fun (f :=
        CompletedPiTensorHilbert.mapL ![A₀, B] + CompletedPiTensorHilbert.mapL ![A₁, B])
      (g := CompletedPiTensorHilbert.mapL ![A₀ + A₁, B]) <|
        CompletedPiTensorHilbert.hom_ext fun y ↦ by
          rw [add_apply]; simp_rw [CompletedPiTensorHilbert.mapL_tprod, hfn2]
          rw [← tprod_finTwo_add_left]; rfl
  have hadd_right : ∀ (A B₀ B₁ : H →L[ℂ] H) (z : E₂),
      CompletedPiTensorHilbert.mapL ![A, B₀] z + CompletedPiTensorHilbert.mapL ![A, B₁] z =
        CompletedPiTensorHilbert.mapL ![A, B₀ + B₁] z := fun A B₀ B₁ ↦
    DFunLike.congr_fun (f :=
        CompletedPiTensorHilbert.mapL ![A, B₀] + CompletedPiTensorHilbert.mapL ![A, B₁])
      (g := CompletedPiTensorHilbert.mapL ![A, B₀ + B₁]) <|
        CompletedPiTensorHilbert.hom_ext fun y ↦ by
          rw [add_apply]; simp_rw [CompletedPiTensorHilbert.mapL_tprod, hfn2]
          rw [← tprod_finTwo_add_right]; rfl
  have hid2 : CompletedPiTensorHilbert.mapL ![I, I] = ContinuousLinearMap.id ℂ E₂ := by
    rw [show (![I, I]) = fun _ : Fin 2 ↦ ContinuousLinearMap.id ℂ H by ext r; fin_cases r <;> rfl]
    exact CompletedPiTensorHilbert.mapL_id (𝕜 := ℂ) (H := fun _ : Fin 2 ↦ H)
  have h_orth4 : ∀ (A₀ A₁ B₀ B₁ : H →L[ℂ] H),
      A₀† = A₀ → A₁† = A₁ → (A₀ ∘L B₀ = 0 ∨ A₁ ∘L B₁ = 0) → ∀ u v : E₂,
        ⟪CompletedPiTensorHilbert.mapL ![A₀, A₁] u,
          CompletedPiTensorHilbert.mapL ![B₀, B₁] v⟫_ℂ = 0 := by
    intro A₀ A₁ B₀ B₁ hA₀ hA₁ horth u v
    rw [← ContinuousLinearMap.adjoint_inner_right, CompletedPiTensorHilbert.adjoint_mapL,
      ← ContinuousLinearMap.comp_apply, ← CompletedPiTensorHilbert.mapL_comp]
    have hzero : CompletedPiTensorHilbert.mapL
        (fun r : Fin 2 ↦ (![A₀, A₁] r)† ∘L ![B₀, B₁] r) = 0 := by
      rcases horth with h0 | h1
      · refine CompletedPiTensorHilbert.mapL_zero_at _ 0 ?_; simpa [hA₀] using h0
      · refine CompletedPiTensorHilbert.mapL_zero_at _ 1 ?_; simpa [hA₁] using h1
    rw [hzero, zero_apply, inner_zero_right]
  have hI_sa : I† = I := ContinuousLinearMap.adjoint_id
  have hsplit_QI_PI : ∀ z : E₂, Q_I z + P_I z = z := fun z ↦ by
    dsimp only [Q_I, P_I]; rw [hadd_left, sub_add_cancel I P, hid2]; rfl
  have hT₁_est : ∀ z : E₂, (1 - δ ^ 2) * ‖P_I z‖ ^ 2 ≤ ‖z‖ ^ 2 - ‖T₁ z‖ ^ 2 := by
    intro z
    have hz_pyth : ‖z‖ ^ 2 = ‖Q_I z‖ ^ 2 + ‖P_I z‖ ^ 2 := by
      conv_lhs => rw [← hsplit_QI_PI z]
      exact norm_add_sq_of_inner_eq_zero (h_orth4 Q I P I hQ_sa hI_sa (Or.inl hQP) z z)
    let yQ := T₁ (Q_I z); let yP := T₁ (P_I z)
    have hcomp_eq : ∀ (A B : Fin 2 → (H →L[ℂ] H)), (∀ r, A r = B r) →
        CompletedPiTensorHilbert.mapL A z = CompletedPiTensorHilbert.mapL B z := fun A B h ↦
      congrArg (fun f : Fin 2 → (H →L[ℂ] H) ↦ CompletedPiTensorHilbert.mapL f z) (funext h)
    have hyQ : yQ = CompletedPiTensorHilbert.mapL ![Q', I] yQ := by
      dsimp only [yQ, T₁, Q_I]; rw [hmap2, hmap2]
      exact hcomp_eq _ _ fun r ↦ by fin_cases r; exacts [hSQ, by simp [I]]
    have hyP : yP = CompletedPiTensorHilbert.mapL ![P', I] yP := by
      dsimp only [yP, T₁, P_I]; rw [hmap2, hmap2]
      exact hcomp_eq _ _ fun r ↦ by fin_cases r; exacts [hSP, by simp [I]]
    have hTz_pyth : ‖T₁ z‖ ^ 2 = ‖yQ‖ ^ 2 + ‖yP‖ ^ 2 := by
      have hTz : T₁ z = yQ + yP := by conv_lhs => rw [← hsplit_QI_PI z]; rw [map_add]
      rw [hTz]; refine norm_add_sq_of_inner_eq_zero ?_
      rw [hyQ, hyP]; exact h_orth4 Q' I P' I hQ'_sa hI_sa (Or.inl hQ'P') _ _
    have hyQ_le : ‖yQ‖ ^ 2 ≤ ‖Q_I z‖ ^ 2 := by
      have h := (ContinuousLinearMap.le_opNorm T₁ (Q_I z)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hT₁_le)
      exact sq_le_sq' (by linarith [norm_nonneg yQ, norm_nonneg (Q_I z)]) h
    have hT₁P_le : ‖CompletedPiTensorHilbert.mapL ![S ∘L P, I]‖ ≤ δ :=
      (CompletedPiTensorHilbert.norm_mapL_le _).trans (by
        rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; dsimp only [I]
        exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
          hSP_norm)
    have hyP_eq : yP = CompletedPiTensorHilbert.mapL ![S ∘L P, I] (P_I z) := by
      dsimp only [yP, T₁, P_I]; rw [hmap2, hmap2]
      exact hcomp_eq _ _ fun r ↦ by
        fin_cases r; exacts [(by rw [ContinuousLinearMap.comp_assoc, hP_idem]), by simp [I]]
    have hyP_le : ‖yP‖ ^ 2 ≤ δ ^ 2 * ‖P_I z‖ ^ 2 := by
      rw [hyP_eq, ← mul_pow]
      exact sq_le_sq' (by nlinarith [norm_nonneg (CompletedPiTensorHilbert.mapL ![S ∘L P, I]
        (P_I z)), norm_nonneg (P_I z)]) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hT₁P_le (norm_nonneg _)))
    linarith
  have h1_sub_δ2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hPI_tend : Tendsto (fun m : ℕ ↦ ‖P_I (x m : E₂)‖) atTop (𝓝 0) := by
    have h := tendsto_zero_of_sq_le_one_sub_div (f := fun m ↦ ‖P_I (x m : E₂)‖) hT₁_tend
      fun m ↦ by
        rw [le_div_iff₀ h1_sub_δ2, mul_comm]
        have h1 := hT₁_est (x m : E₂); have hxn : ‖(x m : E₂)‖ = 1 := hx_norm m
        rwa [hxn, one_pow] at h1
    exact h.congr fun _ ↦ abs_of_nonneg (norm_nonneg _)
  have hQP_le_PI : ∀ z : AltTensorHilbert ℂ H 2, ‖Q_P (z : E₂)‖ ≤ ‖P_I (z : E₂)‖ := by
    intro z; let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have halt_z : permOp ℂ H τ (z : E₂) = -(z : E₂) := by
      have h := mem_altSubspace_iff_permOp.mp z.2 τ
      rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_smul, one_smul] at h; exact h
    have hcomm : permOp ℂ H τ (P_Q (z : E₂)) = Q_P (permOp ℂ H τ (z : E₂)) := by
      have h := DFunLike.congr_fun (permOp_comp_mapL (𝕜 := ℂ) ![P, Q] τ) (z : E₂)
      have hfun : (fun r ↦ (![P, Q]) (τ.symm r)) = ![Q, P] := by ext r; fin_cases r <;> simp [τ]
      rwa [hfun] at h
    have hnorm_p : ‖Q_P (z : E₂)‖ = ‖P_Q (z : E₂)‖ := by
      have hp := norm_permOp_apply τ (P_Q (z : E₂))
      rw [hcomm, halt_z, map_neg, norm_neg] at hp; exact hp
    have hPI_pyth : ‖P_I (z : E₂)‖ ^ 2 = ‖P_Q (z : E₂)‖ ^ 2 + ‖P_P (z : E₂)‖ ^ 2 := by
      have hsum : P_Q (z : E₂) + P_P (z : E₂) = P_I (z : E₂) := by
        dsimp only [P_Q, P_P, P_I]; rw [hadd_right, sub_add_cancel I P]
      rw [← hsum]
      exact norm_add_sq_of_inner_eq_zero (h_orth4 P Q P P hP_sa hQ_sa (Or.inr hQP) _ _)
    rw [hnorm_p]; nlinarith [norm_nonneg (P_Q (z : E₂)), norm_nonneg (P_I (z : E₂)),
      sq_nonneg ‖P_P (z : E₂)‖]
  have hsq : Tendsto (fun m : ℕ ↦ ‖(x m : E₂) - P_QQ (x m : E₂)‖ ^ 2) atTop (𝓝 0) := by
    have hle : ∀ m : ℕ, ‖(x m : E₂) - P_QQ (x m : E₂)‖ ^ 2 ≤ 2 * ‖P_I (x m : E₂)‖ ^ 2 := by
      intro m
      have hdiff : (x m : E₂) - P_QQ (x m : E₂) = Q_P (x m : E₂) + P_I (x m : E₂) := by
        have hQI : P_QQ (x m : E₂) + Q_P (x m : E₂) = Q_I (x m : E₂) := by
          dsimp only [P_QQ, Q_P, Q_I]; rw [hadd_right, sub_add_cancel I P]
        have htot := hsplit_QI_PI (x m : E₂)
        rw [← hQI, add_assoc] at htot; exact sub_eq_of_eq_add' htot.symm
      rw [hdiff, norm_add_sq_of_inner_eq_zero (h_orth4 Q P P I hQ_sa hP_sa (Or.inl hQP) _ _)]
      have hqp := hQP_le_PI (x m)
      nlinarith [norm_nonneg (Q_P (x m : E₂)), norm_nonneg (P_I (x m : E₂))]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun m : ℕ ↦ 2 * ‖P_I (x m : E₂)‖ ^ 2) ?_
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hle)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hPI_tend.pow 2)
  simpa using (hsq.sqrt).congr fun m ↦ Real.sqrt_sq (norm_nonneg _)

private lemma eq_zero_of_tprod_basis_inner_eq_zero (e : HilbertBasis ℕ ℂ H)
    {z : CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)}
    (hc : ∀ i j : ℕ, ⟪CompletedPiTensorHilbert.tprod ℂ ![e i, e j], z⟫_ℂ = 0) : z = 0 := by
  let E₂ := CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)
  refine CompletedPiTensorHilbert.ext_inner_tprod_left fun y ↦ ?_
  rw [inner_zero_right]
  suffices hzy : ⟪z, CompletedPiTensorHilbert.tprod ℂ y⟫_ℂ = 0 by
    rw [← inner_conj_symm, hzy, map_zero]
  have hexpand : ∀ (ψ : H →L[ℂ] E₂) (u : H), (∀ k : ℕ, ⟪z, ψ (e k)⟫_ℂ = 0) → ⟪z, ψ u⟫_ℂ = 0 :=
    fun ψ u h0 ↦ (((e.hasSum_repr u).map ψ.toLinearMap ψ.continuous).map
      (innerSL ℂ z).toLinearMap (innerSL ℂ z).continuous).unique <|
        (hasSum_zero (α := ℂ)).congr_fun fun k ↦ by
          change ⟪z, ψ (e.repr u k • e k)⟫_ℂ = 0; rw [map_smul, inner_smul_right, h0 k, mul_zero]
  have hstep0 : ∀ b : ℕ, ⟪z, CompletedPiTensorHilbert.tprod ℂ ![y 0, e b]⟫_ℂ = 0 := fun b ↦ by
    let ψ0 : H →L[ℂ] E₂ := (CompletedPiTensorHilbert.finConsPrepend (𝕜 := ℂ)
      (fun _ : Fin 2 ↦ H)).flip (CompletedPiTensorHilbert.tprod ℂ (fun _ : Fin 1 ↦ e b))
    have hcons : ∀ u : H, CompletedPiTensorHilbert.tprod ℂ ![u, e b] = ψ0 u := fun u ↦ by
      dsimp only [ψ0]; rw [ContinuousLinearMap.flip_apply,
        CompletedPiTensorHilbert.finConsPrepend_tprod]; congr 1; ext r; fin_cases r <;> rfl
    rw [hcons (y 0)]
    exact hexpand ψ0 (y 0) fun i ↦ by rw [← hcons, ← inner_conj_symm, hc, map_zero]
  let ψ1 : H →L[ℂ] E₂ := (CompletedPiTensorHilbert.finConsPrepend (𝕜 := ℂ)
    (fun _ : Fin 2 ↦ H) (y 0)).comp (CompletedPiTensorHilbert.subsingletonIsometry (𝕜 := ℂ)
      (H := fun _ : Fin 1 ↦ H) 0).symm.toLinearIsometry.toContinuousLinearMap
  have hcons1 : ∀ v : H, CompletedPiTensorHilbert.tprod ℂ ![y 0, v] = ψ1 v := fun v ↦ by
    dsimp only [ψ1]; rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,
      CompletedPiTensorHilbert.subsingletonIsometry_symm_apply,
      CompletedPiTensorHilbert.finConsPrepend_tprod]; congr 1; ext r; fin_cases r <;> rfl
  rw [show y = ![y 0, y 1] by ext r; fin_cases r <;> rfl, hcons1 (y 1)]
  exact hexpand ψ1 (y 1) fun j ↦ by rw [← hcons1, hstep0 j]

private lemma eq_zero_of_shift_id_fixed (e : HilbertBasis ℕ ℂ H) {β : ℕ → ℂ}
    (hβ : BddAbove (Set.range fun k ↦ ‖β k‖)) (hS_le : ‖weightedShift e β hβ‖ ≤ 1) {N₀ : ℕ}
    {z : CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)} (hz_norm : ‖z‖ = 1)
    (hz_T₁_norm : ‖CompletedPiTensorHilbert.mapL
      ![weightedShift e β hβ, ContinuousLinearMap.id ℂ H] z‖ = 1)
    (hz_eq : CompletedPiTensorHilbert.mapL ![weightedShift e β hβ, ContinuousLinearMap.id ℂ H] z =
      CompletedPiTensorHilbert.mapL ![ContinuousLinearMap.id ℂ H, weightedShift e β hβ] z)
    (hc_support : ∀ i j : ℕ, N₀ ≤ i ∨ N₀ ≤ j →
      ⟪CompletedPiTensorHilbert.tprod ℂ ![e i, e j], z⟫_ℂ = 0) : z = 0 := by
  let E₂ := CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)
  let S : H →L[ℂ] H := weightedShift e β hβ
  let I : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
  let T₁ : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![S, I]
  let T₂ : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![I, S]
  have hT₁_le : ‖T₁‖ ≤ 1 := by
    refine (CompletedPiTensorHilbert.norm_mapL_le _).trans ?_
    rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [norm_nonneg S, ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)]
  let c : ℕ → ℕ → ℂ := fun i j ↦ ⟪CompletedPiTensorHilbert.tprod ℂ ![e i, e j], z⟫_ℂ
  have hc_lt_one : ∀ i j : ℕ, ‖β i‖ < 1 → c i j = 0 := by
    intro i j hβi
    let w : E₂ := CompletedPiTensorHilbert.tprod ℂ ![e i, e j]
    let p : E₂ := c i j • w; let q : E₂ := z - p
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]; rw [CompletedPiTensorHilbert.norm_tprod, Fin.prod_univ_two]
      simp [e.orthonormal.norm_eq_one]
    have hwq : ⟪w, q⟫_ℂ = 0 := by
      dsimp only [q, p, c, w]
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hw_norm]; simp
    have hz_split : ‖z‖ ^ 2 = ‖c i j‖ ^ 2 + ‖q‖ ^ 2 := by
      have hpq_norm := norm_add_sq_of_inner_eq_zero (show ⟪p, q⟫_ℂ = 0 by
        dsimp only [p]; rw [inner_smul_left, hwq, mul_zero])
      rwa [add_sub_cancel p z, show ‖p‖ = ‖c i j‖ by
        dsimp only [p]; rw [norm_smul, hw_norm, mul_one]] at hpq_norm
    let w' : E₂ := CompletedPiTensorHilbert.tprod ℂ ![e (i + 1), e j]
    have hw'_norm : ‖w'‖ = 1 := by
      dsimp only [w']; rw [CompletedPiTensorHilbert.norm_tprod, Fin.prod_univ_two]
      simp [e.orthonormal.norm_eq_one]
    have hT₁p : T₁ p = (β i * c i j) • w' := by
      dsimp only [p, T₁, w, w']; rw [map_smul, CompletedPiTensorHilbert.mapL_tprod]
      have hfun : (fun r : Fin 2 ↦ (![S, I] r) (![e i, e j] r)) = ![β i • e (i + 1), e j] := by
        ext r; fin_cases r <;> simp [S, I, weightedShift_basis]
      rw [hfun, tprod_finTwo_smul_left, smul_smul, mul_comm]
    have hw'Tq : ⟪w', T₁ q⟫_ℂ = 0 := by
      dsimp only [T₁, w']
      rw [← ContinuousLinearMap.adjoint_inner_left, CompletedPiTensorHilbert.adjoint_mapL,
        CompletedPiTensorHilbert.mapL_tprod]
      have hfun : (fun r : Fin 2 ↦ ((![S, I] r)†) (![e (i + 1), e j] r)) =
          ![star (β i) • e i, e j] := by
        ext r; fin_cases r
        · simp [S, weightedShift_adjoint_basis_succ]
        · simp [I, ContinuousLinearMap.adjoint_id]
      rw [hfun, tprod_finTwo_smul_left, inner_smul_left]
      change starRingEnd ℂ (star (β i)) * ⟪w, q⟫_ℂ = 0; rw [hwq, mul_zero]
    have hT₁_split : ‖T₁ z‖ ^ 2 = ‖β i‖ ^ 2 * ‖c i j‖ ^ 2 + ‖T₁ q‖ ^ 2 := by
      have h1 := norm_add_sq_of_inner_eq_zero (show ⟪T₁ p, T₁ q⟫_ℂ = 0 by
        rw [hT₁p, inner_smul_left, hw'Tq, mul_zero])
      rwa [show T₁ p + T₁ q = T₁ z by rw [← map_add, add_sub_cancel], hT₁p, norm_smul, norm_mul,
        hw'_norm, mul_one, mul_pow] at h1
    have hT₁q_le : ‖T₁ q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
      have h := (ContinuousLinearMap.le_opNorm T₁ q).trans
        (mul_le_of_le_one_left (norm_nonneg _) hT₁_le)
      exact sq_le_sq' (by linarith [norm_nonneg (T₁ q), norm_nonneg q]) h
    have hT₁_z1 : ‖T₁ z‖ = 1 := hz_T₁_norm
    have hprod_le : (1 - ‖β i‖ ^ 2) * ‖c i j‖ ^ 2 ≤ 0 := by
      rw [hz_norm, one_pow] at hz_split; rw [hT₁_z1, one_pow] at hT₁_split; nlinarith
    have h1_sub_pos : 0 < 1 - ‖β i‖ ^ 2 := by nlinarith [norm_nonneg (β i)]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (c i j),
      nonpos_of_mul_nonpos_right hprod_le h1_sub_pos])
  have hc_rec : ∀ i j : ℕ,
      β i * c i j = if j = 0 then 0 else β (j - 1) * c (i + 1) (j - 1) := by
    intro i j
    have hinner : ⟪CompletedPiTensorHilbert.tprod ℂ ![e (i + 1), e j], T₁ z⟫_ℂ =
        ⟪CompletedPiTensorHilbert.tprod ℂ ![e (i + 1), e j], T₂ z⟫_ℂ :=
      congrArg (fun u : E₂ ↦ ⟪CompletedPiTensorHilbert.tprod ℂ ![e (i + 1), e j], u⟫_ℂ) hz_eq
    have hadj_app : ∀ (A₀ A₁ : H →L[ℂ] H) (u₀ u₁ : H),
        ⟪CompletedPiTensorHilbert.tprod ℂ ![u₀, u₁],
          CompletedPiTensorHilbert.mapL ![A₀, A₁] z⟫_ℂ =
          ⟪CompletedPiTensorHilbert.tprod ℂ ![(A₀†) u₀, (A₁†) u₁], z⟫_ℂ := fun A₀ A₁ u₀ u₁ ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, CompletedPiTensorHilbert.adjoint_mapL,
        CompletedPiTensorHilbert.mapL_tprod]; congr 2; ext r; fin_cases r <;> rfl
    rw [hadj_app S I, hadj_app I S] at hinner
    simp only [S, I, weightedShift_adjoint_basis_succ, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, tprod_finTwo_smul_left, inner_smul_left, starRingEnd_apply,
      star_star] at hinner
    change β i * c i j = _ at hinner; rw [hinner]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [↓reduceIte, weightedShift_adjoint_basis_zero]
      rw [CompletedPiTensorHilbert.tprod_coord_zero _ 1 rfl, inner_zero_left]
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, weightedShift_adjoint_basis_succ,
        tprod_finTwo_smul_right, inner_smul_left, starRingEnd_apply, star_star]; rfl
  have hc_ind : ∀ m : ℕ, ∀ i j : ℕ, N₀ ≤ i + m → c i j = 0 := by
    intro m; induction m with
    | zero => intro i j hi; exact hc_support i j (Or.inl (by simpa using hi))
    | succ m ih =>
        intro i j hi; by_cases hcij : c i j = 0
        · exact hcij
        · have hβi_ne : β i ≠ 0 := norm_ne_zero_iff.mp
            (by linarith [not_lt.mp fun hlt ↦ hcij (hc_lt_one i j hlt)])
          have hrec := hc_rec i j
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simp only [↓reduceIte, mul_eq_zero] at hrec
            exact absurd (hrec.resolve_left hβi_ne) hcij
          · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] at hrec
            rw [ih (i + 1) j' (by omega), mul_zero, mul_eq_zero] at hrec
            exact absurd (hrec.resolve_left hβi_ne) hcij
  exact eq_zero_of_tprod_basis_inner_eq_zero e fun i j ↦ hc_ind N₀ i j (by omega)

private lemma opNorm_altTensorOp_weightedShift_id_lt_one_of_norm_eq_one (e : HilbertBasis ℕ ℂ H)
    {β : ℕ → ℂ} (hβ : BddAbove (Set.range fun k ↦ ‖β k‖))
    (hS_norm : ‖weightedShift e β hβ‖ = 1) {N₀ : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hδ : ∀ k ≥ N₀, ‖β k‖ ≤ δ) :
    ‖InnerProductSpace.altTensorOp ![weightedShift e β hβ, ContinuousLinearMap.id ℂ H]‖ < 1 := by
  let S : H →L[ℂ] H := weightedShift e β hβ
  let I : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
  let A : AltTensorHilbert ℂ H 2 →L[ℂ] AltTensorHilbert ℂ H 2 :=
    InnerProductSpace.altTensorOp ![S, I]
  have hS_le : ‖S‖ ≤ 1 := by change ‖weightedShift e β hβ‖ ≤ 1; rw [hS_norm]
  have hA_le_one : ‖A‖ ≤ 1 := (InnerProductSpace.norm_altTensorOp_le ![S, I]).trans (by
    rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans
      (by simpa using hS_le))
  by_contra hnot_lt; push Not at hnot_lt
  have hA_eq_one : ‖A‖ = 1 := le_antisymm hA_le_one hnot_lt
  have hex_seq : ∀ m : ℕ, ∃ x : AltTensorHilbert ℂ H 2,
      ‖x‖ = 1 ∧ 1 - 1 / ((m : ℝ) + 2) ≤ ‖A x‖ := by
    intro m
    have hlt : 1 - 1 / ((m : ℝ) + 2) < ‖A‖ := by
      rw [hA_eq_one]; have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    obtain ⟨v, hv_lt⟩ : ∃ v : AltTensorHilbert ℂ H 2, (1 - 1 / ((m : ℝ) + 2)) * ‖v‖ < ‖A v‖ := by
      by_contra hcon; push Not at hcon
      have hle1 : 1 / ((m : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact not_le_of_gt hlt (ContinuousLinearMap.opNorm_le_bound A (by linarith) hcon)
    have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr (by
      rintro rfl; simp only [map_zero, norm_zero, mul_zero] at hv_lt; exact lt_irrefl _ hv_lt)
    refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le),
        inv_mul_cancel₀ hvn_pos.ne']
    · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le)]
      calc 1 - 1 / ((m : ℝ) + 2) = ‖v‖⁻¹ * ((1 - 1 / ((m : ℝ) + 2)) * ‖v‖) := by
            rw [mul_left_comm, inv_mul_cancel₀ hvn_pos.ne', mul_one]
        _ ≤ ‖v‖⁻¹ * ‖A v‖ := mul_le_mul_of_nonneg_left hv_lt.le (inv_nonneg.mpr hvn_pos.le)
  choose x hx_norm hxA using hex_seq
  let E₂ := CompletedPiTensorHilbert ℂ (fun _ : Fin 2 ↦ H)
  let T₁ : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![S, I]
  let T₂ : E₂ →L[ℂ] E₂ := CompletedPiTensorHilbert.mapL ![I, S]
  have hT_le : ∀ A₀ A₁ : H →L[ℂ] H, ‖A₀‖ ≤ 1 → ‖A₁‖ ≤ 1 →
      ‖CompletedPiTensorHilbert.mapL ![A₀, A₁]‖ ≤ 1 := fun A₀ A₁ h0 h1 ↦ by
    refine (CompletedPiTensorHilbert.norm_mapL_le _).trans ?_
    rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; nlinarith [norm_nonneg A₀, norm_nonneg A₁]
  have hT₁_le : ‖T₁‖ ≤ 1 := hT_le S I hS_le ContinuousLinearMap.norm_id_le
  have hT₂_le : ‖T₂‖ ≤ 1 := hT_le I S ContinuousLinearMap.norm_id_le hS_le
  have huniv2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hA_coe : ∀ z : AltTensorHilbert ℂ H 2,
      (A z : E₂) = ((2 : ℂ)⁻¹) • (T₁ (z : E₂) + T₂ (z : E₂)) := by
    intro z; dsimp only [A]
    rw [InnerProductSpace.coe_altTensorOp, InnerProductSpace.symAvgOp_def, Nat.factorial_two,
      huniv2, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
      smul_apply, add_apply,
      show (fun r : Fin 2 ↦ (![S, I]) ((1 : Equiv.Perm (Fin 2)) r)) = ![S, I] by
        ext r; fin_cases r <;> rfl,
      show (fun r : Fin 2 ↦ (![S, I]) (Equiv.swap 0 1 r)) = ![I, S] by
        ext r; fin_cases r <;> rfl]; rfl
  have hAx_tend : Filter.Tendsto (fun m : ℕ ↦ ‖A (x m)‖) Filter.atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Filter.Eventually.of_forall hxA) (Filter.Eventually.of_forall fun m ↦
        (ContinuousLinearMap.le_opNorm A (x m)).trans (by rw [hA_eq_one, hx_norm, mul_one]))
    have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun m ↦ by simp; ring
    simpa using tendsto_const_nhds.sub h0
  have hT_x_le : ∀ (T : E₂ →L[ℂ] E₂) (m : ℕ), ‖T‖ ≤ 1 → ‖T (x m : E₂)‖ ≤ 1 := fun T m hT ↦
    (ContinuousLinearMap.le_opNorm T _).trans
      (by have := hx_norm m; change ‖(x m : E₂)‖ = 1 at this; rw [this, mul_one]; exact hT)
  have hT₁_tend : Filter.Tendsto (fun m : ℕ ↦ ‖T₁ (x m : E₂)‖) Filter.atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun m : ℕ ↦ 2 * ‖A (x m)‖ - 1) ?_
      tendsto_const_nhds (Filter.Eventually.of_forall fun m ↦ ?_)
      (Filter.Eventually.of_forall fun m ↦ hT_x_le T₁ m hT₁_le)
    · simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hAx_tend).sub (tendsto_const_nhds (x := (1 : ℝ)))
    · have hsum_ge : 2 * ‖A (x m)‖ ≤ ‖T₁ (x m : E₂)‖ + ‖T₂ (x m : E₂)‖ := by
        have hcoe : ‖A (x m)‖ = ‖(A (x m) : E₂)‖ := rfl
        rw [hcoe, hA_coe, norm_smul, norm_inv, Complex.norm_ofNat]
        linarith [norm_add_le (T₁ (x m : E₂)) (T₂ (x m : E₂))]
      linarith [hT_x_le T₂ m hT₂_le]
  have hdiff_tend : Filter.Tendsto (fun m : ℕ ↦ ‖T₁ (x m : E₂) - T₂ (x m : E₂)‖)
      Filter.atTop (𝓝 0) := by
    have hsq_tend : Filter.Tendsto (fun m : ℕ ↦ ‖T₁ (x m : E₂) - T₂ (x m : E₂)‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun m : ℕ ↦ 4 - 4 * ‖A (x m)‖ ^ 2) ?_
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun m ↦ ?_)
      · simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub
          ((tendsto_const_nhds (x := (4 : ℝ))).mul (hAx_tend.pow 2))
      · have hpar := parallelogram_complex (T₁ (x m : E₂)) (T₂ (x m : E₂))
        have hsum_norm : ‖T₁ (x m : E₂) + T₂ (x m : E₂)‖ = 2 * ‖A (x m)‖ := by
          have hcoe : ‖A (x m)‖ = ‖(A (x m) : E₂)‖ := rfl
          rw [hcoe, hA_coe, norm_smul, norm_inv, Complex.norm_ofNat]; ring
        have hsq1 : ‖T₁ (x m : E₂)‖ ^ 2 ≤ 1 := by
          nlinarith [hT_x_le T₁ m hT₁_le, norm_nonneg (T₁ (x m : E₂))]
        have hsq2 : ‖T₂ (x m : E₂)‖ ^ 2 ≤ 1 := by
          nlinarith [hT_x_le T₂ m hT₂_le, norm_nonneg (T₂ (x m : E₂))]
        rw [hsum_norm] at hpar; nlinarith
    simpa using (hsq_tend.sqrt).congr fun m ↦ Real.sqrt_sq (norm_nonneg _)
  let Q : H →L[ℂ] H := I - tailProj e N₀
  obtain ⟨P_QQ, hP_QQ_def⟩ : ∃ f : E₂ →L[ℂ] E₂, f = CompletedPiTensorHilbert.mapL ![Q, Q] :=
    ⟨_, rfl⟩
  have hx_sub_QQ_tend : Filter.Tendsto (fun m : ℕ ↦ ‖(x m : E₂) - P_QQ (x m : E₂)‖)
      Filter.atTop (𝓝 0) := by
    rw [hP_QQ_def]
    exact tendsto_norm_sub_tailProj_comp_two e hβ hS_norm hδ0 hδ1 hδ x hx_norm hT₁_tend
  classical
  let B_H : Finset H := (Finset.range N₀).image (fun k ↦ e k)
  let B_E : Finset E₂ := (B_H ×ˢ B_H).image fun p : H × H ↦
    CompletedPiTensorHilbert.tprod ℂ ![p.1, p.2]
  let V : Submodule ℂ E₂ := Submodule.span ℂ (B_E : Set E₂)
  have hV_fin : Module.Finite ℂ V := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet B_E)
  have hQ_mem : ∀ u : H, Q u ∈ Submodule.span ℂ (B_H : Set H) := by
    intro u
    have hsum : HasSum (fun k : ℕ ↦ e.repr u k • Q (e k)) (Q u) :=
      ((e.hasSum_repr u).map Q.toLinearMap Q.continuous).congr_fun fun k ↦ (map_smul Q _ _).symm
    have hfin : ∑ k ∈ Finset.range N₀, e.repr u k • Q (e k) = Q u := by
      rw [← hsum.tsum_eq]; symm; refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk; dsimp only [Q, I]
      rw [sub_apply, ContinuousLinearMap.id_apply, tailProj_basis,
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h), sub_self, smul_zero]
    rw [← hfin]; refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    dsimp only [Q, I]; rw [sub_apply, ContinuousLinearMap.id_apply, tailProj_basis,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hk))), sub_zero]
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
  have hP_QQ_mem : ∀ z : E₂, P_QQ z ∈ V := fun z ↦ by
    dsimp only [V, B_E]; rw [hP_QQ_def, Finset.coe_image, Finset.coe_product]
    exact mapL_finTwo_mem_span_image hQ_mem z
  let w_seq : ℕ → V := fun m ↦ ⟨P_QQ (x m : E₂), hP_QQ_mem (x m : E₂)⟩
  have hw_ball : ∀ m : ℕ, w_seq m ∈ Metric.closedBall (0 : V) 1 := by
    intro m; rw [mem_closedBall_zero_iff]
    have hQ_le : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      dsimp only [Q, I]; rw [tailProj_def, ← (tailSubspace e N₀).starProjection_orthogonal,
        one_mul]
      exact (tailSubspace e N₀)ᗮ.norm_starProjection_apply_le v
    have hP_QQ_le : ‖P_QQ‖ ≤ 1 := by rw [hP_QQ_def]; exact hT_le Q Q hQ_le hQ_le
    exact (ContinuousLinearMap.le_opNorm P_QQ _).trans
      (by have hxn : ‖(x m : E₂)‖ = 1 := hx_norm m; rw [hxn, mul_one]; exact hP_QQ_le)
  have : Module.Finite ℂ V := hV_fin
  obtain ⟨w₀, -, ψ, hψ_mono, hw_lim⟩ :=
    (isCompact_closedBall (0 : V) 1).tendsto_subseq hw_ball
  let z : E₂ := (w₀ : E₂)
  have hz_lim : Filter.Tendsto (fun m : ℕ ↦ (x (ψ m) : E₂)) Filter.atTop (𝓝 z) := by
    have hQQ_lim : Filter.Tendsto (fun m : ℕ ↦ P_QQ (x (ψ m) : E₂)) Filter.atTop (𝓝 z) :=
      (continuous_subtype_val.tendsto w₀).comp hw_lim
    have hdiff_QQ_zero : Filter.Tendsto (fun m : ℕ ↦ (x (ψ m) : E₂) - P_QQ (x (ψ m) : E₂))
        Filter.atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hx_sub_QQ_tend.comp hψ_mono.tendsto_atTop)
    simpa using hQQ_lim.add hdiff_QQ_zero
  have hz_norm : ‖z‖ = 1 := tendsto_nhds_unique
    ((hz_lim.norm).congr fun m ↦ hx_norm (ψ m)) tendsto_const_nhds
  have hz_T₁_norm : ‖T₁ z‖ = 1 := tendsto_nhds_unique
    ((T₁.continuous.tendsto z).comp hz_lim).norm (hT₁_tend.comp hψ_mono.tendsto_atTop)
  have hz_T₁_eq_T₂ : T₁ z = T₂ z := sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique
    (((T₁ - T₂).continuous.tendsto z).comp hz_lim).norm (hdiff_tend.comp hψ_mono.tendsto_atTop)))
  have hc_support : ∀ i j : ℕ, N₀ ≤ i ∨ N₀ ≤ j →
      ⟪CompletedPiTensorHilbert.tprod ℂ ![e i, e j], z⟫_ℂ = 0 := by
    intro i j hij; dsimp only [z]
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) w₀.2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.mem_image.mp hp1
    obtain ⟨k₂, hk₂, hk₂_eq⟩ := Finset.mem_image.mp hp2
    rw [← hk₁_eq, ← hk₂_eq, CompletedPiTensorHilbert.inner_tprod_tprod, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases hij with hi | hj
    · have hne : i ≠ k₁ := by have := Finset.mem_range.mp hk₁; omega
      rw [orthonormal_iff_ite.mp e.orthonormal i k₁, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        zero_mul]
    · have hne : j ≠ k₂ := by have := Finset.mem_range.mp hk₂; omega
      rw [orthonormal_iff_ite.mp e.orthonormal j k₂, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        mul_zero]
  have hz_zero : z = 0 :=
    eq_zero_of_shift_id_fixed e hβ hS_le hz_norm hz_T₁_norm hz_T₁_eq_T₂ hc_support
  rw [hz_zero, norm_zero] at hz_norm; exact zero_ne_one hz_norm

/-- Strict norm drop `‖S_α ∧ I‖ < ‖S_α‖` whenever `α` converges to `μ` and fails the regularity
condition (`¬ IsRegularWeight α`). -/
theorem opNorm_altTensorOp_weightedShift_id_lt_of_not_isRegularWeight (e : HilbertBasis ℕ ℂ H)
    {α : ℕ → ℂ} (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) (hnot : ¬ IsRegularWeight α) :
    ‖InnerProductSpace.altTensorOp ![weightedShift e α hα, ContinuousLinearMap.id ℂ H]‖ <
      ‖weightedShift e α hα‖ := by
  rw [isRegularWeight_iff_norm_le htend] at hnot; push Not at hnot; obtain ⟨m₀, hm₀⟩ := hnot
  let M : ℝ := ‖weightedShift e α hα‖
  have hM_ge : ‖α m₀‖ ≤ M := by dsimp only [M]; rw [norm_weightedShift]; exact le_ciSup hα m₀
  have hM_pos : 0 < M := (norm_nonneg μ).trans_lt (hm₀.trans_le hM_ge)
  let β : ℕ → ℂ := ((M⁻¹ : ℝ) : ℂ) • α
  have hβ : BddAbove (Set.range fun k ↦ ‖β k‖) := bddAbove_range_norm_smul _ hα
  have hS_eq : weightedShift e α hα = (M : ℂ) • weightedShift e β hβ := by
    refine clm_ext_basis e fun k ↦ ?_
    rw [weightedShift_basis, smul_apply, weightedShift_basis]; dsimp only [β]
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul]; congr 1
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne']; simp
  have hSβ_norm : ‖weightedShift e β hβ‖ = 1 := by
    have h1 : M = ‖(M : ℂ) • weightedShift e β hβ‖ := congrArg norm hS_eq
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at h1
    exact (mul_right_inj' hM_pos.ne').mp (by linarith)
  have hβ_norm_tend : Filter.Tendsto (fun k : ℕ ↦ ‖β k‖) Filter.atTop (𝓝 (‖μ‖ / M)) := by
    rw [div_eq_inv_mul]
    exact ((tendsto_const_nhds (x := M⁻¹)).mul htend.norm).congr fun k ↦ by
      dsimp only [β]; rw [Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
  let δ : ℝ := (‖μ‖ / M + 1) / 2
  have hμM_lt_one : ‖μ‖ / M < 1 := (div_lt_one hM_pos).mpr (hm₀.trans_le hM_ge)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hβ_norm_tend.eventually
    (Iio_mem_nhds (show ‖μ‖ / M < δ by dsimp only [δ]; linarith)))
  have hβ_lt_one := opNorm_altTensorOp_weightedShift_id_lt_one_of_norm_eq_one e hβ hSβ_norm
    (show 0 ≤ δ by dsimp only [δ]; positivity) (show δ < 1 by dsimp only [δ]; linarith)
    fun k hk ↦ (hN₀ k hk).le
  have hop_eq : altTensorOp ![weightedShift e α hα, ContinuousLinearMap.id ℂ H] =
      (M : ℂ) • altTensorOp ![weightedShift e β hβ, ContinuousLinearMap.id ℂ H] := by
    have hfam : (![weightedShift e α hα, ContinuousLinearMap.id ℂ H]) = fun r : Fin 2 ↦
        (![(M : ℂ), (1 : ℂ)] r) • (![weightedShift e β hβ, ContinuousLinearMap.id ℂ H] r) := by
      ext r; fin_cases r <;> simp [hS_eq]
    rw [hfam, altTensorOp_smul_family, Fin.prod_univ_two]; simp
  rw [hop_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
  exact mul_lt_of_lt_one_right hM_pos hβ_lt_one

/-- If `‖altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖` splits as
`∏ r, ‖weightedShiftPow e α hα (l r)‖` for all `n ≥ 2` and `l : Fin n → ℤ`, then the convergent
weight `α` is regular. -/
theorem isRegularWeight_of_altTensorOp_eq_prod (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ))
    (h : ∀ (n : ℕ) (_ : 2 ≤ n) (l : Fin n → ℤ),
      ‖InnerProductSpace.altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ =
        ∏ r : Fin n, ‖weightedShiftPow e α hα (l r)‖) :
    IsRegularWeight α := by
  have : Nontrivial H := ⟨⟨e 0, 0, fun h0 ↦ by
    have hn1 := e.orthonormal.norm_eq_one 0; rw [h0, norm_zero] at hn1; exact zero_ne_one hn1⟩⟩
  by_contra hnot
  have h2 := h 2 le_rfl ![1, 0]
  have hfam : (fun r : Fin 2 ↦ weightedShiftPow e α hα (![1, 0] r)) =
      ![weightedShift e α hα, ContinuousLinearMap.id ℂ H] :=
    funext fun r ↦ by fin_cases r <;> rfl
  have h1 : weightedShiftPow e α hα 1 = weightedShift e α hα := congrFun hfam 0
  have h0 : weightedShiftPow e α hα 0 = ContinuousLinearMap.id ℂ H := congrFun hfam 1
  rw [hfam, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    h1, h0, ContinuousLinearMap.norm_id, mul_one] at h2
  exact (opNorm_altTensorOp_weightedShift_id_lt_of_not_isRegularWeight e hα htend hnot).ne h2

/-- A convergent weight `α` is regular if and only if the antisymmetric tensor product operator
norm `‖altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖` equals
`∏ r, ‖weightedShiftPow e α hα (l r)‖` for all `n ≥ 2` and `l : Fin n → ℤ`. -/
theorem isRegularWeight_iff_altTensorOp_eq_prod (e : HilbertBasis ℕ ℂ H) {α : ℕ → ℂ}
    (hα : BddAbove (Set.range fun k ↦ ‖α k‖)) {μ : ℂ}
    (htend : Filter.Tendsto α Filter.atTop (𝓝 μ)) :
    IsRegularWeight α ↔ ∀ (n : ℕ) (_ : 2 ≤ n) (l : Fin n → ℤ),
      ‖InnerProductSpace.altTensorOp (fun r ↦ weightedShiftPow e α hα (l r))‖ =
        ∏ r : Fin n, ‖weightedShiftPow e α hα (l r)‖ :=
  ⟨fun hreg _ _ l ↦ altTensorOp_weightedShiftPow_opNorm_eq_of_isRegularWeight e hα htend hreg l,
    isRegularWeight_of_altTensorOp_eq_prod e hα htend⟩

end ConverseDirection

end Papers.arxiv_2507_17181
