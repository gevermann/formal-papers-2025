/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Simple harmonic oscillators from non-semisimple walled Brauer algebras", arXiv:2509.04234
   (v1), https://arxiv.org/abs/2509.04234. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.ClassicalGroups.MixedTensorDimension
public import Papers.arxiv_2509_04234.Defs
import Mathlib.LinearAlgebra.Trace
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Trace Identities, Kernel Equivalence Repair, and `l = 1, 2` Kernel Examples

Formalizes Section 4 of `arXiv:2509.04234v1` (`L691–878`):
`\eqref{VanMultTr}`, `\eqref{PartTranspEq}`, Case-1 disproof + sharp repair for `L766–771`
(`README.md#formalization-notes`), and `l = 1, 2` kernel dimensions.
-/

public section
namespace Papers.arxiv_2509_04234
open PiTensorProduct TauCeti PaperLib.WalledBrauer MixedTensor
open TauCeti.Nat.Partition (ones ones_parts singletonSecondRow sort_parts_singletonSecondRow)
open YoungDiagram (ofPartition ofPartition_conjugate ofPartition_injective card_ofPartition)
open scoped Kronecker Nat TensorProduct

/-! ### 1. Trace and Partial-Transpose Identities (`\eqref{VanMultTr}`, `\eqref{PartTranspEq}`) -/
section TraceAndPartialTranspose

private lemma toMatrix_piTensorProduct_map_single (R : Type*) [CommRing R] (N d : ℕ)
    (r s : Fin d → Fin N) :
    LinearMap.toMatrix (tensorPowerBasis R N d) (tensorPowerBasis R N d) (PiTensorProduct.map
      fun k : Fin d ↦ Matrix.mulVecLin (Matrix.single (r k) (s k) (1 : R))) =
      Matrix.single r s (1 : R) := by
  classical
  ext u v; rw [LinearMap.toMatrix_apply, tensorPowerBasis_def, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply, Matrix.single_apply]
  have hfac : ∀ k : Fin d, (Pi.basisFun R (Fin N)).repr (Matrix.mulVecLin
      (Matrix.single (r k) (s k) (1 : R)) ((Pi.basisFun R (Fin N)) (v k))) (u k) =
      if r k = u k ∧ s k = v k then (1 : R) else 0 := fun k ↦ by simp [Matrix.single_apply]
  simp_rw [hfac]; by_cases huv : r = u ∧ s = v
  · rcases huv with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right huv]; obtain ⟨k, hk⟩ : ∃ k, ¬ (r k = u k ∧ s k = v k) := by
      by_contra h; push Not at h; exact huv ⟨funext fun k ↦ (h k).1, funext fun k ↦ (h k).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

theorem trace_tensorPower_map_mul_permTensorActionAlgHom (R : Type*) [CommRing R] (N d : ℕ)
    (X : Fin d → ((Fin N → R) →ₗ[R] (Fin N → R))) (a : MonoidAlgebra R (Equiv.Perm (Fin d))) :
    LinearMap.trace R (⨂[R]^d (Fin N → R))
        (PiTensorProduct.map X * permTensorActionAlgHom R N d a) =
      ∑ σ : Equiv.Perm (Fin d), a.coeff σ * LinearMap.trace R (⨂[R]^d (Fin N → R))
        (PiTensorProduct.map X * permTensorAction R N d σ) := by
  rw [permTensorActionAlgHom_eq_sum, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]

theorem tensorPower_end_eq_zero_iff_forall_trace_mul (R : Type*) [CommRing R] (N d : ℕ)
    (T : Module.End R (⨂[R]^d (Fin N → R))) :
    T = 0 ↔ ∀ X : Fin d → ((Fin N → R) →ₗ[R] (Fin N → R)),
      LinearMap.trace R (⨂[R]^d (Fin N → R)) (PiTensorProduct.map X * T) = 0 := by
  classical
  refine ⟨by rintro rfl X; simp, fun htr ↦ ?_⟩; let b := tensorPowerBasis R N d
  apply (LinearMap.toMatrix b b).injective; rw [map_zero]; ext s r
  have h0 := htr fun k ↦ Matrix.mulVecLin (Matrix.single (r k) (s k) (1 : R))
  rw [LinearMap.trace_eq_matrix_trace R b] at h0
  change ((LinearMap.toMatrixAlgEquiv b) (_ * T)).trace = 0 at h0; rw [map_mul] at h0
  change (LinearMap.toMatrix b b _ * LinearMap.toMatrix b b T).trace = 0 at h0
  rw [toMatrix_piTensorProduct_map_single] at h0
  have hsum : (Matrix.single r s (1 : R) * LinearMap.toMatrix b b T).trace =
      LinearMap.toMatrix b b T s r := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single r (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp),
      Finset.sum_eq_single s (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]; simp
  rwa [hsum] at h0

/-- **Vanishing of multiplied traces (`\eqref{VanMultTr}`)**: `a ∈ ker ρ_{N,m+n}` iff all traces
against `X_1 ⊗ ... ⊗ X_{m+n}` vanish. -/
theorem vanMultTr_iff (R : Type*) [CommRing R] (N m n : ℕ)
    (a : MonoidAlgebra R (Equiv.Perm (Fin (m + n)))) :
    permTensorActionAlgHom R N (m + n) a = 0 ↔
      ∀ X : Fin (m + n) → ((Fin N → R) →ₗ[R] (Fin N → R)),
        ∑ σ : Equiv.Perm (Fin (m + n)), a.coeff σ * LinearMap.trace R (⨂[R]^(m + n) (Fin N → R))
          (PiTensorProduct.map X * permTensorAction R N (m + n) σ) = 0 := by
  rw [tensorPower_end_eq_zero_iff_forall_trace_mul]
  exact forall_congr' fun X ↦ by rw [trace_tensorPower_map_mul_permTensorActionAlgHom]

/-- **Partial-transposition trace identity (`\eqref{PartTranspEq}`)**: tensor-power trace equals
partially transposed mixed-tensor trace for any `M, m, n : ℕ`, `X, Y`, and `a ∈ R[S_{m+n}]`. -/
theorem partTranspTraceEq (R : Type*) [CommRing R] (M m n : ℕ)
    (X : Fin m → ((Fin M → R) →ₗ[R] (Fin M → R))) (Y : Fin n → ((Fin M → R) →ₗ[R] (Fin M → R)))
    (a : MonoidAlgebra R (Equiv.Perm (Fin (m + n)))) :
    ∑ σ : Equiv.Perm (Fin (m + n)), a.coeff σ * LinearMap.trace R (⨂[R]^(m + n) (Fin M → R))
        ((PiTensorProduct.map fun k : Fin (m + n) ↦ Sum.elim X Y (finSumFinEquiv.symm k)) *
          permTensorAction R M (m + n) σ) =
      ∑ σ : Equiv.Perm (Fin (m + n)), a.coeff σ * LinearMap.trace R (MixedTensorSpace R M m n)
        ((TensorProduct.map (PiTensorProduct.map X)
            (PiTensorProduct.map fun j ↦ Module.Dual.transpose (R := R) (Y j))) *
          walledBrauerAction R M m n
            (partialTransposeGroupAlg R (M : R) m n (MonoidAlgebra.single σ 1))) := by
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg (a.coeff σ * ·) ?_
  have h := (trace_mixedMap_mul_walledBrauerAction R M m n X Y (MonoidAlgebra.single σ 1)).symm
  rwa [permTensorActionAlgHom_def, Representation.asAlgebraHom_single_one] at h

end TraceAndPartialTranspose

/-! ### 2. Literal `L766–771` Kernel Disproof and Sharp Partial-Transpose Repair -/
section KernelRepair

theorem not_isWalled_permToBrauer_swap :
    ¬ IsWalled 1 1 (permToBrauer (Equiv.swap (0 : Fin (1 + 1)) 1)) := by
  rw [isWalled_permToBrauer_iff]; exact fun h ↦ by simpa using h 0

theorem permToWalled_one_one_swap :
    permToWalled 1 1 (Equiv.swap (0 : Fin (1 + 1)) 1) = capCup (0 : Fin (1 + 1)) 1 := by
  rw [eq_capCup_iff (by decide : (0 : Fin (1 + 1)) ≠ 1), permToWalled_def]
  refine ⟨?_, ?_, fun i _ _ ↦ by fin_cases i <;> contradiction⟩
  · rw [partialTransposeDiagram_apply, wallRightSwap_inl_of_lt _ _ (by decide),
      BrauerDiagram.permToBrauer_val_inl, Equiv.swap_apply_left,
      wallRightSwap_inr_of_le _ _ (by decide)]
  · rw [partialTransposeDiagram_apply, wallRightSwap_inr_of_lt _ _ (by decide),
      BrauerDiagram.permToBrauer_val_inr, Equiv.symm_swap, Equiv.swap_apply_left,
      wallRightSwap_inl_of_le _ _ (by decide)]

/-- At `(1, 1, 1)`, `1 - single (swap 0 1) 1 ∈ ker ρ_{1, 2}` maps outside `walledSubalgebra`. -/
theorem swapDiff_mem_ker_permAction_not_mem_walledSubalgebra :
    let a : MonoidAlgebra ℂ (Equiv.Perm (Fin (1 + 1))) :=
      1 - MonoidAlgebra.single (Equiv.swap (0 : Fin (1 + 1)) 1) 1
    a ∈ RingHom.ker (permTensorActionAlgHom ℂ 1 (1 + 1)) ∧
      BrauerAlgebra.ofPerm ℂ ((1 : ℕ) : ℂ) (1 + 1) a ∉
        walledSubalgebra ℂ ((1 : ℕ) : ℂ) 1 1 := by
  intro a; refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [RingHom.mem_ker, map_sub, map_one, permTensorActionAlgHom_def,
      Representation.asAlgebraHom_single_one]
    have h1 : permTensorAction ℂ 1 (1 + 1) (Equiv.swap (0 : Fin (1 + 1)) 1) = 1 := by
      apply (tensorPowerBasis ℂ 1 (1 + 1)).ext; intro f
      rw [permTensorAction_tensorPowerBasis, one_apply_eq_self]
      exact congrArg _ (funext fun _ ↦ Subsingleton.elim _ _)
    rw [h1, sub_self]
  · have hdiff := Subalgebra.sub_mem _ (Subalgebra.one_mem _) hmem
    rw [← map_one (BrauerAlgebra.ofPerm ℂ ((1 : ℕ) : ℂ) (1 + 1)), ← map_sub,
      show (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin (1 + 1)))) - a =
        MonoidAlgebra.single (Equiv.swap (0 : Fin (1 + 1)) 1) 1 from sub_sub_cancel _ _,
      BrauerAlgebra.ofPerm_single, one_smul, of_mem_walledSubalgebra_iff] at hdiff
    exact not_isWalled_permToBrauer_swap hdiff

/-- At `(1, 1, 1)`, `1 - of (capCup 0 1) ∈ ker ρ_{1, 1, 1}` lies outside `range (ofPerm ℂ 1 2)`. -/
theorem capCupDiff_mem_ker_walledAction_not_mem_range_ofPerm :
    let a : MonoidAlgebra ℂ (Equiv.Perm (Fin (1 + 1))) :=
      1 - MonoidAlgebra.single (Equiv.swap (0 : Fin (1 + 1)) 1) 1
    let b := partialTransposeGroupAlg ℂ ((1 : ℕ) : ℂ) 1 1 a
    b ∈ RingHom.ker (walledBrauerAction ℂ 1 1 1) ∧
      (b : BrauerAlgebra ℂ ((1 : ℕ) : ℂ) (1 + 1)) ∉
        Set.range (BrauerAlgebra.ofPerm ℂ ((1 : ℕ) : ℂ) (1 + 1)) := by
  intro a b
  refine ⟨(mem_ker_walledBrauerAction_partialTransposeGroupAlg_iff ℂ 1 1 1 a).mpr
    swapDiff_mem_ker_permAction_not_mem_walledSubalgebra.1, fun ⟨c, hc⟩ ↦ ?_⟩
  have h1 : (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin (1 + 1)))) = MonoidAlgebra.single 1 1 := rfl
  have hcoeff : (b : BrauerAlgebra ℂ ((1 : ℕ) : ℂ) (1 + 1)).coeff (capCup 0 1) = -1 := by
    simp only [b, a, h1, map_sub, Subalgebra.coe_sub, partialTransposeGroupAlg_single, one_smul,
      BrauerAlgebra.coeff_sub, permToWalled_one, permToWalled_one_one_swap, BrauerAlgebra.coeff_of,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      ite_eq_right (permToBrauer_ne_capCup (by decide : (0 : Fin (1 + 1)) ≠ 1) 1), zero_sub]
  have hzero : ∀ d : MonoidAlgebra ℂ (Equiv.Perm (Fin (1 + 1))),
      (BrauerAlgebra.ofPerm ℂ ((1 : ℕ) : ℂ) (1 + 1) d).coeff (capCup 0 1) = 0 := fun d ↦ by
    induction d using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ hx hy => simp [map_add, BrauerAlgebra.coeff_add, hx, hy]
    | single σ r => simp [BrauerAlgebra.ofPerm_single, BrauerAlgebra.coeff_smul,
        BrauerAlgebra.coeff_of]
  have h := hzero c; rw [hc, hcoeff] at h; norm_num at h

/-- **Case-1 disproof of literal `L766–771`**: embedding `ker ρ_{1, 2}` and `ker ρ_{1, 1, 1}` into
`BrauerAlgebra ℂ 1 (1 + 1)` yields distinct subspaces. -/
theorem ker_permAction_ne_ker_walledAction_literal :
    (LinearMap.ker (permTensorActionAlgHom ℂ 1 (1 + 1)).toLinearMap).map
        (BrauerAlgebra.ofPerm ℂ ((1 : ℕ) : ℂ) (1 + 1)).toLinearMap ≠
      (LinearMap.ker (walledBrauerAction ℂ 1 1 1).toLinearMap).map
        (walledSubalgebra ℂ ((1 : ℕ) : ℂ) 1 1).val.toLinearMap := by
  intro heq; let a : MonoidAlgebra ℂ (Equiv.Perm (Fin (1 + 1))) :=
    1 - MonoidAlgebra.single (Equiv.swap (0 : Fin (1 + 1)) 1) 1
  have hmem : BrauerAlgebra.ofPerm ℂ ((1 : ℕ) : ℂ) (1 + 1) a ∈
      (LinearMap.ker (walledBrauerAction ℂ 1 1 1).toLinearMap).map
        (walledSubalgebra ℂ ((1 : ℕ) : ℂ) 1 1).val.toLinearMap :=
    heq ▸ ⟨a, swapDiff_mem_ker_permAction_not_mem_walledSubalgebra.1, rfl⟩
  rcases hmem with ⟨b, _, hb⟩
  exact swapDiff_mem_ker_permAction_not_mem_walledSubalgebra.2 (hb ▸ b.2)

/-- **Sharp repair of `L766–771`**: `ker ρ_{N,m,n} = P^t_{m,n}(ker ρ_{N,m+n})`. -/
theorem ker_walledBrauerAction_eq_image_partialTransposeGroupAlg (R : Type*) [CommRing R]
    (N m n : ℕ) :
    LinearMap.ker (walledBrauerAction R N m n).toLinearMap =
      (LinearMap.ker (permTensorActionAlgHom R N (m + n)).toLinearMap).map
        (partialTransposeGroupAlg R (N : R) m n).toLinearMap := by
  ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker,
    AlgHom.toLinearMap_apply]
  refine ⟨fun hx ↦ ⟨(partialTransposeGroupAlg R (N : R) m n).symm x, ?_, by simp⟩,
    fun ⟨a, ha, hax⟩ ↦
      hax ▸ (walledBrauerAction_partialTransposeGroupAlg_eq_zero_iff R N m n a).mpr ha⟩
  rw [← walledBrauerAction_partialTransposeGroupAlg_eq_zero_iff R N m n]; simpa using hx

theorem ker_permTensorActionAlgHom_eq_image_partialTransposeGroupAlg_symm
    (R : Type*) [CommRing R] (N m n : ℕ) :
    LinearMap.ker (permTensorActionAlgHom R N (m + n)).toLinearMap =
      (LinearMap.ker (walledBrauerAction R N m n).toLinearMap).map
        (partialTransposeGroupAlg R (N : R) m n).symm.toLinearMap := by
  rw [ker_walledBrauerAction_eq_image_partialTransposeGroupAlg, ← Submodule.map_comp,
    show ((partialTransposeGroupAlg R (N : R) m n).symm.toLinearMap).comp
      (partialTransposeGroupAlg R (N : R) m n).toLinearMap = LinearMap.id from by ext x; simp,
    Submodule.map_id]

/-- Linear isomorphism `ker ρ_{N,m,n} ≃ₗ[R] ker ρ_{N,m+n}` via partial-transpose inverse. -/
noncomputable def kerWalledBrauerEquivKerPermAction (R : Type*) [CommRing R] (N m n : ℕ) :
    LinearMap.ker (walledBrauerAction R N m n).toLinearMap ≃ₗ[R]
      LinearMap.ker (permTensorActionAlgHom R N (m + n)).toLinearMap :=
  (partialTransposeGroupAlg R (N : R) m n).symm.ofSubmodules _ _
    (ker_permTensorActionAlgHom_eq_image_partialTransposeGroupAlg_symm R N m n).symm

@[simp] theorem kerWalledBrauerEquivKerPermAction_apply (R : Type*) [CommRing R] (N m n : ℕ)
    (x : LinearMap.ker (walledBrauerAction R N m n).toLinearMap) :
    (kerWalledBrauerEquivKerPermAction R N m n x : MonoidAlgebra R (Equiv.Perm (Fin (m + n)))) =
      (partialTransposeGroupAlg R (N : R) m n).symm x.1 := by rfl
@[simp] theorem kerWalledBrauerEquivKerPermAction_symm_apply (R : Type*) [CommRing R] (N m n : ℕ)
    (a : LinearMap.ker (permTensorActionAlgHom R N (m + n)).toLinearMap) :
    ((kerWalledBrauerEquivKerPermAction R N m n).symm a : walledSubalgebra R (N : R) m n) =
      partialTransposeGroupAlg R (N : R) m n a.1 := by rfl

end KernelRepair

/-! ### 3. General Kernel Dimension Formula and `l = 1, 2` Examples (`L831–878`) -/
section KernelExamples

/-- Over `[Field F] [Algebra ℚ F]`, `dim ker ρ_{N,d} = ∑_{μ ⊢ d, c₁(μ) > N} (dim S^μ)^2`. -/
theorem finrank_ker_permTensorActionAlgHom (F : Type*) [Field F] [Algebra ℚ F] (N d : ℕ) :
    Module.finrank F (LinearMap.ker (permTensorActionAlgHom F N d).toLinearMap) =
      ∑ μ ∈ Finset.univ.filter (fun μ : d.Partition ↦ N < (ofPartition μ).colLen 0),
        Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 := by
  have _ : Module.Finite F (MonoidAlgebra F (Equiv.Perm (Fin d))) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Equiv.Perm (Fin d)) F)
  have hrk := LinearMap.finrank_range_add_finrank_ker (permTensorActionAlgHom F N d).toLinearMap
  have hr : LinearMap.range (permTensorActionAlgHom F N d).toLinearMap =
      (permTensorActionAlgHom F N d).range.toSubmodule := by ext x; simp
  rw [hr, Subalgebra.finrank_toSubmodule, finrank_range_permTensorActionAlgHom,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin d)) F), Fintype.card_perm,
    Fintype.card_fin, ← TauCeti.sum_finrank_spechtModule_sq d,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun μ : d.Partition ↦ (ofPartition μ).colLen 0 ≤ N)] at hrk
  rw [show Finset.univ.filter (fun μ : d.Partition ↦ ¬ (ofPartition μ).colLen 0 ≤ N) =
    Finset.univ.filter (fun μ : d.Partition ↦ N < (ofPartition μ).colLen 0) from
    Finset.filter_congr fun _ _ ↦ not_le] at hrk; omega

/-- Over `[Field F] [Algebra ℚ F]`, `dim ker ρ_{N,m,n} = ∑_{μ ⊢ m+n, c₁(μ) > N} (dim S^μ)^2`. -/
theorem finrank_ker_walledBrauerAction (F : Type*) [Field F] [Algebra ℚ F] (N m n : ℕ) :
    Module.finrank F (LinearMap.ker (walledBrauerAction F N m n).toLinearMap) =
      ∑ μ ∈ Finset.univ.filter (fun μ : (m + n).Partition ↦ N < (ofPartition μ).colLen 0),
        Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 := by
  rw [(kerWalledBrauerEquivKerPermAction F N m n).finrank_eq,
    finrank_ker_permTensorActionAlgHom]

/-- The partition `[2, 1^{d - 2}]` of `d` (conjugate of `[d - 1, 1]`) for `2 ≤ d`. -/
def twoFirstRow (d : ℕ) (hd : 2 ≤ d) : d.Partition :=
  (Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel hd))
    (singletonSecondRow (d - 2))).conjugate
theorem twoFirstRow_def (d : ℕ) (hd : 2 ≤ d) :
    twoFirstRow d hd = (Equiv.cast (congrArg Nat.Partition (Nat.sub_add_cancel hd))
      (singletonSecondRow (d - 2))).conjugate := by rfl
theorem ofPartition_twoFirstRow {d : ℕ} (hd : 2 ≤ d) :
    ofPartition (twoFirstRow d hd) = (ofPartition (singletonSecondRow (d - 2))).transpose := by
  have hc : ∀ {a b} (h : a = b) (q : a.Partition),
      ofPartition (Equiv.cast (congrArg Nat.Partition h) q) = ofPartition q := by
    rintro _ _ rfl _; rfl
  rw [twoFirstRow_def, ofPartition_conjugate, hc (Nat.sub_add_cancel hd)]

private lemma colLen_ones (r : ℕ) : (ofPartition (ones r)).colLen 0 = r := by
  rw [YoungDiagram.colLen_zero_ofPartition, ones_parts, Multiset.card_replicate]
private lemma mem_ones_iff (r : ℕ) (c : ℕ × ℕ) : c ∈ ofPartition (ones r) ↔ c.1 < r ∧ c.2 = 0 := by
  have := YoungDiagram.rowLen_ofPartition_ones_le_one r c.1
  rw [YoungDiagram.mem_iff_lt_rowLen]; refine ⟨fun h ↦ ⟨?_, by omega⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h0 := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < (ofPartition (ones r)).rowLen c.1)
    rwa [YoungDiagram.mem_iff_lt_colLen, colLen_ones] at h0
  · have h0 := YoungDiagram.mem_iff_lt_colLen.mpr (by rw [colLen_ones]; exact h1)
    rw [YoungDiagram.mem_iff_lt_rowLen] at h0; omega
theorem mem_ofPartition_twoFirstRow_iff {r : ℕ} (hr : 2 ≤ r) (c : ℕ × ℕ) :
    c ∈ ofPartition (twoFirstRow r hr) ↔ (c.1 < r - 1 ∧ c.2 = 0) ∨ c = (0, 1) := by
  rw [ofPartition_twoFirstRow, YoungDiagram.mem_transpose, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_ofPartition, sort_parts_singletonSecondRow]
  rcases eq_or_ne c.2 0 with hc2 | hc2
  · simp [hc2, show r - 2 + 1 = r - 1 by omega, Prod.ext_iff]
  · rcases eq_or_ne c.2 1 with hc21 | hc21
    · simp [hc21, Prod.ext_iff]
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [Prod.ext_iff, hc2, hc21]
theorem colLen_zero_ofPartition_twoFirstRow {r : ℕ} (hr : 2 ≤ r) :
    (ofPartition (twoFirstRow r hr)).colLen 0 = r - 1 := by
  refine le_antisymm (Nat.le_of_not_lt fun hlt ↦ ?_) ?_
  · have hm := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    rw [mem_ofPartition_twoFirstRow_iff] at hm; simp only [Prod.ext_iff] at hm; omega
  · have := YoungDiagram.mem_iff_lt_colLen.mp
      ((mem_ofPartition_twoFirstRow_iff hr (r - 2, 0)).mpr (Or.inl ⟨by omega, rfl⟩)); omega
private lemma finrank_specht_ones (d : ℕ) :
    Module.finrank ℚ (spechtModule (R := ℚ) (ones d)) = 1 := by
  rw [finrank_spechtModule]
  exact standardCount_eq_one_of_rowLen_le_one (YoungDiagram.rowLen_ofPartition_ones_le_one d 0)
theorem finrank_spechtModule_twoFirstRow {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℚ (spechtModule (R := ℚ) (twoFirstRow d hd)) = d - 1 := by
  rw [finrank_spechtModule, ofPartition_twoFirstRow, standardCount_transpose,
    ← finrank_spechtModule, finrank_spechtModule_singletonSecondRow]; omega
private lemma yd_eq_ones {μ : YoungDiagram} {r : ℕ} (hc : μ.card = r) (hcol : r ≤ μ.colLen 0) :
    μ = ofPartition (ones r) := by
  have := card_delFirstCol_add_colLen μ
  have hdel : (delFirstCol μ).cells = ∅ :=
    Finset.card_eq_zero.mp (by change (delFirstCol μ).card = 0; omega)
  ext ⟨i, j⟩; change (i, j) ∈ μ ↔ (i, j) ∈ ofPartition (ones r); rw [mem_ones_iff]; cases j with
  | zero => simp only [YoungDiagram.mem_iff_lt_colLen, and_true]; omega
  | succ b => exact ⟨fun h ↦ False.elim (by
      have hm : (i, b) ∈ (delFirstCol μ).cells := mem_delFirstCol.mpr h; simp [hdel] at hm),
      fun ⟨_, h⟩ ↦ by simp at h⟩
private lemma yd_eq_two {μ : YoungDiagram} {r : ℕ}
    (hr : 2 ≤ r) (hc : μ.card = r) (hcol : μ.colLen 0 = r - 1) :
    μ = ofPartition (twoFirstRow r hr) := by
  have := card_delFirstCol_add_colLen μ
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (by change 0 < (delFirstCol μ).card; omega)
  have hdel := yd_eq_ones (by omega) (YoungDiagram.mem_iff_lt_colLen.mp
    ((delFirstCol μ).up_left_mem (Nat.zero_le a) (Nat.zero_le b) hab))
  ext ⟨i, j⟩; change (i, j) ∈ μ ↔ (i, j) ∈ ofPartition (twoFirstRow r hr)
  rw [mem_ofPartition_twoFirstRow_iff hr]; cases j with
  | zero => simp only [YoungDiagram.mem_iff_lt_colLen, hcol, Prod.mk.injEq, and_true]; omega
  | succ b =>
    rw [show (i, b + 1) ∈ μ ↔ (i, b) ∈ delFirstCol μ from (@mem_delFirstCol μ (i, b)).symm,
      hdel, mem_ones_iff]; simp only [Prod.ext_iff]; omega
private lemma yd_eq_ones_or_two {μ : YoungDiagram} {d : ℕ}
    (hc : μ.card = d) (hcol : d - 1 ≤ μ.colLen 0) :
    μ = ofPartition (ones d) ∨ ∃ hd : 2 ≤ d, μ = ofPartition (twoFirstRow d hd) := by
  by_cases h0 : d ≤ μ.colLen 0
  · exact Or.inl (yd_eq_ones hc h0)
  · have hd2 : 2 ≤ d := by
      by_contra hd2; rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · exact h0 (Nat.zero_le _)
      · obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (by change 0 < μ.card; omega)
        have := YoungDiagram.mem_iff_lt_colLen.mp
          (μ.up_left_mem (Nat.zero_le a) (Nat.zero_le b) hab); omega
    have := card_delFirstCol_add_colLen μ; exact Or.inr ⟨hd2, yd_eq_two hd2 hc (by omega)⟩

/-- For `1 ≤ d`, `[1^d]` is the unique partition of `d` with `colLen 0 > d - 1`. -/
theorem partition_colLen_zero_gt_sub_one_iff {d : ℕ} (hd : 1 ≤ d) (μ : d.Partition) :
    d - 1 < (ofPartition μ).colLen 0 ↔ μ = ones d :=
  ⟨fun _ ↦ ofPartition_injective (yd_eq_ones (card_ofPartition μ) (by omega)),
    fun h ↦ by subst h; rw [colLen_ones]; omega⟩

/-- For `2 ≤ d`, `[1^d]` and `[2, 1^{d - 2}]` are the partitions of `d` with `colLen 0 > d - 2`.
-/
theorem partition_colLen_zero_gt_sub_two_iff {d : ℕ} (hd : 2 ≤ d) (μ : d.Partition) :
    d - 2 < (ofPartition μ).colLen 0 ↔ μ = ones d ∨ μ = twoFirstRow d hd := by
  refine ⟨fun _ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;>
    [rw [colLen_ones]; rw [colLen_zero_ofPartition_twoFirstRow]] <;> omega⟩
  rcases yd_eq_ones_or_two (card_ofPartition μ) (by omega) with h1 | ⟨_, h2⟩
  · exact Or.inl (ofPartition_injective h1)
  · exact Or.inr (ofPartition_injective h2)

/-- The Brauer triple `(0, [1^m], [1^n]) ∈ BRT(m, n)`. -/
def exclTripleOnes (m n : ℕ) : BrauerTriple m n where
  k := 0; hk := Nat.zero_le _; pos := ofPartition (ones m); neg := ofPartition (ones n)
  card_pos := card_ofPartition _; card_neg := card_ofPartition _
@[simp] theorem exclTripleOnes_k (m n : ℕ) : (exclTripleOnes m n).k = 0 := by rfl
@[simp] theorem exclTripleOnes_pos (m n : ℕ) :
    (exclTripleOnes m n).pos = ofPartition (ones m) := by rfl
@[simp] theorem exclTripleOnes_neg (m n : ℕ) :
    (exclTripleOnes m n).neg = ofPartition (ones n) := by rfl
@[simp] theorem ht_exclTripleOnes (m n : ℕ) : ht (exclTripleOnes m n) = m + n := by
  rw [ht_def, exclTripleOnes_pos, exclTripleOnes_neg, colLen_ones, colLen_ones]
@[simp] theorem stableDim_exclTripleOnes (m n : ℕ) : stableDim (exclTripleOnes m n) = 1 := by
  rw [stableDim_eq_choose_mul_standardCount, exclTripleOnes_k, exclTripleOnes_pos,
    exclTripleOnes_neg, ← finrank_spechtModule, ← finrank_spechtModule, finrank_specht_ones,
    finrank_specht_ones]; simp

/-- **Example `l = 1` (`L831–845`)**: `(0, [1^m], [1^n])` is the unique `(m + n - 1)`-excluded
triple in `BRT(m, n)` when `1 ≤ m + n`. -/
theorem isExcluded_sub_one_iff {m n : ℕ} (hmn : 1 ≤ m + n) (γ : BrauerTriple m n) :
    IsExcluded (m + n - 1) γ ↔ γ = exclTripleOnes m n := by
  rw [isExcluded_def]; refine ⟨fun hlt ↦ ?_, fun h ↦ by subst h; rw [ht_exclTripleOnes]; omega⟩
  have := ht_add_delFirstCol_cards γ
  have := card_delFirstCol_add_colLen γ.pos; have := card_delFirstCol_add_colLen γ.neg
  have hk0 : γ.k = 0 := by omega
  have hpc : γ.pos.card = m := by rw [γ.card_pos, hk0]; simp
  have hnc : γ.neg.card = n := by rw [γ.card_neg, hk0]; simp
  ext <;> simp [hk0, yd_eq_ones hpc (by omega), yd_eq_ones hnc (by omega)]

theorem not_isMod_sub_one (m n : ℕ) (γ : BrauerTriple m n) : ¬ IsMod m n (m + n - 1) γ := by
  intro h; rw [isMod_def, deltaMod_def, Fintype.card_pos_iff] at h
  rcases h with ⟨hadm, ⟨⟨p, hp⟩⟩⟩; rw [isAdmissiblePath_def] at hp; push Not at hp
  obtain ⟨i, hi⟩ := hp; have := ht_le_sub_two_mul_k (p i)
  by_cases hlast : i = Fin.last (m + n)
  · subst hlast; rw [bratteliPath_apply_last, isAdmissible_toNodeAtEnd] at hi; exact hi hadm
  · rw [isAdmissible_def, not_le] at hi
    have hi_lt : i.1 < m + n :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) fun h ↦ hlast (Fin.ext h)
    omega
theorem deficitDelta_sub_one (m n : ℕ) : deficitDelta m n (m + n - 1) = 0 := by
  rw [deficitDelta_def]; exact Finset.sum_eq_zero fun γ _ ↦ ite_eq_right (not_isMod_sub_one m n γ)

/-- Kernel dimension for `l = 1` (`N = m + n - 1`): `dim ker ρ_{m+n-1, m+n} = 1`. -/
theorem finrank_ker_permAction_sub_one {m n : ℕ} (hmn : 1 ≤ m + n) :
    Module.finrank ℂ
        (LinearMap.ker (permTensorActionAlgHom ℂ (m + n - 1) (m + n)).toLinearMap) = 1 := by
  rw [finrank_ker_permTensorActionAlgHom]
  have hfilt : Finset.univ.filter (fun μ : (m + n).Partition ↦
      m + n - 1 < (ofPartition μ).colLen 0) = {ones (m + n)} := by
    ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      partition_colLen_zero_gt_sub_one_iff hmn]
  rw [hfilt, Finset.sum_singleton, finrank_specht_ones, one_pow]

/-- Kernel dimension for `l = 1` (`N = m + n - 1`): `dim ker ρ_{m+n-1, m, n} = 1`. -/
theorem finrank_ker_walledAction_sub_one {m n : ℕ} (hmn : 1 ≤ m + n) :
    Module.finrank ℂ
        (LinearMap.ker (walledBrauerAction ℂ (m + n - 1) m n).toLinearMap) = 1 := by
  rw [(kerWalledBrauerEquivKerPermAction ℂ (m + n - 1) m n).finrank_eq,
    finrank_ker_permAction_sub_one hmn]

/-- Excluded triple `γ₂ = (0, [2, 1^{m - 2}], [1^n]) ∈ BRT(m, n)` for `2 ≤ m`. -/
def exclTripleHookPos (m n : ℕ) (hm : 2 ≤ m) : BrauerTriple m n where
  k := 0; hk := Nat.zero_le _; pos := ofPartition (twoFirstRow m hm); neg := ofPartition (ones n)
  card_pos := card_ofPartition _; card_neg := card_ofPartition _
/-- Excluded triple `γ₃ = (0, [1^m], [2, 1^{n - 2}]) ∈ BRT(m, n)` for `2 ≤ n`. -/
def exclTripleHookNeg (m n : ℕ) (hn : 2 ≤ n) : BrauerTriple m n where
  k := 0; hk := Nat.zero_le _; pos := ofPartition (ones m); neg := ofPartition (twoFirstRow n hn)
  card_pos := card_ofPartition _; card_neg := card_ofPartition _
/-- Modified triple `γ₄ = (1, [1^{m - 1}], [1^{n - 1}]) ∈ BRT(m, n)` for `1 ≤ m, 1 ≤ n`. -/
def modTripleTwo (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : BrauerTriple m n where
  k := 1; hk := le_min hm hn
  pos := ofPartition (ones (m - 1)); neg := ofPartition (ones (n - 1))
  card_pos := card_ofPartition _; card_neg := card_ofPartition _
@[simp] theorem exclTripleHookPos_k (m n : ℕ) (hm : 2 ≤ m) :
    (exclTripleHookPos m n hm).k = 0 := by rfl
@[simp] theorem exclTripleHookPos_pos (m n : ℕ) (hm : 2 ≤ m) :
    (exclTripleHookPos m n hm).pos = ofPartition (twoFirstRow m hm) := by rfl
@[simp] theorem exclTripleHookPos_neg (m n : ℕ) (hm : 2 ≤ m) :
    (exclTripleHookPos m n hm).neg = ofPartition (ones n) := by rfl
@[simp] theorem exclTripleHookNeg_k (m n : ℕ) (hn : 2 ≤ n) :
    (exclTripleHookNeg m n hn).k = 0 := by rfl
@[simp] theorem exclTripleHookNeg_pos (m n : ℕ) (hn : 2 ≤ n) :
    (exclTripleHookNeg m n hn).pos = ofPartition (ones m) := by rfl
@[simp] theorem exclTripleHookNeg_neg (m n : ℕ) (hn : 2 ≤ n) :
    (exclTripleHookNeg m n hn).neg = ofPartition (twoFirstRow n hn) := by rfl
@[simp] theorem modTripleTwo_k (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (modTripleTwo m n hm hn).k = 1 := by rfl
@[simp] theorem modTripleTwo_pos (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (modTripleTwo m n hm hn).pos = ofPartition (ones (m - 1)) := by rfl
@[simp] theorem modTripleTwo_neg (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (modTripleTwo m n hm hn).neg = ofPartition (ones (n - 1)) := by rfl
@[simp] theorem stableDim_exclTripleHookPos {m n : ℕ} (hm : 2 ≤ m) :
    stableDim (exclTripleHookPos m n hm) = m - 1 := by
  rw [stableDim_eq_choose_mul_standardCount, exclTripleHookPos_k, exclTripleHookPos_pos,
    exclTripleHookPos_neg, ← finrank_spechtModule, ← finrank_spechtModule,
    finrank_spechtModule_twoFirstRow hm, finrank_specht_ones]; simp
@[simp] theorem stableDim_exclTripleHookNeg {m n : ℕ} (hn : 2 ≤ n) :
    stableDim (exclTripleHookNeg m n hn) = n - 1 := by
  rw [stableDim_eq_choose_mul_standardCount, exclTripleHookNeg_k, exclTripleHookNeg_pos,
    exclTripleHookNeg_neg, ← TauCeti.finrank_spechtModule, ← TauCeti.finrank_spechtModule,
    finrank_specht_ones, finrank_spechtModule_twoFirstRow hn]; simp
@[simp] theorem stableDim_modTripleTwo {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    stableDim (modTripleTwo m n hm hn) = m * n := by
  rw [stableDim_eq_choose_mul_standardCount, modTripleTwo_k, modTripleTwo_pos, modTripleTwo_neg,
    ← TauCeti.finrank_spechtModule, ← TauCeti.finrank_spechtModule, finrank_specht_ones,
    finrank_specht_ones]; simp

/-- **Example `l = 2` (`L862–866`)**: for `2 ≤ m` and `2 ≤ n`, `Excl(m, n, m + n - 2)` consists
of `(0, [1^m], [1^n])`, `(0, [2, 1^{m-2}], [1^n])`, and `(0, [1^m], [2, 1^{n-2}])`. -/
theorem isExcluded_sub_two_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (γ : BrauerTriple m n) :
    IsExcluded (m + n - 2) γ ↔
      γ = exclTripleOnes m n ∨ γ = exclTripleHookPos m n hm ∨ γ = exclTripleHookNeg m n hn := by
  rw [isExcluded_def]; refine ⟨fun hlt ↦ ?_, ?_⟩
  · have := ht_add_delFirstCol_cards γ
    have := card_delFirstCol_add_colLen γ.pos; have := card_delFirstCol_add_colLen γ.neg
    have hk0 : γ.k = 0 := by omega
    have hpc : γ.pos.card = m := by rw [γ.card_pos, hk0]; simp
    have hnc : γ.neg.card = n := by rw [γ.card_neg, hk0]; simp
    rcases (by omega : (γ.pos.colLen 0 = m ∧ γ.neg.colLen 0 = n) ∨
        (γ.pos.colLen 0 = m - 1 ∧ γ.neg.colLen 0 = n) ∨
        (γ.pos.colLen 0 = m ∧ γ.neg.colLen 0 = n - 1)) with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · left; ext <;> simp [hk0, yd_eq_ones hpc hp.symm.le, yd_eq_ones hnc hq.symm.le]
    · right; left; ext <;> simp [hk0, yd_eq_two hm hpc hp, yd_eq_ones hnc hq.symm.le]
    · right; right; ext <;> simp [hk0, yd_eq_ones hpc hp.symm.le, yd_eq_two hn hnc hq]
  · rintro (rfl | rfl | rfl)
    · rw [ht_exclTripleOnes]; omega
    · rw [ht_def, exclTripleHookPos_pos, exclTripleHookPos_neg, colLen_zero_ofPartition_twoFirstRow,
        colLen_ones]; omega
    · rw [ht_def, exclTripleHookNeg_pos, exclTripleHookNeg_neg, colLen_ones,
        colLen_zero_ofPartition_twoFirstRow]; omega

private lemma ones_congr {a b : ℕ} (h : a = b) : ofPartition (ones a) = ofPartition (ones b) := by
  subst h; rfl
private lemma ones_le {a b : ℕ} (h : a ≤ b) : ofPartition (ones a) ≤ ofPartition (ones b) :=
  fun _ hc ↦ by rw [mem_ones_iff] at hc ⊢; omega
private lemma colLen_mono {μ ν : YoungDiagram} (h : μ ≤ ν) (j : ℕ) : μ.colLen j ≤ ν.colLen j :=
  Nat.le_of_not_lt fun hlt ↦
    lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (h (YoungDiagram.mem_iff_lt_colLen.mpr hlt)))
private lemma ones_zero_eq_bot : ofPartition (ones 0) = ⊥ := by
  ext c; change c ∈ ofPartition (ones 0) ↔ c ∈ (⊥ : YoungDiagram); rw [mem_ones_iff]; simp
private lemma yd_le_ones {μ : YoungDiagram} {r : ℕ} (hle : μ ≤ ofPartition (ones r)) :
    μ = ofPartition (ones μ.card) := by
  refine yd_eq_ones rfl ?_; have := card_delFirstCol_add_colLen μ
  have hdel : (delFirstCol μ).cells = ∅ := Finset.eq_empty_of_forall_notMem fun ⟨i, j⟩ hm ↦ by
    have := (mem_ones_iff r (i, j + 1)).mp (hle (mem_delFirstCol.mp hm)); omega
  have : (delFirstCol μ).card = 0 := Finset.card_eq_zero.mpr hdel; omega
private lemma yd_le_two_cases {μ : YoungDiagram} {r L : ℕ} (hr : 2 ≤ r)
    (hle : μ ≤ ofPartition (twoFirstRow r hr)) (hc : μ.card = L) :
    ((0, 1) ∉ μ ∧ μ = ofPartition (ones L)) ∨
      ((0, 1) ∈ μ ∧ ∃ h2 : 2 ≤ L, μ = ofPartition (twoFirstRow L h2)) := by
  have := card_delFirstCol_add_colLen μ; by_cases h01 : (0, 1) ∈ μ
  · have hdel : (delFirstCol μ).cells = {(0, 0)} := Finset.ext fun ⟨i, j⟩ ↦ by
      rw [Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact mem_delFirstCol.mpr h01⟩
      have := (mem_ofPartition_twoFirstRow_iff hr _).mp (hle (mem_delFirstCol.mp h))
      simp only [Prod.mk.injEq] at this ⊢; omega
    have : (delFirstCol μ).card = 1 := by change (delFirstCol μ).cells.card = 1; simp [hdel]
    have := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le 1) h01)
    exact Or.inr ⟨h01, by omega, yd_eq_two (by omega) hc (by omega)⟩
  · have hdel : (delFirstCol μ).cells = ∅ := Finset.eq_empty_of_forall_notMem fun ⟨a, b⟩ hm ↦
      h01 (μ.up_left_mem (Nat.zero_le a) (Nat.succ_le_succ (Nat.zero_le b))
        (mem_delFirstCol.mp hm))
    have : (delFirstCol μ).card = 0 := Finset.card_eq_zero.mpr hdel
    exact Or.inl ⟨h01, yd_eq_ones hc (by omega)⟩
private lemma bp_le_m {m n : ℕ} {target : NodeAt m (m + n)} (p : BratteliPath m (m + n) target) :
    ∀ L (hL : L ≤ m),
      (p ⟨L, by omega⟩).k = 0 ∧ (p ⟨L, by omega⟩).neg = ⊥ ∧ (p ⟨L, by omega⟩).pos.card = L := by
  intro L; induction L with
  | zero => intro _; change (p 0).k = 0 ∧ (p 0).neg = ⊥ ∧ (p 0).pos.card = 0; simp
  | succ L ih =>
    intro hL; obtain ⟨hk, hneg, _⟩ := ih (by omega)
    have hedge := bratteliPath_step_edge p ⟨L, by omega⟩
    rw [bratteliEdge_iff_lt (by omega : L < m)] at hedge
    have hk1 : (p ⟨L + 1, by omega⟩).k = 0 := hedge.1.trans hk
    have hpos := (p ⟨L + 1, by omega⟩).card_pos
    simp only [hk1, Nat.min_eq_left hL, Nat.sub_zero] at hpos
    exact ⟨hk1, hedge.2.1.trans hneg, hpos⟩
private lemma bp_mono {m n : ℕ} {target : NodeAt m (m + n)} (p : BratteliPath m (m + n) target)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m + n) : (p ⟨a, by omega⟩).k ≤ (p ⟨b, by omega⟩).k ∧
      (b ≤ m → (p ⟨a, by omega⟩).pos ≤ (p ⟨b, by omega⟩).pos) ∧
      (m ≤ a → (p ⟨a, by omega⟩).neg ≤ (p ⟨b, by omega⟩).neg) ∧ (m ≤ a →
        (p ⟨a, by omega⟩).k = (p ⟨b, by omega⟩).k → (p ⟨a, by omega⟩).pos = (p ⟨b, by omega⟩).pos)
    := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d with
  | zero => exact ⟨le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ rfl⟩
  | succ d ih =>
    obtain ⟨ihk, ihp, ihn, ihpe⟩ := ih (Nat.le_add_right a d) (by omega)
    have hE : BratteliEdge m (a + d) (p ⟨a + d, by omega⟩) (p ⟨a + d + 1, by omega⟩) :=
      bratteliPath_step_edge p ⟨a + d, by omega⟩
    rw [show (⟨a + (d + 1), by omega⟩ : Fin (m + n + 1)) = ⟨a + d + 1, by omega⟩ from
      Fin.ext (Nat.add_assoc a d 1).symm]
    refine ⟨ihk.trans (k_le_of_bratteliEdge hE), fun hm ↦ ?_, fun hma ↦ ?_, fun hma _ ↦ ?_⟩
    · rw [bratteliEdge_iff_lt (by omega : a + d < m)] at hE; exact (ihp (by omega)).trans hE.2.2.1
    · rw [bratteliEdge_iff_ge (by omega : m ≤ a + d)] at hE
      rcases hE with ⟨_, _, hle, _⟩ | ⟨_, hneg, _⟩ <;>
        [exact (ihn hma).trans hle; exact (ihn hma).trans (le_of_eq hneg.symm)]
    · have := k_le_of_bratteliEdge hE; rw [bratteliEdge_iff_ge (by omega : m ≤ a + d)] at hE
      rcases hE with ⟨_, hpos, _⟩ | ⟨hk1, _⟩
      · exact (ihpe hma (by omega)).trans hpos.symm
      · omega
private lemma bp_ge_m {m n : ℕ} {target : NodeAt m (m + n)}
    (htk : target.k = 1) (p : BratteliPath m (m + n) target) :
    ∃ j₀ : Fin n, (∀ j (hj : j ≤ n), (p ⟨m + j, by omega⟩).k = (if j ≤ j₀.1 then 0 else 1) ∧
      (p ⟨m + j, by omega⟩).pos = (if j ≤ j₀.1 then (p ⟨m, by omega⟩).pos else target.pos) ∧
      (p ⟨m + j, by omega⟩).neg ≤ target.neg) ∧ target.pos ≤ (p ⟨m, by omega⟩).pos := by
  classical
  have hk_last : (p (Fin.last (m + n))).k = 1 := by rw [bratteliPath_apply_last, htk]
  have hEx : ∃ j, ∃ hj : j ≤ n, (p ⟨m + j, by omega⟩).k = 1 := ⟨n, le_rfl, hk_last⟩
  let j₁ := Nat.find hEx; obtain ⟨hj₁_le, hj₁_eq⟩ := Nat.find_spec hEx
  have hj₁_k : (p ⟨m + j₁, by omega⟩).k = 1 := hj₁_eq
  have hm0 : (p ⟨m, by omega⟩).k = 0 := (bp_le_m p m le_rfl).1
  have hj₁_pos : 0 < j₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    have : (⟨m, by omega⟩ : Fin (m + n + 1)) = ⟨m + j₁, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this, hj₁_k] at hm0; omega
  let j₀ : Fin n := ⟨j₁ - 1, by omega⟩; have hj₀_val : j₀.1 = j₁ - 1 := rfl
  have hfin1 : (⟨m + j₀.1 + 1, by omega⟩ : Fin (m + n + 1)) = ⟨m + j₁, by omega⟩ :=
    Fin.ext (by change m + (j₁ - 1) + 1 = m + j₁; omega)
  have hj₀_1 : (p ⟨m + j₀.1 + 1, by omega⟩).k = 1 := by rwa [hfin1]
  have hlast : (⟨m + n, by omega⟩ : Fin (m + n + 1)) = Fin.last (m + n) := rfl
  have hk_val : ∀ j (hj : j ≤ n), (p ⟨m + j, by omega⟩).k = if j ≤ j₀.1 then 0 else 1 :=
    fun j hj ↦ by
      have hle := (bp_mono p (by omega : m + j ≤ m + n) le_rfl).1; rw [hlast, hk_last] at hle
      split_ifs with h
      · by_contra hne; exact Nat.find_min hEx (by rw [hj₀_val] at h; omega) ⟨hj, by omega⟩
      · have hlt' : j₁ - 1 < j := by rw [← hj₀_val]; exact Nat.lt_of_not_ge h
        have hj' : j₁ ≤ j := by omega
        have hge := (bp_mono p (by omega : m + j₁ ≤ m + j) (by omega)).1; rw [hj₁_k] at hge; omega
  have hk0 : (p ⟨m + j₀.1, by omega⟩).k = 0 := by rw [hk_val j₀.1 (by omega), ite_eq_left le_rfl]
  have hpos_m_j0 :=
    (bp_mono p (Nat.le_add_right m j₀.1) (by omega)).2.2.2 le_rfl (hm0.trans hk0.symm)
  have hpos_j01_n : (p ⟨m + j₀.1 + 1, by omega⟩).pos = target.pos := by
    have h := (bp_mono p (by omega : m + j₀.1 + 1 ≤ m + n) le_rfl).2.2.2 (by omega)
      (hj₀_1.trans hk_last.symm)
    rwa [hlast, bratteliPath_apply_last] at h
  have hdrop : (p ⟨m + j₀.1 + 1, by omega⟩).pos ≤ (p ⟨m + j₀.1, by omega⟩).pos := by
    have hE : BratteliEdge m (m + j₀.1) (p ⟨m + j₀.1, by omega⟩) (p ⟨m + j₀.1 + 1, by omega⟩) :=
      bratteliPath_step_edge p ⟨m + j₀.1, by omega⟩
    rw [bratteliEdge_iff_ge (Nat.le_add_right m j₀.1)] at hE
    rcases hE with ⟨hk, _⟩ | ⟨_, _, hle, _⟩ <;> [omega; exact hle]
  refine ⟨j₀, fun j hj ↦ ⟨hk_val j hj, ?_, ?_⟩, hpos_j01_n ▸ hpos_m_j0 ▸ hdrop⟩
  · split_ifs with h
    · exact ((bp_mono p (Nat.le_add_right m j) (by omega)).2.2.2 le_rfl
        (by rw [hm0, hk_val j hj, ite_eq_left h])).symm
    · have hj' : m + j₀.1 + 1 ≤ m + j := by have : j₀.1 < j := Nat.lt_of_not_ge h; omega
      exact ((bp_mono p hj' (by omega)).2.2.2 (by omega)
        (by rw [hj₀_1, hk_val j hj, ite_eq_right h])).symm.trans hpos_j01_n
  · have hm := (bp_mono p (by omega : m + j ≤ m + n) le_rfl).2.2.1 (Nat.le_add_right m j)
    rwa [hlast, bratteliPath_apply_last] at hm
private def modPos (m : ℕ) (i₀ : Fin m) (L : ℕ) : YoungDiagram :=
  if h : i₀.1 = 0 ∨ L ≤ i₀.1 then ofPartition (ones L) else ofPartition (twoFirstRow L (by omega))
private lemma modPos_card (m : ℕ) (i₀ : Fin m) (L : ℕ) : (modPos m i₀ L).card = L := by
  dsimp only [modPos]; split_ifs <;> simp [card_ofPartition]
private lemma modPos_colLen (m : ℕ) (i₀ : Fin m) (L : ℕ) :
    (modPos m i₀ L).colLen 0 = if i₀.1 = 0 ∨ L ≤ i₀.1 then L else L - 1 := by
  dsimp only [modPos]; split_ifs <;>
    [exact colLen_ones L; exact colLen_zero_ofPartition_twoFirstRow (by omega)]
private lemma modPos_le_succ (m : ℕ) (i₀ : Fin m) (L : ℕ) :
    modPos m i₀ L ≤ modPos m i₀ (L + 1) := by
  dsimp only [modPos]; split_ifs with h1 h2 h2
  · exact ones_le (Nat.le_succ L)
  · exact fun c hc ↦ by
      rw [mem_ones_iff] at hc; rw [mem_ofPartition_twoFirstRow_iff]; exact Or.inl ⟨by omega, hc.2⟩
  · omega
  · exact fun c hc ↦ by
      rw [mem_ofPartition_twoFirstRow_iff] at hc ⊢
      rcases hc with ⟨_, h2⟩ | h0 <;> [exact Or.inl ⟨by omega, h2⟩; exact Or.inr h0]
private def modNode (m : ℕ) (hm : 1 ≤ m) (i₀ : Fin m) (j₀ L : ℕ) : NodeAt m L where
  k := if L ≤ m + j₀ then 0 else 1
  hk := by split_ifs <;> [exact Nat.zero_le _; exact le_min (le_min (by omega) hm) (by omega)]
  pos := if L ≤ m + j₀ then modPos m i₀ (min L m) else ofPartition (ones (m - 1))
  neg := ofPartition (ones (L - m - if L ≤ m + j₀ then 0 else 1))
  card_pos := by split_ifs <;> simp only [modPos_card, card_ofPartition] <;> omega
  card_neg := by rw [card_ofPartition]
private def mPath (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (ij : Fin m × Fin n) :
    BratteliPath m (m + n) (toNodeAtEnd m n (modTripleTwo m n hm hn)) where
  toFun L := modNode m hm ij.1 ij.2.1 L.1
  apply_zero' := by
    apply BrauerTriple.ext <;> dsimp only [modNode]
    · simp
    · conv_lhs => rw [Fin.val_zero, ite_eq_left (Nat.zero_le _), Nat.zero_min]
      rw [rootNode_pos]; dsimp only [modPos]; rw [dite_eq_left (Or.inr (Nat.zero_le _))]
      exact ones_zero_eq_bot
    · rw [rootNode_neg, ← ones_zero_eq_bot]; exact ones_congr (by simp)
  apply_last' := by
    have hnj : ¬ m + n ≤ m + ij.2.1 := by omega
    apply BrauerTriple.ext
    · simp [modNode, hnj]
    · simp [modNode, hnj]
    · rw [toNodeAtEnd_neg, modTripleTwo_neg]; dsimp only [modNode]
      exact ones_congr (by rw [Fin.val_last, ite_eq_right hnj]; omega)
  step_edge' i := by
    by_cases him : i.1 < m
    · rw [bratteliEdge_iff_lt him]
      have ⟨h0, h1⟩ : i.1 ≤ m + ij.2.1 ∧ i.1 + 1 ≤ m + ij.2.1 := by omega
      refine ⟨by simp [modNode, h0, h1], ?_, ?_, ?_⟩
      · dsimp only [modNode, Fin.val_castSucc, Fin.val_succ]; rw [ite_eq_left h1, ite_eq_left h0]
        exact ones_congr (by omega)
      · simp only [modNode, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceIte,
          show min i.1 m = i.1 by omega, show min (i.1 + 1) m = i.1 + 1 by omega]
        exact modPos_le_succ m ij.1 i.1
      · simp [modNode, h0, h1, modPos_card, show min i.1 m = i.1 by omega,
          show min (i.1 + 1) m = i.1 + 1 by omega]
    · rw [bratteliEdge_iff_ge (Nat.not_lt.mp him)]
      by_cases hdrop : i.1 = m + ij.2.1
      · right; have ⟨h0, h1⟩ : i.1 ≤ m + ij.2.1 ∧ ¬ i.1 + 1 ≤ m + ij.2.1 := by omega
        refine ⟨by simp [modNode, h0, h1], ?_, ?_, ?_⟩
        · dsimp only [modNode, Fin.val_castSucc, Fin.val_succ]; rw [ite_eq_right h1, ite_eq_left h0]
          exact ones_congr (by omega)
        · dsimp only [modNode, Fin.val_castSucc, Fin.val_succ]
          rw [ite_eq_right h1, ite_eq_left h0, show min i.1 m = m by omega]; dsimp only [modPos]
          split_ifs
          · exact ones_le (Nat.sub_le m 1)
          · exact fun c hc ↦ by
              rw [mem_ones_iff] at hc; rw [mem_ofPartition_twoFirstRow_iff]
              exact Or.inl ⟨hc.1, hc.2⟩
        · simp only [modNode, Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceIte, modPos_card,
            card_ofPartition]; omega
      · left; have hiff : i.1 ≤ m + ij.2.1 ↔ i.1 + 1 ≤ m + ij.2.1 := by omega
        refine ⟨by simp [modNode, hiff],
          by simp [modNode, hiff, show min i.1 m = m by omega, show min (i.1 + 1) m = m by omega],
          ?_, ?_⟩
        · simp only [modNode, Fin.val_castSucc, Fin.val_succ, hiff]
          exact ones_le (by split_ifs <;> omega)
        · simp only [modNode, Fin.val_castSucc, Fin.val_succ, hiff, card_ofPartition]
          split_ifs <;> omega
private lemma mPath_apply (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (ij : Fin m × Fin n)
    (L : Fin (m + n + 1)) : mPath m n hm hn ij L = modNode m hm ij.1 ij.2.1 L.1 := rfl
private lemma mPath_bijective (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Function.Bijective (mPath m n hm hn) := by
  constructor
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hj_le : ∀ {i₁' i₂' : Fin m} {a b : Fin n},
        mPath m n hm hn (i₁', a) = mPath m n hm hn (i₂', b) → a.1 ≤ b.1 := fun {i₁' i₂' a b} h ↦
      by_contra fun hlt ↦ by
        have h' := congrArg (fun q : BratteliPath m (m + n) _ ↦ (q ⟨m + b.1 + 1, by omega⟩).k) h
        simp only [mPath_apply, modNode] at h'
        rw [ite_eq_left (by omega), ite_eq_right (by omega)] at h'; omega
    have hj : j₁ = j₂ := Fin.ext (le_antisymm (hj_le heq) (hj_le heq.symm))
    have hcol : ∀ L (hL : L ≤ m),
        (modPos m i₁ L).colLen 0 = (modPos m i₂ L).colLen 0 := fun L hL ↦ by
      have h := congrArg (fun q : BratteliPath m (m + n) _ ↦ (q ⟨L, by omega⟩).pos) heq
      simp only [mPath_apply, modNode, ite_eq_left (by omega : L ≤ m + j₁.1),
        ite_eq_left (by omega : L ≤ m + j₂.1), min_eq_left hL] at h
      exact congrArg (fun μ : YoungDiagram ↦ μ.colLen 0) h
    have hi_le : ∀ {a b : Fin m},
        (∀ L (hL : L ≤ m), (modPos m a L).colLen 0 = (modPos m b L).colLen 0) → ¬ a.1 < b.1 :=
      fun {a b} hc hlt ↦ by
        rcases Nat.eq_zero_or_pos a.1 with ha0 | ha0
        · have h := hc m le_rfl; simp only [modPos_colLen] at h; split_ifs at h <;> omega
        · have h := hc (a.1 + 1) (by omega); simp only [modPos_colLen] at h
          split_ifs at h <;> omega
    exact Prod.ext (Fin.ext <| by_contra fun hne ↦
      (Nat.lt_or_gt_of_ne hne).elim (hi_le hcol) (hi_le fun L hL ↦ (hcol L hL).symm)) hj
  · intro p; obtain ⟨j₀, hprops⟩ := bp_ge_m (toNodeAtEnd_k m n _) p
    have hpm_card : (p ⟨m, by omega⟩).pos.card = m := (bp_le_m p m le_rfl).2.2
    have hm_col : m - 1 ≤ (p ⟨m, by omega⟩).pos.colLen 0 := by
      have h := colLen_mono hprops.2 0; rwa [toNodeAtEnd_pos, modTripleTwo_pos, colLen_ones] at h
    have hex_i : ∃ i₀ : Fin m, ∀ L (hL : L ≤ m), (p ⟨L, by omega⟩).pos = modPos m i₀ L := by
      rcases yd_eq_ones_or_two hpm_card hm_col with hones | ⟨hm2, hhook⟩
      · refine ⟨⟨0, hm⟩, fun L hL ↦ ?_⟩; dsimp only [modPos]; rw [dite_eq_left (Or.inl rfl)]
        rw [yd_le_ones ((bp_mono p hL (by omega)).2.1 le_rfl |>.trans_eq hones),
          (bp_le_m p L hL).2.2]
      · classical
        have hEx : ∃ L, ∃ hL : L ≤ m, (0, 1) ∈ (p ⟨L, by omega⟩).pos :=
          ⟨m, le_rfl, by rw [hhook, mem_ofPartition_twoFirstRow_iff]; exact Or.inr rfl⟩
        let L₀ := Nat.find hEx; obtain ⟨hL₀_le, hL₀_mem⟩ := Nat.find_spec hEx
        have hL₀_ge2 : 2 ≤ L₀ := by
          rcases yd_le_two_cases hm2 ((bp_mono p hL₀_le (by omega)).2.1 le_rfl |>.trans_eq hhook)
            (bp_le_m p L₀ hL₀_le).2.2 with ⟨hnot, _⟩ | ⟨_, h2, _⟩ <;>
            [exact False.elim (hnot hL₀_mem); exact h2]
        refine ⟨⟨L₀ - 1, by omega⟩, fun L hL ↦ ?_⟩
        have hle_m := (bp_mono p hL (by omega)).2.1 le_rfl |>.trans_eq hhook
        rcases yd_le_two_cases hm2 hle_m (bp_le_m p L hL).2.2 with ⟨hnot, hones⟩ | ⟨hin, _, htwo⟩
        · have hL_lt : L < L₀ := by_contra fun hge ↦ hnot
            ((bp_mono p (by omega : L₀ ≤ L) (by omega)).2.1 hL hL₀_mem)
          dsimp only [modPos]; rw [dite_eq_left (Or.inr (by omega))]; exact hones
        · have hL_ge : L₀ ≤ L := by_contra fun hlt ↦
            Nat.find_min hEx (Nat.lt_of_not_ge hlt) ⟨hL, hin⟩
          dsimp only [modPos]; rw [dite_eq_right (by omega)]; exact htwo
    obtain ⟨i₀, hi₀⟩ := hex_i; refine ⟨(i₀, j₀), DFunLike.coe_injective (funext fun L ↦ ?_)⟩
    rw [mPath_apply]; by_cases hLm : L.1 ≤ m
    · refine BrauerTriple.ext ?_ ?_ ?_ <;> dsimp only [modNode]
      · rw [ite_eq_left (by omega)]; exact (bp_le_m p L.1 hLm).1.symm
      · rw [ite_eq_left (by omega)]; conv_lhs => rw [min_eq_left hLm]
        exact (hi₀ L.1 hLm).symm
      · rw [(bp_le_m p L.1 hLm).2.1, ← ones_zero_eq_bot]
        exact ones_congr (by rw [ite_eq_left (by omega)]; omega)
    · obtain ⟨hkL, hpL, hnL⟩ := hprops.1 (L.1 - m) (by omega)
      have hLeq : (⟨m + (L.1 - m), by omega⟩ : Fin (m + n + 1)) = L :=
        Fin.ext (Nat.add_sub_of_le (by omega))
      rw [hLeq] at hkL hpL hnL; have hcard := (p L).card_neg; rw [hkL] at hcard
      refine BrauerTriple.ext ?_ ?_ ?_ <;> dsimp only [modNode]
      · rw [hkL]; split_ifs <;> first | rfl | omega
      · by_cases hJ : L.1 ≤ m + j₀.1
        · rw [ite_eq_left hJ]; conv_lhs => rw [min_eq_right (by omega : m ≤ L.1)]
          rw [hpL, ite_eq_left (by omega), hi₀ m le_rfl]
        · rw [ite_eq_right hJ, hpL, ite_eq_right (by omega), toNodeAtEnd_pos, modTripleTwo_pos]
      · have hnL' : (p L).neg ≤ ofPartition (ones (n - 1)) := by simpa [modTripleTwo] using hnL
        rw [yd_le_ones hnL']; apply ones_congr; split_ifs at hcard ⊢ <;> omega
private lemma ht_modNode {m : ℕ} (hm : 1 ≤ m) (i₀ : Fin m) (j₀ L : ℕ) :
    ht (modNode m hm i₀ j₀ L) = if L ≤ m + j₀ then
      (if i₀.1 = 0 ∨ min L m ≤ i₀.1 then min L m else min L m - 1) + (L - m) else L - 2 := by
  rw [ht_def]; dsimp only [modNode]; rw [colLen_ones]
  by_cases h1 : L ≤ m + j₀
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1, modPos_colLen]; split_ifs <;> omega
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, colLen_ones]; omega
private lemma not_isAdm_mPath_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ij : Fin m × Fin n) :
    ¬ IsAdmissiblePath (m + n - 2) (mPath m n hm hn ij) ↔ ij.1.1 = 0 ∧ ij.2.1 = n - 1 := by
  rw [isAdmissiblePath_def]; push Not
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨hi0, hj0⟩ ↦ ⟨⟨m + n - 1, by omega⟩, ?_⟩⟩
  · rw [isAdmissible_def, not_le, mPath_apply] at hL
    have : L.1 ≤ m + n := Nat.lt_succ_iff.mp L.2; rw [ht_modNode] at hL; split_ifs at hL <;> omega
  · rw [isAdmissible_def, not_le, mPath_apply, ht_modNode]; dsimp only; split_ifs <;> omega

/-- For `l = 2` (`1 ≤ m, 1 ≤ n`), `pathCount (1, [1^{m-1}], [1^{n-1}]) = m * n`. -/
theorem pathCount_modTripleTwo {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    pathCount m (m + n) (toNodeAtEnd m n (modTripleTwo m n hm hn)) = m * n := by
  let e := Equiv.ofBijective _ (mPath_bijective m n hm hn)
  rw [pathCount_def, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- For `l = 2` (`1 ≤ m, 1 ≤ n`, `N = m + n - 2`), `deltaMod (1, [1^{m-1}], [1^{n-1}]) = 1`. -/
theorem deltaMod_modTripleTwo {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    deltaMod m n (m + n - 2) (modTripleTwo m n hm hn) = 1 := by
  rw [deltaMod_def]; let e := Equiv.ofBijective _ (mPath_bijective m n hm hn)
  have heq : { p // ¬ IsAdmissiblePath (m + n - 2) p } ≃
      { ij : Fin m × Fin n // ij.1.1 = 0 ∧ ij.2.1 = n - 1 } :=
    Equiv.subtypeEquiv e.symm fun p ↦ by
      obtain ⟨ij, rfl⟩ := e.surjective p; rw [e.symm_apply_apply]
      exact not_isAdm_mPath_iff hm hn ij
  rw [Fintype.card_congr heq, Fintype.card_eq_one_iff]
  exact ⟨⟨(⟨0, hm⟩, ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩), rfl, rfl⟩,
    fun ⟨⟨_, _⟩, ha, hb⟩ ↦ Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb))⟩

/-- For `l = 2`, `\widehat{d}_{m,n,m+n-2}(1, [1^{m-1}], [1^{n-1}]) = m * n - 1`. -/
theorem admissiblePathCount_modTripleTwo {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    admissiblePathCount m n (m + n - 2) (modTripleTwo m n hm hn) = m * n - 1 := by
  have h := admissiblePathCount_add_deltaMod m n (m + n - 2) (modTripleTwo m n hm hn)
  rw [deltaMod_modTripleTwo hm hn, pathCount_modTripleTwo hm hn] at h; omega

/-- **Example `l = 2` (`L867–871`)**: `(1, [1^{m - 1}], [1^{n - 1}])` is the unique modified
triple in `Mod(m, n, m + n - 2)` for `1 ≤ m` and `1 ≤ n`. -/
theorem isMod_sub_two_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (γ : BrauerTriple m n) :
    IsMod m n (m + n - 2) γ ↔ γ = modTripleTwo m n hm hn := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isMod_def, deltaMod_def, Fintype.card_pos_iff] at h
    rcases h with ⟨hadm, ⟨⟨p, hp⟩⟩⟩; rw [isAdmissiblePath_def] at hp; push Not at hp
    obtain ⟨L, hL⟩ := hp
    have hL_ne : L ≠ Fin.last (m + n) := fun heq ↦ by
      subst heq; rw [bratteliPath_apply_last, isAdmissible_toNodeAtEnd] at hL; exact hL hadm
    rw [isAdmissible_def, not_le] at hL; have := ht_le_sub_two_mul_k (p L)
    have hL_lt : L.1 < m + n :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp L.2) fun h ↦ hL_ne (Fin.ext h)
    have ⟨hk0, hht, hLv⟩ : (p L).k = 0 ∧ ht (p L) = m + n - 1 ∧ L.1 = m + n - 1 := by omega
    let L' : Fin (m + n) := ⟨m + n - 1, by omega⟩
    have hfin : ∀ {i j : Fin (m + n + 1)}, i = j →
        (p i).k = (p j).k ∧ (p i).pos = (p j).pos ∧ (p i).neg = (p j).neg := by
      rintro _ _ rfl; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hsk, hsp, hsn⟩ := hfin (Fin.ext (by dsimp [L']; omega) : L'.succ = Fin.last (m + n))
    obtain ⟨hck, hcp, hcn⟩ := hfin (Fin.ext hLv.symm : L'.castSucc = L)
    simp only [bratteliPath_apply_last, toNodeAtEnd_k, toNodeAtEnd_pos] at hsk hsp
    rw [bratteliPath_apply_last, toNodeAtEnd_neg] at hsn
    have hedge := bratteliPath_step_edge p L'
    rw [bratteliEdge_iff_ge (by dsimp [L']; omega), hsk, hsp, hsn, hck, hcp, hcn] at hedge
    rcases hedge with ⟨_, hpos_eq, hneg_le, _⟩ | ⟨hk_eq, hneg_eq, hpos_le, _⟩
    · exfalso; have hcol := colLen_mono hneg_le 0
      rw [ht_def] at hht; rw [isAdmissible_def, ht_def] at hadm; rw [hpos_eq] at hadm; omega
    · have hcards := ht_add_delFirstCol_cards (p L)
      have hLmin : min L.1 m + (L.1 - m) = m + n - 1 := by omega
      rw [hLmin, hht, hk0] at hcards
      have := card_delFirstCol_add_colLen (p L).pos; have := card_delFirstCol_add_colLen (p L).neg
      have hLpos := yd_eq_ones rfl (by omega : _ ≤ (p L).pos.colLen 0)
      have hLneg := yd_eq_ones rfl (by omega : _ ≤ (p L).neg.colLen 0)
      have hgk : γ.k = 1 := by omega
      have hgp : γ.pos = ofPartition (ones (m - 1)) := by
        rw [hLpos] at hpos_le; rw [yd_le_ones hpos_le, γ.card_pos, hgk]
      have hgn : γ.neg = ofPartition (ones (n - 1)) := by
        rw [hLneg] at hneg_eq
        have hcn : (p L).neg.card = n - 1 := by
          have := congrArg YoungDiagram.card hneg_eq
          rw [card_ofPartition, γ.card_neg, hgk] at this; exact this.symm
        rwa [hcn] at hneg_eq
      ext <;> simp [hgk, hgp, hgn]
  · subst h; rw [isMod_def]; refine ⟨?_, by rw [deltaMod_modTripleTwo hm hn]; exact zero_lt_one⟩
    rw [isAdmissible_def, ht_def, modTripleTwo_pos, modTripleTwo_neg, colLen_ones, colLen_ones]
    omega

/-- For `l = 2` (`1 ≤ m, 1 ≤ n`), `Δ(m, n; m + n - 2) = 2mn - 1`. -/
theorem deficitDelta_sub_two {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    deficitDelta m n (m + n - 2) = 2 * m * n - 1 := by
  rw [deficitDelta_def, Finset.sum_eq_single (modTripleTwo m n hm hn)]
  · rw [ite_eq_left ((isMod_sub_two_iff hm hn _).mpr rfl), stableDim_modTripleTwo,
      deltaMod_modTripleTwo hm hn]
    have ⟨h1, h2, h3⟩ : 1 ≤ m * n ∧ (m * n - 1) ^ 2 ≤ (m * n) ^ 2 ∧ 1 ≤ 2 * m * n :=
      ⟨Nat.mul_pos hm hn, Nat.pow_le_pow_left (Nat.sub_le _ 1) 2, by nlinarith⟩
    zify [h1, h2, h3]; ring
  · intro γ _ hne; exact ite_eq_right (by rw [isMod_sub_two_iff hm hn]; exact hne)
  · intro h; exact False.elim (h (Finset.mem_univ _))

open TauCeti MixedTensor

/-- Kernel dimension for `l = 2` (`N = m + n - 2`): `dim ker ρ_{m+n-2, m+n} = (m + n - 1)^2 + 1`.
-/
theorem finrank_ker_permAction_sub_two {m n : ℕ} (hmn : 2 ≤ m + n) :
    Module.finrank ℂ
        (LinearMap.ker (permTensorActionAlgHom ℂ (m + n - 2) (m + n)).toLinearMap) =
      (m + n - 1) ^ 2 + 1 := by
  rw [finrank_ker_permTensorActionAlgHom]
  have hne : ones (m + n) ≠ twoFirstRow (m + n) hmn := fun heq ↦ by
    have hc := congrArg (fun μ : (m + n).Partition ↦ (ofPartition μ).colLen 0) heq
    rw [colLen_ones, colLen_zero_ofPartition_twoFirstRow hmn] at hc; omega
  have hfilt : Finset.univ.filter (fun μ : (m + n).Partition ↦
      m + n - 2 < (ofPartition μ).colLen 0) = {ones (m + n), twoFirstRow (m + n) hmn} := by
    ext μ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, partition_colLen_zero_gt_sub_two_iff hmn]
  rw [hfilt, Finset.sum_pair hne, finrank_specht_ones, finrank_spechtModule_twoFirstRow hmn]; ring

/-- Kernel dimension for `l = 2` (`N = m + n - 2`): `dim ker ρ_{m+n-2, m, n} = (m + n - 1)^2 + 1`.
-/
theorem finrank_ker_walledAction_sub_two {m n : ℕ} (hmn : 2 ≤ m + n) :
    Module.finrank ℂ
        (LinearMap.ker (walledBrauerAction ℂ (m + n - 2) m n).toLinearMap) =
      (m + n - 1) ^ 2 + 1 := by
  rw [(kerWalledBrauerEquivKerPermAction ℂ (m + n - 2) m n).finrank_eq,
    finrank_ker_permAction_sub_two hmn]

/-- **Kernel dimension balance for `l = 2` (`L877`)**: the sum of squared dimensions of the three
excluded triples plus the modification deficit `2mn - 1` equals `dim ker ρ_{m+n-2, m, n}`. -/
theorem kernel_dim_balance_sub_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    stableDim (exclTripleOnes m n) ^ 2 + stableDim (exclTripleHookPos m n hm) ^ 2 +
        stableDim (exclTripleHookNeg m n hn) ^ 2 + deficitDelta m n (m + n - 2) =
      Module.finrank ℂ (LinearMap.ker (walledBrauerAction ℂ (m + n - 2) m n).toLinearMap) := by
  rw [stableDim_exclTripleOnes, stableDim_exclTripleHookPos, stableDim_exclTripleHookNeg,
    deficitDelta_sub_two (by omega) (by omega), finrank_ker_walledAction_sub_two (by omega)]
  have ⟨h1, h2, h3, h4⟩ : 1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ 2 * m * n ∧ 1 ≤ m + n :=
    ⟨by omega, by omega, by nlinarith, by omega⟩
  zify [h1, h2, h3, h4]; ring

end KernelExamples
end Papers.arxiv_2509_04234
