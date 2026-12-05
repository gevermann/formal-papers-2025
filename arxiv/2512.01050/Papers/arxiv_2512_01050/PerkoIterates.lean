module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamanth Sreekanth, "Contraction Mapping:
   Case Studies", arXiv:2512.01050 (v1), https://arxiv.org/abs/2512.01050v1. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see Section 4(b) of
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2512_01050.PerkoHolderBounds

/-!
# Perko's Contraction Operators and Uniform Conjugacy Limit

This module formalizes the contraction-mapping limit of Perko's successive approximations from
Section 2 of Shamanth Sreekanth, *"Contraction Mapping: Case Studies"* (`arXiv:2512.01050v1`),
constructing the bounded continuous displacements `perkoPsiDisp` and `perkoPhiDisp`, proving
global uniform convergence `(Φ_k, Ψ_k) ⇒ perkoHomeomorph`, and identifying `perkoHomeomorph`
with `(hartmanGrobmanHomeomorph ...).symm`.

## Main declarations

* **Product pairing and unstable contraction limit**:
  `bcfProdMk`, `bcfProdMk_def`, `bcfProdMk_apply`, `perkoPsiOp`, `perkoPsiOp_apply`,
  `contractingWith_perkoPsiOp`, `perkoPsiIter_eq_add_iterate_zero`, `perkoPsiDisp`,
  `perkoPsiDisp_def`, `perkoPsi`, `perkoPsi_def`, `perkoPsi_apply`,
  `tendstoUniformly_perkoPsiIter`, `perkoPsi_nonlinearSplitMap`.
* **Stable contraction limit**:
  `perkoPhiOp`, `perkoPhiOp_apply`, `contractingWith_perkoPhiOp`,
  `perkoPhiIter_eq_add_iterate_zero`, `perkoPhiDisp`, `perkoPhiDisp_def`, `perkoPhi`,
  `perkoPhi_def`, `perkoPhi_apply`, `tendstoUniformly_perkoPhiIter`,
  `perkoPhi_nonlinearSplitMap`.
* **Global conjugating homeomorphism and uniqueness identification**:
  `perkoDisp_eq_hartmanGrobmanSymmDisp`, `perkoHomeomorph`, `perkoHomeomorph_apply`,
  `perkoHomeomorph_eq_hartmanGrobmanHomeomorph_symm`, `perkoHomeomorph_zero`,
  `perkoHomeomorph_conj`, `tendstoUniformly_perkoHomeomorph`.

## Source correspondence

Corresponds to `arXiv:2512.01050v1`, Section 2 (`ContractionMapping-2.tex`, lines 708–720):
- Uniform convergence of `(Φ_k, Ψ_k)` to the conjugating homeomorphism `H = (Φ, Ψ)` satisfying
  `H ∘ T = L ∘ H` and `H(0) = 0`: `bcfProdMk`, `perkoPsiOp`, `contractingWith_perkoPsiOp`,
  `perkoPsiDisp`, `perkoPsi`, `perkoPsiIter_eq_add_iterate_zero`,
  `tendstoUniformly_perkoPsiIter`, `perkoPsi_nonlinearSplitMap`, `perkoPhiOp`,
  `contractingWith_perkoPhiOp`, `perkoPhiDisp`, `perkoPhi`, `perkoPhiIter_eq_add_iterate_zero`,
  `tendstoUniformly_perkoPhiIter`, `perkoPhi_nonlinearSplitMap`,
  `perkoDisp_eq_hartmanGrobmanSymmDisp`, `perkoHomeomorph`,
  `perkoHomeomorph_eq_hartmanGrobmanHomeomorph_symm`, `perkoHomeomorph_zero`,
  `perkoHomeomorph_conj`, `tendstoUniformly_perkoHomeomorph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_01050

open Dynamics Function Set Filter
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Uniform convergence of `(Φ_k, Ψ_k)` and identification with `perkoHomeomorph` -/

section BCFProd

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedAddCommGroup Eu]

/-- Product pairing `p ↦ (Y p, Z p)` of two bounded continuous maps into `Es × Eu`. -/
noncomputable def bcfProdMk {α : Type*} [TopologicalSpace α]
    (Y : α →ᵇ Es) (Z : α →ᵇ Eu) : α →ᵇ (Es × Eu) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ (Y p, Z p)) (Y.continuous.prodMk Z.continuous) (max ‖Y‖ ‖Z‖) fun p ↦ by
      rw [Prod.norm_def]
      exact max_le ((Y.norm_coe_le_norm p).trans (le_max_left _ _))
        ((Z.norm_coe_le_norm p).trans (le_max_right _ _))

/-- Definitional unfolding of `bcfProdMk`. -/
lemma bcfProdMk_def {α : Type*} [TopologicalSpace α] (Y : α →ᵇ Es) (Z : α →ᵇ Eu) :
    bcfProdMk Y Z = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ (Y p, Z p)) (Y.continuous.prodMk Z.continuous) (max ‖Y‖ ‖Z‖) (fun p ↦ by
        rw [Prod.norm_def]
        exact max_le ((Y.norm_coe_le_norm p).trans (le_max_left _ _))
          ((Z.norm_coe_le_norm p).trans (le_max_right _ _))) := rfl

@[simp, grind =]
lemma bcfProdMk_apply {α : Type*} [TopologicalSpace α]
    (Y : α →ᵇ Es) (Z : α →ᵇ Eu) (p : α) : bcfProdMk Y Z p = (Y p, Z p) := rfl

end BCFProd

section PerkoPsiOpDefs

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
  (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) (Y : (Es × Eu) →ᵇ Es) (Z : (Es × Eu) →ᵇ Eu)

/-- Bounded-displacement contraction operator `u ↦ (p ↦ C⁻¹(Z p + u(T p)))` on `(Es × Eu) →ᵇ Eu`. -/
noncomputable def perkoPsiOp (u : (Es × Eu) →ᵇ Eu) : (Es × Eu) →ᵇ Eu :=
  have hT_cont : Continuous (nonlinearSplitMap B C ⇑Y ⇑Z) :=
    (((B : Es →L[ℝ] Es).continuous.comp continuous_fst).add Y.continuous).prodMk
      (((C : Eu →L[ℝ] Eu).continuous.comp continuous_snd).add Z.continuous)
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ C.symm (Z p + u (nonlinearSplitMap B C ⇑Y ⇑Z p)))
    ((C.symm : Eu →L[ℝ] Eu).continuous.comp (Z.continuous.add (u.continuous.comp hT_cont)))
    (‖(C.symm : Eu →L[ℝ] Eu)‖ * (‖Z‖ + ‖u‖)) fun p ↦
      ((C.symm : Eu →L[ℝ] Eu).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (Z.norm_coe_le_norm p)
          (u.norm_coe_le_norm (nonlinearSplitMap B C ⇑Y ⇑Z p)))) (norm_nonneg _))

@[simp, grind =]
lemma perkoPsiOp_apply (u : (Es × Eu) →ᵇ Eu) (p : Es × Eu) :
    perkoPsiOp B C Y Z u p = C.symm (Z p + u (nonlinearSplitMap B C ⇑Y ⇑Z p)) := rfl

/-- When `‖C⁻¹‖ < 1`, `perkoPsiOp B C Y Z` is a strict contraction on `(Es × Eu) →ᵇ Eu`. -/
theorem contractingWith_perkoPsiOp (hC : ‖(C.symm : Eu →L[ℝ] Eu)‖ < 1) :
    ContractingWith
      ⟨max ‖(C.symm : Eu →L[ℝ] Eu)‖ (1 / 2), le_trans (by norm_num) (le_max_right _ _)⟩
      (perkoPsiOp B C Y Z) := by
  have hκ0 : 0 ≤ max ‖(C.symm : Eu →L[ℝ] Eu)‖ (1 / 2) := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨Subtype.mk_lt_mk.mpr (max_lt hC (by norm_num)),
    lipschitzWith_iff_dist_le_mul.mpr fun u₁ u₂ ↦
      (BoundedContinuousFunction.dist_le (mul_nonneg hκ0 dist_nonneg)).mpr fun p ↦ ?_⟩
  rw [perkoPsiOp_apply, perkoPsiOp_apply, dist_eq_norm, ← map_sub, add_sub_add_left_eq_sub]
  have hd : ‖u₁ (nonlinearSplitMap B C ⇑Y ⇑Z p) - u₂ (nonlinearSplitMap B C ⇑Y ⇑Z p)‖ ≤
      dist u₁ u₂ := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  exact ((C.symm : Eu →L[ℝ] Eu).le_opNorm _).trans
    (mul_le_mul (le_max_left _ _) hd (norm_nonneg _) hκ0)

/-- For every `k : ℕ`, Perko's `k`-th unstable iterate equals `p.2 + ((perkoPsiOp ...)^[k] 0) p`. -/
theorem perkoPsiIter_eq_add_iterate_zero (k : ℕ) (p : Es × Eu) :
    perkoPsiIter B C ⇑Y ⇑Z k p = p.2 + ((perkoPsiOp B C Y Z)^[k] 0) p := by
  induction k generalizing p with
  | zero =>
    simp only [perkoPsiIter_zero, Function.iterate_zero_apply, FunLike.coe_zero,
      Pi.zero_apply, add_zero]
  | succ _ ih =>
    rw [perkoPsiIter_succ, ih, Function.iterate_succ_apply', perkoPsiOp_apply]
    simp only [nonlinearSplitMap_apply, map_add, C.symm_apply_apply]
    abel

end PerkoPsiOpDefs

section PerkoPsiLimit

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
  (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) (Y : (Es × Eu) →ᵇ Es) (Z : (Es × Eu) →ᵇ Eu)
  (hC : ‖(C.symm : Eu →L[ℝ] Eu)‖ < 1)

/-- Unique bounded continuous unstable displacement solving `u(p) = C⁻¹(Z(p) + u(T p))`. -/
noncomputable def perkoPsiDisp : (Es × Eu) →ᵇ Eu :=
  (contractingWith_perkoPsiOp B C Y Z hC).fixedPoint (perkoPsiOp B C Y Z)

/-- Definitional unfolding of `perkoPsiDisp`. -/
lemma perkoPsiDisp_def : perkoPsiDisp B C Y Z hC =
    (contractingWith_perkoPsiOp B C Y Z hC).fixedPoint (perkoPsiOp B C Y Z) := rfl

/-- Limit unstable conjugacy component `Ψ(p) = p.2 + perkoPsiDisp B C Y Z hC p`. -/
noncomputable def perkoPsi (p : Es × Eu) : Eu := p.2 + perkoPsiDisp B C Y Z hC p

/-- Definitional unfolding of `perkoPsi`. -/
lemma perkoPsi_def : perkoPsi B C Y Z hC = fun p ↦ p.2 + perkoPsiDisp B C Y Z hC p := rfl

@[simp, grind =]
lemma perkoPsi_apply (p : Es × Eu) :
    perkoPsi B C Y Z hC p = p.2 + perkoPsiDisp B C Y Z hC p := rfl

/-- Global uniform convergence `Ψ_k ⇒ Ψ` of Perko's forward-unstable iterates on `Es × Eu`. -/
theorem tendstoUniformly_perkoPsiIter :
    TendstoUniformly (perkoPsiIter B C ⇑Y ⇑Z) (perkoPsi B C Y Z hC) Filter.atTop :=
  Metric.tendstoUniformly_iff.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp
    ((contractingWith_perkoPsiOp B C Y Z hC).tendsto_iterate_fixedPoint 0) ε hε).mono
    fun k hk p ↦ by
      rw [perkoPsi_apply, perkoPsiIter_eq_add_iterate_zero, dist_add_left, dist_comm]
      exact (BoundedContinuousFunction.dist_coe_le_dist p).trans_lt hk

/-- The limit unstable component `perkoPsi` satisfies `Ψ(T p) = C(Ψ p)` for all `p : Es × Eu`. -/
theorem perkoPsi_nonlinearSplitMap (p : Es × Eu) :
    perkoPsi B C Y Z hC (nonlinearSplitMap B C ⇑Y ⇑Z p) = C (perkoPsi B C Y Z hC p) := by
  have hp := DFunLike.congr_fun (contractingWith_perkoPsiOp B C Y Z hC).fixedPoint_isFixedPt p
  rw [← perkoPsiDisp_def, perkoPsiOp_apply] at hp
  have hCu : C (perkoPsiDisp B C Y Z hC p) =
      Z p + perkoPsiDisp B C Y Z hC (nonlinearSplitMap B C ⇑Y ⇑Z p) := by
    rw [← hp, C.apply_symm_apply]
  rw [perkoPsi_apply, perkoPsi_apply,
    congrArg Prod.snd (nonlinearSplitMap_apply B C ⇑Y ⇑Z p), map_add, hCu, add_assoc]

end PerkoPsiLimit

section PerkoPhiOpDefs

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
  (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) (Y : (Es × Eu) →ᵇ Es) (Z : (Es × Eu) →ᵇ Eu) {L_YZ : ℝ≥0}
  (hYZ : LipschitzWith L_YZ (fun p ↦ (Y p, Z p)))
  (hLT : (L_YZ : ℝ) * ‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖ < 1)

/-- Bounded-displacement contraction operator `v ↦ (p ↦ B(v(T⁻¹ p)) - Y(T⁻¹ p))`. -/
noncomputable def perkoPhiOp (v : (Es × Eu) →ᵇ Es) : (Es × Eu) →ᵇ Es :=
  let T := nonlinearSplitHomeomorph B C hYZ hLT
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ B (v (T.symm p)) - Y (T.symm p))
    (((B : Es →L[ℝ] Es).continuous.comp (v.continuous.comp T.symm.continuous)).sub
      (Y.continuous.comp T.symm.continuous))
    (‖(B : Es →L[ℝ] Es)‖ * ‖v‖ + ‖Y‖) fun p ↦ (norm_sub_le _ _).trans
      (add_le_add (((B : Es →L[ℝ] Es).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm (T.symm p)) (norm_nonneg _)))
        (Y.norm_coe_le_norm (T.symm p)))

@[simp, grind =]
lemma perkoPhiOp_apply (v : (Es × Eu) →ᵇ Es) (p : Es × Eu) :
    perkoPhiOp B C Y Z hYZ hLT v p = B (v ((nonlinearSplitHomeomorph B C hYZ hLT).symm p)) -
      Y ((nonlinearSplitHomeomorph B C hYZ hLT).symm p) := rfl

/-- Perko's `k`-th stable iterate along `T⁻¹` equals `p.1 + ((perkoPhiOp ...)^[k] 0) p`. -/
theorem perkoPhiIter_eq_add_iterate_zero (k : ℕ) (p : Es × Eu) :
    perkoPhiIter B ⇑(nonlinearSplitHomeomorph B C hYZ hLT).symm k p =
      p.1 + ((perkoPhiOp B C Y Z hYZ hLT)^[k] 0) p := by
  set T := nonlinearSplitHomeomorph B C hYZ hLT
  induction k generalizing p with
  | zero =>
    simp only [perkoPhiIter_zero, Function.iterate_zero_apply, FunLike.coe_zero,
      Pi.zero_apply, add_zero]
  | succ _ ih =>
    have hTq : B (T.symm p).1 + Y (T.symm p) = p.1 := by
      have h := T.apply_symm_apply p
      rw [nonlinearSplitHomeomorph_apply, nonlinearSplitMap_apply] at h
      exact congrArg Prod.fst h
    rw [perkoPhiIter_succ, ih, Function.iterate_succ_apply', perkoPhiOp_apply, map_add,
      show B (T.symm p).1 = p.1 - Y (T.symm p) from eq_sub_of_add_eq hTq]
    abel

end PerkoPhiOpDefs

section PerkoPhiLimit

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
  (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) (Y : (Es × Eu) →ᵇ Es) (Z : (Es × Eu) →ᵇ Eu)

/-- When `‖B‖ < 1`, `perkoPhiOp B C Y Z hYZ hLT` is a strict contraction on `(Es × Eu) →ᵇ Es`. -/
theorem contractingWith_perkoPhiOp (hB : ‖(B : Es →L[ℝ] Es)‖ < 1) {L_YZ : ℝ≥0}
    (hYZ : LipschitzWith L_YZ (fun p ↦ (Y p, Z p)))
    (hLT : (L_YZ : ℝ) * ‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖ < 1) :
    ContractingWith
      ⟨max ‖(B : Es →L[ℝ] Es)‖ (1 / 2), le_trans (by norm_num) (le_max_right _ _)⟩
      (perkoPhiOp B C Y Z hYZ hLT) := by
  have hκ0 : 0 ≤ max ‖(B : Es →L[ℝ] Es)‖ (1 / 2) := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨Subtype.mk_lt_mk.mpr (max_lt hB (by norm_num)), lipschitzWith_iff_dist_le_mul.mpr
    fun v₁ v₂ ↦ (BoundedContinuousFunction.dist_le (mul_nonneg hκ0 dist_nonneg)).mpr fun p ↦ ?_⟩
  rw [perkoPhiOp_apply, perkoPhiOp_apply, dist_eq_norm, sub_sub_sub_cancel_right, ← map_sub]
  have hd : ‖v₁ ((nonlinearSplitHomeomorph B C hYZ hLT).symm p) -
      v₂ ((nonlinearSplitHomeomorph B C hYZ hLT).symm p)‖ ≤ dist v₁ v₂ := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  exact ((B : Es →L[ℝ] Es).le_opNorm _).trans
    (mul_le_mul (le_max_left _ _) hd (norm_nonneg _) hκ0)

variable (hB : ‖(B : Es →L[ℝ] Es)‖ < 1) {L_YZ : ℝ≥0}
  (hYZ : LipschitzWith L_YZ (fun p ↦ (Y p, Z p)))
  (hLT : (L_YZ : ℝ) * ‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖ < 1)

/-- Unique bounded continuous stable displacement solving `v(p) = B(v(T⁻¹ p)) - Y(T⁻¹ p)`. -/
noncomputable def perkoPhiDisp : (Es × Eu) →ᵇ Es :=
  (contractingWith_perkoPhiOp B C Y Z hB hYZ hLT).fixedPoint (perkoPhiOp B C Y Z hYZ hLT)

/-- Definitional unfolding of `perkoPhiDisp`. -/
lemma perkoPhiDisp_def : perkoPhiDisp B C Y Z hB hYZ hLT =
    (contractingWith_perkoPhiOp B C Y Z hB hYZ hLT).fixedPoint (perkoPhiOp B C Y Z hYZ hLT) := rfl

/-- Limit stable conjugacy component `Φ(p) = p.1 + perkoPhiDisp B C Y Z hB hYZ hLT p`. -/
noncomputable def perkoPhi (p : Es × Eu) : Es := p.1 + perkoPhiDisp B C Y Z hB hYZ hLT p

/-- Definitional unfolding of `perkoPhi`. -/
lemma perkoPhi_def : perkoPhi B C Y Z hB hYZ hLT =
    fun p ↦ p.1 + perkoPhiDisp B C Y Z hB hYZ hLT p := rfl

@[simp, grind =]
lemma perkoPhi_apply (p : Es × Eu) :
    perkoPhi B C Y Z hB hYZ hLT p = p.1 + perkoPhiDisp B C Y Z hB hYZ hLT p := rfl

/-- Global uniform convergence `Φ_k ⇒ Φ` of Perko's backward-stable iterates on `Es × Eu`. -/
theorem tendstoUniformly_perkoPhiIter :
    TendstoUniformly (perkoPhiIter B ⇑(nonlinearSplitHomeomorph B C hYZ hLT).symm)
      (perkoPhi B C Y Z hB hYZ hLT) Filter.atTop :=
  Metric.tendstoUniformly_iff.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp
    ((contractingWith_perkoPhiOp B C Y Z hB hYZ hLT).tendsto_iterate_fixedPoint 0) ε hε).mono
    fun k hk p ↦ by
      rw [perkoPhi_apply, perkoPhiIter_eq_add_iterate_zero, dist_add_left, dist_comm]
      exact (BoundedContinuousFunction.dist_coe_le_dist p).trans_lt hk

/-- The limit stable component `perkoPhi` satisfies `Φ(T p) = B(Φ p)` for all `p : Es × Eu`. -/
theorem perkoPhi_nonlinearSplitMap (p : Es × Eu) :
    perkoPhi B C Y Z hB hYZ hLT (nonlinearSplitMap B C ⇑Y ⇑Z p) =
      B (perkoPhi B C Y Z hB hYZ hLT p) := by
  set T := nonlinearSplitHomeomorph B C hYZ hLT
  have hp := DFunLike.congr_fun
    (contractingWith_perkoPhiOp B C Y Z hB hYZ hLT).fixedPoint_isFixedPt (T p)
  rw [← perkoPhiDisp_def, perkoPhiOp_apply, T.symm_apply_apply] at hp
  have hv : B (perkoPhiDisp B C Y Z hB hYZ hLT p) =
      perkoPhiDisp B C Y Z hB hYZ hLT (nonlinearSplitMap B C ⇑Y ⇑Z p) + Y p := by
    rw [← nonlinearSplitHomeomorph_apply B C hYZ hLT p, ← hp, sub_add_cancel]
  rw [perkoPhi_apply, perkoPhi_apply,
    congrArg Prod.fst (nonlinearSplitMap_apply B C ⇑Y ⇑Z p), map_add, hv, add_assoc,
    add_comm (Y p)]

end PerkoPhiLimit

section PerkoHomeomorphSection

variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
  (B : Es ≃L[ℝ] Es) (C : Eu ≃L[ℝ] Eu) (Y : (Es × Eu) →ᵇ Es) (Z : (Es × Eu) →ᵇ Eu)
  (hB : ‖(B : Es →L[ℝ] Es)‖ < 1) (hC : ‖(C.symm : Eu →L[ℝ] Eu)‖ < 1) {L_YZ : ℝ≥0}
  (hYZ : LipschitzWith L_YZ (fun p ↦ (Y p, Z p)))
  (hLT : (L_YZ : ℝ) * ‖((linearSplitCLE B C).symm : (Es × Eu) →L[ℝ] (Es × Eu))‖ < 1)
  (hκ : (1 + max (max ‖(B : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖) (1 / 2)) /
    (1 - max (max ‖(B : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖) (1 / 2)) * (L_YZ : ℝ) < 1)

/-- Uniqueness identification: the stacked Perko displacement `(perkoPhiDisp, perkoPsiDisp)`
equals `hartmanGrobmanSymmDisp` associated with `hasDiscreteDichotomyWith_linearSplitCLE`. -/
theorem perkoDisp_eq_hartmanGrobmanSymmDisp :
    bcfProdMk (perkoPhiDisp B C Y Z hB hYZ hLT) (perkoPsiDisp B C Y Z hC) =
      hartmanGrobmanSymmDisp (hasDiscreteDichotomyWith_linearSplitCLE B C hB hC)
        (show LipschitzWith L_YZ ⇑(bcfProdMk Y Z) from hYZ) hLT
        (by simpa only [one_mul] using hκ) := by
  set hdich := hasDiscreteDichotomyWith_linearSplitCLE B C hB hC
  let hYZ' : LipschitzWith L_YZ ⇑(bcfProdMk Y Z) := hYZ
  have hκ1 : 1 * (1 + max (max ‖(B : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖) (1 / 2)) /
      (1 - max (max ‖(B : Es →L[ℝ] Es)‖ ‖(C.symm : Eu →L[ℝ] Eu)‖) (1 / 2)) * (L_YZ : ℝ) < 1 := by
    simpa only [one_mul] using hκ
  set g := perturbedHyperbolicHomeomorph (linearSplitCLE B C) hYZ' hLT
  have h0_lip : LipschitzWith (0 : ℝ≥0) ⇑(0 : (Es × Eu) →ᵇ (Es × Eu)) :=
    LipschitzWith.const' (0 : Es × Eu)
  refine (existsUnique_semiconj_perturbedHyperbolicMap hdich (g := g) (χ := bcfProdMk Y Z)
    (fun _ ↦ rfl) h0_lip (by simp)).unique (fun p ↦ ?_) (fun p ↦ ?_)
  · have hgp : g p = nonlinearSplitMap B C ⇑Y ⇑Z p := by
      rw [nonlinearSplitMap_eq_perturbedHyperbolicMap]
      rfl
    rw [hgp, FunLike.coe_zero, perturbedHyperbolicMap_zero]
    exact Prod.ext (perkoPhi_nonlinearSplitMap B C Y Z hB hYZ hLT p)
      (perkoPsi_nonlinearSplitMap B C Y Z hC p)
  · set H := hartmanGrobmanHomeomorph hdich hYZ' hLT hκ1
    have hconj := semiconj_hartmanGrobmanHomeomorph hdich hYZ' hLT hκ1 (H.symm p)
    rw [H.apply_symm_apply] at hconj
    have hsymm : H.symm (g p) = linearSplitCLE B C (H.symm p) := by
      rw [← hconj, H.symm_apply_apply]
      rfl
    rw [FunLike.coe_zero, perturbedHyperbolicMap_zero]
    simpa only [H, hartmanGrobmanHomeomorph_symm_apply] using hsymm

/-- Global conjugating homeomorphism `H(p) = (perkoPhi ... p, perkoPsi ... p)`. -/
noncomputable def perkoHomeomorph : (Es × Eu) ≃ₜ (Es × Eu) :=
  let hYZ' : LipschitzWith L_YZ ⇑(bcfProdMk Y Z) := hYZ
  let H_hg := hartmanGrobmanHomeomorph (hasDiscreteDichotomyWith_linearSplitCLE B C hB hC)
    hYZ' hLT (by simpa only [one_mul] using hκ)
  have hfun : ∀ p : Es × Eu,
      (perkoPhi B C Y Z hB hYZ hLT p, perkoPsi B C Y Z hC p) = H_hg.symm p := fun p ↦ by
    have hdisp := DFunLike.congr_fun
      (perkoDisp_eq_hartmanGrobmanSymmDisp B C Y Z hB hC hYZ hLT hκ) p
    rw [bcfProdMk_apply] at hdisp
    change p + (perkoPhiDisp B C Y Z hB hYZ hLT p, perkoPsiDisp B C Y Z hC p) = H_hg.symm p
    rw [hdisp]
    symm
    exact hartmanGrobmanHomeomorph_symm_apply _ hYZ' hLT _ p
  { toFun := fun p ↦ (perkoPhi B C Y Z hB hYZ hLT p, perkoPsi B C Y Z hC p), invFun := ⇑H_hg
    left_inv := fun p ↦ by
      dsimp only
      rw [hfun p, H_hg.apply_symm_apply]
    right_inv := fun q ↦ by
      dsimp only
      rw [hfun (H_hg q), H_hg.symm_apply_apply]
    continuous_toFun := (continuous_fst.add (perkoPhiDisp B C Y Z hB hYZ hLT).continuous).prodMk
      (continuous_snd.add (perkoPsiDisp B C Y Z hC).continuous)
    continuous_invFun := H_hg.continuous }

@[simp, grind =]
lemma perkoHomeomorph_apply (p : Es × Eu) :
    perkoHomeomorph B C Y Z hB hC hYZ hLT hκ p =
      (perkoPhi B C Y Z hB hYZ hLT p, perkoPsi B C Y Z hC p) := rfl

/-- Exact equality `perkoHomeomorph ... = (hartmanGrobmanHomeomorph ...).symm`. -/
theorem perkoHomeomorph_eq_hartmanGrobmanHomeomorph_symm :
    perkoHomeomorph B C Y Z hB hC hYZ hLT hκ =
      (hartmanGrobmanHomeomorph (hasDiscreteDichotomyWith_linearSplitCLE B C hB hC)
        (show LipschitzWith L_YZ ⇑(bcfProdMk Y Z) from hYZ) hLT
        (by simpa only [one_mul] using hκ)).symm := by
  let hYZ' : LipschitzWith L_YZ ⇑(bcfProdMk Y Z) := hYZ
  refine Homeomorph.ext fun p ↦ ?_
  have hdisp := DFunLike.congr_fun
    (perkoDisp_eq_hartmanGrobmanSymmDisp B C Y Z hB hC hYZ hLT hκ) p
  rw [bcfProdMk_apply] at hdisp
  rw [perkoHomeomorph_apply]
  change p + (perkoPhiDisp B C Y Z hB hYZ hLT p, perkoPsiDisp B C Y Z hC p) = _
  rw [hdisp]
  symm
  exact hartmanGrobmanHomeomorph_symm_apply _ hYZ' hLT _ p

/-- `perkoHomeomorph` preserves the hyperbolic equilibrium `0` when `Y 0 = 0` and `Z 0 = 0`. -/
theorem perkoHomeomorph_zero (hY0 : Y 0 = 0) (hZ0 : Z 0 = 0) :
    perkoHomeomorph B C Y Z hB hC hYZ hLT hκ 0 = 0 := by
  set T := nonlinearSplitHomeomorph B C hYZ hLT
  have hT0 : T 0 = 0 := by
    rw [nonlinearSplitHomeomorph_apply, nonlinearSplitMap_apply, hY0, hZ0]
    exact Prod.ext (by simp) (by simp)
  have hsymm0 : T.symm 0 = 0 := T.injective (by rw [T.apply_symm_apply, hT0])
  have hphi0 : (fun k ↦ perkoPhiIter B ⇑T.symm k 0) = fun _ ↦ 0 :=
    funext fun k ↦ perkoPhiIter_zero_pt B hsymm0 k
  have hpsi0 : (fun k ↦ perkoPsiIter B C ⇑Y ⇑Z k 0) = fun _ ↦ 0 :=
    funext fun k ↦ perkoPsiIter_zero_pt B C hY0 hZ0 k
  rw [perkoHomeomorph_apply]
  exact Prod.ext
    (tendsto_nhds_unique ((tendstoUniformly_perkoPhiIter B C Y Z hB hYZ hLT).tendsto_at 0)
      (hphi0 ▸ tendsto_const_nhds))
    (tendsto_nhds_unique ((tendstoUniformly_perkoPsiIter B C Y Z hC).tendsto_at 0)
      (hpsi0 ▸ tendsto_const_nhds))

/-- Global topological conjugacy `H(T p) = L(H p)` satisfied by `perkoHomeomorph`. -/
theorem perkoHomeomorph_conj (p : Es × Eu) :
    perkoHomeomorph B C Y Z hB hC hYZ hLT hκ (nonlinearSplitMap B C ⇑Y ⇑Z p) =
      linearSplitCLE B C (perkoHomeomorph B C Y Z hB hC hYZ hLT hκ p) :=
  Prod.ext (perkoPhi_nonlinearSplitMap B C Y Z hB hYZ hLT p)
    (perkoPsi_nonlinearSplitMap B C Y Z hC p)

/-- Global uniform convergence `(Φ_k, Ψ_k) ⇒ perkoHomeomorph` on `Es × Eu`. -/
theorem tendstoUniformly_perkoHomeomorph :
    TendstoUniformly (fun k p ↦ (perkoPhiIter B ⇑(nonlinearSplitHomeomorph B C hYZ hLT).symm k p,
      perkoPsiIter B C ⇑Y ⇑Z k p)) ⇑(perkoHomeomorph B C Y Z hB hC hYZ hLT hκ) Filter.atTop :=
  Metric.tendstoUniformly_iff.mpr fun ε hε ↦
    ((Metric.tendstoUniformly_iff.mp (tendstoUniformly_perkoPhiIter B C Y Z hB hYZ hLT) ε hε).and
      (Metric.tendstoUniformly_iff.mp (tendstoUniformly_perkoPsiIter B C Y Z hC) ε hε)).mono
      fun _ ⟨hk1, hk2⟩ p ↦ by
        rw [perkoHomeomorph_apply, Prod.dist_eq]
        exact max_lt (hk1 p) (hk2 p)

end PerkoHomeomorphSection

end Papers.arxiv_2512_01050
