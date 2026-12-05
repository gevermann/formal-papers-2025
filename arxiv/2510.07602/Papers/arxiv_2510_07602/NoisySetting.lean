module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Gandikota, Elena Grigorescu, Vatsal
   Jha, S. Venkitesh, "Noisy-Syndrome Decoding of Hypergraph Product Codes", arXiv:2510.07602,
   https://arxiv.org/abs/2510.07602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07602.NonNoisySetting
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Hamming

/-!
# Section 3.1: Duplicated Self-Orthogonal Codes and `H' = [[I, P], [Pᵀ, I]]`

This module formalizes Section 3.1 of *Noisy-Syndrome Decoding of Hypergraph Product Codes*
(`arXiv:2510.07602`):
* `duplicatedCode C`: the self-orthogonal duplicated code `C^{(2)} = {(c, c) | c ∈ C}` over a
  characteristic-`2` field, with parameters `[2n, k, 2d]`.
* `Claim 3.2`: `[[H, 0], [0, H]]` extends to a
  full-row-rank parity-check matrix for `C^{(2)}`.
* `Claim 3.3`: systematic syndrome equations `[I | P] x = s`
  convert to `H (x ∘ e⁻¹) = A s` via left multiplication by the pivot submatrix `A` of `H`.
* `Theorem 3.1`:
  1. Exact HGP parameters `[[8n², 2k², 2d]]` for `HGP(H', H')` with `H' = [[I, P], [Pᵀ, I]]`.
  2. Exact **noiseless** quantum syndrome decoding of `HGP(H', H')` modulo stabilizers from
     `wt(x) + wt(y) ≤ t` using `4n + 2k` calls to a classical syndrome decoder for `H`.
  3. Public disproofs (`not_exact_noisySyndromeDecode_noisyHPrime` and
     `not_exact_noisySyndromeDecode_hgpNoisy`) showing that exact noisy-syndrome recovery (even
     modulo stabilizers) is impossible for `H'` and `HGP(H', H')` at any error budget `t ≥ 3`
     whenever `C ≠ ⊥`, because every systematic form `[I | P]` of `C^{(2)}` has `k` rows of `P`
     of weight `1` (corresponding to twin coordinates), yielding a weight-`1` non-codeword vector
     `v₀` with `wt(H' v₀) = 2`.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2510_07602

/-! ### 1. Duplicated code `C^{(2)}` -/

section DuplicatedCode

/-- The duplicated code `C^{(2)} = {(c, c) | c ∈ C} ⊆ F^{ι ⊕ ι}`. -/
def duplicatedCode {F ι : Type*} [Semiring F] (C : TauCeti.LinearCode F ι) :
    TauCeti.LinearCode F (ι ⊕ ι) where
  carrier := { v : ι ⊕ ι → F | (fun i ↦ v (.inl i)) ∈ C ∧ ∀ i, v (.inl i) = v (.inr i) }
  add_mem' := fun {u v} hu hv ↦
    ⟨C.add_mem hu.1 hv.1, fun i ↦ by simp [hu.2 i, hv.2 i]⟩
  zero_mem' := ⟨C.zero_mem, fun _ ↦ rfl⟩
  smul_mem' := fun a {v} hv ↦
    ⟨C.smul_mem a hv.1, fun i ↦ by simp [hv.2 i]⟩

/-- Membership characterization for `duplicatedCode C`. -/
theorem mem_duplicatedCode_iff {F ι : Type*} [Semiring F] {C : TauCeti.LinearCode F ι}
    {v : ι ⊕ ι → F} :
    v ∈ duplicatedCode C ↔ ∃ c ∈ C, v = Sum.elim c c := by
  constructor
  · rintro ⟨hc, heq⟩
    refine ⟨fun i ↦ v (.inl i), hc, ?_⟩
    ext (i | i)
    · rfl
    · exact (heq i).symm
  · rintro ⟨c, hc, rfl⟩
    exact ⟨hc, fun _ ↦ rfl⟩

/-- Linear isomorphism `C ≃ₗ[F] duplicatedCode C` given by `c ↦ (c, c)`. -/
def duplicatedCodeEquiv {F ι : Type*} [Semiring F] (C : TauCeti.LinearCode F ι) :
    C ≃ₗ[F] duplicatedCode C where
  toFun c := ⟨Sum.elim c.1 c.1, c.2, fun _ ↦ rfl⟩
  invFun v := ⟨fun i ↦ v.1 (.inl i), v.2.1⟩
  left_inv _ := rfl
  right_inv v := by
    ext (i | i)
    · rfl
    · exact v.2.2 i
  map_add' _ _ := by ext (i | i) <;> rfl
  map_smul' _ _ := by ext (i | i) <;> rfl

/-- `duplicatedCode C` has the same dimension as `C`. -/
theorem finrank_duplicatedCode {F ι : Type*} [Field F] (C : TauCeti.LinearCode F ι) :
    Module.finrank F (duplicatedCode C) = Module.finrank F C :=
  (duplicatedCodeEquiv C).symm.finrank_eq

/-- `duplicatedCode C` has twice the minimum Hamming distance of `C`. -/
theorem hammingMinDist_duplicatedCode {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) :
    (duplicatedCode C : Set (ι ⊕ ι → F)).hammingMinDist =
      2 * (C : Set (ι → F)).hammingMinDist := by
  by_cases hC : (C : Set (ι → F)).Nontrivial
  · have hC2 : (duplicatedCode C : Set (ι ⊕ ι → F)).Nontrivial := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hC
      refine ⟨Sum.elim x x, mem_duplicatedCode_iff.mpr ⟨x, hx, rfl⟩,
        Sum.elim y y, mem_duplicatedCode_iff.mpr ⟨y, hy, rfl⟩, ?_⟩
      intro heq
      exact hxy (funext fun i ↦ congrFun heq (.inl i))
    apply le_antisymm
    · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
      have hle := Set.hammingMinDist_le (C := (duplicatedCode C : Set (ι ⊕ ι → F)))
        (mem_duplicatedCode_iff.mpr ⟨x, hx, rfl⟩)
        (mem_duplicatedCode_iff.mpr ⟨y, hy, rfl⟩)
        (fun heq ↦ hxy (funext fun i ↦ congrFun heq (.inl i)))
      have hd2 : hammingDist (Sum.elim x x) (Sum.elim y y) = 2 * hammingDist x y := by
        have hnorm : hammingDist (Sum.elim x x) (Sum.elim y y) =
            hammingNorm (Sum.elim (x - y) (x - y)) := by
          simp [hammingDist, hammingNorm, sub_eq_zero, Fintype.sum_sum_type, Finset.card_filter]
          rfl
        have hnorm1 : hammingDist x y = hammingNorm (x - y) := by
          simp [hammingDist, hammingNorm, sub_eq_zero]
        rw [hnorm, hammingNorm_sumElim, hnorm1]
        ring
      rw [hd2, hdist] at hle
      exact hle
    · rw [Set.le_hammingMinDist_iff hC2]
      intro u hu v hv huv
      obtain ⟨c₁, hc₁, rfl⟩ := mem_duplicatedCode_iff.mp hu
      obtain ⟨c₂, hc₂, rfl⟩ := mem_duplicatedCode_iff.mp hv
      have hc12 : c₁ ≠ c₂ := fun h ↦ huv (by rw [h])
      have hd := Set.hammingMinDist_le (C := (C : Set (ι → F))) hc₁ hc₂ hc12
      have hd2 : hammingDist (Sum.elim c₁ c₁) (Sum.elim c₂ c₂) = 2 * hammingDist c₁ c₂ := by
        have hnorm : hammingDist (Sum.elim c₁ c₁) (Sum.elim c₂ c₂) =
            hammingNorm (Sum.elim (c₁ - c₂) (c₁ - c₂)) := by
          simp [hammingDist, hammingNorm, sub_eq_zero, Fintype.sum_sum_type, Finset.card_filter]
          rfl
        have hnorm1 : hammingDist c₁ c₂ = hammingNorm (c₁ - c₂) := by
          simp [hammingDist, hammingNorm, sub_eq_zero]
        rw [hnorm, hammingNorm_sumElim, hnorm1]
        ring
      omega
  · have hsub1 : (C : Set (ι → F)).Subsingleton := Set.not_nontrivial_iff.mp hC
    have hsub2 : (duplicatedCode C : Set (ι ⊕ ι → F)).Subsingleton := by
      intro u hu v hv
      obtain ⟨c₁, hc₁, rfl⟩ := mem_duplicatedCode_iff.mp hu
      obtain ⟨c₂, hc₂, rfl⟩ := mem_duplicatedCode_iff.mp hv
      rw [hsub1 hc₁ hc₂]
    rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub1,
      Set.hammingMinDist_eq_zero_of_subsingleton hsub2, mul_zero]

/-- In characteristic `2`, `duplicatedCode C` is self-orthogonal. -/
theorem isSelfOrthogonal_duplicatedCode {F ι : Type*} [Field F] [CharP F 2] [Fintype ι]
    (C : TauCeti.LinearCode F ι) :
    (duplicatedCode C).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le]
  intro u hu
  rw [Submodule.mem_euclideanDual]
  intro v hv
  obtain ⟨c₁, _, rfl⟩ := mem_duplicatedCode_iff.mp hu
  obtain ⟨c₂, _, rfl⟩ := mem_duplicatedCode_iff.mp hv
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  exact CharTwo.add_self_eq_zero _

end DuplicatedCode

/-! ### 2. Claims 3.2 and 3.3: Parity-check extension and systematic syndrome conversion -/

section Claims32_33

/-- **Claim 3.2**: given a full-row-rank parity-check
matrix `H : Matrix m n F` for a linear code `C ⊆ F^n`, the block-diagonal matrix
`[[H, 0], [0, H]]` forms the top `m ⊕ m` rows of a full-row-rank parity-check matrix `H₂` for
`duplicatedCode C`. -/
theorem claim_3_2_parityCheckMatrix_conversion {F m n : Type*} [Field F]
    [Finite m] [Fintype n] {C : TauCeti.LinearCode F n} {H : Matrix m n F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    ∃ (H₂ : Matrix ((m ⊕ m) ⊕ Fin (Module.finrank F C)) (n ⊕ n) F),
      (duplicatedCode C).IsParityCheckMatrix H₂ ∧
      LinearIndependent F H₂.row ∧
      ∀ (a : m ⊕ m) (b : n ⊕ n), H₂ (.inl a) b = Matrix.fromBlocks H 0 0 H a b := by
  classical
  have _ : Fintype m := Fintype.ofFinite m
  have hH_eq : H.checkedBy = C := by
    ext x
    rw [Matrix.mem_checkedBy_iff]
    exact (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH x).symm
  obtain ⟨W, hW⟩ := H.generatedBy.exists_isCompl
  have hdimW : Module.finrank F W = Module.finrank F C := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq H.generatedBy W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card] at hsup
    have hdual := Submodule.finrank_add_finrank_euclideanDual H.generatedBy
    rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, hH_eq] at hdual
    omega
  let bW : Module.Basis (Fin (Module.finrank F C)) F W := Module.finBasisOfFinrankEq F W hdimW
  let U : Matrix (Fin (Module.finrank F C)) n F := Matrix.of fun i j ↦ (bW i : n → F) j
  have hU_mem : ∀ i, U.row i ∈ W := fun i ↦ by
    have : U.row i = (bW i : n → F) := rfl
    rw [this]
    exact (bW i).2
  have hU_li : LinearIndependent F U.row := by
    have hrow : U.row = W.subtype ∘ bW := rfl
    rw [hrow]
    exact bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hU_gen : U.generatedBy = W := by
    rw [Matrix.generatedBy_eq_span_rows]
    have hspan : Submodule.span F (Set.range (W.subtype ∘ bW)) = W := by
      rw [Set.range_comp, ← Submodule.map_span, bW.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    exact hspan
  let H₂ : Matrix ((m ⊕ m) ⊕ Fin (Module.finrank F C)) (n ⊕ n) F :=
    Matrix.fromRows (Matrix.fromBlocks H 0 0 H) (Matrix.fromCols U (-U))
  refine ⟨H₂, ?_, ?_, fun a b ↦ rfl⟩
  · rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem]
    intro x
    rw [mem_duplicatedCode_iff]
    let xL : n → F := fun i ↦ x (.inl i)
    let xR : n → F := fun i ↦ x (.inr i)
    have hx_eq : x = Sum.elim xL xR := by ext (i | i) <;> rfl
    constructor
    · rintro ⟨c, hc, hxc⟩
      have hHc : H *ᵥ c = 0 := (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH c).mp hc
      rw [hxc]
      ext ((i | i) | j)
      · simpa [H₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hHc i
      · simpa [H₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hHc i
      · simp [H₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · intro hmul
      have hHL : H *ᵥ xL = 0 := by
        ext i
        have := congrFun hmul (.inl (.inl i))
        simpa [H₂, hx_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using this
      have hHR : H *ᵥ xR = 0 := by
        ext i
        have := congrFun hmul (.inl (.inr i))
        simpa [H₂, hx_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using this
      have hU_sub : U *ᵥ (xL - xR) = 0 := by
        ext j
        have := congrFun hmul (.inr j)
        simp only [H₂, hx_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.neg_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at this
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
          Pi.zero_apply]
        have hneg : ∑ i : n, -U j i * xR i = -(∑ i : n, U j i * xR i) := by
          simp [Finset.sum_neg_distrib]
        rw [hneg] at this
        simpa [sub_eq_add_neg] using this
      have hdiff_H : xL - xR ∈ H.generatedBy.euclideanDual := by
        rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff,
          Matrix.mulVec_sub, hHL, hHR, sub_self]
      have hdiff_W : xL - xR ∈ W.euclideanDual := by
        rw [← hU_gen, ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.mem_checkedBy_iff]
        exact hU_sub
      have hdiff_top : xL - xR ∈ (⊤ : Submodule F (n → F)).euclideanDual := by
        rw [← hW.sup_eq_top, Submodule.euclideanDual_sup]
        exact ⟨hdiff_H, hdiff_W⟩
      rw [Submodule.euclideanDual_top_eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff_top
      have hc : xL ∈ C := (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH xL).mpr hHL
      exact ⟨xL, hc, by rw [hx_eq, hdiff_top]⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvec : g ᵥ* H₂ = 0 := by
      ext c
      have := congrFun hg c
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.row_apply] using this
    let gL : m → F := fun i ↦ g (.inl (.inl i))
    let gR : m → F := fun i ↦ g (.inl (.inr i))
    let gU : Fin (Module.finrank F C) → F := fun j ↦ g (.inr j)
    have hcolL : gL ᵥ* H + gU ᵥ* U = 0 := by
      ext c
      have := congrFun hvec (.inl c)
      simpa [H₂, gL, gU, Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using this
    have hcolR : gR ᵥ* H - gU ᵥ* U = 0 := by
      ext c
      have := congrFun hvec (.inr c)
      simp only [H₂, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.fromCols_apply_inr, Matrix.zero_apply, Matrix.neg_apply, mul_zero,
        Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib, Pi.zero_apply] at this
      simpa [gR, gU, Matrix.vecMul, dotProduct, sub_eq_add_neg] using this
    have hgU_memH : gU ᵥ* U ∈ H.generatedBy := by
      have heq : gU ᵥ* U = -(gL ᵥ* H) := eq_neg_of_add_eq_zero_right hcolL
      rw [heq]
      exact H.generatedBy.neg_mem (Matrix.mem_generatedBy_iff.mpr ⟨gL, rfl⟩)
    have hgU_memW : gU ᵥ* U ∈ W := by
      rw [← hU_gen]
      exact Matrix.mem_generatedBy_iff.mpr ⟨gU, rfl⟩
    have hgU_zero_vec : gU ᵥ* U = 0 := by
      have hinf : gU ᵥ* U ∈ H.generatedBy ⊓ W := ⟨hgU_memH, hgU_memW⟩
      rwa [hW.inf_eq_bot, Submodule.mem_bot] at hinf
    have hgL_zero_vec : gL ᵥ* H = 0 := by simpa [hgU_zero_vec] using hcolL
    have hgR_zero_vec : gR ᵥ* H = 0 := by simpa [hgU_zero_vec] using hcolR
    have hgL0 : ∀ i, gL i = 0 := Fintype.linearIndependent_iff.mp hli gL (by
      ext c; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul,
        Matrix.row_apply] using congrFun hgL_zero_vec c)
    have hgR0 : ∀ i, gR i = 0 := Fintype.linearIndependent_iff.mp hli gR (by
      ext c; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul,
        Matrix.row_apply] using congrFun hgR_zero_vec c)
    have hgU0 : ∀ j, gU j = 0 := Fintype.linearIndependent_iff.mp hU_li gU (by
      ext c; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul,
        Matrix.row_apply] using congrFun hgU_zero_vec c)
    intro idx
    rcases idx with ((i | i) | j)
    · exact hgL0 i
    · exact hgR0 i
    · exact hgU0 j

/-- Pivot-column submatrix `A` of `H` corresponding to the systematic coordinates `e ∘ Sum.inl`. -/
def pivotSubmatrix {F m ι r k : Type*} (H : Matrix m ι F) (e : r ⊕ k ≃ ι) : Matrix m r F :=
  Matrix.of fun i j ↦ H i (e (.inl j))

/-- **Claim 3.3 (`\label{Claim: syndrome_decoding}`, conversion formula)**:
if `C ≤ H.checkedBy` (for instance `H` is a parity-check matrix for `C`, or any subset of its rows)
and `sysParityCheck P = [I | P]` checks `TauCeti.reindex C e`, then
`pivotSubmatrix H e * sysParityCheck P = H.submatrix id e`, so every systematic syndrome equation
`[I | P] *ᵥ x = s` converts to `H *ᵥ (x ∘ e.symm) = pivotSubmatrix H e *ᵥ s`. -/
theorem claim_3_3_syndrome_conversion {F m ι r k : Type*} [Field F] [Fintype ι]
    [Fintype r] [Fintype k] [DecidableEq r]
    {C : TauCeti.LinearCode F ι} {H : Matrix m ι F} (hH : C ≤ H.checkedBy)
    (e : r ⊕ k ≃ ι) {P : Matrix r k F}
    (hsys : (sysParityCheck P).checkedBy = TauCeti.reindex C e) :
    pivotSubmatrix H e * sysParityCheck P = H.submatrix id e ∧
      ∀ (x : r ⊕ k → F),
        H *ᵥ (x ∘ e.symm) = pivotSubmatrix H e *ᵥ (sysParityCheck P *ᵥ x) := by
  have hmul : pivotSubmatrix H e * sysParityCheck P = H.submatrix id e := by
    classical
    ext i (j | l)
    · simp only [Matrix.mul_apply, pivotSubmatrix, Matrix.of_apply, sysParityCheck_apply_inl,
        Matrix.submatrix_apply, id_eq]
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ j) h
    · let c_sys : r ⊕ k → F := Sum.elim (-P *ᵥ Pi.single l 1) (Pi.single l 1)
      have hc_sys : c_sys ∈ (sysParityCheck P).checkedBy := by
        rw [Matrix.mem_checkedBy_iff, sysParityCheck_mulVec]
        ext a
        simp
      rw [hsys, TauCeti.mem_reindex] at hc_sys
      obtain ⟨c, hcC, hce⟩ := hc_sys
      have hHc : H *ᵥ c = 0 := Matrix.mem_checkedBy_iff.mp (hH hcC)
      have hi : (H *ᵥ c) i = 0 := congrFun hHc i
      have hsum : (H *ᵥ c) i = ∑ t : r ⊕ k, H i (e t) * c_sys t := by
        rw [Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hce t]
      rw [hsum, Fintype.sum_sum_type] at hi
      have hright : ∑ b : k, H i (e (.inr b)) * c_sys (.inr b) = H i (e (.inr l)) := by
        rw [Finset.sum_eq_single l]
        · simp [c_sys]
        · intro b _ hb; simp [c_sys, Pi.single_eq_of_ne hb]
        · intro h; exact absurd (Finset.mem_univ l) h
      have hleft : ∑ a : r, H i (e (.inl a)) * c_sys (.inl a) =
          -(∑ a : r, H i (e (.inl a)) * P a l) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hPa : (-P *ᵥ Pi.single l (1 : F)) a = -P a l := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        simp only [c_sys, Sum.elim_inl, hPa, mul_neg]
      rw [hleft, hright, neg_add_eq_zero] at hi
      simpa [Matrix.mul_apply, pivotSubmatrix, sysParityCheck_apply_inr] using hi
  refine ⟨hmul, fun x ↦ ?_⟩
  rw [Matrix.mulVec_mulVec, hmul]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun t _ ↦ by simp

private def reindexLinearEquiv {F ι κ : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) : C ≃ₗ[F] TauCeti.reindex C e where
  toFun c := ⟨c.1 ∘ e, TauCeti.mem_reindex.mpr ⟨c.1, c.2, fun _ ↦ rfl⟩⟩
  invFun y := ⟨y.1 ∘ e.symm, by
    obtain ⟨c, hc, hce⟩ := TauCeti.mem_reindex.mp y.2
    have : y.1 ∘ e.symm = c := by ext a; simpa using (hce (e.symm a)).symm
    rwa [this]⟩
  left_inv c := by ext a; simp
  right_inv y := by ext a; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If `H` is a full-row-rank parity-check matrix for `C` (with `|m| = |r|`), then the pivot
submatrix `pivotSubmatrix H e` is invertible (`IsUnit`), giving a bidirectional equivalence
`sysParityCheck P *ᵥ x = s ↔ H *ᵥ (x ∘ e.symm) = pivotSubmatrix H e *ᵥ s`. -/
theorem claim_3_3_isUnit_pivotSubmatrix {F m ι r k : Type*} [Field F] [Finite m] [Fintype ι]
    [Fintype r] [Fintype k] [DecidableEq r]
    {C : TauCeti.LinearCode F ι} {H : Matrix m ι F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row)
    (e : r ⊕ k ≃ ι) {P : Matrix r k F}
    (hsys : (sysParityCheck P).checkedBy = TauCeti.reindex C e) :
    Function.Bijective (pivotSubmatrix H e).mulVecLin := by
  classical
  have _ : Fintype m := Fintype.ofFinite m
  have hH_eq : H.checkedBy = C := by
    ext x
    rw [Matrix.mem_checkedBy_iff]
    exact (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH x).symm
  have hcard : Fintype.card m = Fintype.card r := by
    have h1 :=
      TauCeti.LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent hH hli
    have h2 : Module.finrank F (sysParityCheck P).checkedBy = Fintype.card k :=
      finrank_checkedBy_sysParityCheck P
    have hdim_eq : Module.finrank F C = Fintype.card k := by
      have h3 : Module.finrank F (TauCeti.reindex C e) = Module.finrank F C :=
        (reindexLinearEquiv C e).symm.finrank_eq
      rw [← h3, ← hsys, h2]
    have hcard_ι : Fintype.card ι = Fintype.card r + Fintype.card k := by
      rw [← Fintype.card_sum]
      exact (Fintype.card_congr e).symm
    omega
  have hsurj : Function.Surjective (pivotSubmatrix H e).mulVecLin := by
    intro y
    have hH_surj : Function.Surjective H.mulVecLin := by
      have hrk : H.rank = Fintype.card m := by
        have hgen : Module.finrank F H.generatedBy = Fintype.card m := by
          rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli]
        have hdual := Submodule.finrank_add_finrank_euclideanDual H.generatedBy
        rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy] at hdual
        have h2 := rank_add_finrank_checkedBy H
        omega
      have htop : LinearMap.range H.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using hrk)
      exact LinearMap.range_eq_top.mp htop
    obtain ⟨z, hz⟩ := hH_surj y
    refine ⟨sysParityCheck P *ᵥ (z ∘ e), ?_⟩
    have h2 := (claim_3_3_syndrome_conversion (le_of_eq hH_eq.symm) e hsys).2 (z ∘ e)
    have hcomp : (z ∘ e) ∘ e.symm = z := by ext a; simp
    rw [hcomp] at h2
    exact h2.symm.trans hz
  refine ⟨?_, hsurj⟩
  have hinj : LinearMap.ker (pivotSubmatrix H e).mulVecLin = ⊥ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (pivotSubmatrix H e).mulVecLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, hcard] at h1
    exact Submodule.finrank_eq_zero.mp (by omega)
  exact LinearMap.ker_eq_bot.mp hinj

/-- Column-sparsity weight bound: if every column of `A` has Hamming weight at most `d`,
then `hammingNorm (A *ᵥ v) ≤ d * hammingNorm v`. -/
theorem hammingNorm_mulVec_le_of_colWeight_le {F m n : Type*} [Semiring F] [DecidableEq F]
    [Fintype m] [Fintype n] (A : Matrix m n F) {d : ℕ}
    (hcol : ∀ j : n, hammingNorm (A.col j) ≤ d) (v : n → F) :
    hammingNorm (A *ᵥ v) ≤ d * hammingNorm v := by
  classical
  let S : Finset n := Finset.univ.filter fun j ↦ v j ≠ 0
  have hsub : (Finset.univ.filter fun i : m ↦ (A *ᵥ v) i ≠ 0) ⊆
      S.biUnion fun j ↦ Finset.univ.filter fun i : m ↦ A i j ≠ 0 := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_biUnion]
    by_contra hall
    push Not at hall
    apply hi.2
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : v j = 0
    · simp [hj]
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hAij : A i j = 0 := by
        by_contra hne
        exact hall j hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hAij]
  calc hammingNorm (A *ᵥ v)
      = (Finset.univ.filter fun i : m ↦ (A *ᵥ v) i ≠ 0).card := rfl
    _ ≤ (S.biUnion fun j ↦ Finset.univ.filter fun i : m ↦ A i j ≠ 0).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ S, (Finset.univ.filter fun i : m ↦ A i j ≠ 0).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ S, d := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = S.card * d := by simp
    _ = d * hammingNorm v := by rw [mul_comm]; rfl

end Claims32_33

/-! ### 3. Section 3 matrix `H' = [[I, P], [Pᵀ, I]]` and Theorem 3.1 -/

section NoisyHPrime

/-- The symmetric matrix `H' = [[I_r, P], [Pᵀ, I_k]]` of Theorem 3.1. -/
def noisyHPrime {F r k : Type*} [Semiring F] [DecidableEq r] [DecidableEq k]
    (P : Matrix r k F) : Matrix (r ⊕ k) (r ⊕ k) F :=
  Matrix.fromBlocks (1 : Matrix r r F) P Pᵀ (1 : Matrix k k F)

/-- `noisyHPrime P` is symmetric. -/
theorem noisyHPrime_transpose {F r k : Type*} [Semiring F] [DecidableEq r] [DecidableEq k]
    (P : Matrix r k F) :
    (noisyHPrime P)ᵀ = noisyHPrime P := by
  simp [noisyHPrime, Matrix.fromBlocks_transpose]

/-- Evaluation of `noisyHPrime P *ᵥ Sum.elim u v`. -/
theorem noisyHPrime_mulVec {F r k : Type*} [Semiring F] [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (P : Matrix r k F) (u : r → F) (v : k → F) :
    noisyHPrime P *ᵥ Sum.elim u v = Sum.elim (u + P *ᵥ v) (Pᵀ *ᵥ u + v) := by
  ext (i | j)
  · simp [noisyHPrime, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [noisyHPrime, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- When `ker([I | P])` is self-orthogonal over a characteristic-`2` field, `Pᵀ * P = I_k`. -/
theorem transpose_mul_eq_one_of_isSelfOrthogonal {F r k : Type*} [Field F] [CharP F 2]
    [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k] {P : Matrix r k F}
    (hso : (sysParityCheck P).checkedBy.IsSelfOrthogonal) :
    Pᵀ * P = 1 := by
  rw [← generatedBy_sysDualParityCheck_eq_checkedBy,
    Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero] at hso
  ext a b
  have hab := congrFun (congrFun hso a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    sysDualParityCheck_apply_inl, sysDualParityCheck_apply_inr] at hab
  have h1 : ∑ j : k, (if a = j then (1 : F) else 0) * (if b = j then (1 : F) else 0) =
      if a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases h : a = b <;> simp [h, eq_comm]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [h1] at hab
  have heq := CharTwo.add_eq_zero.mp hab
  simpa [Matrix.mul_apply, Matrix.one_apply] using heq

/-- When `ker([I | P])` is self-orthogonal over a characteristic-`2` field,
`ker(noisyHPrime P) = ker([I | P])`. -/
theorem checkedBy_noisyHPrime_eq {F r k : Type*} [Field F] [CharP F 2]
    [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k] {P : Matrix r k F}
    (hso : (sysParityCheck P).checkedBy.IsSelfOrthogonal) :
    (noisyHPrime P).checkedBy = (sysParityCheck P).checkedBy := by
  have hPtP := transpose_mul_eq_one_of_isSelfOrthogonal hso
  ext x
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff, ← Sum.elim_comp_inl_inr x,
    noisyHPrime_mulVec, sysParityCheck_mulVec]
  constructor
  · intro h
    ext i; exact congrFun h (.inl i)
  · intro h
    have hu : x ∘ Sum.inl = P *ᵥ (x ∘ Sum.inr) := by
      ext i; exact CharTwo.add_eq_zero.mp (congrFun h i)
    ext (i | j)
    · exact congrFun h i
    · simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply]
      rw [hu, Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
      exact CharTwo.add_self_eq_zero _

/-- **Theorem 3.1 (Exact HGP parameters)**: for any nontrivial `[n, k, d]` linear code `C` over a
characteristic-`2` field `F` and any systematic parity-check matrix `[I | P]` of `C^{(2)}`,
the HGP code `HGP(H', H')` with `H' = [[I, P], [Pᵀ, I]]` has exact parameters `[[8n², 2k², 2d]]`.
-/
theorem thm_main_formal_noisy_params {F ι r k : Type*} [Field F] [CharP F 2] [DecidableEq F]
    [Fintype ι] [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k]
    {C : TauCeti.LinearCode F ι} (hC_ne : C ≠ ⊥)
    (e : r ⊕ k ≃ ι ⊕ ι) {P : Matrix r k F}
    (hsys : (sysParityCheck P).checkedBy = TauCeti.reindex (duplicatedCode C) e) :
    let Q := hgpCSS (noisyHPrime P) (noisyHPrime P)
    Fintype.card (((r ⊕ k) × (r ⊕ k)) ⊕ ((r ⊕ k) × (r ⊕ k))) = 8 * (Fintype.card ι) ^ 2 ∧
      Q.logicalDim = 2 * (Module.finrank F C) ^ 2 ∧
      Q.minDistance = 2 * (C : Set (ι → F)).hammingMinDist := by
  have hso : (sysParityCheck P).checkedBy.IsSelfOrthogonal := by
    rw [hsys]
    have hso2 := isSelfOrthogonal_duplicatedCode C
    rw [Submodule.isSelfOrthogonal_iff_le] at hso2 ⊢
    intro u hu
    rw [Submodule.mem_euclideanDual]
    intro v hv
    obtain ⟨u', hu', hu_eq⟩ := TauCeti.mem_reindex.mp hu
    obtain ⟨v', hv', hv_eq⟩ := TauCeti.mem_reindex.mp hv
    have hdot : v ⬝ᵥ u = v' ⬝ᵥ u' := by
      simp only [dotProduct]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [hu_eq t, hv_eq t]
    rw [hdot]
    exact Submodule.mem_euclideanDual.mp (hso2 hu') v' hv'
  have hker := checkedBy_noisyHPrime_eq hso
  have hsym := noisyHPrime_transpose P
  have hcard_rk : Fintype.card (r ⊕ k) = 2 * Fintype.card ι := by
    rw [Fintype.card_congr e, Fintype.card_sum]
    ring
  have hequiv : duplicatedCode C ≃ₗ[F] (noisyHPrime P).checkedBy := by
    rw [hker, hsys]
    exact reindexLinearEquiv (duplicatedCode C) e
  have hdim_ker : Module.finrank F (noisyHPrime P).checkedBy = Module.finrank F C := by
    rw [← hequiv.finrank_eq, finrank_duplicatedCode]
  have hker_ne : (noisyHPrime P).checkedBy ≠ ⊥ := by
    intro hbot
    have hpos : 0 < Module.finrank F C :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hC_ne)
    rw [hbot, finrank_bot] at hdim_ker
    omega
  have hdist_ker : ((noisyHPrime P).checkedBy : Set (r ⊕ k → F)).hammingMinDist =
      2 * (C : Set (ι → F)).hammingMinDist := by
    rw [hker, hsys, ← hammingMinDist_duplicatedCode C]
    have hN1 : (TauCeti.reindex (duplicatedCode C) e : Set (r ⊕ k → F)).Nontrivial := by
      rw [← hsys, ← hker]
      obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      exact ⟨c, hc, 0, Submodule.zero_mem _, hc0⟩
    have hN2 : (duplicatedCode C : Set (ι ⊕ ι → F)).Nontrivial := by
      obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
      exact ⟨Sum.elim c c, mem_duplicatedCode_iff.mpr ⟨c, hc, rfl⟩, 0, Submodule.zero_mem _,
        fun h ↦ hc0 (funext fun i ↦ congrFun h (.inl i))⟩
    have hdist_eq : ∀ u v : ι ⊕ ι → F,
        hammingDist (fun x ↦ u (e x)) (fun x ↦ v (e x)) = hammingDist u v := fun u v ↦ by
      simp only [hammingDist, Finset.card_filter]
      exact Equiv.sum_comp e (fun a ↦ if u a ≠ v a then 1 else 0)
    apply le_antisymm
    · obtain ⟨u, hu, v, hv, huv, hduv⟩ := Set.exists_hammingDist_eq_hammingMinDist hN2
      have hle := Set.hammingMinDist_le
        (C := (TauCeti.reindex (duplicatedCode C) e : Set (r ⊕ k → F)))
        (TauCeti.mem_reindex.mpr ⟨u, hu, fun _ ↦ rfl⟩)
        (TauCeti.mem_reindex.mpr ⟨v, hv, fun _ ↦ rfl⟩)
        (fun h ↦ huv (funext fun a ↦ by simpa using congrFun h (e.symm a)))
      rw [hdist_eq, hduv] at hle
      exact hle
    · rw [Set.le_hammingMinDist_iff hN1]
      intro x hx y hy hxy
      obtain ⟨u, hu, hxu⟩ := TauCeti.mem_reindex.mp hx
      obtain ⟨v, hv, hyv⟩ := TauCeti.mem_reindex.mp hy
      have hx_eq : x = fun t ↦ u (e t) := funext fun t ↦ (hxu t).symm
      have hy_eq : y = fun t ↦ v (e t) := funext fun t ↦ (hyv t).symm
      have huv : u ≠ v := fun h ↦ hxy (by rw [hx_eq, hy_eq, h])
      rw [hx_eq, hy_eq, hdist_eq]
      exact Set.hammingMinDist_le hu hv huv
  refine ⟨?_, ?_, ?_⟩
  · rw [hgpCSS_length, hcard_rk]
    ring
  · rw [hgpCSS_logicalDim_self_symm (noisyHPrime P) hsym, hdim_ker]
  · rw [hgpCSS_minDistance_self_symm (noisyHPrime P) hsym hker_ne, hdist_ker]

/-- Systematic syndrome decoder for `C^{(2)}` obtained from a classical syndrome decoder `D_C`
for `H` via Claims 3.2 and 3.3 (`2` calls to `D_C`). -/
def duplicatedSysDecode {F m ι r k : Type*} [Semiring F] [Fintype r]
    (H : Matrix m ι F) (e : r ⊕ k ≃ ι ⊕ ι) (D_C : (m → F) → (ι → F))
    (s : r → F) : r ⊕ k → F :=
  let Hdiag : Matrix (m ⊕ m) (ι ⊕ ι) F := Matrix.fromBlocks H 0 0 H
  let s' : m ⊕ m → F := pivotSubmatrix Hdiag e *ᵥ s
  let wL : ι → F := D_C (fun i ↦ s' (.inl i))
  let wR : ι → F := D_C (fun i ↦ s' (.inr i))
  fun t ↦ Sum.elim wL wR (e t)

/-- Correctness of `duplicatedSysDecode`: if `D_C` is a noiseless syndrome decoder for `H` up to
weight `t`, then `duplicatedSysDecode H e D_C` is a noiseless syndrome decoder for
`sysParityCheck P` up to weight `t`. -/
theorem isSyndromeDecoder_duplicatedSysDecode {F m ι r k : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype r] [Fintype k] [DecidableEq r]
    {C : TauCeti.LinearCode F ι} {H : Matrix m ι F} (hH : C.IsParityCheckMatrix H)
    (e : r ⊕ k ≃ ι ⊕ ι) {P : Matrix r k F}
    (hsys : (sysParityCheck P).checkedBy = TauCeti.reindex (duplicatedCode C) e)
    {t : ℕ} {D_C : (m → F) → (ι → F)} (hD : IsSyndromeDecoder H t D_C) :
    IsSyndromeDecoder (sysParityCheck P) t (duplicatedSysDecode H e D_C) := by
  intro w hwt
  let Hdiag : Matrix (m ⊕ m) (ι ⊕ ι) F := Matrix.fromBlocks H 0 0 H
  have hle : duplicatedCode C ≤ Hdiag.checkedBy := by
    intro v hv
    obtain ⟨c, hc, rfl⟩ := mem_duplicatedCode_iff.mp hv
    have hHc : H *ᵥ c = 0 := (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH c).mp hc
    rw [Matrix.mem_checkedBy_iff]
    ext (i | i)
    · simpa [Hdiag, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hHc i
    · simpa [Hdiag, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hHc i
  have hconv := (claim_3_3_syndrome_conversion hle e hsys).2 w
  let vL : ι → F := fun i ↦ (w ∘ e.symm) (.inl i)
  let vR : ι → F := fun i ↦ (w ∘ e.symm) (.inr i)
  have hv_eq : w ∘ e.symm = Sum.elim vL vR := by ext (i | i) <;> rfl
  have hwt_v : hammingNorm vL + hammingNorm vR = hammingNorm w := by
    rw [← hammingNorm_sumElim, ← hv_eq]
    simp only [hammingNorm, Finset.card_filter, Function.comp_apply]
    exact Equiv.sum_comp e.symm (fun a ↦ if w a ≠ 0 then 1 else 0)
  have hdiag_mul : Hdiag *ᵥ (w ∘ e.symm) = Sum.elim (H *ᵥ vL) (H *ᵥ vR) := by
    rw [hv_eq]
    ext (i | i)
    · simp [Hdiag, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [Hdiag, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hsL : (fun i ↦ (pivotSubmatrix Hdiag e *ᵥ (sysParityCheck P *ᵥ w)) (.inl i)) =
      H *ᵥ vL := by
    ext i; rw [← hconv, hdiag_mul]; rfl
  have hsR : (fun i ↦ (pivotSubmatrix Hdiag e *ᵥ (sysParityCheck P *ᵥ w)) (.inr i)) =
      H *ᵥ vR := by
    ext i; rw [← hconv, hdiag_mul]; rfl
  have hwL : D_C (fun i ↦ (pivotSubmatrix Hdiag e *ᵥ (sysParityCheck P *ᵥ w)) (.inl i)) = vL := by
    rw [hsL]; exact hD vL (by omega)
  have hwR : D_C (fun i ↦ (pivotSubmatrix Hdiag e *ᵥ (sysParityCheck P *ᵥ w)) (.inr i)) = vR := by
    rw [hsR]; exact hD vR (by omega)
  ext a
  simp only [duplicatedSysDecode]
  change Sum.elim (D_C fun i ↦ (pivotSubmatrix Hdiag e *ᵥ (sysParityCheck P *ᵥ w)) (.inl i))
    (D_C fun i ↦ (pivotSubmatrix Hdiag e *ᵥ (sysParityCheck P *ᵥ w)) (.inr i)) (e a) = w a
  rw [hwL, hwR, ← hv_eq]
  simp

/-- Two-pass quantum syndrome decoder for `hgpHX (noisyHPrime P) (noisyHPrime P)` built from a
systematic syndrome decoder `D_sys` for `[I | P]`. Uses `2n + k` calls to `D_sys` (hence `4n + 2k`
calls to the base decoder `D_C`). -/
def hgpNoisyDecodeX {F r k : Type*} [Semiring F] [Fintype r] [Fintype k]
    [DecidableEq r] [DecidableEq k] (P : Matrix r k F)
    (D_sys : (r → F) → (r ⊕ k → F))
    (s : (r ⊕ k) × (r ⊕ k) → F) :
    ((r ⊕ k) × (r ⊕ k) → F) × ((r ⊕ k) × (r ⊕ k) → F) :=
  let S : Matrix (r ⊕ k) (r ⊕ k) F := toMat s
  let Ytilde : Matrix (r ⊕ k) (r ⊕ k) F :=
    Matrix.of fun i j ↦ D_sys (fun a ↦ S i (.inl a)) j
  let Etilde : Matrix (r ⊕ k) (r ⊕ k) F := S + Ytilde * noisyHPrime P
  let Xhat : Matrix (r ⊕ k) (r ⊕ k) F :=
    Matrix.of fun i j ↦
      match j with
      | .inl _ => 0
      | .inr b => D_sys (fun a ↦ Etilde (.inl a) (.inr b)) i
  (ofMat Xhat, ofMat Ytilde)

/-- **Theorem 3.1 (Noiseless quantum syndrome decoding modulo stabilizers)**:
for `H' = noisyHPrime P` (with `ker([I | P])` self-orthogonal in characteristic `2`), given a
syndrome decoder `D_sys` for `sysParityCheck P` correcting up to `t` errors (constructed from a
classical decoder for `H` via `duplicatedSysDecode`), `hgpNoisyDecodeX` recovers `(x', y')`
equivalent to `(x, y)` modulo `(hgpCSS H' H').zStabilizer` whenever
`hammingNorm x + hammingNorm y ≤ t`. -/
theorem thm_main_formal_noisy_noiseless_decodeX {F r k : Type*} [Field F] [CharP F 2]
    [DecidableEq F] [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k]
    {P : Matrix r k F} (hso : (sysParityCheck P).checkedBy.IsSelfOrthogonal)
    {t : ℕ} {D_sys : (r → F) → (r ⊕ k → F)}
    (hD : IsSyndromeDecoder (sysParityCheck P) t D_sys)
    (x y : (r ⊕ k) × (r ⊕ k) → F) (hwt : hammingNorm x + hammingNorm y ≤ t) :
    let H' := noisyHPrime P
    let res := hgpNoisyDecodeX P D_sys (hgpHX H' H' *ᵥ Sum.elim x y)
    Sum.elim res.1 res.2 - Sum.elim x y ∈ (hgpCSS H' H').zStabilizer := by
  have hPtP := transpose_mul_eq_one_of_isSelfOrthogonal hso
  have hsym := noisyHPrime_transpose P
  let H' := noisyHPrime P
  let X := toMat x
  let Y := toMat y
  let S := toMat (hgpHX H' H' *ᵥ Sum.elim x y)
  have hS_eq : S = H' * X + Y * H' := by
    have h := toMat_hgpHX_mulVec H' H' X Y
    rw [ofMat_toMat, ofMat_toMat] at h
    exact h
  let U : Matrix (r ⊕ k) (r ⊕ k) F := Matrix.of fun i j ↦
    match j with
    | .inl a => X i (.inl a)
    | .inr _ => 0
  let X' : Matrix (r ⊕ k) (r ⊕ k) F := X + U * H'
  let Y' : Matrix (r ⊕ k) (r ⊕ k) F := Y + H' * U
  have hY'_row : ∀ i : r ⊕ k,
      D_sys (fun a ↦ S i (.inl a)) = Y'.row i := by
    intro i
    have hsyn : (fun a ↦ S i (.inl a)) = sysParityCheck P *ᵥ Y'.row i := by
      ext a
      have h1 : (H' * X) i (.inl a) = (H' * U) i (.inl a) := by
        simp [Matrix.mul_apply, U]
      have h2 : (Y * H') i (.inl a) = Y i (.inl a) + ∑ b : k, P a b * Y i (.inr b) := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, H', noisyHPrime,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply,
          Matrix.transpose_apply]
        congr 1
        · rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ a) h
        · refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      have h3 : ∀ b : k, (H' * U) i (.inr b) = 0 := fun b ↦ by
        simp [Matrix.mul_apply, U]
      have h4 : ∑ x_1 : r, (if a = x_1 then (1 : F) else 0) *
          (Y i (.inl x_1) + (H' * U) i (.inl x_1)) =
          Y i (.inl a) + (H' * U) i (.inl a) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ a) h
      have h5 : ∑ b : k, P a b * (Y i (.inr b) + (H' * U) i (.inr b)) =
          ∑ b : k, P a b * Y i (.inr b) :=
        Finset.sum_congr rfl fun b _ ↦ by rw [h3 b, add_zero]
      have hLHS : S i (.inl a) = (H' * X) i (.inl a) + (Y * H') i (.inl a) := by
        rw [hS_eq]; rfl
      have hRHS : (sysParityCheck P *ᵥ Y'.row i) a =
          (∑ x_1 : r, (if a = x_1 then (1 : F) else 0) *
            (Y i (.inl x_1) + (H' * U) i (.inl x_1))) +
          (∑ b : k, P a b * (Y i (.inr b) + (H' * U) i (.inr b))) := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sysParityCheck_apply_inl,
          sysParityCheck_apply_inr, Matrix.row_apply, Y', Matrix.add_apply]
      rw [hLHS, hRHS, h1, h2, h4, h5]
      ring
    rw [hsyn]
    apply hD (Y'.row i)
    have htri := TauCeti.hammingNorm_add_le (Y.row i) ((H' * U).row i)
    have hrow_eq : Y'.row i = Y.row i + (H' * U).row i := by ext j; rfl
    have hwtY : hammingNorm (Y.row i) ≤ hammingNorm y := by
      simpa [Y] using hammingNorm_row_le_ofMat Y i
    have hwtU : hammingNorm (ofMat U) ≤ hammingNorm x := by
      have hsub : (Finset.univ.filter fun p : (r ⊕ k) × (r ⊕ k) ↦ ofMat U p ≠ 0) ⊆
          Finset.univ.filter fun p : (r ⊕ k) × (r ⊕ k) ↦ x p ≠ 0 := by
        intro ⟨i', j'⟩ hp
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        cases j' with
        | inl a => simpa [U, X] using hp.2
        | inr b => exfalso; exact hp.2 (by simp [ofMat_apply, U])
      exact Finset.card_le_card hsub
    have hwtHU : hammingNorm ((H' * U).row i) ≤ hammingNorm x :=
      (hammingNorm_row_mul_le H' U i).trans hwtU
    rw [hrow_eq]
    omega
  have hYtilde_eq : (Matrix.of fun i j ↦ D_sys (fun a ↦ S i (.inl a)) j) = Y' := by
    ext i j; simp [hY'_row]
  have hX'_inl : ∀ i a, X' i (.inl a) = 0 := by
    intro i a
    have hUH : (U * H') i (.inl a) = X i (.inl a) := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, U, H', noisyHPrime, Matrix.of_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp only [X', Matrix.add_apply, hUH]
    exact CharTwo.add_self_eq_zero _
  have hEtilde_eq : S + Y' * H' = H' * X' := by
    rw [hS_eq]
    ext i j
    have h1 : (Y' * H') i j = (Y * H') i j + (H' * U * H') i j := by
      simp [Y', Matrix.add_mul]
    have h2 : (H' * X') i j = (H' * X) i j + (H' * U * H') i j := by
      simp [X', Matrix.mul_add, Matrix.mul_assoc]
    simp only [Matrix.add_apply, h1, h2]
    have hself : (Y * H') i j + (Y * H') i j = 0 := CharTwo.add_self_eq_zero _
    calc (H' * X) i j + (Y * H') i j + ((Y * H') i j + (H' * U * H') i j)
        = (H' * X) i j + ((Y * H') i j + (Y * H') i j) + (H' * U * H') i j := by ring
      _ = (H' * X) i j + (H' * U * H') i j := by rw [hself, add_zero]
  have hX'_col : ∀ b : k,
      D_sys (fun a ↦ (H' * X') (.inl a) (.inr b)) = X'.col (.inr b) := by
    intro b
    have hsyn : (fun a ↦ (H' * X') (.inl a) (.inr b)) =
        sysParityCheck P *ᵥ X'.col (.inr b) := by
      ext a
      simp [H', noisyHPrime, sysParityCheck_apply_inl, sysParityCheck_apply_inr, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hsyn]
    apply hD (X'.col (.inr b))
    have hsub : (Finset.univ.filter fun i : r ⊕ k ↦ X'.col (.inr b) i ≠ 0) ⊆
        Finset.univ.filter fun i : r ⊕ k ↦ X.row i ≠ 0 := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, fun hrow ↦ hi.2 ?_⟩
      simp only [X', Matrix.col_apply, Matrix.add_apply, Matrix.mul_apply, U, Matrix.of_apply]
      have hXib : X i (.inr b) = 0 := congrFun hrow (.inr b)
      rw [hXib, zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      cases j with
      | inl a =>
        have hXia : X i (.inl a) = 0 := congrFun hrow (.inl a)
        simp [hXia]
      | inr _ => simp
    have hwtX' : hammingNorm (X'.col (.inr b)) ≤ hammingNorm x :=
      (Finset.card_le_card hsub).trans (by simpa [X] using card_nonzero_rows_le_hammingNorm X)
    omega
  have hXhat_eq : (Matrix.of fun i j ↦
      match j with
      | .inl _ => 0
      | .inr b => D_sys (fun a ↦ (S + Y' * H') (.inl a) (.inr b)) i) = X' := by
    ext i j
    cases j with
    | inl a => simp [hX'_inl]
    | inr b =>
      simp only [Matrix.of_apply, hEtilde_eq]
      exact congrFun (hX'_col b) i
  have hres : hgpNoisyDecodeX P D_sys (hgpHX H' H' *ᵥ Sum.elim x y) = (ofMat X', ofMat Y') := by
    dsimp only [hgpNoisyDecodeX]
    change (ofMat (Matrix.of fun i j ↦ match j with
        | .inl _ => 0
        | .inr b => D_sys (fun a ↦ (S +
            (Matrix.of fun i' j' ↦ D_sys (fun a' ↦ S i' (.inl a')) j') * H') (.inl a) (.inr b)) i),
      ofMat (Matrix.of fun i j ↦ D_sys (fun a ↦ S i (.inl a)) j)) = (ofMat X', ofMat Y')
    rw [hYtilde_eq, hXhat_eq]
  change Sum.elim (hgpNoisyDecodeX P D_sys (hgpHX H' H' *ᵥ Sum.elim x y)).1
      (hgpNoisyDecodeX P D_sys (hgpHX H' H' *ᵥ Sum.elim x y)).2 - Sum.elim x y ∈
    (hgpCSS H' H').zStabilizer
  rw [hres]
  have hdiff : Sum.elim (ofMat X') (ofMat Y') - Sum.elim x y =
      Sum.elim (ofMat (U * H')) (ofMat (H' * U)) := by
    ext (p | q)
    · simp only [Pi.sub_apply, Sum.elim_inl, ofMat_apply, X', Matrix.add_apply,
        CharTwo.sub_eq_add]
      have hx_eq : x p = X p.1 p.2 := (toMat_apply x p.1 p.2).symm
      rw [hx_eq]
      have hself : X p.1 p.2 + X p.1 p.2 = 0 := CharTwo.add_self_eq_zero _
      calc X p.1 p.2 + (U * H') p.1 p.2 + X p.1 p.2
          = (X p.1 p.2 + X p.1 p.2) + (U * H') p.1 p.2 := by ring
        _ = (U * H') p.1 p.2 := by rw [hself, zero_add]
    · simp only [Pi.sub_apply, Sum.elim_inr, ofMat_apply, Y', Matrix.add_apply,
        CharTwo.sub_eq_add]
      have hy_eq : y q = Y q.1 q.2 := (toMat_apply y q.1 q.2).symm
      rw [hy_eq]
      have hself : Y q.1 q.2 + Y q.1 q.2 = 0 := CharTwo.add_self_eq_zero _
      calc Y q.1 q.2 + (H' * U) q.1 q.2 + Y q.1 q.2
          = (Y q.1 q.2 + Y q.1 q.2) + (H' * U) q.1 q.2 := by ring
        _ = (H' * U) q.1 q.2 := by rw [hself, zero_add]
  rw [hdiff, mem_hgpCSS_zStabilizer_iff]
  exact ⟨U, rfl, rfl⟩

/-! ### 4. Public 0-sorry disproof of exact noisy-syndrome recovery for `H'` and `HGP(H', H')` -/

/-- Structural obstruction in Theorem 3.1: for **every** nontrivial linear code `C ⊆ F^ι` over a
characteristic-`2` field `F` and **every** systematic parity-check matrix `[I | P]` of
`duplicatedCode C` (under any coordinate permutation `e`), there exists a weight-`1` vector `v₀`
with `v₀ ∉ ker(H')` and `hammingNorm (H' *ᵥ v₀) = 2`. -/
theorem exists_weight_one_image_weight_two_noisyHPrime {F ι r k : Type*} [Field F] [CharP F 2]
    [DecidableEq F] [Finite ι] [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k]
    {C : TauCeti.LinearCode F ι} (hC_ne : C ≠ ⊥)
    (e : r ⊕ k ≃ ι ⊕ ι) {P : Matrix r k F}
    (hsys : (sysParityCheck P).checkedBy = TauCeti.reindex (duplicatedCode C) e) :
    ∃ v₀ : r ⊕ k → F,
      hammingNorm v₀ = 1 ∧
      v₀ ∉ (noisyHPrime P).checkedBy ∧
      hammingNorm (noisyHPrime P *ᵥ v₀) = 2 := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hk_pos : 0 < Fintype.card k := by
    have h1 : Module.finrank F (sysParityCheck P).checkedBy = Fintype.card k :=
      finrank_checkedBy_sysParityCheck P
    have h2 : Module.finrank F C = Fintype.card k := by
      have heq : duplicatedCode C ≃ₗ[F] (sysParityCheck P).checkedBy := by
        rw [hsys]
        exact reindexLinearEquiv (duplicatedCode C) e
      rw [← finrank_duplicatedCode C, heq.finrank_eq, h1]
    have hpos : 0 < Module.finrank F C :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hC_ne)
    omega
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hk_pos
  let t₀ : ι ⊕ ι := e (.inr j₀)
  let t₀_twin : ι ⊕ ι := t₀.swap
  have htwin_ne : t₀_twin ≠ t₀ := by
    dsimp only [t₀_twin]
    cases h : t₀ <;> simp
  have htwin_eq : ∀ c ∈ duplicatedCode C, c t₀_twin = c t₀ := by
    intro c hc
    obtain ⟨w, _, rfl⟩ := mem_duplicatedCode_iff.mp hc
    dsimp only [t₀_twin]
    cases h : t₀ <;> simp
  have hrow_mem : ∀ j : k, (sysDualParityCheck P).row j ∈ (sysParityCheck P).checkedBy := by
    intro j
    rw [← generatedBy_sysDualParityCheck_eq_checkedBy]
    exact Matrix.mem_generatedBy_iff.mpr ⟨Pi.single j 1, by
      ext c; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
  have htwin_inl : ∃ i₀ : r, e.symm t₀_twin = .inl i₀ := by
    cases h : e.symm t₀_twin with
    | inl i₀ => exact ⟨i₀, rfl⟩
    | inr j₁ =>
      exfalso
      have hj1_ne : j₁ ≠ j₀ := by
        intro heq
        apply htwin_ne
        have := congrArg e h
        simpa [heq, t₀] using this
      have hrj0 := hrow_mem j₀
      rw [hsys, TauCeti.mem_reindex] at hrj0
      obtain ⟨c, hc, hce⟩ := hrj0
      have h1 := htwin_eq c hc
      have h2 := hce (.inr j₁)
      have h3 := hce (.inr j₀)
      have he_j1 : e (.inr j₁) = t₀_twin := by
        have := congrArg e h; simpa using this.symm
      rw [he_j1] at h2
      have hval1 : (sysDualParityCheck P).row j₀ (.inr j₁) = 0 := by
        simp [sysDualParityCheck_apply_inr, hj1_ne.symm]
      have hval0 : (sysDualParityCheck P).row j₀ (.inr j₀) = 1 := by
        simp [sysDualParityCheck_apply_inr]
      rw [hval1] at h2
      rw [hval0] at h3
      have : (0 : F) = 1 := h2.symm.trans (h1.trans h3)
      exact zero_ne_one this
  obtain ⟨i₀, hi₀⟩ := htwin_inl
  have he_i0 : e (.inl i₀) = t₀_twin := by
    have := congrArg e hi₀; simpa using this.symm
  have hP_row : ∀ j : k, P i₀ j = if j = j₀ then 1 else 0 := by
    intro j
    have hrj := hrow_mem j
    rw [hsys, TauCeti.mem_reindex] at hrj
    obtain ⟨c, hc, hce⟩ := hrj
    have h1 := htwin_eq c hc
    have h2 := hce (.inl i₀)
    have h3 := hce (.inr j₀)
    rw [he_i0] at h2
    have hval1 : (sysDualParityCheck P).row j (.inl i₀) = P i₀ j := by
      simp [sysDualParityCheck_apply_inl]
    have hval0 : (sysDualParityCheck P).row j (.inr j₀) = if j = j₀ then 1 else 0 := by
      simp [sysDualParityCheck_apply_inr]
    rw [hval1] at h2
    rw [hval0] at h3
    exact h2.symm.trans (h1.trans h3)
  let v₀ : r ⊕ k → F := Pi.single (.inl i₀) (1 : F)
  have hmul : noisyHPrime P *ᵥ v₀ =
      Sum.elim (Pi.single i₀ (1 : F)) (Pi.single j₀ (1 : F)) := by
    have hv₀_eq : v₀ = Sum.elim (Pi.single i₀ (1 : F)) 0 := by
      ext (i | j)
      · simp [v₀, Pi.single_apply]
      · simp [v₀]
    rw [hv₀_eq, noisyHPrime_mulVec, Matrix.mulVec_zero, add_zero, add_zero]
    congr 1
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hP_row j, eq_comm]
  refine ⟨v₀, ?_, ?_, ?_⟩
  · simp [v₀, hammingNorm, Finset.card_filter, Pi.single_apply]
  · intro hmem
    have h0 := Matrix.mem_checkedBy_iff.mp hmem
    rw [hmul] at h0
    have := congrFun h0 (.inl i₀)
    simp at this
  · rw [hmul, hammingNorm_sumElim]
    simp [hammingNorm, Finset.card_filter, Pi.single_apply]

/-- **Disproof of exact 1D noisy-syndrome recovery for `H' = [[I, P], [Pᵀ, I]]`**:
whenever `C ≠ ⊥` and `t ≥ 3`, there is no exact noisy-syndrome decoder for `noisyHPrime P`. -/
theorem not_exact_noisySyndromeDecode_noisyHPrime {F ι r k : Type*} [Field F] [CharP F 2]
    [DecidableEq F] [Finite ι] [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k]
    {C : TauCeti.LinearCode F ι} (hC_ne : C ≠ ⊥)
    (e : r ⊕ k ≃ ι ⊕ ι) {P : Matrix r k F}
    (hsys : (sysParityCheck P).checkedBy = TauCeti.reindex (duplicatedCode C) e)
    {t : ℕ} (ht : 3 ≤ t) :
    ¬ ∃ D, IsExactNoisySyndromeDecoder (noisyHPrime P) t D := by
  rintro ⟨D, hD⟩
  obtain ⟨v₀, hv₀_wt, hv₀_nker, hv₀_img⟩ :=
    exists_weight_one_image_weight_two_noisyHPrime hC_ne e hsys
  have h0 : D 0 = (0, 0) := by
    have := hD 0 0 (by simp)
    simpa using this
  have h1 : D 0 = (v₀, noisyHPrime P *ᵥ v₀) := by
    have hsum : noisyHPrime P *ᵥ v₀ + noisyHPrime P *ᵥ v₀ = 0 := by
      ext a; exact CharTwo.add_self_eq_zero _
    have := hD v₀ (noisyHPrime P *ᵥ v₀) (by omega)
    rwa [hsum] at this
  have hv₀_eq : v₀ = 0 := (Prod.ext_iff.mp (h0.symm.trans h1)).1.symm
  rw [hv₀_eq, hammingNorm_zero] at hv₀_wt
  omega

/-- **Disproof of exact noisy-syndrome recovery for `HGP(H', H')` in Theorem 3.1**:
whenever `C ≠ ⊥` and `t ≥ 3`, for every systematic parity-check matrix `[I | P]` of
`duplicatedCode C` (under any coordinate permutation `e`), there is NO decoder `D` that recovers
every `(x, y)` modulo `(hgpCSS H' H').zStabilizer` from the noisy syndrome
`s_obs = hgpHX H' H' *ᵥ Sum.elim x y + ehat` across all `(x, y, ehat)` with
`hammingNorm x + hammingNorm y + hammingNorm ehat ≤ t`. -/
theorem not_exact_noisySyndromeDecode_hgpNoisy {F ι r k : Type*} [Field F] [CharP F 2]
    [DecidableEq F] [Finite ι] [Fintype r] [Fintype k] [DecidableEq r] [DecidableEq k]
    {C : TauCeti.LinearCode F ι} (hC_ne : C ≠ ⊥)
    (e : r ⊕ k ≃ ι ⊕ ι) {P : Matrix r k F}
    (hsys : (sysParityCheck P).checkedBy = TauCeti.reindex (duplicatedCode C) e)
    {t : ℕ} (ht : 3 ≤ t) :
    let H' := noisyHPrime P
    ¬ ∃ D : ((r ⊕ k) × (r ⊕ k) → F) → ((r ⊕ k) × (r ⊕ k) → F) × ((r ⊕ k) × (r ⊕ k) → F),
        ∀ (x y ehat : (r ⊕ k) × (r ⊕ k) → F),
          hammingNorm x + hammingNorm y + hammingNorm ehat ≤ t →
          Sum.elim (D (hgpHX H' H' *ᵥ Sum.elim x y + ehat)).1
            (D (hgpHX H' H' *ᵥ Sum.elim x y + ehat)).2 - Sum.elim x y ∈
              (hgpCSS H' H').zStabilizer := by
  intro H'
  rintro ⟨D, hD⟩
  obtain ⟨v₀, hv₀_wt, hv₀_nker, hv₀_img⟩ :=
    exists_weight_one_image_weight_two_noisyHPrime hC_ne e hsys
  have hne_rk : Nonempty (r ⊕ k) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hv0 : v₀ = 0 := Subsingleton.elim _ _
    rw [hv0, hammingNorm_zero] at hv₀_wt
    omega
  obtain ⟨i₀⟩ := hne_rk
  let Y₀ : Matrix (r ⊕ k) (r ⊕ k) F := Matrix.of fun i j ↦ if i = i₀ then v₀ j else 0
  let E₀ : Matrix (r ⊕ k) (r ⊕ k) F := Y₀ * H'
  have hY₀_wt : hammingNorm (ofMat Y₀) = 1 := by
    rw [hammingNorm_ofMat_eq_sum_rows, Finset.sum_eq_single i₀]
    · have : Y₀.row i₀ = v₀ := by ext j; simp [Y₀]
      rw [this, hv₀_wt]
    · intro i _ hi
      have : Y₀.row i = 0 := by ext j; simp [Y₀, hi]
      rw [this, hammingNorm_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hE₀_wt : hammingNorm (ofMat E₀) = 2 := by
    rw [hammingNorm_ofMat_eq_sum_rows, Finset.sum_eq_single i₀]
    · have hrow : E₀.row i₀ = H' *ᵥ v₀ := by
        ext j
        have hsym := noisyHPrime_transpose P
        simp only [E₀, Matrix.row_apply, Matrix.mul_apply, Y₀, Matrix.of_apply, Matrix.mulVec,
          dotProduct, ite_true]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hlj : H' l j = H' j l := congrFun (congrFun hsym j) l
        rw [hlj, mul_comm]
      rw [hrow, hv₀_img]
    · intro i _ hi
      have hrow : E₀.row i = 0 := by
        ext j; simp [E₀, Y₀, Matrix.mul_apply, hi]
      rw [hrow, hammingNorm_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hsyn0 : hgpHX H' H' *ᵥ Sum.elim (0 : (r ⊕ k) × (r ⊕ k) → F) (ofMat Y₀) + ofMat E₀ = 0 := by
    apply (toMatLinearEquiv F (r ⊕ k) (r ⊕ k)).injective
    simp only [toMatLinearEquiv_apply, toMat_add, toMat_zero, toMat_ofMat]
    have hxy := toMat_hgpHX_mulVec H' H' 0 Y₀
    rw [ofMat_zero, Matrix.mul_zero, zero_add] at hxy
    rw [hxy]
    ext a b
    exact CharTwo.add_self_eq_zero (E₀ a b)
  have hstab0 : Sum.elim (D 0).1 (D 0).2 ∈ (hgpCSS H' H').zStabilizer := by
    have := hD 0 0 0 (by simp)
    simpa [Sum.elim_zero_zero] using this
  have hstab1 : Sum.elim (D 0).1 (D 0).2 -
      Sum.elim (0 : (r ⊕ k) × (r ⊕ k) → F) (ofMat Y₀) ∈
      (hgpCSS H' H').zStabilizer := by
    have h := hD 0 (ofMat Y₀) (ofMat E₀) (by rw [hammingNorm_zero, hY₀_wt, hE₀_wt]; omega)
    rwa [hsyn0] at h
  have hY₀_stab : Sum.elim (ofMat (0 : Matrix (r ⊕ k) (r ⊕ k) F)) (ofMat Y₀) ∈
      (hgpCSS H' H').zStabilizer := by
    have hsub := (hgpCSS H' H').zStabilizer.sub_mem hstab0 hstab1
    simpa [ofMat_zero] using hsub
  rw [mem_hgpCSS_zStabilizer_iff] at hY₀_stab
  obtain ⟨U, hUH, hHU⟩ := hY₀_stab
  have hcol_ker : ∀ i, U.row i ∈ H'.checkedBy := by
    intro i
    rw [Matrix.mem_checkedBy_iff]
    ext j
    have hij := congrFun (congrFun hUH i) j
    have hsym := noisyHPrime_transpose P
    simp only [Matrix.mul_apply, Matrix.zero_apply] at hij
    simp only [Matrix.mulVec, dotProduct, Matrix.row_apply, Pi.zero_apply]
    rw [← hij]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlj : H' l j = H' j l := congrFun (congrFun hsym j) l
    rw [hlj, mul_comm]
  have hv₀_ker : v₀ ∈ H'.checkedBy := by
    have hrow_Y₀ : v₀ = ∑ l : r ⊕ k, H' i₀ l • U.row l := by
      ext j
      have := congrFun (congrFun hHU i₀) j
      simpa [Y₀, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    rw [hrow_Y₀]
    exact Submodule.sum_mem H'.checkedBy fun l _ ↦ H'.checkedBy.smul_mem _ (hcol_ker l)
  exact hv₀_nker hv₀_ker

end NoisyHPrime

/-! ### 5. Concrete non-vacuity witness on the `[7, 4, 3]₂` Hamming code -/

section NoisyWitness

/-- Standard systematic parity block `P = [Q; I₄; Q]` for the duplicated `[7, 4, 3]₂` Hamming code
`C^{(2)}` of length `14` and dimension `4`. -/
def hamming743DupP : Matrix ((Fin 3 ⊕ Fin 4) ⊕ Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i with
    | .inl (.inl a) => hamming743P a j
    | .inl (.inr b) => if b = j then 1 else 0
    | .inr a => hamming743P a j

/-- Coordinate equivalence aligning `((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4` with
`(Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 4)`. -/
def hamming743DupEquiv :
    (((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4) ≃ (Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 4) where
  toFun
    | .inl (.inl x) => .inl x
    | .inl (.inr a) => .inr (.inl a)
    | .inr b => .inr (.inr b)
  invFun
    | .inl x => .inl (.inl x)
    | .inr (.inl a) => .inl (.inr a)
    | .inr (.inr b) => .inr b
  left_inv x := by rcases x with ((x | a) | b) <;> rfl
  right_inv x := by rcases x with (x | (a | b)) <;> rfl

/-- The systematic matrix `[I₁₀ | hamming743DupP]` checks the duplicated `[7, 4, 3]₂` Hamming code
(under `hamming743DupEquiv`). -/
theorem checkedBy_hamming743DupP :
    (sysParityCheck hamming743DupP).checkedBy =
      TauCeti.reindex (duplicatedCode (sysParityCheck hamming743P).checkedBy)
        hamming743DupEquiv := by
  ext v
  rw [Matrix.mem_checkedBy_iff, TauCeti.mem_reindex]
  constructor
  · intro hv
    rw [← Sum.elim_comp_inl_inr v, sysParityCheck_mulVec] at hv
    let vR : Fin 4 → ZMod 2 := fun j ↦ v (.inr j)
    let c : Fin 3 ⊕ Fin 4 → ZMod 2 := Sum.elim (hamming743P *ᵥ vR) vR
    have hc : c ∈ (sysParityCheck hamming743P).checkedBy := by
      rw [Matrix.mem_checkedBy_iff, sysParityCheck_mulVec]
      ext i; exact CharTwo.add_self_eq_zero _
    refine ⟨Sum.elim c c, mem_duplicatedCode_iff.mpr ⟨c, hc, rfl⟩, fun t ↦ ?_⟩
    rcases t with (((a | b) | a) | b)
    · have ha' : v (.inl (.inl (.inl a))) = (hamming743DupP *ᵥ vR) (.inl (.inl a)) :=
        CharTwo.add_eq_zero.mp (congrFun hv (.inl (.inl a)))
      have hPa : (hamming743DupP *ᵥ vR) (.inl (.inl a)) = (hamming743P *ᵥ vR) a := by
        simp [hamming743DupP, Matrix.mulVec, dotProduct]
      rw [hPa] at ha'
      exact ha'.symm
    · have hb' : v (.inl (.inl (.inr b))) = (hamming743DupP *ᵥ vR) (.inl (.inr b)) :=
        CharTwo.add_eq_zero.mp (congrFun hv (.inl (.inr b)))
      have hPb : (hamming743DupP *ᵥ vR) (.inl (.inr b)) = vR b := by
        simp [hamming743DupP, Matrix.mulVec, dotProduct]
      rw [hPb] at hb'
      exact hb'.symm
    · have ha' : v (.inl (.inr a)) = (hamming743DupP *ᵥ vR) (.inr a) :=
        CharTwo.add_eq_zero.mp (congrFun hv (.inr a))
      have hPa : (hamming743DupP *ᵥ vR) (.inr a) = (hamming743P *ᵥ vR) a := by
        simp [hamming743DupP, Matrix.mulVec, dotProduct]
      rw [hPa] at ha'
      exact ha'.symm
    · rfl
  · rintro ⟨w, hw, hwe⟩
    obtain ⟨c, hc, rfl⟩ := mem_duplicatedCode_iff.mp hw
    have hHc := Matrix.mem_checkedBy_iff.mp hc
    rw [← Sum.elim_comp_inl_inr c, sysParityCheck_mulVec] at hHc
    rw [← Sum.elim_comp_inl_inr v, sysParityCheck_mulVec]
    have hR : (v ∘ Sum.inr) = (c ∘ Sum.inr) := funext fun j ↦ (hwe (.inr j)).symm
    ext ((a | b) | a)
    · have h1 : v (.inl (.inl (.inl a))) = c (.inl a) := (hwe (.inl (.inl (.inl a)))).symm
      have h2 : (hamming743DupP *ᵥ (v ∘ Sum.inr)) (.inl (.inl a)) =
          (hamming743P *ᵥ (c ∘ Sum.inr)) a := by
        rw [hR]; simp [hamming743DupP, Matrix.mulVec, dotProduct]
      change v (.inl (.inl (.inl a))) + (hamming743DupP *ᵥ (v ∘ Sum.inr)) (.inl (.inl a)) = 0
      rw [h1, h2]
      exact congrFun hHc a
    · have h1 : v (.inl (.inl (.inr b))) = c (.inr b) := (hwe (.inl (.inl (.inr b)))).symm
      have h2 : (hamming743DupP *ᵥ (v ∘ Sum.inr)) (.inl (.inr b)) = c (.inr b) := by
        rw [hR]; simp [hamming743DupP, Matrix.mulVec, dotProduct]
      change v (.inl (.inl (.inr b))) + (hamming743DupP *ᵥ (v ∘ Sum.inr)) (.inl (.inr b)) = 0
      rw [h1, h2]
      exact CharTwo.add_self_eq_zero _
    · have h1 : v (.inl (.inr a)) = c (.inl a) := (hwe (.inl (.inr a))).symm
      have h2 : (hamming743DupP *ᵥ (v ∘ Sum.inr)) (.inr a) = (hamming743P *ᵥ (c ∘ Sum.inr)) a := by
        rw [hR]; simp [hamming743DupP, Matrix.mulVec, dotProduct]
      change v (.inl (.inr a)) + (hamming743DupP *ᵥ (v ∘ Sum.inr)) (.inr a) = 0
      rw [h1, h2]
      exact congrFun hHc a

/-- Concrete non-vacuity witness for Theorem 3.1 (both parameters and the exact-recovery
disproof) on the `[7, 4, 3]₂` Hamming code: `HGP(H', H')` has exact parameters `[[392, 32, 6]]`
and admits no exact noisy-syndrome decoder at weight `3`. -/
theorem witness_noisyHGP_hamming743 :
    let H' := noisyHPrime hamming743DupP
    let Q := hgpCSS H' H'
    Fintype.card (((((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4) × (((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4)) ⊕
        ((((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4) × (((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4))) = 392 ∧
      Q.logicalDim = 32 ∧
      6 ≤ Q.minDistance ∧
      ¬ ∃ D : ((((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4) × (((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4) →
            ZMod 2) →
          ((((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4) × (((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4) → ZMod 2) ×
          ((((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4) × (((Fin 3 ⊕ Fin 4) ⊕ Fin 3) ⊕ Fin 4) → ZMod 2),
          ∀ x y ehat, hammingNorm x + hammingNorm y + hammingNorm ehat ≤ 3 →
            Sum.elim (D (hgpHX H' H' *ᵥ Sum.elim x y + ehat)).1
              (D (hgpHX H' H' *ᵥ Sum.elim x y + ehat)).2 - Sum.elim x y ∈ Q.zStabilizer := by
  have hC_ne : (sysParityCheck hamming743P).checkedBy ≠ ⊥ := by
    intro hbot
    have hmem : Sum.elim (hamming743P *ᵥ Pi.single 0 1) (Pi.single 0 1) ∈
        (sysParityCheck hamming743P).checkedBy := by
      rw [Matrix.mem_checkedBy_iff, sysParityCheck_mulVec]
      ext i; exact CharTwo.add_self_eq_zero _
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrFun hmem (.inr 0)
    simp at this
  have hparams := thm_main_formal_noisy_params hC_ne hamming743DupEquiv checkedBy_hamming743DupP
  have hdis := not_exact_noisySyndromeDecode_hgpNoisy hC_ne hamming743DupEquiv
    checkedBy_hamming743DupP (t := 3) le_rfl
  have hdimC : Module.finrank (ZMod 2) (sysParityCheck hamming743P).checkedBy = 4 := by
    simpa using finrank_checkedBy_sysParityCheck hamming743P
  have hdistC : 3 ≤ ((sysParityCheck hamming743P).checkedBy :
      Set (Fin 3 ⊕ Fin 4 → ZMod 2)).hammingMinDist :=
    hamming743P_checkedBy_minDist_ge_three
  refine ⟨by rw [hparams.1]; decide, by rw [hparams.2.1, hdimC]; decide, by omega, hdis⟩

end NoisyWitness

end Papers.arxiv_2510_07602

end
