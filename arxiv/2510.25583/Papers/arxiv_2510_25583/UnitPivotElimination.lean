module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Systematic Non-Binary
   Extension of LDPC-CSS Codes Preserving Orthogonality", arXiv:2510.25583 (v2),
   https://arxiv.org/abs/2510.25583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25583.Defs
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fraction-Free `±1`-Pivot Elimination and Back-Substitution

This module formalizes the fraction-free row-reduction procedure for `{-1, 0, 1}` congruence
matrices modulo `n` in Subsection 3.1 (`Solving the Linear Congruence System`) of
`arXiv:2510.25583v2`.

## Main declarations

* `Papers.arxiv_2510_25583.rowEquivalent_ker_mulVecLin_eq`,
  `Papers.arxiv_2510_25583.rowEquivalent_map`,
  `Papers.arxiv_2510_25583.rowEquivalent_swap_ker_eq`,
  `Papers.arxiv_2510_25583.rowEquivalent_neg_row_ker_eq`,
  `Papers.arxiv_2510_25583.rowEquivalent_transvection_ker_eq`: kernel preservation under
  elementary row operations and ring homomorphisms.
* `Papers.arxiv_2510_25583.unitPivotRREF_kerEquiv`,
  `Papers.arxiv_2510_25583.natCard_ker_of_isUnitPivotRREF`: free-variable back-substitution
  equivalence and kernel cardinality for any matrix in `IsUnitPivotRREF`.
* `Papers.arxiv_2510_25583.unitPivotClearCol`,
  `Papers.arxiv_2510_25583.unitPivotStage`,
  `Papers.arxiv_2510_25583.unitPivotStage_isUnitPivotRREF`,
  `Papers.arxiv_2510_25583.natCard_ker_of_unitPivotStage`: single-column and multi-step
  division-free `±1`-pivot elimination preserving `Matrix.RowEquivalent` and yielding
  `IsUnitPivotRREF`.

## Source correspondence

Formalizes steps (1)--(4) of the fraction-free `±1`-pivot elimination procedure in
Subsection 3.1 (`Solving the Linear Congruence System`, compiled lines 383--400) of
`main.tex` (`arXiv:2510.25583v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_25583

open Finset Matrix

/-! ### 1. Elementary Row Operations and Kernel Preservation -/

section ElementaryRowOps

/-- Row-equivalent matrices over any commutative ring have identical `mulVecLin` kernels. -/
theorem rowEquivalent_ker_mulVecLin_eq {ρ σ R : Type*} [CommRing R]
    [Fintype ρ] [Fintype σ] [DecidableEq ρ] {A B : Matrix ρ σ R} (h : Matrix.RowEquivalent A B) :
    LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin := by
  obtain ⟨U, rfl⟩ := h
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.GeneralLinearGroup.smul_def]
  constructor
  · intro hv; rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  · intro hv
    have hinv := congrArg (((U⁻¹ : GL ρ R) : Matrix ρ ρ R) *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul, Matrix.mulVec_zero] at hinv

/-- Ring homomorphisms preserve `Matrix.RowEquivalent`. -/
theorem rowEquivalent_map {ρ σ R S : Type*} [CommRing R] [CommRing S] [Fintype ρ] [DecidableEq ρ]
    (φ : R →+* S) {A B : Matrix ρ σ R} (h : Matrix.RowEquivalent A B) :
    Matrix.RowEquivalent (A.map φ) (B.map φ) := by
  obtain ⟨U, rfl⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.map φ U, ?_⟩
  change (Matrix.GeneralLinearGroup.map φ U : Matrix ρ ρ S) * A.map φ =
    ((U : Matrix ρ ρ R) * A).map φ
  simp [Matrix.map_mul]

/-- Swapping two rows preserves the `mulVecLin` kernel. -/
theorem rowEquivalent_swap_ker_eq {ρ σ R : Type*} [CommRing R]
    [Fintype ρ] [Fintype σ] [DecidableEq ρ] (A : Matrix ρ σ R) (i j : ρ) :
    LinearMap.ker (Matrix.swap R i j * A).mulVecLin = LinearMap.ker A.mulVecLin :=
  (rowEquivalent_ker_mulVecLin_eq (Matrix.rowEquivalent_swap A i j)).symm

/-- Negating row `i` preserves the `mulVecLin` kernel. -/
theorem rowEquivalent_neg_row_ker_eq {ρ σ R : Type*} [CommRing R]
    [Fintype ρ] [Fintype σ] [DecidableEq ρ] (A : Matrix ρ σ R) (i : ρ) :
    LinearMap.ker (Matrix.rowScale i (-1 : R) * A).mulVecLin = LinearMap.ker A.mulVecLin :=
  (rowEquivalent_ker_mulVecLin_eq (Matrix.rowEquivalent_rowScale A i (-1 : Rˣ))).symm

/-- Adding `c` times row `j` to row `i` (`i ≠ j`) preserves the `mulVecLin` kernel. -/
theorem rowEquivalent_transvection_ker_eq {ρ σ R : Type*} [CommRing R]
    [Fintype ρ] [Fintype σ] [DecidableEq ρ] (A : Matrix ρ σ R) {i j : ρ} (hij : i ≠ j) (c : R) :
    LinearMap.ker (Matrix.transvection i j c * A).mulVecLin = LinearMap.ker A.mulVecLin :=
  (rowEquivalent_ker_mulVecLin_eq (Matrix.rowEquivalent_transvection A i j hij c)).symm

end ElementaryRowOps

/-! ### 2. Unit-Pivot RREF Back-Substitution Parameterization -/

section BackSubstitution

private noncomputable def rrefLiftFree {ρ σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {B : Matrix ρ σ R} {k : ℕ} {pivRow : Fin k ↪ ρ} {pivCol : Fin k ↪ σ}
    (hB : IsUnitPivotRREF B pivRow pivCol)
    (x : { c : σ // c ∉ Set.range pivCol } → R) (c : σ) : R :=
  if hc : c ∈ Set.range pivCol then
    -(∑ t : Fin k, if pivCol t = c then ((hB.pivot_isUnit t).unit⁻¹ : Rˣ).1 *
      ∑ f : { c' : σ // c' ∉ Set.range pivCol }, B (pivRow t) f.1 * x f else 0)
  else x ⟨c, hc⟩

private lemma rrefLiftFree_free {ρ σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {B : Matrix ρ σ R} {k : ℕ} {pivRow : Fin k ↪ ρ} {pivCol : Fin k ↪ σ}
    (hB : IsUnitPivotRREF B pivRow pivCol) (x : { c : σ // c ∉ Set.range pivCol } → R)
    {c : σ} (hc : c ∉ Set.range pivCol) : rrefLiftFree hB x c = x ⟨c, hc⟩ := by
  dsimp only [rrefLiftFree]; split_ifs; rfl

private lemma rrefLiftFree_pivCol {ρ σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    {B : Matrix ρ σ R} {k : ℕ} {pivRow : Fin k ↪ ρ} {pivCol : Fin k ↪ σ}
    (hB : IsUnitPivotRREF B pivRow pivCol) (x : { c : σ // c ∉ Set.range pivCol } → R)
    (t : Fin k) :
    rrefLiftFree hB x (pivCol t) = -((hB.pivot_isUnit t).unit⁻¹ : Rˣ).1 *
      ∑ f : { c' : σ // c' ∉ Set.range pivCol }, B (pivRow t) f.1 * x f := by
  have ht : pivCol t ∈ Set.range pivCol := ⟨t, rfl⟩
  dsimp only [rrefLiftFree]; split_ifs
  have hite : ∀ s : Fin k, (if pivCol s = pivCol t then ((hB.pivot_isUnit s).unit⁻¹ : Rˣ).1 *
      ∑ f, B (pivRow s) f.1 * x f else 0) = if s = t then ((hB.pivot_isUnit t).unit⁻¹ : Rˣ).1 *
      ∑ f, B (pivRow t) f.1 * x f else 0 := fun s ↦ by
    by_cases hst : s = t
    · subst hst; simp
    · have hne : pivCol s ≠ pivCol t := fun heq ↦ hst (pivCol.injective heq)
      simp [hst, hne]
  simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_mul]

/-- Back-substitution linear equivalence parameterizing `LinearMap.ker B.mulVecLin` by the free
variables `{c : σ // c ∉ Set.range pivCol}` for any `B` in `IsUnitPivotRREF`. -/
noncomputable def unitPivotRREF_kerEquiv {ρ σ R : Type*} [CommRing R]
    [Fintype σ] [DecidableEq σ]
    {B : Matrix ρ σ R} {k : ℕ} {pivRow : Fin k ↪ ρ} {pivCol : Fin k ↪ σ}
    (hB : IsUnitPivotRREF B pivRow pivCol) :
    ({ c : σ // c ∉ Set.range pivCol } → R) ≃ₗ[R] LinearMap.ker B.mulVecLin := by
  have hmul_row : ∀ (v : σ → R) (t : Fin k), (B *ᵥ v) (pivRow t) =
      B (pivRow t) (pivCol t) * v (pivCol t) +
        ∑ f : { c' : σ // c' ∉ Set.range pivCol }, B (pivRow t) f.1 * v f.1 := by
    intro v t
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_subtype_add_sum_subtype
      (fun c ↦ c ∈ Set.range pivCol) (fun c ↦ B (pivRow t) c * v c)]
    congr 1
    let ePiv : Fin k ≃ { c : σ // c ∈ Set.range pivCol } :=
      Equiv.ofInjective pivCol pivCol.injective
    trans (∑ s : Fin k, B (pivRow t) (pivCol s) * v (pivCol s))
    · convert (Fintype.sum_equiv ePiv (fun s ↦ B (pivRow t) (pivCol s) * v (pivCol s))
        (fun c ↦ B (pivRow t) c.1 * v c.1) fun _ ↦ rfl).symm
    refine Finset.sum_eq_single t (fun s _ hst ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ t)))
    rw [hB.off_diag_zero s t hst, zero_mul]
  have hker : ∀ x, rrefLiftFree hB x ∈ LinearMap.ker B.mulVecLin := by
    intro x; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext r; rw [Pi.zero_apply]
    by_cases hr : r ∈ Set.range pivRow
    · obtain ⟨t, rfl⟩ := hr
      rw [hmul_row _ t, rrefLiftFree_pivCol]
      have hfs : (∑ f : { c' : σ // c' ∉ Set.range pivCol },
            B (pivRow t) f.1 * rrefLiftFree hB x f.1) =
          ∑ f : { c' : σ // c' ∉ Set.range pivCol }, B (pivRow t) f.1 * x f :=
        Finset.sum_congr rfl fun f _ ↦ by rw [rrefLiftFree_free hB x f.2]
      rw [hfs]
      conv_lhs => arg 1; arg 1; rw [← (hB.pivot_isUnit t).unit_spec]
      rw [neg_mul, mul_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
        neg_add_cancel]
    · exact Finset.sum_eq_zero fun c _ ↦ by dsimp only; rw [hB.nonPivot_row_zero r hr c, zero_mul]
  exact
    { toFun := fun x ↦ ⟨rrefLiftFree hB x, hker x⟩
      invFun := fun v c ↦ v.1 c.1
      map_add' := fun x y ↦ by
        ext c; by_cases hc : c ∈ Set.range pivCol
        · obtain ⟨t, rfl⟩ := hc
          simp only [Submodule.coe_add, Pi.add_apply, rrefLiftFree_pivCol, mul_add,
            Finset.sum_add_distrib]
        · simp only [Submodule.coe_add, Pi.add_apply, rrefLiftFree_free hB (x + y) hc,
            rrefLiftFree_free hB x hc, rrefLiftFree_free hB y hc]
      map_smul' := fun a x ↦ by
        ext c; by_cases hc : c ∈ Set.range pivCol
        · obtain ⟨t, rfl⟩ := hc
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, rrefLiftFree_pivCol,
            Finset.mul_sum, RingHom.id_apply]
          refine Finset.sum_congr rfl fun f _ ↦ ?_; ring
        · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
            rrefLiftFree_free hB (a • x) hc, rrefLiftFree_free hB x hc, RingHom.id_apply]
      left_inv := fun x ↦ by ext ⟨c, hc⟩; exact rrefLiftFree_free hB x hc
      right_inv := fun v ↦ by
        ext c; by_cases hc : c ∈ Set.range pivCol
        · obtain ⟨t, rfl⟩ := hc
          change rrefLiftFree hB (fun f ↦ v.1 f.1) (pivCol t) = v.1 (pivCol t)
          rw [rrefLiftFree_pivCol]
          have hv : (B *ᵥ v.1) (pivRow t) = 0 := congrFun (LinearMap.mem_ker.mp v.2) (pivRow t)
          rw [hmul_row _ t, ← (hB.pivot_isUnit t).unit_spec] at hv
          have hmul := congrArg ((((hB.pivot_isUnit t).unit⁻¹ : Rˣ) : R) * ·) hv
          rw [mul_zero, mul_add, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            one_mul] at hmul
          rw [neg_mul]; exact (eq_neg_of_add_eq_zero_left hmul).symm
        · exact rrefLiftFree_free hB (fun f ↦ v.1 f.1) hc }

/-- Cardinality of the kernel of a matrix in `IsUnitPivotRREF` over `ZMod n` (`n ≠ 0`). -/
theorem natCard_ker_of_isUnitPivotRREF {ρ σ : Type*} [Fintype σ]
    (n : ℕ) [NeZero n] {B : Matrix ρ σ (ZMod n)} {k : ℕ}
    {pivRow : Fin k ↪ ρ} {pivCol : Fin k ↪ σ} (hB : IsUnitPivotRREF B pivRow pivCol) :
    Nat.card (LinearMap.ker B.mulVecLin) = n ^ (Fintype.card σ - k) := by
  classical
  let : DecidableEq σ := Classical.decEq σ
  rw [← Nat.card_congr (unitPivotRREF_kerEquiv hB).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
    Fintype.card_congr (Equiv.ofInjective pivCol pivCol.injective).symm, Fintype.card_fin]

end BackSubstitution

/-! ### 3. Fraction-Free `±1`-Pivot Elimination -/

section UnitPivotElimination

private lemma foldl_clear_rowEquivalent {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] (M : Matrix ρ σ R) (r₀ : ρ) (c₀ : σ) (rs : List ρ) :
    Matrix.RowEquivalent M (rs.foldl (fun N r ↦
      if r = r₀ ∨ N r c₀ = 0 then N else Matrix.transvection r r₀ (-N r c₀) * N) M) := by
  induction rs generalizing M with
  | nil => exact Matrix.RowEquivalent.refl M
  | cons r rs ih =>
    dsimp [List.foldl]; split_ifs with h
    · exact ih M
    · exact (Matrix.rowEquivalent_transvection M r r₀ (fun heq ↦ h (Or.inl heq)) (-M r c₀)).trans
        (ih _)

private lemma foldl_clear_pivot_one {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] {M : Matrix ρ σ R} {r₀ : ρ} {c₀ : σ}
    (hpiv : M r₀ c₀ = 1) (rs : List ρ) :
    rs.foldl (fun N r ↦ if r = r₀ ∨ N r c₀ = 0 then N else Matrix.transvection r r₀ (-N r c₀) * N)
      M r₀ c₀ = 1 := by
  induction rs generalizing M with
  | nil => exact hpiv
  | cons r rs ih =>
    dsimp [List.foldl]; split_ifs with h
    · exact ih hpiv
    · exact ih (by
        rw [Matrix.transvection_mul_apply_of_ne _ _ r₀ c₀ (fun heq ↦ h (Or.inl heq.symm)), hpiv])

private lemma foldl_clear_mem {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] {M : Matrix ρ σ R} {r₀ : ρ} {c₀ : σ}
    (hpiv : M r₀ c₀ = 1) (rs : List ρ) {x : ρ} (hx_ne : x ≠ r₀) (hx : M x c₀ = 0 ∨ x ∈ rs) :
    rs.foldl (fun N r ↦ if r = r₀ ∨ N r c₀ = 0 then N else Matrix.transvection r r₀ (-N r c₀) * N)
      M x c₀ = 0 := by
  induction rs generalizing M with
  | nil => exact hx.resolve_right (by simp)
  | cons r rs ih =>
    dsimp [List.foldl]; split_ifs with h
    · refine ih hpiv (hx.elim Or.inl fun hm ↦
        (List.mem_cons.mp hm).elim (fun hxr ↦ Or.inl (hxr ▸ h.resolve_left (hxr ▸ hx_ne))) Or.inr)
    · have hpiv' : (Matrix.transvection r r₀ (-M r c₀) * M) r₀ c₀ = 1 := by
        rw [Matrix.transvection_mul_apply_of_ne _ _ r₀ c₀ (fun heq ↦ h (Or.inl heq.symm)), hpiv]
      refine ih hpiv' ?_
      by_cases hxr : x = r
      · subst hxr; exact Or.inl (by rw [Matrix.transvection_mul_apply_same, hpiv, mul_one,
          add_neg_cancel])
      · have hx' := Matrix.transvection_mul_apply_of_ne r r₀ x c₀ hxr (-M r c₀) M
        exact hx.elim (fun h0 ↦ Or.inl (hx'.trans h0))
          (fun hm ↦ Or.inr ((List.mem_cons.mp hm).resolve_left hxr))

private lemma foldl_clear_eq_of_row_zero {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] {M : Matrix ρ σ R} {r₀ : ρ} {c₀ : σ}
    (rs : List ρ) {c : σ} (h0 : M r₀ c = 0) (r : ρ) :
    rs.foldl (fun N a ↦ if a = r₀ ∨ N a c₀ = 0 then N else Matrix.transvection a r₀ (-N a c₀) * N)
      M r c = M r c := by
  induction rs generalizing M with
  | nil => rfl
  | cons a rs ih =>
    dsimp [List.foldl]; split_ifs with h
    · exact ih h0
    · have h0' : (Matrix.transvection a r₀ (-M a c₀) * M) r₀ c = 0 := by
        rw [Matrix.transvection_mul_apply_of_ne _ _ r₀ c (fun heq ↦ h (Or.inl heq.symm)), h0]
      rw [ih h0']
      by_cases hra : r = a
      · subst hra; rw [Matrix.transvection_mul_apply_same, h0, mul_zero, add_zero]
      · rw [Matrix.transvection_mul_apply_of_ne _ _ r c hra]

/-- Single `±1`-pivot elimination step on column `c₀` using source row `r₁` moved to target pivot
row `r₀`: swaps `r₀` and `r₁`, scales row `r₀` by `±1`, and clears column `c₀` in all other rows
via transvections without modular division. -/
noncomputable def unitPivotClearCol {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) (r₀ r₁ : ρ) (c₀ : σ) : Matrix ρ σ R :=
  let A₁ := Matrix.swap R r₀ r₁ * A
  let u : Rˣ := if A r₁ c₀ = 1 then 1 else -1
  let A₂ := Matrix.rowScale r₀ (u : R) * A₁
  (Finset.univ : Finset ρ).toList.foldl
    (fun N r ↦ if r = r₀ ∨ N r c₀ = 0 then N else Matrix.transvection r r₀ (-N r c₀) * N) A₂

/-- Unfolding characterization of `unitPivotClearCol`. -/
theorem unitPivotClearCol_def {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) (r₀ r₁ : ρ) (c₀ : σ) :
    unitPivotClearCol A r₀ r₁ c₀ = (Finset.univ : Finset ρ).toList.foldl
      (fun N r ↦ if r = r₀ ∨ N r c₀ = 0 then N else Matrix.transvection r r₀ (-N r c₀) * N)
      (Matrix.rowScale r₀ ((if A r₁ c₀ = 1 then (1 : Rˣ) else -1 : Rˣ) : R) *
        (Matrix.swap R r₀ r₁ * A)) := by
  unfold unitPivotClearCol; rfl

/-- `unitPivotClearCol` preserves `Matrix.RowEquivalent`. -/
theorem unitPivotClearCol_rowEquivalent {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) (r₀ r₁ : ρ) (c₀ : σ) :
    Matrix.RowEquivalent A (unitPivotClearCol A r₀ r₁ c₀) := by
  rw [unitPivotClearCol_def]
  exact (Matrix.rowEquivalent_swap A r₀ r₁).trans <|
    (Matrix.rowEquivalent_rowScale _ r₀ _).trans <|
      foldl_clear_rowEquivalent _ r₀ c₀ _

private lemma unitPivotClearCol_start_pivot {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] {A : Matrix ρ σ R} {r₀ r₁ : ρ} {c₀ : σ}
    (hpm : A r₁ c₀ = 1 ∨ A r₁ c₀ = -1) :
    (Matrix.rowScale r₀ ((if A r₁ c₀ = 1 then (1 : Rˣ) else -1 : Rˣ) : R) *
      (Matrix.swap R r₀ r₁ * A)) r₀ c₀ = 1 := by
  rw [Matrix.rowScale_mul, Matrix.updateRow_self, Pi.smul_apply, Matrix.row_apply,
    Matrix.swap_mul_apply_left, smul_eq_mul]
  split_ifs with h1 <;> [simp [h1]; simp [hpm.resolve_left h1]]

/-- After `unitPivotClearCol`, the pivot entry `(r₀, c₀)` equals `1` whenever `A r₁ c₀ = ±1`. -/
theorem unitPivotClearCol_pivot_one {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] {A : Matrix ρ σ R} {r₀ r₁ : ρ} {c₀ : σ}
    (hpm : A r₁ c₀ = 1 ∨ A r₁ c₀ = -1) : unitPivotClearCol A r₀ r₁ c₀ r₀ c₀ = 1 := by
  rw [unitPivotClearCol_def]
  exact foldl_clear_pivot_one (unitPivotClearCol_start_pivot hpm) _

/-- After `unitPivotClearCol`, every row `r ≠ r₀` has `0` in column `c₀` whenever
`A r₁ c₀ = ±1`. -/
theorem unitPivotClearCol_clear_ne {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] {A : Matrix ρ σ R} {r₀ r₁ : ρ} {c₀ : σ}
    (hpm : A r₁ c₀ = 1 ∨ A r₁ c₀ = -1) {r : ρ} (hr : r ≠ r₀) :
    unitPivotClearCol A r₀ r₁ c₀ r c₀ = 0 := by
  rw [unitPivotClearCol_def]
  exact foldl_clear_mem (unitPivotClearCol_start_pivot hpm) _ hr
    (Or.inr (Finset.mem_toList.mpr (Finset.mem_univ r)))

/-- `unitPivotClearCol` preserves the `mulVecLin` kernel. -/
theorem unitPivotClearCol_ker_eq {ρ σ R : Type*} [CommRing R] [Fintype ρ] [Fintype σ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) (r₀ r₁ : ρ) (c₀ : σ) :
    LinearMap.ker (unitPivotClearCol A r₀ r₁ c₀).mulVecLin = LinearMap.ker A.mulVecLin :=
  (rowEquivalent_ker_mulVecLin_eq (unitPivotClearCol_rowEquivalent A r₀ r₁ c₀)).symm

/-- Any column `c` vanishing in both `r₀` and `r₁` is left pointwise unchanged by
`unitPivotClearCol`. -/
theorem unitPivotClearCol_eq_of_zero_col {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] {A : Matrix ρ σ R} {r₀ r₁ : ρ} {c₀ c : σ}
    (hr₀ : A r₀ c = 0) (hr₁ : A r₁ c = 0) (r : ρ) :
    unitPivotClearCol A r₀ r₁ c₀ r c = A r c := by
  rw [unitPivotClearCol_def]
  have hA1 : ∀ x : ρ, (Matrix.swap R r₀ r₁ * A) x c = A x c := fun x ↦ by
    by_cases hx0 : x = r₀
    · subst hx0; rw [Matrix.swap_mul_apply_left, hr₁, hr₀]
    · by_cases hx1 : x = r₁
      · subst hx1; rw [Matrix.swap_mul_apply_right, hr₀, hr₁]
      · exact Matrix.swap_mul_of_ne hx0 hx1 A
  have hA2 : ∀ x : ρ,
      (Matrix.rowScale r₀ ((if A r₁ c₀ = 1 then (1 : Rˣ) else -1 : Rˣ) : R) *
        (Matrix.swap R r₀ r₁ * A)) x c = A x c := fun x ↦ by
    rw [Matrix.rowScale_mul]
    by_cases hx0 : x = r₀
    · subst hx0; rw [Matrix.updateRow_self, Pi.smul_apply, Matrix.row_apply, hA1, hr₀, smul_zero]
    · rw [Matrix.updateRow_ne hx0, hA1]
  rw [foldl_clear_eq_of_row_zero _ (hA2 r₀ ▸ hr₀) r, hA2]

/-- Multi-step `±1`-pivot row elimination stage `t` applying `unitPivotClearCol` along pivot
positions `(pivRow s, srcRow s, pivCol s)` for `s < t`. -/
noncomputable def unitPivotStage {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) {k : ℕ}
    (pivRow : Fin k ↪ ρ) (srcRow : Fin k → ρ) (pivCol : Fin k ↪ σ) : ℕ → Matrix ρ σ R
  | 0 => A
  | t + 1 =>
      let prev := unitPivotStage A pivRow srcRow pivCol t
      if ht : t < k then
        unitPivotClearCol prev (pivRow ⟨t, ht⟩) (srcRow ⟨t, ht⟩) (pivCol ⟨t, ht⟩)
      else prev

/-- Base stage `0` of `unitPivotStage` is the input matrix `A`. -/
@[simp]
theorem unitPivotStage_zero {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) {k : ℕ}
    (pivRow : Fin k ↪ ρ) (srcRow : Fin k → ρ) (pivCol : Fin k ↪ σ) :
    unitPivotStage A pivRow srcRow pivCol 0 = A := by
  unfold unitPivotStage; rfl

/-- Successor stage `t + 1` of `unitPivotStage` when `t < k`. -/
theorem unitPivotStage_succ_of_lt {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) {k : ℕ}
    (pivRow : Fin k ↪ ρ) (srcRow : Fin k → ρ) (pivCol : Fin k ↪ σ) {t : ℕ} (ht : t < k) :
    unitPivotStage A pivRow srcRow pivCol (t + 1) =
      unitPivotClearCol (unitPivotStage A pivRow srcRow pivCol t)
        (pivRow ⟨t, ht⟩) (srcRow ⟨t, ht⟩) (pivCol ⟨t, ht⟩) := by
  conv_lhs => unfold unitPivotStage
  simp [ht]

/-- Every stage of `unitPivotStage` is `Matrix.RowEquivalent` to `A`. -/
theorem unitPivotStage_rowEquivalent {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) {k : ℕ}
    (pivRow : Fin k ↪ ρ) (srcRow : Fin k → ρ) (pivCol : Fin k ↪ σ) (t : ℕ) :
    Matrix.RowEquivalent A (unitPivotStage A pivRow srcRow pivCol t) := by
  induction t with
  | zero => rw [unitPivotStage_zero]; exact Matrix.RowEquivalent.refl A
  | succ t ih =>
    by_cases ht : t < k
    · rw [unitPivotStage_succ_of_lt A pivRow srcRow pivCol ht]
      exact ih.trans (unitPivotClearCol_rowEquivalent _ _ _ _)
    · conv_rhs => unfold unitPivotStage
      simp [ht, ih]

/-- Every stage of `unitPivotStage` preserves the `mulVecLin` kernel. -/
theorem unitPivotStage_ker_eq {ρ σ R : Type*} [CommRing R] [Fintype ρ] [Fintype σ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) {k : ℕ}
    (pivRow : Fin k ↪ ρ) (srcRow : Fin k → ρ) (pivCol : Fin k ↪ σ) (t : ℕ) :
    LinearMap.ker (unitPivotStage A pivRow srcRow pivCol t).mulVecLin =
      LinearMap.ker A.mulVecLin :=
  (rowEquivalent_ker_mulVecLin_eq (unitPivotStage_rowEquivalent A pivRow srcRow pivCol t)).symm

private lemma unitPivotStage_cleared {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) {k : ℕ}
    (pivRow : Fin k ↪ ρ) (srcRow : Fin k → ρ) (pivCol : Fin k ↪ σ)
    (hpiv : ∀ s : Fin k,
      unitPivotStage A pivRow srcRow pivCol s.1 (srcRow s) (pivCol s) = 1 ∨
        unitPivotStage A pivRow srcRow pivCol s.1 (srcRow s) (pivCol s) = -1)
    (hfresh : ∀ s j : Fin k, j.1 < s.1 → srcRow s ≠ pivRow j) :
    ∀ t ≤ k, ∀ (s : Fin k), s.1 < t → ∀ r : ρ,
      unitPivotStage A pivRow srcRow pivCol t r (pivCol s) =
        if r = pivRow s then 1 else 0 := by
  intro t
  induction t with
  | zero => intro _ s hs; omega
  | succ t ih =>
    intro htk s hst r
    have ht : t < k := by omega
    rw [unitPivotStage_succ_of_lt A pivRow srcRow pivCol ht]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hst with hlt | heq
    · have hp : s.1 < t := hlt
      have ih_prev := ih (Nat.le_of_lt ht) s hp
      have hr0_ne : pivRow ⟨t, ht⟩ ≠ pivRow s := fun h ↦ by
        have hfin := pivRow.injective h
        have : t = s.1 := congrArg Fin.val hfin
        omega
      have hr1_ne : srcRow ⟨t, ht⟩ ≠ pivRow s := hfresh ⟨t, ht⟩ s hp
      have h0 : unitPivotStage A pivRow srcRow pivCol t (pivRow ⟨t, ht⟩) (pivCol s) = 0 := by
        simp [ih_prev, hr0_ne]
      have h1 : unitPivotStage A pivRow srcRow pivCol t (srcRow ⟨t, ht⟩) (pivCol s) = 0 := by
        simp [ih_prev, hr1_ne]
      rw [unitPivotClearCol_eq_of_zero_col h0 h1 r]
      exact ih_prev r
    · have hs_eq : s = ⟨t, ht⟩ := Fin.ext heq
      subst hs_eq
      by_cases hr : r = pivRow ⟨t, ht⟩
      · subst hr; simp [unitPivotClearCol_pivot_one (hpiv ⟨t, ht⟩)]
      · simp [hr, unitPivotClearCol_clear_ne (hpiv ⟨t, ht⟩) hr]

/-- If every step `s : Fin k` chooses an unused row `srcRow s` containing a `±1` pivot in
column `pivCol s`, and all non-pivot rows vanish after stage `k`, then `unitPivotStage ... k`
is `Matrix.RowEquivalent` to `A` and in `IsUnitPivotRREF`. -/
theorem unitPivotStage_isUnitPivotRREF {ρ σ R : Type*} [CommRing R] [Fintype ρ]
    [DecidableEq ρ] [DecidableEq R] (A : Matrix ρ σ R) {k : ℕ}
    (pivRow : Fin k ↪ ρ) (srcRow : Fin k → ρ) (pivCol : Fin k ↪ σ)
    (hpiv : ∀ s : Fin k,
      unitPivotStage A pivRow srcRow pivCol s.1 (srcRow s) (pivCol s) = 1 ∨
        unitPivotStage A pivRow srcRow pivCol s.1 (srcRow s) (pivCol s) = -1)
    (hfresh : ∀ s j : Fin k, j.1 < s.1 → srcRow s ≠ pivRow j)
    (hzero : ∀ r : ρ, r ∉ Set.range pivRow → ∀ c : σ,
      unitPivotStage A pivRow srcRow pivCol k r c = 0) :
    IsUnitPivotRREF (unitPivotStage A pivRow srcRow pivCol k) pivRow pivCol := by
  have hcol := unitPivotStage_cleared A pivRow srcRow pivCol hpiv hfresh k le_rfl
  refine
    { pivot_isUnit := fun t ↦ by
        simp only [hcol t t.2 (pivRow t), ite_true]
        exact isUnit_one
      off_diag_zero := fun s t hst ↦ by
        have hne : pivRow t ≠ pivRow s := fun h ↦ hst (pivRow.injective h).symm
        simp [hcol s s.2 (pivRow t), hne]
      nonPivot_row_zero := hzero }

/-- Kernel cardinality modulo `n ≠ 0` of an integer matrix `A` reduced to `IsUnitPivotRREF` via
`unitPivotStage`. -/
theorem natCard_ker_of_unitPivotStage {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    [DecidableEq ρ] (A : Matrix ρ σ ℤ) (n : ℕ) [NeZero n] {k : ℕ}
    (pivRow : Fin k ↪ ρ) (srcRow : Fin k → ρ) (pivCol : Fin k ↪ σ)
    (hpiv : ∀ s : Fin k,
      unitPivotStage A pivRow srcRow pivCol s.1 (srcRow s) (pivCol s) = 1 ∨
        unitPivotStage A pivRow srcRow pivCol s.1 (srcRow s) (pivCol s) = -1)
    (hfresh : ∀ s j : Fin k, j.1 < s.1 → srcRow s ≠ pivRow j)
    (hzero : ∀ r : ρ, r ∉ Set.range pivRow → ∀ c : σ,
      unitPivotStage A pivRow srcRow pivCol k r c = 0) :
    Nat.card (LinearMap.ker ((A.map (Int.castRingHom (ZMod n))).mulVecLin)) =
      n ^ (Fintype.card σ - k) := by
  let B := unitPivotStage A pivRow srcRow pivCol k
  have hB : IsUnitPivotRREF B pivRow pivCol :=
    unitPivotStage_isUnitPivotRREF A pivRow srcRow pivCol hpiv hfresh hzero
  have heq : Matrix.RowEquivalent (A.map (Int.castRingHom (ZMod n)))
      (B.map (Int.castRingHom (ZMod n))) :=
    rowEquivalent_map _ (unitPivotStage_rowEquivalent A pivRow srcRow pivCol k)
  rw [rowEquivalent_ker_mulVecLin_eq heq]
  exact natCard_ker_of_isUnitPivotRREF n (hB.map _)

end UnitPivotElimination

/-! ### 4. Concrete `±1`-Pivot Elimination Witness -/

section ConcreteWitness

/-- Concrete `2 × 4` `{-1, 0, 1}` congruence block `[[1, -1, 0, 1], [1, 0, -1, -1]]`. -/
def sampleCongruenceBlock : Matrix (Fin 2) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ (if i = 0 then ![1, -1, 0, 1] else ![1, 0, -1, -1]) j

/-- Unfolding characterization of `sampleCongruenceBlock`. -/
theorem sampleCongruenceBlock_def :
    sampleCongruenceBlock =
      Matrix.of fun i j ↦ (if i = 0 then ![1, -1, 0, 1] else ![1, 0, -1, -1]) j := by
  unfold sampleCongruenceBlock; rfl

/-- Entrywise evaluation of `sampleCongruenceBlock`. -/
@[simp]
theorem sampleCongruenceBlock_apply (i : Fin 2) (j : Fin 4) :
    sampleCongruenceBlock i j = (if i = 0 then ![1, -1, 0, 1] else ![1, 0, -1, -1]) j := by
  rw [sampleCongruenceBlock_def]; rfl

/-- Concrete non-vacuity witness for `unitPivotStage_isUnitPivotRREF` and
`natCard_ker_of_unitPivotStage`: `sampleCongruenceBlock` reduces in `2` `±1`-pivot steps to
`IsUnitPivotRREF`, giving kernel cardinality `n ^ 2` modulo any `n ≠ 0`. -/
theorem sampleCongruenceBlock_unitPivot_ker_card (n : ℕ) [NeZero n] :
    ∃ (B : Matrix (Fin 2) (Fin 4) ℤ),
      Matrix.RowEquivalent sampleCongruenceBlock B ∧
      IsUnitPivotRREF B (Function.Embedding.refl (Fin 2))
        ⟨![1, 2], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩ ∧
      Nat.card (LinearMap.ker ((sampleCongruenceBlock.map (Int.castRingHom (ZMod n))).mulVecLin)) =
        n ^ 2 := by
  let pivRow : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
  let pivCol : Fin 2 ↪ Fin 4 :=
    ⟨![1, 2], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  let srcRow : Fin 2 → Fin 2 := id
  have hstage0 : unitPivotStage sampleCongruenceBlock pivRow srcRow pivCol 0 (srcRow 0)
      (pivCol 0) = -1 := by
    rw [unitPivotStage_zero]
    decide
  have hstage1 : unitPivotStage sampleCongruenceBlock pivRow srcRow pivCol 1 (srcRow 1)
      (pivCol 1) = -1 := by
    rw [unitPivotStage_succ_of_lt _ _ _ _ (by decide), unitPivotStage_zero]
    rw [unitPivotClearCol_eq_of_zero_col (by decide) (by decide) _]
    decide
  have hpiv : ∀ s : Fin 2,
      unitPivotStage sampleCongruenceBlock pivRow srcRow pivCol s.1 (srcRow s) (pivCol s) = 1 ∨
        unitPivotStage sampleCongruenceBlock pivRow srcRow pivCol s.1 (srcRow s)
          (pivCol s) = -1 := by
    intro s; fin_cases s
    · exact Or.inr hstage0
    · exact Or.inr hstage1
  have hfresh : ∀ s j : Fin 2, j.1 < s.1 → srcRow s ≠ pivRow j := by
    intro s j hjs heq; fin_cases s <;> fin_cases j <;> simp_all [srcRow, pivRow]
  have hzero : ∀ r : Fin 2, r ∉ Set.range pivRow → ∀ c : Fin 4,
      unitPivotStage sampleCongruenceBlock pivRow srcRow pivCol 2 r c = 0 := by
    intro r hr; exfalso; exact hr ⟨r, rfl⟩
  refine ⟨unitPivotStage sampleCongruenceBlock pivRow srcRow pivCol 2,
    unitPivotStage_rowEquivalent _ _ _ _ 2,
    unitPivotStage_isUnitPivotRREF _ pivRow srcRow pivCol hpiv hfresh hzero, ?_⟩
  simpa using natCard_ker_of_unitPivotStage sampleCongruenceBlock n pivRow srcRow pivCol
    hpiv hfresh hzero

end ConcreteWitness

end Papers.arxiv_2510_25583
