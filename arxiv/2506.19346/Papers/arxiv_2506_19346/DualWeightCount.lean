module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Two classes
   of NMDS codes from Roth-Lempel codes", arXiv:2506.19346 (v1),
   https://arxiv.org/abs/2506.19346v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19346.CodingPrelims
public import Papers.arxiv_2506_19346.Defs
public import Papers.arxiv_2506_19346.SubsetSum

import Mathlib.LinearAlgebra.Lagrange

/-!
# General Dual Weight-`k` Counting Engine for Roth-Lempel Codes

This module formalizes the evaluation-set-parametric minimum-distance bounds, dual weight-`k`
support classification, dual weight-`k` multiplicity formula, and MDS/NMDS dichotomy for classical
Roth-Lempel codes `rothLempelCode α k M` over any finite field `F` and injective evaluation map
`α : ι → F`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2506_19346.le_hammingMinDist_rothLempelCode_euclideanDual`: lower bound
  `k ≤ ((rothLempelCode α k M).euclideanDual : Set (ι ⊕ Fin 2 → F)).hammingMinDist` for
  `3 ≤ k ≤ Fintype.card ι` and `M.det ≠ 0`.
* `Papers.arxiv_2506_19346.no_weight_k_dual_of_inr_zero`,
  `Papers.arxiv_2506_19346.no_weight_k_dual_of_inr_ne_zero`: non-existence of weight-`k` dual
  codewords whose two appended coordinates both vanish or are both nonzero.
* `Papers.arxiv_2506_19346.weight_k_dual_inr_left_iff`,
  `Papers.arxiv_2506_19346.card_weight_k_dual_inr_left`,
  `Papers.arxiv_2506_19346.weight_k_dual_inr_right_iff`,
  `Papers.arxiv_2506_19346.card_weight_k_dual_inr_right`: support characterization and exact
  `q - 1` scalar-multiple count for weight-`k` dual codewords supported on `(k - 1)` left
  coordinates and a single appended coordinate.
* `Papers.arxiv_2506_19346.weightDistribution_rothLempelCode_euclideanDual_k_eq`: closed-form
  expression for `A_k^⊥` in terms of `subsetSumCount (Finset.univ.image α) (k - 1)`.
* `Papers.arxiv_2506_19346.le_hammingMinDist_rothLempelCode`: lower bound
  `Fintype.card ι + 2 - k ≤ (rothLempelCode α k M : Set (ι ⊕ Fin 2 → F)).hammingMinDist`.
* `Papers.arxiv_2506_19346.isNMDS_rothLempelCode_of_weight_k_dual_pos`,
  `Papers.arxiv_2506_19346.isMDS_rothLempelCode_of_weight_k_dual_eq_zero`: exact NMDS vs. MDS
  dichotomy governed by whether `A_k^⊥ > 0` or `A_k^⊥ = 0`.

## Source correspondence

* Section 3 and Section 4 of Zhonghao Liang and Qunying Liao,
  *"Two classes of NMDS codes from Roth-Lempel codes"*, `arXiv:2506.19346v1` (unified structural
  proofs underlying `\label{C1dualdistance}`, and `\label{RL2}`).

## Formalization Notes

* None.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2506_19346

/-! ### Parity-check equations, Vandermonde systems, and Lagrange nodal weights -/

section ParityCheckAndVandermondeHelpers

variable {F ι : Type*} [Field F]

private lemma mem_rothLempelCode_euclideanDual_iff [Fintype ι] {α : ι → F} {k : ℕ} (hk : 2 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} {c : ι ⊕ Fin 2 → F} :
    c ∈ (rothLempelCode α k M).euclideanDual ↔
      (∀ r < k - 2, ∑ i : ι, c (Sum.inl i) * α i ^ r = 0) ∧
      (∑ i : ι, c (Sum.inl i) * α i ^ (k - 2)) +
        c (Sum.inr 0) * M 0 0 + c (Sum.inr 1) * M 0 1 = 0 ∧
      (∑ i : ι, c (Sum.inl i) * α i ^ (k - 1)) +
        c (Sum.inr 0) * M 1 0 + c (Sum.inr 1) * M 1 1 = 0 := by
  have hpc := isParityCheckMatrix_rothLempelGeneratorMatrix α hk M
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem] at hpc
  rw [hpc, funext_iff]
  constructor
  · intro h
    refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
    · have hr' := h ⟨r, by omega⟩
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply, rothLempelGeneratorMatrix_row_of_lt α k M hr,
        Fintype.sum_sum_type] at hr'
      simpa [mul_comm] using hr'
    · have hr' := h ⟨k - 2, by omega⟩
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
        rothLempelGeneratorMatrix_row_sub_two α hk M rfl, Fintype.sum_sum_type,
        Fin.sum_univ_two] at hr'
      simpa only [Sum.elim_inl, Sum.elim_inr, mul_comm, add_assoc] using hr'
    · have hr' := h ⟨k - 1, by omega⟩
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
        rothLempelGeneratorMatrix_row_sub_one α hk M rfl, Fintype.sum_sum_type,
        Fin.sum_univ_two] at hr'
      simpa only [Sum.elim_inl, Sum.elim_inr, mul_comm, add_assoc] using hr'
  · rintro ⟨hlow, hsub2, hsub1⟩ r
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hr : (r : ℕ) < k - 2
    · rw [rothLempelGeneratorMatrix_row_of_lt α k M hr, Fintype.sum_sum_type]
      simpa [mul_comm] using hlow r hr
    · by_cases hr2 : (r : ℕ) = k - 2
      · rw [rothLempelGeneratorMatrix_row_sub_two α hk M hr2, Fintype.sum_sum_type,
          Fin.sum_univ_two]
        simpa only [Sum.elim_inl, Sum.elim_inr, mul_comm, add_assoc] using hsub2
      · have hr1 : (r : ℕ) = k - 1 := by omega
        rw [rothLempelGeneratorMatrix_row_sub_one α hk M hr1, Fintype.sum_sum_type,
          Fin.sum_univ_two]
        simpa only [Sum.elim_inl, Sum.elim_inr, mul_comm, add_assoc] using hsub1

private lemma det_vandermonde_ne_zero_of_injective {n : ℕ} {x : Fin n → F}
    (hx : Function.Injective x) : (Matrix.vandermonde x).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  exact sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne' (hx h)

private lemma eq_zero_of_sum_pow_eq_zero {S : Finset ι} {α : ι → F}
    (hα : Set.InjOn α S) {w : ι → F}
    (hsum : ∀ r < S.card, ∑ i ∈ S, w i * α i ^ r = 0) :
    ∀ i ∈ S, w i = 0 := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hx_inj : Function.Injective (fun t : Fin S.card ↦ α (e t)) := by
    intro t₁ t₂ h
    exact e.injective (Subtype.ext (hα (e t₁).2 (e t₂).2 h))
  have hmul : (Matrix.vandermonde fun t : Fin S.card ↦ α (e t))ᵀ.mulVec
      (fun t : Fin S.card ↦ w (e t)) = 0 := by
    ext r
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hsum r r.isLt,
      ← Finset.sum_coe_sort S, ← Equiv.sum_comp e]
    simp [Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]
  have hdet : (Matrix.vandermonde fun t : Fin S.card ↦ α (e t))ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact det_vandermonde_ne_zero_of_injective hx_inj
  have hvec : (fun t : Fin S.card ↦ w (e t)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  intro i hi
  have ht := congrFun hvec (e.symm ⟨i, hi⟩)
  simpa using ht

private lemma solve_two_by_two_zero {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    {u₀ u₁ : F} (h0 : u₀ * M 0 0 + u₁ * M 0 1 = 0) (h1 : u₀ * M 1 0 + u₁ * M 1 1 = 0) :
    u₀ = 0 ∧ u₁ = 0 := by
  have hmul : M.mulVec ![u₀, u₁] = 0 := by
    ext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h1
  have hvec := Matrix.eq_zero_of_mulVec_eq_zero hM hmul
  exact ⟨by simpa using congrFun hvec 0, by simpa using congrFun hvec 1⟩

private lemma solve_two_by_two_row_zero {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    {b₀ b₁ : F} (h0 : b₀ * M 0 0 + b₁ * M 1 0 = 0) (h1 : b₀ * M 0 1 + b₁ * M 1 1 = 0) :
    b₀ = 0 ∧ b₁ = 0 := by
  have hdetT : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  exact solve_two_by_two_zero hdetT h0 h1

private lemma sum_inl_pow_eq_sum_support [DecidableEq F] [Fintype ι]
    (c : ι ⊕ Fin 2 → F) (α : ι → F) (r : ℕ) :
    (∑ i : ι, c (Sum.inl i) * α i ^ r) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ c (Sum.inl i) ≠ 0), c (Sum.inl i) * α i ^ r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : c (Sum.inl i) = 0 <;> simp [h]

private lemma hammingNorm_sum_eq [DecidableEq F] [Fintype ι] (c : ι ⊕ Fin 2 → F) :
    hammingNorm c =
      (Finset.univ.filter fun i : ι ↦ c (Sum.inl i) ≠ 0).card +
        (if c (Sum.inr 0) ≠ 0 then 1 else 0) +
        (if c (Sum.inr 1) ≠ 0 then 1 else 0) := by
  have h1 : hammingNorm c = ∑ x : ι ⊕ Fin 2, if c x ≠ 0 then 1 else 0 := by
    simp [hammingNorm, Finset.card_filter]
  rw [h1, Fintype.sum_sum_type, Fin.sum_univ_two, Finset.card_filter, add_assoc]

private lemma sum_pow_card_eq_sum_mul {S : Finset ι} (hS : 1 ≤ S.card)
    (α w : ι → F) (hlow : ∀ r < S.card - 1, ∑ i ∈ S, w i * α i ^ r = 0) :
    (∑ i ∈ S, w i * α i ^ S.card) =
      (∑ i ∈ S, α i) * (∑ i ∈ S, w i * α i ^ (S.card - 1)) := by
  let P : F[X] := ∏ j ∈ S, (Polynomial.X - Polynomial.C (α j))
  have hdeg : P.natDegree = S.card := Polynomial.natDegree_finsetProd_X_sub_C_eq_card S α
  have hmon : P.Monic := Polynomial.monic_prod_X_sub_C α S
  have hc_pred : P.coeff (S.card - 1) = -∑ j ∈ S, α j :=
    Polynomial.prod_X_sub_C_coeff_card_pred S α (by omega)
  have hc_top : P.coeff S.card = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
  have heval : ∀ i ∈ S, P.eval (α i) = 0 := fun i hi ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  have hzero : ∑ i ∈ S, w i * P.eval (α i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [heval i hi, mul_zero]
  have hexp : ∀ i, P.eval (α i) = ∑ r ∈ Finset.range (S.card + 1), P.coeff r * α i ^ r :=
    fun i ↦ Polynomial.eval_eq_sum_range' (by omega : P.natDegree < S.card + 1) _
  simp_rw [hexp, Finset.mul_sum] at hzero
  rw [Finset.sum_comm, Finset.sum_range_succ,
    show S.card = (S.card - 1) + 1 by omega, Finset.sum_range_succ,
    show (S.card - 1) + 1 = S.card by omega] at hzero
  have hlow_sum : ∑ r ∈ Finset.range (S.card - 1),
      ∑ i ∈ S, w i * (P.coeff r * α i ^ r) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hfactor : (∑ i ∈ S, w i * (P.coeff r * α i ^ r)) =
        P.coeff r * ∑ i ∈ S, w i * α i ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor, hlow r (Finset.mem_range.mp hr), mul_zero]
  rw [hlow_sum, zero_add, hc_pred, hc_top] at hzero
  have hterm1 : (∑ i ∈ S, w i * ((-∑ j ∈ S, α j) * α i ^ (S.card - 1))) =
      -(∑ j ∈ S, α j) * ∑ i ∈ S, w i * α i ^ (S.card - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm2 : (∑ i ∈ S, w i * (1 * α i ^ S.card)) = ∑ i ∈ S, w i * α i ^ S.card := by
    simp
  rw [hterm1, hterm2] at hzero
  linear_combination hzero

private lemma nodal_weights_properties [DecidableEq ι] {S : Finset ι} {α : ι → F}
    (hα : Function.Injective α) (hS : 1 ≤ S.card) :
    let u : ι → F := fun i ↦ if i ∈ S then ∏ j ∈ S.erase i, (α i - α j)⁻¹ else 0
    (∀ i, u i ≠ 0 ↔ i ∈ S) ∧
      (∀ r < S.card - 1, ∑ i ∈ S, u i * α i ^ r = 0) ∧
      (∑ i ∈ S, u i * α i ^ (S.card - 1) = 1) := by
  intro u
  have hu_mem : ∀ i ∈ S, u i ≠ 0 := by
    intro i hi
    simp only [u, hi, ↓reduceIte]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ inv_ne_zero (sub_ne_zero.mpr fun h ↦ ?_)
    exact (Finset.ne_of_mem_erase hj).symm (hα h)
  have hu_iff : ∀ i, u i ≠ 0 ↔ i ∈ S := fun i ↦ by
    by_cases hi : i ∈ S
    · exact ⟨fun _ ↦ hi, fun _ ↦ hu_mem i hi⟩
    · simp [u, hi]
  have hαS_inj : Function.Injective (fun x : S ↦ α x.1) := fun x y h ↦ Subtype.ext (hα h)
  have hu_eq : ∀ x : S, u x.1 = (TauCeti.grsNodalUnit hαS_inj x : F) := by
    intro x
    simp only [u, x.2, ↓reduceIte, TauCeti.coe_grsNodalUnit]
    refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.mem_of_mem_erase hj⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Subtype.ext_iff]
      exact (Finset.mem_erase.mp hj).1
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro y hy
      refine ⟨y.1, Finset.mem_erase.mpr ⟨?_, y.2⟩, rfl⟩
      exact fun h ↦ (Finset.ne_of_mem_erase hy) (Subtype.ext h)
    · intro _ _; rfl
  have hlow : ∀ r < S.card - 1, ∑ i ∈ S, u i * α i ^ r = 0 := by
    intro r hr
    rw [← Finset.sum_coe_sort S]
    have hsum := TauCeti.sum_grsNodalUnit_mul_eval_eq_zero hαS_inj (p := Polynomial.X ^ r) ?_
    · refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hsum
      rw [hu_eq x, Polynomial.eval_pow, Polynomial.eval_X]
    · rw [Polynomial.degree_X_pow, Fintype.card_coe]
      exact_mod_cast hr
  have htop : ∑ i ∈ S, u i * α i ^ (S.card - 1) = 1 := by
    have hlag := (Lagrange.eq_interpolate (s := S) (v := α) hα.injOn
      (f := Polynomial.X ^ (S.card - 1)) (by
        rw [Polynomial.degree_X_pow]
        exact_mod_cast (by omega : S.card - 1 < S.card))).symm
    have hcoeff := congrArg (fun p : F[X] ↦ p.coeff (S.card - 1)) hlag
    rw [Lagrange.interpolate_eq_sum, Polynomial.finsetSum_coeff,
      Polynomial.coeff_X_pow_self] at hcoeff
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).symm.trans hcoeff
    have hmon : (∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (α j))).Monic :=
      Polynomial.monic_prod_X_sub_C α (S.erase i)
    have hdeg : (∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (α j))).natDegree = S.card - 1 := by
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem hi]
    rw [Polynomial.coeff_C_mul, ← hdeg, hmon.coeff_natDegree, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X, div_eq_mul_inv, mul_comm]
    simp [u, hi]
  exact ⟨hu_iff, hlow, htop⟩

end ParityCheckAndVandermondeHelpers

/-! ### Dual minimum distance lower bound (`d(C^⊥) ≥ k`) -/

section DualMinDist

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- For `3 ≤ k ≤ Fintype.card ι`, injective `α : ι → F`, and `M : Matrix (Fin 2) (Fin 2) F` with
`M.det ≠ 0`, the Euclidean dual `(rothLempelCode α k M).euclideanDual` has minimum Hamming distance
at least `k`. -/
theorem le_hammingMinDist_rothLempelCode_euclideanDual {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk3 : 3 ≤ k) (hk : k ≤ Fintype.card ι) {M : Matrix (Fin 2) (Fin 2) F}
    (hM : M.det ≠ 0) :
    k ≤ ((rothLempelCode α k M).euclideanDual : Set (ι ⊕ Fin 2 → F)).hammingMinDist := by
  classical
  have hdual_ne_bot : (rothLempelCode α k M).euclideanDual ≠ ⊥ := by
    intro hbot
    have hdim := finrank_rothLempelCode_euclideanDual hα hk M
    rw [hbot, finrank_bot] at hdim
    omega
  have hdual_add : (rothLempelCode α k M).euclideanDual.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hdual_ne_bot (Submodule.toAddSubgroup_injective h)
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hdual_add]
  intro c hc hc_ne
  rw [Submodule.mem_toAddSubgroup] at hc
  by_contra hlt
  have hwt : hammingNorm c ≤ k - 1 := by omega
  rcases (mem_rothLempelCode_euclideanDual_iff (by omega : 2 ≤ k)).mp hc with ⟨hlow, hsub2, hsub1⟩
  let S : Finset ι := Finset.univ.filter fun i ↦ c (Sum.inl i) ≠ 0
  have hnorm := hammingNorm_sum_eq c
  change hammingNorm c = S.card + (if c (Sum.inr 0) ≠ 0 then 1 else 0) +
    (if c (Sum.inr 1) ≠ 0 then 1 else 0) at hnorm
  have hInjS : Set.InjOn α S := hα.injOn
  have hlowS : ∀ r < k - 2, ∑ i ∈ S, c (Sum.inl i) * α i ^ r = 0 := fun r hr ↦ by
    rw [← sum_inl_pow_eq_sum_support c α r]; exact hlow r hr
  have hsub2S : (∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 2)) +
      c (Sum.inr 0) * M 0 0 + c (Sum.inr 1) * M 0 1 = 0 := by
    rwa [← sum_inl_pow_eq_sum_support c α (k - 2)]
  have hsub1S : (∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 1)) +
      c (Sum.inr 0) * M 1 0 + c (Sum.inr 1) * M 1 1 = 0 := by
    rwa [← sum_inl_pow_eq_sum_support c α (k - 1)]
  apply hc_ne
  ext x
  by_cases h0 : c (Sum.inr 0) = 0 <;> by_cases h1 : c (Sum.inr 1) = 0
  · have hScard : S.card ≤ k - 1 := by simp [h0, h1] at hnorm; omega
    have hw0 : ∀ i ∈ S, c (Sum.inl i) = 0 := by
      refine eq_zero_of_sum_pow_eq_zero hInjS fun r hr ↦ ?_
      by_cases hr2 : r < k - 2
      · exact hlowS r hr2
      · have hreq : r = k - 2 := by omega
        subst hreq; simpa [h0, h1] using hsub2S
    cases x with
    | inl i =>
      rw [Pi.zero_apply]
      by_cases hi : c (Sum.inl i) = 0
      · exact hi
      · exact hw0 i (by simp [S, hi])
    | inr j => fin_cases j <;> simp [h0, h1]
  · have hScard : S.card ≤ k - 2 := by simp [h0, h1] at hnorm; omega
    have hw0 : ∀ i ∈ S, c (Sum.inl i) = 0 :=
      eq_zero_of_sum_pow_eq_zero hInjS fun r hr ↦ hlowS r (by omega)
    have hsum2 : ∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
    have hsum1 : ∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
    rw [hsum2, h0, zero_add, zero_mul, zero_add, mul_eq_zero] at hsub2S
    rw [hsum1, h0, zero_add, zero_mul, zero_add, mul_eq_zero] at hsub1S
    have hM01 : M 0 1 = 0 := hsub2S.resolve_left h1
    have hM11 : M 1 1 = 0 := hsub1S.resolve_left h1
    exfalso; apply hM; rw [Matrix.det_fin_two, hM01, hM11]; ring
  · have hScard : S.card ≤ k - 2 := by simp [h0, h1] at hnorm; omega
    have hw0 : ∀ i ∈ S, c (Sum.inl i) = 0 :=
      eq_zero_of_sum_pow_eq_zero hInjS fun r hr ↦ hlowS r (by omega)
    have hsum2 : ∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
    have hsum1 : ∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
    rw [hsum2, h1, zero_add, zero_mul, add_zero, mul_eq_zero] at hsub2S
    rw [hsum1, h1, zero_add, zero_mul, add_zero, mul_eq_zero] at hsub1S
    have hM00 : M 0 0 = 0 := hsub2S.resolve_left h0
    have hM10 : M 1 0 = 0 := hsub1S.resolve_left h0
    exfalso; apply hM; rw [Matrix.det_fin_two, hM00, hM10]; ring
  · have hScard : S.card ≤ k - 3 := by simp [h0, h1] at hnorm; omega
    by_cases h0_mem : ∃ i₀ ∈ S, α i₀ = 0
    · -- `0` is among the `S`-evaluations: delete row `k - 3` (use rows `0..k - 4`).
      rcases h0_mem with ⟨i₀, hi₀S, hα0⟩
      let S' : Finset ι := S.erase i₀
      have hScard' : S'.card ≤ k - 4 := by
        rw [Finset.card_erase_of_mem hi₀S]; omega
      have hlowS' : ∀ r < S'.card, ∑ i ∈ S', (c (Sum.inl i) * α i) * α i ^ r = 0 := by
        intro r hr
        have hsum_r1 := hlowS (r + 1) (by omega)
        rw [← Finset.add_sum_erase S _ hi₀S, hα0, zero_pow (by omega), mul_zero,
          zero_add] at hsum_r1
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum_r1
        rw [pow_succ', mul_assoc]
      have hwS' : ∀ i ∈ S', c (Sum.inl i) * α i = 0 :=
        eq_zero_of_sum_pow_eq_zero hα.injOn hlowS'
      have hwS'_zero : ∀ i ∈ S', c (Sum.inl i) = 0 := by
        intro i hi
        have hne0 : α i ≠ 0 := fun h ↦
          (Finset.ne_of_mem_erase hi) (hα (h.trans hα0.symm))
        exact (mul_eq_zero.mp (hwS' i hi)).resolve_right hne0
      have hi₀_zero : c (Sum.inl i₀) = 0 := by
        have h0row := hlowS 0 (by omega)
        rw [← Finset.add_sum_erase S _ hi₀S, pow_zero, mul_one] at h0row
        have hrest : ∑ i ∈ S.erase i₀, c (Sum.inl i) * α i ^ 0 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hwS'_zero i hi, zero_mul]
        rw [hrest, add_zero] at h0row
        exact h0row
      have hw0 : ∀ i ∈ S, c (Sum.inl i) = 0 := by
        intro i hi
        by_cases hii₀ : i = i₀
        · subst hii₀; exact hi₀_zero
        · exact hwS'_zero i (Finset.mem_erase.mpr ⟨hii₀, hi⟩)
      have hsum2 : ∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 2) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
      have hsum1 : ∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 1) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
      rw [hsum2, zero_add] at hsub2S
      rw [hsum1, zero_add] at hsub1S
      exact absurd (solve_two_by_two_zero hM hsub2S hsub1S).1 h0
    · -- `0` is not among the `S`-evaluations: delete row `0` (use rows `1..k - 3`).
      push Not at h0_mem
      have hlow_shift : ∀ r < S.card, ∑ i ∈ S, (c (Sum.inl i) * α i) * α i ^ r = 0 := by
        intro r hr
        have hsum_r1 := hlowS (r + 1) (by omega)
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum_r1
        rw [pow_succ', mul_assoc]
      have hw_mul : ∀ i ∈ S, c (Sum.inl i) * α i = 0 :=
        eq_zero_of_sum_pow_eq_zero hInjS hlow_shift
      have hw0 : ∀ i ∈ S, c (Sum.inl i) = 0 := fun i hi ↦
        (mul_eq_zero.mp (hw_mul i hi)).resolve_right (h0_mem i hi)
      have hsum2 : ∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 2) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
      have hsum1 : ∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 1) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
      rw [hsum2, zero_add] at hsub2S
      rw [hsum1, zero_add] at hsub1S
      exact absurd (solve_two_by_two_zero hM hsub2S hsub1S).1 h0

end DualMinDist

/-! ### Non-existence of weight-`k` dual codewords with `0` or `2` appended coordinates -/

section DualWeightKExclusion

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- No dual codeword `c ∈ (rothLempelCode α k M).euclideanDual` of Hamming weight `k` (`2 ≤ k`) has
both appended coordinates `c (Sum.inr 0)` and `c (Sum.inr 1)` equal to `0`. -/
theorem no_weight_k_dual_of_inr_zero {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk2 : 2 ≤ k) {M : Matrix (Fin 2) (Fin 2) F}
    {c : ι ⊕ Fin 2 → F} (hc : c ∈ (rothLempelCode α k M).euclideanDual)
    (hwt : hammingNorm c = k) (h0 : c (Sum.inr 0) = 0) (h1 : c (Sum.inr 1) = 0) : False := by
  rcases (mem_rothLempelCode_euclideanDual_iff hk2).mp hc with ⟨hlow, hsub2, hsub1⟩
  let S : Finset ι := Finset.univ.filter fun i ↦ c (Sum.inl i) ≠ 0
  have hnorm := hammingNorm_sum_eq c
  change hammingNorm c = S.card + (if c (Sum.inr 0) ≠ 0 then 1 else 0) +
    (if c (Sum.inr 1) ≠ 0 then 1 else 0) at hnorm
  have hScard : S.card = k := by simp [h0, h1] at hnorm; omega
  have hw0 : ∀ i ∈ S, c (Sum.inl i) = 0 := by
    refine eq_zero_of_sum_pow_eq_zero hα.injOn fun r hr ↦ ?_
    rw [← sum_inl_pow_eq_sum_support c α r]
    by_cases hr2 : r < k - 2
    · exact hlow r hr2
    · by_cases heq2 : r = k - 2
      · subst heq2; simpa [h0, h1] using hsub2
      · have heq1 : r = k - 1 := by omega
        subst heq1; simpa [h0, h1] using hsub1
  have hc_zero : c = 0 := by
    ext x
    cases x with
    | inl i =>
      rw [Pi.zero_apply]
      by_cases hi : c (Sum.inl i) = 0
      · exact hi
      · exact hw0 i (by simp [S, hi])
    | inr j => fin_cases j <;> simp [h0, h1]
  rw [hc_zero, hammingNorm_zero] at hwt
  omega

/-- No dual codeword `c ∈ (rothLempelCode α k M).euclideanDual` of Hamming weight `k` (`2 ≤ k`,
`M.det ≠ 0`) has both appended coordinates `c (Sum.inr 0)` and `c (Sum.inr 1)` nonzero. -/
theorem no_weight_k_dual_of_inr_ne_zero {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk2 : 2 ≤ k) {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    {c : ι ⊕ Fin 2 → F} (hc : c ∈ (rothLempelCode α k M).euclideanDual)
    (hwt : hammingNorm c = k) (h0 : c (Sum.inr 0) ≠ 0) (h1 : c (Sum.inr 1) ≠ 0) : False := by
  rcases (mem_rothLempelCode_euclideanDual_iff hk2).mp hc with ⟨hlow, hsub2, hsub1⟩
  let S : Finset ι := Finset.univ.filter fun i ↦ c (Sum.inl i) ≠ 0
  have hnorm := hammingNorm_sum_eq c
  change hammingNorm c = S.card + (if c (Sum.inr 0) ≠ 0 then 1 else 0) +
    (if c (Sum.inr 1) ≠ 0 then 1 else 0) at hnorm
  have hScard : S.card = k - 2 := by simp [h0, h1] at hnorm; omega
  have hw0 : ∀ i ∈ S, c (Sum.inl i) = 0 := by
    refine eq_zero_of_sum_pow_eq_zero hα.injOn fun r hr ↦ ?_
    rw [← sum_inl_pow_eq_sum_support c α r]
    exact hlow r (by omega)
  have hsum2 : ∑ i : ι, c (Sum.inl i) * α i ^ (k - 2) = 0 := by
    rw [sum_inl_pow_eq_sum_support]; exact Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
  have hsum1 : ∑ i : ι, c (Sum.inl i) * α i ^ (k - 1) = 0 := by
    rw [sum_inl_pow_eq_sum_support]; exact Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_mul]
  rw [hsum2, zero_add] at hsub2
  rw [hsum1, zero_add] at hsub1
  exact h0 (solve_two_by_two_zero hM hsub2 hsub1).1

end DualWeightKExclusion

/-! ### Support characterization and exact count of weight-`k` dual codewords -/

section DualWeightKSupportAndCount

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

private lemma single_inr_dual_iff {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk2 : 2 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) {S : Finset ι} (hScard : S.card = k - 1)
    (j : Fin 2) :
    (∃ c ∈ (rothLempelCode α k M).euclideanDual, hammingNorm c = k ∧
      c (Sum.inr j) ≠ 0 ∧ c (Sum.inr (1 - j)) = 0 ∧ ∀ i, c (Sum.inl i) ≠ 0 ↔ i ∈ S) ↔
    M 0 j ≠ 0 ∧ ∑ i ∈ S, α i = M 1 j / M 0 j := by
  classical
  have hS1 : 1 ≤ S.card := by omega
  obtain ⟨hu_supp, hu_low, hu_top⟩ := nodal_weights_properties (S := S) hα hS1
  let u : ι → F := fun i ↦ if i ∈ S then ∏ j' ∈ S.erase i, (α i - α j')⁻¹ else 0
  change (∀ i, u i ≠ 0 ↔ i ∈ S) at hu_supp
  change (∀ r < S.card - 1, ∑ i ∈ S, u i * α i ^ r = 0) at hu_low
  change (∑ i ∈ S, u i * α i ^ (S.card - 1) = 1) at hu_top
  constructor
  · rintro ⟨c, hc, _, hcj, hc_other, hsupp⟩
    rcases (mem_rothLempelCode_euclideanDual_iff hk2).mp hc with ⟨hlow, hsub2, hsub1⟩
    have hS_eq : (Finset.univ.filter fun i ↦ c (Sum.inl i) ≠ 0) = S := by
      ext i; simp [hsupp]
    have hlowS : ∀ r < S.card - 1, ∑ i ∈ S, c (Sum.inl i) * α i ^ r = 0 := fun r hr ↦ by
      rw [← hS_eq, ← sum_inl_pow_eq_sum_support]; exact hlow r (by omega)
    have hpow_rel := sum_pow_card_eq_sum_mul hS1 α (fun i ↦ c (Sum.inl i)) hlowS
    rw [hScard, show k - 1 - 1 = k - 2 by omega] at hpow_rel
    have hsum2 : (∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 2)) + c (Sum.inr j) * M 0 j = 0 := by
      fin_cases j
      · have hco : c (Sum.inr 1) = 0 := hc_other
        rw [sum_inl_pow_eq_sum_support, hS_eq, hco, zero_mul, add_zero] at hsub2
        exact hsub2
      · have hco : c (Sum.inr 0) = 0 := hc_other
        rw [sum_inl_pow_eq_sum_support, hS_eq, hco, zero_mul, add_zero] at hsub2
        exact hsub2
    have hsum1 : (∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 1)) + c (Sum.inr j) * M 1 j = 0 := by
      fin_cases j
      · have hco : c (Sum.inr 1) = 0 := hc_other
        rw [sum_inl_pow_eq_sum_support, hS_eq, hco, zero_mul, add_zero] at hsub1
        exact hsub1
      · have hco : c (Sum.inr 0) = 0 := hc_other
        rw [sum_inl_pow_eq_sum_support, hS_eq, hco, zero_mul, add_zero] at hsub1
        exact hsub1
    have hM0j : M 0 j ≠ 0 := by
      intro h0j
      rw [h0j, mul_zero, add_zero] at hsum2
      rw [hsum2, mul_zero] at hpow_rel
      have hM1j : M 1 j = 0 := by
        rw [hpow_rel, zero_add, mul_eq_zero] at hsum1
        exact hsum1.resolve_left hcj
      apply hM
      fin_cases j <;> simp_all [Matrix.det_fin_two]
    refine ⟨hM0j, ?_⟩
    have heq2 : ∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 2) = -c (Sum.inr j) * M 0 j := by
      linear_combination hsum2
    have heq1 : ∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 1) = -c (Sum.inr j) * M 1 j := by
      linear_combination hsum1
    rw [heq2, heq1] at hpow_rel
    have hrel : (∑ i ∈ S, α i) * M 0 j = M 1 j := by
      apply mul_left_cancel₀ hcj
      linear_combination hpow_rel
    exact (eq_div_iff hM0j).mpr hrel
  · rintro ⟨hM0j, hsum_eq⟩
    let c : ι ⊕ Fin 2 → F := Sum.elim (fun i ↦ -M 0 j * u i)
      (fun j' ↦ if j' = j then 1 else 0)
    have hsupp : ∀ i, c (Sum.inl i) ≠ 0 ↔ i ∈ S := fun i ↦ by
      simp only [c, Sum.elim_inl, ne_eq, mul_eq_zero, neg_eq_zero, hM0j, false_or]
      exact hu_supp i
    have hcj : c (Sum.inr j) ≠ 0 := by simp [c]
    have hc_other : c (Sum.inr (1 - j)) = 0 := by fin_cases j <;> simp [c]
    have hS_eq : (Finset.univ.filter fun i ↦ c (Sum.inl i) ≠ 0) = S := by
      ext i; simp [hsupp]
    have hwt : hammingNorm c = k := by
      rw [hammingNorm_sum_eq, hS_eq, hScard]
      fin_cases j <;> (simp [c]; omega)
    have hc_mem : c ∈ (rothLempelCode α k M).euclideanDual := by
      rw [mem_rothLempelCode_euclideanDual_iff hk2]
      have hpow_u := sum_pow_card_eq_sum_mul hS1 α u hu_low
      rw [hu_top, mul_one, hScard, hsum_eq] at hpow_u
      refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
      · rw [sum_inl_pow_eq_sum_support, hS_eq]
        have hfac : (∑ i ∈ S, c (Sum.inl i) * α i ^ r) =
            -M 0 j * ∑ i ∈ S, u i * α i ^ r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [c, Sum.elim_inl]; ring
        rw [hfac, hu_low r (by omega), mul_zero]
      · rw [sum_inl_pow_eq_sum_support, hS_eq]
        have hfac : (∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 2)) = -M 0 j := by
          have h1 : (∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 2)) =
              -M 0 j * ∑ i ∈ S, u i * α i ^ (S.card - 1) := by
            rw [hScard, show k - 1 - 1 = k - 2 by omega, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [c, Sum.elim_inl]; ring
          rw [h1, hu_top, mul_one]
        rw [hfac]
        fin_cases j <;> simp [c]
      · rw [sum_inl_pow_eq_sum_support, hS_eq]
        have hfac : (∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 1)) = -M 1 j := by
          have h1 : (∑ i ∈ S, c (Sum.inl i) * α i ^ (k - 1)) =
              -M 0 j * ∑ i ∈ S, u i * α i ^ (k - 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [c, Sum.elim_inl]; ring
          rw [h1, hpow_u]
          field_simp [hM0j]
        rw [hfac]
        fin_cases j <;> simp [c]
    exact ⟨c, hc_mem, hwt, hcj, hc_other, hsupp⟩

private lemma card_single_inr_dual [Fintype F] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk2 : 2 ≤ k) {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    {S : Finset ι} (hScard : S.card = k - 1) (j : Fin 2) :
    Nat.card {c : ι ⊕ Fin 2 → F //
      c ∈ (rothLempelCode α k M).euclideanDual ∧ hammingNorm c = k ∧
        c (Sum.inr j) ≠ 0 ∧ c (Sum.inr (1 - j)) = 0 ∧
        ∀ i, c (Sum.inl i) ≠ 0 ↔ i ∈ S} =
    if M 0 j ≠ 0 ∧ ∑ i ∈ S, α i = M 1 j / M 0 j then Fintype.card F - 1 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  split_ifs with hcond
  · obtain ⟨c₀, hc₀, hwt₀, hcj₀, hco₀, hsupp₀⟩ :=
      (single_inr_dual_iff hα hk2 hM hScard j).mpr hcond
    let a₀ := c₀ (Sum.inr j)
    have ha₀ : a₀ ≠ 0 := hcj₀
    -- Every codeword `c` in the filter is uniquely `(c (Sum.inr j) / a₀) • c₀`.
    have huniq : ∀ c, c ∈ (rothLempelCode α k M).euclideanDual →
        c (Sum.inr (1 - j)) = 0 → (∀ i ∉ S, c (Sum.inl i) = 0) →
        c = (c (Sum.inr j) / a₀) • c₀ := by
      intro c hc hco hzero_outside
      let d := c - (c (Sum.inr j) / a₀) • c₀
      have hd_mem : d ∈ (rothLempelCode α k M).euclideanDual :=
        Submodule.sub_mem _ hc (Submodule.smul_mem _ _ hc₀)
      have hdj : d (Sum.inr j) = 0 := by
        simp [d, a₀, div_mul_cancel₀ _ ha₀]
      have hd_other : d (Sum.inr (1 - j)) = 0 := by
        simp [d, hco, hco₀]
      have hd_out : ∀ i ∉ S, d (Sum.inl i) = 0 := fun i hi ↦ by
        have hc₀_i : c₀ (Sum.inl i) = 0 := by
          by_contra hne; exact hi ((hsupp₀ i).mp hne)
        simp [d, hzero_outside i hi, hc₀_i]
      rcases (mem_rothLempelCode_euclideanDual_iff hk2).mp hd_mem with ⟨hlow, hsub2, _⟩
      have hsum_eq : ∀ r, (∑ i : ι, d (Sum.inl i) * α i ^ r) =
          ∑ i ∈ S, d (Sum.inl i) * α i ^ r := fun r ↦ by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro i _ hi; rw [hd_out i hi, zero_mul]
      have hd_S : ∀ i ∈ S, d (Sum.inl i) = 0 := by
        refine eq_zero_of_sum_pow_eq_zero hα.injOn fun r hr ↦ ?_
        rw [← hsum_eq r]
        by_cases hr2 : r < k - 2
        · exact hlow r hr2
        · have heq : r = k - 2 := by omega
          subst heq
          have hd0_inr : d (Sum.inr 0) = 0 ∧ d (Sum.inr 1) = 0 := by
            fin_cases j
            · exact ⟨by simpa using hdj, by simpa using hd_other⟩
            · exact ⟨by simpa using hd_other, by simpa using hdj⟩
          rw [hd0_inr.1, hd0_inr.2, zero_mul, zero_mul, add_zero, add_zero] at hsub2
          exact hsub2
      have hd0 : d = 0 := by
        ext x
        cases x with
        | inl i =>
          rw [Pi.zero_apply]
          by_cases hi : i ∈ S
          · exact hd_S i hi
          · exact hd_out i hi
        | inr j' =>
          rw [Pi.zero_apply]
          fin_cases j <;> fin_cases j' <;> first | exact hdj | exact hd_other
      exact sub_eq_zero.mp hd0
    have hcard_units : (Finset.univ.filter (fun t : F ↦ t ≠ 0)).card = Fintype.card F - 1 := by
      have h := Finset.card_erase_of_mem (Finset.mem_univ (0 : F))
      rw [Finset.card_univ] at h
      rw [← h]
      congr 1; ext t; simp
    rw [← hcard_units]
    refine Finset.card_bij (fun c _ ↦ c (Sum.inr j) / a₀) ?_ ?_ ?_
    · intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨_, _, hcj, _, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_ne_zero hcj ha₀⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      rcases (Finset.mem_filter.mp hc₁).2 with ⟨hm₁, _, _, hco₁, hs₁⟩
      rcases (Finset.mem_filter.mp hc₂).2 with ⟨hm₂, _, _, hco₂, hs₂⟩
      have ho₁ : ∀ i ∉ S, c₁ (Sum.inl i) = 0 := fun i hi ↦ by
        by_contra hne; exact hi ((hs₁ i).mp hne)
      have ho₂ : ∀ i ∉ S, c₂ (Sum.inl i) = 0 := fun i hi ↦ by
        by_contra hne; exact hi ((hs₂ i).mp hne)
      rw [huniq c₁ hm₁ hco₁ ho₁, huniq c₂ hm₂ hco₂ ho₂, heq]
    · intro t ht
      have ht_ne : t ≠ 0 := (Finset.mem_filter.mp ht).2
      refine ⟨t • c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Submodule.smul_mem _ t hc₀, ?_, ?_, ?_, ?_⟩, ?_⟩
      · have hnorm_smul : hammingNorm (t • c₀) = hammingNorm c₀ := by
          simp only [hammingNorm, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or]
          congr 1; ext x; simp [ht_ne]
        rw [hnorm_smul, hwt₀]
      · simp [ht_ne, hcj₀]
      · simp [hco₀]
      · intro i; simp [ht_ne, hsupp₀]
      · simp [a₀, mul_div_cancel_right₀ t ha₀]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    exact hcond ((single_inr_dual_iff hα hk2 hM hScard j).mp ⟨c, hc.1, hc.2⟩)

/-- Support characterization for weight-`k` dual codewords of `rothLempelCode α k M` with first
appended coordinate nonzero and second appended coordinate zero: such a codeword supported on a
`(k - 1)`-subset `S : Finset ι` exists if and only if `M 0 0 ≠ 0` and
`∑ i ∈ S, α i = M 1 0 / M 0 0`. -/
theorem weight_k_dual_inr_left_iff {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk2 : 2 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) {S : Finset ι} (hScard : S.card = k - 1) :
    (∃ c ∈ (rothLempelCode α k M).euclideanDual, hammingNorm c = k ∧
      c (Sum.inr 0) ≠ 0 ∧ c (Sum.inr 1) = 0 ∧ ∀ i, c (Sum.inl i) ≠ 0 ↔ i ∈ S) ↔
    M 0 0 ≠ 0 ∧ ∑ i ∈ S, α i = M 1 0 / M 0 0 :=
  single_inr_dual_iff hα hk2 hM hScard 0

/-- Exact count (`Fintype.card F - 1` when `M 0 0 ≠ 0` and `∑ i ∈ S, α i = M 1 0 / M 0 0`, else
`0`) of weight-`k` dual codewords of `rothLempelCode α k M` supported on `S` and `Sum.inr 0`. -/
theorem card_weight_k_dual_inr_left [Fintype F] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk2 : 2 ≤ k) {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    {S : Finset ι} (hScard : S.card = k - 1) :
    Nat.card {c : ι ⊕ Fin 2 → F //
      c ∈ (rothLempelCode α k M).euclideanDual ∧ hammingNorm c = k ∧
        c (Sum.inr 0) ≠ 0 ∧ c (Sum.inr 1) = 0 ∧
        ∀ i, c (Sum.inl i) ≠ 0 ↔ i ∈ S} =
    if M 0 0 ≠ 0 ∧ ∑ i ∈ S, α i = M 1 0 / M 0 0 then Fintype.card F - 1 else 0 :=
  card_single_inr_dual hα hk2 hM hScard 0

/-- Support characterization for weight-`k` dual codewords of `rothLempelCode α k M` with first
appended coordinate zero and second appended coordinate nonzero: such a codeword supported on a
`(k - 1)`-subset `S : Finset ι` exists if and only if `M 0 1 ≠ 0` and
`∑ i ∈ S, α i = M 1 1 / M 0 1`. -/
theorem weight_k_dual_inr_right_iff {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk2 : 2 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) {S : Finset ι} (hScard : S.card = k - 1) :
    (∃ c ∈ (rothLempelCode α k M).euclideanDual, hammingNorm c = k ∧
      c (Sum.inr 0) = 0 ∧ c (Sum.inr 1) ≠ 0 ∧ ∀ i, c (Sum.inl i) ≠ 0 ↔ i ∈ S) ↔
    M 0 1 ≠ 0 ∧ ∑ i ∈ S, α i = M 1 1 / M 0 1 := by
  simpa [and_left_comm] using single_inr_dual_iff hα hk2 hM hScard 1

/-- Exact count (`Fintype.card F - 1` when `M 0 1 ≠ 0` and `∑ i ∈ S, α i = M 1 1 / M 0 1`, else
`0`) of weight-`k` dual codewords of `rothLempelCode α k M` supported on `S` and `Sum.inr 1`. -/
theorem card_weight_k_dual_inr_right [Fintype F] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk2 : 2 ≤ k) {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    {S : Finset ι} (hScard : S.card = k - 1) :
    Nat.card {c : ι ⊕ Fin 2 → F //
      c ∈ (rothLempelCode α k M).euclideanDual ∧ hammingNorm c = k ∧
        c (Sum.inr 0) = 0 ∧ c (Sum.inr 1) ≠ 0 ∧
        ∀ i, c (Sum.inl i) ≠ 0 ↔ i ∈ S} =
    if M 0 1 ≠ 0 ∧ ∑ i ∈ S, α i = M 1 1 / M 0 1 then Fintype.card F - 1 else 0 := by
  rw [← card_single_inr_dual hα hk2 hM hScard 1]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ by simp only [sub_self]; tauto)

private lemma subset_sum_image_card_eq {α : ι → F} (hα : Function.Injective α) (m : ℕ) (b : F) :
    (((Finset.univ : Finset ι).powersetCard m).filter fun S ↦ ∑ i ∈ S, α i = b).card =
      subsetSumCount (Finset.univ.image α) m b := by
  classical
  rw [subsetSumCount_def]
  refine Finset.card_bij (fun S _ ↦ S.image α) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpc, hSsum⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.mem_image_of_mem α (Finset.mem_univ i)
    · rw [Finset.card_image_of_injective S hα, (Finset.mem_powersetCard.mp hSpc).2]
    · rwa [Finset.sum_image (fun _ _ _ _ h ↦ hα h)]
  · intro S₁ _ S₂ _ h
    ext i
    have himg : i ∈ S₁ ↔ α i ∈ S₁.image α :=
      ⟨Finset.mem_image_of_mem α, fun hi ↦ by
        rcases Finset.mem_image.mp hi with ⟨j, hj, hj_eq⟩
        exact hα hj_eq ▸ hj⟩
    have himg2 : i ∈ S₂ ↔ α i ∈ S₂.image α :=
      ⟨Finset.mem_image_of_mem α, fun hi ↦ by
        rcases Finset.mem_image.mp hi with ⟨j, hj, hj_eq⟩
        exact hα hj_eq ▸ hj⟩
    rw [himg, himg2, h]
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTpc, hTsum⟩
    let S := Finset.univ.filter fun i ↦ α i ∈ T
    have himg : S.image α = T := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      · intro hy
        have hy_univ : y ∈ Finset.univ.image α := (Finset.mem_powersetCard.mp hTpc).1 hy
        rcases Finset.mem_image.mp hy_univ with ⟨i, _, rfl⟩
        exact Finset.mem_image_of_mem α (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy⟩)
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩,
      himg⟩
    · rw [← Finset.card_image_of_injective S hα, himg, (Finset.mem_powersetCard.mp hTpc).2]
    · have hsum_img := Finset.sum_image (f := id) (g := α) (s := S) (fun _ _ _ _ h ↦ hα h)
      simp only [id_eq, himg] at hsum_img
      exact hsum_img.symm.trans hTsum

/-- Exact formula for the weight-`k` multiplicity `A_k^⊥` of `(rothLempelCode α k M).euclideanDual`
in terms of subset-sum counts `#N(k - 1, b, α(ι))` for `3 ≤ k` and `M.det ≠ 0`. -/
theorem weightDistribution_rothLempelCode_euclideanDual_k_eq [Fintype F] {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk3 : 3 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    ((rothLempelCode α k M).euclideanDual : Set (ι ⊕ Fin 2 → F)).weightDistribution k =
      (Fintype.card F - 1) *
        ((if M 0 0 = 0 then 0 else subsetSumCount (Finset.univ.image α) (k - 1) (M 1 0 / M 0 0)) +
          (if M 0 1 = 0 then 0
            else subsetSumCount (Finset.univ.image α) (k - 1) (M 1 1 / M 0 1))) := by
  classical
  have hk2 : 2 ≤ k := by omega
  let W := Finset.univ.filter fun c : ι ⊕ Fin 2 → F ↦
    c ∈ (rothLempelCode α k M).euclideanDual ∧ hammingNorm c = k
  have hW_card : ((rothLempelCode α k M).euclideanDual : Set (ι ⊕ Fin 2 → F)).weightDistribution k =
      W.card := by
    rw [Set.weightDistribution_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hW_card]
  let W₀ := W.filter fun c ↦ c (Sum.inr 0) ≠ 0 ∧ c (Sum.inr 1) = 0
  let W₁ := W.filter fun c ↦ c (Sum.inr 0) = 0 ∧ c (Sum.inr 1) ≠ 0
  have hW_union : W = W₀ ∪ W₁ := by
    ext c
    simp only [W, W₀, W₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hu, hc, hwt⟩
      by_cases h0 : c (Sum.inr 0) = 0 <;> by_cases h1 : c (Sum.inr 1) = 0
      · exact False.elim (no_weight_k_dual_of_inr_zero hα hk2 hc hwt h0 h1)
      · exact Or.inr ⟨⟨hu, hc, hwt⟩, h0, h1⟩
      · exact Or.inl ⟨⟨hu, hc, hwt⟩, h0, h1⟩
      · exact False.elim (no_weight_k_dual_of_inr_ne_zero hα hk2 hM hc hwt h0 h1)
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint W₀ W₁ := by
    rw [Finset.disjoint_left]
    intro c hc0 hc1
    exact (Finset.mem_filter.mp hc0).2.1 (Finset.mem_filter.mp hc1).2.1
  rw [hW_union, Finset.card_union_of_disjoint hdisj, mul_add]
  let suppL : (ι ⊕ Fin 2 → F) → Finset ι := fun c ↦ Finset.univ.filter fun i ↦ c (Sum.inl i) ≠ 0
  have hW₀_eq : W₀.card =
      (Fintype.card F - 1) *
        (if M 0 0 = 0 then 0
          else subsetSumCount (Finset.univ.image α) (k - 1) (M 1 0 / M 0 0)) := by
    have hmaps : ∀ c ∈ W₀, suppL c ∈ (Finset.univ : Finset ι).powersetCard (k - 1) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hW, h0, h1⟩
      have hwt : hammingNorm c = k := (Finset.mem_filter.mp hW).2.2
      have hnorm := hammingNorm_sum_eq c
      change hammingNorm c = (suppL c).card + (if c (Sum.inr 0) ≠ 0 then 1 else 0) +
        (if c (Sum.inr 1) ≠ 0 then 1 else 0) at hnorm
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by simp [h0, h1] at hnorm; omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ S ∈ (Finset.univ : Finset ι).powersetCard (k - 1),
        (W₀.filter fun c ↦ suppL c = S).card =
          if M 0 0 ≠ 0 ∧ ∑ i ∈ S, α i = M 1 0 / M 0 0 then Fintype.card F - 1 else 0 := by
      intro S hS
      have hScard := (Finset.mem_powersetCard.mp hS).2
      rw [← card_weight_k_dual_inr_left hα hk2 hM hScard, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      congr 1; ext c
      simp only [W₀, W, suppL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff]
      tauto
    rw [Finset.sum_congr rfl hfib]
    by_cases hM00 : M 0 0 = 0
    · simp [hM00]
    · simp only [hM00, ne_eq, not_false_eq_true, true_and, ↓reduceIte, ← Finset.sum_filter,
        Finset.sum_const, smul_eq_mul, mul_comm _ (Fintype.card F - 1)]
      rw [subset_sum_image_card_eq hα]
  have hW₁_eq : W₁.card =
      (Fintype.card F - 1) *
        (if M 0 1 = 0 then 0
          else subsetSumCount (Finset.univ.image α) (k - 1) (M 1 1 / M 0 1)) := by
    have hmaps : ∀ c ∈ W₁, suppL c ∈ (Finset.univ : Finset ι).powersetCard (k - 1) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hW, h0, h1⟩
      have hwt : hammingNorm c = k := (Finset.mem_filter.mp hW).2.2
      have hnorm := hammingNorm_sum_eq c
      change hammingNorm c = (suppL c).card + (if c (Sum.inr 0) ≠ 0 then 1 else 0) +
        (if c (Sum.inr 1) ≠ 0 then 1 else 0) at hnorm
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by simp [h0, h1] at hnorm; omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ S ∈ (Finset.univ : Finset ι).powersetCard (k - 1),
        (W₁.filter fun c ↦ suppL c = S).card =
          if M 0 1 ≠ 0 ∧ ∑ i ∈ S, α i = M 1 1 / M 0 1 then Fintype.card F - 1 else 0 := by
      intro S hS
      have hScard := (Finset.mem_powersetCard.mp hS).2
      rw [← card_weight_k_dual_inr_right hα hk2 hM hScard, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      congr 1; ext c
      simp only [W₁, W, suppL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff]
      tauto
    rw [Finset.sum_congr rfl hfib]
    by_cases hM01 : M 0 1 = 0
    · simp [hM01]
    · simp only [hM01, ne_eq, not_false_eq_true, true_and, ↓reduceIte, ← Finset.sum_filter,
        Finset.sum_const, smul_eq_mul, mul_comm _ (Fintype.card F - 1)]
      rw [subset_sum_image_card_eq hα]
  rw [hW₀_eq, hW₁_eq]

end DualWeightKSupportAndCount

/-! ### Primal minimum distance lower bound and NMDS/MDS dichotomy -/

section PrimalMinDistAndDichotomy

private lemma polynomial_eq_zero_of_roots_finset {F ι : Type*} [Field F] {f : F[X]} {d : ℕ}
    (hf : ∀ m ≥ d, f.coeff m = 0) {Z : Finset ι} {α : ι → F} (hα : Function.Injective α)
    (hcard : d ≤ Z.card) (heval : ∀ i ∈ Z, f.eval (α i) = 0) : f = 0 := by
  classical
  by_contra hne
  have hdeg_lt : f.natDegree < d := by
    by_contra hge
    exact f.leadingCoeff_ne_zero.mpr hne (hf f.natDegree (not_lt.mp hge))
  have hsub : Z.image α ⊆ f.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact heval i hi
  have hle1 : (Z.image α).card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le f.roots
  have hle3 : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
  rw [Finset.card_image_of_injective Z hα] at hle1
  omega

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- For `2 ≤ k ≤ Fintype.card ι`, injective `α : ι → F`, and `M : Matrix (Fin 2) (Fin 2) F` with
`M.det ≠ 0`, `rothLempelCode α k M` has minimum Hamming distance at least
`Fintype.card ι + 2 - k`. -/
theorem le_hammingMinDist_rothLempelCode {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card ι) {M : Matrix (Fin 2) (Fin 2) F}
    (hM : M.det ≠ 0) :
    Fintype.card ι + 2 - k ≤ (rothLempelCode α k M : Set (ι ⊕ Fin 2 → F)).hammingMinDist := by
  have hne_bot : rothLempelCode α k M ≠ ⊥ := by
    rw [rothLempelCode_def]
    exact grlCode_ne_bot hα 1 (by omega) hk 2 M
  have hne_add : (rothLempelCode α k M).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne_bot (Submodule.toAddSubgroup_injective h)
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hne_add]
  intro c hc hc_ne
  rw [Submodule.mem_toAddSubgroup] at hc
  by_contra hlt
  rcases mem_rothLempelCode.mp hc with ⟨f, hf_deg, hf_inl, hf_inr⟩
  have hf_coeff_ge : ∀ m ≥ k, f.coeff m = 0 := fun m hm ↦
    Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hf_deg) (by exact_mod_cast hm))
  let Z : Finset ι := Finset.univ.filter fun i ↦ c (Sum.inl i) = 0
  have hZ_compl :
      (Finset.univ.filter fun i ↦ ¬ c (Sum.inl i) = 0).card + Z.card = Fintype.card ι := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i ↦ c (Sum.inl i) = 0)
    rw [Finset.card_univ] at h
    change Z.card + (Finset.univ.filter fun i ↦ ¬ c (Sum.inl i) = 0).card = Fintype.card ι at h
    omega
  have hnorm := hammingNorm_sum_eq c
  have heval_Z : ∀ i ∈ Z, f.eval (α i) = 0 := fun i hi ↦
    (hf_inl i).trans (Finset.mem_filter.mp hi).2
  have hinr0 : f.coeff (k - 2) * M 0 0 + f.coeff (k - 1) * M 1 0 = c (Sum.inr 0) := by
    simpa [Fin.sum_univ_two, show k - 2 + 1 = k - 1 by omega] using hf_inr 0
  have hinr1 : f.coeff (k - 2) * M 0 1 + f.coeff (k - 1) * M 1 1 = c (Sum.inr 1) := by
    simpa [Fin.sum_univ_two, show k - 2 + 1 = k - 1 by omega] using hf_inr 1
  have hf_zero : f = 0 := by
    by_cases h0 : c (Sum.inr 0) = 0 <;> by_cases h1 : c (Sum.inr 1) = 0
    · -- Both appended coordinates vanish: `k - 1 ≤ Z.card` and top 2 coeffs vanish via `M.det ≠ 0`.
      have hZcard : k - 1 ≤ Z.card := by simp [h0, h1] at hnorm; omega
      rw [h0] at hinr0
      rw [h1] at hinr1
      obtain ⟨hc2, hc1⟩ := solve_two_by_two_row_zero hM hinr0 hinr1
      refine polynomial_eq_zero_of_roots_finset (d := k - 2) (fun m hm ↦ ?_) hα (by omega) heval_Z
      by_cases hm2 : m = k - 2
      · subst hm2; exact hc2
      · by_cases hm1 : m = k - 1
        · subst hm1; exact hc1
        · exact hf_coeff_ge m (by omega)
    · -- `c (Sum.inr 0) = 0`, `c (Sum.inr 1) ≠ 0`: `k ≤ Z.card`.
      have hZcard : k ≤ Z.card := by simp [h0, h1] at hnorm; omega
      exact polynomial_eq_zero_of_roots_finset hf_coeff_ge hα hZcard heval_Z
    · -- `c (Sum.inr 0) ≠ 0`, `c (Sum.inr 1) = 0`: `k ≤ Z.card`.
      have hZcard : k ≤ Z.card := by simp [h0, h1] at hnorm; omega
      exact polynomial_eq_zero_of_roots_finset hf_coeff_ge hα hZcard heval_Z
    · -- Both appended coordinates nonzero: `k + 1 ≤ Z.card`.
      have hZcard : k + 1 ≤ Z.card := by simp [h0, h1] at hnorm; omega
      exact polynomial_eq_zero_of_roots_finset hf_coeff_ge hα (by omega) heval_Z
  apply hc_ne
  ext x
  cases x with
  | inl i => rw [← hf_inl i, hf_zero, Polynomial.eval_zero, Pi.zero_apply]
  | inr j => simp [← hf_inr j, hf_zero]

/-- If `((rothLempelCode α k M).euclideanDual : Set _).weightDistribution k > 0` for
`3 ≤ k ≤ Fintype.card ι` and `M.det ≠ 0`, then `rothLempelCode α k M` is NMDS (`TauCeti.IsNMDS`). -/
theorem isNMDS_rothLempelCode_of_weight_k_dual_pos [Finite F] {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk3 : 3 ≤ k) (hk : k ≤ Fintype.card ι)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    (hpos :
      0 < ((rothLempelCode α k M).euclideanDual : Set (ι ⊕ Fin 2 → F)).weightDistribution k) :
    TauCeti.IsNMDS (rothLempelCode α k M) := by
  let C := rothLempelCode α k M
  have hcard : Fintype.card (ι ⊕ Fin 2) = Fintype.card ι + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hdim : Module.finrank F C = k := finrank_rothLempelCode hα hk M
  have hbot : C ≠ ⊥ := by
    dsimp only [C]; rw [rothLempelCode_def]
    exact grlCode_ne_bot hα 1 (by omega) hk 2 M
  have htop : C ≠ ⊤ := by
    dsimp only [C]; rw [rothLempelCode_def]
    exact grlCode_ne_top hα 1 (by norm_num) hk M
  have hd_dual_ge : k ≤ (C.euclideanDual : Set (ι ⊕ Fin 2 → F)).hammingMinDist :=
    le_hammingMinDist_rothLempelCode_euclideanDual hα hk3 hk hM
  have hex : ∃ c ∈ (C.euclideanDual : Set (ι ⊕ Fin 2 → F)), hammingNorm c = k :=
    (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp (Nat.ne_of_gt hpos)
  rcases hex with ⟨c, hc, hwt⟩
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, hammingNorm_zero] at hwt; omega
  have hd_dual_le : (C.euclideanDual : Set (ι ⊕ Fin 2 → F)).hammingMinDist ≤ k :=
    hwt ▸ Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hc hc_ne
  have hd_dual : (C.euclideanDual : Set (ι ⊕ Fin 2 → F)).hammingMinDist = k :=
    le_antisymm hd_dual_le hd_dual_ge
  have hd_primal_ge : Fintype.card (ι ⊕ Fin 2) - k ≤ (C : Set (ι ⊕ Fin 2 → F)).hammingMinDist := by
    rw [hcard]; exact le_hammingMinDist_rothLempelCode hα (by omega) hk hM
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hbot
  rw [hdim] at hsing
  have hnot_mds : ¬ TauCeti.IsMDS C := by
    intro hmds
    have hmds_dual := (TauCeti.isMDS_iff_isMDS_euclideanDual hbot htop).mp hmds
    have hsum := hmds_dual.finrank_add_hammingMinDist
    rw [finrank_rothLempelCode_euclideanDual hα hk M, hd_dual, hcard] at hsum
    omega
  have hd_primal : (C : Set (ι ⊕ Fin 2 → F)).hammingMinDist = Fintype.card (ι ⊕ Fin 2) - k := by
    by_cases heq : (C : Set (ι ⊕ Fin 2 → F)).hammingMinDist = Fintype.card (ι ⊕ Fin 2) - k + 1
    · exfalso; apply hnot_mds
      rw [TauCeti.isMDS_iff_of_ne_bot hbot, hdim, heq, hcard]
      omega
    · omega
  exact (isNMDS_iff_hammingMinDist_eq (by omega) (by rw [hcard]; omega) hdim).mpr
    ⟨hd_primal, hd_dual⟩

/-- If `((rothLempelCode α k M).euclideanDual : Set _).weightDistribution k = 0` for
`3 ≤ k ≤ Fintype.card ι` and `M.det ≠ 0`, then `rothLempelCode α k M` is MDS (`TauCeti.IsMDS`). -/
theorem isMDS_rothLempelCode_of_weight_k_dual_eq_zero [Finite F] {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk3 : 3 ≤ k) (hk : k ≤ Fintype.card ι)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    (hzero :
      ((rothLempelCode α k M).euclideanDual : Set (ι ⊕ Fin 2 → F)).weightDistribution k = 0) :
    TauCeti.IsMDS (rothLempelCode α k M) := by
  let C := rothLempelCode α k M
  have hcard : Fintype.card (ι ⊕ Fin 2) = Fintype.card ι + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hbot : C ≠ ⊥ := by
    dsimp only [C]; rw [rothLempelCode_def]
    exact grlCode_ne_bot hα 1 (by omega) hk 2 M
  have htop : C ≠ ⊤ := by
    dsimp only [C]; rw [rothLempelCode_def]
    exact grlCode_ne_top hα 1 (by norm_num) hk M
  have hdual_bot : C.euclideanDual ≠ ⊥ := by
    intro hb
    have hdim := finrank_rothLempelCode_euclideanDual hα hk M
    rw [hb, finrank_bot] at hdim
    omega
  rw [TauCeti.isMDS_iff_isMDS_euclideanDual hbot htop, TauCeti.isMDS_iff_of_ne_bot hdual_bot]
  have hd_dual_ge : k ≤ (C.euclideanDual : Set (ι ⊕ Fin 2 → F)).hammingMinDist :=
    le_hammingMinDist_rothLempelCode_euclideanDual hα hk3 hk hM
  have hdual_add : C.euclideanDual.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hdual_bot (Submodule.toAddSubgroup_injective h)
  have hd_ne_k : (C.euclideanDual : Set (ι ⊕ Fin 2 → F)).hammingMinDist ≠ k := by
    intro heq
    obtain ⟨c, hc, _, hwt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := C.euclideanDual.toAddSubgroup) hdual_add
    rw [Submodule.coe_toAddSubgroup, heq] at hwt
    rw [Submodule.mem_toAddSubgroup] at hc
    have hne0 := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨c, hc, hwt⟩
    exact hne0 hzero
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hdual_bot
  rw [finrank_rothLempelCode_euclideanDual hα hk M, hcard] at hsing ⊢
  omega

end PrimalMinDistAndDichotomy

end Papers.arxiv_2506_19346
