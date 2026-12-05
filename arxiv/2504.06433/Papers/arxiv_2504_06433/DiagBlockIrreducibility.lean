module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Padé, Stephen Fenner, Daniel Grier,
   Thomas Thierauf, "Tight bounds on depth-2 QAC-circuits computing parity", arXiv:2504.06433
   (v1), https://arxiv.org/abs/2504.06433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06433.BlockHelpers
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.Variables

/-!
# Diagonal-Block Multilinear Polynomial Irreducibility over Complex Numbers

Formalizes indecomposability and irreducibility of two-, three-, and four-block multilinear
polynomials over $\mathbb{C}$ with a rank-one diagonal perturbation
(`indecomposable_two_block_diag`, `indecomposable_three_block_diag`,
`indecomposable_four_block_diag`).

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`): Section 3, Lemmas
  `\label{lem:all-contact-two-zeros}`, and
  `\label{lem:all-contact}`.

## Formalization Notes

- `\label{lem:all-contact-one-zero}` (`main.tex:657-661`,
  `arXiv:2504.06433v1`): the `r = 0` specialization branch sets `w_1 = b_1(0) = 0` when
  `v₀ ≠ 1`, annihilating the rank-one term and yielding a decomposable polynomial (witnessed in
  `PolynomialIndecomposability.lean` by `lemma_3_4_zero_specialization_counterexample`).
  Choosing `r ∈ {1, 2, 3}` via `exists_one_two_three_linear_ne_zero` with rescaled
  `α' = α * b_1(r) * d_{1, 1} / d_1(r) ≠ 0` restores the reduction to
  `indecomposable_two_block_diag`.
-/

public section

namespace Papers.arxiv_2504_06433

open Finset MvPolynomial

/-! ### 4. Multi-block multilinear irreducibility over ℂ and source erratum witness -/

section IrreducibilityResults

/-- Indecomposability and irreducibility of the two-block diagonal multilinear
polynomial over `ℂ`. -/
theorem indecomposable_two_block_diag {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (c : (Fin k → Bool) → ℂ) (d : (Fin m → Bool) → ℂ) (α : ℂ)
    (hc1 : c (fun _ ↦ true) ≠ 0) (hd1 : d (fun _ ↦ true) ≠ 0)
    (hcs : ∃ s ≠ (fun _ ↦ true), c s ≠ 0)
    (hdu : ∃ u ≠ (fun _ ↦ true), d u ≠ 0) (hα : α ≠ 0) :
    let σ := (Fin k → Bool) ⊕ (Fin m → Bool)
    let T₁ : MvPolynomial σ ℂ := ∑ s, MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s)
    let T₂ : MvPolynomial σ ℂ := ∑ u, MvPolynomial.C (d u) * MvPolynomial.X (Sum.inr u)
    let P := T₁ * T₂ - MvPolynomial.C (α * c (fun _ ↦ true) * d (fun _ ↦ true)) *
      MvPolynomial.X (Sum.inl (fun _ ↦ true)) * MvPolynomial.X (Sum.inr (fun _ ↦ true))
    IsIndecomposablePoly P ∧ Irreducible P := by
  intro σ T₁ T₂ P
  classical
  let ones_k : Fin k → Bool := fun _ ↦ true
  let ones_m : Fin m → Bool := fun _ ↦ true
  obtain ⟨s₀, hs₀_ne, hcs₀⟩ := hcs
  obtain ⟨u₀, hu₀_ne, hdu₀⟩ := hdu
  obtain ⟨t₁, ht₁_mem⟩ :=
    Infinite.exists_notMem_finset ({0, α * c ones_k, c ones_k} : Finset ℂ)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht₁_mem
  obtain ⟨ht₁_0, ht₁_αc, ht₁_c⟩ := ht₁_mem
  let A : ℂ := (t₁ - c ones_k) / c s₀
  let t₂ : ℂ := α * c ones_k * d ones_m / t₁
  let B : ℂ := (t₂ - d ones_m) / d u₀
  have ht₂_0 : t₂ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hα hc1) hd1) ht₁_0
  have ht₂_αd : t₂ ≠ α * d ones_m := by
    intro h
    apply ht₁_c
    have hmul : α * c ones_k * d ones_m = α * d ones_m * t₁ := (div_eq_iff ht₁_0).mp h
    have hαd : α * d ones_m ≠ 0 := mul_ne_zero hα hd1
    exact mul_left_cancel₀ hαd (by linear_combination -hmul)
  let a : σ → ℂ := Sum.elim
    (fun s ↦ if s = s₀ then A else if s = ones_k then 1 else 0)
    (fun u ↦ if u = u₀ then B else if u = ones_m then 1 else 0)
  have heval_T₁ : MvPolynomial.eval a T₁ = t₁ := by
    simp only [T₁, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, a,
      Sum.elim_inl]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hs₀_ne.symm, Finset.mem_univ ones_k⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase s₀).erase ones_k,
        c x * (if x = s₀ then A else if x = ones_k then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        simp [hx.1, hx.2.1]
    rw [hrest, add_zero, ite_eq_left rfl, ite_eq_right hs₀_ne.symm,
      ite_eq_left rfl, mul_one, mul_div_cancel₀ _ hcs₀]
    ring
  have heval_T₂ : MvPolynomial.eval a T₂ = t₂ := by
    simp only [T₂, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, a,
      Sum.elim_inr]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu₀_ne.symm, Finset.mem_univ ones_m⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase u₀).erase ones_m,
        d x * (if x = u₀ then B else if x = ones_m then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        simp [hx.1, hx.2.1]
    rw [hrest, add_zero, ite_eq_left rfl, ite_eq_right hu₀_ne.symm,
      ite_eq_left rfl, mul_one, mul_div_cancel₀ _ hdu₀]
    ring
  have ha_ones_k : a (Sum.inl ones_k) = 1 := by
    dsimp [a]; rw [ite_eq_right hs₀_ne.symm, ite_eq_left rfl]
  have ha_ones_m : a (Sum.inr ones_m) = 1 := by
    dsimp [a]; rw [ite_eq_right hu₀_ne.symm, ite_eq_left rfl]
  have ha_zero_k : s₀ ≠ (fun _ ↦ false) → a (Sum.inl (fun _ ↦ false)) = 0 := fun h ↦ by
    dsimp [a]; rw [ite_eq_right h.symm, ite_eq_right (fun_false_ne_fun_true hk)]
  have ha_zero_m : u₀ ≠ (fun _ ↦ false) → a (Sum.inr (fun _ ↦ false)) = 0 := fun h ↦ by
    dsimp [a]; rw [ite_eq_right h.symm, ite_eq_right (fun_false_ne_fun_true hm)]
  have heval_P : MvPolynomial.eval a P = 0 := by
    simp only [P, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, heval_T₁, heval_T₂]
    change t₁ * t₂ - α * c ones_k * d ones_m * a (Sum.inl ones_k) * a (Sum.inr ones_m) = 0
    rw [ha_ones_k, ha_ones_m, mul_one, mul_one]
    dsimp [t₂]
    rw [mul_div_cancel₀ _ ht₁_0, sub_self]
  have vars_sub_le : ∀ x y : MvPolynomial σ ℂ, (x - y).vars ⊆ x.vars ∪ y.vars := fun x y ↦ by
    rw [sub_eq_add_neg, neg_eq_neg_one_mul]
    exact (MvPolynomial.vars_add_subset x _).trans
      (Finset.union_subset_union_right fun v hv ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h | h
        · rw [← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, MvPolynomial.vars_C] at h
          exact False.elim (Finset.notMem_empty v h)
        · exact h)
  have hjust : IsJustifyingAssignment P a := by
    rw [isJustifyingAssignment_iff_mem_vars]
    intro v hv
    have hT₁_spec := specializeCompl_linear_sum Sum.inl Sum.inl_injective c a v
    have hT₂_spec := specializeCompl_linear_sum Sum.inr Sum.inr_injective d a v
    have hT₁_eval : ∑ i, c i * a (Sum.inl i) = t₁ := by
      simpa [T₁] using heval_T₁
    have hT₂_eval : ∑ i, d i * a (Sum.inr i) = t₂ := by
      simpa [T₂] using heval_T₂
    rcases v with s | u
    · have h2 : MvPolynomial.specializeCompl {Sum.inl s} a T₂ = MvPolynomial.C t₂ := by
        rw [hT₂_spec.2 (fun _ ↦ Sum.inl_ne_inr), hT₂_eval]
      obtain ⟨K, h1⟩ : ∃ K : ℂ, MvPolynomial.specializeCompl {Sum.inl s} a T₁ =
          MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s) + MvPolynomial.C K :=
        ⟨_, hT₁_spec.1 s rfl⟩
      by_cases hs1 : s = ones_k
      · subst hs1
        have hspec : MvPolynomial.specializeCompl {Sum.inl ones_k} a P =
            MvPolynomial.C ((t₂ - α * d ones_m) * c ones_k) * MvPolynomial.X (Sum.inl ones_k) +
              MvPolynomial.C (K * t₂) := by
          simp only [P, map_sub, map_mul, MvPolynomial.specializeCompl_C]
          rw [MvPolynomial.specializeCompl_X_of_mem a (Set.mem_singleton _),
            MvPolynomial.specializeCompl_X_of_notMem a (by simp), ha_ones_m, h1, h2]
          dsimp [ones_k, ones_m]
          ring
        rw [hspec]
        exact not_isConstPoly_C_mul_X_add_C (mul_ne_zero (sub_ne_zero.mpr ht₂_αd) hc1) _
      · have hcs_ne : c s ≠ 0 := by
          intro hcs0
          have hsub1 : T₁.vars ⊆ (Finset.univ.erase s).image Sum.inl := by
            have hT₁' : T₁ = ∑ s' ∈ Finset.univ.erase s,
                MvPolynomial.C (c s') * MvPolynomial.X (Sum.inl s') := by
              dsimp [T₁]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), hcs0, map_zero,
                zero_mul, zero_add]
            rw [hT₁']
            exact vars_sum_image_subset (Finset.univ.erase s) Sum.inl
              (fun s' ↦ MvPolynomial.C (c s') * MvPolynomial.X (Sum.inl s'))
              fun s' _ ↦ vars_C_mul_X_le _ _
          have hnot1 : Sum.inl s ∉ T₁.vars := fun h ↦ by
            obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp (hsub1 h)
            exact (Finset.mem_erase.mp hs').1 (Sum.inl.inj heq)
          have hnot2 : Sum.inl s ∉ T₂.vars := fun h ↦ by
            obtain ⟨u', _, heq⟩ := Finset.mem_image.mp
              ((vars_sum_image_subset Finset.univ Sum.inr
                (fun u' ↦ MvPolynomial.C (d u') * MvPolynomial.X (Sum.inr u'))
                fun u' _ ↦ vars_C_mul_X_le _ _) h)
            exact Sum.inr_ne_inl heq
          have hnot3 : Sum.inl s ∉ (MvPolynomial.C (α * c ones_k * d ones_m) *
              MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m)).vars := by
            intro h
            have hsub3 : (MvPolynomial.C (α * c ones_k * d ones_m) *
                MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m)).vars ⊆
                {Sum.inl ones_k, Sum.inr ones_m} :=
              vars_C_mul_X_mul_X_le _ _ _
            rcases Finset.mem_insert.mp (hsub3 h) with heq | heq
            · exact hs1 (Sum.inl.inj heq)
            · exact Sum.inl_ne_inr (Finset.mem_singleton.mp heq)
          have hPsub : P.vars ⊆ (T₁.vars ∪ T₂.vars) ∪ (MvPolynomial.C (α * c ones_k * d ones_m) *
              MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m)).vars :=
            (vars_sub_le _ _).trans
              (Finset.union_subset_union_left (MvPolynomial.vars_mul _ _))
          rcases Finset.mem_union.mp (hPsub hv) with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1' | h2'
            · exact hnot1 h1'
            · exact hnot2 h2'
          · exact hnot3 h3
        have hspec : MvPolynomial.specializeCompl {Sum.inl s} a P =
            MvPolynomial.C (c s * t₂) * MvPolynomial.X (Sum.inl s) +
              MvPolynomial.C (K * t₂ - α * c ones_k * d ones_m) := by
          have hne_inl : (Sum.inl (fun _ : Fin k ↦ true) : σ) ≠ Sum.inl s :=
            fun h ↦ hs1 (Sum.inl.inj h).symm
          simp only [P, map_sub, map_mul, MvPolynomial.specializeCompl_C]
          rw [MvPolynomial.specializeCompl_X_of_notMem a (by simp [hne_inl]),
            MvPolynomial.specializeCompl_X_of_notMem a (by simp),
            ha_ones_k, ha_ones_m, map_one, h1, h2]
          dsimp [ones_k, ones_m]
          ring
        rw [hspec]
        exact not_isConstPoly_C_mul_X_add_C (mul_ne_zero hcs_ne ht₂_0) _
    · have h1 : MvPolynomial.specializeCompl {Sum.inr u} a T₁ = MvPolynomial.C t₁ := by
        rw [hT₁_spec.2 (fun _ ↦ Sum.inr_ne_inl), hT₁_eval]
      obtain ⟨K, h2⟩ : ∃ K : ℂ, MvPolynomial.specializeCompl {Sum.inr u} a T₂ =
          MvPolynomial.C (d u) * MvPolynomial.X (Sum.inr u) + MvPolynomial.C K :=
        ⟨_, hT₂_spec.1 u rfl⟩
      by_cases hu1 : u = ones_m
      · subst hu1
        have hspec : MvPolynomial.specializeCompl {Sum.inr ones_m} a P =
            MvPolynomial.C ((t₁ - α * c ones_k) * d ones_m) * MvPolynomial.X (Sum.inr ones_m) +
              MvPolynomial.C (t₁ * K) := by
          simp only [P, map_sub, map_mul, MvPolynomial.specializeCompl_C]
          rw [MvPolynomial.specializeCompl_X_of_notMem a (by simp),
            MvPolynomial.specializeCompl_X_of_mem a (Set.mem_singleton _),
            ha_ones_k, h1, h2]
          dsimp [ones_k, ones_m]
          ring
        rw [hspec]
        exact not_isConstPoly_C_mul_X_add_C (mul_ne_zero (sub_ne_zero.mpr ht₁_αc) hd1) _
      · have hdu_ne : d u ≠ 0 := by
          intro hdu0
          have hsub2 : T₂.vars ⊆ (Finset.univ.erase u).image Sum.inr := by
            have hT₂' : T₂ = ∑ u' ∈ Finset.univ.erase u,
                MvPolynomial.C (d u') * MvPolynomial.X (Sum.inr u') := by
              dsimp [T₂]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdu0, map_zero,
                zero_mul, zero_add]
            rw [hT₂']
            exact vars_sum_image_subset (Finset.univ.erase u) Sum.inr
              (fun u' ↦ MvPolynomial.C (d u') * MvPolynomial.X (Sum.inr u'))
              fun u' _ ↦ vars_C_mul_X_le _ _
          have hnot1 : Sum.inr u ∉ T₁.vars := fun h ↦ by
            obtain ⟨s', _, heq⟩ := Finset.mem_image.mp
              ((vars_sum_image_subset Finset.univ Sum.inl
                (fun s' ↦ MvPolynomial.C (c s') * MvPolynomial.X (Sum.inl s'))
                fun s' _ ↦ vars_C_mul_X_le _ _) h)
            exact Sum.inl_ne_inr heq
          have hnot2 : Sum.inr u ∉ T₂.vars := fun h ↦ by
            obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp (hsub2 h)
            exact (Finset.mem_erase.mp hu').1 (Sum.inr.inj heq)
          have hnot3 : Sum.inr u ∉ (MvPolynomial.C (α * c ones_k * d ones_m) *
              MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m)).vars := by
            intro h
            have hsub3 : (MvPolynomial.C (α * c ones_k * d ones_m) *
                MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m)).vars ⊆
                {Sum.inl ones_k, Sum.inr ones_m} :=
              vars_C_mul_X_mul_X_le _ _ _
            rcases Finset.mem_insert.mp (hsub3 h) with heq | heq
            · exact Sum.inr_ne_inl heq
            · exact hu1 (Sum.inr.inj (Finset.mem_singleton.mp heq))
          have hPsub : P.vars ⊆ (T₁.vars ∪ T₂.vars) ∪ (MvPolynomial.C (α * c ones_k * d ones_m) *
              MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m)).vars :=
            (vars_sub_le _ _).trans
              (Finset.union_subset_union_left (MvPolynomial.vars_mul _ _))
          rcases Finset.mem_union.mp (hPsub hv) with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1' | h2'
            · exact hnot1 h1'
            · exact hnot2 h2'
          · exact hnot3 h3
        have hspec : MvPolynomial.specializeCompl {Sum.inr u} a P =
            MvPolynomial.C (t₁ * d u) * MvPolynomial.X (Sum.inr u) +
              MvPolynomial.C (t₁ * K - α * c ones_k * d ones_m) := by
          have hne_inr : (Sum.inr (fun _ : Fin m ↦ true) : σ) ≠ Sum.inr u :=
            fun h ↦ hu1 (Sum.inr.inj h).symm
          simp only [P, map_sub, map_mul, MvPolynomial.specializeCompl_C]
          rw [MvPolynomial.specializeCompl_X_of_notMem a (by simp),
            MvPolynomial.specializeCompl_X_of_notMem a (by simp [hne_inr]),
            ha_ones_k, ha_ones_m, map_one, h1, h2]
          dsimp [ones_k, ones_m]
          ring
        rw [hspec]
        exact not_isConstPoly_C_mul_X_add_C (mul_ne_zero ht₁_0 hdu_ne) _
  have hindec : IsIndecomposablePoly P :=
    indecomposable_of_justifying_eval_eq_zero P a hjust heval_P
  refine ⟨hindec, ?_⟩
  have hdisj12 : Disjoint T₁.vars T₂.vars := by
    refine Finset.disjoint_of_subset_left
      (vars_sum_image_subset Finset.univ Sum.inl
        (fun s ↦ MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s))
        fun s _ ↦ vars_C_mul_X_le _ _)
      (Finset.disjoint_of_subset_right
        (vars_sum_image_subset Finset.univ Sum.inr
          (fun u ↦ MvPolynomial.C (d u) * MvPolynomial.X (Sum.inr u))
          fun u _ ↦ vars_C_mul_X_le _ _) ?_)
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
    exact Sum.inr_ne_inl heq
  have hmulti : IsMultilinearPoly P := by
    refine isMultilinearPoly_sub
      (isMultilinearPoly_mul_of_disjoint_vars
        (isMultilinearPoly_sum _ _ fun s _ ↦ isMultilinearPoly_C_mul_X _ _)
        (isMultilinearPoly_sum _ _ fun u _ ↦ isMultilinearPoly_C_mul_X _ _) hdisj12)
      (isMultilinearPoly_C_mul_X_mul_X _ Sum.inl_ne_inr)
  have hnotconst : ¬ IsConstPoly P := by
    intro hconst
    obtain ⟨r, hr⟩ := isConstPoly_iff_exists_C.mp hconst
    let m₀ : σ →₀ ℕ := Finsupp.single (Sum.inl s₀) 1 + Finsupp.single (Sum.inr ones_m) 1
    have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by
      have h1 := DFunLike.congr_fun h0 (Sum.inl s₀)
      simp [m₀] at h1
    have hcoeff_P : P.coeff m₀ = c s₀ * d ones_m := by
      have hT₁T₂ : T₁ * T₂ = ∑ s, ∑ u, MvPolynomial.C (c s * d u) *
          MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr u) := by
        dsimp [T₁, T₂]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_mul]
        ring
      have hsub_term : (MvPolynomial.C ((α * c fun _ ↦ true) * d fun _ ↦ true) *
          MvPolynomial.X (Sum.inl fun _ ↦ true) * MvPolynomial.X (Sum.inr fun _ ↦ true)).coeff m₀ =
          0 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
          ite_eq_right]
        intro heq
        have h1 := congrArg (fun f : σ →₀ ℕ ↦ f (Sum.inl s₀)) heq
        dsimp [m₀] at h1
        have hne1 : (Sum.inl s₀ : σ) ≠ Sum.inl fun _ ↦ true :=
          fun h ↦ hs₀_ne (Sum.inl.inj h)
        have hne2 : (Sum.inl s₀ : σ) ≠ Sum.inr fun _ ↦ true :=
          Sum.inl_ne_inr
        rw [Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2,
          Finsupp.single_eq_same, zero_add, add_zero] at h1
        exact zero_ne_one h1
      dsimp [P]
      rw [hT₁T₂, coeff_bilinear_sum, hsub_term, sub_zero]
    have hcoeff := congrArg (fun p : MvPolynomial σ ℂ ↦ p.coeff m₀) hr
    rw [hcoeff_P, MvPolynomial.coeff_C, ite_eq_right hm₀_ne.symm] at hcoeff
    exact mul_ne_zero hcs₀ hd1 hcoeff
  exact hmulti.irreducible_of_indecomposable hnotconst hindec

private lemma three_block_homog_and_multi {k m n : ℕ}
    (c : (Fin k → Bool) → ℂ) (d : (Fin m → Bool) → (Fin n → Bool) → ℂ) (γ : ℂ) :
    let σ : Type := (Fin k → Bool) ⊕ (Fin m → Bool) ⊕ (Fin n → Bool)
    let blk : σ → Fin 3 := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
    let T₁ : MvPolynomial σ ℂ := ∑ s, MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s)
    let T₂ : MvPolynomial σ ℂ := ∑ u, ∑ v, MvPolynomial.C (d u v) *
      MvPolynomial.X (Sum.inr (Sum.inl u)) * MvPolynomial.X (Sum.inr (Sum.inr v))
    let P : MvPolynomial σ ℂ := T₁ * T₂ - MvPolynomial.C γ *
      MvPolynomial.X (Sum.inl (fun _ ↦ true)) *
      MvPolynomial.X (Sum.inr (Sum.inl (fun _ ↦ true))) *
      MvPolynomial.X (Sum.inr (Sum.inr (fun _ ↦ true)))
    (∀ i : Fin 3, P.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) 1) ∧
      IsMultilinearPoly P := by
  intro σ blk T₁ T₂ P
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hT₁ : T₁.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 0 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun s _ ↦ by
        have hw := (MvPolynomial.isWeightedHomogeneous_C
          (fun v ↦ if blk v = i then 1 else 0) (c s)).mul
          (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl s))
        fin_cases i <;> simpa [blk] using hw
    have hT₂ : T₂.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 1 ∨ i = 2 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun u _ ↦
        isWeightedHomogeneous_sum _ _ _ _ fun v _ ↦ by
          have hw := ((MvPolynomial.isWeightedHomogeneous_C
            (fun v ↦ if blk v = i then 1 else 0) (d u v)).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inl u)))).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inr v)))
          fin_cases i <;> simpa [blk] using hw
    have hsub : (MvPolynomial.C γ * MvPolynomial.X (Sum.inl (fun _ ↦ true)) *
        MvPolynomial.X (Sum.inr (Sum.inl (fun _ ↦ true))) *
        MvPolynomial.X (Sum.inr (Sum.inr (fun _ ↦ true))) :
        MvPolynomial σ ℂ).IsWeightedHomogeneous
          (fun v ↦ if blk v = i then 1 else 0) 1 := by
      have hw := (((MvPolynomial.isWeightedHomogeneous_C
        (fun v ↦ if blk v = i then 1 else 0) γ).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl (fun _ : Fin k ↦ true)))).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _
          (Sum.inr (Sum.inl (fun _ : Fin m ↦ true))))).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _
          (Sum.inr (Sum.inr (fun _ : Fin n ↦ true))))
      fin_cases i <;> simpa [blk] using hw
    have hmul := hT₁.mul hT₂
    have hsum1 : (if i = 0 then 1 else 0) + (if i = 1 ∨ i = 2 then 1 else 0) = 1 := by
      fin_cases i <;> rfl
    exact (hsum1 ▸ hmul).sub hsub
  · have hdisj12 : Disjoint T₁.vars T₂.vars := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx1)
      have hsub1 := Finset.mem_singleton.mp (vars_C_mul_X_le (c s) (Sum.inl s : σ) hxs)
      obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx2)
      obtain ⟨v, _, hxv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hxu)
      have hsub2 := vars_C_mul_X_mul_X_le (d u v)
        (Sum.inr (Sum.inl u) : σ) (Sum.inr (Sum.inr v)) hxv
      rcases Finset.mem_insert.mp hsub2 with h | h
      · exact Sum.inl_ne_inr (hsub1.symm.trans h)
      · exact Sum.inl_ne_inr (hsub1.symm.trans (Finset.mem_singleton.mp h))
    have hsub_multi : IsMultilinearPoly ((MvPolynomial.C γ *
        MvPolynomial.X (Sum.inl (fun _ : Fin k ↦ true)) *
        MvPolynomial.X (Sum.inr (Sum.inl (fun _ : Fin m ↦ true))) *
        MvPolynomial.X (Sum.inr (Sum.inr (fun _ : Fin n ↦ true)))) :
        MvPolynomial σ ℂ) :=
      isMultilinearPoly_mul_of_disjoint_vars
        (isMultilinearPoly_C_mul_X_mul_X γ (by simp)) (isMultilinearPoly_X _)
        (Finset.disjoint_of_subset_left (vars_C_mul_X_mul_X_le γ _ _)
          (Finset.disjoint_of_subset_right MvPolynomial.vars_X.le
            (Finset.disjoint_singleton_right.mpr
              (by rw [Finset.mem_insert, Finset.mem_singleton]
                  rintro (h | h)
                  · exact Sum.inr_ne_inl h
                  · exact Sum.inr_ne_inl (Sum.inr.inj h)))))
    exact isMultilinearPoly_sub
      (isMultilinearPoly_mul_of_disjoint_vars
        (isMultilinearPoly_sum _ _ fun s _ ↦ isMultilinearPoly_C_mul_X _ _)
        (isMultilinearPoly_sum _ _ fun u _ ↦
          isMultilinearPoly_sum _ _ fun v _ ↦
            isMultilinearPoly_C_mul_X_mul_X _ (fun h ↦ Sum.inl_ne_inr (Sum.inr.inj h)))
        hdisj12)
      hsub_multi

/-- Indecomposability and irreducibility of the three-block diagonal multilinear
polynomial over `ℂ`. -/
theorem indecomposable_three_block_diag {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : (Fin k → Bool) → ℂ) (d : (Fin m → Bool) → (Fin n → Bool) → ℂ) (α : ℂ)
    (hc1 : c (fun _ ↦ true) ≠ 0)
    (hd1 : d (fun _ ↦ true) (fun _ ↦ true) ≠ 0)
    (hcs : ∃ s ≠ (fun _ ↦ true), c s ≠ 0)
    (hdu : ∃ u ≠ (fun _ ↦ true), ∃ v, d u v ≠ 0)
    (hdv : ∃ u, ∃ v ≠ (fun _ ↦ true), d u v ≠ 0) (hα : α ≠ 0) :
    let σ := (Fin k → Bool) ⊕ (Fin m → Bool) ⊕ (Fin n → Bool)
    let T₁ : MvPolynomial σ ℂ := ∑ s, MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s)
    let T₂ : MvPolynomial σ ℂ := ∑ u, ∑ v, MvPolynomial.C (d u v) *
      MvPolynomial.X (Sum.inr (Sum.inl u)) * MvPolynomial.X (Sum.inr (Sum.inr v))
    let P := T₁ * T₂ - MvPolynomial.C (α * c (fun _ ↦ true) * d (fun _ ↦ true) (fun _ ↦ true)) *
      MvPolynomial.X (Sum.inl (fun _ ↦ true)) *
      MvPolynomial.X (Sum.inr (Sum.inl (fun _ ↦ true))) *
      MvPolynomial.X (Sum.inr (Sum.inr (fun _ ↦ true)))
    IsIndecomposablePoly P ∧ Irreducible P := by
  intro σ T₁ T₂ P
  let ones_k : Fin k → Bool := fun _ ↦ true
  let ones_m : Fin m → Bool := fun _ ↦ true
  let ones_n : Fin n → Bool := fun _ ↦ true
  let blk : σ → Fin 3 := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
  obtain ⟨hP_homog, hP_multi⟩ :=
    three_block_homog_and_multi c d (α * c ones_k * d ones_m ones_n)
  obtain ⟨u₀, hu₀_ne, v₀, hdu₀v₀⟩ := hdu
  obtain ⟨r₀, hr₀_mem, hd'1, hd'u₀⟩ :=
    exists_one_two_three_linear_ne_zero (a₀ := d ones_m v₀) (b₁ := d u₀ ones_n) hd1 (Or.inl hdu₀v₀)
  have hr₀_ne : r₀ ≠ 0 ∧ r₀ ≠ -1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀_mem
    rcases hr₀_mem with rfl | rfl | rfl <;> constructor <;> norm_num
  let b₀ : (Fin n → Bool) → ℂ := fun v ↦ (if v = v₀ then 1 else 0) + (if v = ones_n then r₀ else 0)
  have hb₀_1 : b₀ ones_n ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀_mem
    rcases hr₀_mem with rfl | rfl | rfl <;> dsimp [b₀] <;> split_ifs <;> simp_all <;> norm_num
  let d' : (Fin m → Bool) → ℂ := fun u ↦ d u v₀ + r₀ * d u ones_n
  let α' : ℂ := α * b₀ ones_n * d ones_m ones_n / d' ones_m
  have hα' : α' ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hα hb₀_1) hd1) hd'1
  let σ₀ := (Fin k → Bool) ⊕ (Fin m → Bool)
  let blk₀ : σ₀ → Fin 3 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let φ₀ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ₀ ℂ := MvPolynomial.aeval
    (Sum.elim (fun s ↦ MvPolynomial.X (Sum.inl s))
      (Sum.elim (fun u ↦ MvPolynomial.X (Sum.inr u)) (fun v ↦ MvPolynomial.C (b₀ v))))
  have hφ₀_sum : ∀ u : Fin m → Bool, (∑ v : Fin n → Bool, d u v * b₀ v) = d' u := by
    intro u
    simp only [b₀, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, d', mul_comm (d u ones_n) r₀]
  have hφ₀P : φ₀ P =
      (∑ s, MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s)) *
        (∑ u, MvPolynomial.C (d' u) * MvPolynomial.X (Sum.inr u)) -
        MvPolynomial.C (α' * c ones_k * d' ones_m) *
          MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m) := by
    have hT₁' : φ₀ T₁ = ∑ s, MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s) := by
      simp [T₁, φ₀]
    have hT₂' : φ₀ T₂ = ∑ u, MvPolynomial.C (d' u) * MvPolynomial.X (Sum.inr u) := by
      simp only [T₂, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl, φ₀]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hterm : ∀ v, (MvPolynomial.C (d u v) : MvPolynomial σ₀ ℂ) * MvPolynomial.X (Sum.inr u) *
          MvPolynomial.C (b₀ v) = MvPolynomial.C (d u v * b₀ v) * MvPolynomial.X (Sum.inr u) := by
        intro v; rw [map_mul]; ring
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, hφ₀_sum u]
    have hsub' : φ₀ (MvPolynomial.C (α * c ones_k * d ones_m ones_n) *
        MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr (Sum.inl ones_m)) *
        MvPolynomial.X (Sum.inr (Sum.inr ones_n))) =
        MvPolynomial.C (α' * c ones_k * d' ones_m) *
          MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m) := by
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, φ₀]
      have hcoef : α * c ones_k * d ones_m ones_n * b₀ ones_n = α' * c ones_k * d' ones_m := by
        calc
          α * c ones_k * d ones_m ones_n * b₀ ones_n =
              (α * b₀ ones_n * d ones_m ones_n / d' ones_m) * d' ones_m * c ones_k := by
            rw [div_mul_cancel₀ _ hd'1]; ring
          _ = α' * c ones_k * d' ones_m := by dsimp [α']; exact mul_right_comm _ _ _
      have hC : (MvPolynomial.C α : MvPolynomial σ₀ ℂ) * MvPolynomial.C (c ones_k) *
          MvPolynomial.C (d ones_m ones_n) * MvPolynomial.C (b₀ ones_n) =
          MvPolynomial.C (α' * c ones_k * d' ones_m) := by
        simp only [← map_mul, hcoef]
      calc
        MvPolynomial.C α * MvPolynomial.C (c ones_k) * MvPolynomial.C (d ones_m ones_n) *
            MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m) *
            MvPolynomial.C (b₀ ones_n) =
          (MvPolynomial.C α * MvPolynomial.C (c ones_k) *
            MvPolynomial.C (d ones_m ones_n) * MvPolynomial.C (b₀ ones_n)) *
            MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m) := by ring
        _ = MvPolynomial.C (α' * c ones_k * d' ones_m) *
            MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m) := by rw [hC]
        _ = MvPolynomial.C α' * MvPolynomial.C (c ones_k) * MvPolynomial.C (d' ones_m) *
            MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_m) := by
          simp only [map_mul]
    rw [map_sub, map_mul, hT₁', hT₂', hsub']
  obtain ⟨hP₀_indec, hP₀_irr⟩ :=
    indecomposable_two_block_diag hk hm c d' α' hc1 hd'1 hcs ⟨u₀, hu₀_ne, hd'u₀⟩ hα'
  have hP₀0 : φ₀ P ≠ 0 := hφ₀P ▸ hP₀_irr.ne_zero
  obtain ⟨u₁, v₁, hv₁_ne, hdu₁v₁⟩ := hdv
  obtain ⟨r₁, hr₁_mem, hc'1, hc'v₁⟩ :=
    exists_one_two_three_linear_ne_zero (a₀ := d u₁ ones_n) (b₁ := d ones_m v₁) hd1 (Or.inl hdu₁v₁)
  let b₁ : (Fin m → Bool) → ℂ := fun u ↦ (if u = u₁ then 1 else 0) + (if u = ones_m then r₁ else 0)
  have hb₁_1 : b₁ ones_m ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁_mem
    rcases hr₁_mem with rfl | rfl | rfl <;> dsimp [b₁] <;> split_ifs <;> simp_all <;> norm_num
  let d'' : (Fin n → Bool) → ℂ := fun v ↦ d u₁ v + r₁ * d ones_m v
  let α'' : ℂ := α * b₁ ones_m * d ones_m ones_n / d'' ones_n
  have hα'' : α'' ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hα hb₁_1) hd1) hc'1
  let σ₁ := (Fin k → Bool) ⊕ (Fin n → Bool)
  let blk₁ : σ₁ → Fin 3 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 2)
  let φ₁ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ₁ ℂ := MvPolynomial.aeval
    (Sum.elim (fun s ↦ MvPolynomial.X (Sum.inl s))
      (Sum.elim (fun u ↦ MvPolynomial.C (b₁ u)) (fun v ↦ MvPolynomial.X (Sum.inr v))))
  have hφ₁_sum : ∀ v : Fin n → Bool, (∑ u : Fin m → Bool, d u v * b₁ u) = d'' v := by
    intro v
    simp only [b₁, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, d'', mul_comm (d ones_m v) r₁]
  have hφ₁P : φ₁ P =
      (∑ s, MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s)) *
        (∑ v, MvPolynomial.C (d'' v) * MvPolynomial.X (Sum.inr v)) -
        MvPolynomial.C (α'' * c ones_k * d'' ones_n) *
          MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_n) := by
    have hT₁' : φ₁ T₁ = ∑ s, MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s) := by
      simp [T₁, φ₁]
    have hT₂' : φ₁ T₂ = ∑ v, MvPolynomial.C (d'' v) * MvPolynomial.X (Sum.inr v) := by
      simp only [T₂, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl, φ₁]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hterm : ∀ u, (MvPolynomial.C (d u v) : MvPolynomial σ₁ ℂ) * MvPolynomial.C (b₁ u) *
          MvPolynomial.X (Sum.inr v) = MvPolynomial.C (d u v * b₁ u) * MvPolynomial.X (Sum.inr v) :=
        fun u ↦ by rw [map_mul]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, hφ₁_sum v]
    have hsub' : φ₁ (MvPolynomial.C (α * c ones_k * d ones_m ones_n) *
        MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr (Sum.inl ones_m)) *
        MvPolynomial.X (Sum.inr (Sum.inr ones_n))) =
        MvPolynomial.C (α'' * c ones_k * d'' ones_n) *
          MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_n) := by
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, φ₁]
      have hcoef : α * c ones_k * d ones_m ones_n * b₁ ones_m = α'' * c ones_k * d'' ones_n := by
        calc
          α * c ones_k * d ones_m ones_n * b₁ ones_m =
              (α * b₁ ones_m * d ones_m ones_n / d'' ones_n) * d'' ones_n * c ones_k := by
            rw [div_mul_cancel₀ _ hc'1]; ring
          _ = α'' * c ones_k * d'' ones_n := by dsimp [α'']; exact mul_right_comm _ _ _
      have hC : (MvPolynomial.C α : MvPolynomial σ₁ ℂ) * MvPolynomial.C (c ones_k) *
          MvPolynomial.C (d ones_m ones_n) * MvPolynomial.C (b₁ ones_m) =
          MvPolynomial.C (α'' * c ones_k * d'' ones_n) := by
        simp only [← map_mul, hcoef]
      calc
        MvPolynomial.C α * MvPolynomial.C (c ones_k) * MvPolynomial.C (d ones_m ones_n) *
            MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.C (b₁ ones_m) *
            MvPolynomial.X (Sum.inr ones_n) =
          (MvPolynomial.C α * MvPolynomial.C (c ones_k) * MvPolynomial.C (d ones_m ones_n) *
            MvPolynomial.C (b₁ ones_m)) * MvPolynomial.X (Sum.inl ones_k) *
            MvPolynomial.X (Sum.inr ones_n) := by ring
        _ = MvPolynomial.C (α'' * c ones_k * d'' ones_n) * MvPolynomial.X (Sum.inl ones_k) *
            MvPolynomial.X (Sum.inr ones_n) := by rw [hC]
        _ = MvPolynomial.C α'' * MvPolynomial.C (c ones_k) * MvPolynomial.C (d'' ones_n) *
            MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr ones_n) := by
          simp only [map_mul]
    rw [map_sub, map_mul, hT₁', hT₂', hsub']
  obtain ⟨hP₁_indec, hP₁_irr⟩ :=
    indecomposable_two_block_diag hk hn c d'' α'' hc1 hc'1 hcs ⟨v₁, hv₁_ne, hc'v₁⟩ hα''
  have hP₁0 : φ₁ P ≠ 0 := hφ₁P ▸ hP₁_irr.ne_zero
  have hindec : IsIndecomposablePoly P := by
    have hx_homog : ∀ {τ : Type} (w : τ → ℕ) (x : τ) (d : ℕ), w x = d →
        (MvPolynomial.X x : MvPolynomial τ ℂ).IsWeightedHomogeneous w d := fun w x d hd ↦ by
      simpa [hd] using MvPolynomial.isWeightedHomogeneous_X ℂ w x
    refine isIndecomposablePoly_of_two_block_specializations blk blk₀ blk₁
      2 1 0 (by decide) (by decide) (by decide)
      (fun v' ↦ by rcases v' with _ | _ <;> simp [σ₀, blk₀])
      (fun v' ↦ by rcases v' with _ | _ <;> simp [σ₁, blk₁])
      P hP_homog (φ₀ P) φ₀ rfl hP₀0 (hφ₀P ▸ hP₀_indec) (fun v i hi ↦ ?_)
      (φ₁ P) φ₁ rfl hP₁0 (hφ₁P ▸ hP₁_indec) (fun v i hi ↦ ?_)
    · rcases v with s | u | v
      · simp only [φ₀, MvPolynomial.aeval_X, Sum.elim_inl]
        exact hx_homog _ _ _ rfl
      · simp only [φ₀, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl]
        exact hx_homog _ _ _ rfl
      · have h0 : (if blk (Sum.inr (Sum.inr v) : σ) = i then 1 else 0) = 0 :=
          ite_eq_right (fun h ↦ hi (by simpa [blk] using h.symm))
        simpa [φ₀, h0] using
          MvPolynomial.isWeightedHomogeneous_C (fun v' ↦ if blk₀ v' = i then 1 else 0) (b₀ v)
    · rcases v with s | u | v
      · simp only [φ₁, MvPolynomial.aeval_X, Sum.elim_inl]
        exact hx_homog _ _ _ rfl
      · have h0 : (if blk (Sum.inr (Sum.inl u) : σ) = i then 1 else 0) = 0 :=
          ite_eq_right (fun h ↦ hi (by simpa [blk] using h.symm))
        simpa [φ₁, h0] using
          MvPolynomial.isWeightedHomogeneous_C (fun v' ↦ if blk₁ v' = i then 1 else 0) (b₁ u)
      · simp only [φ₁, MvPolynomial.aeval_X, Sum.elim_inr]
        exact hx_homog _ _ _ rfl
  have hP0 : P ≠ 0 := fun h0 ↦ hP₀0 (by rw [h0, map_zero])
  exact ⟨hindec, hP_multi.irreducible_of_indecomposable
    (not_isConstPoly_of_isWeightedHomogeneous_one hP0 (hP_homog 0)) hindec⟩

lemma four_block_disjoint_vars {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (c : A → B → ℂ) (d : C → D → ℂ) :
    let σ := A ⊕ B ⊕ C ⊕ D
    Disjoint
      (∑ s : A, ∑ t : B, MvPolynomial.C (c s t) * MvPolynomial.X (Sum.inl s) *
        MvPolynomial.X (Sum.inr (Sum.inl t) : σ)).vars
      (∑ u : C, ∑ v : D, MvPolynomial.C (d u v) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)) : σ) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))).vars := by
  classical
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx1)
  obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hxs)
  have h1 := vars_C_mul_X_mul_X_le (c s t)
    (Sum.inl s : A ⊕ B ⊕ C ⊕ D) (Sum.inr (Sum.inl t)) hxt
  obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx2)
  obtain ⟨v, _, hxv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hxu)
  have h2 := vars_C_mul_X_mul_X_le (d u v)
    (Sum.inr (Sum.inr (Sum.inl u)) : A ⊕ B ⊕ C ⊕ D) (Sum.inr (Sum.inr (Sum.inr v))) hxv
  rcases Finset.mem_insert.mp h1 with a | a <;>
    rcases Finset.mem_insert.mp h2 with b | b
  · exact Sum.inl_ne_inr (a.symm.trans b)
  · exact Sum.inl_ne_inr (a.symm.trans (Finset.mem_singleton.mp b))
  · exact Sum.inl_ne_inr (Sum.inr.inj ((Finset.mem_singleton.mp a).symm.trans b))
  · exact Sum.inl_ne_inr
      (Sum.inr.inj ((Finset.mem_singleton.mp a).symm.trans (Finset.mem_singleton.mp b)))

private lemma four_block_homog_and_multi {k l m n : ℕ}
    (c : (Fin k → Bool) → (Fin l → Bool) → ℂ)
    (d : (Fin m → Bool) → (Fin n → Bool) → ℂ) (γ : ℂ) :
    let σ : Type := (Fin k → Bool) ⊕ (Fin l → Bool) ⊕ (Fin m → Bool) ⊕ (Fin n → Bool)
    let blk : σ → Fin 4 := Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 3)))
    let T₁ : MvPolynomial σ ℂ := ∑ s, ∑ t, MvPolynomial.C (c s t) *
      MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl t))
    let T₂ : MvPolynomial σ ℂ := ∑ u, ∑ v, MvPolynomial.C (d u v) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))
    let P : MvPolynomial σ ℂ := T₁ * T₂ - MvPolynomial.C γ *
      MvPolynomial.X (Sum.inl (fun _ ↦ true)) *
      MvPolynomial.X (Sum.inr (Sum.inl (fun _ ↦ true))) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (fun _ ↦ true)))) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (fun _ ↦ true))))
    (∀ i : Fin 4, P.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) 1) ∧
      IsMultilinearPoly P := by
  intro σ blk T₁ T₂ P
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hT₁ : T₁.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 0 ∨ i = 1 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun s _ ↦
        isWeightedHomogeneous_sum _ _ _ _ fun t _ ↦ by
          have hw := ((MvPolynomial.isWeightedHomogeneous_C
            (fun v ↦ if blk v = i then 1 else 0) (c s t)).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl s))).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inl t)))
          fin_cases i <;> simpa [blk] using hw
    have hT₂ : T₂.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 2 ∨ i = 3 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun u _ ↦
        isWeightedHomogeneous_sum _ _ _ _ fun v _ ↦ by
          have hw := ((MvPolynomial.isWeightedHomogeneous_C
            (fun v ↦ if blk v = i then 1 else 0) (d u v)).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inr (Sum.inl u))))).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr (Sum.inr (Sum.inr v))))
          fin_cases i <;> simpa [blk] using hw
    have hsub : (MvPolynomial.C γ * MvPolynomial.X (Sum.inl (fun _ ↦ true)) *
        MvPolynomial.X (Sum.inr (Sum.inl (fun _ ↦ true))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (fun _ ↦ true)))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (fun _ ↦ true)))) :
        MvPolynomial σ ℂ).IsWeightedHomogeneous
          (fun v ↦ if blk v = i then 1 else 0) 1 := by
      have hw := ((((MvPolynomial.isWeightedHomogeneous_C
        (fun v ↦ if blk v = i then 1 else 0) γ).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl (fun _ : Fin k ↦ true)))).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _
          (Sum.inr (Sum.inl (fun _ : Fin l ↦ true))))).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _
          (Sum.inr (Sum.inr (Sum.inl (fun _ : Fin m ↦ true)))))).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ _
          (Sum.inr (Sum.inr (Sum.inr (fun _ : Fin n ↦ true)))))
      fin_cases i <;> simpa [blk] using hw
    have hmul := hT₁.mul hT₂
    have hsum1 : (if i = 0 ∨ i = 1 then 1 else 0) + (if i = 2 ∨ i = 3 then 1 else 0) = 1 := by
      fin_cases i <;> rfl
    exact (hsum1 ▸ hmul).sub hsub
  · have hdisj12 : Disjoint T₁.vars T₂.vars := four_block_disjoint_vars c d
    have hsub_multi : IsMultilinearPoly ((MvPolynomial.C γ *
        MvPolynomial.X (Sum.inl (fun _ : Fin k ↦ true)) *
        MvPolynomial.X (Sum.inr (Sum.inl (fun _ : Fin l ↦ true))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (fun _ : Fin m ↦ true)))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (fun _ : Fin n ↦ true))))) :
        MvPolynomial σ ℂ) := by
      have h3 : IsMultilinearPoly ((MvPolynomial.C γ *
          MvPolynomial.X (Sum.inl (fun _ : Fin k ↦ true)) *
          MvPolynomial.X (Sum.inr (Sum.inl (fun _ : Fin l ↦ true))) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (fun _ : Fin m ↦ true))))) :
          MvPolynomial σ ℂ) :=
        isMultilinearPoly_mul_of_disjoint_vars
          (isMultilinearPoly_C_mul_X_mul_X γ (by simp)) (isMultilinearPoly_X _)
          (Finset.disjoint_of_subset_left (vars_C_mul_X_mul_X_le γ _ _)
            (Finset.disjoint_of_subset_right MvPolynomial.vars_X.le
              (Finset.disjoint_singleton_right.mpr
                (by rw [Finset.mem_insert, Finset.mem_singleton]
                    rintro (h | h)
                    · exact Sum.inr_ne_inl h
                    · exact Sum.inr_ne_inl (Sum.inr.inj h)))))
      refine isMultilinearPoly_mul_of_disjoint_vars h3 (isMultilinearPoly_X _) ?_
      have hsub : ((MvPolynomial.C γ *
          MvPolynomial.X (Sum.inl (fun _ : Fin k ↦ true)) *
          MvPolynomial.X (Sum.inr (Sum.inl (fun _ : Fin l ↦ true))) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (fun _ : Fin m ↦ true))))) :
          MvPolynomial σ ℂ).vars ⊆
          {Sum.inl (fun _ ↦ true), Sum.inr (Sum.inl (fun _ ↦ true)),
            Sum.inr (Sum.inr (Sum.inl (fun _ ↦ true)))} :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((vars_C_mul_X_mul_X_le γ _ _).trans
            (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.mpr (by simp))))
          (MvPolynomial.vars_X.le.trans (Finset.singleton_subset_iff.mpr (by simp))))
      have hne31 : (Sum.inr (Sum.inr (Sum.inr (fun _ : Fin n ↦ true))) : σ) ≠
          Sum.inr (Sum.inl (fun _ : Fin l ↦ true)) :=
        fun h ↦ Sum.inr_ne_inl (Sum.inr.inj h)
      have hne32 : (Sum.inr (Sum.inr (Sum.inr (fun _ : Fin n ↦ true))) : σ) ≠
          Sum.inr (Sum.inr (Sum.inl (fun _ : Fin m ↦ true))) :=
        fun h ↦ Sum.inr_ne_inl (Sum.inr.inj (Sum.inr.inj h))
      exact Finset.disjoint_of_subset_left hsub
        (Finset.disjoint_of_subset_right MvPolynomial.vars_X.le
          (Finset.disjoint_singleton_right.mpr (by simp [hne31, hne32])))
    exact isMultilinearPoly_sub
      (isMultilinearPoly_mul_of_disjoint_vars
        (isMultilinearPoly_sum _ _ fun s _ ↦
          isMultilinearPoly_sum _ _ fun t _ ↦ isMultilinearPoly_C_mul_X_mul_X _ (by simp))
        (isMultilinearPoly_sum _ _ fun u _ ↦
          isMultilinearPoly_sum _ _ fun v _ ↦ isMultilinearPoly_C_mul_X_mul_X _
            fun h ↦ Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj h)))
        hdisj12)
      hsub_multi

/-- Indecomposability and irreducibility of the four-block diagonal multilinear
polynomial over `ℂ`. -/
theorem indecomposable_four_block_diag {k l m n : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : (Fin k → Bool) → (Fin l → Bool) → ℂ)
    (d : (Fin m → Bool) → (Fin n → Bool) → ℂ) (α : ℂ)
    (hc1 : c (fun _ ↦ true) (fun _ ↦ true) ≠ 0)
    (hd1 : d (fun _ ↦ true) (fun _ ↦ true) ≠ 0)
    (hcs : ∃ s ≠ (fun _ ↦ true), ∃ t, c s t ≠ 0)
    (hct : ∃ s, ∃ t ≠ (fun _ ↦ true), c s t ≠ 0)
    (hdu : ∃ u ≠ (fun _ ↦ true), ∃ v, d u v ≠ 0)
    (hdv : ∃ u, ∃ v ≠ (fun _ ↦ true), d u v ≠ 0) (hα : α ≠ 0) :
    let σ := (Fin k → Bool) ⊕ (Fin l → Bool) ⊕ (Fin m → Bool) ⊕ (Fin n → Bool)
    let T₁ : MvPolynomial σ ℂ := ∑ s, ∑ t, MvPolynomial.C (c s t) *
      MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl t))
    let T₂ : MvPolynomial σ ℂ := ∑ u, ∑ v, MvPolynomial.C (d u v) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))
    let P := T₁ * T₂ - MvPolynomial.C (α * c (fun _ ↦ true) (fun _ ↦ true) *
      d (fun _ ↦ true) (fun _ ↦ true)) * MvPolynomial.X (Sum.inl (fun _ ↦ true)) *
      MvPolynomial.X (Sum.inr (Sum.inl (fun _ ↦ true))) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (fun _ ↦ true)))) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (fun _ ↦ true))))
    IsIndecomposablePoly P ∧ Irreducible P := by
  intro σ T₁ T₂ P
  let ones_k : Fin k → Bool := fun _ ↦ true
  let ones_l : Fin l → Bool := fun _ ↦ true
  let ones_m : Fin m → Bool := fun _ ↦ true
  let ones_n : Fin n → Bool := fun _ ↦ true
  let blk : σ → Fin 4 := Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 3)))
  obtain ⟨hP_homog, hP_multi⟩ :=
    four_block_homog_and_multi c d (α * c ones_k ones_l * d ones_m ones_n)
  obtain ⟨s₀, hs₀_ne, t₀, hcs₀t₀⟩ := hcs
  obtain ⟨r₀, hr₀_mem, hc'1, hc's₀⟩ :=
    exists_one_two_three_linear_ne_zero (a₀ := c ones_k t₀) (b₁ := c s₀ ones_l) hc1 (Or.inl hcs₀t₀)
  let b₀ : (Fin l → Bool) → ℂ := fun t ↦ (if t = t₀ then 1 else 0) + (if t = ones_l then r₀ else 0)
  have hb₀_1 : b₀ ones_l ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr₀_mem
    rcases hr₀_mem with rfl | rfl | rfl <;> dsimp [b₀] <;> split_ifs <;> simp_all <;> norm_num
  let c' : (Fin k → Bool) → ℂ := fun s ↦ c s t₀ + r₀ * c s ones_l
  let α' : ℂ := α * b₀ ones_l * c ones_k ones_l / c' ones_k
  have hα' : α' ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hα hb₀_1) hc1) hc'1
  let σ₀ := (Fin k → Bool) ⊕ (Fin m → Bool) ⊕ (Fin n → Bool)
  let blk₀ : σ₀ → Fin 4 := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 3))
  let φ₀ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ₀ ℂ := MvPolynomial.aeval
    (Sum.elim (fun s ↦ MvPolynomial.X (Sum.inl s))
      (Sum.elim (fun t ↦ MvPolynomial.C (b₀ t))
        (Sum.elim (fun u ↦ MvPolynomial.X (Sum.inr (Sum.inl u)))
          (fun v ↦ MvPolynomial.X (Sum.inr (Sum.inr v))))))
  have hφ₀_sum : ∀ s : Fin k → Bool, (∑ t : Fin l → Bool, c s t * b₀ t) = c' s := fun s ↦ by
    simp only [b₀, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c', mul_comm (c s ones_l) r₀]
  have hφ₀P : φ₀ P =
      (∑ s, MvPolynomial.C (c' s) * MvPolynomial.X (Sum.inl s)) *
        (∑ u, ∑ v, MvPolynomial.C (d u v) * MvPolynomial.X (Sum.inr (Sum.inl u)) *
          MvPolynomial.X (Sum.inr (Sum.inr v))) -
        MvPolynomial.C (α' * c' ones_k * d ones_m ones_n) *
          MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr (Sum.inl ones_m)) *
          MvPolynomial.X (Sum.inr (Sum.inr ones_n)) := by
    have hT₁' : φ₀ T₁ = ∑ s, MvPolynomial.C (c' s) * MvPolynomial.X (Sum.inl s) := by
      simp only [T₁, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, φ₀]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hterm : ∀ t : Fin l → Bool,
          MvPolynomial.C (c s t) * MvPolynomial.X (Sum.inl s : σ₀) * MvPolynomial.C (b₀ t) =
            MvPolynomial.C (c s t * b₀ t) * MvPolynomial.X (Sum.inl s : σ₀) := fun t ↦ by
        rw [map_mul]; ring
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, hφ₀_sum s]
    have hT₂' : φ₀ T₂ = ∑ u, ∑ v, MvPolynomial.C (d u v) * MvPolynomial.X (Sum.inr (Sum.inl u)) *
        MvPolynomial.X (Sum.inr (Sum.inr v)) := by
      simp [T₂, φ₀]
    have hsub' : φ₀ (MvPolynomial.C (α * c ones_k ones_l * d ones_m ones_n) *
        MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr (Sum.inl ones_l)) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl ones_m))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ones_n)))) =
        MvPolynomial.C (α' * c' ones_k * d ones_m ones_n) *
          MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr (Sum.inl ones_m)) *
          MvPolynomial.X (Sum.inr (Sum.inr ones_n)) := by
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, φ₀]
      have hcoef : α * c ones_k ones_l * d ones_m ones_n * b₀ ones_l =
          α' * c' ones_k * d ones_m ones_n := by
        dsimp [α']
        rw [div_mul_cancel₀ _ hc'1]
        ring
      have hC : (MvPolynomial.C α : MvPolynomial σ₀ ℂ) * MvPolynomial.C (c ones_k ones_l) *
          MvPolynomial.C (d ones_m ones_n) * MvPolynomial.C (b₀ ones_l) =
          MvPolynomial.C α' * MvPolynomial.C (c' ones_k) * MvPolynomial.C (d ones_m ones_n) := by
        simp only [← map_mul, hcoef]
      calc
        MvPolynomial.C α * MvPolynomial.C (c ones_k ones_l) * MvPolynomial.C (d ones_m ones_n) *
            MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.C (b₀ ones_l) *
            MvPolynomial.X (Sum.inr (Sum.inl ones_m)) * MvPolynomial.X (Sum.inr (Sum.inr ones_n)) =
          (MvPolynomial.C α * MvPolynomial.C (c ones_k ones_l) * MvPolynomial.C (d ones_m ones_n) *
            MvPolynomial.C (b₀ ones_l)) * MvPolynomial.X (Sum.inl ones_k) *
            MvPolynomial.X (Sum.inr (Sum.inl ones_m)) *
            MvPolynomial.X (Sum.inr (Sum.inr ones_n)) := by ring
        _ = MvPolynomial.C α' * MvPolynomial.C (c' ones_k) * MvPolynomial.C (d ones_m ones_n) *
            MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr (Sum.inl ones_m)) *
            MvPolynomial.X (Sum.inr (Sum.inr ones_n)) := by rw [hC]
    rw [map_sub, map_mul, hT₁', hT₂', hsub']
  obtain ⟨hP₀_indec, hP₀_irr⟩ :=
    indecomposable_three_block_diag hk hm hn c' d α' hc'1 hd1 ⟨s₀, hs₀_ne, hc's₀⟩ hdu hdv hα'
  have hP₀0 : φ₀ P ≠ 0 := hφ₀P ▸ hP₀_irr.ne_zero
  obtain ⟨s₁, t₁, ht₁_ne, hcs₁t₁⟩ := hct
  obtain ⟨r₁, hr₁_mem, hd'1, hd't₁⟩ :=
    exists_one_two_three_linear_ne_zero (a₀ := c s₁ ones_l) (b₁ := c ones_k t₁) hc1 (Or.inl hcs₁t₁)
  let b₁ : (Fin k → Bool) → ℂ := fun s ↦ (if s = s₁ then 1 else 0) + (if s = ones_k then r₁ else 0)
  have hb₁_1 : b₁ ones_k ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁_mem
    rcases hr₁_mem with rfl | rfl | rfl <;> dsimp [b₁] <;> split_ifs <;> simp_all <;> norm_num
  let c'' : (Fin l → Bool) → ℂ := fun t ↦ c s₁ t + r₁ * c ones_k t
  let α'' : ℂ := α * b₁ ones_k * c ones_k ones_l / c'' ones_l
  have hα'' : α'' ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hα hb₁_1) hc1) hd'1
  let σ₁ := (Fin l → Bool) ⊕ (Fin m → Bool) ⊕ (Fin n → Bool)
  let blk₁ : σ₁ → Fin 4 := Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 3))
  let φ₁ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ₁ ℂ := MvPolynomial.aeval
    (Sum.elim (fun s ↦ MvPolynomial.C (b₁ s))
      (Sum.elim (fun t ↦ MvPolynomial.X (Sum.inl t))
        (Sum.elim (fun u ↦ MvPolynomial.X (Sum.inr (Sum.inl u)))
          (fun v ↦ MvPolynomial.X (Sum.inr (Sum.inr v))))))
  have hφ₁_sum : ∀ t : Fin l → Bool, (∑ s : Fin k → Bool, c s t * b₁ s) = c'' t := fun t ↦ by
    simp only [b₁, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c'', mul_comm (c ones_k t) r₁]
  have hφ₁P : φ₁ P =
      (∑ t, MvPolynomial.C (c'' t) * MvPolynomial.X (Sum.inl t)) *
        (∑ u, ∑ v, MvPolynomial.C (d u v) * MvPolynomial.X (Sum.inr (Sum.inl u)) *
          MvPolynomial.X (Sum.inr (Sum.inr v))) -
        MvPolynomial.C (α'' * c'' ones_l * d ones_m ones_n) *
          MvPolynomial.X (Sum.inl ones_l) * MvPolynomial.X (Sum.inr (Sum.inl ones_m)) *
          MvPolynomial.X (Sum.inr (Sum.inr ones_n)) := by
    have hT₁' : φ₁ T₁ = ∑ t, MvPolynomial.C (c'' t) * MvPolynomial.X (Sum.inl t) := by
      simp only [T₁, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, φ₁]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hterm : ∀ s : Fin k → Bool,
          MvPolynomial.C (c s t) * MvPolynomial.C (b₁ s) * MvPolynomial.X (Sum.inl t : σ₁) =
            MvPolynomial.C (c s t * b₁ s) * MvPolynomial.X (Sum.inl t : σ₁) := fun s ↦ by
        rw [map_mul]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, hφ₁_sum t]
    have hT₂' : φ₁ T₂ = ∑ u, ∑ v, MvPolynomial.C (d u v) * MvPolynomial.X (Sum.inr (Sum.inl u)) *
        MvPolynomial.X (Sum.inr (Sum.inr v)) := by
      simp [T₂, φ₁]
    have hsub' : φ₁ (MvPolynomial.C (α * c ones_k ones_l * d ones_m ones_n) *
        MvPolynomial.X (Sum.inl ones_k) * MvPolynomial.X (Sum.inr (Sum.inl ones_l)) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl ones_m))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ones_n)))) =
        MvPolynomial.C (α'' * c'' ones_l * d ones_m ones_n) *
          MvPolynomial.X (Sum.inl ones_l) * MvPolynomial.X (Sum.inr (Sum.inl ones_m)) *
          MvPolynomial.X (Sum.inr (Sum.inr ones_n)) := by
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, φ₁]
      have hcoef : α * c ones_k ones_l * d ones_m ones_n * b₁ ones_k =
          α'' * c'' ones_l * d ones_m ones_n := by
        dsimp [α'']
        rw [div_mul_cancel₀ _ hd'1]
        ring
      have hC : (MvPolynomial.C α : MvPolynomial σ₁ ℂ) * MvPolynomial.C (c ones_k ones_l) *
          MvPolynomial.C (d ones_m ones_n) * MvPolynomial.C (b₁ ones_k) =
          MvPolynomial.C α'' * MvPolynomial.C (c'' ones_l) * MvPolynomial.C (d ones_m ones_n) := by
        simp only [← map_mul, hcoef]
      calc
        MvPolynomial.C α * MvPolynomial.C (c ones_k ones_l) * MvPolynomial.C (d ones_m ones_n) *
            MvPolynomial.C (b₁ ones_k) * MvPolynomial.X (Sum.inl ones_l) *
            MvPolynomial.X (Sum.inr (Sum.inl ones_m)) * MvPolynomial.X (Sum.inr (Sum.inr ones_n)) =
          (MvPolynomial.C α * MvPolynomial.C (c ones_k ones_l) * MvPolynomial.C (d ones_m ones_n) *
            MvPolynomial.C (b₁ ones_k)) * MvPolynomial.X (Sum.inl ones_l) *
            MvPolynomial.X (Sum.inr (Sum.inl ones_m)) *
            MvPolynomial.X (Sum.inr (Sum.inr ones_n)) := by ring
        _ = MvPolynomial.C α'' * MvPolynomial.C (c'' ones_l) * MvPolynomial.C (d ones_m ones_n) *
            MvPolynomial.X (Sum.inl ones_l) * MvPolynomial.X (Sum.inr (Sum.inl ones_m)) *
            MvPolynomial.X (Sum.inr (Sum.inr ones_n)) := by rw [hC]
    rw [map_sub, map_mul, hT₁', hT₂', hsub']
  obtain ⟨hP₁_indec, hP₁_irr⟩ :=
    indecomposable_three_block_diag hl hm hn c'' d α'' hd'1 hd1 ⟨t₁, ht₁_ne, hd't₁⟩ hdu hdv hα''
  have hP₁0 : φ₁ P ≠ 0 := hφ₁P ▸ hP₁_irr.ne_zero
  have hindec : IsIndecomposablePoly P := by
    have hx_homog : ∀ {τ : Type} (w : τ → ℕ) (x : τ) (d : ℕ), w x = d →
        (MvPolynomial.X x : MvPolynomial τ ℂ).IsWeightedHomogeneous w d := fun w x d hd ↦ by
      simpa [hd] using MvPolynomial.isWeightedHomogeneous_X ℂ w x
    refine isIndecomposablePoly_of_two_block_specializations blk blk₀ blk₁
      1 0 2 (by decide) (by decide) (by decide)
      (fun v' ↦ by rcases v' with _ | _ | _ <;> simp [σ₀, blk₀])
      (fun v' ↦ by rcases v' with _ | _ | _ <;> simp [σ₁, blk₁])
      P hP_homog (φ₀ P) φ₀ rfl hP₀0 (hφ₀P ▸ hP₀_indec) (fun v i hi ↦ ?_)
      (φ₁ P) φ₁ rfl hP₁0 (hφ₁P ▸ hP₁_indec) (fun v i hi ↦ ?_)
    · rcases v with s | t | u | v
      · simp only [φ₀, MvPolynomial.aeval_X, Sum.elim_inl]
        exact hx_homog _ _ _ rfl
      · have h0 : (if blk (Sum.inr (Sum.inl t) : σ) = i then 1 else 0) = 0 :=
          ite_eq_right (fun h ↦ hi (by simpa [blk] using h.symm))
        simpa [φ₀, h0] using
          MvPolynomial.isWeightedHomogeneous_C (fun v' ↦ if blk₀ v' = i then 1 else 0) (b₀ t)
      · simp only [φ₀, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl]
        exact hx_homog _ _ _ rfl
      · simp only [φ₀, MvPolynomial.aeval_X, Sum.elim_inr]
        exact hx_homog _ _ _ rfl
    · rcases v with s | t | u | v
      · have h0 : (if blk (Sum.inl s : σ) = i then 1 else 0) = 0 :=
          ite_eq_right (fun h ↦ hi (by simpa [blk] using h.symm))
        simpa [φ₁, h0] using
          MvPolynomial.isWeightedHomogeneous_C (fun v' ↦ if blk₁ v' = i then 1 else 0) (b₁ s)
      · simp only [φ₁, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl]
        exact hx_homog _ _ _ rfl
      · simp only [φ₁, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl]
        exact hx_homog _ _ _ rfl
      · simp only [φ₁, MvPolynomial.aeval_X, Sum.elim_inr]
        exact hx_homog _ _ _ rfl
  have hP0 : P ≠ 0 := fun h0 ↦ hP₀0 (by rw [h0, map_zero])
  exact ⟨hindec, hP_multi.irreducible_of_indecomposable
    (not_isConstPoly_of_isWeightedHomogeneous_one hP0 (hP_homog 0)) hindec⟩


end IrreducibilityResults

end Papers.arxiv_2504_06433
