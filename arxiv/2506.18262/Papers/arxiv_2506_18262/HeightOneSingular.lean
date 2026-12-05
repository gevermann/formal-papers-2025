module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18262.HeightOneGrading

import Mathlib.Data.Finsupp.Order
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Existence

/-!
# Singular-Vector Classification for Height-One Tensor Modules `F(P_0, M)`

This module formalizes the singular-vector classification (`[LLZ, Theorem 3.1]` for `P_0`) used in
Lemma 5.2 of `arXiv:2506.18262`
(`smooth-module-over-Witt-algebra-1-23.tex`) under standard Lean
axioms:

* Any nonzero `W_n^+`-Lie submodule `W` of `F(P_0, M)` disjoint from the degree-zero slice `F_0`
  (when `1 : gl_n(K)` acts by a scalar on `M`) must meet the degree-one slice `F_1`
  (`inf_coPolyGrade_one_ne_bot_of_ne_bot_of_inf_zero_eq_bot`).
* Consequently, if `M` is finite-dimensional irreducible over `gl_n(K)` (`[IsAlgClosed K]
  [CharZero K]`), then `M` is isomorphic to `TauCeti.glIrreducible n (fundamentalWeight r n)` for
  some `1 ≤ r ≤ n` (`exists_fundamentalWeight_of_submodule_inf_grade_zero_eq_bot`).

## Main declarations

* `Papers.arxiv_2506_18262.inf_coPolyGrade_one_ne_bot_of_ne_bot_of_inf_zero_eq_bot`
* `Papers.arxiv_2506_18262.exists_fundamentalWeight_of_submodule_inf_grade_zero_eq_bot`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial

/-! ## Part 3: Singular-vector lemma (`[LLZ, Theorem 3.1]` for `P_0`) -/

section SingularVectorLemma

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma finsupp_degree_add {n : ℕ} (γ₁ γ₂ : Fin n →₀ ℕ) :
    (γ₁ + γ₂).degree = γ₁.degree + γ₂.degree := by
  have hsum : ∀ γ : Fin n →₀ ℕ, γ.degree = ∑ x : Fin n, γ x := fun γ ↦ by
    rw [Finsupp.degree]
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
      Finsupp.notMem_support_iff.mp hx
  rw [hsum, hsum, hsum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Finsupp.add_apply γ₁ γ₂ x

private lemma X_sq_D_smul_dMonomial {K : Type*} [CommRing K] {n : ℕ} (a j : Fin n)
    (β : Fin n →₀ ℕ) :
    (WeylAlgebra.XMonomial K (Finsupp.single a 2) * WeylAlgebra.D K j) •
      WeylAlgebra.CoPolyModule.dMonomial K β =
      if 2 ≤ (β + Finsupp.single j 1 : Fin n →₀ ℕ) a then
        ((2 * ((β + Finsupp.single j 1 : Fin n →₀ ℕ) a).choose 2 : ℕ) : K) •
          WeylAlgebra.CoPolyModule.dMonomial K (β + Finsupp.single j 1 - Finsupp.single a 2)
      else 0 := by
  rw [mul_smul, WeylAlgebra.CoPolyModule.D_smul_dMonomial,
    WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial]
  have hle_iff : Finsupp.single a 2 ≤ β + Finsupp.single j 1 ↔
      2 ≤ (β + Finsupp.single j 1 : Fin n →₀ ℕ) a := by
    rw [Finsupp.single_le_iff]
  by_cases h : 2 ≤ (β + Finsupp.single j 1 : Fin n →₀ ℕ) a
  · rw [ite_eq_left (hle_iff.mpr h), ite_eq_left h, Finsupp.degree_single]
    have hneg : (-1 : K) ^ 2 = 1 := by norm_num
    rw [hneg, one_smul]
    have hsupp : (Finsupp.single a 2 : Fin n →₀ ℕ).support = {a} := by
      simp
    rw [hsupp, Finset.prod_singleton, Finsupp.single_eq_same, Nat.factorial_two,
      ← Nat.cast_smul_eq_nsmul K]
  · rw [ite_eq_right (mt hle_iff.mp h), ite_eq_right h]

private lemma lie_X_sq_pderiv_tmul_dMonomial {K M : Type*} [CommRing K] {n : ℕ} (a j : Fin n)
    (β : Fin n →₀ ℕ) (v : M) [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M] :
    ⁅derivationMonomial K (Finsupp.single a 2) j,
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) v :
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ =
      WittTensorModule.tmul
        ((WeylAlgebra.XMonomial K (Finsupp.single a 2) * WeylAlgebra.D K j) •
          WeylAlgebra.CoPolyModule.dMonomial K β) v -
      ((2 * β a : ℕ) : K) •
        WittTensorModule.tmul
          (WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single a 1))
          ⁅Matrix.single a j (1 : K), v⁆ := by
  rw [WittTensorModule.lie_derivationMonomial_tmul]
  have hsum : (∑ i : Fin n,
      (WittTensorModule.tmul
        (WeylAlgebra.ofMvPolynomialX K (Fin n)
          (pderiv i (monomial (Finsupp.single a 2) (1 : K))) •
          WeylAlgebra.CoPolyModule.dMonomial K β)
        ⁅Matrix.single i j (1 : K), v⁆ :
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)) =
      -(((2 * β a : ℕ) : K) •
        WittTensorModule.tmul
          (WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single a 1))
          ⁅Matrix.single a j (1 : K), v⁆) := by
    rw [Finset.sum_eq_single a]
    · have hsub : Finsupp.single a 2 - Finsupp.single a 1 = Finsupp.single a 1 := by
        ext k; by_cases hka : k = a
        · subst hka; simp
        · simp [Ne.symm hka]
      rw [pderiv_monomial, one_mul, Finsupp.single_eq_same, hsub,
        WeylAlgebra.ofMvPolynomialX_monomial, WeylAlgebra.XMonomial_single_one,
        smul_assoc, WeylAlgebra.CoPolyModule.X_smul_dMonomial, smul_neg,
        WittTensorModule.tmul_neg_left, smul_smul, WittTensorModule.tmul_smul_left]
      congr 2; push_cast; ring
    · intro i _ hia
      rw [pderiv_monomial, Finsupp.single_eq_of_ne hia, Nat.cast_zero, mul_zero,
        monomial_zero, map_zero, zero_smul, WittTensorModule.tmul_zero_left]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hsum, sub_eq_add_neg]

private lemma lie_X_cube_pderiv_tmul_dMonomial {K M : Type*} [CommRing K] {n : ℕ} (a : Fin n)
    (β : Fin n →₀ ℕ) (v : M) [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M] :
    ⁅derivationMonomial K (Finsupp.single a 3) a,
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) v :
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ =
      (if 2 ≤ β a then
        (-((6 * (β a + 1).choose 3 : ℕ) : K)) •
          WittTensorModule.tmul
            (WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single a 2)) v +
        ((6 * (β a).choose 2 : ℕ) : K) •
          WittTensorModule.tmul
            (WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single a 2))
            ⁅Matrix.single a a (1 : K), v⁆
      else 0) := by
  rw [WittTensorModule.lie_derivationMonomial_tmul]
  have h1 : (WeylAlgebra.XMonomial K (Finsupp.single a 3) * WeylAlgebra.D K a) •
      WeylAlgebra.CoPolyModule.dMonomial K β =
      if 2 ≤ β a then
        (-((6 * (β a + 1).choose 3 : ℕ) : K)) •
          WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single a 2)
      else 0 := by
    rw [mul_smul, WeylAlgebra.CoPolyModule.D_smul_dMonomial,
      WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial]
    have hle_iff : Finsupp.single a 3 ≤ β + Finsupp.single a 1 ↔ 2 ≤ β a := by
      rw [Finsupp.single_le_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    by_cases h : 2 ≤ β a
    · rw [ite_eq_left (hle_iff.mpr h), ite_eq_left h, Finsupp.degree_single]
      have hneg : (-1 : K) ^ 3 = -1 := by norm_num
      have hsupp : (Finsupp.single a 3 : Fin n →₀ ℕ).support = {a} := by simp
      have hsub : β + Finsupp.single a 1 - Finsupp.single a 3 = β - Finsupp.single a 2 := by
        ext k; by_cases hka : k = a
        · subst hka; simp
        · simp [Ne.symm hka]
      rw [hneg, hsupp, Finset.prod_singleton, Finsupp.single_eq_same, Finsupp.add_apply,
        Finsupp.single_eq_same, hsub, show (3 : ℕ).factorial = 6 from rfl,
        ← Nat.cast_smul_eq_nsmul K, smul_smul]
      simp
    · rw [ite_eq_right (mt hle_iff.mp h), ite_eq_right h]
  have h2 : (∑ i : Fin n,
      (WittTensorModule.tmul
        (WeylAlgebra.ofMvPolynomialX K (Fin n)
          (pderiv i (monomial (Finsupp.single a 3) (1 : K))) •
          WeylAlgebra.CoPolyModule.dMonomial K β)
        ⁅Matrix.single i a (1 : K), v⁆ :
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)) =
      if 2 ≤ β a then
        ((6 * (β a).choose 2 : ℕ) : K) •
          WittTensorModule.tmul
            (WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single a 2))
            ⁅Matrix.single a a (1 : K), v⁆
      else 0 := by
    rw [Finset.sum_eq_single a]
    · have hsub : Finsupp.single a 3 - Finsupp.single a 1 = Finsupp.single a 2 := by
        ext k; by_cases hka : k = a
        · subst hka; simp
        · simp [Ne.symm hka]
      rw [pderiv_monomial, one_mul, Finsupp.single_eq_same, hsub,
        WeylAlgebra.ofMvPolynomialX_monomial, smul_assoc,
        WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial]
      have hle_iff : Finsupp.single a 2 ≤ β ↔ 2 ≤ β a := Finsupp.single_le_iff
      by_cases h : 2 ≤ β a
      · rw [ite_eq_left (hle_iff.mpr h), ite_eq_left h, Finsupp.degree_single]
        have hneg : (-1 : K) ^ 2 = 1 := by norm_num
        have hsupp : (Finsupp.single a 2 : Fin n →₀ ℕ).support = {a} := by simp
        rw [hneg, one_smul, hsupp, Finset.prod_singleton, Finsupp.single_eq_same,
          Nat.factorial_two, ← Nat.cast_smul_eq_nsmul K, smul_smul, WittTensorModule.tmul_smul_left]
        congr 1; push_cast; ring
      · rw [ite_eq_right (mt hle_iff.mp h), ite_eq_right h, smul_zero,
          WittTensorModule.tmul_zero_left]
    · intro i _ hia
      rw [pderiv_monomial, Finsupp.single_eq_of_ne hia, Nat.cast_zero, mul_zero,
        monomial_zero, map_zero, zero_smul, WittTensorModule.tmul_zero_left]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [h1, h2]
  by_cases h : 2 ≤ β a
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, WittTensorModule.tmul_smul_left]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, WittTensorModule.tmul_zero_left, add_zero]

private lemma lie_X_ab_pderiv_b_tmul_dMonomial {K M : Type*} [CommRing K] {n : ℕ} {a b : Fin n}
    (hab : a ≠ b) (β : Fin n →₀ ℕ) (v : M) [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M] :
    ⁅derivationMonomial K (Finsupp.single a 1 + Finsupp.single b 1) b,
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) v :
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ =
      (if 1 ≤ β a then
        ((β a * (β b + 1) : ℕ) : K) •
          WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single a 1)) v
      else 0) -
      ((β b : K) •
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single b 1))
          ⁅Matrix.single a b (1 : K), v⁆ +
      (β a : K) •
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single a 1))
          ⁅Matrix.single b b (1 : K), v⁆) := by
  let γ : Fin n →₀ ℕ := Finsupp.single a 1 + Finsupp.single b 1
  rw [WittTensorModule.lie_derivationMonomial_tmul]
  have h1 : (WeylAlgebra.XMonomial K γ * WeylAlgebra.D K b) •
      WeylAlgebra.CoPolyModule.dMonomial K β =
      if 1 ≤ β a then
        ((β a * (β b + 1) : ℕ) : K) •
          WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single a 1)
      else 0 := by
    rw [mul_smul, WeylAlgebra.CoPolyModule.D_smul_dMonomial,
      WeylAlgebra.CoPolyModule.XMonomial_smul_dMonomial]
    have hle_iff : γ ≤ β + Finsupp.single b 1 ↔ 1 ≤ β a := by
      constructor
      · intro h
        have ha := h a
        simp only [γ, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hab, add_zero] at ha
        exact ha
      · intro ha k
        simp only [γ, Finsupp.add_apply]
        by_cases hka : k = a
        · subst hka; simp [ha]
        · by_cases hkb : k = b
          · subst hkb; simp [Finsupp.single_eq_of_ne hab.symm]
          · simp [Finsupp.single_eq_of_ne hka, Finsupp.single_eq_of_ne hkb]
    by_cases h : 1 ≤ β a
    · rw [ite_eq_left (hle_iff.mpr h), ite_eq_left h]
      have hsupp : γ.support = {a, b} := by
        ext k; simp only [γ, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases hka : k = a
        · subst hka; simp
        · by_cases hkb : k = b
          · subst hkb; simp
          · simp [Finsupp.single_eq_of_ne hka, Finsupp.single_eq_of_ne hkb, hka, hkb]
      have hdeg : γ.degree = 2 := by
        rw [finsupp_degree_add, Finsupp.degree_single, Finsupp.degree_single]
      have hsub : β + Finsupp.single b 1 - γ = β - Finsupp.single a 1 := by
        ext k; simp only [γ, Finsupp.tsub_apply, Finsupp.add_apply]
        by_cases hka : k = a
        · subst hka; simp [Finsupp.single_eq_of_ne hab]
        · by_cases hkb : k = b
          · subst hkb; simp [Finsupp.single_eq_of_ne hab.symm]
          · simp [Finsupp.single_eq_of_ne hka, Finsupp.single_eq_of_ne hkb]
      rw [hdeg, show (-1 : K) ^ 2 = 1 by norm_num, one_smul, hsupp,
        Finset.prod_pair hab, hsub]
      simp only [γ, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab,
        Finsupp.single_eq_of_ne hab.symm, add_zero, zero_add, Nat.factorial_one, one_mul,
        Nat.choose_one_right, ← Nat.cast_smul_eq_nsmul K]
    · rw [ite_eq_right (mt hle_iff.mp h), ite_eq_right h]
  have h2 : (∑ i : Fin n,
      (WittTensorModule.tmul
        (WeylAlgebra.ofMvPolynomialX K (Fin n) (pderiv i (monomial γ (1 : K))) •
          WeylAlgebra.CoPolyModule.dMonomial K β)
        ⁅Matrix.single i b (1 : K), v⁆ :
          WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)) =
      -(((β b : K) •
          WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single b 1))
            ⁅Matrix.single a b (1 : K), v⁆) +
        ((β a : K) •
          WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (β - Finsupp.single a 1))
            ⁅Matrix.single b b (1 : K), v⁆)) := by
    have hpair : ∀ i : Fin n, i ≠ a → i ≠ b →
        pderiv i (monomial γ (1 : K)) = 0 := fun i hia hib ↦ by
      have hγi : γ i = 0 := by simp [γ, hia.symm, hib.symm]
      rw [pderiv_monomial, hγi, Nat.cast_zero, mul_zero, monomial_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin n))) (fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hpair i hi.1 hi.2, map_zero, zero_smul, WittTensorModule.tmul_zero_left])]
    rw [Finset.sum_pair hab]
    have hsub_a : γ - Finsupp.single a 1 = Finsupp.single b 1 := by
      ext k; simp only [γ, Finsupp.tsub_apply, Finsupp.add_apply]
      by_cases hka : k = a
      · subst hka; simp
      · by_cases hkb : k = b
        · subst hkb; simp
        · simp [Finsupp.single_eq_of_ne hka, Finsupp.single_eq_of_ne hkb]
    have hsub_b : γ - Finsupp.single b 1 = Finsupp.single a 1 := by
      ext k; simp only [γ, Finsupp.tsub_apply, Finsupp.add_apply]
      by_cases hka : k = a
      · subst hka; simp
      · by_cases hkb : k = b
        · subst hkb; simp
        · simp [Finsupp.single_eq_of_ne hka, Finsupp.single_eq_of_ne hkb]
    have hγa : γ a = 1 := by simp [γ, hab.symm]
    have hγb : γ b = 1 := by simp [γ, hab]
    rw [pderiv_monomial, pderiv_monomial, hγa, hγb, hsub_a, hsub_b, Nat.cast_one, mul_one,
      WeylAlgebra.ofMvPolynomialX_monomial, WeylAlgebra.ofMvPolynomialX_monomial,
      WeylAlgebra.XMonomial_single_one, WeylAlgebra.XMonomial_single_one, one_smul, one_smul,
      WeylAlgebra.CoPolyModule.X_smul_dMonomial, WeylAlgebra.CoPolyModule.X_smul_dMonomial,
      WittTensorModule.tmul_neg_left, WittTensorModule.tmul_neg_left,
      WittTensorModule.tmul_smul_left, WittTensorModule.tmul_smul_left, neg_add]
  rw [h1, h2, sub_eq_add_neg]
  by_cases h : 1 ≤ β a
  · rw [ite_eq_left h, ite_eq_left h, WittTensorModule.tmul_smul_left]
  · rw [ite_eq_right h, ite_eq_right h, WittTensorModule.tmul_zero_left]

/-- **Minimal degree lemma (`m = 1`)**: if `W` is a nonzero `W_n^+`-Lie submodule of `F(P_0, M)`
with `W ⊓ F_0 = ⊥` (where `1 : gl_n` acts as a scalar on `M` over a characteristic-zero field `K`),
then `W ⊓ F_1 ≠ ⊥`. -/
theorem inf_coPolyGrade_one_ne_bot_of_ne_bot_of_inf_zero_eq_bot {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M] {c : K}
    (hc : ∀ v : M, ⁅(1 : Matrix (Fin n) (Fin n) K), v⁆ = c • v)
    (W : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M))
    (hWne : W ≠ ⊥) (hW0 : W.toSubmodule ⊓ coPolyGrade K (Fin n) M 0 = ⊥) :
    W.toSubmodule ⊓ coPolyGrade K (Fin n) M 1 ≠ ⊥ := by
  classical
  -- Find minimal `m : ℕ` with `W ⊓ F_m ≠ ⊥`.
  have hex_m : ∃ m : ℕ, W.toSubmodule ⊓ coPolyGrade K (Fin n) M m ≠ ⊥ := by
    have hex_w : ∃ w ∈ W, w ≠ 0 := by
      by_contra h; push Not at h
      exact hWne (le_antisymm (fun x hx ↦ by rw [LieSubmodule.mem_bot]; exact h x hx) bot_le)
    obtain ⟨w, hwW, hwne⟩ := hex_w
    obtain ⟨N, hN⟩ := eq_sum_coPolyGradeProj w
    by_contra hall
    push Not at hall
    apply hwne
    rw [hN]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hmem : coPolyGradeProj K (Fin n) M m w ∈ W.toSubmodule ⊓ coPolyGrade K (Fin n) M m :=
      ⟨coPolyGradeProj_mem_of_mem_lieSubmodule hc W hwW m, coPolyGradeProj_mem K (Fin n) M m w⟩
    rwa [hall m, Submodule.mem_bot] at hmem
  let m := Nat.find hex_m
  have hm_ne : W.toSubmodule ⊓ coPolyGrade K (Fin n) M m ≠ ⊥ := Nat.find_spec hex_m
  have hm_min : ∀ k < m, W.toSubmodule ⊓ coPolyGrade K (Fin n) M k = ⊥ := fun k hk ↦
    not_not.mp (Nat.find_min hex_m hk)
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_ne
    exact hm_ne hW0
  -- If `m = 1`, we are done! Otherwise derive a contradiction from `m ≥ 2`.
  by_cases hm1 : m = 1
  · exact hm1 ▸ hm_ne
  exfalso
  have hm2 : 2 ≤ m := by omega
  have hex_w : ∃ w ∈ W.toSubmodule ⊓ coPolyGrade K (Fin n) M m, w ≠ 0 := by
    by_contra h; push Not at h
    exact hm_ne (le_antisymm (fun x hx ↦ by rw [Submodule.mem_bot]; exact h x hx) bot_le)
  obtain ⟨w, ⟨hwW, hwm⟩, hwne⟩ := hex_w
  let g := (coPolyFinsuppEquiv K (Fin n) M).symm w
  have hw_eq : w = ∑ β ∈ g.support,
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K β) (g β) := by
    have hg : g = ∑ β ∈ g.support, Finsupp.single β (g β) := (Finsupp.sum_single g).symm
    conv_lhs => rw [← (coPolyFinsuppEquiv K (Fin n) M).apply_symm_apply w]
    change coPolyFinsuppEquiv K (Fin n) M g = _
    conv_lhs => rw [hg]
    rw [map_sum]
    exact Finset.sum_congr rfl fun β _ ↦ coPolyFinsuppEquiv_single K (Fin n) M β (g β)
  have hdeg_supp : ∀ β ∈ g.support, β.degree = m := fun β hβ ↦ by
    by_contra hne
    have h0 : g β = 0 := by
      rw [← coPolyCoeff_eq_finsuppEquiv_symm]
      exact (mem_coPolyGrade_iff.mp hwm) β hne
    exact Finsupp.mem_support_iff.mp hβ h0
  -- `wittPiece 1` lowers degree by `1`, and `wittPiece 2` lowers degree by `2`; both kill `w`.
  have hkill_sq : ∀ a j : Fin n, ⁅derivationMonomial K (Finsupp.single a 2) j, w⁆ = 0 := by
    intro a j
    have hmemW : ⁅derivationMonomial K (Finsupp.single a 2) j, w⁆ ∈ W := W.lie_mem hwW
    have hmemG : ⁅derivationMonomial K (Finsupp.single a 2) j, w⁆ ∈
        coPolyGrade K (Fin n) M (m - 1) := by
      rw [hw_eq, lie_sum]
      refine Submodule.sum_mem _ fun β hβ ↦ ?_
      rw [lie_X_sq_pderiv_tmul_dMonomial, X_sq_D_smul_dMonomial]
      refine Submodule.sub_mem _ ?_ ?_
      · by_cases h2 : 2 ≤ (β + Finsupp.single j 1 : Fin n →₀ ℕ) a
        · rw [ite_eq_left h2, WittTensorModule.tmul_smul_left]
          refine Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade ?_ _)
          have hsub_add := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)
          have hdeg := congrArg Finsupp.degree hsub_add
          simp only [finsupp_degree_add, Finsupp.degree_single, hdeg_supp β hβ] at hdeg
          omega
        · rw [ite_eq_right h2, WittTensorModule.tmul_zero_left]; exact Submodule.zero_mem _
      · by_cases hβa : β a = 0
        · simp [hβa]
        · refine Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade ?_ _)
          have hsub_add := Finsupp.sub_add_single_one_cancel hβa
          have hdeg := congrArg Finsupp.degree hsub_add
          simp only [finsupp_degree_add, Finsupp.degree_single, hdeg_supp β hβ] at hdeg
          omega
    have hinf : ⁅derivationMonomial K (Finsupp.single a 2) j, w⁆ ∈
        W.toSubmodule ⊓ coPolyGrade K (Fin n) M (m - 1) := ⟨hmemW, hmemG⟩
    rwa [hm_min (m - 1) (by omega), Submodule.mem_bot] at hinf
  have hkill_cube : ∀ a : Fin n, ⁅derivationMonomial K (Finsupp.single a 3) a, w⁆ = 0 := by
    intro a
    have hmemW : ⁅derivationMonomial K (Finsupp.single a 3) a, w⁆ ∈ W := W.lie_mem hwW
    have hmemG : ⁅derivationMonomial K (Finsupp.single a 3) a, w⁆ ∈
        coPolyGrade K (Fin n) M (m - 2) := by
      rw [hw_eq, lie_sum]
      refine Submodule.sum_mem _ fun β hβ ↦ ?_
      rw [lie_X_cube_pderiv_tmul_dMonomial]
      by_cases h2 : 2 ≤ β a
      · rw [ite_eq_left h2]
        have hdeg_sub : (β - Finsupp.single a 2).degree = m - 2 := by
          have hsub_add := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)
          have hdeg := congrArg Finsupp.degree hsub_add
          simp only [finsupp_degree_add, Finsupp.degree_single, hdeg_supp β hβ] at hdeg
          omega
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade hdeg_sub _))
          (Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade hdeg_sub _))
      · rw [ite_eq_right h2]; exact Submodule.zero_mem _
    have hinf : ⁅derivationMonomial K (Finsupp.single a 3) a, w⁆ ∈
        W.toSubmodule ⊓ coPolyGrade K (Fin n) M (m - 2) := ⟨hmemW, hmemG⟩
    rwa [hm_min (m - 2) (by omega), Submodule.mem_bot] at hinf
  have hkill_ab : ∀ {a b : Fin n}, a ≠ b →
      ⁅derivationMonomial K (Finsupp.single a 1 + Finsupp.single b 1) b, w⁆ = 0 := by
    intro a b hab
    have hmemW := W.lie_mem (x := derivationMonomial K (Finsupp.single a 1 + Finsupp.single b 1) b)
      hwW
    have hmemG : ⁅derivationMonomial K (Finsupp.single a 1 + Finsupp.single b 1) b, w⁆ ∈
        coPolyGrade K (Fin n) M (m - 1) := by
      rw [hw_eq, lie_sum]
      refine Submodule.sum_mem _ fun β hβ ↦ ?_
      rw [lie_X_ab_pderiv_b_tmul_dMonomial hab]
      refine Submodule.sub_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
      · by_cases h1 : 1 ≤ β a
        · rw [ite_eq_left h1]
          have hdeg_sub : (β - Finsupp.single a 1).degree = m - 1 := by
            have hsub_add := Finsupp.sub_add_single_one_cancel (by omega : β a ≠ 0)
            have hdeg := congrArg Finsupp.degree hsub_add
            simp only [finsupp_degree_add, Finsupp.degree_single, hdeg_supp β hβ] at hdeg
            omega
          exact Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade hdeg_sub _)
        · rw [ite_eq_right h1]; exact Submodule.zero_mem _
      · by_cases hβb : β b = 0
        · simp [hβb]
        · have hdeg_sub : (β - Finsupp.single b 1).degree = m - 1 := by
            have hsub_add := Finsupp.sub_add_single_one_cancel hβb
            have hdeg := congrArg Finsupp.degree hsub_add
            simp only [finsupp_degree_add, Finsupp.degree_single, hdeg_supp β hβ] at hdeg
            omega
          exact Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade hdeg_sub _)
      · by_cases hβa : β a = 0
        · simp [hβa]
        · have hdeg_sub : (β - Finsupp.single a 1).degree = m - 1 := by
            have hsub_add := Finsupp.sub_add_single_one_cancel hβa
            have hdeg := congrArg Finsupp.degree hsub_add
            simp only [finsupp_degree_add, Finsupp.degree_single, hdeg_supp β hβ] at hdeg
            omega
          exact Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade hdeg_sub _)
    have hinf : ⁅derivationMonomial K (Finsupp.single a 1 + Finsupp.single b 1) b, w⁆ ∈
        W.toSubmodule ⊓ coPolyGrade K (Fin n) M (m - 1) := ⟨hmemW, hmemG⟩
    rwa [hm_min (m - 1) (by omega), Submodule.mem_bot] at hinf
  -- Equation from `t_a^2 ∂_a`: for `β ∈ g.support` and `1 ≤ β a`, `2 E_{aa} (g β) = (β a + 1) g β`.
  have heq_sq : ∀ β : Fin n →₀ ℕ, ∀ a : Fin n, 1 ≤ β a →
      (2 : K) • ⁅Matrix.single a a (1 : K), g β⁆ = ((β a + 1 : ℕ) : K) • g β := by
    intro β a hβa
    let γ := β - Finsupp.single a 1
    have hγa : γ + Finsupp.single a 1 = β := Finsupp.sub_add_single_one_cancel (by omega)
    have hcoeff := congrArg (coPolyCoeff K (Fin n) M γ) (hkill_sq a a)
    rw [map_zero, hw_eq, lie_sum, map_sum] at hcoeff
    have hterm : ∀ δ ∈ g.support,
        coPolyCoeff K (Fin n) M γ
          ⁅derivationMonomial K (Finsupp.single a 2) a,
            (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K δ) (g δ) :
              WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ =
        if δ = β then
          ((β a * (β a + 1) : ℕ) : K) • g β -
            ((2 * β a : ℕ) : K) • ⁅Matrix.single a a (1 : K), g β⁆
        else 0 := fun δ _ ↦ by
      rw [lie_X_sq_pderiv_tmul_dMonomial, X_sq_D_smul_dMonomial, map_sub, map_smul,
        coPolyCoeff_tmul_dMonomial]
      have hsub1 : δ + Finsupp.single a 1 - Finsupp.single a 2 = δ - Finsupp.single a 1 := by
        ext k; by_cases hka : k = a
        · subst hka; simp
        · simp [Ne.symm hka]
      have h2_iff : 2 ≤ (δ + Finsupp.single a 1 : Fin n →₀ ℕ) a ↔ 1 ≤ δ a := by
        simp
      have hδ_eq : δ - Finsupp.single a 1 = γ ∧ 1 ≤ δ a → δ = β := fun ⟨heq, h1⟩ ↦ by
        rw [← Finsupp.sub_add_single_one_cancel (by omega : δ a ≠ 0), heq, hγa]
      by_cases hδ1 : 1 ≤ δ a
      · rw [ite_eq_left (h2_iff.mpr hδ1), WittTensorModule.tmul_smul_left, map_smul,
          hsub1, coPolyCoeff_tmul_dMonomial]
        by_cases hδβ : δ = β
        · subst hδβ
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
          have hch : 2 * (δ a + 1).choose 2 = δ a * (δ a + 1) := by
            have := Nat.choose_two_right (δ a + 1)
            have hmul := Nat.mul_div_cancel' (Nat.even_mul_pred_self (δ a + 1)).two_dvd
            simp only [add_tsub_cancel_right] at this hmul
            rw [this, hmul, mul_comm]
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hch]
        · have hne : δ - Finsupp.single a 1 ≠ γ := fun h ↦ hδβ (hδ_eq ⟨h, hδ1⟩)
          rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hδβ, smul_zero, smul_zero, sub_self]
      · have hδ0 : δ a = 0 := by omega
        have hδne : δ ≠ β := fun h ↦ by subst h; omega
        rw [ite_eq_right (mt h2_iff.mp hδ1), WittTensorModule.tmul_zero_left, map_zero, hδ0,
          mul_zero, Nat.cast_zero, zero_smul, sub_zero, ite_eq_right hδne]
    rw [Finset.sum_congr rfl hterm] at hcoeff
    by_cases hβs : β ∈ g.support
    · rw [Finset.sum_eq_single β (fun δ _ hne ↦ ite_eq_right hne)
        (fun h ↦ absurd hβs h), ite_eq_left rfl, sub_eq_zero] at hcoeff
      have hne0 : (β a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq' : (β a : K) • ((2 : K) • ⁅Matrix.single a a (1 : K), g β⁆) =
          (β a : K) • (((β a + 1 : ℕ) : K) • g β) := by
        rw [smul_smul, smul_smul]
        have h1 : (β a : K) * 2 = ((2 * β a : ℕ) : K) := by push_cast; ring
        have h2 : (β a : K) * ((β a + 1 : ℕ) : K) = ((β a * (β a + 1) : ℕ) : K) := by
          push_cast; ring
        rw [h1, h2]
        exact hcoeff.symm
      exact smul_right_injective M hne0 heq'
    · have h0 : g β = 0 := Finsupp.notMem_support_iff.mp hβs
      rw [h0, lie_zero, smul_zero, smul_zero]
  -- Equation from `t_a^3 ∂_a`: for `β ∈ g.support`, `β a ≤ 1`.
  have hle_one : ∀ β ∈ g.support, ∀ a : Fin n, β a ≤ 1 := by
    intro β hβ a
    by_contra hgt
    have h2 : 2 ≤ β a := by omega
    let γ := β - Finsupp.single a 2
    have hγa : γ + Finsupp.single a 2 = β :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)
    have hcoeff := congrArg (coPolyCoeff K (Fin n) M γ) (hkill_cube a)
    rw [map_zero, hw_eq, lie_sum, map_sum] at hcoeff
    have hterm : ∀ δ ∈ g.support,
        coPolyCoeff K (Fin n) M γ
          ⁅derivationMonomial K (Finsupp.single a 3) a,
            (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K δ) (g δ) :
              WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ =
        if δ = β then
          (-((6 * (β a + 1).choose 3 : ℕ) : K)) • g β +
            ((6 * (β a).choose 2 : ℕ) : K) • ⁅Matrix.single a a (1 : K), g β⁆
        else 0 := fun δ _ ↦ by
      rw [lie_X_cube_pderiv_tmul_dMonomial]
      by_cases hδ2 : 2 ≤ δ a
      · rw [ite_eq_left hδ2, map_add, map_smul, map_smul, coPolyCoeff_tmul_dMonomial,
          coPolyCoeff_tmul_dMonomial]
        by_cases hδβ : δ = β
        · subst hδβ
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
        · have hne : δ - Finsupp.single a 2 ≠ γ := fun h ↦ hδβ <| by
            rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hδ2), h, hγa]
          rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hδβ, smul_zero, smul_zero, add_zero]
      · have hδne : δ ≠ β := fun h ↦ by subst h; omega
        rw [ite_eq_right hδ2, map_zero, ite_eq_right hδne]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_eq_single β (fun δ _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hβ h),
      ite_eq_left rfl] at hcoeff
    have hsq := heq_sq β a (by omega)
    -- Multiply `hcoeff` by `2` and substitute `2 E_{aa} (g β) = (β a + 1) g β`:
    -- `-2 * 6 * C(β a + 1, 3) + 6 * C(β a, 2) * (β a + 1) = (β a - 1) * β a * (β a + 1) ≠ 0`!
    have hmul2 := congrArg ((2 : K) • ·) hcoeff
    rw [smul_zero, smul_add, smul_smul, smul_comm (2 : K), hsq, smul_smul, ← add_smul] at hmul2
    have hnat_c2 : 2 * (β a).choose 2 = β a * (β a - 1) := by
      rw [Nat.choose_two_right, mul_comm 2]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (β a)).two_dvd
    have hnat_c3 : 6 * (β a + 1).choose 3 = (β a + 1) * β a * (β a - 1) := by
      have hrec : (β a + 1) * (β a).choose 2 = (β a + 1).choose 3 * 3 :=
        Nat.add_one_mul_choose_eq (β a) 2
      have hmul3 : 6 * (β a + 1).choose 3 = 2 * ((β a + 1) * (β a).choose 2) := by omega
      rw [hmul3, mul_left_comm, hnat_c2, mul_assoc]
    have hcoeff_val : (2 : K) * -((6 * (β a + 1).choose 3 : ℕ) : K) +
        ((6 * (β a).choose 2 : ℕ) : K) * ((β a + 1 : ℕ) : K) =
        (((β a + 1) * β a * (β a - 1) : ℕ) : K) := by
      have h1 : 6 * (β a).choose 2 = 3 * (β a * (β a - 1)) := by omega
      rw [hnat_c3, h1]
      push_cast
      ring
    rw [hcoeff_val] at hmul2
    have hpos : 0 < (β a + 1) * β a * (β a - 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hne0 : (((β a + 1) * β a * (β a - 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact Finsupp.mem_support_iff.mp hβ ((smul_eq_zero.mp hmul2).resolve_left hne0)
  -- Since `w ≠ 0`, pick `β ∈ g.support`; `β.degree = m ≥ 2` and `β ≤ 1` give `a ≠ b`.
  have hg_ne : g ≠ 0 := fun h0 ↦ hwne ((coPolyFinsuppEquiv K (Fin n) M).symm.injective
    (h0.trans (map_zero _).symm))
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.mpr hg_ne
  have hcard_ge2 : 2 ≤ β.support.card := by
    have hsum_le : β.degree ≤ β.support.card := by
      rw [Finsupp.degree]
      calc ∑ x ∈ β.support, β x ≤ ∑ _x ∈ β.support, 1 :=
            Finset.sum_le_sum fun x _ ↦ hle_one β hβ x
        _ = β.support.card := by simp
    rw [hdeg_supp β hβ] at hsum_le
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < β.support.card)
  have hβa : β a = 1 := le_antisymm (hle_one β hβ a)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
  have hβb : β b = 1 := le_antisymm (hle_one β hβ b)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb))
  -- Read `γ = β - single a 1` coefficient of `⁅t_a t_b ∂_b, w⁆ = 0`.
  -- Notice NO `δ ∈ g.support` can satisfy `δ - single b 1 = γ`, since that would give `δ b = 2`!
  let γ := β - Finsupp.single a 1
  have hγa : γ + Finsupp.single a 1 = β := Finsupp.sub_add_single_one_cancel (by omega)
  have hcoeff := congrArg (coPolyCoeff K (Fin n) M γ) (hkill_ab hab)
  rw [map_zero, hw_eq, lie_sum, map_sum] at hcoeff
  have hterm : ∀ δ ∈ g.support,
      coPolyCoeff K (Fin n) M γ
        ⁅derivationMonomial K (Finsupp.single a 1 + Finsupp.single b 1) b,
          (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K δ) (g δ) :
            WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ =
      if δ = β then (2 : K) • g β - ⁅Matrix.single b b (1 : K), g β⁆ else 0 := fun δ hδ ↦ by
    rw [lie_X_ab_pderiv_b_tmul_dMonomial hab, map_sub, map_add, map_smul, map_smul,
      coPolyCoeff_tmul_dMonomial, coPolyCoeff_tmul_dMonomial]
    have hne_b : δ - Finsupp.single b 1 ≠ γ := fun h ↦ by
      have hδb_ge : 1 ≤ δ b := by
        by_contra hlt
        have hδb0 : δ b = 0 := by omega
        have h1 := congrArg (fun f : Fin n →₀ ℕ ↦ f b) h
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right hab,
          γ, hδb0, hβb] at h1
        omega
      have hδ_eq : δ = γ + Finsupp.single b 1 := by
        rw [← h, Finsupp.sub_add_single_one_cancel (by omega)]
      have hδb2 : δ b = 2 := by
        rw [hδ_eq]
        simp [γ, hab, hβb]
      have := hle_one δ hδ b
      omega
    rw [ite_eq_right hne_b, smul_zero, zero_add]
    by_cases hδ1 : 1 ≤ δ a
    · rw [ite_eq_left hδ1, map_smul, coPolyCoeff_tmul_dMonomial]
      by_cases hδβ : δ = β
      · subst hδβ
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hβa, hβb]
        norm_num
      · have hne_a : δ - Finsupp.single a 1 ≠ γ := fun h ↦ hδβ <| by
          rw [← Finsupp.sub_add_single_one_cancel (by omega : δ a ≠ 0), h, hγa]
        rw [ite_eq_right hne_a, ite_eq_right hne_a, ite_eq_right hδβ, smul_zero, smul_zero,
          sub_self]
    · have hδ0 : δ a = 0 := by omega
      have hδne : δ ≠ β := fun h ↦ by subst h; omega
      rw [ite_eq_right hδ1, map_zero, hδ0, Nat.cast_zero, zero_smul, sub_zero, ite_eq_right hδne]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_eq_single β (fun δ _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hβ h),
    ite_eq_left rfl, sub_eq_zero] at hcoeff
  have hsq_b := heq_sq β b (by omega)
  rw [hβb] at hsq_b
  have h1 : ⁅Matrix.single b b (1 : K), g β⁆ = g β := by
    have h2 : (2 : K) • ⁅Matrix.single b b (1 : K), g β⁆ = (2 : K) • g β := by
      simpa [show ((1 + 1 : ℕ) : K) = (2 : K) by norm_num] using hsq_b
    exact smul_right_injective M two_ne_zero h2
  rw [h1] at hcoeff
  have hsub : (2 : K) • g β - (1 : K) • g β = 0 := by simpa [sub_eq_zero] using hcoeff
  rw [← sub_smul, show (2 : K) - 1 = 1 by ring, one_smul] at hsub
  exact Finsupp.mem_support_iff.mp hβ hsub

private lemma lie_X_single_pderiv_tmul_D {K M : Type*} [CommRing K] {n : ℕ} (p q i : Fin n)
    (v : M) [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin n) (Fin n) K) M]
    [LieModule K (Matrix (Fin n) (Fin n) K) M] :
    ⁅derivationMonomial K (Finsupp.single p 1) q,
      (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single i 1)) v :
        WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ =
      -((if i = p then (1 : K) else 0) + (if q = p then (1 : K) else 0)) •
        WittTensorModule.tmul
          (WeylAlgebra.CoPolyModule.dMonomial K
            (Finsupp.single i 1 + Finsupp.single q 1 - Finsupp.single p 1)) v +
      WittTensorModule.tmul
        (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single i 1))
        ⁅Matrix.single p q (1 : K), v⁆ := by
  rw [WittTensorModule.lie_single_tmul, mul_smul, WeylAlgebra.CoPolyModule.D_smul_dMonomial,
    WeylAlgebra.CoPolyModule.X_smul_dMonomial, WittTensorModule.tmul_neg_left,
    WittTensorModule.tmul_smul_left, neg_smul]
  congr 3
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- **Singular-vector classification theorem (`[LLZ, Theorem 3.1]` for `P_0`)**: if `M` is a
finite-dimensional irreducible `gl_n(K)`-module over an algebraically closed characteristic-zero
field `K`, and `W` is a nonzero `W_n^+`-Lie submodule of `F(P_0, M)` with `W ⊓ F_0 = ⊥`, then
`M` is isomorphic to `TauCeti.glIrreducible n (exteriorPower.fundamentalWeight r n)` for some
`1 ≤ r ≤ n`. -/
theorem exists_fundamentalWeight_of_submodule_inf_grade_zero_eq_bot {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K] {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule (Matrix (Fin n) (Fin n) K) M] [LieModule K (Matrix (Fin n) (Fin n) K) M]
    [FiniteDimensional K M] [LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) M]
    (W : LieSubmodule K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
      (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M))
    (hWne : W ≠ ⊥) (hW0 : W.toSubmodule ⊓ coPolyGrade K (Fin n) M 0 = ⊥) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧
      Nonempty (M ≃ₗ⁅K,Matrix (Fin n) (Fin n) K⁆
        TauCeti.glIrreducible n (exteriorPower.fundamentalWeight (K := K) r n)) := by
  classical
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_lie_eq_smul (K := K) (L := Matrix (Fin n) (Fin n) K)
    (M := M) ⟨1, TauCeti.one_mem_center_matrix K (Fin n)⟩
  have hW1_ne : W.toSubmodule ⊓ coPolyGrade K (Fin n) M 1 ≠ ⊥ :=
    inf_coPolyGrade_one_ne_bot_of_ne_bot_of_inf_zero_eq_bot hc W hWne hW0
  -- Identify `coPolyGrade K (Fin n) M 1 ≃ₗ[K] (Fin n → M)` to establish finite dimensionality.
  let e1 : (Fin n → M) →ₗ[K] WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M :=
    { toFun := fun v ↦ ∑ i : Fin n,
        WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single i 1)) (v i)
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, WittTensorModule.tmul_add_right, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, WittTensorModule.tmul_smul_right,
          Finset.smul_sum] }
  have he1_eq : ∀ w ∈ coPolyGrade K (Fin n) M 1,
      w = e1 (fun i ↦ coPolyCoeff K (Fin n) M (Finsupp.single i 1) w) := by
    intro w hw1
    apply (coPolyFinsuppEquiv K (Fin n) M).symm.injective
    ext α
    rw [← coPolyCoeff_eq_finsuppEquiv_symm, ← coPolyCoeff_eq_finsuppEquiv_symm]
    simp only [e1, LinearMap.coe_mk, AddHom.coe_mk, map_sum, coPolyCoeff_tmul_dMonomial]
    by_cases hdeg : α.degree = 1
    · have hne : α ≠ 0 := fun h ↦ by subst h; simp at hdeg
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hα_eq : α = Finsupp.single i 1 := by
        have hsub_add := Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
        have hdeg0 : (α - Finsupp.single i 1).degree = 0 := by
          have := congrArg Finsupp.degree hsub_add
          simp only [finsupp_degree_add, Finsupp.degree_single, hdeg] at this
          omega
        rw [Finsupp.degree_eq_zero_iff] at hdeg0
        rw [hdeg0, zero_add] at hsub_add
        exact hsub_add.symm
      subst hα_eq
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact ite_eq_right fun h ↦ hji (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) h)
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [(mem_coPolyGrade_iff.mp hw1) α hdeg]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      exact ite_eq_right fun h ↦ hdeg (by rw [← h, Finsupp.degree_single])
  have hF1_le : coPolyGrade K (Fin n) M 1 ≤ LinearMap.range e1 := fun w hw1 ↦
    ⟨fun i ↦ coPolyCoeff K (Fin n) M (Finsupp.single i 1) w, (he1_eq w hw1).symm⟩
  -- `W ⊓ F_1` is invariant under `𝔤_0 ≃ gl_n(K)`.
  have hF1_gl : ∀ (A : Matrix (Fin n) (Fin n) K),
      ∀ w ∈ coPolyGrade K (Fin n) M 1,
        ⁅(matrixToWittGeZero K (Fin n) A :
            Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)), w⁆ ∈
          coPolyGrade K (Fin n) M 1 := by
    intro A w hw1
    rw [coe_matrixToWittGeZero_apply, sum_lie]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [sum_lie]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    rw [smul_lie]
    refine Submodule.smul_mem _ _ ?_
    rw [he1_eq w hw1]
    simp only [e1, LinearMap.coe_mk, AddHom.coe_mk, lie_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [lie_X_single_pderiv_tmul_D]
    refine Submodule.add_mem _ ?_ (tmul_dMonomial_mem_coPolyGrade (Finsupp.degree_single i 1) _)
    by_cases h1 : i = p ∨ q = p
    · refine Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade ?_ _)
      have hle : Finsupp.single p 1 ≤ Finsupp.single i 1 + Finsupp.single q 1 := by
        rw [Finsupp.single_le_iff, Finsupp.add_apply]
        rcases h1 with rfl | rfl <;> simp
      have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      simp only [finsupp_degree_add, Finsupp.degree_single] at hdeg
      omega
    · push Not at h1
      rw [ite_eq_right h1.1, ite_eq_right h1.2, add_zero, neg_zero, zero_smul]
      exact Submodule.zero_mem _
  -- Equip `W1 := W ⊓ F_1` with its `gl_n(K)`-module structure.
  let W1 : Submodule K (WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M) :=
    W.toSubmodule ⊓ coPolyGrade K (Fin n) M 1
  have hW1_nt : Nontrivial W1 := (Submodule.nontrivial_iff_ne_bot).mpr hW1_ne
  have hW1_fin : FiniteDimensional K W1 := by
    have _ : Module.Finite K (LinearMap.range e1) := Module.Finite.range e1
    let inc : W1 →ₗ[K] LinearMap.range e1 :=
      { toFun := fun x ↦ ⟨x.1, hF1_le x.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.of_injective inc fun x y hxy ↦
      Subtype.ext (congrArg (fun z : LinearMap.range e1 ↦ z.1) hxy)
  let instW1Ring : LieRingModule (Matrix (Fin n) (Fin n) K) W1 :=
    { bracket := fun A x ↦
        ⟨⁅(matrixToWittGeZero K (Fin n) A :
            Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)), x.1⁆,
          ⟨W.lie_mem x.2.1, hF1_gl A x.1 x.2.2⟩⟩
      add_lie := fun A B x ↦ Subtype.ext <| by simp [map_add, add_lie]
      lie_add := fun A x y ↦ Subtype.ext <| by simp [lie_add]
      leibniz_lie := fun A B x ↦ Subtype.ext <| by
        change ⁅(matrixToWittGeZero K (Fin n) A : _), ⁅(matrixToWittGeZero K (Fin n) B : _), x.1⁆⁆ =
          ⁅(matrixToWittGeZero K (Fin n) ⁅A, B⁆ : _), x.1⁆ +
          ⁅(matrixToWittGeZero K (Fin n) B : _), ⁅(matrixToWittGeZero K (Fin n) A : _), x.1⁆⁆
        rw [LieHom.map_lie]
        exact leibniz_lie _ _ _ }
  let instW1Mod : LieModule K (Matrix (Fin n) (Fin n) K) W1 :=
    { smul_lie := fun r A x ↦ Subtype.ext <| by
        change ⁅(matrixToWittGeZero K (Fin n) (r • A) : _), x.1⁆ =
          r • ⁅(matrixToWittGeZero K (Fin n) A : _), x.1⁆
        rw [map_smul]
        exact smul_lie r (matrixToWittGeZero K (Fin n) A : _) x.1
      lie_smul := fun r A x ↦ Subtype.ext <| by
        change ⁅(matrixToWittGeZero K (Fin n) A : _), r • x.1⁆ =
          r • ⁅(matrixToWittGeZero K (Fin n) A : _), x.1⁆
        rw [lie_smul] }
  obtain ⟨μ, wsub, hwsub⟩ := TauCeti.exists_isGlHighestWeightVector (K := K) (n := Fin n) (M := W1)
  let w := wsub.1
  have hwW : w ∈ W := wsub.2.1
  have hw1 : w ∈ coPolyGrade K (Fin n) M 1 := wsub.2.2
  have hwne : w ≠ 0 := fun h0 ↦ hwsub.ne_zero (Subtype.ext h0)
  let v : Fin n → M := fun i ↦ coPolyCoeff K (Fin n) M (Finsupp.single i 1) w
  have hw_eq : w = ∑ i : Fin n,
      WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single i 1)) (v i) :=
    he1_eq w hw1
  -- Pick minimal `s : Fin n` with `v s ≠ 0`.
  have hex_s : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h; push Not at h
    apply hwne; rw [hw_eq]; exact Finset.sum_eq_zero fun i _ ↦ by rw [h i]; simp
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex_s; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let s : Fin n := S.min' hS_ne
  have hvs_ne : v s ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hv_lt_zero : ∀ k : Fin n, k < s → v k = 0 := fun k hk ↦ by
    by_contra hne
    have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
    exact not_le_of_gt hk (Finset.min'_le S k hmem)
  -- Step A: `⁅t_p ∂_q, w⁆ = 0` for `p < q` gives `⁅E_{pq}, v i⁆ = δ_{iq} v p`!
  have hupper_eq : ∀ {p q : Fin n}, p < q → ∀ i : Fin n,
      ⁅Matrix.single p q (1 : K), v i⁆ = if i = q then v p else 0 := by
    intro p q hpq i
    have hkill_pq : ⁅derivationMonomial K (Finsupp.single p 1) q, w⁆ = 0 := by
      have h0 : ⁅(matrixToWittGeZero K (Fin n) (Matrix.single p q (1 : K)) :
          Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)), w⁆ = 0 :=
        congrArg Subtype.val (hwsub.lie_single_eq_zero hpq)
      have hmat : (matrixToWittGeZero K (Fin n) (Matrix.single p q (1 : K)) :
          Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) =
          derivationMonomial K (Finsupp.single p 1) q := by
        rw [coe_matrixToWittGeZero_apply, Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro j _ hjq; simp [Ne.symm hjq]
          · intro h; exact absurd (Finset.mem_univ q) h
        · intro a _ hap
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [Ne.symm hap]
        · intro h; exact absurd (Finset.mem_univ p) h
      rwa [hmat] at h0
    have hcoeff := congrArg (coPolyCoeff K (Fin n) M (Finsupp.single i 1)) hkill_pq
    rw [map_zero, hw_eq, lie_sum, map_sum] at hcoeff
    have hterm : ∀ j : Fin n,
        coPolyCoeff K (Fin n) M (Finsupp.single i 1)
          ⁅derivationMonomial K (Finsupp.single p 1) q,
            (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single j 1))
              (v j) : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ =
        (if j = p ∧ i = q then -v p else 0) +
          (if j = i then ⁅Matrix.single p q (1 : K), v i⁆ else 0) := fun j ↦ by
      rw [lie_X_single_pderiv_tmul_D, ite_eq_right hpq.ne.symm, add_zero, map_add, map_smul,
        coPolyCoeff_tmul_dMonomial, coPolyCoeff_tmul_dMonomial]
      congr 1
      · by_cases hjp : j = p
        · subst hjp
          have hsub : Finsupp.single j 1 + Finsupp.single q 1 - Finsupp.single j 1 =
              Finsupp.single q 1 := by ext k; simp
          rw [ite_eq_left rfl, hsub, neg_smul, one_smul]
          by_cases hiq : i = q
          · subst hiq; simp
          · rw [ite_eq_right fun h ↦
              hiq (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) h).symm,
              ite_eq_right (by simp [hiq]), neg_zero]
        · rw [ite_eq_right hjp, neg_zero, zero_smul, ite_eq_right (by simp [hjp])]
      · by_cases hji : j = i
        · subst hji; simp
        · rw [ite_eq_right fun h ↦
              hji (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) h),
            ite_eq_right hji]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib] at hcoeff
    have h1 : (∑ j : Fin n, if j = p ∧ i = q then -v p else 0) = if i = q then -v p else 0 := by
      by_cases hiq : i = q
      · simp [hiq]
      · simp [hiq]
    have h2 : (∑ j : Fin n, if j = i then ⁅Matrix.single p q (1 : K), v i⁆ else 0) =
        ⁅Matrix.single p q (1 : K), v i⁆ := by simp
    rw [h1, h2] at hcoeff
    by_cases hiq : i = q
    · rw [ite_eq_left hiq] at hcoeff ⊢
      exact (neg_add_eq_zero.mp hcoeff).symm
    · rw [ite_eq_right hiq] at hcoeff ⊢
      rwa [zero_add] at hcoeff
  -- Step B: `wittPiece 1` kills `w` (since `W ⊓ F_0 = ⊥`).
  have hkill_sq : ∀ a j : Fin n, ⁅derivationMonomial K (Finsupp.single a 2) j, w⁆ = 0 := by
    intro a j
    have hmemW := W.lie_mem (x := derivationMonomial K (Finsupp.single a 2) j) hwW
    have hmem0 : ⁅derivationMonomial K (Finsupp.single a 2) j, w⁆ ∈ coPolyGrade K (Fin n) M 0 := by
      rw [hw_eq, lie_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [lie_X_sq_pderiv_tmul_dMonomial, X_sq_D_smul_dMonomial]
      refine Submodule.sub_mem _ ?_ ?_
      · by_cases h2 : 2 ≤ (Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ) a
        · rw [ite_eq_left h2, WittTensorModule.tmul_smul_left]
          refine Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade ?_ _)
          have hdeg := congrArg Finsupp.degree
            (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2))
          simp only [finsupp_degree_add, Finsupp.degree_single] at hdeg
          omega
        · rw [ite_eq_right h2, WittTensorModule.tmul_zero_left]; exact Submodule.zero_mem _
      · by_cases hia : i = a
        · subst hia
          refine Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade ?_ _)
          simp
        · simp [Finsupp.single_eq_of_ne (Ne.symm hia)]
    have hinf : ⁅derivationMonomial K (Finsupp.single a 2) j, w⁆ ∈
        W.toSubmodule ⊓ coPolyGrade K (Fin n) M 0 := ⟨hmemW, hmem0⟩
    rwa [hW0, Submodule.mem_bot] at hinf
  have hdiag_v : ∀ a : Fin n, ⁅Matrix.single a a (1 : K), v a⁆ = v a := by
    intro a
    have hcoeff := congrArg (coPolyCoeff K (Fin n) M 0) (hkill_sq a a)
    rw [map_zero, hw_eq, lie_sum, map_sum] at hcoeff
    have hterm : ∀ i : Fin n,
        coPolyCoeff K (Fin n) M 0
          ⁅derivationMonomial K (Finsupp.single a 2) a,
            (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single i 1))
              (v i) : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ =
        if i = a then (2 : K) • v a - (2 : K) • ⁅Matrix.single a a (1 : K), v a⁆ else 0 := by
      intro i
      rw [lie_X_sq_pderiv_tmul_dMonomial, X_sq_D_smul_dMonomial, map_sub, map_smul,
        coPolyCoeff_tmul_dMonomial]
      by_cases hia : i = a
      · subst hia
        have h2 : 2 ≤ (Finsupp.single i 1 + Finsupp.single i 1 : Fin n →₀ ℕ) i := by simp
        have hsub : Finsupp.single i 1 + Finsupp.single i 1 - Finsupp.single i 2 =
            (0 : Fin n →₀ ℕ) := by
          ext k; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply,
            Finsupp.zero_apply]
          split_ifs <;> omega
        rw [ite_eq_left rfl, ite_eq_left h2, hsub, WittTensorModule.tmul_smul_left, map_smul,
          coPolyCoeff_tmul_dMonomial, ite_eq_left rfl, tsub_self, ite_eq_left rfl]
        simp
      · have hnot2 : ¬ 2 ≤ (Finsupp.single i 1 + Finsupp.single a 1 : Fin n →₀ ℕ) a := by
          simp [hia]
        rw [ite_eq_right hia, ite_eq_right hnot2, WittTensorModule.tmul_zero_left, map_zero,
          Finsupp.single_apply, ite_eq_right hia, mul_zero, Nat.cast_zero, zero_smul, sub_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a),
      sub_eq_zero] at hcoeff
    exact (smul_right_injective M two_ne_zero hcoeff).symm
  -- Step C: `⁅t_k t_s ∂_k, w⁆ = 0` for `k < s` gives `⁅E_{kk}, v s⁆ = v s` (since `v k = 0`!).
  have hkill_ks : ∀ k : Fin n, k < s →
      ⁅derivationMonomial K (Finsupp.single s 1 + Finsupp.single k 1) k, w⁆ = 0 := by
    intro k hks
    have hmemW := W.lie_mem (x := derivationMonomial K (Finsupp.single s 1 + Finsupp.single k 1) k)
      hwW
    have hmem0 : ⁅derivationMonomial K (Finsupp.single s 1 + Finsupp.single k 1) k, w⁆ ∈
        coPolyGrade K (Fin n) M 0 := by
      rw [hw_eq, lie_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [lie_X_ab_pderiv_b_tmul_dMonomial hks.ne.symm]
      refine Submodule.sub_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
      · by_cases his : i = s
        · rw [his]
          have h1 : 1 ≤ (Finsupp.single s 1 : Fin n →₀ ℕ) s := by simp
          rw [ite_eq_left h1]
          refine Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade ?_ _)
          simp
        · have hnot1 : ¬ 1 ≤ (Finsupp.single i 1 : Fin n →₀ ℕ) s := by
            simp [his]
          rw [ite_eq_right hnot1]; exact Submodule.zero_mem _
      · by_cases hik : i = k
        · rw [hik]
          refine Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade ?_ _)
          simp
        · simp [hik]
      · by_cases his : i = s
        · rw [his]
          refine Submodule.smul_mem _ _ (tmul_dMonomial_mem_coPolyGrade ?_ _)
          simp
        · simp [his]
    have hinf : ⁅derivationMonomial K (Finsupp.single s 1 + Finsupp.single k 1) k, w⁆ ∈
        W.toSubmodule ⊓ coPolyGrade K (Fin n) M 0 := ⟨hmemW, hmem0⟩
    rwa [hW0, Submodule.mem_bot] at hinf
  -- Assemble `IsGlHighestWeightVector (fundamentalWeight (s.val + 1) n) (v s)`!
  have hhw_vs : TauCeti.IsGlHighestWeightVector
      (exteriorPower.fundamentalWeight (K := K) (s.val + 1) n) (v s) := by
    rw [TauCeti.isGlHighestWeightVector_iff]
    refine ⟨hvs_ne, fun k ↦ ?_, fun p q hpq ↦ ?_⟩
    · rw [exteriorPower.fundamentalWeight_apply]
      rcases lt_trichotomy k s with hlt | heq | hgt
      · rw [ite_eq_left (by omega), one_smul]
        have hcoeff := congrArg (coPolyCoeff K (Fin n) M 0) (hkill_ks k hlt)
        rw [map_zero, hw_eq, lie_sum, map_sum] at hcoeff
        have hterm : ∀ i : Fin n,
            coPolyCoeff K (Fin n) M 0
              ⁅derivationMonomial K (Finsupp.single s 1 + Finsupp.single k 1) k,
                (WittTensorModule.tmul (WeylAlgebra.CoPolyModule.dMonomial K (Finsupp.single i 1))
                  (v i) : WittTensorModule K (Fin n) (WeylAlgebra.CoPolyModule K (Fin n)) M)⁆ =
            if i = s then v s - ⁅Matrix.single k k (1 : K), v s⁆ else 0 := by
          intro i
          rw [lie_X_ab_pderiv_b_tmul_dMonomial hlt.ne.symm, map_sub, map_add, map_smul, map_smul,
            coPolyCoeff_tmul_dMonomial, coPolyCoeff_tmul_dMonomial]
          by_cases his : i = s
          · rw [his]
            have h1 : 1 ≤ (Finsupp.single s 1 : Fin n →₀ ℕ) s := by simp
            rw [ite_eq_left rfl, ite_eq_left h1, map_smul, coPolyCoeff_tmul_dMonomial, tsub_self,
              ite_eq_left rfl, Finsupp.single_eq_same, Finsupp.single_apply,
              ite_eq_right hlt.ne.symm]
            simp
          · have hnot1 : ¬ 1 ≤ (Finsupp.single i 1 : Fin n →₀ ℕ) s := by
              simp [his]
            rw [ite_eq_right his, ite_eq_right hnot1, map_zero,
              Finsupp.single_eq_of_ne (Ne.symm his), Nat.cast_zero, zero_smul, add_zero]
            by_cases hik : i = k
            · rw [hik, hv_lt_zero k hlt, lie_zero, ite_self, smul_zero, sub_self]
            · rw [Finsupp.single_eq_of_ne (Ne.symm hik), Nat.cast_zero, zero_smul, sub_self]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ s), sub_eq_zero] at hcoeff
        exact hcoeff.symm
      · rw [heq, ite_eq_left (by omega), one_smul]
        exact hdiag_v s
      · rw [ite_eq_right (by omega), zero_smul]
        have hsk : ⁅Matrix.single s k (1 : K), v k⁆ = v s := by
          simpa using hupper_eq hgt k
        rw [← hsk, leibniz_lie, hdiag_v k]
        have hbr : ⁅(Matrix.single k k (1 : K) : Matrix (Fin n) (Fin n) K),
            Matrix.single s k (1 : K)⁆ = -Matrix.single s k (1 : K) := by
          change Matrix.single k k (1 : K) * Matrix.single s k (1 : K) -
            Matrix.single s k (1 : K) * Matrix.single k k (1 : K) = -Matrix.single s k (1 : K)
          ext p q
          simp [Matrix.single_apply, ite_and, hgt.ne.symm]
        rw [hbr, neg_lie, neg_add_cancel]
    · rw [hupper_eq hpq s]
      by_cases hsq : s = q
      · subst hsq; rw [ite_eq_left rfl]; exact hv_lt_zero p hpq
      · rw [ite_eq_right hsq]
  exact ⟨s.val + 1, by omega, s.isLt,
    TauCeti.nonempty_lieModuleEquiv_glIrreducible
      (exteriorPower.isGlDominantIntegral_fundamentalWeight (K := K) (s.val + 1) n) hhw_vs⟩

end SingularVectorLemma

end Papers.arxiv_2506_18262
