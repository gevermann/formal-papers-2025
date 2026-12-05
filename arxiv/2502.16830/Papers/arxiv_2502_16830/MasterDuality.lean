module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Christiane Barz, Alba V.
   Olivares-Nadal, "Dynamic Basis Function Generation for Network Revenue Management",
   arXiv:2502.16830 (v1), https://arxiv.org/abs/2502.16830. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import «Papers».arxiv_2502_16830.SlackDecomposition

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearized Approximate Master Program Strong Duality

Primal and dual feasibility witnesses, weak duality, complementary slackness, and unconditional
strong linear programming duality (both attainment and `sInf`/`sSup` optimal-value form) between the
linearized Approximate Program `\eqref{AP}` for fixed basis parameters `β_1, ..., β_K` and its
flow-balance dual `\eqref{D}` from Section 3.4 of `arXiv:2502.16830v1` (Daniel Adelman, Christiane
Barz, and Alba V. Olivares-Nadal, *Dynamic Basis Function Generation for Network Revenue
Management*).

## Main declarations

- `Papers.«arxiv-2502.16830».exists_isAPFeasible`
- `Papers.«arxiv-2502.16830».noopDualWeight`, `noopDualWeight_self`, `noopDualWeight_of_ne`,
  `isRestrictedDualMassConserved_noopDualWeight`,
  `isRestrictedDualMassConserved_defaultInitRows_noopDualWeight`,
  `isDualMassConserved_noopDualWeight`, `isTightenedDualFeasible_defaultInitRows_noopDualWeight`,
  `isDualFeasible_noopDualWeight`, `exists_isDualFeasible`
- `Papers.«arxiv-2502.16830».isDualFeasible_congr`, `dualObj_add_psi_le_apObj`,
  `apObj_eq_psi_add_dualObj_iff`
- `Papers.«arxiv-2502.16830».exists_isLinearizedAPOptimal_and_isDualOptimal`,
  `apObj_eq_psi_add_dualObj_of_optimal`, `exists_isDualOptimal_of_isLinearizedAPOptimal`,
  `exists_isLinearizedAPOptimal_of_isDualOptimal`
- `Papers.«arxiv-2502.16830».IsLinearizedAPOptimal.apObj_eq_sInf`,
  `IsDualOptimal.dualObj_eq_sSup`, `sInf_apObj_eq_psi_add_sSup_dualObj`

## Source correspondence

Compiled source `Working_paper_version.tex` (`arXiv:2502.16830v1`):
- Section 3.4 (`\label{sec:refining}`, line 431, `\eqref{D}`, `\eqref{constraint_beta}`,
  lines 430–449): `exists_isAPFeasible`, `noopDualWeight`, `isDualFeasible_noopDualWeight`,
  `exists_isDualFeasible`, `dualObj_add_psi_le_apObj`, `apObj_eq_psi_add_dualObj_iff`,
  `exists_isLinearizedAPOptimal_and_isDualOptimal`, `apObj_eq_psi_add_dualObj_of_optimal`,
  `exists_isDualOptimal_of_isLinearizedAPOptimal`,
  `exists_isLinearizedAPOptimal_of_isDualOptimal`, `IsLinearizedAPOptimal.apObj_eq_sInf`,
  `IsDualOptimal.dualObj_eq_sSup`, `sInf_apObj_eq_psi_add_sSup_dualObj`.
- Section 7.1 (line 857): `isRestrictedDualMassConserved_defaultInitRows_noopDualWeight`,
  `isTightenedDualFeasible_defaultInitRows_noopDualWeight`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_16830

section MasterDuality

variable {ιRes ιProd : Type*} {τ K : ℕ}

/-! ### 1. Internal Standard-Form LP Encoding of `(D)` and Linearized `(AP)` -/

private abbrev DualCol [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ) :=
  Σ t : Fin τ, {p // p ∈ N.feasiblePairs t}

private abbrev PrimalVar (τ K : ℕ) := Fin τ ⊕ (Fin τ × Fin K)

private noncomputable def lpMatrix [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) : Matrix (PrimalVar τ K) (DualCol N) ℝ :=
  Matrix.of fun r col ↦
    let s := col.1
    let p := col.2.1
    match r with
    | .inl t =>
      (if s = t then (1 : ℝ) else 0) -
        (if h : s.val + 1 < τ then if (⟨s.val + 1, h⟩ : Fin τ) = t then 1 else 0 else 0)
    | .inr (t, k) =>
      (if s = t then -φ (realVec p.1) (β k) else 0) +
        (if h : s.val + 1 < τ then
          if (⟨s.val + 1, h⟩ : Fin τ) = t then expectedNextBasis N φ s p.1 p.2 (β k) else 0
        else 0)

private def lpRHS (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) : PrimalVar τ K → ℝ
  | .inl t => if t.val = 0 then 1 else 0
  | .inr (t, k) => if t.val = 0 then -φ (realVec N.cap) (β k) else 0

private noncomputable def lpCost [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ) : DualCol N → ℝ :=
  fun col ↦ -dualStepCoeff N ψ col.1 col.2.1.1 col.2.1.2

private def vecOfLam [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) : DualCol N → ℝ :=
  fun col ↦ lam col.1 col.2.1

private noncomputable def lamOfVec [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (y : DualCol N → ℝ) : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ := by
  classical
  exact fun t p ↦ if hp : p ∈ N.feasiblePairs t then y ⟨t, ⟨p, hp⟩⟩ else 0

private lemma lamOfVec_mem [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (y : DualCol N → ℝ) {t : Fin τ} {p : (ιRes → ℕ) × (ιProd → ℕ)}
    (hp : p ∈ N.feasiblePairs t) : lamOfVec N y t p = y ⟨t, ⟨p, hp⟩⟩ := by
  classical
  simp [lamOfVec, hp]

private lemma vecOfLam_lamOfVec [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (y : DualCol N → ℝ) : vecOfLam N (lamOfVec N y) = y := by
  ext ⟨t, ⟨p, hp⟩⟩; exact lamOfVec_mem N y hp

private def vecOfPrimal (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) : PrimalVar τ K → ℝ
  | .inl t => ξ t
  | .inr (t, k) => V t k

private lemma sum_dualCol_eq [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ)
    (f : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) :
    (∑ col : DualCol N, f col.1 col.2.1) = ∑ t : Fin τ, ∑ p ∈ N.feasiblePairs t, f t p := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_coe_sort (N.feasiblePairs t) (fun p ↦ f t p)

private lemma sum_shift_succ (f : Fin τ → ℝ) (t : Fin τ) :
    (∑ s : Fin τ, if h : s.val + 1 < τ then
        if (⟨s.val + 1, h⟩ : Fin τ) = t then f s else 0 else 0) =
      if ht : 0 < t.val then f ⟨t.val - 1, by omega⟩ else 0 := by
  split_ifs with ht
  · let s₀ : Fin τ := ⟨t.val - 1, by omega⟩
    have hs₀ : s₀.val + 1 < τ := by dsimp [s₀]; omega
    have hts₀ : (⟨s₀.val + 1, hs₀⟩ : Fin τ) = t := by ext; dsimp [s₀]; omega
    rw [Finset.sum_eq_single s₀]
    · simp only [hs₀, ↓reduceDIte, hts₀, ↓reduceIte]; rfl
    · intro s _ hne
      split_ifs with h1 h2
      · exfalso
        apply hne
        ext
        have hv : s.val + 1 = t.val := congrArg Fin.val h2
        dsimp [s₀]
        omega
      · rfl
      · rfl
    · intro habs; exact absurd (Finset.mem_univ s₀) habs
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with h1 h2
    · exfalso
      have hv : s.val + 1 = t.val := congrArg Fin.val h2
      omega
    · rfl
    · rfl

private lemma lpMatrix_mulVec_inl [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ) (t : Fin τ) :
    (lpMatrix N φ β *ᵥ vecOfLam N lam) (.inl t) =
      (∑ p ∈ N.feasiblePairs t, lam t p) -
        if ht : 0 < t.val then
          ∑ p ∈ N.feasiblePairs ⟨t.val - 1, by omega⟩, lam ⟨t.val - 1, by omega⟩ p else 0 := by
  simp only [Matrix.mulVec, dotProduct, lpMatrix, Matrix.of_apply, vecOfLam]
  rw [sum_dualCol_eq N (fun s p ↦
    ((if s = t then (1 : ℝ) else 0) -
      if h : s.val + 1 < τ then if (⟨s.val + 1, h⟩ : Fin τ) = t then 1 else 0 else 0) * lam s p)]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ t) h
  · have hinner : ∀ s : Fin τ,
        (∑ p ∈ N.feasiblePairs s,
          (if h : s.val + 1 < τ then if (⟨s.val + 1, h⟩ : Fin τ) = t then (1 : ℝ) else 0
            else 0) * lam s p) =
          if h : s.val + 1 < τ then
            if (⟨s.val + 1, h⟩ : Fin τ) = t then ∑ p ∈ N.feasiblePairs s, lam s p else 0
          else 0 := fun s ↦ by split_ifs <;> simp
    simp_rw [hinner]
    exact sum_shift_succ (fun s ↦ ∑ p ∈ N.feasiblePairs s, lam s p) t

private lemma lpMatrix_mulVec_inr [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ)
    (t : Fin τ) (k : Fin K) :
    (lpMatrix N φ β *ᵥ vecOfLam N lam) (.inr (t, k)) =
      -flowImbalance N φ lam t (β k) + if t.val = 0 then -φ (realVec N.cap) (β k) else 0 := by
  simp only [Matrix.mulVec, dotProduct, lpMatrix, Matrix.of_apply, vecOfLam]
  rw [sum_dualCol_eq N (fun s p ↦
    ((if s = t then -φ (realVec p.1) (β k) else 0) +
      if h : s.val + 1 < τ then
        if (⟨s.val + 1, h⟩ : Fin τ) = t then expectedNextBasis N φ s p.1 p.2 (β k) else 0
      else 0) * lam s p)]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hfirst :
      (∑ s : Fin τ, ∑ p ∈ N.feasiblePairs s,
        (if s = t then -φ (realVec p.1) (β k) else 0) * lam s p) =
        -(∑ p ∈ N.feasiblePairs t, φ (realVec p.1) (β k) * lam t p) := by
    rw [Finset.sum_eq_single t]
    · simp [Finset.sum_neg_distrib]
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ t) h
  have hsecond :
      (∑ s : Fin τ, ∑ p ∈ N.feasiblePairs s,
        (if h : s.val + 1 < τ then
          if (⟨s.val + 1, h⟩ : Fin τ) = t then expectedNextBasis N φ s p.1 p.2 (β k) else 0
        else 0) * lam s p) =
        if ht : 0 < t.val then
          ∑ p ∈ N.feasiblePairs ⟨t.val - 1, by omega⟩,
            expectedNextBasis N φ ⟨t.val - 1, by omega⟩ p.1 p.2 (β k) *
              lam ⟨t.val - 1, by omega⟩ p else 0 := by
    have hinner : ∀ s : Fin τ,
        (∑ p ∈ N.feasiblePairs s,
          (if h : s.val + 1 < τ then
            if (⟨s.val + 1, h⟩ : Fin τ) = t then expectedNextBasis N φ s p.1 p.2 (β k) else 0
          else 0) * lam s p) =
          if h : s.val + 1 < τ then
            if (⟨s.val + 1, h⟩ : Fin τ) = t then
              ∑ p ∈ N.feasiblePairs s, expectedNextBasis N φ s p.1 p.2 (β k) * lam s p else 0
          else 0 := fun s ↦ by split_ifs <;> simp
    simp_rw [hinner]
    exact sum_shift_succ
      (fun s ↦ ∑ p ∈ N.feasiblePairs s, expectedNextBasis N φ s p.1 p.2 (β k) * lam s p) t
  rw [hfirst, hsecond]
  by_cases ht : 0 < t.val
  · rw [flowImbalance_of_pos N φ lam ht (β k)]
    simp only [ht, ↓reduceDIte, ht.ne', ↓reduceIte]; ring
  · have hteq : t = 0 := Fin.ext (Nat.eq_zero_of_not_pos ht)
    subst hteq
    rw [flowImbalance_zero]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]; ring

private lemma lpMatrix_transpose_mulVec [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (ξ : Fin τ → ℝ)
    (V : Fin τ → Fin K → ℝ) (β : Fin K → ιRes → ℝ) (col : DualCol N) :
    ((lpMatrix N φ β)ᵀ *ᵥ vecOfPrimal (-ξ) (-V)) col =
      lpCost N ψ col - apSlack N ψ φ ξ V β col.1 col.2.1.1 col.2.1.2 := by
  rcases col with ⟨s, ⟨p, hp⟩⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, lpMatrix, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, vecOfPrimal, Pi.neg_apply, lpCost]
  have h1 :
      (∑ t : Fin τ,
        ((if s = t then (1 : ℝ) else 0) -
          if h : s.val + 1 < τ then if (⟨s.val + 1, h⟩ : Fin τ) = t then 1 else 0 else 0) *
          -ξ t) = -(ξ s - if h : s.val + 1 < τ then ξ ⟨s.val + 1, h⟩ else 0) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1a : (∑ t : Fin τ, (if s = t then (1 : ℝ) else 0) * -ξ t) = -ξ s := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ ht; simp [ht.symm]
      · intro habs; exact absurd (Finset.mem_univ s) habs
    have h1b :
        (∑ t : Fin τ,
          (if h : s.val + 1 < τ then if (⟨s.val + 1, h⟩ : Fin τ) = t then (1 : ℝ) else 0
            else 0) * -ξ t) = if h : s.val + 1 < τ then -ξ ⟨s.val + 1, h⟩ else 0 := by
      by_cases h : s.val + 1 < τ
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨s.val + 1, h⟩ : Fin τ)]
        · simp
        · intro t _ ht; simp [ht.symm]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp [h]
    rw [h1a, h1b]; split_ifs <;> ring
  have h2 :
      (∑ t : Fin τ, ∑ k : Fin K,
        ((if s = t then -φ (realVec p.1) (β k) else 0) +
          if h : s.val + 1 < τ then
            if (⟨s.val + 1, h⟩ : Fin τ) = t then expectedNextBasis N φ s p.1 p.2 (β k) else 0
          else 0) * -V t k) =
        (∑ k : Fin K, V s k * φ (realVec p.1) (β k)) -
          if h : s.val + 1 < τ then
            ∑ k : Fin K, V ⟨s.val + 1, h⟩ k * expectedNextBasis N φ s p.1 p.2 (β k) else 0 := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single s]
      · exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
      · intro t _ ht; simp [ht.symm]
      · intro h; exact absurd (Finset.mem_univ s) h
    · by_cases h : s.val + 1 < τ
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨s.val + 1, h⟩ : Fin τ)]
        · simp only [↓reduceIte, mul_neg, Finset.sum_neg_distrib]
          exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
        · intro t _ ht; simp [ht.symm]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp [h]
  rw [h1, h2, apSlack_expand]; ring

private lemma isPrimalFeasible_lp_iff [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) (y : DualCol N → ℝ) :
    LinearProgramming.IsPrimalFeasible (lpMatrix N φ β) (lpRHS N φ β) y ↔
      IsDualFeasible N φ β (lamOfVec N y) := by
  rw [LinearProgramming.isPrimalFeasible_iff, isDualFeasible_iff,
    isDualMassConserved_def, isRestrictedDualMassConserved_def, isDualFlowBalanced_iff]
  have hy : y = vecOfLam N (lamOfVec N y) := (vecOfLam_lamOfVec N y).symm
  constructor
  · rintro ⟨hAy, hy0⟩
    refine ⟨fun t p hp ↦ by rw [lamOfVec_mem N y hp]; exact hy0 ⟨t, ⟨p, hp⟩⟩,
      ⟨?_, fun t ht ↦ ?_⟩, fun t k ↦ ?_⟩
    · have h0 := congrFun hAy (.inl 0)
      rw [hy, lpMatrix_mulVec_inl] at h0; simpa [lpRHS] using h0
    · have ht' := congrFun hAy (.inl t)
      rw [hy, lpMatrix_mulVec_inl] at ht'
      simp only [ht, ↓reduceDIte, lpRHS, ht.ne', ↓reduceIte] at ht'; linarith
    · have htk := congrFun hAy (.inr (t, k))
      rw [hy, lpMatrix_mulVec_inr] at htk
      simp only [lpRHS] at htk; split_ifs at htk <;> linarith
  · rintro ⟨hlam0, ⟨hmass0, hmasst⟩, hfb⟩
    refine ⟨funext fun r ↦ ?_,
      fun ⟨t, ⟨p, hp⟩⟩ ↦ by simpa [lamOfVec_mem N y hp] using hlam0 t p hp⟩
    rcases r with t | ⟨t, k⟩
    · rw [hy, lpMatrix_mulVec_inl]
      by_cases ht : 0 < t.val
      · simp only [ht, ↓reduceDIte, lpRHS, ht.ne', ↓reduceIte, hmasst t ht, sub_self]
      · have ht0 : t = 0 := Fin.ext (Nat.eq_zero_of_not_pos ht)
        subst ht0; simp [lpRHS, hmass0]
    · rw [hy, lpMatrix_mulVec_inr, hfb t k]; simp [lpRHS]

private lemma isDualFeasible_lp_iff [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) :
    LinearProgramming.IsDualFeasible (lpMatrix N φ β) (lpCost N ψ) (vecOfPrimal (-ξ) (-V)) ↔
      IsAPFeasible N ψ φ ξ V β := by
  rw [LinearProgramming.isDualFeasible_iff, isAPFeasible_iff]
  constructor
  · intro h t p hp
    have hcol := h ⟨t, ⟨p, hp⟩⟩
    rw [lpMatrix_transpose_mulVec N ψ] at hcol
    dsimp only at hcol
    linarith
  · intro h ⟨t, ⟨p, hp⟩⟩
    rw [lpMatrix_transpose_mulVec N ψ]
    dsimp only
    linarith [h t p hp]

private lemma lpRHS_dotProduct_vecOfPrimal [NeZero τ]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ)
    (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ) :
    lpRHS N φ β ⬝ᵥ vecOfPrimal (-ξ) (-V) = ψ 0 (realVec N.cap) - apObj N ψ φ ξ V β := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lpRHS, vecOfPrimal,
    Pi.neg_apply, apObj_apply]
  have h1 : (∑ t : Fin τ, (if t.val = 0 then (1 : ℝ) else 0) * -ξ t) = -ξ 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t _ ht; simp [show t.val ≠ 0 from fun hv ↦ ht (Fin.ext hv)]
    · intro habs; exact absurd (Finset.mem_univ 0) habs
  have h2 :
      (∑ t : Fin τ, ∑ k : Fin K,
          (if t.val = 0 then -φ (realVec N.cap) (β k) else 0) * -V t k) =
        ∑ k : Fin K, V 0 k * φ (realVec N.cap) (β k) := by
    rw [Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · intro t _ ht; simp [show t.val ≠ 0 from fun hv ↦ ht (Fin.ext hv)]
    · intro habs; exact absurd (Finset.mem_univ 0) habs
  linarith

/-! ### 2. Primal and Dual Feasibility Witnesses -/

/-- Every NRM instance and basis collection `β` admits a feasible primal solution `(ξ, V)` to the
full Approximate Program, constructed by setting `V = 0` and backward-accumulating maximal
one-step Bellman increments in `ξ`. -/
theorem exists_isAPFeasible [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ) :
    ∃ (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ), IsAPFeasible N ψ φ ξ V β := by
  let M : Fin τ → ℝ := fun s ↦
    (N.feasiblePairs s).sup' (N.feasiblePairs_nonempty s) fun p ↦ dualStepCoeff N ψ s p.1 p.2
  let ξ : Fin τ → ℝ := fun t ↦
    ∑ s ∈ Finset.univ.filter (fun s : Fin τ ↦ t.val ≤ s.val), M s
  refine ⟨ξ, 0, isAPFeasible_iff.mpr fun t p hp ↦ ?_⟩
  rw [apSlack_expand]
  have hM : dualStepCoeff N ψ t p.1 p.2 ≤ M t :=
    Finset.le_sup' (f := fun q : (ιRes → ℕ) × (ιProd → ℕ) ↦ dualStepCoeff N ψ t q.1 q.2) hp
  have hstep : (ξ t - if h : t.val + 1 < τ then ξ ⟨t.val + 1, h⟩ else 0) = M t := by
    by_cases h : t.val + 1 < τ
    · simp only [h, ↓reduceDIte, ξ]
      have hpart :
          Finset.univ.filter (fun s : Fin τ ↦ t.val ≤ s.val) =
            insert t (Finset.univ.filter (fun s : Fin τ ↦ t.val + 1 ≤ s.val)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hpart, Finset.sum_insert (by simp)]; ring
    · simp only [h, ↓reduceDIte, ξ, sub_zero]
      have hsing : Finset.univ.filter (fun s : Fin τ ↦ t.val ≤ s.val) = {t} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; have := s.isLt; omega
      rw [hsing, Finset.sum_singleton]
  have hV1 : ∑ k : Fin K, (0 : Fin τ → Fin K → ℝ) t k * φ (realVec p.1) (β k) = 0 := by simp
  have hV2 :
      (if h : t.val + 1 < τ then
        ∑ k : Fin K, (0 : Fin τ → Fin K → ℝ) ⟨t.val + 1, h⟩ k *
          expectedNextBasis N φ t p.1 p.2 (β k) else 0) = 0 := by split_ifs <;> simp
  linarith

/-- Stationary no-action dual weight trajectory placing unit mass on `(N.cap, 0)` at every period
`t` and zero mass on all other state-action pairs. -/
noncomputable def noopDualWeight (N : NRMNetwork ιRes ιProd τ) :
    Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ := by
  classical
  exact fun _ p ↦ if p = (N.cap, 0) then 1 else 0

@[simp]
lemma noopDualWeight_self (N : NRMNetwork ιRes ιProd τ) (t : Fin τ) :
    noopDualWeight N t (N.cap, 0) = 1 := by
  classical
  simp [noopDualWeight]

lemma noopDualWeight_of_ne (N : NRMNetwork ιRes ιProd τ) (t : Fin τ)
    {p : (ιRes → ℕ) × (ιProd → ℕ)} (hp : p ≠ (N.cap, 0)) :
    noopDualWeight N t p = 0 := by
  classical
  simp [noopDualWeight, hp]

lemma noopDualWeight_nonneg (N : NRMNetwork ιRes ιProd τ) (t : Fin τ)
    (p : (ιRes → ℕ) × (ιProd → ℕ)) : 0 ≤ noopDualWeight N t p := by
  by_cases hp : p = (N.cap, 0)
  · subst hp; simp
  · rw [noopDualWeight_of_ne N t hp]

/-- On any row subset family `B` containing `(N.cap, 0)` at every period, `noopDualWeight N`
satisfies restricted dual mass conservation. -/
theorem isRestrictedDualMassConserved_noopDualWeight [NeZero τ]
    (N : NRMNetwork ιRes ιProd τ)
    {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    (hcap : ∀ t : Fin τ, (N.cap, 0) ∈ B t) :
    IsRestrictedDualMassConserved B (noopDualWeight N) := by
  have hsum_one : ∀ t : Fin τ, ∑ p ∈ B t, noopDualWeight N t p = 1 := fun t ↦ by
    rw [Finset.sum_eq_single (N.cap, 0)]
    · exact noopDualWeight_self N t
    · intro p _ hp; exact noopDualWeight_of_ne N t hp
    · intro habs; exact absurd (hcap t) habs
  rw [isRestrictedDualMassConserved_def]
  exact ⟨hsum_one 0, fun t _ ↦ (hsum_one t).trans (hsum_one _).symm⟩

/-- The stationary no-action trajectory `noopDualWeight N` satisfies restricted dual mass
conservation on the initial row-generation sets `defaultInitRows N`. -/
theorem isRestrictedDualMassConserved_defaultInitRows_noopDualWeight
    [NeZero τ] [Fintype ιRes] [Fintype ιProd] (N : NRMNetwork ιRes ιProd τ) :
    IsRestrictedDualMassConserved (defaultInitRows N) (noopDualWeight N) :=
  isRestrictedDualMassConserved_noopDualWeight N (cap_zero_mem_defaultInitRows N)

/-- The stationary no-action trajectory `noopDualWeight N` satisfies full dual mass conservation on
`N.feasiblePairs`. -/
theorem isDualMassConserved_noopDualWeight [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) : IsDualMassConserved N (noopDualWeight N) := by
  rw [isDualMassConserved_def]
  exact isRestrictedDualMassConserved_noopDualWeight N N.cap_zero_mem_feasiblePairs

/-- On any row subset family `B` containing `(N.cap, 0)` at every period, `noopDualWeight N` has
zero restricted flow imbalance for every basis parameter `β₀`. -/
theorem restrictedFlowImbalance_noopDualWeight_eq_zero [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ)
    {B : Fin τ → Finset ((ιRes → ℕ) × (ιProd → ℕ))}
    (hcap : ∀ t : Fin τ, (N.cap, 0) ∈ B t)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (t : Fin τ) (β₀ : ιRes → ℝ) :
    restrictedFlowImbalance N B φ (noopDualWeight N) t β₀ = 0 := by
  have hcur : ∀ s : Fin τ, ∑ p ∈ B s, φ (realVec p.1) β₀ * noopDualWeight N s p =
      φ (realVec N.cap) β₀ := fun s ↦ by
    rw [Finset.sum_eq_single (N.cap, 0)]
    · simp
    · intro p _ hp; rw [noopDualWeight_of_ne N s hp, mul_zero]
    · intro habs; exact absurd (hcap s) habs
  rw [restrictedFlowImbalance_def]
  split_ifs with ht
  · have hnext :
        ∑ p ∈ B ⟨t.val - 1, by omega⟩,
            expectedNextBasis N φ ⟨t.val - 1, by omega⟩ p.1 p.2 β₀ *
              noopDualWeight N ⟨t.val - 1, by omega⟩ p = φ (realVec N.cap) β₀ := by
      rw [Finset.sum_eq_single (N.cap, 0)]
      · rw [noopDualWeight_self, mul_one, expectedNextBasis_def]
        simp only [N.postSaleState_zero, ← Finset.sum_mul, ← add_mul,
          N.sum_arrivalProb_add_noArrivalProb, one_mul]
      · intro p _ hp; rw [noopDualWeight_of_ne N _ hp, mul_zero]
      · intro habs; exact absurd (hcap _) habs
    rw [hcur t, hnext, sub_self]
  · rw [hcur t, sub_self]

/-- Together with zero monotonicity multipliers `mu = 0`, `noopDualWeight N` is feasible for the
tightened dual on `defaultInitRows N` for any monotonicity subset family `Bmu` and basis `β`. -/
theorem isTightenedDualFeasible_defaultInitRows_noopDualWeight
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (Bmu : Fin τ → Finset (ιRes × (ιRes → ℕ)))
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ) :
    IsTightenedDualFeasible N (defaultInitRows N) Bmu φ β (noopDualWeight N) 0 := by
  rw [isTightenedDualFeasible_iff]
  refine ⟨fun t p _ ↦ noopDualWeight_nonneg N t p, by simp,
    isRestrictedDualMassConserved_defaultInitRows_noopDualWeight N, fun t k ↦ ?_⟩
  simp [adjustedFlowImbalance_def,
    restrictedFlowImbalance_noopDualWeight_eq_zero N (cap_zero_mem_defaultInitRows N)]

/-- The stationary no-action trajectory `noopDualWeight N` is dual feasible on `N.feasiblePairs`
for every basis collection `β`. -/
theorem isDualFeasible_noopDualWeight [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) :
    IsDualFeasible N φ β (noopDualWeight N) := by
  rw [isDualFeasible_iff]
  refine ⟨fun t p _ ↦ noopDualWeight_nonneg N t p, isDualMassConserved_noopDualWeight N,
    isDualFlowBalanced_iff.mpr fun t k ↦ ?_⟩
  rw [flowImbalance_def]
  exact restrictedFlowImbalance_noopDualWeight_eq_zero N N.cap_zero_mem_feasiblePairs φ t (β k)

/-- Every NRM instance and basis collection `β` admits a feasible dual solution `lam`. -/
theorem exists_isDualFeasible [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ)
    (β : Fin K → ιRes → ℝ) :
    ∃ lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ, IsDualFeasible N φ β lam :=
  ⟨noopDualWeight N, isDualFeasible_noopDualWeight N φ β⟩

/-! ### 3. Weak Duality, Complementary Slackness, and Strong Duality -/

/-- Dual feasibility depends on `lam` only through its values on `N.feasiblePairs`. -/
theorem isDualFeasible_congr [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ}
    {β : Fin K → ιRes → ℝ}
    {lam₁ lam₂ : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (heq : ∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, lam₁ t p = lam₂ t p) :
    IsDualFeasible N φ β lam₁ ↔ IsDualFeasible N φ β lam₂ := by
  have hsum : ∀ t : Fin τ,
      ∑ p ∈ N.feasiblePairs t, lam₁ t p = ∑ p ∈ N.feasiblePairs t, lam₂ t p :=
    fun t ↦ Finset.sum_congr rfl fun p hp ↦ heq t p hp
  simp only [isDualFeasible_iff, isDualMassConserved_def, isRestrictedDualMassConserved_def,
    isDualFlowBalanced_iff]
  refine and_congr
    (forall_congr' fun t ↦ forall_congr' fun p ↦ imp_congr_right fun hp ↦ by rw [heq t p hp])
    (and_congr ?_ (forall_congr' fun t ↦ forall_congr' fun k ↦ by
      rw [flowImbalance_congr N φ heq t (β k)]))
  rw [hsum 0]
  exact and_congr Iff.rfl (forall_congr' fun t ↦ forall_congr' fun _ ↦ by rw [hsum t, hsum _])

/-- Weak LP duality between linearized `(AP)` and `(D)`: for any primal-feasible `(ξ, V)` and
dual-feasible `lam`, `ψ 0 (realVec N.cap) + dualObj N ψ lam ≤ apObj N ψ φ ξ V β`. -/
theorem dualObj_add_psi_le_apObj [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ : Fin τ → ℝ}
    {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hP : IsAPFeasible N ψ φ ξ V β) (hD : IsDualFeasible N φ β lam) :
    ψ 0 (realVec N.cap) + dualObj N ψ lam ≤ apObj N ψ φ ξ V β := by
  rw [isAPFeasible_def] at hP
  obtain ⟨hlam0, hmass, hfb⟩ := isDualFeasible_iff.mp hD
  rw [isDualMassConserved_def] at hmass
  rw [dualObj_def, ← restrictedDualObj_def]
  refine restrictedDualObj_add_psi_le_apObj hP hlam0 hmass fun t k ↦ ?_
  simpa [← flowImbalance_def] using isDualFlowBalanced_iff.mp hfb t k

/-- Complementary slackness characterization of zero duality gap between linearized `(AP)` and
`(D)`. -/
theorem apObj_eq_psi_add_dualObj_iff [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {ξ : Fin τ → ℝ}
    {V : Fin τ → Fin K → ℝ} {β : Fin K → ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hP : IsAPFeasible N ψ φ ξ V β) (hD : IsDualFeasible N φ β lam) :
    apObj N ψ φ ξ V β = ψ 0 (realVec N.cap) + dualObj N ψ lam ↔
      ∀ t : Fin τ, ∀ p ∈ N.feasiblePairs t, lam t p * apSlack N ψ φ ξ V β t p.1 p.2 = 0 := by
  rw [isAPFeasible_def] at hP
  obtain ⟨hlam0, hmass, hfb⟩ := isDualFeasible_iff.mp hD
  rw [isDualMassConserved_def] at hmass
  have hP' : IsTightenedAPFeasible N N.feasiblePairs (fun _ ↦ ∅) ψ 0 φ ξ V β :=
    isTightenedAPFeasible_iff.mpr ⟨hP, by simp⟩
  have hD' : IsTightenedDualFeasible N N.feasiblePairs (fun _ ↦ ∅) φ β lam 0 :=
    isTightenedDualFeasible_iff.mpr ⟨hlam0, by simp, hmass, fun t k ↦ by
      simpa [adjustedFlowImbalance_def, ← flowImbalance_def] using
        isDualFlowBalanced_iff.mp hfb t k⟩
  rw [dualObj_def, ← restrictedDualObj_def]
  simpa using apObj_eq_psi_add_tightenedDualObj_iff hP' hD'

/-- Unconditional strong LP duality and simultaneous primal-dual attainment for linearized `(AP)`
and `(D)`: for every NRM network `N`, baseline `ψ`, basis family `φ`, and parameters `β`, there
exist primal-optimal `(ξ, V)` and dual-optimal `lam` attaining zero duality gap. -/
theorem exists_isLinearizedAPOptimal_and_isDualOptimal
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ) :
    ∃ (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ)
      (lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ),
      IsLinearizedAPOptimal N ψ φ β ξ V ∧
        IsDualOptimal N ψ φ β lam ∧
        apObj N ψ φ ξ V β = ψ 0 (realVec N.cap) + dualObj N ψ lam := by
  obtain ⟨ξ₀, V₀, hAP₀⟩ := exists_isAPFeasible N ψ φ β
  have hP : ∃ y, LinearProgramming.IsPrimalFeasible (lpMatrix N φ β) (lpRHS N φ β) y :=
    ⟨vecOfLam N (noopDualWeight N),
      (isPrimalFeasible_lp_iff N φ β _).mpr
        ((isDualFeasible_congr fun t p hp ↦ lamOfVec_mem N _ hp).mpr
          (isDualFeasible_noopDualWeight N φ β))⟩
  have hD : ∃ z, LinearProgramming.IsDualFeasible (lpMatrix N φ β) (lpCost N ψ) z :=
    ⟨vecOfPrimal (-ξ₀) (-V₀), (isDualFeasible_lp_iff N ψ φ β ξ₀ V₀).mpr hAP₀⟩
  obtain ⟨y, z, hyOpt, hzOpt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  let ξ : Fin τ → ℝ := fun t ↦ -z (.inl t)
  let V : Fin τ → Fin K → ℝ := fun t k ↦ -z (.inr (t, k))
  have hz_eq : z = vecOfPrimal (-ξ) (-V) := by
    ext r; rcases r with t | ⟨t, k⟩ <;> simp [vecOfPrimal, ξ, V]
  have hyFeas : IsDualFeasible N φ β (lamOfVec N y) :=
    (isPrimalFeasible_lp_iff N φ β y).mp (LinearProgramming.isPrimalOptimal_iff.mp hyOpt).1
  have hzFeas : IsAPFeasible N ψ φ ξ V β := by
    have hzD := (LinearProgramming.isDualOptimal_iff.mp hzOpt).1
    rw [hz_eq] at hzD
    exact (isDualFeasible_lp_iff N ψ φ β ξ V).mp hzD
  have hcost : lpCost N ψ ⬝ᵥ y = -dualObj N ψ (lamOfVec N y) := by
    rw [dualObj_def, ← sum_dualCol_eq N
      (fun t p ↦ lamOfVec N y t p * dualStepCoeff N ψ t p.1 p.2)]
    simp only [dotProduct, lpCost]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ⟨t, ⟨p, hp⟩⟩ _ ↦ by rw [lamOfVec_mem N y hp]; ring
  rw [hz_eq, lpRHS_dotProduct_vecOfPrimal, hcost] at hEq
  have hGap : apObj N ψ φ ξ V β = ψ 0 (realVec N.cap) + dualObj N ψ (lamOfVec N y) := by linarith
  refine ⟨ξ, V, lamOfVec N y, isLinearizedAPOptimal_iff.mpr ⟨hzFeas, fun ξ' V' hAP' ↦ ?_⟩,
    isDualOptimal_iff.mpr ⟨hyFeas, fun lam' hD' ↦ ?_⟩, hGap⟩
  · linarith [dualObj_add_psi_le_apObj hAP' hyFeas]
  · linarith [dualObj_add_psi_le_apObj hzFeas hD']

/-- Any primal-optimal `(ξ, V)` of linearized `(AP)` and any dual-optimal `lam` of `(D)` satisfy
strong duality `apObj N ψ φ ξ V β = ψ 0 (realVec N.cap) + dualObj N ψ lam`. -/
theorem apObj_eq_psi_add_dualObj_of_optimal [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ}
    {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hP : IsLinearizedAPOptimal N ψ φ β ξ V) (hD : IsDualOptimal N ψ φ β lam) :
    apObj N ψ φ ξ V β = ψ 0 (realVec N.cap) + dualObj N ψ lam := by
  obtain ⟨ξ₀, V₀, lam₀, hP₀, hD₀, hEq₀⟩ :=
    exists_isLinearizedAPOptimal_and_isDualOptimal N ψ φ β
  rw [isLinearizedAPOptimal_iff] at hP hP₀
  rw [isDualOptimal_iff] at hD hD₀
  have h1 : apObj N ψ φ ξ V β = apObj N ψ φ ξ₀ V₀ β :=
    le_antisymm (hP.2 ξ₀ V₀ hP₀.1) (hP₀.2 ξ V hP.1)
  have h2 : dualObj N ψ lam = dualObj N ψ lam₀ :=
    le_antisymm (hD₀.2 lam hD.1) (hD.2 lam₀ hD₀.1)
  linarith

/-- Every primal-optimal solution `(ξ, V)` of linearized `(AP)` admits a dual-optimal `lam` with
zero duality gap. -/
theorem exists_isDualOptimal_of_isLinearizedAPOptimal
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ}
    {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ}
    (hP : IsLinearizedAPOptimal N ψ φ β ξ V) :
    ∃ lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ,
      IsDualOptimal N ψ φ β lam ∧
        apObj N ψ φ ξ V β = ψ 0 (realVec N.cap) + dualObj N ψ lam := by
  obtain ⟨_, _, lam, _, hD, -⟩ := exists_isLinearizedAPOptimal_and_isDualOptimal N ψ φ β
  exact ⟨lam, hD, apObj_eq_psi_add_dualObj_of_optimal hP hD⟩

/-- Every dual-optimal solution `lam` of `(D)` admits a primal-optimal `(ξ, V)` of linearized
`(AP)` with zero duality gap. -/
theorem exists_isLinearizedAPOptimal_of_isDualOptimal
    [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hD : IsDualOptimal N ψ φ β lam) :
    ∃ (ξ : Fin τ → ℝ) (V : Fin τ → Fin K → ℝ),
      IsLinearizedAPOptimal N ψ φ β ξ V ∧
        apObj N ψ φ ξ V β = ψ 0 (realVec N.cap) + dualObj N ψ lam := by
  obtain ⟨ξ, V, _, hP, _, -⟩ := exists_isLinearizedAPOptimal_and_isDualOptimal N ψ φ β
  exact ⟨ξ, V, hP, apObj_eq_psi_add_dualObj_of_optimal hP hD⟩

/-- The objective value of any optimal primal solution `(ξ, V)` of linearized `(AP)` equals the
infimum of `apObj` over all feasible primal pairs. -/
theorem IsLinearizedAPOptimal.apObj_eq_sInf [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ}
    {ξ : Fin τ → ℝ} {V : Fin τ → Fin K → ℝ}
    (hP : IsLinearizedAPOptimal N ψ φ β ξ V) :
    apObj N ψ φ ξ V β =
      sInf {z : ℝ | ∃ ξ' V', IsAPFeasible N ψ φ ξ' V' β ∧ apObj N ψ φ ξ' V' β = z} := by
  rw [isLinearizedAPOptimal_iff] at hP
  exact (show IsLeast {z : ℝ | ∃ ξ' V', IsAPFeasible N ψ φ ξ' V' β ∧ apObj N ψ φ ξ' V' β = z}
      (apObj N ψ φ ξ V β) from
    ⟨⟨ξ, V, hP.1, rfl⟩, by rintro _ ⟨ξ', V', h', rfl⟩; exact hP.2 ξ' V' h'⟩).csInf_eq.symm

/-- The objective value of any optimal dual solution `lam` of `(D)` equals the supremum of
`dualObj` over all feasible dual multipliers. -/
theorem IsDualOptimal.dualObj_eq_sSup [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    {N : NRMNetwork ιRes ιProd τ} {ψ : Fin τ → (ιRes → ℝ) → ℝ}
    {φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ} {β : Fin K → ιRes → ℝ}
    {lam : Fin τ → (ιRes → ℕ) × (ιProd → ℕ) → ℝ}
    (hD : IsDualOptimal N ψ φ β lam) :
    dualObj N ψ lam =
      sSup {w : ℝ | ∃ lam', IsDualFeasible N φ β lam' ∧ dualObj N ψ lam' = w} := by
  rw [isDualOptimal_iff] at hD
  exact (show IsGreatest {w : ℝ | ∃ lam', IsDualFeasible N φ β lam' ∧ dualObj N ψ lam' = w}
      (dualObj N ψ lam) from
    ⟨⟨lam, hD.1, rfl⟩, by rintro _ ⟨lam', h', rfl⟩; exact hD.2 lam' h'⟩).csSup_eq.symm

/-- Optimal-value strong duality (`sInf`/`sSup` form) between linearized `(AP)` and `(D)`. -/
theorem sInf_apObj_eq_psi_add_sSup_dualObj [NeZero τ] [Fintype ιRes] [Fintype ιProd]
    (N : NRMNetwork ιRes ιProd τ) (ψ : Fin τ → (ιRes → ℝ) → ℝ)
    (φ : (ιRes → ℝ) → (ιRes → ℝ) → ℝ) (β : Fin K → ιRes → ℝ) :
    sInf {z : ℝ | ∃ ξ V, IsAPFeasible N ψ φ ξ V β ∧ apObj N ψ φ ξ V β = z} =
      ψ 0 (realVec N.cap) +
        sSup {w : ℝ | ∃ lam, IsDualFeasible N φ β lam ∧ dualObj N ψ lam = w} := by
  obtain ⟨ξ, V, lam, hP, hD, hEq⟩ :=
    exists_isLinearizedAPOptimal_and_isDualOptimal N ψ φ β
  rw [← hP.apObj_eq_sInf, ← hD.dualObj_eq_sSup, hEq]

end MasterDuality

end Papers.arxiv_2502_16830
