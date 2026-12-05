module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2503_16239.GDOIDefs

import Mathlib.Analysis.Analytic.Polynomial

/-!
# Algebraic Properties of Generalized Double Operator Integrals

This module formalizes Section 3.2 of Shih-Yu Chang, *Generalized Double Operator Integrals:
Finite Dimensions* (`arXiv:2503.16239v1`), establishing the linear independence, algebra
homomorphism, and jet-quotient isomorphism properties of `gdoi`:

1. **Linear independence of spectral factor operators (Lemma 1)**:
   the elementary two-sided multiplication operators
   `Y ↦ spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂` (indexed by
   `lam₁ ∈ eigFinset X₁`, `lam₂ ∈ eigFinset X₂`, `q₁ < nilpotencyClass (spectralNilp X₁ lam₁)`,
   `q₂ < nilpotencyClass (spectralNilp X₂ lam₂)`) are `ℂ`-linearly independent in
   `Module.End ℂ (Matrix ι ι ℂ)` (`linearIndependent_spectralFactorOp`). At a fixed matrix `Y`,
   the family is linearly independent on every `(lam₁, lam₂)` sector whose top-degree product
   `spectralFactor X₁ lam₁ (m₁ - 1) * Y * spectralFactor X₂ lam₂ (m₂ - 1) ≠ 0`
   (`spectralFactor_eval_coeff_eq_zero`), whereas arbitrary `Y ≠ 0` can fail fixed-`Y` independence
   when `Y` annihilates some sector (`counterexample_lemma_ind_fixed_Y`).
2. **Algebra homomorphism property (Lemma 2)**:
   `gdoiLinearMap` sends linear combinations of symbols analytic on `eigFinset X₁ × eigFinset X₂`
   to linear combinations of operators (`gdoiLinearMap_linear_comb`) and sends pointwise products
   `β * γ` to operator compositions (`gdoiLinearMap_mul_eq_comp`).
3. **Jet spaces and quotient algebra isomorphism (Theorem 3)**:
   on the subalgebra `AnalyticBivarSubalgebra D` of functions analytic on an open set `D ⊆ ℂ × ℂ`
   containing `eigFinset X₁ × eigFinset X₂`, the vanishing jet ideal `jetVanishingIdeal X₁ X₂ D`
   induces the canonical `ℂ`-algebra isomorphism `gdoiJetQuotientAlgEquiv` and linear equivalence
   `gdoiJetQuotientLinearEquiv` onto the range of `gdoiAnalyticAlgHom` (corresponding to
   `S_{X₁,X₂}(D)`). We also establish bivariate Hermite polynomial canonical representatives
   (`exists_poly_bivarPartialDeriv_eq`) and the quotient transition surjections
   (`jetQuotientSurjMap`) correcting Eq. (`eq7: telescope func`).

## Main declarations

* `Papers.arxiv_2503_16239.SpectralIndex`, `Papers.arxiv_2503_16239.spectralFactorOp`,
  `Papers.arxiv_2503_16239.linearIndependent_spectralFactorOp`,
  `Papers.arxiv_2503_16239.spectralFactor_eval_coeff_eq_zero`,
  `Papers.arxiv_2503_16239.counterexample_lemma_ind_fixed_Y`: Lemma 1.
* `Papers.arxiv_2503_16239.gdoiLinearMap_linear_comb`,
  `Papers.arxiv_2503_16239.gdoiLinearMap_mul_eq_comp`: Lemma 2.
* `Papers.arxiv_2503_16239.AnalyticBivarSubalgebra`,
  `Papers.arxiv_2503_16239.jetVanishingIdeal`,
  `Papers.arxiv_2503_16239.gdoiAnalyticAlgHom`,
  `Papers.arxiv_2503_16239.gdoiJetQuotientAlgEquiv`,
  `Papers.arxiv_2503_16239.gdoiJetQuotientLinearEquiv`,
  `Papers.arxiv_2503_16239.exists_poly_bivarPartialDeriv_eq`,
  `Papers.arxiv_2503_16239.jetQuotientSurjMap`,
  `Papers.arxiv_2503_16239.jetVanishingIdealInf`,
  `Papers.arxiv_2503_16239.jetVanishingIdealInf_eq_bot_of_origin`,
  `Papers.arxiv_2503_16239.counterexample_telescope_quotient`:
  Theorem 3 and canonical polynomial representatives.

## Source correspondence

* `SpecialCase_and_DOI_v6.tex`:
  - Lemma 1 (`\label{lma: ind of Proj and Nilp}`, lines 379–428):
    `Papers.arxiv_2503_16239.linearIndependent_spectralFactorOp`,
    `Papers.arxiv_2503_16239.spectralFactor_eval_coeff_eq_zero`,
    `Papers.arxiv_2503_16239.counterexample_lemma_ind_fixed_Y`.
  - Lemma 2 (`\label{lma: GDOI linear homomorphism}`, lines 459–557):
    `Papers.arxiv_2503_16239.gdoiLinearMap_linear_comb`,
    `Papers.arxiv_2503_16239.gdoiLinearMap_mul_eq_comp`.
  - Equations `eq1: telescope func`–`eq8: telescope func` and Theorem 3
    (`\label{thm: GDOI algebraic properties}`, lines 561–697):
    `Papers.arxiv_2503_16239.AnalyticBivarSubalgebra`,
    `Papers.arxiv_2503_16239.jetVanishingIdeal`,
    `Papers.arxiv_2503_16239.gdoiAnalyticAlgHom`,
    `Papers.arxiv_2503_16239.gdoiJetQuotientAlgEquiv`,
    `Papers.arxiv_2503_16239.gdoiJetQuotientLinearEquiv`,
    `Papers.arxiv_2503_16239.exists_poly_bivarPartialDeriv_eq`,
    `Papers.arxiv_2503_16239.jetQuotientSurjMap`,
    `Papers.arxiv_2503_16239.jetVanishingIdealInf`,
    `Papers.arxiv_2503_16239.counterexample_telescope_quotient`.

## Formalization Notes

* Lemma 1 (`\label{lma: ind of Proj and Nilp}`, lines 379–428): the fixed-`Y` statement asserts
  linear independence of `{P₁ Y P₂, P₁ Y N₂^{q₂}, N₁^{q₁} Y P₂, N₁^{q₁} Y N₂^{q₂}}` for any
  single nonzero matrix `Y ≠ 0`. That fails when `Y` annihilates some `(lam₁, lam₂)` sector, e.g.
  `X₁ = X₂ = diag(0, 1)` and `Y = Matrix.single 0 0 1` (`counterexample_lemma_ind_fixed_Y`).
  In the operator space `Module.End ℂ (Matrix ι ι ℂ)` (`linearIndependent_spectralFactorOp`), and
  at any fixed `Y` for every `(lam₁, lam₂)` sector satisfying
  `spectralFactor X₁ lam₁ (m₁ - 1) * Y * spectralFactor X₂ lam₂ (m₂ - 1) ≠ 0`, linear
  independence holds unconditionally.
* Equations (`eq7: telescope func`) and item 3 of lines 644–654: for quotient spaces
  `Q_m = O(D) ⧸ N_m`, increasing the jet order `m ≤ m'` makes `N_{m'} ⊆ N_m` shrink, giving
  canonical quotient surjections `Q_{m'} →ₐ Q_m` (`jetQuotientSurjMap`) with nontrivial kernel
  rather than inclusions `Q_m ⊆ Q_{m'}`; moreover, `N_{∞,∞} = {0}` on `ℂ × ℂ`
  (`jetVanishingIdealInf_eq_bot_of_origin`), so `Q_{∞,∞} ≅ O(ℂ × ℂ)` is nontrivial and separates
  distinct constants (`counterexample_telescope_quotient`), rather than containing only one class.
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix
open scoped BigOperators

/-! ### 1. Lemma 1: Linear Independence of Spectral Factor Operators -/

section LinearIndependence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Valid spectral-factor index quadruple `(lam₁, lam₂, q₁, q₂)` for `(X₁, X₂)`. -/
@[ext]
structure SpectralIndex (X₁ X₂ : Matrix ι ι ℂ) : Type where
  /-- First eigenvalue `lam₁ ∈ eigFinset X₁`. -/
  lam₁ : ℂ
  /-- Second eigenvalue `lam₂ ∈ eigFinset X₂`. -/
  lam₂ : ℂ
  /-- Left nilpotent order `q₁ < nilpotencyClass (spectralNilp X₁ lam₁)`. -/
  q₁ : ℕ
  /-- Right nilpotent order `q₂ < nilpotencyClass (spectralNilp X₂ lam₂)`. -/
  q₂ : ℕ
  /-- Membership of `lam₁` in `eigFinset X₁`. -/
  lam₁_mem : lam₁ ∈ eigFinset X₁
  /-- Membership of `lam₂` in `eigFinset X₂`. -/
  lam₂_mem : lam₂ ∈ eigFinset X₂
  /-- Strict nilpotency bound `q₁ < nilpotencyClass (spectralNilp X₁ lam₁)`. -/
  q₁_lt : q₁ < nilpotencyClass (spectralNilp X₁ lam₁)
  /-- Strict nilpotency bound `q₂ < nilpotencyClass (spectralNilp X₂ lam₂)`. -/
  q₂_lt : q₂ < nilpotencyClass (spectralNilp X₂ lam₂)

/-- Definitional subtype equivalence for `Papers.arxiv_2503_16239.SpectralIndex`. -/
def spectralIndexEquivSubtype (X₁ X₂ : Matrix ι ι ℂ) :
    SpectralIndex X₁ X₂ ≃
      {p : (ℂ × ℂ) × (ℕ × ℕ) //
        p.1.1 ∈ eigFinset X₁ ∧ p.1.2 ∈ eigFinset X₂ ∧
          p.2.1 < nilpotencyClass (spectralNilp X₁ p.1.1) ∧
          p.2.2 < nilpotencyClass (spectralNilp X₂ p.1.2)} where
  toFun s := ⟨((s.lam₁, s.lam₂), (s.q₁, s.q₂)), s.lam₁_mem, s.lam₂_mem, s.q₁_lt, s.q₂_lt⟩
  invFun p := ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩; rfl

/-- Elementary operator `Y ↦ spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂`
acting on `Matrix ι ι ℂ`. -/
noncomputable def spectralFactorOp (X₁ X₂ : Matrix ι ι ℂ) (lam₁ lam₂ : ℂ) (q₁ q₂ : ℕ) :
    Module.End ℂ (Matrix ι ι ℂ) where
  toFun Y := spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂
  map_add' Y₁ Y₂ := by simp only [mul_add, add_mul]
  map_smul' c Y := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

@[simp, grind =]
theorem spectralFactorOp_apply (X₁ X₂ : Matrix ι ι ℂ) (lam₁ lam₂ : ℂ) (q₁ q₂ : ℕ)
    (Y : Matrix ι ι ℂ) :
    spectralFactorOp X₁ X₂ lam₁ lam₂ q₁ q₂ Y =
      spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂ := rfl

/-- Canonical finiteness instance for `Papers.arxiv_2503_16239.SpectralIndex`. -/
@[instance_reducible]
noncomputable instance instSpectralIndexFintype (X₁ X₂ : Matrix ι ι ℂ) :
    Fintype (SpectralIndex X₁ X₂) := by
  classical
  let big : Finset ((ℂ × ℂ) × (ℕ × ℕ)) :=
    (eigFinset X₁ ×ˢ eigFinset X₂) ×ˢ
      (Finset.range (Fintype.card ι + 1) ×ˢ Finset.range (Fintype.card ι + 1))
  let filt : Finset ((ℂ × ℂ) × (ℕ × ℕ)) :=
    big.filter fun p ↦ p.2.1 < nilpotencyClass (spectralNilp X₁ p.1.1) ∧
      p.2.2 < nilpotencyClass (spectralNilp X₂ p.1.2)
  let e : SpectralIndex X₁ X₂ ≃ {p // p ∈ filt} :=
    { toFun := fun s ↦ ⟨((s.lam₁, s.lam₂), (s.q₁, s.q₂)), by
        simp only [filt, big, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨s.lam₁_mem, s.lam₂_mem⟩,
          s.q₁_lt.trans_le ((nilpotencyClass_spectralNilp_le_card X₁ _).trans (Nat.le_succ _)),
          s.q₂_lt.trans_le ((nilpotencyClass_spectralNilp_le_card X₂ _).trans (Nat.le_succ _))⟩,
          s.q₁_lt, s.q₂_lt⟩⟩
      invFun := fun p ↦ ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2,
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1).1,
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2).1).1).2,
        (Finset.mem_filter.mp p.2).2.1, (Finset.mem_filter.mp p.2).2.2⟩
      left_inv := fun s ↦ by cases s; rfl
      right_inv := fun p ↦ by rcases p with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩; rfl }
  exact Fintype.ofEquiv {p // p ∈ filt} e.symm

private lemma sum_spectralIndex_eq {M : Type*} [AddCommMonoid M]
    (X₁ X₂ : Matrix ι ι ℂ) (F : ℂ → ℂ → ℕ → ℕ → M) :
    (∑ idx : SpectralIndex X₁ X₂, F idx.lam₁ idx.lam₂ idx.q₁ idx.q₂) =
      ∑ μ₁ ∈ eigFinset X₁, ∑ μ₂ ∈ eigFinset X₂,
        ∑ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ μ₁)),
        ∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ μ₂)),
          F μ₁ μ₂ r₁ r₂ := by
  symm
  let S : Finset ((μ₁ : ℂ) × (μ₂ : ℂ) × (r₁ : ℕ) × ℕ) :=
    (eigFinset X₁).sigma fun μ₁ ↦ (eigFinset X₂).sigma fun μ₂ ↦
      (Finset.range (nilpotencyClass (spectralNilp X₁ μ₁))).sigma fun _ ↦
        Finset.range (nilpotencyClass (spectralNilp X₂ μ₂))
  have hS :
      (∑ μ₁ ∈ eigFinset X₁, ∑ μ₂ ∈ eigFinset X₂,
        ∑ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ μ₁)),
        ∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ μ₂)),
          F μ₁ μ₂ r₁ r₂) =
      ∑ p ∈ S, F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [S, Finset.sum_sigma']
  rw [hS]
  refine Finset.sum_bij'
    (fun s hs ↦ (⟨s.1, s.2.1, s.2.2.1, s.2.2.2,
      (Finset.mem_sigma.mp hs).1,
      (Finset.mem_sigma.mp (Finset.mem_sigma.mp hs).2).1,
      Finset.mem_range.mp (Finset.mem_sigma.mp
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp hs).2).2).1,
      Finset.mem_range.mp (Finset.mem_sigma.mp
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp hs).2).2).2⟩ : SpectralIndex X₁ X₂))
    (fun idx _ ↦ ⟨idx.lam₁, idx.lam₂, idx.q₁, idx.q₂⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun idx _ ↦ by
      simp only [S, Finset.mem_sigma, Finset.mem_range]
      exact ⟨idx.lam₁_mem, idx.lam₂_mem, idx.q₁_lt, idx.q₂_lt⟩)
    (fun s _ ↦ rfl)
    (fun idx _ ↦ by cases idx; rfl)
    (fun _ _ ↦ rfl)

omit [DecidableEq ι] in
private lemma exists_mul_right_mul_ne_zero {A B : Matrix ι ι ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ Y : Matrix ι ι ℂ, A * Y * B ≠ 0 := by
  classical
  have hAe : ∃ i k, A i k ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext fun i k ↦ h i k)
  have hBe : ∃ l j, B l j ≠ 0 := by
    by_contra! h
    exact hB (Matrix.ext fun l j ↦ h l j)
  obtain ⟨i, k, hik⟩ := hAe
  obtain ⟨l, j, hlj⟩ := hBe
  refine ⟨Matrix.single k l (1 : ℂ), ?_⟩
  intro hz
  have hcomp := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hz
  have hval : (A * Matrix.single k l (1 : ℂ) * B) i j = A i k * B l j := by
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk
        simp [hrk.symm]
      · intro hkmem
        exact absurd (Finset.mem_univ k) hkmem
    · intro r _ hrl
      have hs : ∑ x : ι, A i x * (if k = x ∧ l = r then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [hrl.symm]
      rw [hs, zero_mul]
    · intro hlmem
      exact absurd (Finset.mem_univ l) hlmem
  rw [hval] at hcomp
  exact mul_ne_zero hik hlj (by simpa using hcomp)

private lemma spectralFactor_sandwich_mul (X₁ X₂ Y : Matrix ι ι ℂ)
    (lam₁ μ₁ μ₂ lam₂ : ℂ) (a r₁ r₂ b : ℕ) :
    spectralFactor X₁ lam₁ a * (spectralFactor X₁ μ₁ r₁ * Y * spectralFactor X₂ μ₂ r₂) *
        spectralFactor X₂ lam₂ b =
      (if lam₁ = μ₁ then spectralFactor X₁ lam₁ (a + r₁) else 0) * Y *
        (if μ₂ = lam₂ then spectralFactor X₂ μ₂ (r₂ + b) else 0) := by
  calc
    spectralFactor X₁ lam₁ a * (spectralFactor X₁ μ₁ r₁ * Y * spectralFactor X₂ μ₂ r₂) *
        spectralFactor X₂ lam₂ b
        = (spectralFactor X₁ lam₁ a * spectralFactor X₁ μ₁ r₁) * Y *
            (spectralFactor X₂ μ₂ r₂ * spectralFactor X₂ lam₂ b) := by simp only [mul_assoc]
    _ = (if lam₁ = μ₁ then spectralFactor X₁ lam₁ (a + r₁) else 0) * Y *
          (if μ₂ = lam₂ then spectralFactor X₂ μ₂ (r₂ + b) else 0) := by
          rw [spectralFactor_mul_spectralFactor, spectralFactor_mul_spectralFactor]

private lemma spectralFactor_left_top_mul_eval_right_top
    {X₁ X₂ Y : Matrix ι ι ℂ} {lam₁ lam₂ : ℂ} (h₁ : lam₁ ∈ eigFinset X₁) (h₂ : lam₂ ∈ eigFinset X₂)
    (c : ℂ → ℂ → ℕ → ℕ → ℂ)
    (hsum : (∑ μ₁ ∈ eigFinset X₁, ∑ μ₂ ∈ eigFinset X₂,
        ∑ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ μ₁)),
        ∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ μ₂)),
          c μ₁ μ₂ r₁ r₂ • (spectralFactor X₁ μ₁ r₁ * Y * spectralFactor X₂ μ₂ r₂)) = 0)
    (q₁ q₂ : ℕ) (hq₁ : q₁ < nilpotencyClass (spectralNilp X₁ lam₁))
    (hq₂ : q₂ < nilpotencyClass (spectralNilp X₂ lam₂))
    (hrec : ∀ p₁ < q₁, c lam₁ lam₂ p₁ q₂ = 0)
    (hrec2 : ∀ p₁ ≤ q₁, ∀ p₂ < q₂, c lam₁ lam₂ p₁ p₂ = 0)
    (htop : spectralFactor X₁ lam₁ (nilpotencyClass (spectralNilp X₁ lam₁) - 1) * Y *
        spectralFactor X₂ lam₂ (nilpotencyClass (spectralNilp X₂ lam₂) - 1) ≠ 0) :
    c lam₁ lam₂ q₁ q₂ = 0 := by
  let m₁ := nilpotencyClass (spectralNilp X₁ lam₁)
  let m₂ := nilpotencyClass (spectralNilp X₂ lam₂)
  let a := m₁ - 1 - q₁
  let b := m₂ - 1 - q₂
  have hmul :
      spectralFactor X₁ lam₁ a *
        (∑ μ₁ ∈ eigFinset X₁, ∑ μ₂ ∈ eigFinset X₂,
          ∑ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ μ₁)),
          ∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ μ₂)),
            c μ₁ μ₂ r₁ r₂ • (spectralFactor X₁ μ₁ r₁ * Y * spectralFactor X₂ μ₂ r₂)) *
        spectralFactor X₂ lam₂ b = 0 := by
    rw [hsum, mul_zero, zero_mul]
  rw [Finset.mul_sum, Finset.sum_mul] at hmul
  have houter :
      (∑ μ₁ ∈ eigFinset X₁,
        spectralFactor X₁ lam₁ a *
          (∑ μ₂ ∈ eigFinset X₂,
            ∑ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ μ₁)),
            ∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ μ₂)),
              c μ₁ μ₂ r₁ r₂ • (spectralFactor X₁ μ₁ r₁ * Y * spectralFactor X₂ μ₂ r₂)) *
          spectralFactor X₂ lam₂ b) =
        c lam₁ lam₂ q₁ q₂ •
          (spectralFactor X₁ lam₁ (m₁ - 1) * Y * spectralFactor X₂ lam₂ (m₂ - 1)) := by
    rw [Finset.sum_eq_single lam₁]
    · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single lam₂]
      · rw [Finset.mul_sum, Finset.sum_mul]
        have hr1 :
            ∀ r₁ ∈ Finset.range m₁, r₁ ≠ q₁ →
              spectralFactor X₁ lam₁ a *
                (∑ r₂ ∈ Finset.range m₂,
                  c lam₁ lam₂ r₁ r₂ • (spectralFactor X₁ lam₁ r₁ * Y * spectralFactor X₂ lam₂ r₂)) *
                spectralFactor X₂ lam₂ b = 0 := by
          intro r₁ _ hr₁q
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
          rw [mul_smul_comm, smul_mul_assoc, spectralFactor_sandwich_mul, ite_eq_left rfl,
            ite_eq_left rfl]
          rcases lt_or_gt_of_ne hr₁q with hlt | hgt
          · have hge : m₂ ≤ r₂ + b ∨ r₂ < q₂ ∨ r₂ = q₂ := by
              rcases lt_trichotomy r₂ q₂ with hlt2 | rfl | hgt2
              · exact Or.inr (Or.inl hlt2)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl (by omega)
            rcases hge with hge | hr2lt | rfl
            · rw [spectralFactor_eq_zero_of_nilpotencyClass_le X₂ lam₂ hge, mul_zero, smul_zero]
            · rw [hrec2 r₁ hlt.le r₂ hr2lt, zero_smul]
            · rw [hrec r₁ hlt, zero_smul]
          · have hge : m₁ ≤ a + r₁ := by omega
            rw [spectralFactor_eq_zero_of_nilpotencyClass_le X₁ lam₁ hge, zero_mul, zero_mul,
              smul_zero]
        rw [Finset.sum_eq_single q₁ hr1 (fun hq1n ↦ absurd (Finset.mem_range.mpr hq₁) hq1n)]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single q₂]
        · rw [mul_smul_comm, smul_mul_assoc, spectralFactor_sandwich_mul, ite_eq_left rfl,
            ite_eq_left rfl, show a + q₁ = m₁ - 1 by omega, show q₂ + b = m₂ - 1 by omega]
        · intro r₂ _ hr₂q
          rcases lt_or_gt_of_ne hr₂q with hlt | hgt
          · rw [hrec2 q₁ le_rfl r₂ hlt, zero_smul, mul_zero, zero_mul]
          · have hge : m₂ ≤ r₂ + b := by omega
            rw [mul_smul_comm, smul_mul_assoc, spectralFactor_sandwich_mul, ite_eq_left rfl,
              ite_eq_left rfl, spectralFactor_eq_zero_of_nilpotencyClass_le X₂ lam₂ hge, mul_zero,
              smul_zero]
        · intro hq2n
          exact absurd (Finset.mem_range.mpr hq₂) hq2n
      · intro μ₂ _ hne₂
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, spectralFactor_sandwich_mul, ite_eq_right hne₂,
          mul_zero, smul_zero]
      · intro h2n
        exact absurd h₂ h2n
    · intro μ₁ _ hne₁
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun μ₂ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, spectralFactor_sandwich_mul, ite_eq_right hne₁.symm,
        zero_mul, zero_mul, smul_zero]
    · intro h1n
      exact absurd h₁ h1n
  rw [houter] at hmul
  exact (smul_eq_zero.mp hmul).resolve_right htop

/-- Local linear independence at a fixed matrix `Y`: if a linear combination of the spectral factor
terms `spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂` vanishes, then
`c lam₁ lam₂ q₁ q₂ = 0` on every `(lam₁, lam₂)` sector whose top-degree product
`spectralFactor X₁ lam₁ (m₁ - 1) * Y * spectralFactor X₂ lam₂ (m₂ - 1)` is nonzero. -/
theorem spectralFactor_eval_coeff_eq_zero (X₁ X₂ Y : Matrix ι ι ℂ) (c : ℂ → ℂ → ℕ → ℕ → ℂ)
    (hsum : (∑ μ₁ ∈ eigFinset X₁, ∑ μ₂ ∈ eigFinset X₂,
        ∑ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ μ₁)),
        ∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ μ₂)),
          c μ₁ μ₂ r₁ r₂ • (spectralFactor X₁ μ₁ r₁ * Y * spectralFactor X₂ μ₂ r₂)) = 0)
    {lam₁ lam₂ : ℂ} (h₁ : lam₁ ∈ eigFinset X₁) (h₂ : lam₂ ∈ eigFinset X₂)
    (htop : spectralFactor X₁ lam₁ (nilpotencyClass (spectralNilp X₁ lam₁) - 1) * Y *
        spectralFactor X₂ lam₂ (nilpotencyClass (spectralNilp X₂ lam₂) - 1) ≠ 0) :
    ∀ q₁ < nilpotencyClass (spectralNilp X₁ lam₁),
      ∀ q₂ < nilpotencyClass (spectralNilp X₂ lam₂), c lam₁ lam₂ q₁ q₂ = 0 := by
  intro q₁ hq₁ q₂ hq₂
  induction q₁ using Nat.strong_induction_on generalizing q₂ with
  | ind q₁ ih₁ =>
    induction q₂ using Nat.strong_induction_on with
    | ind q₂ ih₂ =>
      refine spectralFactor_left_top_mul_eval_right_top h₁ h₂ c hsum q₁ q₂ hq₁ hq₂
        (fun p₁ hp₁ ↦ ih₁ p₁ hp₁ (hp₁.trans hq₁) q₂ hq₂)
        (fun p₁ hp₁ p₂ hp₂ ↦ by
          rcases lt_or_eq_of_le hp₁ with hlt | rfl
          · exact ih₁ p₁ hlt (hlt.trans hq₁) p₂ (hp₂.trans hq₂)
          · exact ih₂ p₂ hp₂ (hp₂.trans hq₂))
        htop

/-- Lemma 1 (`\label{lma: ind of Proj and Nilp}`, operator formulation): the family of elementary
operators `spectralFactorOp X₁ X₂ p.lam₁ p.lam₂ p.q₁ p.q₂ : Module.End ℂ (Matrix ι ι ℂ)` indexed
by `p : SpectralIndex X₁ X₂` is `ℂ`-linearly independent. -/
theorem linearIndependent_spectralFactorOp (X₁ X₂ : Matrix ι ι ℂ) :
    LinearIndependent ℂ (fun p : SpectralIndex X₁ X₂ ↦
      spectralFactorOp X₁ X₂ p.lam₁ p.lam₂ p.q₁ p.q₂) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  rcases p with ⟨lam₁, lam₂, q₁, q₂, h₁, h₂, hq₁, hq₂⟩
  let c : ℂ → ℂ → ℕ → ℕ → ℂ := fun μ₁ μ₂ r₁ r₂ ↦
    if h : μ₁ ∈ eigFinset X₁ ∧ μ₂ ∈ eigFinset X₂ ∧
        r₁ < nilpotencyClass (spectralNilp X₁ μ₁) ∧ r₂ < nilpotencyClass (spectralNilp X₂ μ₂) then
      g ⟨μ₁, μ₂, r₁, r₂, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    else 0
  have hev : ∀ Y : Matrix ι ι ℂ,
      (∑ μ₁ ∈ eigFinset X₁, ∑ μ₂ ∈ eigFinset X₂,
        ∑ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ μ₁)),
        ∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ μ₂)),
          c μ₁ μ₂ r₁ r₂ • (spectralFactor X₁ μ₁ r₁ * Y * spectralFactor X₂ μ₂ r₂)) = 0 := by
    intro Y
    have hap := LinearMap.congr_fun hg Y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, spectralFactorOp_apply,
      LinearMap.zero_apply] at hap
    have hrewrite :
        (∑ μ₁ ∈ eigFinset X₁, ∑ μ₂ ∈ eigFinset X₂,
          ∑ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ μ₁)),
          ∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ μ₂)),
            c μ₁ μ₂ r₁ r₂ • (spectralFactor X₁ μ₁ r₁ * Y * spectralFactor X₂ μ₂ r₂)) =
          ∑ idx : SpectralIndex X₁ X₂,
            g idx • (spectralFactor X₁ idx.lam₁ idx.q₁ * Y *
              spectralFactor X₂ idx.lam₂ idx.q₂) := by
      rw [← sum_spectralIndex_eq X₁ X₂
        (fun μ₁ μ₂ r₁ r₂ ↦ c μ₁ μ₂ r₁ r₂ •
          (spectralFactor X₁ μ₁ r₁ * Y * spectralFactor X₂ μ₂ r₂))]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have hc : c idx.lam₁ idx.lam₂ idx.q₁ idx.q₂ = g idx := by
        dsimp only [c]
        rw [dite_eq_left ⟨idx.lam₁_mem, idx.lam₂_mem, idx.q₁_lt, idx.q₂_lt⟩]
      rw [hc]
    rw [hrewrite, hap]
  have hnon : Nonempty ι := by
    have ⟨v, _, hv⟩ := (mem_eigFinset_iff_hasEigenvalue.mp h₁).exists_hasEigenvector
    exact ⟨Classical.choose (Function.ne_iff.mp hv)⟩
  have hm₁ : 1 ≤ nilpotencyClass (spectralNilp X₁ lam₁) :=
    one_le_nilpotencyClass_spectralNilp X₁ lam₁
  have hm₂ : 1 ≤ nilpotencyClass (spectralNilp X₂ lam₂) :=
    one_le_nilpotencyClass_spectralNilp X₂ lam₂
  have hA : spectralFactor X₁ lam₁ (nilpotencyClass (spectralNilp X₁ lam₁) - 1) ≠ 0 :=
    spectralFactor_ne_zero_of_lt_nilpotencyClass h₁ (Nat.sub_lt hm₁ one_pos)
  have hB : spectralFactor X₂ lam₂ (nilpotencyClass (spectralNilp X₂ lam₂) - 1) ≠ 0 :=
    spectralFactor_ne_zero_of_lt_nilpotencyClass h₂ (Nat.sub_lt hm₂ one_pos)
  obtain ⟨Y, hY⟩ := exists_mul_right_mul_ne_zero hA hB
  have hc0 := spectralFactor_eval_coeff_eq_zero X₁ X₂ Y c (hev Y) h₁ h₂ hY q₁ hq₁ q₂ hq₂
  simpa [c, h₁, h₂, hq₁, hq₂] using hc0

/-- Counterexample showing that fixed-`Y` linear independence in Lemma 1 fails for general `Y ≠
0`: taking
`X₁ = X₂ = diagonal ![0, 1]` and `Y = Matrix.single 0 0 1`, we have `Y ≠ 0` yet
`spectralFactor X₁ 1 0 * Y * spectralFactor X₂ 1 0 = 0`. -/
theorem counterexample_lemma_ind_fixed_Y :
    ∃ (X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ),
      Y ≠ 0 ∧ (1 : ℂ) ∈ eigFinset X₁ ∧ (1 : ℂ) ∈ eigFinset X₂ ∧
      spectralFactor X₁ 1 0 * Y * spectralFactor X₂ 1 0 = 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  have heig : eigFinset X = {0, 1} := by
    ext z
    rw [mem_eigFinset_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det, Finset.mem_insert, Finset.mem_singleton]
    simp only [X, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, isUnit_iff_ne_zero, not_not, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_zero, sub_zero, mul_eq_zero, sub_eq_zero]
  have hX1 : (1 : ℂ) ∈ eigFinset X := by rw [heig]; simp
  have hP1 : spectralProj X 1 = X := by
    have hXH : X.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X]
    have hss := semisimplePart_eq_self_of_isHermitian hXH
    rw [semisimplePart_def, heig, Finset.sum_pair (by norm_num), zero_smul, one_smul, zero_add]
      at hss
    exact hss
  refine ⟨X, X, Y, ?_, hX1, hX1, ?_⟩
  · intro hY0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hY0
    simp [Y, Matrix.single] at h00
  · rw [spectralFactor_zero, hP1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Matrix.single]

end LinearIndependence

/-! ### 2. Lemma 2: Algebra Homomorphism Property -/

section Homomorphism

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linearity of `gdoiLinearMap` for symbols jointly analytic at `eigFinset X₁ × eigFinset X₂`
(`eq1-1: lma: GDOI linear homomorphism`). -/
theorem gdoiLinearMap_linear_comb (X₁ X₂ : Matrix ι ι ℂ) (c₁ c₂ : ℂ) {β₁ β₂ : ℂ × ℂ → ℂ}
    (h₁ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, AnalyticAt ℂ β₁ (lam₁, lam₂))
    (h₂ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, AnalyticAt ℂ β₂ (lam₁, lam₂)) :
    gdoiLinearMap (fun p ↦ c₁ * β₁ p + c₂ * β₂ p) X₁ X₂ =
      c₁ • gdoiLinearMap β₁ X₁ X₂ + c₂ • gdoiLinearMap β₂ X₁ X₂ := by
  ext Y i j
  simp only [LinearMap.add_apply, LinearMap.smul_apply, gdoiLinearMap_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hsum :
      gdoi (fun p ↦ c₁ * β₁ p + c₂ * β₂ p) X₁ X₂ Y =
        c₁ • gdoi β₁ X₁ X₂ Y + c₂ • gdoi β₂ X₁ X₂ Y := by
    rw [gdoi_def, gdoi_def, gdoi_def]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lam₁ hlam₁ ↦ Finset.sum_congr rfl fun lam₂ hlam₂ ↦
      Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [bivarPartialDeriv_linear_comb (h₁ lam₁ hlam₁ lam₂ hlam₂) (h₂ lam₁ hlam₁ lam₂ hlam₂),
      add_div, add_smul, smul_smul, smul_smul, mul_div_assoc', mul_div_assoc']
  exact congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hsum

omit [Fintype ι] [DecidableEq ι] in
private lemma leibniz_double_sum_factor {M : Type*} [AddCommMonoid M]
    (m₁ m₂ : ℕ) (f : ℕ → ℕ → ℕ → ℕ → M) :
    (∑ q₁ ∈ Finset.range m₁, ∑ q₂ ∈ Finset.range m₂,
      ∑ k₁ ∈ Finset.range (q₁ + 1), ∑ k₂ ∈ Finset.range (q₂ + 1),
        f k₁ (q₁ - k₁) k₂ (q₂ - k₂)) =
      ∑ k₁ ∈ Finset.range m₁, ∑ k₂ ∈ Finset.range m₂,
        ∑ r₁ ∈ Finset.range (m₁ - k₁), ∑ r₂ ∈ Finset.range (m₂ - k₂),
          f k₁ r₁ k₂ r₂ := by
  have hswap :
      (∑ q₁ ∈ Finset.range m₁, ∑ q₂ ∈ Finset.range m₂,
        ∑ k₁ ∈ Finset.range (q₁ + 1), ∑ k₂ ∈ Finset.range (q₂ + 1),
          f k₁ (q₁ - k₁) k₂ (q₂ - k₂)) =
      (∑ q₁ ∈ Finset.range m₁, ∑ k₁ ∈ Finset.range (q₁ + 1),
        ∑ q₂ ∈ Finset.range m₂, ∑ k₂ ∈ Finset.range (q₂ + 1),
          f k₁ (q₁ - k₁) k₂ (q₂ - k₂)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h1d :
      ∀ {n : ℕ} (g : ℕ → ℕ → M),
        (∑ q ∈ Finset.range n, ∑ k ∈ Finset.range (q + 1), g k (q - k)) =
          ∑ k ∈ Finset.range n, ∑ r ∈ Finset.range (n - k), g k r := by
    intro n g
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun p ↦ ⟨p.1 + p.2, p.1⟩)
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      exact ⟨by omega, by omega⟩
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      exact ⟨by omega, by omega⟩
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rcases p with ⟨q, k⟩; dsimp only at hp
      ext
      · simp only; omega
      · simp
    · rcases p with ⟨k, r⟩
      ext <;> simp
  rw [hswap]
  have hstep1 :=
    h1d (n := m₁) (fun k₁ r₁ ↦ ∑ q₂ ∈ Finset.range m₂, ∑ k₂ ∈ Finset.range (q₂ + 1),
      f k₁ r₁ k₂ (q₂ - k₂))
  rw [hstep1]
  have hstep2 :
      (∑ k₁ ∈ Finset.range m₁, ∑ r₁ ∈ Finset.range (m₁ - k₁),
        ∑ q₂ ∈ Finset.range m₂, ∑ k₂ ∈ Finset.range (q₂ + 1), f k₁ r₁ k₂ (q₂ - k₂)) =
      ∑ k₁ ∈ Finset.range m₁, ∑ r₁ ∈ Finset.range (m₁ - k₁),
        ∑ k₂ ∈ Finset.range m₂, ∑ r₂ ∈ Finset.range (m₂ - k₂), f k₁ r₁ k₂ r₂ :=
    Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦
      h1d (n := m₂) (fun k₂ r₂ ↦ f k₁ r₁ k₂ r₂)
  rw [hstep2]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_comm]

/-- Multiplicativity of `gdoiLinearMap` (`eq1-2: lma: GDOI linear homomorphism`):
for bivariate symbols `β, γ` analytic on `eigFinset X₁ × eigFinset X₂`,
`gdoiLinearMap (fun p ↦ β p * γ p) X₁ X₂ = (gdoiLinearMap β X₁ X₂).comp (gdoiLinearMap γ X₁ X₂)`. -/
theorem gdoiLinearMap_mul_eq_comp (X₁ X₂ : Matrix ι ι ℂ) {β γ : ℂ × ℂ → ℂ}
    (hβ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, AnalyticAt ℂ β (lam₁, lam₂))
    (hγ : ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂, AnalyticAt ℂ γ (lam₁, lam₂)) :
    gdoiLinearMap (fun p ↦ β p * γ p) X₁ X₂ =
      (gdoiLinearMap β X₁ X₂).comp (gdoiLinearMap γ X₁ X₂) := by
  ext Y i j
  change gdoi (fun p ↦ β p * γ p) X₁ X₂ Y i j = gdoi β X₁ X₂ (gdoi γ X₁ X₂ Y) i j
  refine congrArg (fun M : Matrix ι ι ℂ ↦ M i j) ?_
  rw [gdoi_def, gdoi_def]
  have hcomp_inner :
      ∀ (lam₁ : ℂ) (hl₁ : lam₁ ∈ eigFinset X₁) (lam₂ : ℂ) (hl₂ : lam₂ ∈ eigFinset X₂)
        (k₁ : ℕ) (_ : k₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)))
        (k₂ : ℕ) (_ : k₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂))),
        spectralFactor X₁ lam₁ k₁ * gdoi γ X₁ X₂ Y * spectralFactor X₂ lam₂ k₂ =
          ∑ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁) - k₁),
          ∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂) - k₂),
            (bivarPartialDeriv r₁ r₂ γ lam₁ lam₂ /
              ((r₁.factorial : ℂ) * (r₂.factorial : ℂ))) •
              (spectralFactor X₁ lam₁ (k₁ + r₁) * Y * spectralFactor X₂ lam₂ (k₂ + r₂)) := by
    intro lam₁ hl₁ lam₂ hl₂ k₁ _ k₂ _
    rw [gdoi_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_eq_single lam₁]
    · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single lam₂]
      · rw [Finset.mul_sum, Finset.sum_mul]
        have hdrop₁ :
            ∀ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
              r₁ ∉ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁) - k₁) →
              spectralFactor X₁ lam₁ k₁ *
                (∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
                  (bivarPartialDeriv r₁ r₂ γ lam₁ lam₂ /
                    ((r₁.factorial : ℂ) * (r₂.factorial : ℂ))) •
                    (spectralFactor X₁ lam₁ r₁ * Y * spectralFactor X₂ lam₂ r₂)) *
                spectralFactor X₂ lam₂ k₂ = 0 := by
          intro r₁ _ hr₁
          have hge : nilpotencyClass (spectralNilp X₁ lam₁) ≤ k₁ + r₁ := by
            rw [Finset.mem_range, not_lt] at hr₁; omega
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
          rw [mul_smul_comm, smul_mul_assoc, spectralFactor_sandwich_mul, ite_eq_left rfl,
            spectralFactor_eq_zero_of_nilpotencyClass_le X₁ lam₁ hge, zero_mul, zero_mul,
            smul_zero]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) hdrop₁]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        have hdrop₂ :
            ∀ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
              r₂ ∉ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂) - k₂) →
              spectralFactor X₁ lam₁ k₁ *
                ((bivarPartialDeriv r₁ r₂ γ lam₁ lam₂ /
                  ((r₁.factorial : ℂ) * (r₂.factorial : ℂ))) •
                  (spectralFactor X₁ lam₁ r₁ * Y * spectralFactor X₂ lam₂ r₂)) *
                spectralFactor X₂ lam₂ k₂ = 0 := by
          intro r₂ _ hr₂
          have hge : nilpotencyClass (spectralNilp X₂ lam₂) ≤ r₂ + k₂ := by
            rw [Finset.mem_range, not_lt] at hr₂; omega
          rw [mul_smul_comm, smul_mul_assoc, spectralFactor_sandwich_mul, ite_eq_left rfl,
            ite_eq_left rfl, spectralFactor_eq_zero_of_nilpotencyClass_le X₂ lam₂ hge, mul_zero,
            smul_zero]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) hdrop₂]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, spectralFactor_sandwich_mul, ite_eq_left rfl,
          ite_eq_left rfl, add_comm r₂ k₂]
      · intro μ₂ _ hne₂
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, spectralFactor_sandwich_mul, ite_eq_right hne₂,
          mul_zero, smul_zero]
      · intro hn; exact absurd hl₂ hn
    · intro μ₁ _ hne₁
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun μ₂ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, spectralFactor_sandwich_mul, ite_eq_right hne₁.symm,
        zero_mul, zero_mul, smul_zero]
    · intro hn; exact absurd hl₁ hn
  rw [eq_comm]
  have hstep :
      (∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ k₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ k₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
          (bivarPartialDeriv k₁ k₂ β lam₁ lam₂ /
            ((k₁.factorial : ℂ) * (k₂.factorial : ℂ))) •
            (spectralFactor X₁ lam₁ k₁ * gdoi γ X₁ X₂ Y * spectralFactor X₂ lam₂ k₂)) =
      ∑ lam₁ ∈ eigFinset X₁, ∑ lam₂ ∈ eigFinset X₂,
        ∑ k₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁)),
        ∑ k₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂)),
          ∑ r₁ ∈ Finset.range (nilpotencyClass (spectralNilp X₁ lam₁) - k₁),
          ∑ r₂ ∈ Finset.range (nilpotencyClass (spectralNilp X₂ lam₂) - k₂),
            ((bivarPartialDeriv k₁ k₂ β lam₁ lam₂ /
                ((k₁.factorial : ℂ) * (k₂.factorial : ℂ))) *
              (bivarPartialDeriv r₁ r₂ γ lam₁ lam₂ /
                ((r₁.factorial : ℂ) * (r₂.factorial : ℂ)))) •
              (spectralFactor X₁ lam₁ (k₁ + r₁) * Y * spectralFactor X₂ lam₂ (k₂ + r₂)) := by
    refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦
      Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [hcomp_inner lam₁ hl₁ lam₂ hl₂ k₁ hk₁ k₂ hk₂, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [smul_smul]
  rw [hstep]
  refine Finset.sum_congr rfl fun lam₁ hl₁ ↦ Finset.sum_congr rfl fun lam₂ hl₂ ↦ ?_
  let m₁ := nilpotencyClass (spectralNilp X₁ lam₁)
  let m₂ := nilpotencyClass (spectralNilp X₂ lam₂)
  let f (k₁ r₁ k₂ r₂ : ℕ) : Matrix ι ι ℂ :=
    ((bivarPartialDeriv k₁ k₂ β lam₁ lam₂ / ((k₁.factorial : ℂ) * (k₂.factorial : ℂ))) *
      (bivarPartialDeriv r₁ r₂ γ lam₁ lam₂ / ((r₁.factorial : ℂ) * (r₂.factorial : ℂ)))) •
      (spectralFactor X₁ lam₁ (k₁ + r₁) * Y * spectralFactor X₂ lam₂ (k₂ + r₂))
  symm
  calc
    (∑ q₁ ∈ Finset.range m₁, ∑ q₂ ∈ Finset.range m₂,
        (bivarPartialDeriv q₁ q₂ (fun p ↦ β p * γ p) lam₁ lam₂ /
          ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))) •
          (spectralFactor X₁ lam₁ q₁ * Y * spectralFactor X₂ lam₂ q₂))
      = ∑ q₁ ∈ Finset.range m₁, ∑ q₂ ∈ Finset.range m₂,
          ∑ k₁ ∈ Finset.range (q₁ + 1), ∑ k₂ ∈ Finset.range (q₂ + 1),
            f k₁ (q₁ - k₁) k₂ (q₂ - k₂) := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
          rw [bivarPartialDeriv_mul_div_factorial (hβ lam₁ hl₁ lam₂ hl₂) (hγ lam₁ hl₁ lam₂ hl₂),
            Finset.sum_smul]
          refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
          have hk1 : k₁ + (q₁ - k₁) = q₁ :=
            Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁))
          have hk2 : k₂ + (q₂ - k₂) = q₂ :=
            Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))
          simp [f, hk1, hk2]
    _ = ∑ k₁ ∈ Finset.range m₁, ∑ k₂ ∈ Finset.range m₂,
          ∑ r₁ ∈ Finset.range (m₁ - k₁), ∑ r₂ ∈ Finset.range (m₂ - k₂),
            f k₁ r₁ k₂ r₂ := leibniz_double_sum_factor m₁ m₂ f

end Homomorphism

/-! ### 3. Theorem 3: Jet Vanishing Ideals, Polynomial Interpolation, and Quotient Isomorphism -/

section QuotientIsomorphism

open Polynomial

/-- The `ℂ`-algebra `O(D)` of functions `ℂ × ℂ → ℂ` complex-analytic on a subset
`D : Set (ℂ × ℂ)`. -/
def AnalyticBivarSubalgebra (D : Set (ℂ × ℂ)) : Subalgebra ℂ (ℂ × ℂ → ℂ) where
  carrier := {β | ∀ p ∈ D, AnalyticAt ℂ β p}
  mul_mem' hβ hγ p hp := (hβ p hp).mul (hγ p hp)
  one_mem' _ _ := analyticAt_const
  add_mem' hβ hγ p hp := (hβ p hp).add (hγ p hp)
  zero_mem' _ _ := analyticAt_const
  algebraMap_mem' _ _ _ := analyticAt_const

@[simp, grind =]
theorem mem_analyticBivarSubalgebra {D : Set (ℂ × ℂ)} {β : ℂ × ℂ → ℂ} :
    β ∈ AnalyticBivarSubalgebra D ↔ ∀ p ∈ D, AnalyticAt ℂ β p :=
  Iff.rfl

/-- Multi-order jet vanishing ideal `N_{P}(D)` inside `AnalyticBivarSubalgebra D`: functions whose
derivatives `bivarPartialDeriv q₁ q₂ β z₁ z₂` vanish for all `p ∈ S`, `q₁ < ord₁ p`, and
`q₂ < ord₂ p`. -/
def jetVanishingIdealOfOrder (D S : Set (ℂ × ℂ)) (ord₁ ord₂ : ℂ × ℂ → ℕ) (hSD : S ⊆ D) :
    Ideal (AnalyticBivarSubalgebra D) where
  carrier :=
    {β | ∀ p ∈ S, ∀ q₁ < ord₁ p, ∀ q₂ < ord₂ p, bivarPartialDeriv q₁ q₂ β.1 p.1 p.2 = 0}
  zero_mem' p _ q₁ _ q₂ _ := by
    simp [bivarPartialDeriv_def]
  add_mem' {β γ} hβ hγ p hp q₁ hq₁ q₂ hq₂ := by
    change bivarPartialDeriv q₁ q₂ (fun x ↦ β.1 x + γ.1 x) p.1 p.2 = 0
    rw [bivarPartialDeriv_add (β.2 p (hSD hp)) (γ.2 p (hSD hp)),
      hβ p hp q₁ hq₁ q₂ hq₂, hγ p hp q₁ hq₁ q₂ hq₂, add_zero]
  smul_mem' γ {β} hβ p hp q₁ hq₁ q₂ hq₂ := by
    change bivarPartialDeriv q₁ q₂ (fun x ↦ γ.1 x * β.1 x) p.1 p.2 = 0
    rw [bivarPartialDeriv_mul (γ.2 p (hSD hp)) (β.2 p (hSD hp))]
    refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_
    have hk₁le : q₁ - k₁ < ord₁ p := Nat.lt_of_le_of_lt (Nat.sub_le q₁ k₁) hq₁
    have hk₂le : q₂ - k₂ < ord₂ p := Nat.lt_of_le_of_lt (Nat.sub_le q₂ k₂) hq₂
    rw [hβ p hp (q₁ - k₁) hk₁le (q₂ - k₂) hk₂le, mul_zero]

@[simp, grind =]
theorem mem_jetVanishingIdealOfOrder {D S : Set (ℂ × ℂ)} {ord₁ ord₂ : ℂ × ℂ → ℕ} {hSD : S ⊆ D}
    {β : AnalyticBivarSubalgebra D} :
    β ∈ jetVanishingIdealOfOrder D S ord₁ ord₂ hSD ↔
      ∀ p ∈ S, ∀ q₁ < ord₁ p, ∀ q₂ < ord₂ p, bivarPartialDeriv q₁ q₂ β.1 p.1 p.2 = 0 :=
  Iff.rfl

/-- Increasing prescribed jet orders `(ord₁, ord₂) ≤ (ord₁', ord₂')` shrinks the vanishing ideal
`N_{ord'} ≤ N_{ord}` (`eq5`/`eq7: telescope func` monotonicity). -/
theorem jetVanishingIdealOfOrder_anti {D S : Set (ℂ × ℂ)} {hSD : S ⊆ D}
    {ord₁ ord₂ ord₁' ord₂' : ℂ × ℂ → ℕ}
    (h1 : ∀ p ∈ S, ord₁ p ≤ ord₁' p) (h2 : ∀ p ∈ S, ord₂ p ≤ ord₂' p) :
    jetVanishingIdealOfOrder D S ord₁' ord₂' hSD ≤
      jetVanishingIdealOfOrder D S ord₁ ord₂ hSD := by
  intro β hβ p hp q₁ hq₁ q₂ hq₂
  exact hβ p hp q₁ (hq₁.trans_le (h1 p hp)) q₂ (hq₂.trans_le (h2 p hp))

/-- Canonical quotient surjection `Q_{ord'} →ₐ Q_{ord}` when `ord ≤ ord'` on `S`
(correcting the inclusion direction stated in Eq. `eq7: telescope func`). -/
def jetQuotientSurjMap {D S : Set (ℂ × ℂ)} {hSD : S ⊆ D}
    {ord₁ ord₂ ord₁' ord₂' : ℂ × ℂ → ℕ}
    (h1 : ∀ p ∈ S, ord₁ p ≤ ord₁' p) (h2 : ∀ p ∈ S, ord₂ p ≤ ord₂' p) :
    (AnalyticBivarSubalgebra D ⧸ jetVanishingIdealOfOrder D S ord₁' ord₂' hSD) →ₐ[ℂ]
      (AnalyticBivarSubalgebra D ⧸ jetVanishingIdealOfOrder D S ord₁ ord₂ hSD) :=
  Ideal.Quotient.factorₐ ℂ (jetVanishingIdealOfOrder_anti h1 h2)

/-- `jetQuotientSurjMap` is surjective (`eq7: telescope func`). -/
theorem jetQuotientSurjMap_surjective {D S : Set (ℂ × ℂ)} {hSD : S ⊆ D}
    {ord₁ ord₂ ord₁' ord₂' : ℂ × ℂ → ℕ}
    (h1 : ∀ p ∈ S, ord₁ p ≤ ord₁' p) (h2 : ∀ p ∈ S, ord₂ p ≤ ord₂' p) :
    Function.Surjective (jetQuotientSurjMap (hSD := hSD) h1 h2) := fun q ↦
  Quotient.inductionOn q fun x ↦ ⟨Ideal.Quotient.mk _ x, rfl⟩

/-- Infinite-order jet vanishing ideal `N_{∞,∞}(D)` inside `AnalyticBivarSubalgebra D`: analytic
functions all of whose bivariate partial derivatives `bivarPartialDeriv q₁ q₂` vanish on
`S ⊆ D`. -/
def jetVanishingIdealInf (D S : Set (ℂ × ℂ)) (hSD : S ⊆ D) :
    Ideal (AnalyticBivarSubalgebra D) where
  carrier := {β | ∀ p ∈ S, ∀ q₁ q₂ : ℕ, bivarPartialDeriv q₁ q₂ β.1 p.1 p.2 = 0}
  zero_mem' p _ q₁ q₂ := by simp [bivarPartialDeriv_def]
  add_mem' {β γ} hβ hγ p hp q₁ q₂ := by
    change bivarPartialDeriv q₁ q₂ (fun x ↦ β.1 x + γ.1 x) p.1 p.2 = 0
    rw [bivarPartialDeriv_add (β.2 p (hSD hp)) (γ.2 p (hSD hp)),
      hβ p hp q₁ q₂, hγ p hp q₁ q₂, add_zero]
  smul_mem' γ {β} hβ p hp q₁ q₂ := by
    change bivarPartialDeriv q₁ q₂ (fun x ↦ γ.1 x * β.1 x) p.1 p.2 = 0
    rw [bivarPartialDeriv_mul (γ.2 p (hSD hp)) (β.2 p (hSD hp))]
    exact Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by
      rw [hβ p hp (q₁ - k₁) (q₂ - k₂), mul_zero]

@[simp, grind =]
theorem mem_jetVanishingIdealInf {D S : Set (ℂ × ℂ)} {hSD : S ⊆ D}
    {β : AnalyticBivarSubalgebra D} :
    β ∈ jetVanishingIdealInf D S hSD ↔
      ∀ p ∈ S, ∀ q₁ q₂ : ℕ, bivarPartialDeriv q₁ q₂ β.1 p.1 p.2 = 0 :=
  Iff.rfl

/-- On `D = Set.univ` and `S = {(0, 0)}`, the infinite-order vanishing ideal
`jetVanishingIdealInf` is `⊥` (zero), so `Q_{∞,∞} = O(ℂ × ℂ) ⧸ N_{∞,∞} ≅ O(ℂ × ℂ)` is
nontrivial rather than a one-element quotient. -/
theorem jetVanishingIdealInf_eq_bot_of_origin :
    jetVanishingIdealInf Set.univ {(0, 0)} (Set.subset_univ _) = ⊥ := by
  rw [eq_bot_iff]
  intro β hβ
  rw [Ideal.mem_bot]
  ext z
  change β.1 z = 0
  let f : (Fin 2 → ℂ) → ℂ := fun x ↦ β.1 (x 0, x 1)
  let R : Fin 2 → ℝ := ![‖z.1‖ + 1, ‖z.2‖ + 1]
  have hR : ∀ l : Fin 2, 0 < R l := fun l ↦ by
    fin_cases l <;> simp [R, add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one]
  have hf_an : AnalyticOnNhd ℂ f {x : Fin 2 → ℂ | ∀ l, ‖x l‖ < R l} := fun x _ ↦
    (β.2 (x 0, x 1) trivial).comp_of_eq
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).analyticAt x |>.prod
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).analyticAt x)) rfl
  have hx : ∀ l : Fin 2, ‖![z.1, z.2] l‖ < R l := fun l ↦ by
    fin_cases l <;> simp [R]
  have hs := hasSum_multivar_taylor hR hf_an hx
  have hsum0 : HasSum (fun α : Fin 2 → ℕ ↦ (∏ l, ![z.1, z.2] l ^ α l) *
      (multivarPartialDeriv α f 0 / ∏ l, ((α l).factorial : ℂ))) 0 := by
    have heq : (fun α : Fin 2 → ℕ ↦ (∏ l, ![z.1, z.2] l ^ α l) *
        (multivarPartialDeriv α f 0 / ∏ l, ((α l).factorial : ℂ))) = fun _ ↦ 0 := by
      ext α
      have hα : α = ![α 0, α 1] := funext fun i ↦ by fin_cases i <;> rfl
      have h0 : (0 : Fin 2 → ℂ) = ![0, 0] := funext fun i ↦ by fin_cases i <;> rfl
      have hder : multivarPartialDeriv α f 0 = 0 := by
        rw [hα, h0, multivarPartialDeriv_two_eq_bivarPartialDeriv]
        exact (mem_jetVanishingIdealInf.mp hβ) (0, 0) rfl (α 0) (α 1)
      simp [hder]
    rw [heq]
    exact hasSum_zero
  have hfx : f ![z.1, z.2] = 0 := hs.unique hsum0
  simpa [f] using hfx

/-- Counterexample refuting both the upward inclusion `Q_{(0,0)} ⊆ Q_{(1,0)}` and the claim that
`Q_{∞,∞}` contains only one equivalence class in Eq. (`eq7: telescope func`) and lines 644–654:
for `D = Set.univ` and `S = {(0, 0)}`, `jetQuotientSurjMap : Q_{(1,0)} →ₐ[ℂ] Q_{(0,0)}` is
surjective with nontrivial kernel (witnessed by `(z₁, z₂) ↦ z₁`), and `Q_{∞,∞}` separates every
pair of distinct complex constants. -/
theorem counterexample_telescope_quotient :
    let ord₁ : ℂ × ℂ → ℕ := fun _ ↦ 1
    let ord₂ : ℂ × ℂ → ℕ := fun _ ↦ 1
    let ord₁' : ℂ × ℂ → ℕ := fun _ ↦ 2
    let ord₂' : ℂ × ℂ → ℕ := fun _ ↦ 1
    let h1 : ∀ p ∈ ({(0, 0)} : Set (ℂ × ℂ)), ord₁ p ≤ ord₁' p := fun _ _ ↦ by norm_num
    let h2 : ∀ p ∈ ({(0, 0)} : Set (ℂ × ℂ)), ord₂ p ≤ ord₂' p := fun _ _ ↦ le_rfl
    Function.Surjective (jetQuotientSurjMap (hSD := Set.subset_univ _) h1 h2) ∧
    RingHom.ker (jetQuotientSurjMap (hSD := Set.subset_univ _) h1 h2 :
      (AnalyticBivarSubalgebra Set.univ ⧸
          jetVanishingIdealOfOrder Set.univ {(0, 0)} ord₁' ord₂' (Set.subset_univ _)) →+*
        (AnalyticBivarSubalgebra Set.univ ⧸
          jetVanishingIdealOfOrder Set.univ {(0, 0)} ord₁ ord₂ (Set.subset_univ _))) ≠ ⊥ ∧
    jetVanishingIdealInf Set.univ {(0, 0)} (Set.subset_univ _) = ⊥ ∧
    ∀ c₁ c₂ : ℂ, c₁ ≠ c₂ →
      Ideal.Quotient.mk (jetVanishingIdealInf Set.univ {(0, 0)} (Set.subset_univ _))
        (algebraMap ℂ (AnalyticBivarSubalgebra Set.univ) c₁) ≠
      Ideal.Quotient.mk (jetVanishingIdealInf Set.univ {(0, 0)} (Set.subset_univ _))
        (algebraMap ℂ (AnalyticBivarSubalgebra Set.univ) c₂) := by
  intro ord₁ ord₂ ord₁' ord₂' h1 h2
  refine ⟨jetQuotientSurjMap_surjective h1 h2, ?_, jetVanishingIdealInf_eq_bot_of_origin, ?_⟩
  · let βfst : AnalyticBivarSubalgebra Set.univ := ⟨Prod.fst, fun _ _ ↦ analyticAt_fst⟩
    intro hker
    have hmem0 :
        Ideal.Quotient.mk
            (jetVanishingIdealOfOrder Set.univ {(0, 0)} ord₁' ord₂' (Set.subset_univ _)) βfst ∈
          RingHom.ker (jetQuotientSurjMap (hSD := Set.subset_univ _) h1 h2 :
            (AnalyticBivarSubalgebra Set.univ ⧸
                jetVanishingIdealOfOrder Set.univ {(0, 0)} ord₁' ord₂' (Set.subset_univ _)) →+*
              (AnalyticBivarSubalgebra Set.univ ⧸
                jetVanishingIdealOfOrder Set.univ {(0, 0)} ord₁ ord₂ (Set.subset_univ _))) := by
      rw [RingHom.mem_ker]
      change Ideal.Quotient.mk
        (jetVanishingIdealOfOrder Set.univ {(0, 0)} ord₁ ord₂ (Set.subset_univ _)) βfst = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_jetVanishingIdealOfOrder]
      intro p hp q₁ hq₁ q₂ hq₂
      rw [Set.mem_singleton_iff] at hp
      subst hp
      have hq₁0 : q₁ = 0 := Nat.lt_one_iff.mp hq₁
      have hq₂0 : q₂ = 0 := Nat.lt_one_iff.mp hq₂
      subst hq₁0 hq₂0
      simp [bivarPartialDeriv_def, βfst]
    rw [hker, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, mem_jetVanishingIdealOfOrder] at hmem0
    have h10 := hmem0 (0, 0) rfl 1 (by norm_num) 0 (by norm_num)
    have hd : bivarPartialDeriv 1 0 βfst.1 0 0 = 1 := by
      rw [bivarPartialDeriv_zero_right, iteratedDeriv_one]
      change deriv (fun w : ℂ ↦ w) 0 = 1
      simp
    exact one_ne_zero (hd.symm.trans h10)
  · intro c₁ c₂ hne hEq
    have hsub :
        algebraMap ℂ (AnalyticBivarSubalgebra Set.univ) c₁ -
          algebraMap ℂ (AnalyticBivarSubalgebra Set.univ) c₂ ∈
          jetVanishingIdealInf Set.univ {(0, 0)} (Set.subset_univ _) :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_sub, sub_eq_zero])
    rw [jetVanishingIdealInf_eq_bot_of_origin, Ideal.mem_bot, sub_eq_zero] at hsub
    exact hne (congrArg (fun g : AnalyticBivarSubalgebra Set.univ ↦ g.1 (0, 0)) hsub)

section PolynomialHermite

private lemma analyticAt_eval_poly (P : Polynomial ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ P.eval w) z :=
  AnalyticOnNhd.eval_polynomial P z (Set.mem_univ z)

private lemma analyticAt_sub_pow (a : ℂ) (m : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ (w - a) ^ m) z :=
  (analyticAt_id.sub analyticAt_const).pow m

private lemma iteratedDeriv_sub_pow_eq_zero {a : ℂ} {m r : ℕ} (hr : r < m) :
    iteratedDeriv r (fun z : ℂ ↦ (z - a) ^ m) a = 0 := by
  have hcomp : (fun z : ℂ ↦ (z - a) ^ m) = fun z ↦ (fun t : ℂ ↦ t ^ m) (z + (-a)) := by
    ext z; ring
  rw [hcomp, iteratedDeriv_comp_add_const r (fun t : ℂ ↦ t ^ m) (-a)]
  dsimp only
  rw [add_neg_cancel, iteratedDeriv_pow, zero_pow (Nat.sub_ne_zero_of_lt hr), mul_zero]

private lemma iteratedDeriv_eval_poly_mul_X_sub_pow (P : Polynomial ℂ) (a : ℂ) (m k : ℕ)
    (hk : k < m) :
    iteratedDeriv k (fun z : ℂ ↦ P.eval z * (z - a) ^ m) a = 0 := by
  rw [iteratedDeriv_fun_mul (f := fun z : ℂ ↦ P.eval z) (g := fun z : ℂ ↦ (z - a) ^ m)
    (analyticAt_eval_poly P a).contDiffAt (analyticAt_sub_pow a m a).contDiffAt]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [iteratedDeriv_sub_pow_eq_zero (lt_of_le_of_lt (Nat.sub_le k j) hk), mul_zero]

private lemma iteratedDeriv_eval_X_sub_pow_same (a : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ (z - a) ^ k) a = (k.factorial : ℂ) := by
  have hcomp : (fun z : ℂ ↦ (z - a) ^ k) = fun z ↦ (fun t : ℂ ↦ t ^ k) (z + (-a)) := by
    ext z; ring
  rw [hcomp, iteratedDeriv_comp_add_const k (fun t : ℂ ↦ t ^ k) (-a)]
  dsimp only
  rw [add_neg_cancel, iteratedDeriv_pow]
  simp [Nat.descFactorial_self]

private lemma exists_poly_hermite_single (S : Finset ℂ) (a : ℂ) (_ : a ∈ S) (m : ℕ)
    (v : ℕ → ℂ) :
    ∃ P : Polynomial ℂ,
      (∀ q < m, iteratedDeriv q (fun z ↦ P.eval z) a = v q) ∧
      (∀ b ∈ S, b ≠ a → ∀ q < m, iteratedDeriv q (fun z ↦ P.eval z) b = 0) := by
  let Q : Polynomial ℂ := ∏ b ∈ S.erase a, (Polynomial.X - Polynomial.C b) ^ m
  have hQa : Q.eval a ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero m (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)
  have hvanQ : ∀ b ∈ S, b ≠ a → ∀ q < m, iteratedDeriv q (fun z ↦ Q.eval z) b = 0 := by
    intro b hb hba q hq
    let R : Polynomial ℂ := ∏ c ∈ (S.erase a).erase b, (Polynomial.X - Polynomial.C c) ^ m
    have hQR : Q = R * (Polynomial.X - Polynomial.C b) ^ m := by
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
      dsimp only [Q, R]
      rw [← Finset.mul_prod_erase (S.erase a) (fun c ↦ (Polynomial.X - Polynomial.C c) ^ m) hb_er,
        mul_comm]
    have hev : (fun z ↦ Q.eval z) = fun z ↦ R.eval z * (z - b) ^ m := by
      ext z; rw [hQR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    rw [hev]
    exact iteratedDeriv_eval_poly_mul_X_sub_pow R b m q hq
  have hex : ∀ r : ℕ, ∃ T : Polynomial ℂ,
      (∀ q < r, iteratedDeriv q (fun z ↦ (T * Q).eval z) a = v q) := by
    intro r
    induction r with
    | zero => exact ⟨0, fun _ hq ↦ absurd hq (Nat.not_lt_zero _)⟩
    | succ r ih =>
      obtain ⟨T₀, hT₀⟩ := ih
      let err : ℂ := v r - iteratedDeriv r (fun z ↦ (T₀ * Q).eval z) a
      let corr : ℂ := err / ((r.factorial : ℂ) * Q.eval a)
      refine ⟨T₀ + Polynomial.C corr * (Polynomial.X - Polynomial.C a) ^ r, fun q hq ↦ ?_⟩
      have hsplit :
          (fun z ↦ ((T₀ + Polynomial.C corr * (Polynomial.X - Polynomial.C a) ^ r) * Q).eval z) =
          fun z ↦ (T₀ * Q).eval z + (Polynomial.C corr * Q).eval z * (z - a) ^ r := by
        ext z; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]; ring
      rw [hsplit, iteratedDeriv_fun_add
        (f := fun z ↦ (T₀ * Q).eval z)
        (g := fun z ↦ (Polynomial.C corr * Q).eval z * (z - a) ^ r)
        (analyticAt_eval_poly (T₀ * Q) a).contDiffAt
        ((analyticAt_eval_poly (Polynomial.C corr * Q) a).mul
          (analyticAt_sub_pow a r a)).contDiffAt]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hql | rfl
      · rw [iteratedDeriv_eval_poly_mul_X_sub_pow _ a r q hql, add_zero, hT₀ q hql]
      · rw [iteratedDeriv_fun_mul
          (f := fun z ↦ (Polynomial.C corr * Q).eval z)
          (g := fun z ↦ (z - a) ^ q)
          (analyticAt_eval_poly (Polynomial.C corr * Q) a).contDiffAt
          (analyticAt_sub_pow a q a).contDiffAt]
        have hsum0 : (∑ j ∈ Finset.range (q + 1),
              (q.choose j : ℂ) *
                iteratedDeriv j (fun z ↦ (Polynomial.C corr * Q).eval z) a *
                iteratedDeriv (q - j) (fun z ↦ (z - a) ^ q) a) =
            (Polynomial.C corr * Q).eval a * (q.factorial : ℂ) := by
          rw [Finset.sum_eq_single 0]
          · simp [iteratedDeriv_eval_X_sub_pow_same a q]
          · intro j hj hj0
            have hlt : q - j < q := by
              rw [Finset.mem_range] at hj; omega
            rw [iteratedDeriv_sub_pow_eq_zero hlt, mul_zero]
          · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ q)) h0
        rw [hsum0, Polynomial.eval_mul, Polynomial.eval_C]
        have hfac : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
        dsimp only [corr, err]
        field_simp [hfac, hQa]
        ring
  obtain ⟨T, hT⟩ := hex m
  refine ⟨T * Q, hT, fun b hb hba q hq ↦ ?_⟩
  have hev : (fun z ↦ (T * Q).eval z) = fun z ↦ T.eval z * Q.eval z := by
    ext z; rw [Polynomial.eval_mul]
  rw [hev, iteratedDeriv_fun_mul (analyticAt_eval_poly T b).contDiffAt
    (analyticAt_eval_poly Q b).contDiffAt]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hqj : q - j < m := lt_of_le_of_lt (Nat.sub_le q j) hq
  rw [hvanQ b hb hba (q - j) hqj, mul_zero]

private lemma exists_poly_hermite (S : Finset ℂ) (m : ℕ) (v : ℂ → ℕ → ℂ) :
    ∃ P : Polynomial ℂ, ∀ a ∈ S, ∀ q < m, iteratedDeriv q (fun z ↦ P.eval z) a = v a q := by
  classical
  choose P_atom hP_atom_eq hP_atom_van using
    fun (a : S) ↦ exists_poly_hermite_single S a.1 a.2 m (v a.1)
  refine ⟨∑ a : S, P_atom a, fun a ha q hq ↦ ?_⟩
  have hev : (fun z ↦ (∑ b : S, P_atom b).eval z) = fun z ↦ ∑ b : S, (P_atom b).eval z := by
    ext z; exact map_sum (Polynomial.evalRingHom z) P_atom Finset.univ
  rw [hev, iteratedDeriv_fun_sum fun b _ ↦ (analyticAt_eval_poly (P_atom b) a).contDiffAt]
  rw [Finset.sum_eq_single (⟨a, ha⟩ : S)]
  · exact hP_atom_eq ⟨a, ha⟩ q hq
  · intro b _ hba
    exact hP_atom_van b a ha (fun h ↦ hba (Subtype.ext h.symm)) q hq
  · intro hni; exact absurd (Finset.mem_univ (⟨a, ha⟩ : S)) hni

/-- Canonical bivariate polynomial representative (`eq4`/`eq6: telescope func`): for any finite
sets `S₁, S₂ : Finset ℂ`, any `m₁ m₂ : ℕ`, and any function `β : ℂ × ℂ → ℂ`, there exists a finite
linear combination of products `P_k(z₁) * Q_k(z₂)` analytic everywhere on `ℂ × ℂ` matching all
`bivarPartialDeriv q₁ q₂ β` at `(lam₁, lam₂) ∈ S₁ × S₂` for `q₁ < m₁`, `q₂ < m₂`. -/
theorem exists_poly_bivarPartialDeriv_eq (S₁ S₂ : Finset ℂ) (m₁ m₂ : ℕ) (β : ℂ × ℂ → ℂ) :
    ∃ P : ℂ × ℂ → ℂ, (∀ p : ℂ × ℂ, AnalyticAt ℂ P p) ∧
      ∀ lam₁ ∈ S₁, ∀ lam₂ ∈ S₂, ∀ q₁ < m₁, ∀ q₂ < m₂,
        bivarPartialDeriv q₁ q₂ P lam₁ lam₂ = bivarPartialDeriv q₁ q₂ β lam₁ lam₂ := by
  classical
  choose H₁ hH₁ using fun (a : S₁) (q₁ : Fin m₁) ↦
    exists_poly_hermite S₁ m₁ (fun x k ↦ if x = a.1 ∧ k = q₁.1 then 1 else 0)
  choose H₂ hH₂ using fun (b : S₂) (q₂ : Fin m₂) ↦
    exists_poly_hermite S₂ m₂ (fun y l ↦ if y = b.1 ∧ l = q₂.1 then 1 else 0)
  let P : ℂ × ℂ → ℂ := fun p ↦
    ∑ a : S₁, ∑ q₁ : Fin m₁, ∑ b : S₂, ∑ q₂ : Fin m₂,
      bivarPartialDeriv q₁.1 q₂.1 β a.1 b.1 * ((H₁ a q₁).eval p.1 * (H₂ b q₂).eval p.2)
  refine ⟨P, ?_, ?_⟩
  · intro p
    refine Finset.analyticAt_fun_sum Finset.univ fun a _ ↦
      Finset.analyticAt_fun_sum Finset.univ fun q₁ _ ↦
      Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
      Finset.analyticAt_fun_sum Finset.univ fun q₂ _ ↦ ?_
    exact analyticAt_const.mul
      (((analyticAt_eval_poly _ p.1).comp analyticAt_fst).mul
        ((analyticAt_eval_poly _ p.2).comp analyticAt_snd))
  · intro lam₁ hlam₁ lam₂ hlam₂ q₁ hq₁ q₂ hq₂
    have hterm_snd : ∀ (c₁ c₂ : ℂ) (Q : Polynomial ℂ),
        iteratedDeriv q₂ (fun w₂ ↦ c₁ * (c₂ * Q.eval w₂)) lam₂ =
          c₁ * (c₂ * iteratedDeriv q₂ (fun w₂ ↦ Q.eval w₂) lam₂) := fun c₁ c₂ Q ↦ by
      rw [iteratedDeriv_const_mul_field (f := fun w₂ ↦ c₂ * Q.eval w₂),
        iteratedDeriv_const_mul_field (f := fun w₂ ↦ Q.eval w₂)]
    have hinner : ∀ w₁ : ℂ,
        iteratedDeriv q₂ (fun w₂ ↦ P (w₁, w₂)) lam₂ =
          ∑ a : S₁, ∑ r₁ : Fin m₁, ∑ b : S₂, ∑ r₂ : Fin m₂,
            bivarPartialDeriv r₁.1 r₂.1 β a.1 b.1 * ((H₁ a r₁).eval w₁ *
              iteratedDeriv q₂ (fun w₂ ↦ (H₂ b r₂).eval w₂) lam₂) := by
      intro w₁
      change iteratedDeriv q₂ (fun w₂ ↦ ∑ a : S₁, ∑ r₁ : Fin m₁, ∑ b : S₂, ∑ r₂ : Fin m₂,
        bivarPartialDeriv r₁.1 r₂.1 β a.1 b.1 * ((H₁ a r₁).eval w₁ * (H₂ b r₂).eval w₂)) lam₂ = _
      rw [iteratedDeriv_fun_sum (f := fun a w₂ ↦ ∑ r₁ : Fin m₁, ∑ b : S₂, ∑ r₂ : Fin m₂,
        bivarPartialDeriv r₁.1 r₂.1 β a.1 b.1 * ((H₁ a r₁).eval w₁ * (H₂ b r₂).eval w₂))
        fun a _ ↦
        (Finset.analyticAt_fun_sum Finset.univ fun r₁ _ ↦
          Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
          Finset.analyticAt_fun_sum Finset.univ fun r₂ _ ↦
            analyticAt_const.mul (analyticAt_const.mul
              (analyticAt_eval_poly _ lam₂))).contDiffAt]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [iteratedDeriv_fun_sum (f := fun r₁ w₂ ↦ ∑ b : S₂, ∑ r₂ : Fin m₂,
        bivarPartialDeriv r₁.1 r₂.1 β a.1 b.1 * ((H₁ a r₁).eval w₁ * (H₂ b r₂).eval w₂))
        fun r₁ _ ↦
        (Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
          Finset.analyticAt_fun_sum Finset.univ fun r₂ _ ↦
            analyticAt_const.mul (analyticAt_const.mul
              (analyticAt_eval_poly _ lam₂))).contDiffAt]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [iteratedDeriv_fun_sum (f := fun b w₂ ↦ ∑ r₂ : Fin m₂,
        bivarPartialDeriv r₁.1 r₂.1 β a.1 b.1 * ((H₁ a r₁).eval w₁ * (H₂ b r₂).eval w₂))
        fun b _ ↦
        (Finset.analyticAt_fun_sum Finset.univ fun r₂ _ ↦
          analyticAt_const.mul (analyticAt_const.mul
            (analyticAt_eval_poly _ lam₂))).contDiffAt]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [iteratedDeriv_fun_sum (f := fun r₂ w₂ ↦
        bivarPartialDeriv r₁.1 r₂.1 β a.1 b.1 * ((H₁ a r₁).eval w₁ * (H₂ b r₂).eval w₂))
        fun r₂ _ ↦
        (analyticAt_const.mul (analyticAt_const.mul
          (analyticAt_eval_poly _ lam₂))).contDiffAt]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      exact hterm_snd _ _ _
    have hterm_fst : ∀ (c₁ c₂ : ℂ) (Q : Polynomial ℂ),
        iteratedDeriv q₁ (fun w₁ ↦ c₁ * (Q.eval w₁ * c₂)) lam₁ =
          c₁ * (iteratedDeriv q₁ (fun w₁ ↦ Q.eval w₁) lam₁ * c₂) := fun c₁ c₂ Q ↦ by
      rw [iteratedDeriv_const_mul_field (f := fun w₁ ↦ Q.eval w₁ * c₂),
        iteratedDeriv_mul_const_field (f := fun w₁ ↦ Q.eval w₁) c₂]
    rw [bivarPartialDeriv_def]
    simp_rw [hinner]
    rw [iteratedDeriv_fun_sum (f := fun a w₁ ↦ ∑ r₁ : Fin m₁, ∑ b : S₂, ∑ r₂ : Fin m₂,
      bivarPartialDeriv r₁.1 r₂.1 β a.1 b.1 *
        ((H₁ a r₁).eval w₁ * iteratedDeriv q₂ (fun w₂ ↦ (H₂ b r₂).eval w₂) lam₂))
      fun a _ ↦
      (Finset.analyticAt_fun_sum Finset.univ fun r₁ _ ↦
        Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
        Finset.analyticAt_fun_sum Finset.univ fun r₂ _ ↦
          analyticAt_const.mul
            ((analyticAt_eval_poly _ lam₁).mul analyticAt_const)).contDiffAt]
    rw [Finset.sum_eq_single (⟨lam₁, hlam₁⟩ : S₁)]
    · rw [iteratedDeriv_fun_sum (f := fun r₁ w₁ ↦ ∑ b : S₂, ∑ r₂ : Fin m₂,
        bivarPartialDeriv r₁.1 r₂.1 β lam₁ b.1 *
          ((H₁ ⟨lam₁, hlam₁⟩ r₁).eval w₁ * iteratedDeriv q₂ (fun w₂ ↦ (H₂ b r₂).eval w₂) lam₂))
        fun r₁ _ ↦
        (Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
          Finset.analyticAt_fun_sum Finset.univ fun r₂ _ ↦
            analyticAt_const.mul
              ((analyticAt_eval_poly _ lam₁).mul analyticAt_const)).contDiffAt]
      rw [Finset.sum_eq_single (⟨q₁, hq₁⟩ : Fin m₁)]
      · rw [iteratedDeriv_fun_sum (f := fun b w₁ ↦ ∑ r₂ : Fin m₂,
          bivarPartialDeriv q₁ r₂.1 β lam₁ b.1 *
            ((H₁ ⟨lam₁, hlam₁⟩ ⟨q₁, hq₁⟩).eval w₁ *
              iteratedDeriv q₂ (fun w₂ ↦ (H₂ b r₂).eval w₂) lam₂))
          fun b _ ↦
          (Finset.analyticAt_fun_sum Finset.univ fun r₂ _ ↦
            analyticAt_const.mul
              ((analyticAt_eval_poly _ lam₁).mul analyticAt_const)).contDiffAt]
        rw [Finset.sum_eq_single (⟨lam₂, hlam₂⟩ : S₂)]
        · rw [iteratedDeriv_fun_sum (f := fun r₂ w₁ ↦
            bivarPartialDeriv q₁ r₂.1 β lam₁ lam₂ *
              ((H₁ ⟨lam₁, hlam₁⟩ ⟨q₁, hq₁⟩).eval w₁ *
                iteratedDeriv q₂ (fun w₂ ↦ (H₂ ⟨lam₂, hlam₂⟩ r₂).eval w₂) lam₂))
            fun r₂ _ ↦
            (analyticAt_const.mul
              ((analyticAt_eval_poly _ lam₁).mul analyticAt_const)).contDiffAt]
          rw [Finset.sum_eq_single (⟨q₂, hq₂⟩ : Fin m₂)]
          · rw [hterm_fst, hH₁ ⟨lam₁, hlam₁⟩ ⟨q₁, hq₁⟩ lam₁ hlam₁ q₁ hq₁,
              hH₂ ⟨lam₂, hlam₂⟩ ⟨q₂, hq₂⟩ lam₂ hlam₂ q₂ hq₂]
            simp
          · intro r₂ _ hr₂
            rw [hterm_fst, hH₂ ⟨lam₂, hlam₂⟩ r₂ lam₂ hlam₂ q₂ hq₂]
            have hne : q₂ ≠ r₂.1 := fun h ↦ hr₂ (Fin.ext h.symm)
            simp [hne]
          · intro hni; exact absurd (Finset.mem_univ (⟨q₂, hq₂⟩ : Fin m₂)) hni
        · intro b _ hb
          rw [iteratedDeriv_fun_sum (f := fun r₂ w₁ ↦
            bivarPartialDeriv q₁ r₂.1 β lam₁ b.1 *
              ((H₁ ⟨lam₁, hlam₁⟩ ⟨q₁, hq₁⟩).eval w₁ *
                iteratedDeriv q₂ (fun w₂ ↦ (H₂ b r₂).eval w₂) lam₂))
            fun r₂ _ ↦
            (analyticAt_const.mul
              ((analyticAt_eval_poly _ lam₁).mul analyticAt_const)).contDiffAt]
          refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
          rw [hterm_fst, hH₂ b r₂ lam₂ hlam₂ q₂ hq₂]
          have hne : lam₂ ≠ b.1 := fun h ↦ hb (Subtype.ext h.symm)
          simp [hne]
        · intro hni; exact absurd (Finset.mem_univ (⟨lam₂, hlam₂⟩ : S₂)) hni
      · intro r₁ _ hr₁
        rw [iteratedDeriv_fun_sum (f := fun b w₁ ↦ ∑ r₂ : Fin m₂,
          bivarPartialDeriv r₁.1 r₂.1 β lam₁ b.1 *
            ((H₁ ⟨lam₁, hlam₁⟩ r₁).eval w₁ *
              iteratedDeriv q₂ (fun w₂ ↦ (H₂ b r₂).eval w₂) lam₂))
          fun b _ ↦
          (Finset.analyticAt_fun_sum Finset.univ fun r₂ _ ↦
            analyticAt_const.mul
              ((analyticAt_eval_poly _ lam₁).mul analyticAt_const)).contDiffAt]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [iteratedDeriv_fun_sum (f := fun r₂ w₁ ↦
          bivarPartialDeriv r₁.1 r₂.1 β lam₁ b.1 *
            ((H₁ ⟨lam₁, hlam₁⟩ r₁).eval w₁ *
              iteratedDeriv q₂ (fun w₂ ↦ (H₂ b r₂).eval w₂) lam₂))
          fun r₂ _ ↦
          (analyticAt_const.mul
            ((analyticAt_eval_poly _ lam₁).mul analyticAt_const)).contDiffAt]
        refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
        rw [hterm_fst, hH₁ ⟨lam₁, hlam₁⟩ r₁ lam₁ hlam₁ q₁ hq₁]
        have hne : q₁ ≠ r₁.1 := fun h ↦ hr₁ (Fin.ext h.symm)
        simp [hne]
      · intro hni; exact absurd (Finset.mem_univ (⟨q₁, hq₁⟩ : Fin m₁)) hni
    · intro a _ ha
      rw [iteratedDeriv_fun_sum (f := fun r₁ w₁ ↦ ∑ b : S₂, ∑ r₂ : Fin m₂,
        bivarPartialDeriv r₁.1 r₂.1 β a.1 b.1 *
          ((H₁ a r₁).eval w₁ * iteratedDeriv q₂ (fun w₂ ↦ (H₂ b r₂).eval w₂) lam₂))
        fun r₁ _ ↦
        (Finset.analyticAt_fun_sum Finset.univ fun b _ ↦
          Finset.analyticAt_fun_sum Finset.univ fun r₂ _ ↦
            analyticAt_const.mul
              ((analyticAt_eval_poly _ lam₁).mul analyticAt_const)).contDiffAt]
      refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
      rw [iteratedDeriv_fun_sum (f := fun b w₁ ↦ ∑ r₂ : Fin m₂,
        bivarPartialDeriv r₁.1 r₂.1 β a.1 b.1 *
          ((H₁ a r₁).eval w₁ * iteratedDeriv q₂ (fun w₂ ↦ (H₂ b r₂).eval w₂) lam₂))
        fun b _ ↦
        (Finset.analyticAt_fun_sum Finset.univ fun r₂ _ ↦
          analyticAt_const.mul
            ((analyticAt_eval_poly _ lam₁).mul analyticAt_const)).contDiffAt]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [iteratedDeriv_fun_sum (f := fun r₂ w₁ ↦
        bivarPartialDeriv r₁.1 r₂.1 β a.1 b.1 *
          ((H₁ a r₁).eval w₁ * iteratedDeriv q₂ (fun w₂ ↦ (H₂ b r₂).eval w₂) lam₂))
        fun r₂ _ ↦
        (analyticAt_const.mul
          ((analyticAt_eval_poly _ lam₁).mul analyticAt_const)).contDiffAt]
      refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
      rw [hterm_fst, hH₁ a r₁ lam₁ hlam₁ q₁ hq₁]
      have hne : lam₁ ≠ a.1 := fun h ↦ ha (Subtype.ext h.symm)
      simp [hne]
    · intro hni; exact absurd (Finset.mem_univ (⟨lam₁, hlam₁⟩ : S₁)) hni

end PolynomialHermite

section MatrixJetIso

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vanishing jet ideal `jetVanishingIdeal X₁ X₂ D hD` associated with the spectral nilpotency
orders `(nilpotencyClass (spectralNilp X₁ p.1), nilpotencyClass (spectralNilp X₂ p.2))` on
`eigFinset X₁ × eigFinset X₂ ⊆ D`. -/
noncomputable def jetVanishingIdeal (X₁ X₂ : Matrix ι ι ℂ) (D : Set (ℂ × ℂ))
    (hD : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D) :
    Ideal (AnalyticBivarSubalgebra D) :=
  jetVanishingIdealOfOrder D (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ))
    (fun p ↦ nilpotencyClass (spectralNilp X₁ p.1))
    (fun p ↦ nilpotencyClass (spectralNilp X₂ p.2)) hD

@[simp, grind =]
theorem mem_jetVanishingIdeal {X₁ X₂ : Matrix ι ι ℂ} {D : Set (ℂ × ℂ)}
    {hD : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D}
    {β : AnalyticBivarSubalgebra D} :
    β ∈ jetVanishingIdeal X₁ X₂ D hD ↔
      ∀ lam₁ ∈ eigFinset X₁, ∀ lam₂ ∈ eigFinset X₂,
        ∀ q₁ < nilpotencyClass (spectralNilp X₁ lam₁),
        ∀ q₂ < nilpotencyClass (spectralNilp X₂ lam₂),
          bivarPartialDeriv q₁ q₂ β.1 lam₁ lam₂ = 0 := by
  simp only [jetVanishingIdeal, mem_jetVanishingIdealOfOrder, Set.mem_prod, Finset.mem_coe,
    Prod.forall]
  exact ⟨fun h l₁ h₁ l₂ h₂ q₁ hq₁ q₂ hq₂ ↦ h l₁ l₂ ⟨h₁, h₂⟩ q₁ hq₁ q₂ hq₂,
    fun h l₁ l₂ ⟨h₁, h₂⟩ q₁ hq₁ q₂ hq₂ ↦ h l₁ h₁ l₂ h₂ q₁ hq₁ q₂ hq₂⟩

/-- The `ℂ`-algebra homomorphism sending `β ∈ AnalyticBivarSubalgebra D` to
`gdoiLinearMap β.1 X₁ X₂ : Module.End ℂ (Matrix ι ι ℂ)`. -/
noncomputable def gdoiAnalyticAlgHom (X₁ X₂ : Matrix ι ι ℂ) (D : Set (ℂ × ℂ))
    (hD : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D) :
    AnalyticBivarSubalgebra D →ₐ[ℂ] Module.End ℂ (Matrix ι ι ℂ) where
  toFun β := gdoiLinearMap β.1 X₁ X₂
  map_one' := by
    ext Y i j
    change gdoi (fun _ ↦ 1) X₁ X₂ Y i j = Y i j
    rw [gdoi_one_symbol]
  map_mul' β γ :=
    gdoiLinearMap_mul_eq_comp X₁ X₂
      (fun l₁ hl₁ l₂ hl₂ ↦ β.2 (l₁, l₂) (hD (Set.mem_prod.mpr ⟨hl₁, hl₂⟩)))
      (fun l₁ hl₁ l₂ hl₂ ↦ γ.2 (l₁, l₂) (hD (Set.mem_prod.mpr ⟨hl₁, hl₂⟩)))
  map_zero' := by
    ext Y i j
    change gdoi (fun _ ↦ 0) X₁ X₂ Y i j = 0
    simp [gdoi_def, bivarPartialDeriv_def]
  map_add' β γ := by
    have hfn : ((β + γ : AnalyticBivarSubalgebra D) : ℂ × ℂ → ℂ) =
        fun p ↦ (1 : ℂ) * β.1 p + (1 : ℂ) * γ.1 p := by
      ext p; simp
    have hlin := gdoiLinearMap_linear_comb X₁ X₂ 1 1
      (fun l₁ hl₁ l₂ hl₂ ↦ β.2 (l₁, l₂) (hD (Set.mem_prod.mpr ⟨hl₁, hl₂⟩)))
      (fun l₁ hl₁ l₂ hl₂ ↦ γ.2 (l₁, l₂) (hD (Set.mem_prod.mpr ⟨hl₁, hl₂⟩)))
    rw [← hfn, one_smul, one_smul] at hlin
    exact hlin
  commutes' c := by
    ext Y i j
    change gdoi (fun _ ↦ c) X₁ X₂ Y i j = (c • Y) i j
    have hsm : gdoi (fun _ : ℂ × ℂ ↦ c) X₁ X₂ Y = c • gdoi (fun _ ↦ 1) X₁ X₂ Y := by
      have hlin := gdoiLinearMap_linear_comb X₁ X₂ c 0 (β₁ := fun _ ↦ 1) (β₂ := fun _ ↦ 0)
        (fun _ _ _ _ ↦ analyticAt_const) (fun _ _ _ _ ↦ analyticAt_const)
      have hfn : (fun _ : ℂ × ℂ ↦ c * (1 : ℂ) + (0 : ℂ) * (0 : ℂ)) = fun _ ↦ c := by
        ext _; ring
      rw [hfn] at hlin
      have h0 : gdoiLinearMap (fun _ ↦ (0 : ℂ)) X₁ X₂ = 0 := by
        ext Z a b; change gdoi (fun _ ↦ 0) X₁ X₂ Z a b = 0
        simp [gdoi_def, bivarPartialDeriv_def]
      rw [h0, smul_zero, add_zero] at hlin
      exact congrArg (fun T : Module.End ℂ (Matrix ι ι ℂ) ↦ T Y) hlin
    rw [hsm, gdoi_one_symbol]

@[simp, grind =]
theorem gdoiAnalyticAlgHom_apply (X₁ X₂ : Matrix ι ι ℂ) (D : Set (ℂ × ℂ))
    (hD : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D)
    (β : AnalyticBivarSubalgebra D) :
    gdoiAnalyticAlgHom X₁ X₂ D hD β = gdoiLinearMap β.1 X₁ X₂ := rfl

/-- The kernel of `gdoiAnalyticAlgHom` equals `jetVanishingIdeal X₁ X₂ D hD`. -/
theorem ker_gdoiAnalyticAlgHom_eq (X₁ X₂ : Matrix ι ι ℂ) (D : Set (ℂ × ℂ))
    (hD : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D) :
    RingHom.ker (gdoiAnalyticAlgHom X₁ X₂ D hD :
      AnalyticBivarSubalgebra D →+* Module.End ℂ (Matrix ι ι ℂ)) =
      jetVanishingIdeal X₁ X₂ D hD := by
  ext β
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, gdoiAnalyticAlgHom_apply, mem_jetVanishingIdeal]
  constructor
  · intro hker lam₁ h₁ lam₂ h₂ q₁ hq₁ q₂ hq₂
    let g : SpectralIndex X₁ X₂ → ℂ := fun p ↦
      bivarPartialDeriv p.q₁ p.q₂ β.1 p.lam₁ p.lam₂ /
        ((p.q₁.factorial : ℂ) * (p.q₂.factorial : ℂ))
    have hsum :
        (∑ p : SpectralIndex X₁ X₂,
          g p • spectralFactorOp X₁ X₂ p.lam₁ p.lam₂ p.q₁ p.q₂) = 0 := by
      ext Y i j
      have hterm :
          (∑ p : SpectralIndex X₁ X₂,
            g p • spectralFactorOp X₁ X₂ p.lam₁ p.lam₂ p.q₁ p.q₂) Y =
          gdoi β.1 X₁ X₂ Y := by
        rw [LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, spectralFactorOp_apply]
        rw [sum_spectralIndex_eq X₁ X₂ (fun μ₁ μ₂ r₁ r₂ ↦
          (bivarPartialDeriv r₁ r₂ β.1 μ₁ μ₂ /
            ((r₁.factorial : ℂ) * (r₂.factorial : ℂ))) •
            (spectralFactor X₁ μ₁ r₁ * Y * spectralFactor X₂ μ₂ r₂)), ← gdoi_def]
      have hentry :
          (∑ p : SpectralIndex X₁ X₂,
            g p • spectralFactorOp X₁ X₂ p.lam₁ p.lam₂ p.q₁ p.q₂) Y = 0 := by
        rw [hterm]
        exact LinearMap.congr_fun hker Y
      exact congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hentry
    have hzero := (Fintype.linearIndependent_iff.mp (linearIndependent_spectralFactorOp X₁ X₂)
      g hsum) ⟨lam₁, lam₂, q₁, q₂, h₁, h₂, hq₁, hq₂⟩
    have hfac : ((q₁.factorial : ℂ) * (q₂.factorial : ℂ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q₁))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q₂))
    exact (div_eq_zero_iff.mp hzero).resolve_right hfac
  · intro hvan
    ext Y i j
    change gdoi β.1 X₁ X₂ Y i j = 0
    have hz : gdoi β.1 X₁ X₂ Y = 0 := by
      rw [gdoi_def]
      refine Finset.sum_eq_zero fun lam₁ h₁ ↦ Finset.sum_eq_zero fun lam₂ h₂ ↦
        Finset.sum_eq_zero fun q₁ hq₁ ↦ Finset.sum_eq_zero fun q₂ hq₂ ↦ ?_
      rw [hvan lam₁ h₁ lam₂ h₂ q₁ (Finset.mem_range.mp hq₁) q₂ (Finset.mem_range.mp hq₂),
        zero_div, zero_smul]
    simp [hz]

/-- Range `ℂ`-subalgebra `S_{X₁,X₂}(D)` of `Module.End ℂ (Matrix ι ι ℂ)` realized by `gdoi`
symbols analytic on `D` (`eq0: lma: GDOI linear homomorphism`, Theorem 3). -/
noncomputable def gdoiAnalyticRangeSubalgebra (X₁ X₂ : Matrix ι ι ℂ) (D : Set (ℂ × ℂ))
    (hD : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D) :
    Subalgebra ℂ (Module.End ℂ (Matrix ι ι ℂ)) :=
  (gdoiAnalyticAlgHom X₁ X₂ D hD).range

/-- Theorem 3 (`\label{thm: GDOI algebraic properties}`, algebra-isomorphism form): the quotient
`AnalyticBivarSubalgebra D ⧸ jetVanishingIdeal X₁ X₂ D hD` is `ℂ`-algebra isomorphic to the
range subalgebra `gdoiAnalyticRangeSubalgebra X₁ X₂ D hD`. -/
noncomputable def gdoiJetQuotientAlgEquiv (X₁ X₂ : Matrix ι ι ℂ) (D : Set (ℂ × ℂ))
    (hD : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D) :
    (AnalyticBivarSubalgebra D ⧸ jetVanishingIdeal X₁ X₂ D hD) ≃ₐ[ℂ]
      gdoiAnalyticRangeSubalgebra X₁ X₂ D hD :=
  (Ideal.quotientEquivAlgOfEq ℂ (ker_gdoiAnalyticAlgHom_eq X₁ X₂ D hD).symm).trans
    (Ideal.quotientKerEquivRange (gdoiAnalyticAlgHom X₁ X₂ D hD))

/-- Theorem 3 (`\label{thm: GDOI algebraic properties}`, linear-isomorphism form): linear
equivalence between `AnalyticBivarSubalgebra D ⧸ jetVanishingIdeal X₁ X₂ D hD` and
`(gdoiAnalyticRangeSubalgebra X₁ X₂ D hD : Submodule ℂ (Module.End ℂ (Matrix ι ι ℂ)))`. -/
noncomputable def gdoiJetQuotientLinearEquiv (X₁ X₂ : Matrix ι ι ℂ) (D : Set (ℂ × ℂ))
    (hD : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D) :
    (AnalyticBivarSubalgebra D ⧸ jetVanishingIdeal X₁ X₂ D hD) ≃ₗ[ℂ]
      gdoiAnalyticRangeSubalgebra X₁ X₂ D hD :=
  (gdoiJetQuotientAlgEquiv X₁ X₂ D hD).toLinearEquiv

/-- Every class in `AnalyticBivarSubalgebra D ⧸ jetVanishingIdeal X₁ X₂ D hD` has a canonical
bivariate polynomial representative (`eq4`/`eq6: telescope func`), yielding the decomposition
`β = P + g` with `g ∈ jetVanishingIdeal X₁ X₂ D hD`. -/
theorem exists_poly_rep_add_vanishing (X₁ X₂ : Matrix ι ι ℂ) (D : Set (ℂ × ℂ))
    (hD : (eigFinset X₁ ×ˢ eigFinset X₂ : Set (ℂ × ℂ)) ⊆ D)
    (β : AnalyticBivarSubalgebra D) :
    ∃ (P g : AnalyticBivarSubalgebra D),
      (∀ p : ℂ × ℂ, AnalyticAt ℂ P.1 p) ∧
      g ∈ jetVanishingIdeal X₁ X₂ D hD ∧
      β = P + g := by
  let m₁ : ℕ := (eigFinset X₁).sup (fun lam ↦ nilpotencyClass (spectralNilp X₁ lam))
  let m₂ : ℕ := (eigFinset X₂).sup (fun lam ↦ nilpotencyClass (spectralNilp X₂ lam))
  obtain ⟨Pfun, hPan, hPderiv⟩ := exists_poly_bivarPartialDeriv_eq (eigFinset X₁) (eigFinset X₂)
    m₁ m₂ β.1
  let P : AnalyticBivarSubalgebra D := ⟨Pfun, fun p _ ↦ hPan p⟩
  let g : AnalyticBivarSubalgebra D := β - P
  refine ⟨P, g, hPan, ?_, (add_sub_cancel P β).symm⟩
  rw [mem_jetVanishingIdeal]
  intro lam₁ hl₁ lam₂ hl₂ q₁ hq₁ q₂ hq₂
  have hq₁m : q₁ < m₁ :=
    hq₁.trans_le (Finset.le_sup (f := fun l ↦ nilpotencyClass (spectralNilp X₁ l)) hl₁)
  have hq₂m : q₂ < m₂ :=
    hq₂.trans_le (Finset.le_sup (f := fun l ↦ nilpotencyClass (spectralNilp X₂ l)) hl₂)
  change bivarPartialDeriv q₁ q₂ (fun p ↦ β.1 p - P.1 p) lam₁ lam₂ = 0
  rw [bivarPartialDeriv_sub (β.2 (lam₁, lam₂) (hD (Set.mem_prod.mpr ⟨hl₁, hl₂⟩)))
    (hPan (lam₁, lam₂)), hPderiv lam₁ hl₁ lam₂ hl₂ q₁ hq₁m q₂ hq₂m, sub_self]

end MatrixJetIso

end QuotientIsomorphism

end Papers.arxiv_2503_16239
