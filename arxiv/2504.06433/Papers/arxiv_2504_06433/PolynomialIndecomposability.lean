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

public import Papers.arxiv_2504_06433.DiagBlockIrreducibility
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
# Subcube-Sum Multilinear Polynomial Irreducibility and Source Erratum Witness

Formalizes indecomposability and irreducibility of two-, three-, and four-block subcube-sum
multilinear polynomials over $\mathbb{C}$ (`indecomposable_two_block_sub`,
`indecomposable_three_block_sub`, `indecomposable_four_block_sub`) together with the explicit
counterexample witness `lemma_3_4_zero_specialization_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`): Section 3, Lemmas
  `\label{lem:most-general-two-zeros}`, and
  `\label{lem:most-general}`.

## Formalization Notes

- `\label{lem:all-contact-one-zero}` (`arXiv:2504.06433v1`): the `r = 0` specialization branch
  sets `w_1 = b_1(0) = 0` when `v₀ ≠ 1`, annihilating the rank-one term and yielding a decomposable
  polynomial (`lemma_3_4_zero_specialization_counterexample`). Choosing `r ∈ {1, 2, 3}` with
  rescaled `α' = α * b_1(r) * d_{1, 1} / d_1(r) ≠ 0` restores the reduction to
  `indecomposable_two_block_diag`.
-/

public section

namespace Papers.arxiv_2504_06433

open Finset MvPolynomial

section SubcubeIrreducibilityResults

private lemma sub_mul_weightedHomogeneous_one {σ : Type*} (w : σ → ℕ)
    {T₁ T₂ S₁ S₂ : MvPolynomial σ ℂ} {d₁ d₂ : ℕ} (α : ℂ) (hd : d₁ + d₂ = 1)
    (hT₁ : T₁.IsWeightedHomogeneous w d₁) (hT₂ : T₂.IsWeightedHomogeneous w d₂)
    (hS₁ : S₁.IsWeightedHomogeneous w d₁) (hS₂ : S₂.IsWeightedHomogeneous w d₂) :
    (T₁ * T₂ - MvPolynomial.C α * S₁ * S₂).IsWeightedHomogeneous w 1 := by
  have hsub := ((MvPolynomial.isWeightedHomogeneous_C w α).mul hS₁).mul hS₂
  rw [zero_add, hd] at hsub
  exact (hd ▸ hT₁.mul hT₂).sub hsub

private lemma subcube_irreducible_of_image {σ σ' : Type*} {k : ℕ}
    (blk : σ → Fin k) (blk' : σ' → Fin k) (P : MvPolynomial σ ℂ)
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ' ℂ)
    (hφ_irr : Irreducible (φ P)) (hφ_indec : IsIndecomposablePoly (φ P))
    (hP_homog : ∀ i : Fin k, P.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) 1)
    (hP_multi : IsMultilinearPoly P)
    (hX : ∀ v : σ, ∃ (r : ℂ) (x : σ'),
      φ (MvPolynomial.X v) = MvPolynomial.C r * MvPolynomial.X x ∧ blk' x = blk v)
    (hk0 : Fin k) :
    IsIndecomposablePoly P ∧ Irreducible P := by
  classical
  have hindec : IsIndecomposablePoly P := by
    refine isIndecomposablePoly_of_block_homog_map blk blk' P (φ P) φ rfl
      hφ_irr.ne_zero hφ_indec hP_homog fun v i ↦ ?_
    obtain ⟨r, x, hvx, hblkx⟩ := hX v
    rw [hvx, ← hblkx]
    simpa using (MvPolynomial.isWeightedHomogeneous_C
      (fun v' ↦ if blk' v' = i then 1 else 0) r).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v' ↦ if blk' v' = i then 1 else 0) x)
  have hP0 : P ≠ 0 := fun h0 ↦ hφ_irr.ne_zero (by rw [h0, map_zero])
  exact ⟨hindec, hP_multi.irreducible_of_indecomposable
    (not_isConstPoly_of_isWeightedHomogeneous_one hP0 (hP_homog hk0)) hindec⟩

private lemma disjoint_C_mul_left_of_disjoint {σ : Type*} (α : ℂ)
    {S₁ S₂ : MvPolynomial σ ℂ} (h : Disjoint S₁.vars S₂.vars) :
    Disjoint (MvPolynomial.C α * S₁).vars S₂.vars := by
  classical
  exact Finset.disjoint_of_subset_left
    ((MvPolynomial.vars_mul _ _).trans
      (Finset.union_subset (MvPolynomial.vars_C.le.trans (Finset.empty_subset _)) Subset.rfl)) h

/-- Indecomposability and irreducibility of the two-block subcube-sum multilinear polynomial over
`ℂ`. -/
theorem indecomposable_two_block_sub {k₁ k₂ m₁ m₂ : ℕ} (hk₁ : 1 ≤ k₁) (hm₁ : 1 ≤ m₁)
    (c : (Fin (k₁ + k₂) → Bool) → ℂ) (d : (Fin (m₁ + m₂) → Bool) → ℂ) (α : ℂ)
    (hc1 : ∃ s₂, c (Fin.append (fun _ ↦ true) s₂) ≠ 0)
    (hd1 : ∃ u₂, d (Fin.append (fun _ ↦ true) u₂) ≠ 0)
    (hcs : ∃ s₁ ≠ (fun _ ↦ true), ∃ s₂, c (Fin.append s₁ s₂) ≠ 0)
    (hdu : ∃ u₁ ≠ (fun _ ↦ true), ∃ u₂, d (Fin.append u₁ u₂) ≠ 0) (hα : α ≠ 0) :
    let σ := (Fin (k₁ + k₂) → Bool) ⊕ (Fin (m₁ + m₂) → Bool)
    let T₁ : MvPolynomial σ ℂ := ∑ s, MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s)
    let T₂ : MvPolynomial σ ℂ := ∑ u, MvPolynomial.C (d u) * MvPolynomial.X (Sum.inr u)
    let S₁ : MvPolynomial σ ℂ := ∑ s₂, MvPolynomial.C (c (Fin.append (fun _ ↦ true) s₂)) *
      MvPolynomial.X (Sum.inl (Fin.append (fun _ ↦ true) s₂))
    let S₂ : MvPolynomial σ ℂ := ∑ u₂, MvPolynomial.C (d (Fin.append (fun _ ↦ true) u₂)) *
      MvPolynomial.X (Sum.inr (Fin.append (fun _ ↦ true) u₂))
    let P := T₁ * T₂ - MvPolynomial.C α * S₁ * S₂
    IsIndecomposablePoly P ∧ Irreducible P := by
  intro σ T₁ T₂ S₁ S₂ P
  classical
  let ones_k₁ : Fin k₁ → Bool := fun _ ↦ true
  let ones_m₁ : Fin m₁ → Bool := fun _ ↦ true
  let blk : σ → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  obtain ⟨s₂_dot, hs₂_dot⟩ := hc1
  obtain ⟨u₂_dot, hu₂_dot⟩ := hd1
  obtain ⟨s₁_0, hs₁_ne, s₂_ddot, hs₂_ddot⟩ := hcs
  obtain ⟨u₁_0, hu₁_ne, u₂_ddot, hu₂_ddot⟩ := hdu
  let lam₁ : (Fin k₁ → Bool) → (Fin k₂ → Bool) → ℂ := fun s₁ s₂ ↦
    if s₁ = ones_k₁ then (if s₂ = s₂_dot then 1 else 0) else (if s₂ = s₂_ddot then 1 else 0)
  let lam₂ : (Fin m₁ → Bool) → (Fin m₂ → Bool) → ℂ := fun u₁ u₂ ↦
    if u₁ = ones_m₁ then (if u₂ = u₂_dot then 1 else 0) else (if u₂ = u₂_ddot then 1 else 0)
  let c' : (Fin k₁ → Bool) → ℂ := fun s₁ ↦ ∑ s₂, c (Fin.append s₁ s₂) * lam₁ s₁ s₂
  let d' : (Fin m₁ → Bool) → ℂ := fun u₁ ↦ ∑ u₂, d (Fin.append u₁ u₂) * lam₂ u₁ u₂
  have hc'1 : c' ones_k₁ ≠ 0 := by
    simpa [c', lam₁] using hs₂_dot
  have hc's₀ : c' s₁_0 ≠ 0 := by
    dsimp [c', lam₁]; split_ifs with h
    · exact absurd h hs₁_ne
    · simp [hs₂_ddot]
  have hd'1 : d' ones_m₁ ≠ 0 := by
    simpa [d', lam₂] using hu₂_dot
  have hd'u₀ : d' u₁_0 ≠ 0 := by
    dsimp [d', lam₂]; split_ifs with h
    · exact absurd h hu₁_ne
    · simp [hu₂_ddot]
  let σ' := (Fin k₁ → Bool) ⊕ (Fin m₁ → Bool)
  let blk' : σ' → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ' ℂ := MvPolynomial.aeval
    (Sum.elim
      (fun s ↦ MvPolynomial.C (lam₁ (fun i ↦ s (Fin.castAdd k₂ i)) (fun j ↦ s (Fin.natAdd k₁ j))) *
        MvPolynomial.X (Sum.inl (fun i ↦ s (Fin.castAdd k₂ i))))
      (fun u ↦ MvPolynomial.C (lam₂ (fun i ↦ u (Fin.castAdd m₂ i)) (fun j ↦ u (Fin.natAdd m₁ j))) *
        MvPolynomial.X (Sum.inr (fun i ↦ u (Fin.castAdd m₂ i)))))
  have hφ_inl : ∀ s₁ s₂, φ (MvPolynomial.X (Sum.inl (Fin.append s₁ s₂))) =
      MvPolynomial.C (lam₁ s₁ s₂) * MvPolynomial.X (Sum.inl s₁) := fun s₁ s₂ ↦ by
    simp [φ, Fin.append_left, Fin.append_right]
  have hφ_inr : ∀ u₁ u₂, φ (MvPolynomial.X (Sum.inr (Fin.append u₁ u₂))) =
      MvPolynomial.C (lam₂ u₁ u₂) * MvPolynomial.X (Sum.inr u₁) := fun u₁ u₂ ↦ by
    simp [φ, Fin.append_left, Fin.append_right]
  have hφP : φ P =
      (∑ s₁, MvPolynomial.C (c' s₁) * MvPolynomial.X (Sum.inl s₁)) *
        (∑ u₁, MvPolynomial.C (d' u₁) * MvPolynomial.X (Sum.inr u₁)) -
        MvPolynomial.C (α * c' ones_k₁ * d' ones_m₁) *
          MvPolynomial.X (Sum.inl ones_k₁) * MvPolynomial.X (Sum.inr ones_m₁) := by
    have hT₁' : φ T₁ = ∑ s₁, MvPolynomial.C (c' s₁) * MvPolynomial.X (Sum.inl s₁) := by
      dsimp [T₁]
      rw [map_sum, sum_piFinAdd]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      have hterm : ∀ s₂, φ (MvPolynomial.C (c (Fin.append s₁ s₂)) *
          MvPolynomial.X (Sum.inl (Fin.append s₁ s₂))) =
          MvPolynomial.C (c (Fin.append s₁ s₂) * lam₁ s₁ s₂) * MvPolynomial.X (Sum.inl s₁) := by
        intro s₂; rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hφ_inl,
          ← mul_assoc, ← map_mul]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, c']
    have hT₂' : φ T₂ = ∑ u₁, MvPolynomial.C (d' u₁) * MvPolynomial.X (Sum.inr u₁) := by
      dsimp [T₂]
      rw [map_sum, sum_piFinAdd]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      have hterm : ∀ u₂, φ (MvPolynomial.C (d (Fin.append u₁ u₂)) *
          MvPolynomial.X (Sum.inr (Fin.append u₁ u₂))) =
          MvPolynomial.C (d (Fin.append u₁ u₂) * lam₂ u₁ u₂) * MvPolynomial.X (Sum.inr u₁) := by
        intro u₂; rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hφ_inr,
          ← mul_assoc, ← map_mul]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, d']
    have hS₁' : φ S₁ = MvPolynomial.C (c' ones_k₁) * MvPolynomial.X (Sum.inl ones_k₁) := by
      dsimp [S₁, ones_k₁]
      rw [map_sum]
      have hterm : ∀ s₂, φ (MvPolynomial.C (c (Fin.append (fun _ ↦ true) s₂)) *
          MvPolynomial.X (Sum.inl (Fin.append (fun _ ↦ true) s₂))) =
          MvPolynomial.C (c (Fin.append (fun _ ↦ true) s₂) * lam₁ (fun _ ↦ true) s₂) *
            MvPolynomial.X (Sum.inl (fun _ ↦ true)) := by
        intro s₂; rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hφ_inl,
          ← mul_assoc, ← map_mul]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum]
      rfl
    have hS₂' : φ S₂ = MvPolynomial.C (d' ones_m₁) * MvPolynomial.X (Sum.inr ones_m₁) := by
      dsimp [S₂, ones_m₁]
      rw [map_sum]
      have hterm : ∀ u₂, φ (MvPolynomial.C (d (Fin.append (fun _ ↦ true) u₂)) *
          MvPolynomial.X (Sum.inr (Fin.append (fun _ ↦ true) u₂))) =
          MvPolynomial.C (d (Fin.append (fun _ ↦ true) u₂) * lam₂ (fun _ ↦ true) u₂) *
            MvPolynomial.X (Sum.inr (fun _ ↦ true)) := by
        intro u₂; rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hφ_inr,
          ← mul_assoc, ← map_mul]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum]
      rfl
    rw [map_sub, map_mul, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      hT₁', hT₂', hS₁', hS₂']
    simp only [map_mul]
    ring
  obtain ⟨hP'_indec, hP'_irr⟩ :=
    indecomposable_two_block_diag hk₁ hm₁ c' d' α hc'1 hd'1 ⟨s₁_0, hs₁_ne, hc's₀⟩
      ⟨u₁_0, hu₁_ne, hd'u₀⟩ hα
  have hP_homog : ∀ i : Fin 2, P.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) 1 := by
    intro i
    have hT₁ : T₁.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 0 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun s _ ↦ by
        have hw := (MvPolynomial.isWeightedHomogeneous_C _ (c s)).mul
          (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v ↦ if blk v = i then 1 else 0) (Sum.inl s))
        fin_cases i <;> simpa [blk] using hw
    have hT₂ : T₂.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 1 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun u _ ↦ by
        have hw := (MvPolynomial.isWeightedHomogeneous_C _ (d u)).mul
          (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v ↦ if blk v = i then 1 else 0) (Sum.inr u))
        fin_cases i <;> simpa [blk] using hw
    have hS₁ : S₁.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 0 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun s₂ _ ↦ by
        have hw := (MvPolynomial.isWeightedHomogeneous_C _
          (c (Fin.append ones_k₁ s₂))).mul
          (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v ↦ if blk v = i then 1 else 0)
            (Sum.inl (Fin.append ones_k₁ s₂)))
        fin_cases i <;> simpa [blk, ones_k₁] using hw
    have hS₂ : S₂.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 1 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun u₂ _ ↦ by
        have hw := (MvPolynomial.isWeightedHomogeneous_C _
          (d (Fin.append ones_m₁ u₂))).mul
          (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v ↦ if blk v = i then 1 else 0)
            (Sum.inr (Fin.append ones_m₁ u₂)))
        fin_cases i <;> simpa [blk, ones_m₁] using hw
    exact sub_mul_weightedHomogeneous_one _ α (by fin_cases i <;> rfl) hT₁ hT₂ hS₁ hS₂
  have hmulti : IsMultilinearPoly P := by
    have hdisj12 : Disjoint T₁.vars T₂.vars := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx1)
      obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx2)
      exact Sum.inl_ne_inr
        ((Finset.mem_singleton.mp (vars_C_mul_X_le (c s) (Sum.inl s : σ) hxs)).symm.trans
          (Finset.mem_singleton.mp (vars_C_mul_X_le (d u) (Sum.inr u : σ) hxu)))
    have hdisjS : Disjoint (MvPolynomial.C α * S₁).vars S₂.vars :=
      disjoint_C_mul_left_of_disjoint α <| by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨s₂, _, hxs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx1)
        obtain ⟨u₂, _, hxu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx2)
        exact Sum.inl_ne_inr ((Finset.mem_singleton.mp (vars_C_mul_X_le _
          (Sum.inl (Fin.append ones_k₁ s₂) : σ) hxs)).symm.trans
          (Finset.mem_singleton.mp (vars_C_mul_X_le _
            (Sum.inr (Fin.append ones_m₁ u₂) : σ) hxu)))
    exact isMultilinearPoly_sub
      (isMultilinearPoly_mul_of_disjoint_vars
        (isMultilinearPoly_sum _ _ fun s _ ↦ isMultilinearPoly_C_mul_X _ _)
        (isMultilinearPoly_sum _ _ fun u _ ↦ isMultilinearPoly_C_mul_X _ _) hdisj12)
      (isMultilinearPoly_mul_of_disjoint_vars
        (isMultilinearPoly_mul_of_disjoint_vars (fun _ ↦ by simp)
          (isMultilinearPoly_sum _ _ fun s₂ _ ↦ isMultilinearPoly_C_mul_X _ _) (by simp))
        (isMultilinearPoly_sum _ _ fun u₂ _ ↦ isMultilinearPoly_C_mul_X _ _) hdisjS)
  exact subcube_irreducible_of_image blk blk' P φ (hφP ▸ hP'_irr) (hφP ▸ hP'_indec)
    hP_homog hmulti (fun v ↦ by
      rcases v with s | u <;>
        (simp only [φ, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]; exact ⟨_, _, rfl, rfl⟩)) 0

private lemma sum_append_bilinear {σ : Type*} {m₁ m₂ n₁ n₂ : ℕ}
    (d : (Fin (m₁ + m₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ)
    (lam₂ : (Fin m₂ → Bool) → ℂ) (lam₃ : (Fin n₂ → Bool) → ℂ)
    (X₁ : (Fin m₁ → Bool) → MvPolynomial σ ℂ)
    (X₂ : (Fin n₁ → Bool) → MvPolynomial σ ℂ) :
    (∑ u : Fin (m₁ + m₂) → Bool, ∑ v : Fin (n₁ + n₂) → Bool,
      MvPolynomial.C (d u v) *
        (MvPolynomial.C (lam₂ fun j ↦ u (Fin.natAdd m₁ j)) * X₁ (fun i ↦ u (Fin.castAdd m₂ i))) *
        (MvPolynomial.C (lam₃ fun j ↦ v (Fin.natAdd n₁ j)) * X₂ (fun i ↦ v (Fin.castAdd n₂ i)))) =
      ∑ u₁ : Fin m₁ → Bool, ∑ v₁ : Fin n₁ → Bool,
        MvPolynomial.C (∑ u₂, ∑ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) * lam₂ u₂ * lam₃ v₂) *
          X₁ u₁ * X₂ v₁ := by
  rw [sum_piFinAdd]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  simp_rw [sum_piFinAdd (k₁ := n₁) (k₂ := n₂), Fin.append_left, Fin.append_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  have hterm : ∀ u₂ v₂, MvPolynomial.C (d (Fin.append u₁ u₂) (Fin.append v₁ v₂)) *
      (MvPolynomial.C (lam₂ u₂) * X₁ u₁) * (MvPolynomial.C (lam₃ v₂) * X₂ v₁) =
      MvPolynomial.C (d (Fin.append u₁ u₂) (Fin.append v₁ v₂) * lam₂ u₂ * lam₃ v₂) *
        X₁ u₁ * X₂ v₁ := fun u₂ v₂ ↦ by
    simp only [map_mul]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← map_sum]

private lemma sum_sub_bilinear {σ : Type*} {m₁ m₂ n₁ n₂ : ℕ}
    (d : (Fin (m₁ + m₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ)
    (lam₂ : (Fin m₂ → Bool) → ℂ) (lam₃ : (Fin n₂ → Bool) → ℂ)
    (X₁ X₂ : MvPolynomial σ ℂ) :
    (∑ u₂ : Fin m₂ → Bool, ∑ v₂ : Fin n₂ → Bool,
      MvPolynomial.C (d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂)) *
        (MvPolynomial.C (lam₂ u₂) * X₁) * (MvPolynomial.C (lam₃ v₂) * X₂)) =
      MvPolynomial.C (∑ u₂, ∑ v₂,
        d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂) * lam₂ u₂ * lam₃ v₂) *
        X₁ * X₂ := by
  have hterm : ∀ u₂ v₂,
      MvPolynomial.C (d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂)) *
        (MvPolynomial.C (lam₂ u₂) * X₁) * (MvPolynomial.C (lam₃ v₂) * X₂) =
      MvPolynomial.C (d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂) *
        lam₂ u₂ * lam₃ v₂) * X₁ * X₂ := fun u₂ v₂ ↦ by
    simp only [map_mul]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← map_sum]

/-- Indecomposability and irreducibility of the three-block subcube-sum multilinear polynomial over
`ℂ`. -/
theorem indecomposable_three_block_sub {k₁ k₂ m₁ m₂ n₁ n₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁)
    (c : (Fin (k₁ + k₂) → Bool) → ℂ)
    (d : (Fin (m₁ + m₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ) (α : ℂ)
    (hc1 : ∃ s₂, c (Fin.append (fun _ ↦ true) s₂) ≠ 0)
    (hd1 : ∃ u₂ v₂, d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂) ≠ 0)
    (hcs : ∃ s₁ ≠ (fun _ ↦ true), ∃ s₂, c (Fin.append s₁ s₂) ≠ 0)
    (hdu : ∃ u₁ ≠ (fun _ ↦ true), ∃ u₂ v₁ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0)
    (hdv : ∃ u₁ u₂, ∃ v₁ ≠ (fun _ ↦ true), ∃ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0)
    (hα : α ≠ 0) :
    let σ := (Fin (k₁ + k₂) → Bool) ⊕ (Fin (m₁ + m₂) → Bool) ⊕ (Fin (n₁ + n₂) → Bool)
    let T₁ : MvPolynomial σ ℂ := ∑ s, MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s)
    let T₂ : MvPolynomial σ ℂ := ∑ u, ∑ v, MvPolynomial.C (d u v) *
      MvPolynomial.X (Sum.inr (Sum.inl u)) * MvPolynomial.X (Sum.inr (Sum.inr v))
    let S₁ : MvPolynomial σ ℂ := ∑ s₂, MvPolynomial.C (c (Fin.append (fun _ ↦ true) s₂)) *
      MvPolynomial.X (Sum.inl (Fin.append (fun _ ↦ true) s₂))
    let S₂ : MvPolynomial σ ℂ := ∑ u₂, ∑ v₂,
      MvPolynomial.C (d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂)) *
        MvPolynomial.X (Sum.inr (Sum.inl (Fin.append (fun _ ↦ true) u₂))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Fin.append (fun _ ↦ true) v₂)))
    let P := T₁ * T₂ - MvPolynomial.C α * S₁ * S₂
    IsIndecomposablePoly P ∧ Irreducible P := by
  intro σ T₁ T₂ S₁ S₂ P
  classical
  let ones_k₁ : Fin k₁ → Bool := fun _ ↦ true
  let ones_m₁ : Fin m₁ → Bool := fun _ ↦ true
  let ones_n₁ : Fin n₁ → Bool := fun _ ↦ true
  let blk : σ → Fin 3 := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
  obtain ⟨s₂_dot, hs₂_dot⟩ := hc1
  obtain ⟨s₁_0, hs₁_ne, s₂_ddot, hs₂_ddot⟩ := hcs
  let lam₁ : (Fin k₁ → Bool) → (Fin k₂ → Bool) → ℂ := fun s₁ s₂ ↦
    if s₁ = ones_k₁ then (if s₂ = s₂_dot then 1 else 0) else (if s₂ = s₂_ddot then 1 else 0)
  let c' : (Fin k₁ → Bool) → ℂ := fun s₁ ↦ ∑ s₂, c (Fin.append s₁ s₂) * lam₁ s₁ s₂
  have hc'1 : c' ones_k₁ ≠ 0 := by simpa [c', lam₁] using hs₂_dot
  have hc's₀ : c' s₁_0 ≠ 0 := by
    dsimp [c', lam₁]; split_ifs with h
    · exact absurd h hs₁_ne
    · simp [hs₂_ddot]
  obtain ⟨u₁_0, hu₁_ne, u₂_a, v₁_a, v₂_a, hdu_nz⟩ := hdu
  obtain ⟨u₁_b, u₂_b, v₁_0, hv₁_ne, v₂_b, hdv_nz⟩ := hdv
  obtain ⟨lam₂, lam₃, hd'1, hd'u₀, hd'v₀⟩ := exists_bilinear_three_ne_zero
    (fun u₂ v₂ ↦ d (Fin.append ones_m₁ u₂) (Fin.append ones_n₁ v₂))
    (fun u₂ v₂ ↦ d (Fin.append u₁_0 u₂) (Fin.append v₁_a v₂))
    (fun u₂ v₂ ↦ d (Fin.append u₁_b u₂) (Fin.append v₁_0 v₂))
    hd1 ⟨u₂_a, v₂_a, hdu_nz⟩ ⟨u₂_b, v₂_b, hdv_nz⟩
  let d' : (Fin m₁ → Bool) → (Fin n₁ → Bool) → ℂ := fun u₁ v₁ ↦
    ∑ u₂, ∑ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) * lam₂ u₂ * lam₃ v₂
  let σ' := (Fin k₁ → Bool) ⊕ (Fin m₁ → Bool) ⊕ (Fin n₁ → Bool)
  let blk' : σ' → Fin 3 := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ' ℂ := MvPolynomial.aeval
    (Sum.elim
      (fun s ↦ MvPolynomial.C (lam₁ (fun i ↦ s (Fin.castAdd k₂ i)) (fun j ↦ s (Fin.natAdd k₁ j))) *
        MvPolynomial.X (Sum.inl (fun i ↦ s (Fin.castAdd k₂ i))))
      (Sum.elim
        (fun u ↦ MvPolynomial.C (lam₂ (fun j ↦ u (Fin.natAdd m₁ j))) *
          MvPolynomial.X (Sum.inr (Sum.inl (fun i ↦ u (Fin.castAdd m₂ i)))))
        (fun v ↦ MvPolynomial.C (lam₃ (fun j ↦ v (Fin.natAdd n₁ j))) *
          MvPolynomial.X (Sum.inr (Sum.inr (fun i ↦ v (Fin.castAdd n₂ i)))))))
  have hφ_inl : ∀ s₁ s₂, φ (MvPolynomial.X (Sum.inl (Fin.append s₁ s₂))) =
      MvPolynomial.C (lam₁ s₁ s₂) * MvPolynomial.X (Sum.inl s₁) := fun s₁ s₂ ↦ by
    simp [φ, Fin.append_left, Fin.append_right]
  have hφP : φ P =
      (∑ s₁, MvPolynomial.C (c' s₁) * MvPolynomial.X (Sum.inl s₁)) *
        (∑ u₁, ∑ v₁, MvPolynomial.C (d' u₁ v₁) * MvPolynomial.X (Sum.inr (Sum.inl u₁)) *
          MvPolynomial.X (Sum.inr (Sum.inr v₁))) -
        MvPolynomial.C (α * c' ones_k₁ * d' ones_m₁ ones_n₁) *
          MvPolynomial.X (Sum.inl ones_k₁) * MvPolynomial.X (Sum.inr (Sum.inl ones_m₁)) *
          MvPolynomial.X (Sum.inr (Sum.inr ones_n₁)) := by
    have hT₁' : φ T₁ = ∑ s₁, MvPolynomial.C (c' s₁) * MvPolynomial.X (Sum.inl s₁) := by
      dsimp [T₁]
      rw [map_sum, sum_piFinAdd]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      have hterm : ∀ s₂, φ (MvPolynomial.C (c (Fin.append s₁ s₂)) *
          MvPolynomial.X (Sum.inl (Fin.append s₁ s₂))) =
          MvPolynomial.C (c (Fin.append s₁ s₂) * lam₁ s₁ s₂) * MvPolynomial.X (Sum.inl s₁) := by
        intro s₂; rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hφ_inl,
          ← mul_assoc, ← map_mul]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, c']
    have hT₂' : φ T₂ = ∑ u₁, ∑ v₁, MvPolynomial.C (d' u₁ v₁) *
        MvPolynomial.X (Sum.inr (Sum.inl u₁)) * MvPolynomial.X (Sum.inr (Sum.inr v₁)) := by
      simp only [T₂, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl, φ]
      exact sum_append_bilinear d lam₂ lam₃
        (fun u₁ ↦ MvPolynomial.X (Sum.inr (Sum.inl u₁)))
        (fun v₁ ↦ MvPolynomial.X (Sum.inr (Sum.inr v₁)))
    have hS₁' : φ S₁ = MvPolynomial.C (c' ones_k₁) * MvPolynomial.X (Sum.inl ones_k₁) := by
      dsimp [S₁, ones_k₁]
      rw [map_sum]
      have hterm : ∀ s₂, φ (MvPolynomial.C (c (Fin.append (fun _ ↦ true) s₂)) *
          MvPolynomial.X (Sum.inl (Fin.append (fun _ ↦ true) s₂))) =
          MvPolynomial.C (c (Fin.append (fun _ ↦ true) s₂) * lam₁ (fun _ ↦ true) s₂) *
            MvPolynomial.X (Sum.inl (fun _ ↦ true)) := by
        intro s₂; rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hφ_inl,
          ← mul_assoc, ← map_mul]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum]
      rfl
    have hS₂' : φ S₂ = MvPolynomial.C (d' ones_m₁ ones_n₁) *
        MvPolynomial.X (Sum.inr (Sum.inl ones_m₁)) *
        MvPolynomial.X (Sum.inr (Sum.inr ones_n₁)) := by
      simp only [S₂, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl, Fin.append_left, Fin.append_right, φ]
      exact sum_sub_bilinear d lam₂ lam₃
        (MvPolynomial.X (Sum.inr (Sum.inl ones_m₁)))
        (MvPolynomial.X (Sum.inr (Sum.inr ones_n₁)))
    rw [map_sub, map_mul, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      hT₁', hT₂', hS₁', hS₂']
    simp only [map_mul]
    ring
  obtain ⟨hP'_indec, hP'_irr⟩ :=
    indecomposable_three_block_diag hk₁ hm₁ hn₁ c' d' α hc'1 hd'1 ⟨s₁_0, hs₁_ne, hc's₀⟩
      ⟨u₁_0, hu₁_ne, v₁_a, hd'u₀⟩ ⟨u₁_b, v₁_0, hv₁_ne, hd'v₀⟩ hα
  have hP_homog : ∀ i : Fin 3, P.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) 1 := by
    intro i
    have hT₁ : T₁.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 0 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun s _ ↦ by
        have hw := (MvPolynomial.isWeightedHomogeneous_C _ (c s)).mul
          (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v ↦ if blk v = i then 1 else 0) (Sum.inl s))
        fin_cases i <;> simpa [blk] using hw
    have hT₂ : T₂.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 1 ∨ i = 2 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun u _ ↦
        isWeightedHomogeneous_sum _ _ _ _ fun v _ ↦ by
          have hw := ((MvPolynomial.isWeightedHomogeneous_C _ (d u v)).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v ↦ if blk v = i then 1 else 0)
              (Sum.inr (Sum.inl u)))).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v ↦ if blk v = i then 1 else 0)
              (Sum.inr (Sum.inr v)))
          fin_cases i <;> simpa [blk] using hw
    have hS₁ : S₁.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 0 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun s₂ _ ↦ by
        have hw := (MvPolynomial.isWeightedHomogeneous_C _
          (c (Fin.append ones_k₁ s₂))).mul
          (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v ↦ if blk v = i then 1 else 0)
            (Sum.inl (Fin.append ones_k₁ s₂)))
        fin_cases i <;> simpa [blk, ones_k₁] using hw
    have hS₂ : S₂.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 1 ∨ i = 2 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun u₂ _ ↦
        isWeightedHomogeneous_sum _ _ _ _ fun v₂ _ ↦ by
          have hw := ((MvPolynomial.isWeightedHomogeneous_C _
            (d (Fin.append ones_m₁ u₂) (Fin.append ones_n₁ v₂))).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v ↦ if blk v = i then 1 else 0)
              (Sum.inr (Sum.inl (Fin.append ones_m₁ u₂))))).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ (fun v ↦ if blk v = i then 1 else 0)
              (Sum.inr (Sum.inr (Fin.append ones_n₁ v₂))))
          fin_cases i <;> simpa [blk, ones_m₁, ones_n₁] using hw
    exact sub_mul_weightedHomogeneous_one _ α (by fin_cases i <;> rfl) hT₁ hT₂ hS₁ hS₂
  have hmulti : IsMultilinearPoly P := by
    have hdisj12 : Disjoint T₁.vars T₂.vars := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx1)
      have h1 := Finset.mem_singleton.mp (vars_C_mul_X_le (c s) (Sum.inl s : σ) hxs)
      obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx2)
      obtain ⟨v, _, hxv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hxu)
      have h2 := vars_C_mul_X_mul_X_le (d u v)
        (Sum.inr (Sum.inl u) : σ) (Sum.inr (Sum.inr v)) hxv
      rcases Finset.mem_insert.mp h2 with h | h
      · exact Sum.inl_ne_inr (h1.symm.trans h)
      · exact Sum.inl_ne_inr (h1.symm.trans (Finset.mem_singleton.mp h))
    have hdisjS : Disjoint (MvPolynomial.C α * S₁).vars S₂.vars :=
      disjoint_C_mul_left_of_disjoint α <| by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨s₂, _, hxs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx1)
        have h1 := Finset.mem_singleton.mp
          (vars_C_mul_X_le _ (Sum.inl (Fin.append ones_k₁ s₂) : σ) hxs)
        obtain ⟨u₂, _, hxu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx2)
        obtain ⟨v₂, _, hxv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hxu)
        have h2 := vars_C_mul_X_mul_X_le
          (d (Fin.append ones_m₁ u₂) (Fin.append ones_n₁ v₂))
          (Sum.inr (Sum.inl (Fin.append ones_m₁ u₂)) : σ)
          (Sum.inr (Sum.inr (Fin.append ones_n₁ v₂))) hxv
        rcases Finset.mem_insert.mp h2 with h | h
        · exact Sum.inl_ne_inr (h1.symm.trans h)
        · exact Sum.inl_ne_inr (h1.symm.trans (Finset.mem_singleton.mp h))
    exact isMultilinearPoly_sub
      (isMultilinearPoly_mul_of_disjoint_vars
        (isMultilinearPoly_sum _ _ fun s _ ↦ isMultilinearPoly_C_mul_X _ _)
        (isMultilinearPoly_sum _ _ fun u _ ↦
          isMultilinearPoly_sum _ _ fun v _ ↦ isMultilinearPoly_C_mul_X_mul_X _ (by simp))
        hdisj12)
      (isMultilinearPoly_mul_of_disjoint_vars
        (isMultilinearPoly_mul_of_disjoint_vars (fun _ ↦ by simp)
          (isMultilinearPoly_sum _ _ fun s₂ _ ↦ isMultilinearPoly_C_mul_X _ _) (by simp))
        (isMultilinearPoly_sum _ _ fun u₂ _ ↦
          isMultilinearPoly_sum _ _ fun v₂ _ ↦ isMultilinearPoly_C_mul_X_mul_X _ (by simp))
        hdisjS)
  exact subcube_irreducible_of_image blk blk' P φ (hφP ▸ hP'_irr) (hφP ▸ hP'_indec)
    hP_homog hmulti (fun v ↦ by
      rcases v with s | u | v <;>
        (simp only [φ, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]; exact ⟨_, _, rfl, rfl⟩)) 0

/-- Indecomposability and irreducibility of the four-block subcube-sum multilinear polynomial
over `ℂ`. -/
theorem indecomposable_four_block_sub {k₁ k₂ l₁ l₂ m₁ m₂ n₁ n₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hl₁ : 1 ≤ l₁) (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁)
    (c : (Fin (k₁ + k₂) → Bool) → (Fin (l₁ + l₂) → Bool) → ℂ)
    (d : (Fin (m₁ + m₂) → Bool) → (Fin (n₁ + n₂) → Bool) → ℂ) (α : ℂ)
    (hc1 : ∃ s₂ t₂, c (Fin.append (fun _ ↦ true) s₂) (Fin.append (fun _ ↦ true) t₂) ≠ 0)
    (hd1 : ∃ u₂ v₂, d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂) ≠ 0)
    (hcs : ∃ s₁ ≠ (fun _ ↦ true), ∃ s₂ t₁ t₂, c (Fin.append s₁ s₂) (Fin.append t₁ t₂) ≠ 0)
    (hct : ∃ s₁ s₂, ∃ t₁ ≠ (fun _ ↦ true), ∃ t₂, c (Fin.append s₁ s₂) (Fin.append t₁ t₂) ≠ 0)
    (hdu : ∃ u₁ ≠ (fun _ ↦ true), ∃ u₂ v₁ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0)
    (hdv : ∃ u₁ u₂, ∃ v₁ ≠ (fun _ ↦ true), ∃ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) ≠ 0)
    (hα : α ≠ 0) :
    let σ := (Fin (k₁ + k₂) → Bool) ⊕ (Fin (l₁ + l₂) → Bool) ⊕
      (Fin (m₁ + m₂) → Bool) ⊕ (Fin (n₁ + n₂) → Bool)
    let T₁ : MvPolynomial σ ℂ := ∑ s, ∑ t, MvPolynomial.C (c s t) *
      MvPolynomial.X (Sum.inl s) * MvPolynomial.X (Sum.inr (Sum.inl t))
    let T₂ : MvPolynomial σ ℂ := ∑ u, ∑ v, MvPolynomial.C (d u v) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u))) *
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v)))
    let S₁ : MvPolynomial σ ℂ := ∑ s₂, ∑ t₂,
      MvPolynomial.C (c (Fin.append (fun _ ↦ true) s₂) (Fin.append (fun _ ↦ true) t₂)) *
        MvPolynomial.X (Sum.inl (Fin.append (fun _ ↦ true) s₂)) *
        MvPolynomial.X (Sum.inr (Sum.inl (Fin.append (fun _ ↦ true) t₂)))
    let S₂ : MvPolynomial σ ℂ := ∑ u₂, ∑ v₂,
      MvPolynomial.C (d (Fin.append (fun _ ↦ true) u₂) (Fin.append (fun _ ↦ true) v₂)) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (Fin.append (fun _ ↦ true) u₂)))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Fin.append (fun _ ↦ true) v₂))))
    let P := T₁ * T₂ - MvPolynomial.C α * S₁ * S₂
    IsIndecomposablePoly P ∧ Irreducible P := by
  intro σ T₁ T₂ S₁ S₂ P
  classical
  let ones_k₁ : Fin k₁ → Bool := fun _ ↦ true
  let ones_l₁ : Fin l₁ → Bool := fun _ ↦ true
  let ones_m₁ : Fin m₁ → Bool := fun _ ↦ true
  let ones_n₁ : Fin n₁ → Bool := fun _ ↦ true
  let blk : σ → Fin 4 := Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 3)))
  obtain ⟨s₁_0, hs₁_ne, s₂_a, t₁_a, t₂_a, hcs_nz⟩ := hcs
  obtain ⟨s₁_b, s₂_b, t₁_0, ht₁_ne, t₂_b, hct_nz⟩ := hct
  obtain ⟨lam₁, lam₂, hc'1, hc's₀, hc't₀⟩ := exists_bilinear_three_ne_zero
    (fun s₂ t₂ ↦ c (Fin.append ones_k₁ s₂) (Fin.append ones_l₁ t₂))
    (fun s₂ t₂ ↦ c (Fin.append s₁_0 s₂) (Fin.append t₁_a t₂))
    (fun s₂ t₂ ↦ c (Fin.append s₁_b s₂) (Fin.append t₁_0 t₂))
    hc1 ⟨s₂_a, t₂_a, hcs_nz⟩ ⟨s₂_b, t₂_b, hct_nz⟩
  obtain ⟨u₁_0, hu₁_ne, u₂_a, v₁_a, v₂_a, hdu_nz⟩ := hdu
  obtain ⟨u₁_b, u₂_b, v₁_0, hv₁_ne, v₂_b, hdv_nz⟩ := hdv
  obtain ⟨lam₃, lam₄, hd'1, hd'u₀, hd'v₀⟩ := exists_bilinear_three_ne_zero
    (fun u₂ v₂ ↦ d (Fin.append ones_m₁ u₂) (Fin.append ones_n₁ v₂))
    (fun u₂ v₂ ↦ d (Fin.append u₁_0 u₂) (Fin.append v₁_a v₂))
    (fun u₂ v₂ ↦ d (Fin.append u₁_b u₂) (Fin.append v₁_0 v₂))
    hd1 ⟨u₂_a, v₂_a, hdu_nz⟩ ⟨u₂_b, v₂_b, hdv_nz⟩
  let c' : (Fin k₁ → Bool) → (Fin l₁ → Bool) → ℂ := fun s₁ t₁ ↦
    ∑ s₂, ∑ t₂, c (Fin.append s₁ s₂) (Fin.append t₁ t₂) * lam₁ s₂ * lam₂ t₂
  let d' : (Fin m₁ → Bool) → (Fin n₁ → Bool) → ℂ := fun u₁ v₁ ↦
    ∑ u₂, ∑ v₂, d (Fin.append u₁ u₂) (Fin.append v₁ v₂) * lam₃ u₂ * lam₄ v₂
  let σ' := (Fin k₁ → Bool) ⊕ (Fin l₁ → Bool) ⊕ (Fin m₁ → Bool) ⊕ (Fin n₁ → Bool)
  let blk' : σ' → Fin 4 := Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 3)))
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ' ℂ := MvPolynomial.aeval
    (Sum.elim
      (fun s ↦ MvPolynomial.C (lam₁ (fun j ↦ s (Fin.natAdd k₁ j))) *
        MvPolynomial.X (Sum.inl (fun i ↦ s (Fin.castAdd k₂ i))))
      (Sum.elim
        (fun t ↦ MvPolynomial.C (lam₂ (fun j ↦ t (Fin.natAdd l₁ j))) *
          MvPolynomial.X (Sum.inr (Sum.inl (fun i ↦ t (Fin.castAdd l₂ i)))))
        (Sum.elim
          (fun u ↦ MvPolynomial.C (lam₃ (fun j ↦ u (Fin.natAdd m₁ j))) *
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (fun i ↦ u (Fin.castAdd m₂ i))))))
          (fun v ↦ MvPolynomial.C (lam₄ (fun j ↦ v (Fin.natAdd n₁ j))) *
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (fun i ↦ v (Fin.castAdd n₂ i)))))))))
  have hφP : φ P =
      (∑ s₁, ∑ t₁, MvPolynomial.C (c' s₁ t₁) * MvPolynomial.X (Sum.inl s₁) *
        MvPolynomial.X (Sum.inr (Sum.inl t₁))) *
      (∑ u₁, ∑ v₁, MvPolynomial.C (d' u₁ v₁) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u₁))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v₁)))) -
      MvPolynomial.C (α * c' ones_k₁ ones_l₁ * d' ones_m₁ ones_n₁) *
        MvPolynomial.X (Sum.inl ones_k₁) * MvPolynomial.X (Sum.inr (Sum.inl ones_l₁)) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl ones_m₁))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ones_n₁))) := by
    have hT₁' : φ T₁ = ∑ s₁, ∑ t₁, MvPolynomial.C (c' s₁ t₁) * MvPolynomial.X (Sum.inl s₁) *
        MvPolynomial.X (Sum.inr (Sum.inl t₁)) := by
      simp only [T₁, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, φ]
      exact sum_append_bilinear c lam₁ lam₂
        (fun s₁ ↦ MvPolynomial.X (Sum.inl s₁))
        (fun t₁ ↦ MvPolynomial.X (Sum.inr (Sum.inl t₁)))
    have hT₂' : φ T₂ = ∑ u₁, ∑ v₁, MvPolynomial.C (d' u₁ v₁) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u₁))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v₁))) := by
      simp only [T₂, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl, φ]
      exact sum_append_bilinear d lam₃ lam₄
        (fun u₁ ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u₁))))
        (fun v₁ ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr v₁))))
    have hS₁' : φ S₁ = MvPolynomial.C (c' ones_k₁ ones_l₁) *
        MvPolynomial.X (Sum.inl ones_k₁) * MvPolynomial.X (Sum.inr (Sum.inl ones_l₁)) := by
      simp only [S₁, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Fin.append_left, Fin.append_right, φ]
      exact sum_sub_bilinear c lam₁ lam₂
        (MvPolynomial.X (Sum.inl ones_k₁))
        (MvPolynomial.X (Sum.inr (Sum.inl ones_l₁)))
    have hS₂' : φ S₂ = MvPolynomial.C (d' ones_m₁ ones_n₁) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl ones_m₁))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ones_n₁))) := by
      simp only [S₂, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl, Fin.append_left, Fin.append_right, φ]
      exact sum_sub_bilinear d lam₃ lam₄
        (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl ones_m₁))))
        (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ones_n₁))))
    rw [map_sub, map_mul, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      hT₁', hT₂', hS₁', hS₂']
    simp only [map_mul]
    ring
  obtain ⟨hP'_indec, hP'_irr⟩ :=
    indecomposable_four_block_diag hk₁ hl₁ hm₁ hn₁ c' d' α hc'1 hd'1
      ⟨s₁_0, hs₁_ne, t₁_a, hc's₀⟩ ⟨s₁_b, t₁_0, ht₁_ne, hc't₀⟩
      ⟨u₁_0, hu₁_ne, v₁_a, hd'u₀⟩ ⟨u₁_b, v₁_0, hv₁_ne, hd'v₀⟩ hα
  have hP_homog : ∀ i : Fin 4, P.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0) 1 := by
    intro i
    have hT₁ : T₁.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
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
    have hS₁ : S₁.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 0 ∨ i = 1 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun s₂ _ ↦
        isWeightedHomogeneous_sum _ _ _ _ fun t₂ _ ↦ by
          have hw := ((MvPolynomial.isWeightedHomogeneous_C
            (fun v ↦ if blk v = i then 1 else 0)
            (c (Fin.append ones_k₁ s₂) (Fin.append ones_l₁ t₂))).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl (Fin.append ones_k₁ s₂)))).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ _
              (Sum.inr (Sum.inl (Fin.append ones_l₁ t₂))))
          fin_cases i <;> simpa [blk] using hw
    have hS₂ : S₂.IsWeightedHomogeneous (fun v ↦ if blk v = i then 1 else 0)
        (if i = 2 ∨ i = 3 then 1 else 0) :=
      isWeightedHomogeneous_sum _ _ _ _ fun u₂ _ ↦
        isWeightedHomogeneous_sum _ _ _ _ fun v₂ _ ↦ by
          have hw := ((MvPolynomial.isWeightedHomogeneous_C
            (fun v ↦ if blk v = i then 1 else 0)
            (d (Fin.append ones_m₁ u₂) (Fin.append ones_n₁ v₂))).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ _
              (Sum.inr (Sum.inr (Sum.inl (Fin.append ones_m₁ u₂)))))).mul
            (MvPolynomial.isWeightedHomogeneous_X ℂ _
              (Sum.inr (Sum.inr (Sum.inr (Fin.append ones_n₁ v₂)))))
          fin_cases i <;> simpa [blk] using hw
    exact sub_mul_weightedHomogeneous_one _ α (by fin_cases i <;> rfl) hT₁ hT₂ hS₁ hS₂
  have hmulti : IsMultilinearPoly P := by
    have hdisj12 : Disjoint T₁.vars T₂.vars := four_block_disjoint_vars c d
    have hdisjS : Disjoint (MvPolynomial.C α * S₁).vars S₂.vars :=
      disjoint_C_mul_left_of_disjoint α <| by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨s₂, _, hxs⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx1)
        obtain ⟨t₂, _, hxt⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hxs)
        have h1 := vars_C_mul_X_mul_X_le
          (c (Fin.append ones_k₁ s₂) (Fin.append ones_l₁ t₂))
          (Sum.inl (Fin.append ones_k₁ s₂) : σ)
          (Sum.inr (Sum.inl (Fin.append ones_l₁ t₂))) hxt
        obtain ⟨u₂, _, hxu⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hx2)
        obtain ⟨v₂, _, hxv⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hxu)
        have h2 := vars_C_mul_X_mul_X_le
          (d (Fin.append ones_m₁ u₂) (Fin.append ones_n₁ v₂))
          (Sum.inr (Sum.inr (Sum.inl (Fin.append ones_m₁ u₂))) : σ)
          (Sum.inr (Sum.inr (Sum.inr (Fin.append ones_n₁ v₂)))) hxv
        rcases Finset.mem_insert.mp h1 with a | a <;>
          rcases Finset.mem_insert.mp h2 with b | b
        · exact Sum.inl_ne_inr (a.symm.trans b)
        · exact Sum.inl_ne_inr (a.symm.trans (Finset.mem_singleton.mp b))
        · exact Sum.inl_ne_inr (Sum.inr.inj ((Finset.mem_singleton.mp a).symm.trans b))
        · exact Sum.inl_ne_inr
            (Sum.inr.inj ((Finset.mem_singleton.mp a).symm.trans (Finset.mem_singleton.mp b)))
    exact isMultilinearPoly_sub
      (isMultilinearPoly_mul_of_disjoint_vars
        (isMultilinearPoly_sum _ _ fun s _ ↦
          isMultilinearPoly_sum _ _ fun t _ ↦ isMultilinearPoly_C_mul_X_mul_X _ (by simp))
        (isMultilinearPoly_sum _ _ fun u _ ↦
          isMultilinearPoly_sum _ _ fun v _ ↦ isMultilinearPoly_C_mul_X_mul_X _ (by simp))
        hdisj12)
      (isMultilinearPoly_mul_of_disjoint_vars
        (isMultilinearPoly_mul_of_disjoint_vars (fun _ ↦ by simp)
          (isMultilinearPoly_sum _ _ fun s₂ _ ↦
            isMultilinearPoly_sum _ _ fun t₂ _ ↦ isMultilinearPoly_C_mul_X_mul_X _ (by simp))
          (by simp))
        (isMultilinearPoly_sum _ _ fun u₂ _ ↦
          isMultilinearPoly_sum _ _ fun v₂ _ ↦ isMultilinearPoly_C_mul_X_mul_X _ (by simp))
        hdisjS)
  exact subcube_irreducible_of_image blk blk' P φ (hφP ▸ hP'_irr) (hφP ▸ hP'_indec)
    hP_homog hmulti (fun v ↦ by
      rcases v with s | t | u | v <;>
        (simp only [φ, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]; exact ⟨_, _, rfl, rfl⟩)) 0

/-- Explicit counterexample witness showing that in the three-block diagonal irreducibility proof
(`arXiv:2504.06433v1`), choosing `r = 0` when `d_{1, v₀} ≠ 0` with `v₀ ≠ 1` annihilates the
rank-one correction term and produces a decomposable polynomial. -/
theorem lemma_3_4_zero_specialization_counterexample :
    ∃ (c : (Fin 1 → Bool) → ℂ) (d : (Fin 1 → Bool) → (Fin 1 → Bool) → ℂ) (α : ℂ)
      (v₀ : Fin 1 → Bool),
      c (fun _ ↦ true) ≠ 0 ∧
      d (fun _ ↦ true) (fun _ ↦ true) ≠ 0 ∧
      (∃ s ≠ (fun _ ↦ true), c s ≠ 0) ∧
      (∃ u ≠ (fun _ ↦ true), ∃ v, d u v ≠ 0) ∧
      (∃ u, ∃ v ≠ (fun _ ↦ true), d u v ≠ 0) ∧
      α ≠ 0 ∧
      d (fun _ ↦ true) v₀ ≠ 0 ∧
      (∃ u₀ ≠ (fun _ ↦ true), d u₀ v₀ ≠ 0) ∧
      let σ : Type := (Fin 1 → Bool) ⊕ (Fin 1 → Bool) ⊕ (Fin 1 → Bool)
      let T₁ : MvPolynomial σ ℂ := ∑ s, MvPolynomial.C (c s) * MvPolynomial.X (Sum.inl s)
      let T₂ : MvPolynomial σ ℂ := ∑ u, ∑ v, MvPolynomial.C (d u v) *
        MvPolynomial.X (Sum.inr (Sum.inl u)) * MvPolynomial.X (Sum.inr (Sum.inr v))
      let P : MvPolynomial σ ℂ := T₁ * T₂ -
        MvPolynomial.C (α * c (fun _ ↦ true) * d (fun _ ↦ true) (fun _ ↦ true)) *
        MvPolynomial.X (Sum.inl (fun _ ↦ true)) *
        MvPolynomial.X (Sum.inr (Sum.inl (fun _ ↦ true))) *
        MvPolynomial.X (Sum.inr (Sum.inr (fun _ ↦ true)))
      let b : (Fin 1 → Bool) → ℂ := fun v ↦
        (if v = v₀ then 1 else 0) + (if v = (fun _ ↦ true) then (0 : ℂ) else 0)
      let spec : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial ((Fin 1 → Bool) ⊕ (Fin 1 → Bool)) ℂ :=
        MvPolynomial.aeval
          (Sum.elim (fun s ↦ MvPolynomial.X (Sum.inl s))
            (Sum.elim (fun u ↦ MvPolynomial.X (Sum.inr u)) (fun v ↦ MvPolynomial.C (b v))))
      IsDecomposablePoly (spec P) := by
  refine ⟨fun _ ↦ 1, fun _ _ ↦ 1, 2, fun _ ↦ false, by norm_num, by norm_num,
    ⟨fun _ ↦ false, by decide, by norm_num⟩,
    ⟨fun _ ↦ false, by decide, fun _ ↦ false, by norm_num⟩,
    ⟨fun _ ↦ false, fun _ ↦ false, by decide, by norm_num⟩,
    by norm_num, by norm_num, ⟨fun _ ↦ false, by decide, by norm_num⟩, ?_⟩
  intro σ T₁ T₂ P b spec
  let o1 : Fin 1 → Bool := fun _ ↦ true
  let z1 : Fin 1 → Bool := fun _ ↦ false
  let τ : Type := (Fin 1 → Bool) ⊕ (Fin 1 → Bool)
  let g : MvPolynomial τ ℂ := MvPolynomial.X (Sum.inl o1) + MvPolynomial.X (Sum.inl z1)
  let h : MvPolynomial τ ℂ := MvPolynomial.X (Sum.inr o1) + MvPolynomial.X (Sum.inr z1)
  have hg_nc : ¬ IsConstPoly g := by
    intro hc
    obtain ⟨r, hr⟩ := isConstPoly_iff_exists_C.mp hc
    have hcoeff := congrArg (fun p : MvPolynomial τ ℂ ↦
      p.coeff (Finsupp.single (Sum.inl o1 : τ) 1)) hr
    have hne : (0 : τ →₀ ℕ) ≠ Finsupp.single (Sum.inl o1 : τ) 1 := by
      intro h0
      have h1 := DFunLike.congr_fun h0 (Sum.inl o1 : τ)
      rw [Finsupp.zero_apply, Finsupp.single_eq_same] at h1
      exact one_ne_zero h1.symm
    have hne2 : Finsupp.single (Sum.inl z1 : τ) 1 ≠ Finsupp.single (Sum.inl o1 : τ) 1 := by
      intro h0
      have h1 := DFunLike.congr_fun h0 (Sum.inl z1 : τ)
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at h1
      exact one_ne_zero h1
    simp [g, MvPolynomial.coeff_X, hne, hne2] at hcoeff
  have hh_nc : ¬ IsConstPoly h := by
    intro hc
    obtain ⟨r, hr⟩ := isConstPoly_iff_exists_C.mp hc
    have hcoeff := congrArg (fun p : MvPolynomial τ ℂ ↦
      p.coeff (Finsupp.single (Sum.inr o1 : τ) 1)) hr
    have hne : (0 : τ →₀ ℕ) ≠ Finsupp.single (Sum.inr o1 : τ) 1 := by
      intro h0
      have h1 := DFunLike.congr_fun h0 (Sum.inr o1 : τ)
      rw [Finsupp.zero_apply, Finsupp.single_eq_same] at h1
      exact one_ne_zero h1.symm
    have hne2 : Finsupp.single (Sum.inr z1 : τ) 1 ≠ Finsupp.single (Sum.inr o1 : τ) 1 := by
      intro h0
      have h1 := DFunLike.congr_fun h0 (Sum.inr z1 : τ)
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at h1
      exact one_ne_zero h1
    simp [h, MvPolynomial.coeff_X, hne, hne2] at hcoeff
  have hdisj : Disjoint g.vars h.vars := by
    have hg_sub : g.vars ⊆ {Sum.inl o1, Sum.inl z1} :=
      (MvPolynomial.vars_add_subset _ _).trans (by simp)
    have hh_sub : h.vars ⊆ {Sum.inr o1, Sum.inr z1} :=
      (MvPolynomial.vars_add_subset _ _).trans (by simp)
    refine Finset.disjoint_of_subset_left hg_sub (Finset.disjoint_of_subset_right hh_sub ?_)
    decide
  have hspec_eq : spec P = g * h := by
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ ↦ true, fun _ ↦ false} := by decide
    have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := by decide
    simp [P, T₁, T₂, spec, b, g, h, o1, z1, huniv, hne]
  exact ⟨g, h, hg_nc, hh_nc, hdisj, hspec_eq⟩


end SubcubeIrreducibilityResults

end Papers.arxiv_2504_06433
