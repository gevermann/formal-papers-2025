module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Johnson Dirichlet-Form Coupling and PSD Voting-Matrix Eigenvector Recovery

This module proves the two spectral recovery foundations used in `Recovery.lean`:
* `johnson_one_step_dirichlet_le`: 1-step vs `h`-step Johnson Dirichlet-form coupling.
* `psd_voting_topEigenvector_corr`: rank-1 eigenvector correlation bound for PSD voting matrices.
-/

public section

namespace Papers.arxiv_2510_03061

open scoped symmDiff Matrix

section JohnsonCouplingAndVoting

/-- **Johnson-graph 1-step vs `h`-step Dirichlet-form coupling**: for every real vector
`z : SubsetIdx n ℓ → ℝ` and every `1 ≤ h ≤ ℓ` with `ℓ + h + 1 ≤ n`,
`((ℓ * (n - ℓ)) : ℝ)⁻¹ * ∑_{|I ∆ J| = 2} (z I - z J)² ≤
  4 * ((ℓ.choose h * (n - ℓ).choose h) : ℝ)⁻¹ * ∑_{|I ∆ K| = 2 * h} (z I - z K)²`.
This elementary double-counting coupling replaces Johnson-scheme harmonic analysis in
`thm:recovery` for both even `r` (`h = r / 2`) and odd `r` (`h = r - 1`). -/
theorem johnson_one_step_dirichlet_le {n ℓ h : ℕ} (hh : 1 ≤ h) (hℓ : h ≤ ℓ)
    (hn : ℓ + h + 1 ≤ n) (z : SubsetIdx n ℓ → ℝ) :
    (∑ I : SubsetIdx n ℓ, ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦
        (I.1 ∆ J.1).card = 2), (z I - z J) ^ 2) / ((ℓ * (n - ℓ) : ℕ) : ℝ) ≤
      4 * ((∑ I : SubsetIdx n ℓ, ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦
        (I.1 ∆ K.1).card = 2 * h), (z I - z K) ^ 2) /
          ((ℓ.choose h * (n - ℓ).choose h : ℕ) : ℝ)) := by
  classical
  -- Define the set of coupled triples `(I, J, K)` with `|I ∆ J| = 2`, `K = (I ∩ J \ A) ∪ B`.
  let Triples : Finset (SubsetIdx n ℓ × SubsetIdx n ℓ × SubsetIdx n ℓ) :=
    Finset.univ.filter fun p ↦
      (p.1.1 ∆ p.2.1.1).card = 2 ∧
      (p.1.1 ∆ p.2.2.1).card = 2 * h ∧
      (p.2.1.1 ∆ p.2.2.1).card = 2 * h ∧
      p.2.2.1 ∩ (p.1.1 ∆ p.2.1.1) = ∅
  -- For fixed `(I, J)` with `|I ∆ J| = 2`, the number of valid `K` is
  -- `choose (ℓ - 1) (h - 1) * choose (n - ℓ - 1) h`.
  let c₁ : ℕ := (ℓ - 1).choose (h - 1) * (n - ℓ - 1).choose h
  let c₂ : ℕ := h * (n - ℓ - h)
  have hc₁_pos : 0 < c₁ := by
    refine Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hc₂_pos : 0 < c₂ := Nat.mul_pos (by omega) (by omega)
  -- Exact identity: `c₁ * ℓ * (n - ℓ) = c₂ * choose ℓ h * choose (n - ℓ) h`.
  have hratio : c₁ * (ℓ * (n - ℓ)) = c₂ * (ℓ.choose h * (n - ℓ).choose h) := by
    have hA : ℓ * (ℓ - 1).choose (h - 1) = h * ℓ.choose h := by
      have := Nat.add_one_mul_choose_eq (ℓ - 1) (h - 1)
      have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
      have hh1 : h - 1 + 1 = h := by omega
      rw [hℓ1, hh1] at this
      linarith
    have hB : (n - ℓ) * (n - ℓ - 1).choose h = (n - ℓ - h) * (n - ℓ).choose h := by
      have h1 := Nat.choose_mul_succ_eq (n - ℓ - 1) h
      have h2 : n - ℓ - 1 + 1 = n - ℓ := by omega
      rw [h2] at h1
      linarith
    calc c₁ * (ℓ * (n - ℓ))
        = (ℓ * (ℓ - 1).choose (h - 1)) * ((n - ℓ) * (n - ℓ - 1).choose h) := by
          dsimp only [c₁]; ring
      _ = (h * ℓ.choose h) * ((n - ℓ - h) * (n - ℓ).choose h) := by rw [hA, hB]
      _ = c₂ * (ℓ.choose h * (n - ℓ).choose h) := by dsimp only [c₂]; ring
  -- Fiber count 1: for each `(I, J)` with `|I ∆ J| = 2`, there are `c₁` valid `K`.
  have hfib1 : ∀ I J : SubsetIdx n ℓ, (I.1 ∆ J.1).card = 2 →
      (Finset.univ.filter fun K : SubsetIdx n ℓ ↦
        (I.1 ∆ K.1).card = 2 * h ∧ (J.1 ∆ K.1).card = 2 * h ∧
        K.1 ∩ (I.1 ∆ J.1) = ∅).card = c₁ := by
    intro I J hIJ
    have hIJ_sdiff : (I.1 \ J.1).card = 1 := by
      have := card_symmDiff_eq_two_mul_card_sdiff (I.2.trans J.2.symm); omega
    have hJI_sdiff : (J.1 \ I.1).card = 1 := by
      have := card_symmDiff_eq_two_mul_card_sdiff (J.2.trans I.2.symm)
      rw [symmDiff_comm] at this; omega
    have hInter : (I.1 ∩ J.1).card = ℓ - 1 := by
      have := Finset.card_sdiff_add_card_inter I.1 J.1
      rw [I.2, hIJ_sdiff] at this; omega
    have hUnion : (I.1 ∪ J.1).card = ℓ + 1 := by
      have := Finset.card_union_add_card_inter I.1 J.1
      rw [I.2, J.2, hInter] at this; omega
    have hComp : (Finset.univ \ (I.1 ∪ J.1)).card = n - ℓ - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hUnion]
      omega
    -- Bijection with `((I ∩ J).powersetCard (h - 1)) ×ˢ ((univ \ (I ∪ J)).powersetCard h)`
    -- via `K ↦ ((I ∩ J) \ K, K \ (I ∪ J))` and `(A, B) ↦ ((I ∩ J) \ A) ∪ B`.
    let S_pair := (I.1 ∩ J.1).powersetCard (h - 1) ×ˢ (Finset.univ \ (I.1 ∪ J.1)).powersetCard h
    have hcard_S : S_pair.card = c₁ := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hInter, hComp]
    rw [← hcard_S]
    refine Finset.card_bij
      (fun K _ ↦ ((I.1 ∩ J.1) \ K.1, K.1 \ (I.1 ∪ J.1)))
      (fun K hK ↦ ?_) (fun K₁ hK₁ K₂ hK₂ heq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
      rcases hK with ⟨hIK, hJK, hdisj⟩
      have hKdisjI : K.1 ∩ (I.1 \ J.1) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        rintro ⟨hxK, hxIJ⟩
        have : x ∈ K.1 ∩ (I.1 ∆ J.1) := Finset.mem_inter.mpr ⟨hxK,
          Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hxIJ))⟩
        rw [hdisj] at this; exact Finset.notMem_empty x this
      have hKdisjJ : K.1 ∩ (J.1 \ I.1) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        rintro ⟨hxK, hxJI⟩
        have : x ∈ K.1 ∩ (I.1 ∆ J.1) := Finset.mem_inter.mpr ⟨hxK,
          Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hxJI))⟩
        rw [hdisj] at this; exact Finset.notMem_empty x this
      have hIK_sdiff : (I.1 \ K.1).card = h := by
        have := card_symmDiff_eq_two_mul_card_sdiff (I.2.trans K.2.symm); omega
      have hKI_sdiff : (K.1 \ I.1).card = h := by
        have := card_symmDiff_eq_two_mul_card_sdiff (K.2.trans I.2.symm)
        rw [symmDiff_comm] at this; omega
      have hIK_eq : I.1 \ K.1 = ((I.1 ∩ J.1) \ K.1) ∪ (I.1 \ J.1) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro ⟨hxI, hxK⟩
          by_cases hxJ : x ∈ J.1
          · exact Or.inl ⟨⟨hxI, hxJ⟩, hxK⟩
          · exact Or.inr ⟨hxI, hxJ⟩
        · rintro (⟨⟨hxI, _⟩, hxK⟩ | ⟨hxI, hxJ⟩)
          · exact ⟨hxI, hxK⟩
          · refine ⟨hxI, fun hxK ↦ ?_⟩
            have : x ∈ K.1 ∩ (I.1 \ J.1) :=
              Finset.mem_inter.mpr ⟨hxK, Finset.mem_sdiff.mpr ⟨hxI, hxJ⟩⟩
            rw [hKdisjI] at this; exact Finset.notMem_empty x this
      have hKI_eq : K.1 \ (I.1 ∪ J.1) = K.1 \ I.1 := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        refine ⟨fun ⟨hxK, hxI, _⟩ ↦ ⟨hxK, hxI⟩, fun ⟨hxK, hxI⟩ ↦ ⟨hxK, hxI, fun hxJ ↦ ?_⟩⟩
        have : x ∈ K.1 ∩ (J.1 \ I.1) := Finset.mem_inter.mpr ⟨hxK, Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩⟩
        rw [hKdisjJ] at this; exact Finset.notMem_empty x this
      have hdisjA : Disjoint ((I.1 ∩ J.1) \ K.1) (I.1 \ J.1) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
      have hAcard : ((I.1 ∩ J.1) \ K.1).card = h - 1 := by
        rw [hIK_eq, Finset.card_union_of_disjoint hdisjA, hIJ_sdiff] at hIK_sdiff; omega
      have hBcard : (K.1 \ (I.1 ∪ J.1)).card = h := by rw [hKI_eq]; exact hKI_sdiff
      simp only [S_pair, Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨Finset.sdiff_subset, hAcard⟩,
        ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, hBcard⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK₁ hK₂
      simp only [Prod.mk.injEq] at heq
      apply Subtype.ext
      ext x
      have hx1 := congrArg (x ∈ ·) heq.1
      have hx2 := congrArg (x ∈ ·) heq.2
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hx1 hx2
      by_cases hxIJ : x ∈ I.1 ∪ J.1
      · rcases Finset.mem_union.mp hxIJ with hxI | hxJ
        · by_cases hxJ' : x ∈ J.1
          · exact ⟨fun hK1 ↦ by_contra fun hK2 ↦
              (hx1.mpr ⟨⟨hxI, hxJ'⟩, hK2⟩).2 hK1,
              fun hK2 ↦ by_contra fun hK1 ↦
              (hx1.mp ⟨⟨hxI, hxJ'⟩, hK1⟩).2 hK2⟩
          · have h1 : x ∉ K₁.1 := fun hk ↦ Finset.notMem_empty x
              (hK₁.2.2 ▸ Finset.mem_inter.mpr ⟨hk,
                Finset.mem_symmDiff.mpr (Or.inl ⟨hxI, hxJ'⟩)⟩)
            have h2 : x ∉ K₂.1 := fun hk ↦ Finset.notMem_empty x
              (hK₂.2.2 ▸ Finset.mem_inter.mpr ⟨hk,
                Finset.mem_symmDiff.mpr (Or.inl ⟨hxI, hxJ'⟩)⟩)
            exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
        · by_cases hxI' : x ∈ I.1
          · exact ⟨fun hK1 ↦ by_contra fun hK2 ↦
              (hx1.mpr ⟨⟨hxI', hxJ⟩, hK2⟩).2 hK1,
              fun hK2 ↦ by_contra fun hK1 ↦
              (hx1.mp ⟨⟨hxI', hxJ⟩, hK1⟩).2 hK2⟩
          · have h1 : x ∉ K₁.1 := fun hk ↦ Finset.notMem_empty x
              (hK₁.2.2 ▸ Finset.mem_inter.mpr ⟨hk,
                Finset.mem_symmDiff.mpr (Or.inr ⟨hxJ, hxI'⟩)⟩)
            have h2 : x ∉ K₂.1 := fun hk ↦ Finset.notMem_empty x
              (hK₂.2.2 ▸ Finset.mem_inter.mpr ⟨hk,
                Finset.mem_symmDiff.mpr (Or.inr ⟨hxJ, hxI'⟩)⟩)
            exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
      · simp only [Finset.mem_union, not_or] at hxIJ
        exact ⟨fun hK1 ↦ (hx2.mp ⟨hK1, not_or.mpr hxIJ⟩).1,
          fun hK2 ↦ (hx2.mpr ⟨hK2, not_or.mpr hxIJ⟩).1⟩
    · simp only [S_pair, Finset.mem_product, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨hAsub, hAc⟩, ⟨hBsub, hBc⟩⟩
      let Kset : Finset (Fin n) := ((I.1 ∩ J.1) \ p.1) ∪ p.2
      have hdisjAB : Disjoint ((I.1 ∩ J.1) \ p.1) p.2 := by
        rw [Finset.disjoint_left]
        intro x hx hy
        have hxU : x ∈ I.1 ∪ J.1 :=
          Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).1)
        exact (Finset.mem_sdiff.mp (hBsub hy)).2 hxU
      have hKcard : Kset.card = ℓ := by
        rw [Finset.card_union_of_disjoint hdisjAB, Finset.card_sdiff_of_subset hAsub,
          hInter, hAc, hBc]
        omega
      refine ⟨⟨Kset, hKcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · have hIKs : I.1 \ Kset = p.1 ∪ (I.1 \ J.1) := by
          ext x; simp only [Kset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          constructor
          · intro ⟨hxI, hxK⟩
            by_cases hxJ : x ∈ J.1
            · left; by_contra hxp; exact hxK (Or.inl ⟨⟨hxI, hxJ⟩, hxp⟩)
            · exact Or.inr ⟨hxI, hxJ⟩
          · rintro (hxp | ⟨hxI, hxJ⟩)
            · have hmem := Finset.mem_inter.mp (hAsub hxp)
              refine ⟨hmem.1, ?_⟩
              rintro (⟨_, hxp'⟩ | hxB)
              · exact hxp' hxp
              · exact (Finset.mem_sdiff.mp (hBsub hxB)).2 (Finset.mem_union.mpr (Or.inl hmem.1))
            · refine ⟨hxI, ?_⟩
              rintro (⟨⟨_, hxJ'⟩, _⟩ | hxB)
              · exact hxJ hxJ'
              · exact (Finset.mem_sdiff.mp (hBsub hxB)).2 (Finset.mem_union.mpr (Or.inl hxI))
        have hdisj1 : Disjoint p.1 (I.1 \ J.1) := by
          rw [Finset.disjoint_left]
          intro x hx hy
          exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp (hAsub hx)).2
        rw [card_symmDiff_eq_two_mul_card_sdiff (I.2.trans hKcard.symm), hIKs,
          Finset.card_union_of_disjoint hdisj1, hAc, hIJ_sdiff]
        omega
      · have hJKs : J.1 \ Kset = p.1 ∪ (J.1 \ I.1) := by
          ext x; simp only [Kset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          constructor
          · intro ⟨hxJ, hxK⟩
            by_cases hxI : x ∈ I.1
            · left; by_contra hxp; exact hxK (Or.inl ⟨⟨hxI, hxJ⟩, hxp⟩)
            · exact Or.inr ⟨hxJ, hxI⟩
          · rintro (hxp | ⟨hxJ, hxI⟩)
            · have hmem := Finset.mem_inter.mp (hAsub hxp)
              refine ⟨hmem.2, ?_⟩
              rintro (⟨_, hxp'⟩ | hxB)
              · exact hxp' hxp
              · exact (Finset.mem_sdiff.mp (hBsub hxB)).2 (Finset.mem_union.mpr (Or.inr hmem.2))
            · refine ⟨hxJ, ?_⟩
              rintro (⟨⟨hxI', _⟩, _⟩ | hxB)
              · exact hxI hxI'
              · exact (Finset.mem_sdiff.mp (hBsub hxB)).2 (Finset.mem_union.mpr (Or.inr hxJ))
        have hdisj2 : Disjoint p.1 (J.1 \ I.1) := by
          rw [Finset.disjoint_left]
          intro x hx hy
          exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp (hAsub hx)).1
        rw [card_symmDiff_eq_two_mul_card_sdiff (J.2.trans hKcard.symm), hJKs,
          Finset.card_union_of_disjoint hdisj2, hAc, hJI_sdiff]
        omega
      · ext x
        simp only [Kset, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_symmDiff, Finset.notMem_empty, iff_false]
        rintro ⟨(⟨⟨hxI, hxJ⟩, _⟩ | hxB), (⟨_, hxJ'⟩ | ⟨_, hxI'⟩)⟩
        · exact hxJ' hxJ
        · exact hxI' hxI
        · exact (Finset.mem_sdiff.mp (hBsub hxB)).2 (Finset.mem_union.mpr (Or.inl (by assumption)))
        · exact (Finset.mem_sdiff.mp (hBsub hxB)).2 (Finset.mem_union.mpr (Or.inr (by assumption)))
      · refine Prod.ext ?_ ?_
        · ext x; simp only [Kset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          constructor
          · intro ⟨hx, hxK⟩
            by_contra hxp
            exact hxK (Or.inl ⟨hx, hxp⟩)
          · intro hxp
            have hmem := hAsub hxp
            refine ⟨Finset.mem_inter.mp hmem, ?_⟩
            rintro (⟨_, hxp'⟩ | hxB)
            · exact hxp' hxp
            · exact (Finset.mem_sdiff.mp (hBsub hxB)).2
                (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hmem).1))
        · ext x; simp only [Kset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro ⟨(⟨⟨hxI, _⟩, _⟩ | hxB), hxU⟩
            · exact (hxU (Or.inl hxI)).elim
            · exact hxB
          · intro hxB
            exact ⟨Or.inr hxB,
              by simpa [Finset.mem_union] using (Finset.mem_sdiff.mp (hBsub hxB)).2⟩
  -- Fiber count 2: for each `(I, K)` with `|I ∆ K| = 2h`, there are `c₂` valid `J`.
  have hfib2 : ∀ I K : SubsetIdx n ℓ, (I.1 ∆ K.1).card = 2 * h →
      (Finset.univ.filter fun J : SubsetIdx n ℓ ↦
        (I.1 ∆ J.1).card = 2 ∧ (J.1 ∆ K.1).card = 2 * h ∧
        K.1 ∩ (I.1 ∆ J.1) = ∅).card = c₂ := by
    intro I K hIK
    have hIK_sdiff : (I.1 \ K.1).card = h := by
      have := card_symmDiff_eq_two_mul_card_sdiff (I.2.trans K.2.symm); omega
    have hKI_sdiff : (K.1 \ I.1).card = h := by
      have := card_symmDiff_eq_two_mul_card_sdiff (K.2.trans I.2.symm)
      rw [symmDiff_comm] at this; omega
    have hUnion : (I.1 ∪ K.1).card = ℓ + h := by
      have h1 := Finset.card_sdiff_add_card_inter I.1 K.1
      have h2 := Finset.card_union_add_card_inter I.1 K.1
      rw [I.2, hIK_sdiff] at h1
      rw [I.2, K.2] at h2
      omega
    have hComp : (Finset.univ \ (I.1 ∪ K.1)).card = n - ℓ - h := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hUnion]
      omega
    let S_pair := (I.1 \ K.1) ×ˢ (Finset.univ \ (I.1 ∪ K.1))
    have hcard_S : S_pair.card = c₂ := by
      rw [Finset.card_product, hIK_sdiff, hComp]
    rw [← hcard_S]
    symm
    refine Finset.card_bij
      (fun p hp ↦
        ⟨insert p.2 (I.1.erase p.1), by
          simp only [S_pair, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_union, not_or] at hp
          rw [Finset.card_insert_of_notMem (fun hmem ↦ hp.2.1 (Finset.mem_of_mem_erase hmem)),
            Finset.card_erase_of_mem hp.1.1, I.2]
          have : 1 ≤ ℓ := by omega
          omega⟩)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun J hJ ↦ ?_)
    · simp only [S_pair, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or] at hp
      rcases hp with ⟨⟨hiI, hiK⟩, ⟨hjI, hjK⟩⟩
      have hjne : p.2 ≠ p.1 := fun h ↦ hjI (h ▸ hiI)
      set Jset : Finset (Fin n) := insert p.2 (I.1.erase p.1)
      have hJcard : Jset.card = ℓ := by
        rw [Finset.card_insert_of_notMem (fun hmem ↦ hjI (Finset.mem_of_mem_erase hmem)),
          Finset.card_erase_of_mem hiI, I.2]
        omega
      have hIJ_sd : I.1 ∆ Jset = {p.1, p.2} := by
        ext x
        simp only [Jset, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_singleton]
        constructor
        · rintro (⟨hxI, hxJ⟩ | ⟨hxJ, hxI⟩)
          · by_cases hxp : x = p.1
            · exact Or.inl hxp
            · exact (hxJ (Or.inr ⟨hxp, hxI⟩)).elim
          · rcases hxJ with rfl | ⟨_, hxI'⟩
            · exact Or.inr rfl
            · exact (hxI hxI').elim
        · rintro (rfl | rfl)
          · left; refine ⟨hiI, ?_⟩; rintro (h | ⟨hne, _⟩) <;> [exact hjne.symm h; exact hne rfl]
          · right; exact ⟨Or.inl rfl, hjI⟩
      have hJK_sdiff : Jset \ K.1 = insert p.2 ((I.1 \ K.1).erase p.1) := by
        ext x
        simp only [Jset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨(rfl | ⟨hne, hxI⟩), hxK⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hxI, hxK⟩
        · rintro (rfl | ⟨hne, hxI, hxK⟩)
          · exact ⟨Or.inl rfl, hjK⟩
          · exact ⟨Or.inr ⟨hne, hxI⟩, hxK⟩
      have hJK_card : (Jset ∆ K.1).card = 2 * h := by
        rw [card_symmDiff_eq_two_mul_card_sdiff (hJcard.trans K.2.symm), hJK_sdiff,
          Finset.card_insert_of_notMem
            (fun hm ↦ hjI (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hm)).1),
          Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hiI, hiK⟩), hIK_sdiff]
        omega
      have hdisj : K.1 ∩ (I.1 ∆ Jset) = ∅ := by
        rw [hIJ_sd]
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
          iff_false]
        rintro ⟨hxK, rfl | rfl⟩ <;> [exact hiK hxK; exact hjK hxK]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hIJ_sd, Finset.card_pair hjne.symm],
        hJK_card, hdisj⟩
    · simp only [S_pair, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, not_or] at hp₁ hp₂
      have heq' : insert p₁.2 (I.1.erase p₁.1) = insert p₂.2 (I.1.erase p₂.1) :=
        congrArg Subtype.val heq
      have hp2_eq : p₁.2 = p₂.2 := by
        have hmem : p₁.2 ∈ insert p₂.2 (I.1.erase p₂.1) := heq' ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with h | h
        · exact h
        · exact (hp₁.2.1 (Finset.mem_of_mem_erase h)).elim
      have hp1_eq : p₁.1 = p₂.1 := by
        by_contra hne
        have hmem : p₁.1 ∈ insert p₁.2 (I.1.erase p₁.1) := by
          rw [heq']
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hp₁.1.1⟩)
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hp₁.2.1 (h ▸ hp₁.1.1)
        · exact (Finset.mem_erase.mp h).1 rfl
      exact Prod.ext hp1_eq hp2_eq
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      rcases hJ with ⟨hIJ, hJK, hdisj⟩
      have hIJ_sd1 : (I.1 \ J.1).card = 1 := by
        have := card_symmDiff_eq_two_mul_card_sdiff (I.2.trans J.2.symm); omega
      have hJI_sd1 : (J.1 \ I.1).card = 1 := by
        have := card_symmDiff_eq_two_mul_card_sdiff (J.2.trans I.2.symm)
        rw [symmDiff_comm] at this; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hIJ_sd1
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hJI_sd1
      have hi_mem : i ∈ I.1 \ J.1 := by rw [hi]; exact Finset.mem_singleton_self i
      have hj_mem : j ∈ J.1 \ I.1 := by rw [hj]; exact Finset.mem_singleton_self j
      have hiI : i ∈ I.1 := (Finset.mem_sdiff.mp hi_mem).1
      have hiJ : i ∉ J.1 := (Finset.mem_sdiff.mp hi_mem).2
      have hjJ : j ∈ J.1 := (Finset.mem_sdiff.mp hj_mem).1
      have hjI : j ∉ I.1 := (Finset.mem_sdiff.mp hj_mem).2
      have hiK : i ∉ K.1 := fun hk ↦ Finset.notMem_empty i
        (hdisj ▸ Finset.mem_inter.mpr
          ⟨hk, Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hi_mem))⟩)
      have hjK : j ∉ K.1 := fun hk ↦ Finset.notMem_empty j
        (hdisj ▸ Finset.mem_inter.mpr
          ⟨hk, Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hj_mem))⟩)
      refine ⟨(i, j), ?_, ?_⟩
      · simp only [S_pair, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_union, not_or]
        exact ⟨⟨hiI, hiK⟩, ⟨hjI, hjK⟩⟩
      · apply Subtype.ext
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hne, hxI⟩)
          · exact hjJ
          · by_contra hxJ
            have : x ∈ I.1 \ J.1 := Finset.mem_sdiff.mpr ⟨hxI, hxJ⟩
            rw [hi, Finset.mem_singleton] at this
            exact hne this
        · intro hxJ
          by_cases hxI : x ∈ I.1
          · exact Or.inr ⟨fun h ↦ hiJ (h ▸ hxJ), hxI⟩
          · have : x ∈ J.1 \ I.1 := Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩
            rw [hj, Finset.mem_singleton] at this
            exact Or.inl this
  -- Now perform the double-counting inequality on `Triples`!
  have hLHS :
      ((c₁ : ℝ)) * (∑ I : SubsetIdx n ℓ, ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦
          (I.1 ∆ J.1).card = 2), (z I - z J) ^ 2) =
        ∑ p ∈ Triples, (z p.1 - z p.2.1) ^ 2 := by
    have h1 : ∀ I : SubsetIdx n ℓ,
        (c₁ : ℝ) * (∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
          (z I - z J) ^ 2) =
        ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2),
          ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦
            (I.1 ∆ K.1).card = 2 * h ∧ (J.1 ∆ K.1).card = 2 * h ∧
            K.1 ∩ (I.1 ∆ J.1) = ∅), (z I - z J) ^ 2 := by
      intro I
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, hfib1 I J (Finset.mem_filter.mp hJ).2]
    rw [Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    -- Match the triple sum with `∑ p ∈ Triples, (z p.1 - z p.2.1) ^ 2`.
    symm
    refine Finset.sum_bij (fun p _ ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩)
      (fun p hp ↦ ?_) (fun a _ b _ h ↦ ?_) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
    · have h1 := congrArg (fun x ↦ x.1.1) h
      have h2 := congrArg (fun x ↦ x.1.2) h
      have h3 := congrArg Sigma.snd h
      exact Prod.ext h1 (Prod.ext h2 h3)
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨(b.1.1, b.1.2, b.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩, rfl⟩
  have hRHS :
      ∑ p ∈ Triples, (z p.1 - z p.2.2) ^ 2 =
        ((c₂ : ℝ)) * (∑ I : SubsetIdx n ℓ, ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦
          (I.1 ∆ K.1).card = 2 * h), (z I - z K) ^ 2) := by
    have h1 : ∀ I : SubsetIdx n ℓ,
        (c₂ : ℝ) * (∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h),
          (z I - z K) ^ 2) =
        ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h),
          ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦
            (I.1 ∆ J.1).card = 2 ∧ (J.1 ∆ K.1).card = 2 * h ∧
            K.1 ∩ (I.1 ∆ J.1) = ∅), (z I - z K) ^ 2 := by
      intro I
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, hfib2 I K (Finset.mem_filter.mp hK).2]
    rw [Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨⟨p.1, p.2.2⟩, p.2.1⟩)
      (fun p hp ↦ ?_) (fun a _ b _ h ↦ ?_) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.2.1, hp.1, hp.2.2.1, hp.2.2.2⟩
    · have h1 := congrArg (fun x ↦ x.1.1) h
      have h2 := congrArg (fun x ↦ x.1.2) h
      have h3 := congrArg Sigma.snd h
      exact Prod.ext h1 (Prod.ext h3 h2)
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨(b.1.1, b.2, b.1.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hb.2.1, hb.1, hb.2.2.1, hb.2.2.2⟩, rfl⟩
  have hsymm_triples :
      ∑ p ∈ Triples, (z p.2.1 - z p.2.2) ^ 2 = ∑ p ∈ Triples, (z p.1 - z p.2.2) ^ 2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2.1, p.1, p.2.2))
      (fun p hp ↦ ?_) (fun a _ b _ h ↦ ?_) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by rw [symmDiff_comm]; exact hp.1, hp.2.2.1, hp.2.1,
        by rw [symmDiff_comm]; exact hp.2.2.2⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
    · simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      refine ⟨(b.2.1, b.1, b.2.2), ⟨by rw [symmDiff_comm]; exact hb.1, hb.2.2.1, hb.2.1,
        by rw [symmDiff_comm]; exact hb.2.2.2⟩, rfl⟩
  have hineq_triples :
      ∑ p ∈ Triples, (z p.1 - z p.2.1) ^ 2 ≤ 4 * ∑ p ∈ Triples, (z p.1 - z p.2.2) ^ 2 := by
    calc ∑ p ∈ Triples, (z p.1 - z p.2.1) ^ 2
        ≤ ∑ p ∈ Triples, (2 * (z p.1 - z p.2.2) ^ 2 + 2 * (z p.2.1 - z p.2.2) ^ 2) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          nlinarith [sq_nonneg ((z p.1 - z p.2.2) + (z p.2.1 - z p.2.2))]
      _ = 2 * ∑ p ∈ Triples, (z p.1 - z p.2.2) ^ 2 +
            2 * ∑ p ∈ Triples, (z p.2.1 - z p.2.2) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * ∑ p ∈ Triples, (z p.1 - z p.2.2) ^ 2 := by rw [hsymm_triples]; ring
  -- Convert `c₁ * S₁ ≤ 4 * c₂ * S_h` using `c₁ * ℓ * (n - ℓ) = c₂ * choose ℓ h * choose (n - ℓ) h`.
  have hmain : (c₁ : ℝ) * (∑ I : SubsetIdx n ℓ, ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦
      (I.1 ∆ J.1).card = 2), (z I - z J) ^ 2) ≤
      4 * ((c₂ : ℝ) * (∑ I : SubsetIdx n ℓ, ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦
      (I.1 ∆ K.1).card = 2 * h), (z I - z K) ^ 2)) := by
    rw [hLHS, ← hRHS]; exact hineq_triples
  have hden1 : (0 : ℝ) < ((ℓ * (n - ℓ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hden2 : (0 : ℝ) < ((ℓ.choose h * (n - ℓ).choose h : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hℓ) (Nat.choose_pos (by omega))
  have hc₁_posR : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast hc₁_pos
  have hratioR : (c₁ : ℝ) * ((ℓ * (n - ℓ) : ℕ) : ℝ) =
      (c₂ : ℝ) * ((ℓ.choose h * (n - ℓ).choose h : ℕ) : ℝ) := by exact_mod_cast hratio
  rw [div_le_iff₀ hden1, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hden2]
  refine le_of_mul_le_mul_left ?_ hc₁_posR
  set S₁ : ℝ := ∑ I : SubsetIdx n ℓ,
    ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2), (z I - z J) ^ 2
  set S₂ : ℝ := ∑ I : SubsetIdx n ℓ,
    ∑ K ∈ Finset.univ.filter (fun K : SubsetIdx n ℓ ↦ (I.1 ∆ K.1).card = 2 * h), (z I - z K) ^ 2
  set d₁ : ℝ := ((ℓ * (n - ℓ) : ℕ) : ℝ)
  set d₂ : ℝ := ((ℓ.choose h * (n - ℓ).choose h : ℕ) : ℝ)
  calc (c₁ : ℝ) * (S₁ * d₂)
      = ((c₁ : ℝ) * S₁) * d₂ := by ring
    _ ≤ (4 * ((c₂ : ℝ) * S₂)) * d₂ := mul_le_mul_of_nonneg_right hmain hden2.le
    _ = 4 * ((c₂ : ℝ) * d₂) * S₂ := by ring
    _ = 4 * ((c₁ : ℝ) * d₁) * S₂ := by rw [← hratioR]
    _ = (c₁ : ℝ) * (4 * S₂ * d₁) := by ring

/-- **PSD Voting-Matrix Rank-1 Eigenvector Recovery Lemma**: if `W` is a positive semidefinite
real symmetric matrix with `Tr(W) = t > 0` and a unit vector `u` satisfies
`u ⬝ᵥ (W *ᵥ u) ≥ t * (1 - α)` (with `0 ≤ α < 1`), then any top unit eigenvector `u₁` of `W`
satisfies `(u ⬝ᵥ u₁)² ≥ 1 - 2 * α`. -/
theorem psd_voting_topEigenvector_corr {n : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) {t α : ℝ} (ht : 0 < t) (hTr : W.trace = t)
    (hα1 : α < 1)
    {u u₁ : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (hquad : t * (1 - α) ≤ u.ofLp ⬝ᵥ (W *ᵥ u.ofLp))
    (htop : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
      w.ofLp ⬝ᵥ (W *ᵥ w.ofLp) ≤ u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp)) :
    1 - 2 * α ≤ (u.ofLp ⬝ᵥ u₁.ofLp) ^ 2 := by
  have hHerm := hW.isHermitian
  -- Decompose `u` in the orthonormal eigenbasis of `W`.
  let b := hHerm.eigenvectorBasis
  let lam := hHerm.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hW.eigenvalues_nonneg
  have hsum_lam : ∑ i, lam i = t := by
    have := hHerm.trace_eq_sum_eigenvalues
    simpa [lam, hTr] using this.symm
  -- Let `c = u ⬝ᵥ u₁`, and write `u = c • u₁ + w` with `w ⊥ u₁`, `‖w‖² = 1 - c²`.
  let c : ℝ := u.ofLp ⬝ᵥ u₁.ofLp
  let w : EuclideanSpace ℝ (Fin n) := u - c • u₁
  have hinner_uu₁ : inner ℝ u u₁ = c := by
    simp [c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hu₁_norm_sq : u₁.ofLp ⬝ᵥ u₁.ofLp = 1 := by
    have := EuclideanSpace.norm_sq_eq u₁
    rw [hu₁] at this; simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using this.symm
  have hu_norm_sq : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have := EuclideanSpace.norm_sq_eq u
    rw [hu] at this; simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using this.symm
  have hw_orth : w.ofLp ⬝ᵥ u₁.ofLp = 0 := by
    simp only [w, WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      hu₁_norm_sq, mul_one, c, sub_self]
  have hw_norm_sq : w.ofLp ⬝ᵥ w.ofLp = 1 - c ^ 2 := by
    simp only [w, WithLp.ofLp_sub, WithLp.ofLp_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hu_norm_sq, hu₁_norm_sq, c]
    have hcomm : u₁.ofLp ⬝ᵥ u.ofLp = u.ofLp ⬝ᵥ u₁.ofLp := dotProduct_comm _ _
    rw [hcomm]; ring
  have hlam1_ge : t * (1 - α) ≤ u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp) := hquad.trans (htop u hu)
  have hlam1_le : u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp) ≤ t := by
    obtain ⟨j, hj⟩ := exists_max_eigenvalue_unit_vec hHerm
    have h1 := hj u₁ hu₁
    have h2 : lam j ≤ ∑ i, lam i := Finset.single_le_sum (fun i _ ↦ hlam_nn i) (Finset.mem_univ j)
    linarith
  have hW_orth_le : w.ofLp ⬝ᵥ (W *ᵥ w.ofLp) ≤
    (t - u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp)) * (w.ofLp ⬝ᵥ w.ofLp) := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let w0 : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
      have hw0_norm : ‖w0‖ = 1 := by
        simp [w0, norm_smul, hwnorm.ne']
      have hw0_orth : inner ℝ u₁ w0 = 0 := by
        rw [inner_smul_right]
        have : inner ℝ u₁ w = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          exact hw_orth
        simp [this]
      -- Use Parseval on `b` (the eigenbasis): for any orthonormal pair `{u₁, w0}`,
      -- `∑_j lam_j (⟨b_j, u₁⟩² + ⟨b_j, w0⟩²) ≤ ∑_j lam_j = t`!
      have hparseval : u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp) + w0.ofLp ⬝ᵥ (W *ᵥ w0.ofLp) ≤ t := by
        have hq : ∀ x : EuclideanSpace ℝ (Fin n),
            x.ofLp ⬝ᵥ (W *ᵥ x.ofLp) = ∑ j, lam j * (inner ℝ (b j) x) ^ 2 := by
          intro x
          have h1 : x.ofLp ⬝ᵥ (W *ᵥ x.ofLp) = inner ℝ x (W.toEuclideanLin x) := by
            have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) W x = W.toEuclideanLin x :=
              congrArg (fun f ↦ f x) (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin W)
            rw [← hclm]
            exact (Matrix.inner_toEuclideanCLM W x x).symm
          rw [h1]
          have h2 := hHerm.inner_toEuclideanLin_sum_smul_eigenvectorBasis (b.repr x)
          have hrepr : (∑ j, (b.repr x).ofLp j • hHerm.eigenvectorBasis j) = x := b.sum_repr x
          rw [hrepr] at h2
          simpa [lam, b, Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply] using h2
        rw [hq u₁, hq w0, ← Finset.sum_add_distrib, ← hsum_lam]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← mul_add]
        have hle1 : (inner ℝ (b j) u₁) ^ 2 + (inner ℝ (b j) w0) ^ 2 ≤ 1 := by
          -- Bessel's inequality for the orthonormal pair `{u₁, w0}` against unit vector `b j`!
          let r := b j - inner ℝ u₁ (b j) • u₁ - inner ℝ w0 (b j) • w0
          have hr_nn : 0 ≤ inner ℝ r r := real_inner_self_nonneg
          have hbj1 : inner ℝ (b j) (b j) = 1 := by
            rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
          have hu11 : inner ℝ u₁ u₁ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
          have hw01 : inner ℝ w0 w0 = 1 := by rw [real_inner_self_eq_norm_sq, hw0_norm, one_pow]
          have hcomm1 : inner ℝ (b j) u₁ = inner ℝ u₁ (b j) := real_inner_comm _ _
          have hcomm2 : inner ℝ (b j) w0 = inner ℝ w0 (b j) := real_inner_comm _ _
          have hw0u1 : inner ℝ w0 u₁ = 0 := by rw [real_inner_comm, hw0_orth]
          simp only [r, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            conj_trivial, hbj1, hu11, hw01, hw0_orth, hw0u1, ← hcomm1, ← hcomm2] at hr_nn
          nlinarith
        nlinarith [hlam_nn j]
      have hw0_quad : w0.ofLp ⬝ᵥ (W *ᵥ w0.ofLp) =
          (w.ofLp ⬝ᵥ (W *ᵥ w.ofLp)) / (w.ofLp ⬝ᵥ w.ofLp) := by
        have hwn : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, Real.norm_eq_abs, sq]
        rw [hwn]
        simp only [w0, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        field_simp [hwnorm.ne']
      have hw_pos : 0 < w.ofLp ⬝ᵥ w.ofLp := by
        have h1 : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
        rw [h1]; positivity
      rw [hw0_quad] at hparseval
      have := (div_le_iff₀ hw_pos).mp (by
        linarith : (w.ofLp ⬝ᵥ (W *ᵥ w.ofLp)) / (w.ofLp ⬝ᵥ w.ofLp) ≤
          t - u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp))
      exact this
  -- Also `u₁` is an eigenvector of `W` (since `u₁` maximizes the quadratic form on the sphere),
  -- hence `w ⬝ᵥ (W *ᵥ u₁) = 0`!
  have hW_cross : w.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp) = 0 := by
    -- Consider `x(ε) = (u₁ + ε w) / ‖u₁ + ε w‖`; maximizing at `ε = 0` forces `w ⬝ᵥ W u₁ = 0`.
    have hε : ∀ ε : ℝ, (u₁.ofLp + ε • w.ofLp) ⬝ᵥ (W *ᵥ (u₁.ofLp + ε • w.ofLp)) ≤
        (u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp)) * (1 + ε ^ 2 * (w.ofLp ⬝ᵥ w.ofLp)) := by
      intro ε
      let y : EuclideanSpace ℝ (Fin n) := u₁ + ε • w
      have hy_sq : y.ofLp ⬝ᵥ y.ofLp = 1 + ε ^ 2 * (w.ofLp ⬝ᵥ w.ofLp) := by
        simp only [y, WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hu₁_norm_sq, hw_orth,
          dotProduct_comm u₁.ofLp w.ofLp]
        ring
      have hy_pos : 0 < y.ofLp ⬝ᵥ y.ofLp := by
        rw [hy_sq]
        have : 0 ≤ w.ofLp ⬝ᵥ w.ofLp := by
          rw [hw_norm_sq]
          have hc_le : |c| ≤ 1 := by
            have := abs_real_inner_le_norm u u₁
            rw [hinner_uu₁, hu, hu₁, mul_one] at this; exact this
          nlinarith [sq_abs c, abs_nonneg c]
        nlinarith [sq_nonneg ε]
      have hy_norm : ‖y‖ = Real.sqrt (y.ofLp ⬝ᵥ y.ofLp) := by
        have h1 : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, Real.norm_eq_abs, sq]
        rw [← h1, Real.sqrt_sq (norm_nonneg y)]
      let y0 : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
      have hy0_norm : ‖y0‖ = 1 := by
        have hy_ne : ‖y‖ ≠ 0 := by rw [hy_norm]; exact (Real.sqrt_pos.mpr hy_pos).ne'
        simp [y0, norm_smul, hy_ne]
      have htop_y := htop y0 hy0_norm
      have hy0_quad : y0.ofLp ⬝ᵥ (W *ᵥ y0.ofLp) =
          (y.ofLp ⬝ᵥ (W *ᵥ y.ofLp)) / (y.ofLp ⬝ᵥ y.ofLp) := by
        have h1 : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, Real.norm_eq_abs, sq]
        have hy_ne : ‖y‖ ≠ 0 := by rw [hy_norm]; exact (Real.sqrt_pos.mpr hy_pos).ne'
        simp only [y0, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        rw [← h1]
        field_simp [hy_ne]
      rw [hy0_quad, div_le_iff₀ hy_pos, hy_sq] at htop_y
      simpa [y] using htop_y
    have hsymm : u₁.ofLp ⬝ᵥ (W *ᵥ w.ofLp) = w.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp) := by
      have h1 := hHerm.eq
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hWT : Wᵀ = W := by simpa using h1
      rw [hWT, dotProduct_comm]
    have hquad_eps : ∀ ε : ℝ,
        2 * ε * (w.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp)) ≤
          ε ^ 2 * ((u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp)) * (w.ofLp ⬝ᵥ w.ofLp) - w.ofLp ⬝ᵥ (W *ᵥ w.ofLp)) := by
      intro ε
      have h := hε ε
      simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm] at h
      linarith
    set A := w.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp)
    set B := (u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp)) * (w.ofLp ⬝ᵥ w.ofLp) - w.ofLp ⬝ᵥ (W *ᵥ w.ofLp)
    by_contra hAne
    let ε := A / (|B| + 1)
    have h1 := hquad_eps ε
    have h2 : ε ^ 2 * B ≤ ε ^ 2 * (|B| + 1) := by
      exact mul_le_mul_of_nonneg_left ((le_abs_self B).trans (by linarith)) (sq_nonneg ε)
    have h3 : 2 * ε * A ≤ ε ^ 2 * (|B| + 1) := h1.trans h2
    have h4 : ε ^ 2 * (|B| + 1) = A ^ 2 / (|B| + 1) := by
      dsimp only [ε]; field_simp [show (|B| + 1 : ℝ) ≠ 0 by positivity]
    have h5 : 2 * ε * A = 2 * (A ^ 2 / (|B| + 1)) := by
      dsimp only [ε]; ring
    rw [h4, h5] at h3
    have hA2 : 0 < A ^ 2 / (|B| + 1) := div_pos (sq_pos_of_ne_zero hAne) (by positivity)
    linarith
  -- Expand `u ⬝ᵥ (W *ᵥ u)` using `u = c • u₁ + w`!
  have hu_eq : u.ofLp = c • u₁.ofLp + w.ofLp := by
    ext i; simp [w]
  have hu_quad : u.ofLp ⬝ᵥ (W *ᵥ u.ofLp) =
      c ^ 2 * (u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp)) + w.ofLp ⬝ᵥ (W *ᵥ w.ofLp) := by
    rw [hu_eq]
    have hsymm : u₁.ofLp ⬝ᵥ (W *ᵥ w.ofLp) = w.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hWT : Wᵀ = W := by simpa using hHerm.eq
      rw [hWT, dotProduct_comm]
    simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm, hW_cross]
    ring
  rw [hu_quad] at hquad
  have hcomb : t * (1 - α) ≤ c ^ 2 * t + (t * α) * (1 - c ^ 2) := by
    have h1 : c ^ 2 * (u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp)) ≤ c ^ 2 * t :=
      mul_le_mul_of_nonneg_left hlam1_le (sq_nonneg c)
    have h2 : (t - u₁.ofLp ⬝ᵥ (W *ᵥ u₁.ofLp)) * (w.ofLp ⬝ᵥ w.ofLp) ≤ (t * α) * (1 - c ^ 2) := by
      rw [hw_norm_sq]
      refine mul_le_mul_of_nonneg_right (by linarith) ?_
      have hc_le : |c| ≤ 1 := by
        have := abs_real_inner_le_norm u u₁
        rw [hinner_uu₁, hu, hu₁, mul_one] at this; exact this
      nlinarith [sq_abs c, abs_nonneg c]
    linarith
  -- From `t * (1 - α) ≤ c^2 * t + t * α * (1 - c^2) = t * α + t * (1 - α) * c^2`,
  -- deduce `c^2 ≥ (1 - 2α)/(1 - α) ≥ 1 - 2α`!
  by_cases h12 : 0 ≤ 1 - 2 * α
  · have hα0 : 0 ≤ α := by nlinarith
    have hpos : 0 < t * (1 - α) := mul_pos ht (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hα0 (show 0 ≤ t * (1 - 2 * α) by nlinarith)]
  · linarith [sq_nonneg c]

end JohnsonCouplingAndVoting

end Papers.arxiv_2510_03061
