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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Spectral Norm Bound for the Odd-`r` Spiked Cross-Term Matrix

This module bounds the spectral norm of the linear cross-term matrix
`kikuchiCrossOdd n r ℓ v G` appearing in the quadratic decomposition
`M_ℓ(G + λ v^{\otimes r}) = M_ℓ(G) + λ • M_cross(v, G) + λ² • M_ℓ(v^{\otimes r})`
for odd `r ≥ 3` (`Section A`, `main.tex:984-994`).

## Main results

* `odd_cross_term_trace_moment_bound`: explicit `2q`-th trace-moment bound for
  `kikuchiCrossOdd n r ℓ v G` when `∀ i, |v i| ≤ K` and `G ~ N(0, 1)^{\otimes \binom{n}{r}}`:
  `E[Tr(M_cross(v, G)^{2q})] ≤ choose n ℓ · (B_cross)^{2q}` where
  `B_cross = K^r · (2 √(D₁ · D₂) + 4 q · D₂)` with `D₁ = 2 n^r ℓ^{r-1}` and
  `D₂ = 2 r n^{(r-1)/2} ℓ^{(r-1)/2}`.
* `odd_cross_term_spectral_bound`: high-probability spectral norm bound showing that for any
  `ℓ ≤ n^{1/6}` and bounded `v` (`|v i| ≤ K`),
  `‖M_cross(v, G)‖_{sp} ≤ 12 · K^r · √(q · r) · n^{(3r-1)/4} · ℓ^{(3r-3)/4}` with
  probability `1 - o_n(1)`, which is `o_n(λ · n^r · ℓ^{r-1})` at the detection threshold
  `λ = Θ_r(n^{-r/4} ℓ^{1/2 - r/4})`.
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff

section OddCrossTermBound

/-- A single labeled step of `kikuchiCrossOdd`: `(J, cfg, b)` where `cfg ∈ kikuchiOddStepSet I J`
and `b : Bool` selects whether the Gaussian factor `G` sits on `e₁` (`false`) or `e₂` (`true`). -/
private abbrev CrossStep (n ℓ : ℕ) :=
  SubsetIdx n ℓ × (Fin n × Finset (Fin n) × Finset (Fin n)) × Bool

/-- Valid labeled cross-steps leaving `I : SubsetIdx n ℓ`. -/
private def validCrossSteps (n r ℓ : ℕ) (I : SubsetIdx n ℓ) : Finset (CrossStep n ℓ) :=
  (Finset.univ.filter fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = 2 * r - 2).biUnion fun J ↦
    (kikuchiOddStepSet (r := r) I J).biUnion fun cfg ↦
      Finset.univ.image fun b : Bool ↦ (J, cfg, b)

/-- The active Gaussian hyperedge (as a `Finset`) of a cross-step leaving `I`. -/
private def crossStepGaussEdge {n ℓ : ℕ} (I : SubsetIdx n ℓ) (s : CrossStep n ℓ) :
    Finset (Fin n) :=
  if s.2.2 then kikuchiOddEdge₂ I s.1 s.2.1 else kikuchiOddEdge₁ s.2.1

/-- The active planted hyperedge (as a `Finset`) of a cross-step leaving `I`. -/
private def crossStepPlantedEdge {n ℓ : ℕ} (I : SubsetIdx n ℓ) (s : CrossStep n ℓ) :
    Finset (Fin n) :=
  if s.2.2 then kikuchiOddEdge₁ s.2.1 else kikuchiOddEdge₂ I s.1 s.2.1

/-- Upper bound on the number of valid cross-steps leaving any fixed `I : SubsetIdx n ℓ`:
at most `2 * n^r * ℓ^{r - 1}` when `r = 2 * h + 1 ≥ 3`. -/
private theorem card_validCrossSteps_le {n r ℓ : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (I : SubsetIdx n ℓ) :
    (validCrossSteps n r ℓ I).card ≤ 2 * n ^ r * ℓ ^ (r - 1) := by
  let h := r / 2
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  let T : Finset (Fin n × Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      Bool) :=
    (Finset.univ : Finset (Fin n)) ×ˢ
      (I.1.powersetCard h ×ˢ (I.1.powersetCard h ×ˢ
        ((Finset.univ : Finset (Fin n)).powersetCard h ×ˢ
          ((Finset.univ : Finset (Fin n)).powersetCard h ×ˢ (Finset.univ : Finset Bool)))))
  have hT_card : T.card ≤ 2 * n ^ r * ℓ ^ (r - 1) := by
    simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      Finset.card_powersetCard, I.2]
    have hch_n : n.choose h ≤ n ^ h := Nat.choose_le_pow n h
    have hch_ℓ : ℓ.choose h ≤ ℓ ^ h := Nat.choose_le_pow ℓ h
    calc n * (ℓ.choose h * (ℓ.choose h * (n.choose h * (n.choose h * 2))))
        ≤ n * (ℓ ^ h * (ℓ ^ h * (n ^ h * (n ^ h * 2)))) := by gcongr
      _ = 2 * (n * n ^ h * n ^ h) * (ℓ ^ h * ℓ ^ h) := by ring
      _ = 2 * n ^ r * ℓ ^ (r - 1) := by
          have hr1 : r - 1 = h + h := by omega
          have hr2 : r = h + h + 1 := by omega
          rw [hr1, hr2, pow_add, pow_add, pow_add, pow_one]; ring
  refine (Finset.card_le_card_of_injOn
    (fun s : CrossStep n ℓ ↦
      (s.2.1.1, s.2.1.2.1, (I.1 \ s.1.1) \ s.2.1.2.1, s.2.1.2.2, (s.1.1 \ I.1) \ s.2.1.2.2, s.2.2))
    (fun s hs ↦ ?_) (fun a ha b hb heq ↦ ?_)).trans hT_card
  · simp only [Finset.mem_coe, validCrossSteps, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image] at hs
    rcases hs with ⟨J, hJ, cfg, hcfg, b, rfl⟩
    simp only [mem_kikuchiOddStepSet] at hcfg
    have hsdI : (I.1 \ J.1).card = 2 * h := by
      have := card_symmDiff_eq_two_mul_card_sdiff (I.2.trans J.2.symm); omega
    have hsdJ : (J.1 \ I.1).card = 2 * h := by
      have := card_symmDiff_eq_two_mul_card_sdiff (J.2.trans I.2.symm)
      rw [symmDiff_comm] at this; omega
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, and_true,
      Finset.mem_powersetCard]
    refine ⟨⟨hcfg.2.1.1.trans Finset.sdiff_subset, hcfg.2.1.2⟩,
      ⟨Finset.sdiff_subset.trans Finset.sdiff_subset,
        by rw [Finset.card_sdiff_of_subset hcfg.2.1.1, hsdI, hcfg.2.1.2]; omega⟩,
      ⟨Finset.subset_univ _, hcfg.2.2.2⟩,
      ⟨Finset.subset_univ _,
        by rw [Finset.card_sdiff_of_subset hcfg.2.2.1, hsdJ, hcfg.2.2.2]; omega⟩⟩
  · simp only [Finset.mem_coe, validCrossSteps, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image] at ha hb
    rcases ha with ⟨Ja, hJa, cfga, hcfga, ba, rfl⟩
    rcases hb with ⟨Jb, hJb, cfgb, hcfgb, bb, rfl⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hw, hS1, hS2, hT1, hT2, hb⟩
    have hIJ : I.1 \ Ja.1 = I.1 \ Jb.1 := by
      simp only [mem_kikuchiOddStepSet] at hcfga hcfgb
      rw [← Finset.sdiff_union_of_subset hcfga.2.1.1, ← Finset.sdiff_union_of_subset hcfgb.2.1.1,
        hS2, hS1]
    have hJI : Ja.1 \ I.1 = Jb.1 \ I.1 := by
      simp only [mem_kikuchiOddStepSet] at hcfga hcfgb
      rw [← Finset.sdiff_union_of_subset hcfga.2.2.1, ← Finset.sdiff_union_of_subset hcfgb.2.2.1,
        hT2, hT1]
    have hJeq : Ja = Jb := by
      apply Subtype.ext; ext x
      by_cases hxI : x ∈ I.1
      · have h := congrArg (x ∈ ·) hIJ
        simp only [Finset.mem_sdiff, hxI, true_and, eq_iff_iff] at h
        exact not_iff_not.mp h
      · have h := congrArg (x ∈ ·) hJI
        simp only [Finset.mem_sdiff, hxI, not_false_eq_true, and_true, eq_iff_iff] at h
        exact h
    have hcfg_eq : cfga = cfgb := by
      rcases cfga with ⟨wa, S1a, T1a⟩; rcases cfgb with ⟨wb, S1b, T1b⟩
      simp only at hw hS1 hT1; rw [hw, hS1, hT1]
    rw [hJeq, hcfg_eq, hb]

/-- Upper bound on the number of valid cross-steps leaving `I` whose active Gaussian edge equals a
fixed hyperedge `e : SubsetIdx n r`: at most `2 * r * n^h * ℓ^h` where `h = r / 2`. -/
private theorem card_validCrossSteps_fixed_edge_le {n r ℓ : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (I : SubsetIdx n ℓ) (e : SubsetIdx n r) :
    ((validCrossSteps n r ℓ I).filter fun s : CrossStep n ℓ ↦
      crossStepGaussEdge I s = e.1).card ≤
      2 * r * n ^ (r / 2) * ℓ ^ (r / 2) := by
  let h := r / 2
  have hr_eq : 2 * h + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
  let T : Finset (Fin n × Finset (Fin n) × Finset (Fin n) × Bool) :=
    e.1 ×ˢ (I.1.powersetCard h ×ˢ ((Finset.univ : Finset (Fin n)).powersetCard h ×ˢ
      (Finset.univ : Finset Bool)))
  have hT_card : T.card ≤ 2 * r * n ^ h * ℓ ^ h := by
    simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      Finset.card_powersetCard, I.2, e.2]
    have hch_n : n.choose h ≤ n ^ h := Nat.choose_le_pow n h
    have hch_ℓ : ℓ.choose h ≤ ℓ ^ h := Nat.choose_le_pow ℓ h
    calc r * (ℓ.choose h * (n.choose h * 2))
        ≤ r * (ℓ ^ h * (n ^ h * 2)) := by gcongr
      _ = 2 * r * n ^ h * ℓ ^ h := by ring
  refine (Finset.card_le_card_of_injOn
    (fun s : CrossStep n ℓ ↦
      if s.2.2 then (s.2.1.1, s.2.1.2.1, s.2.1.2.2, true)
      else (s.2.1.1, (I.1 \ s.1.1) \ s.2.1.2.1, (s.1.1 \ I.1) \ s.2.1.2.2, false))
    (fun s hs ↦ ?_) (fun a ha b hb heq ↦ ?_)).trans hT_card
  · simp only [Finset.mem_coe, Finset.mem_filter, validCrossSteps, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image] at hs
    rcases hs with ⟨⟨J, hJ, cfg, hcfg, b, rfl⟩, hedge⟩
    simp only [mem_kikuchiOddStepSet] at hcfg
    have hsdI : (I.1 \ J.1).card = 2 * h := by
      have := card_symmDiff_eq_two_mul_card_sdiff (I.2.trans J.2.symm); omega
    have hsdJ : (J.1 \ I.1).card = 2 * h := by
      have := card_symmDiff_eq_two_mul_card_sdiff (J.2.trans I.2.symm)
      rw [symmDiff_comm] at this; omega
    cases b
    · simp only [crossStepGaussEdge, Bool.false_eq_true, ↓reduceIte,
        kikuchiOddEdge₁_eq_insert] at hedge
      have hw : cfg.1 ∈ e.1 := by rw [← hedge]; exact Finset.mem_insert_self _ _
      simp only [T, Finset.mem_coe, Bool.false_eq_true, ↓reduceIte, Finset.mem_product,
        Finset.mem_powersetCard, Finset.mem_univ, and_true]
      exact ⟨hw, ⟨Finset.sdiff_subset.trans Finset.sdiff_subset,
        by rw [Finset.card_sdiff_of_subset hcfg.2.1.1, hsdI, hcfg.2.1.2]; omega⟩,
        ⟨Finset.subset_univ _,
        by rw [Finset.card_sdiff_of_subset hcfg.2.2.1, hsdJ, hcfg.2.2.2]; omega⟩⟩
    · simp only [crossStepGaussEdge, ↓reduceIte, kikuchiOddEdge₂_eq_insert] at hedge
      have hw : cfg.1 ∈ e.1 := by rw [← hedge]; exact Finset.mem_insert_self _ _
      simp only [T, Finset.mem_coe, ↓reduceIte, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_univ, and_true]
      exact ⟨hw, ⟨hcfg.2.1.1.trans Finset.sdiff_subset, hcfg.2.1.2⟩,
        ⟨Finset.subset_univ _, hcfg.2.2.2⟩⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, validCrossSteps, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image] at ha hb
    rcases ha with ⟨⟨Ja, hJa, cfga, hcfga, ba, rfl⟩, hea⟩
    rcases hb with ⟨⟨Jb, hJb, cfgb, hcfgb, bb, rfl⟩, heb⟩
    have hba : ba = bb := by
      cases ba <;> cases bb <;> simp at heq ⊢
    subst hba
    simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfga hcfgb
    cases ba
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨hw, hS2, hT2, _⟩
      simp only [crossStepGaussEdge, Bool.false_eq_true, ↓reduceIte] at hea heb
      have he_eq : kikuchiOddEdge₁ cfga = kikuchiOddEdge₁ cfgb := hea.trans heb.symm
      -- Recover `S₁ = e ∩ I` and `T₁ = (e.erase w) \ I`!
      have hS1_a : kikuchiOddEdge₁ cfga ∩ I.1 = cfga.2.1 := by
        ext x
        simp only [kikuchiOddEdge₁_eq_insert, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | (hxS | hxT), hxI⟩
          · exact (hcfga.1 (Or.inl hxI)).elim
          · exact hxS
          · exact ((Finset.mem_sdiff.mp (hcfga.2.2.1 hxT)).2 hxI).elim
        · intro hxS; exact ⟨Or.inr (Or.inl hxS), (Finset.mem_sdiff.mp (hcfga.2.1.1 hxS)).1⟩
      have hS1_b : kikuchiOddEdge₁ cfgb ∩ I.1 = cfgb.2.1 := by
        ext x
        simp only [kikuchiOddEdge₁_eq_insert, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | (hxS | hxT), hxI⟩
          · exact (hcfgb.1 (Or.inl hxI)).elim
          · exact hxS
          · exact ((Finset.mem_sdiff.mp (hcfgb.2.2.1 hxT)).2 hxI).elim
        · intro hxS; exact ⟨Or.inr (Or.inl hxS), (Finset.mem_sdiff.mp (hcfgb.2.1.1 hxS)).1⟩
      have hS1 : cfga.2.1 = cfgb.2.1 := by rw [← hS1_a, ← hS1_b, he_eq]
      have hT1_a : (kikuchiOddEdge₁ cfga).erase cfga.1 \ I.1 = cfga.2.2 := by
        ext x; simp only [kikuchiOddEdge₁_eq_insert, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨⟨hne, rfl | (hxS | hxT)⟩, hxI⟩
          · exact (hne rfl).elim
          · exact (hxI (Finset.mem_sdiff.mp (hcfga.2.1.1 hxS)).1).elim
          · exact hxT
        · intro hxT
          have hmem := Finset.mem_sdiff.mp (hcfga.2.2.1 hxT)
          exact ⟨⟨fun h ↦ hcfga.1 (Or.inr (h ▸ hmem.1)), Or.inr (Or.inr hxT)⟩, hmem.2⟩
      have hT1_b : (kikuchiOddEdge₁ cfgb).erase cfgb.1 \ I.1 = cfgb.2.2 := by
        ext x; simp only [kikuchiOddEdge₁_eq_insert, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨⟨hne, rfl | (hxS | hxT)⟩, hxI⟩
          · exact (hne rfl).elim
          · exact (hxI (Finset.mem_sdiff.mp (hcfgb.2.1.1 hxS)).1).elim
          · exact hxT
        · intro hxT
          have hmem := Finset.mem_sdiff.mp (hcfgb.2.2.1 hxT)
          exact ⟨⟨fun h ↦ hcfgb.1 (Or.inr (h ▸ hmem.1)), Or.inr (Or.inr hxT)⟩, hmem.2⟩
      have hT1 : cfga.2.2 = cfgb.2.2 := by rw [← hT1_a, ← hT1_b, he_eq, hw]
      have hIJ : I.1 \ Ja.1 = I.1 \ Jb.1 := by
        rw [← Finset.sdiff_union_of_subset hcfga.2.1.1, ← Finset.sdiff_union_of_subset hcfgb.2.1.1,
          hS2, hS1]
      have hJI : Ja.1 \ I.1 = Jb.1 \ I.1 := by
        rw [← Finset.sdiff_union_of_subset hcfga.2.2.1, ← Finset.sdiff_union_of_subset hcfgb.2.2.1,
          hT2, hT1]
      have hJeq : Ja = Jb := by
        apply Subtype.ext; ext x
        by_cases hxI : x ∈ I.1
        · have h := congrArg (x ∈ ·) hIJ
          simp only [Finset.mem_sdiff, hxI, true_and, eq_iff_iff] at h
          exact not_iff_not.mp h
        · have h := congrArg (x ∈ ·) hJI
          simp only [Finset.mem_sdiff, hxI, not_false_eq_true, and_true, eq_iff_iff] at h
          exact h
      have hcfg_eq : cfga = cfgb := by
        rcases cfga with ⟨wa, S1a, T1a⟩; rcases cfgb with ⟨wb, S1b, T1b⟩
        simp only at hw hS1 hT1; rw [hw, hS1, hT1]
      rw [hJeq, hcfg_eq]
    · simp only [↓reduceIte, Prod.mk.injEq] at heq
      rcases heq with ⟨hw, hS1, hT1, _⟩
      simp only [crossStepGaussEdge, ↓reduceIte] at hea heb
      have he_eq : kikuchiOddEdge₂ I Ja cfga = kikuchiOddEdge₂ I Jb cfgb := hea.trans heb.symm
      have hS2_a : kikuchiOddEdge₂ I Ja cfga ∩ I.1 = (I.1 \ Ja.1) \ cfga.2.1 := by
        ext x; simp only [kikuchiOddEdge₂_eq_insert, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨rfl | (hxS | hxT), hxI⟩
          · exact (hcfga.1 (Or.inl hxI)).elim
          · exact hxS
          · exact (hxT.1.2 hxI).elim
        · intro hxS; exact ⟨Or.inr (Or.inl hxS), hxS.1.1⟩
      have hS2_b : kikuchiOddEdge₂ I Jb cfgb ∩ I.1 = (I.1 \ Jb.1) \ cfgb.2.1 := by
        ext x; simp only [kikuchiOddEdge₂_eq_insert, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨rfl | (hxS | hxT), hxI⟩
          · exact (hcfgb.1 (Or.inl hxI)).elim
          · exact hxS
          · exact (hxT.1.2 hxI).elim
        · intro hxS; exact ⟨Or.inr (Or.inl hxS), hxS.1.1⟩
      have hS2 : (I.1 \ Ja.1) \ cfga.2.1 = (I.1 \ Jb.1) \ cfgb.2.1 := by
        rw [← hS2_a, ← hS2_b, he_eq]
      have hT2_a : (kikuchiOddEdge₂ I Ja cfga).erase cfga.1 \ I.1 = (Ja.1 \ I.1) \ cfga.2.2 := by
        ext x; simp only [kikuchiOddEdge₂_eq_insert, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨⟨hne, rfl | (hxS | hxT)⟩, hxI⟩
          · exact (hne rfl).elim
          · exact (hxI hxS.1.1).elim
          · exact hxT
        · intro hxT; exact ⟨⟨fun h ↦ hcfga.1 (Or.inr (h ▸ hxT.1.1)), Or.inr (Or.inr hxT)⟩, hxT.1.2⟩
      have hT2_b : (kikuchiOddEdge₂ I Jb cfgb).erase cfgb.1 \ I.1 = (Jb.1 \ I.1) \ cfgb.2.2 := by
        ext x; simp only [kikuchiOddEdge₂_eq_insert, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨⟨hne, rfl | (hxS | hxT)⟩, hxI⟩
          · exact (hne rfl).elim
          · exact (hxI hxS.1.1).elim
          · exact hxT
        · intro hxT; exact ⟨⟨fun h ↦ hcfgb.1 (Or.inr (h ▸ hxT.1.1)), Or.inr (Or.inr hxT)⟩, hxT.1.2⟩
      have hT2 : (Ja.1 \ I.1) \ cfga.2.2 = (Jb.1 \ I.1) \ cfgb.2.2 := by
        rw [← hT2_a, ← hT2_b, he_eq, hw]
      have hIJ : I.1 \ Ja.1 = I.1 \ Jb.1 := by
        rw [← Finset.sdiff_union_of_subset hcfga.2.1.1, ← Finset.sdiff_union_of_subset hcfgb.2.1.1,
          hS2, hS1]
      have hJI : Ja.1 \ I.1 = Jb.1 \ I.1 := by
        rw [← Finset.sdiff_union_of_subset hcfga.2.2.1, ← Finset.sdiff_union_of_subset hcfgb.2.2.1,
          hT2, hT1]
      have hJeq : Ja = Jb := by
        apply Subtype.ext; ext x
        by_cases hxI : x ∈ I.1
        · have h := congrArg (x ∈ ·) hIJ
          simp only [Finset.mem_sdiff, hxI, true_and, eq_iff_iff] at h
          exact not_iff_not.mp h
        · have h := congrArg (x ∈ ·) hJI
          simp only [Finset.mem_sdiff, hxI, not_false_eq_true, and_true, eq_iff_iff] at h
          exact h
      have hcfg_eq : cfga = cfgb := by
        rcases cfga with ⟨wa, S1a, T1a⟩; rcases cfgb with ⟨wb, S1b, T1b⟩
        simp only at hw hS1 hT1; rw [hw, hS1, hT1]
      rw [hJeq, hcfg_eq]

private theorem card_crossStepGaussEdge {n r ℓ : ℕ} (hr : Odd r) {I : SubsetIdx n ℓ}
    {s : CrossStep n ℓ} (hs : s ∈ validCrossSteps n r ℓ I) :
    (crossStepGaussEdge I s).card = r := by
  simp only [validCrossSteps, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image] at hs
  rcases hs with ⟨J, hJ, cfg, hcfg, b, rfl⟩
  cases b
  · simpa [crossStepGaussEdge] using card_kikuchiOddEdge₁ hr hJ hcfg
  · simpa [crossStepGaussEdge] using card_kikuchiOddEdge₂ hr hJ hcfg

private theorem card_crossStepPlantedEdge {n r ℓ : ℕ} (hr : Odd r) {I : SubsetIdx n ℓ}
    {s : CrossStep n ℓ} (hs : s ∈ validCrossSteps n r ℓ I) :
    (crossStepPlantedEdge I s).card = r := by
  simp only [validCrossSteps, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image] at hs
  rcases hs with ⟨J, hJ, cfg, hcfg, b, rfl⟩
  cases b
  · simpa [crossStepPlantedEdge] using card_kikuchiOddEdge₂ hr hJ hcfg
  · simpa [crossStepPlantedEdge] using card_kikuchiOddEdge₁ hr hJ hcfg

/-- Closed even-multiplicity cross-term trace-walk of length `2 * q`. -/
private structure CrossWalk (n r ℓ q : ℕ) where
  boundary : Fin (2 * q) → SubsetIdx n ℓ
  step : Fin (2 * q) → CrossStep n ℓ
  step_mem : ∀ t : Fin (2 * q), step t ∈ validCrossSteps n r ℓ (boundary t)
  step_next : ∀ t : Fin (2 * q), (step t).1 = boundary (finRotate (2 * q) t)
  even_mul : ∀ e : SubsetIdx n r,
    Even (Finset.univ.filter fun t : Fin (2 * q) ↦
      crossStepGaussEdge (boundary t) (step t) = e.1).card

private noncomputable instance instFintypeCrossWalk (n r ℓ q : ℕ) :
    Fintype (CrossWalk n r ℓ q) :=
  have : Finite (CrossWalk n r ℓ q) :=
    Finite.of_injective (fun P : CrossWalk n r ℓ q ↦ (P.boundary, P.step))
      (fun a b h ↦ by cases a; cases b; cases h; rfl)
  Fintype.ofFinite _

private def CrossWalk.gaussEdge {n r ℓ q : ℕ} (hr : Odd r) (P : CrossWalk n r ℓ q)
    (t : Fin (2 * q)) : SubsetIdx n r :=
  ⟨crossStepGaussEdge (P.boundary t) (P.step t), card_crossStepGaussEdge hr (P.step_mem t)⟩

private def CrossWalk.plantedEdge {n r ℓ q : ℕ} (hr : Odd r) (P : CrossWalk n r ℓ q)
    (t : Fin (2 * q)) : SubsetIdx n r :=
  ⟨crossStepPlantedEdge (P.boundary t) (P.step t), card_crossStepPlantedEdge hr (P.step_mem t)⟩

/-- Step code for the two-degree cross-term trace-moment bound. -/
private inductive CrossStepCode (D₁ D₂ q : ℕ)
  | first (idx : Fin D₁)
  | middle (eIdx : Fin (2 * q)) (sIdx : Fin D₂)
  | last (eIdx : Fin (2 * q)) (sIdx : Fin D₂)
  deriving DecidableEq

private instance instFintypeCrossStepCode (D₁ D₂ q : ℕ) :
    Fintype (CrossStepCode D₁ D₂ q) :=
  Fintype.ofEquiv (Fin D₁ ⊕ (Fin (2 * q) × Fin D₂) ⊕ (Fin (2 * q) × Fin D₂))
    { toFun := fun s ↦ match s with
        | .inl i => .first i
        | .inr (.inl ⟨e, j⟩) => .middle e j
        | .inr (.inr ⟨e, j⟩) => .last e j
      invFun := fun c ↦ match c with
        | .first i => .inl i
        | .middle e j => .inr (.inl (e, j))
        | .last e j => .inr (.inr (e, j))
      left_inv := fun s ↦ by rcases s with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun c ↦ by cases c <;> rfl }

/-- **Explicit Trace-Moment Bound for `kikuchiCrossOdd`**:
for any odd `r ≥ 3`, `ℓ ≥ 1`, `n ≥ 1`, `q ≥ 1`, and `v : Fin n → ℝ` with `∀ i, |v i| ≤ K`
(`0 ≤ K`),
`E[Tr(M_cross(v, G)^{2q})] ≤ choose n ℓ · (K^r · (2 · √(D₁ · (2q · D₂)) + 8q² · D₂))^{2q}`
where `D₁ = 2 n^r ℓ^{r - 1}` and `D₂ = 2 r n^{r / 2} ℓ^{r / 2}`. -/
theorem odd_cross_term_trace_moment_bound {n r ℓ q : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hq : 1 ≤ q) {v : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ i : Fin n, |v i| ≤ K) :
    let D₁ : ℕ := 2 * n ^ r * ℓ ^ (r - 1)
    let D₂ : ℕ := 2 * r * n ^ (r / 2) * ℓ ^ (r / 2)
    (∫ G : SymTensor n r, (kikuchiCrossOdd n r ℓ v G ^ (2 * q)).trace
      ∂(gaussianTensorMeasure n r)) ≤
      (n.choose ℓ : ℝ) *
        (K ^ r * (2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) +
          (8 * (q : ℝ) ^ 2) * (D₂ : ℝ))) ^ (2 * q) := by
  classical
  intro D₁ D₂
  have hD₁_pos : 0 < D₁ := by
    dsimp only [D₁]; exact Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) _))
      (pow_pos (by omega) _)
  have hD₂_pos : 0 < D₂ := by
    dsimp only [D₂]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (pow_pos (by omega) _)) (pow_pos (by omega) _)
  have h2q : 2 * q ≠ 0 := by omega
  have h2q_pos : (0 : ℝ) < (2 * q : ℝ) := by positivity
  have hD₁_posR : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_pos
  have hD₂_posR : (0 : ℝ) < (D₂ : ℝ) := by exact_mod_cast hD₂_pos
  -- Expand `Tr(M_cross^{2q})` into a sum over `CrossWalk`s!
  have hexpand : ∀ G : SymTensor n r,
      (kikuchiCrossOdd n r ℓ v G ^ (2 * q)).trace =
        ∑ w : Fin (2 * q) → SubsetIdx n ℓ,
          ∏ t : Fin (2 * q), kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t)) :=
    fun G ↦ Matrix.trace_pow_eq_sum_prod (kikuchiCrossOdd n r ℓ v G) h2q
  simp_rw [hexpand]
  -- Expand each matrix entry over `validCrossSteps` matching `w (t+1)`.
  have hentry : ∀ (I J : SubsetIdx n ℓ) (G : SymTensor n r),
      kikuchiCrossOdd n r ℓ v G I J =
        ∑ s ∈ (validCrossSteps n r ℓ I).filter (fun s ↦ s.1 = J),
          if hmem : s ∈ validCrossSteps n r ℓ I then
            let eG : SubsetIdx n r := ⟨crossStepGaussEdge I s, card_crossStepGaussEdge hr hmem⟩
            let eP : SubsetIdx n r := ⟨crossStepPlantedEdge I s, card_crossStepPlantedEdge hr hmem⟩
            plantedTensor v eP * G eG
          else 0 := by
    intro I J G
    rw [kikuchiCrossOdd_apply]
    by_cases hIJ : (I.1 ∆ J.1).card = 2 * r - 2
    · rw [dite_eq_left ⟨hr, hIJ⟩]
      have hfilt_eq : (validCrossSteps n r ℓ I).filter (fun s ↦ s.1 = J) =
          (kikuchiOddStepSet (r := r) I J).biUnion fun cfg ↦
            Finset.univ.image fun b : Bool ↦ (J, cfg, b) := by
        ext s
        simp only [Finset.mem_filter, validCrossSteps, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨J', hJ', cfg, hcfg, b, rfl⟩, rfl⟩
          exact ⟨cfg, hcfg, b, rfl⟩
        · rintro ⟨cfg, hcfg, b, rfl⟩
          exact ⟨⟨J, hIJ, cfg, hcfg, b, rfl⟩, rfl⟩
      rw [hfilt_eq, Finset.sum_biUnion]
      · rw [← Finset.sum_attach (kikuchiOddStepSet (r := r) I J)]
        refine Finset.sum_congr rfl fun cfg _ ↦ ?_
        rw [Finset.sum_image (fun a _ b _ h ↦ congrArg (fun x ↦ x.2.2) h)]
        rw [Fintype.sum_bool]
        have hmem_t : (J, cfg.1, true) ∈ validCrossSteps n r ℓ I := by
          simp only [validCrossSteps, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_image]
          exact ⟨J, hIJ, cfg.1, cfg.2, true, rfl⟩
        have hmem_f : (J, cfg.1, false) ∈ validCrossSteps n r ℓ I := by
          simp only [validCrossSteps, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_image]
          exact ⟨J, hIJ, cfg.1, cfg.2, false, rfl⟩
        rw [dite_eq_left hmem_t, dite_eq_left hmem_f]
        simp only [crossStepGaussEdge, crossStepPlantedEdge, ↓reduceIte, Bool.false_eq_true]
        ring
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
        rcases hx₁ with ⟨b₁, rfl⟩; rcases hx₂ with ⟨b₂, heq⟩
        exact hne (congrArg (fun x ↦ x.2.1) heq).symm
    · rw [dite_eq_right (fun hc ↦ hIJ hc.2)]
      have hemp : (validCrossSteps n r ℓ I).filter (fun s ↦ s.1 = J) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s hs hJeq
        simp only [validCrossSteps, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image] at hs
        rcases hs with ⟨J', hJ', _, _, _, rfl⟩
        exact hIJ (hJeq ▸ hJ')
      rw [hemp, Finset.sum_empty]
  -- Bound the expectation directly by a sum over `CrossWalk`s using `|plantedTensor v e| ≤ K^r`.
  have hwalk_bound :
      (∫ G : SymTensor n r,
        (∑ w : Fin (2 * q) → SubsetIdx n ℓ,
          ∏ t : Fin (2 * q), kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t)))
        ∂(gaussianTensorMeasure n r)) ≤
      ∑ P : CrossWalk n r ℓ q,
        K ^ (r * (2 * q)) *
          ∏ e : SubsetIdx n r,
            ∫ y : ℝ, y ^ (Finset.univ.filter fun t : Fin (2 * q) ↦
              P.gaussEdge hr t = e).card ∂(ProbabilityTheory.gaussianReal 0 1) := by
    have hprod_exp : ∀ (w : Fin (2 * q) → SubsetIdx n ℓ) (G : SymTensor n r),
        (∏ t : Fin (2 * q), kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t))) =
        ∑ s : ∀ t : Fin (2 * q),
            {s : CrossStep n ℓ //
              s ∈ (validCrossSteps n r ℓ (w t)).filter (fun s ↦ s.1 = w (finRotate (2 * q) t))},
          (∏ t : Fin (2 * q),
            plantedTensor v ⟨crossStepPlantedEdge (w t) (s t).1,
              card_crossStepPlantedEdge hr (Finset.mem_filter.mp (s t).2).1⟩) *
          (∏ t : Fin (2 * q),
            G ⟨crossStepGaussEdge (w t) (s t).1,
              card_crossStepGaussEdge hr (Finset.mem_filter.mp (s t).2).1⟩) := by
      intro w G
      have h1 : ∀ t : Fin (2 * q),
          kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t)) =
          ∑ s : {s : CrossStep n ℓ //
              s ∈ (validCrossSteps n r ℓ (w t)).filter (fun s ↦ s.1 = w (finRotate (2 * q) t))},
            plantedTensor v ⟨crossStepPlantedEdge (w t) s.1,
              card_crossStepPlantedEdge hr (Finset.mem_filter.mp s.2).1⟩ *
            G ⟨crossStepGaussEdge (w t) s.1,
              card_crossStepGaussEdge hr (Finset.mem_filter.mp s.2).1⟩ := by
        intro t
        rw [hentry, ← Finset.sum_attach]
        refine Finset.sum_congr (by ext x; simp) fun s _ ↦ ?_
        rw [dite_eq_left (Finset.mem_filter.mp s.2).1]
      simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
    simp_rw [hprod_exp]
    rw [MeasureTheory.integral_finsetSum _ (fun w _ ↦
      MeasureTheory.integrable_finsetSum _ (fun s _ ↦ by
        rw [gaussianTensorMeasure_eq_pi]
        exact (integrable_prod_pi (fun _ m _ ↦ integrable_pow_gaussianReal_std m) _).const_mul _))]
    have hsum_sigma :
        (∑ w : Fin (2 * q) → SubsetIdx n ℓ,
          ∫ G : SymTensor n r,
            (∑ s : ∀ t : Fin (2 * q),
                {s : CrossStep n ℓ //
                  s ∈ (validCrossSteps n r ℓ (w t)).filter (fun s ↦ s.1 = w (finRotate (2 * q) t))},
              (∏ t : Fin (2 * q),
                plantedTensor v ⟨crossStepPlantedEdge (w t) (s t).1,
                  card_crossStepPlantedEdge hr (Finset.mem_filter.mp (s t).2).1⟩) *
              (∏ t : Fin (2 * q),
                G ⟨crossStepGaussEdge (w t) (s t).1,
                  card_crossStepGaussEdge hr (Finset.mem_filter.mp (s t).2).1⟩))
            ∂(gaussianTensorMeasure n r)) =
        ∑ x : Σ w : Fin (2 * q) → SubsetIdx n ℓ,
            ∀ t : Fin (2 * q),
              {s : CrossStep n ℓ //
                s ∈ (validCrossSteps n r ℓ (w t)).filter (fun s ↦ s.1 = w (finRotate (2 * q) t))},
          (∏ t : Fin (2 * q),
            plantedTensor v ⟨crossStepPlantedEdge (x.1 t) (x.2 t).1,
              card_crossStepPlantedEdge hr (Finset.mem_filter.mp (x.2 t).2).1⟩) *
            (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ (Finset.univ.filter fun t : Fin (2 * q) ↦
              crossStepGaussEdge (x.1 t) (x.2 t).1 = e.1).card
              ∂(ProbabilityTheory.gaussianReal 0 1)) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ (fun s _ ↦ by
        rw [gaussianTensorMeasure_eq_pi]
        exact (integrable_prod_pi (fun _ m _ ↦ integrable_pow_gaussianReal_std m) _).const_mul _)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [MeasureTheory.integral_const_mul, gaussianTensorMeasure_eq_pi,
        integral_prod_pi_eq_prod_moment (fun _ m _ ↦ integrable_pow_gaussianReal_std m)]
      congr 1
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      refine congrArg (fun m ↦ ∫ y : ℝ, y ^ m ∂(ProbabilityTheory.gaussianReal 0 1)) ?_
      congr 1; ext t; simp [Subtype.ext_iff]
    rw [hsum_sigma]
    -- Restrict to even-multiplicity walks (odd-multiplicity terms vanish!).
    let Good := (Finset.univ : Finset (Σ w : Fin (2 * q) → SubsetIdx n ℓ,
      ∀ t : Fin (2 * q), {s : CrossStep n ℓ //
        s ∈ (validCrossSteps n r ℓ (w t)).filter (fun s ↦ s.1 = w (finRotate (2 * q) t))})).filter
      fun x ↦ ∀ e : SubsetIdx n r,
        Even (Finset.univ.filter fun t : Fin (2 * q) ↦
          crossStepGaussEdge (x.1 t) (x.2 t).1 = e.1).card
    rw [← Finset.sum_subset (Finset.subset_univ Good) (fun x _ hx ↦ by
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      push Not at hx; rcases hx with ⟨e, he⟩
      rcases he with ⟨k, hk⟩
      have h0 : ∏ e' : SubsetIdx n r,
          ∫ y : ℝ, y ^ (Finset.univ.filter fun t : Fin (2 * q) ↦
            crossStepGaussEdge (x.1 t) (x.2 t).1 = e'.1).card
          ∂(ProbabilityTheory.gaussianReal 0 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) (by rw [hk, gaussian_moment_odd_eq_zero])
      rw [h0, mul_zero])]
    -- Biject `Good` with `CrossWalk n r ℓ q` and bound `|∏ plantedTensor v| ≤ K^{r * 2q}`!
    have hbij : (∑ x ∈ Good,
        (∏ t : Fin (2 * q),
          plantedTensor v ⟨crossStepPlantedEdge (x.1 t) (x.2 t).1,
            card_crossStepPlantedEdge hr (Finset.mem_filter.mp (x.2 t).2).1⟩) *
          (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ (Finset.univ.filter fun t : Fin (2 * q) ↦
            crossStepGaussEdge (x.1 t) (x.2 t).1 = e.1).card
            ∂(ProbabilityTheory.gaussianReal 0 1))) ≤
        ∑ x ∈ Good,
          K ^ (r * (2 * q)) *
            (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ (Finset.univ.filter fun t : Fin (2 * q) ↦
              crossStepGaussEdge (x.1 t) (x.2 t).1 = e.1).card
              ∂(ProbabilityTheory.gaussianReal 0 1)) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hev := (Finset.mem_filter.mp hx).2
      have hmom_nn : 0 ≤ ∏ e : SubsetIdx n r,
          ∫ y : ℝ, y ^ (Finset.univ.filter fun t : Fin (2 * q) ↦
            crossStepGaussEdge (x.1 t) (x.2 t).1 = e.1).card
          ∂(ProbabilityTheory.gaussianReal 0 1) := by
        refine Finset.prod_nonneg fun e _ ↦ ?_
        rcases hev e with ⟨k, hk⟩
        rw [hk, ← two_mul, gaussian_moment_eq_doubleFactorial]
        positivity
      have hpl_le : (∏ t : Fin (2 * q),
          plantedTensor v ⟨crossStepPlantedEdge (x.1 t) (x.2 t).1,
            card_crossStepPlantedEdge hr (Finset.mem_filter.mp (x.2 t).2).1⟩) ≤
          K ^ (r * (2 * q)) := by
        calc (∏ t : Fin (2 * q),
              plantedTensor v ⟨crossStepPlantedEdge (x.1 t) (x.2 t).1,
                card_crossStepPlantedEdge hr (Finset.mem_filter.mp (x.2 t).2).1⟩)
            ≤ |∏ t : Fin (2 * q),
                plantedTensor v ⟨crossStepPlantedEdge (x.1 t) (x.2 t).1,
                  card_crossStepPlantedEdge hr (Finset.mem_filter.mp (x.2 t).2).1⟩| :=
              le_abs_self _
          _ = ∏ t : Fin (2 * q),
                |plantedTensor v ⟨crossStepPlantedEdge (x.1 t) (x.2 t).1,
                  card_crossStepPlantedEdge hr (Finset.mem_filter.mp (x.2 t).2).1⟩| :=
              Finset.abs_prod _ _
          _ ≤ ∏ _t : Fin (2 * q), K ^ r := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ ?_
              rw [plantedTensor_apply, Finset.abs_prod]
              calc ∏ i ∈ crossStepPlantedEdge (x.1 t) (x.2 t).1, |v i|
                  ≤ ∏ _i ∈ crossStepPlantedEdge (x.1 t) (x.2 t).1, K :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hv i)
                _ = K ^ r := by
                    rw [Finset.prod_const, card_crossStepPlantedEdge hr
                      (Finset.mem_filter.mp (x.2 t).2).1]
          _ = K ^ (r * (2 * q)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      exact mul_le_mul_of_nonneg_right hpl_le hmom_nn
    refine hbij.trans_eq ?_
    refine Finset.sum_bij (fun x hx ↦
      ⟨x.1, fun t ↦ (x.2 t).1, fun t ↦ (Finset.mem_filter.mp (x.2 t).2).1,
        fun t ↦ (Finset.mem_filter.mp (x.2 t).2).2, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ by
        rcases a with ⟨wa, sa⟩; rcases b with ⟨wb, sb⟩
        have hw : wa = wb := congrArg CrossWalk.boundary hab
        subst hw
        have hs : (fun t ↦ (sa t).1) = (fun t ↦ (sb t).1) := congrArg CrossWalk.step hab
        have hs' : sa = sb := funext fun t ↦ Subtype.ext (congrFun hs t)
        subst hs'; rfl)
      (fun P _ ↦ ⟨⟨P.boundary, fun t ↦ ⟨P.step t,
        Finset.mem_filter.mpr ⟨P.step_mem t, P.step_next t⟩⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.even_mul⟩, by cases P; rfl⟩)
      (fun x _ ↦ by
        congr 1
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        refine congrArg (fun m ↦ ∫ y : ℝ, y ^ m ∂(ProbabilityTheory.gaussianReal 0 1)) ?_
        congr 1; ext t; simp [CrossWalk.gaussEdge, Subtype.ext_iff])
  -- Now apply the 2-degree folklore encoding to bound `∑ P : CrossWalk, K^{2qr} ∏ E[g^{mul}]`!
  refine hwalk_bound.trans ?_
  let stepStatus (P : CrossWalk n r ℓ q) (t : Fin (2 * q)) : EdgeAppearance :=
    if ∀ t' < t, P.gaussEdge hr t' ≠ P.gaussEdge hr t then .first
    else if ∀ t' > t, P.gaussEdge hr t' ≠ P.gaussEdge hr t then .last
    else .middle
  let stepEquiv (I : SubsetIdx n ℓ) :
      {s : CrossStep n ℓ // s ∈ validCrossSteps n r ℓ I} ↪ Fin D₁ :=
    (Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by
        rw [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact card_validCrossSteps_le hr hr3 I))
  let edgeStepEquiv (I : SubsetIdx n ℓ) (e : SubsetIdx n r) :
      {s : CrossStep n ℓ // s ∈ (validCrossSteps n r ℓ I).filter
        (fun s ↦ crossStepGaussEdge I s = e.1)} ↪ Fin D₂ :=
    (Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by
        rw [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact card_validCrossSteps_fixed_edge_le hr hr3 I e))
  let prevEdges (P : CrossWalk n r ℓ q) (t : Fin (2 * q)) : List (SubsetIdx n r) :=
    (List.finRange (2 * q)).filterMap fun t' ↦
      if t' < t ∧ stepStatus P t' = .first then some (P.gaussEdge hr t') else none
  let encode (P : CrossWalk n r ℓ q) :
      SubsetIdx n ℓ × (Fin (2 * q) → CrossStepCode D₁ D₂ q) :=
    (P.boundary ⟨0, by omega⟩, fun t ↦
      match stepStatus P t with
      | .first => .first (stepEquiv (P.boundary t) ⟨P.step t, P.step_mem t⟩)
      | .middle =>
          let idx := (prevEdges P t).idxOf (P.gaussEdge hr t)
          let eIdx : Fin (2 * q) := if hlt : idx < 2 * q then ⟨idx, hlt⟩ else ⟨0, by omega⟩
          .middle eIdx (edgeStepEquiv (P.boundary t) (P.gaussEdge hr t)
            ⟨P.step t, Finset.mem_filter.mpr ⟨P.step_mem t, rfl⟩⟩)
      | .last =>
          let idx := (prevEdges P t).idxOf (P.gaussEdge hr t)
          let eIdx : Fin (2 * q) := if hlt : idx < 2 * q then ⟨idx, hlt⟩ else ⟨0, by omega⟩
          .last eIdx (edgeStepEquiv (P.boundary t) (P.gaussEdge hr t)
            ⟨P.step t, Finset.mem_filter.mpr ⟨P.step_mem t, rfl⟩⟩))
  -- Prove injectivity of `encode`.
  have hlen_prev : ∀ (P : CrossWalk n r ℓ q) (t : Fin (2 * q)), (prevEdges P t).length ≤ 2 * q := by
    intro P t
    simpa [prevEdges, List.length_finRange] using List.length_filterMap_le _ (List.finRange (2 * q))
  have hmem_prev : ∀ (P : CrossWalk n r ℓ q) (t : Fin (2 * q)),
      stepStatus P t ≠ .first → P.gaussEdge hr t ∈ prevEdges P t := by
    intro P t hne
    have hnotF : ¬ ∀ t' < t, P.gaussEdge hr t' ≠ P.gaussEdge hr t := by
      intro hall; exact hne (by dsimp only [stepStatus]; rw [ite_eq_left hall])
    push Not at hnotF
    let F := Finset.univ.filter fun t' : Fin (2 * q) ↦ P.gaussEdge hr t' = P.gaussEdge hr t
    have hFne : F.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let tMin := F.min' hFne
    have htMin_eq : P.gaussEdge hr tMin = P.gaussEdge hr t :=
      (Finset.mem_filter.mp (Finset.min'_mem F hFne)).2
    have htMin_lt : tMin < t := by
      rcases hnotF with ⟨t', ht'lt, ht'eq⟩
      exact lt_of_le_of_lt
        (Finset.min'_le F t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'eq⟩)) ht'lt
    have htMin_first : stepStatus P tMin = .first := by
      simp only [stepStatus]; rw [ite_eq_left]
      intro s hs he'
      exact not_lt_of_ge (Finset.min'_le F s
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans htMin_eq⟩)) hs
    simp only [prevEdges, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨tMin, by simp [htMin_lt, htMin_first, htMin_eq]⟩
  have hinj : Function.Injective encode := by
    intro P₁ P₂ henc
    have hS0 : P₁.boundary ⟨0, by omega⟩ = P₂.boundary ⟨0, by omega⟩ := congrArg Prod.fst henc
    have hcode : ∀ t, (encode P₁).2 t = (encode P₂).2 t :=
      fun t ↦ congrFun (congrArg Prod.snd henc) t
    have hind : ∀ k : ℕ, k ≤ 2 * q →
        (∀ t : Fin (2 * q), t.val < k →
          P₁.boundary t = P₂.boundary t ∧
          P₁.step t = P₂.step t ∧
          P₁.gaussEdge hr t = P₂.gaussEdge hr t ∧
          stepStatus P₁ t = stepStatus P₂ t) ∧
        (∀ hlt : k < 2 * q, P₁.boundary ⟨k, hlt⟩ = P₂.boundary ⟨k, hlt⟩) := by
      intro k hk
      induction k with
      | zero => exact ⟨fun t ht ↦ (Nat.not_lt_zero _ ht).elim, fun _ ↦ hS0⟩
      | succ m ih =>
        obtain ⟨ih_prev, ih_cur⟩ := ih (by omega)
        have hltm : m < 2 * q := by omega
        let tm : Fin (2 * q) := ⟨m, hltm⟩
        have hSm : P₁.boundary tm = P₂.boundary tm := ih_cur hltm
        have hprev_eq : prevEdges P₁ tm = prevEdges P₂ tm := by
          simp only [prevEdges]
          refine List.filterMap_congr fun t' _ ↦ ?_
          by_cases hlt : t' < tm
          · have hp := ih_prev t' hlt; rw [hp.2.2.1, hp.2.2.2]
          · simp [hlt]
        have hcm := hcode tm
        have hstat : stepStatus P₁ tm = stepStatus P₂ tm := by
          dsimp only [encode] at hcm
          cases h1 : stepStatus P₁ tm <;> cases h2 : stepStatus P₂ tm <;>
            simp [h1, h2] at hcm ⊢
        have hstep_eq : P₁.step tm = P₂.step tm := by
          have hstep_inj : ∀ {I₁ I₂ : SubsetIdx n ℓ} (_hI : I₁ = I₂)
              {s₁ : {s : CrossStep n ℓ // s ∈ validCrossSteps n r ℓ I₁}}
              {s₂ : {s : CrossStep n ℓ // s ∈ validCrossSteps n r ℓ I₂}},
              stepEquiv I₁ s₁ = stepEquiv I₂ s₂ → s₁.1 = s₂.1 := by
            rintro I₁ _ rfl s₁ s₂ h; exact congrArg Subtype.val ((stepEquiv I₁).injective h)
          have hedge_step_inj : ∀ {I₁ I₂ : SubsetIdx n ℓ} (_hI : I₁ = I₂)
              {e₁ e₂ : SubsetIdx n r} (_he : e₁ = e₂)
              {s₁ : {s : CrossStep n ℓ // s ∈ (validCrossSteps n r ℓ I₁).filter
                (fun s ↦ crossStepGaussEdge I₁ s = e₁.1)}}
              {s₂ : {s : CrossStep n ℓ // s ∈ (validCrossSteps n r ℓ I₂).filter
                (fun s ↦ crossStepGaussEdge I₂ s = e₂.1)}},
              edgeStepEquiv I₁ e₁ s₁ = edgeStepEquiv I₂ e₂ s₂ → s₁.1 = s₂.1 := by
            rintro I₁ _ rfl e₁ _ rfl s₁ s₂ h
            exact congrArg Subtype.val ((edgeStepEquiv I₁ e₁).injective h)
          dsimp only [encode] at hcm
          rw [← hstat] at hcm
          cases h1 : stepStatus P₁ tm
          · simp only [h1] at hcm
            exact hstep_inj hSm (CrossStepCode.first.inj hcm)
          · simp only [h1] at hcm
            rcases CrossStepCode.middle.inj hcm with ⟨heIdx, hsIdx⟩
            have hm1 := hmem_prev P₁ tm (by simp [h1])
            have hm2 := hmem_prev P₂ tm (by rw [← hstat]; simp [h1])
            have hl1 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm1) (hlen_prev P₁ tm)
            have hl2 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm2) (hlen_prev P₂ tm)
            rw [dite_eq_left hl1, dite_eq_left hl2] at heIdx
            have hidx : (prevEdges P₁ tm).idxOf (P₁.gaussEdge hr tm) =
                (prevEdges P₂ tm).idxOf (P₂.gaussEdge hr tm) := congrArg Fin.val heIdx
            rw [hprev_eq] at hidx hm1
            have hedge : P₁.gaussEdge hr tm = P₂.gaussEdge hr tm := (List.idxOf_inj hm1).mp hidx
            exact hedge_step_inj hSm hedge hsIdx
          · simp only [h1] at hcm
            rcases CrossStepCode.last.inj hcm with ⟨heIdx, hsIdx⟩
            have hm1 := hmem_prev P₁ tm (by simp [h1])
            have hm2 := hmem_prev P₂ tm (by rw [← hstat]; simp [h1])
            have hl1 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm1) (hlen_prev P₁ tm)
            have hl2 := lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm2) (hlen_prev P₂ tm)
            rw [dite_eq_left hl1, dite_eq_left hl2] at heIdx
            have hidx : (prevEdges P₁ tm).idxOf (P₁.gaussEdge hr tm) =
                (prevEdges P₂ tm).idxOf (P₂.gaussEdge hr tm) := congrArg Fin.val heIdx
            rw [hprev_eq] at hidx hm1
            have hedge : P₁.gaussEdge hr tm = P₂.gaussEdge hr tm := (List.idxOf_inj hm1).mp hidx
            exact hedge_step_inj hSm hedge hsIdx
        have hedge_eq : P₁.gaussEdge hr tm = P₂.gaussEdge hr tm := by
          apply Subtype.ext; simp only [CrossWalk.gaussEdge, hSm, hstep_eq]
        have hnext_eq : P₁.boundary (finRotate (2 * q) tm) =
          P₂.boundary (finRotate (2 * q) tm) := by
          rw [← P₁.step_next tm, ← P₂.step_next tm, hstep_eq]
        refine ⟨fun t ht ↦ ?_, fun hlt ↦ ?_⟩
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt' | heq'
          · exact ih_prev t hlt'
          · have hteq : t = tm := Fin.ext heq'
            rw [hteq]; exact ⟨hSm, hstep_eq, hedge_eq, hstat⟩
        · have hrot : finRotate (2 * q) tm = ⟨m + 1, hlt⟩ := by
            apply Fin.ext; rw [finRotate_val_of_lt (by change m + 1 < 2 * q; omega)]
          rw [← hrot]; exact hnext_eq
    have hfin := (hind (2 * q) le_rfl).1
    rcases P₁ with ⟨b₁, s₁, _, _, _⟩; rcases P₂ with ⟨b₂, s₂, _, _, _⟩
    have hb : b₁ = b₂ := funext fun t ↦ (hfin t t.isLt).1
    have hs : s₁ = s₂ := funext fun t ↦ (hfin t t.isLt).2.1
    subst hb hs; rfl
  -- Define local weights `ψ` on `CrossStepCode D₁ D₂ q`.
  let ψ : CrossStepCode D₁ D₂ q → ℝ
    | .first _ => K ^ r * Real.sqrt (((2 * q : ℝ) * (D₂ : ℝ)) / (D₁ : ℝ))
    | .middle _ _ => K ^ r * (4 * q : ℝ)
    | .last _ _ => K ^ r * Real.sqrt ((D₁ : ℝ) / ((2 * q : ℝ) * (D₂ : ℝ)))
  have hψ_nn : ∀ c, 0 ≤ ψ c := by intro c; cases c <;> dsimp only [ψ] <;> positivity
  have hψ_sum : ∑ c : CrossStepCode D₁ D₂ q, ψ c =
      K ^ r * (2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) +
        (8 * (q : ℝ) ^ 2) * (D₂ : ℝ)) := by
    let e : (Fin D₁ ⊕ (Fin (2 * q) × Fin D₂) ⊕ (Fin (2 * q) × Fin D₂)) ≃
        CrossStepCode D₁ D₂ q :=
      { toFun := fun s ↦ match s with
          | .inl i => .first i
          | .inr (.inl ⟨e, j⟩) => .middle e j
          | .inr (.inr ⟨e, j⟩) => .last e j
        invFun := fun c ↦ match c with
          | .first i => .inl i
          | .middle e j => .inr (.inl (e, j))
          | .last e j => .inr (.inr (e, j))
        left_inv := fun s ↦ by rcases s with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
        right_inv := fun c ↦ by cases c <;> rfl }
    rw [← Fintype.sum_equiv e _ ψ (fun _ ↦ rfl)]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_sum_type, ψ, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h1 : (D₁ : ℝ) * (K ^ r * Real.sqrt (((2 * q : ℝ) * (D₂ : ℝ)) / (D₁ : ℝ))) =
        K ^ r * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) := by
      have hsq : 0 < Real.sqrt (D₁ : ℝ) := Real.sqrt_pos.mpr hD₁_posR
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hD₁_posR.le]
      field_simp [hsq.ne']
      rw [Real.sq_sqrt hD₁_posR.le]; ring
    have h2 : 2 * (q : ℝ) * (D₂ : ℝ) *
        (K ^ r * Real.sqrt ((D₁ : ℝ) / ((2 * q : ℝ) * (D₂ : ℝ)))) =
        K ^ r * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) := by
      have hsq : 0 < Real.sqrt ((2 * q : ℝ) * (D₂ : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      rw [Real.sqrt_div hD₁_posR.le, Real.sqrt_mul hD₁_posR.le]
      field_simp [hsq.ne']
      rw [Real.sq_sqrt (by positivity)]; ring
    have h3 : 2 * (q : ℝ) * (D₂ : ℝ) * (K ^ r * (4 * (q : ℝ))) =
        K ^ r * ((8 * (q : ℝ) ^ 2) * (D₂ : ℝ)) := by ring
    rw [h1, h2, h3]; ring
  -- Weight dominance for every `P : CrossWalk n r ℓ q`!
  have hdom : ∀ P : CrossWalk n r ℓ q,
      K ^ (r * (2 * q)) *
        (∏ e : SubsetIdx n r,
          ∫ y : ℝ, y ^ (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card
          ∂(ProbabilityTheory.gaussianReal 0 1)) ≤
      ∏ t : Fin (2 * q), ψ ((encode P).2 t) := by
    intro P
    have hcard_FL : (Finset.univ.filter fun t : Fin (2 * q) ↦ stepStatus P t = .first).card =
        (Finset.univ.filter fun t : Fin (2 * q) ↦ stepStatus P t = .last).card := by
      let Eused := Finset.univ.image (P.gaussEdge hr)
      have htwo : ∀ t : Fin (2 * q), 2 ≤ (Finset.univ.filter fun s ↦
          P.gaussEdge hr s = P.gaussEdge hr t).card := by
        intro t
        have hev := P.even_mul (P.gaussEdge hr t)
        have hpos : 0 < (Finset.univ.filter fun s ↦ P.gaussEdge hr s = P.gaussEdge hr t).card :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hfilt : (Finset.univ.filter fun s ↦ P.gaussEdge hr s = P.gaussEdge hr t).card =
            (Finset.univ.filter fun s ↦
              crossStepGaussEdge (P.boundary s) (P.step s) = (P.gaussEdge hr t).1).card :=
          Finset.card_bij (fun s _ ↦ s)
            (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              congrArg Subtype.val (Finset.mem_filter.mp hs).2⟩)
            (fun _ _ _ _ h ↦ h)
            (fun s hs ↦ ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Subtype.ext (Finset.mem_filter.mp hs).2⟩, rfl⟩)
        rw [hfilt] at hpos ⊢; rcases hev with ⟨k, hk⟩; omega
      have hF : (Finset.univ.filter fun t ↦ stepStatus P t = .first).card = Eused.card := by
        refine Finset.card_bij (fun t _ ↦ P.gaussEdge hr t)
          (fun t _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun e he ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, stepStatus] at ht₁ ht₂
          have h1 : ∀ t' < t₁, P.gaussEdge hr t' ≠ P.gaussEdge hr t₁ := by
            by_contra hc; split_ifs at ht₁
          have h2 : ∀ t' < t₂, P.gaussEdge hr t' ≠ P.gaussEdge hr t₂ := by
            by_contra hc; split_ifs at ht₂
          rcases lt_trichotomy t₁ t₂ with h | rfl | h
          · exact (h2 t₁ h heq).elim
          · rfl
          · exact (h1 t₂ h heq.symm).elim
        · rcases Finset.mem_image.mp he with ⟨t₀, _, rfl⟩
          let F := Finset.univ.filter fun t ↦ P.gaussEdge hr t = P.gaussEdge hr t₀
          have hne : F.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          let tMin := F.min' hne
          have heq := (Finset.mem_filter.mp (Finset.min'_mem F hne)).2
          refine ⟨tMin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
          simp only [stepStatus]; rw [ite_eq_left]
          intro s hs he'
          exact not_lt_of_ge (Finset.min'_le F s
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans heq⟩)) hs
      have hL : (Finset.univ.filter fun t ↦ stepStatus P t = .last).card = Eused.card := by
        refine Finset.card_bij (fun t _ ↦ P.gaussEdge hr t)
          (fun t _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun e he ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, stepStatus] at ht₁ ht₂
          have h1 : ∀ t' > t₁, P.gaussEdge hr t' ≠ P.gaussEdge hr t₁ := by
            by_contra hc; split_ifs at ht₁
          have h2 : ∀ t' > t₂, P.gaussEdge hr t' ≠ P.gaussEdge hr t₂ := by
            by_contra hc; split_ifs at ht₂
          rcases lt_trichotomy t₁ t₂ with h | rfl | h
          · exact (h1 t₂ h heq.symm).elim
          · rfl
          · exact (h2 t₁ h heq).elim
        · rcases Finset.mem_image.mp he with ⟨t₀, _, rfl⟩
          let F := Finset.univ.filter fun t ↦ P.gaussEdge hr t = P.gaussEdge hr t₀
          have hne : F.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          let tMax := F.max' hne
          have heq := (Finset.mem_filter.mp (Finset.max'_mem F hne)).2
          have hc2 := htwo t₀
          refine ⟨tMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
          have hnotF : ¬ ∀ s < tMax, P.gaussEdge hr s ≠ P.gaussEdge hr tMax := by
            intro hall
            have hsub : F ⊆ {tMax} := by
              intro s hs; rw [Finset.mem_singleton]
              rcases lt_or_eq_of_le (Finset.le_max' F s hs) with hlt | h
              · exact (hall s hlt ((Finset.mem_filter.mp hs).2.trans heq.symm)).elim
              · exact h
            have := Finset.card_le_card hsub; simp only [Finset.card_singleton] at this
            have hFcard : F.card = (Finset.univ.filter fun s ↦
              P.gaussEdge hr s = P.gaussEdge hr t₀).card := rfl
            omega
          simp only [stepStatus]; rw [ite_eq_right hnotF, ite_eq_left]
          intro s hs he'
          exact not_lt_of_ge (Finset.le_max' F s
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans heq⟩)) hs
      rw [hF, hL]
    have hprod_ψ : ∏ t : Fin (2 * q), ψ ((encode P).2 t) =
        K ^ (r * (2 * q)) *
          ∏ t : Fin (2 * q), if stepStatus P t = .middle then (4 * q : ℝ) else 1 := by
      have hterm : ∀ t : Fin (2 * q), ψ ((encode P).2 t) =
          K ^ r *
            (if stepStatus P t = .middle then (4 * q : ℝ) else 1) *
            (if stepStatus P t =
              .first then Real.sqrt (((2 * q : ℝ) * (D₂ : ℝ)) / (D₁ : ℝ)) else 1) *
            (if stepStatus P t =
              .last then Real.sqrt ((D₁ : ℝ) / ((2 * q : ℝ) * (D₂ : ℝ))) else 1) := by
        intro t; dsimp only [encode]
        cases hst : stepStatus P t <;> simp [ψ]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rw [← hcard_FL, mul_assoc (K ^ (r * (2 * q)) * _), ← mul_pow, ← Real.sqrt_mul (by positivity)]
      have hcan : ((2 * q : ℝ) * (D₂ : ℝ)) / (D₁ : ℝ) * ((D₁ : ℝ) / ((2 * q : ℝ) * (D₂ : ℝ))) =
        1 := by
        field_simp [hD₁_posR.ne', hD₂_posR.ne', h2q_pos.ne']
      rw [hcan, Real.sqrt_one, one_pow, mul_one]
    rw [hprod_ψ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmid_eq : ∀ t : Fin (2 * q),
        stepStatus P t = .middle ↔
          (∃ t' < t, P.gaussEdge hr t' = P.gaussEdge hr t) ∧
          (∃ t' > t, P.gaussEdge hr t' = P.gaussEdge hr t) := by
      intro t; simp only [stepStatus]
      split_ifs with h1 h2
      · constructor
        · rintro ⟨⟩
        · rintro ⟨⟨t', ht', he'⟩, _⟩; exact h1 t' ht' he'
      · constructor
        · rintro ⟨⟩
        · rintro ⟨_, ⟨t', ht', he'⟩⟩; exact h2 t' ht' he'
      · push Not at h1 h2; simp [h1, h2]
    have hrew : (∏ t : Fin (2 * q), if stepStatus P t = .middle then (4 * q : ℝ) else 1) =
        ∏ e : SubsetIdx n r, (4 * q : ℝ) ^
          ((Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card - 2) := by
      refine (Finset.prod_congr rfl fun t _ ↦ ?_).trans
        ((prod_middle_slots_eq_prod_edge_sub_two (P.gaussEdge hr) (4 * q : ℝ) (fun e he1 ↦ by
          have hev := P.even_mul e
          have hfilt : (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card =
              (Finset.univ.filter fun t : Fin (2 * q) ↦
                crossStepGaussEdge (P.boundary t) (P.step t) = e.1).card :=
            congrArg Finset.card (by ext t; simp [CrossWalk.gaussEdge, Subtype.ext_iff])
          rw [hfilt] at he1; rcases hev with ⟨k, hk⟩; omega)).trans ?_)
      · by_cases hm : stepStatus P t = .middle
        · rw [ite_eq_left hm, ite_eq_left ((hmid_eq t).mp hm)]
        · rw [ite_eq_right hm, ite_eq_right (mt (hmid_eq t).mpr hm)]
      · refine Finset.prod_congr rfl fun e _ ↦ ?_
        congr 2
    rw [hrew]
    refine Finset.prod_le_prod₀ (fun e _ ↦ ?_) (fun e _ ↦ ?_)
    · have hev : Even (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card := by
        have hfilt : (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card =
            (Finset.univ.filter fun t : Fin (2 * q) ↦
              crossStepGaussEdge (P.boundary t) (P.step t) = e.1).card :=
          congrArg Finset.card (by ext t; simp [CrossWalk.gaussEdge, Subtype.ext_iff])
        rw [hfilt]; exact P.even_mul e
      rcases hev with ⟨k, hk⟩; rw [hk, ← two_mul, gaussian_moment_eq_doubleFactorial]; positivity
    · have hev : Even (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card := by
        have hfilt : (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card =
            (Finset.univ.filter fun t : Fin (2 * q) ↦
              crossStepGaussEdge (P.boundary t) (P.step t) = e.1).card :=
          congrArg Finset.card (by ext t; simp [CrossWalk.gaussEdge, Subtype.ext_iff])
        rw [hfilt]; exact P.even_mul e
      by_cases h0 : (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card = 0
      · rw [h0]; simp
      · have h2 : 2 ≤ (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card := by
          rcases hev with ⟨k, hk⟩; omega
        rcases eq_or_lt_of_le h2 with h_eq2 | hgt2
        · rw [← h_eq2]; simp [gaussian_moment_two]
        · have h4 : 4 ≤ (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card := by
            rcases hev with ⟨k, hk⟩; omega
          have hle2q : (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card ≤
              2 * q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * q))
          have hmom_le : ∫ y : ℝ, y ^ (Finset.univ.filter fun t ↦ P.gaussEdge hr t = e).card
              ∂(ProbabilityTheory.gaussianReal 0 1) ≤
              ((2 * (Finset.univ.filter fun t ↦ P.gaussEdge hr t = e).card : ℝ)) ^
                (((Finset.univ.filter fun t ↦ P.gaussEdge hr t = e).card : ℝ) / 2) :=
            (le_abs_self _).trans (abs_gaussian_moment_le _)
          exact hmom_le.trans (by simpa [Nat.cast_mul, Nat.cast_ofNat] using
            edgeValue_assignment_complete h4 hle2q hev)
  calc ∑ P : CrossWalk n r ℓ q,
        K ^ (r * (2 * q)) *
          ∏ e : SubsetIdx n r,
            ∫ y : ℝ, y ^ (Finset.univ.filter fun t : Fin (2 * q) ↦ P.gaussEdge hr t = e).card
            ∂(ProbabilityTheory.gaussianReal 0 1)
      ≤ ∑ P : CrossWalk n r ℓ q, ∏ t : Fin (2 * q), ψ ((encode P).2 t) :=
        Finset.sum_le_sum fun P _ ↦ hdom P
    _ ≤ ∑ x : SubsetIdx n ℓ × (Fin (2 * q) → CrossStepCode D₁ D₂ q),
          ∏ t : Fin (2 * q), ψ (x.2 t) := by
        rw [← Finset.sum_image (f := fun x ↦ ∏ t : Fin (2 * q), ψ (x.2 t)) (g := encode)
          (fun _ _ _ _ h ↦ hinj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ ↦ Finset.prod_nonneg fun t _ ↦ hψ_nn _)
    _ = (n.choose ℓ : ℝ) * (∑ c : CrossStepCode D₁ D₂ q, ψ c) ^ (2 * q) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul,
          ← Fintype.prod_sum, Finset.prod_const, Fintype.card_fin]
    _ = (n.choose ℓ : ℝ) *
          (K ^ r * (2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) +
            (8 * (q : ℝ) ^ 2) * (D₂ : ℝ))) ^ (2 * q) := by
        rw [hψ_sum]

/-- **High-Probability Spectral Norm Bound for `kikuchiCrossOdd`**:
for any odd `r ≥ 3`, any `K > 0`, and any `ε > 0`, for sufficiently large `n` and every
`1 ≤ ℓ ≤ n^{1/6}` and every bounded vector `v : Fin n → ℝ` with `∀ i, |v i| ≤ K`,
`P_G[‖M_cross(v, G)‖_{sp} > (ε / 4) · n^{3r/4} · ℓ^{3r/4 - 1/2}] ≤ ε` (in fact,
`‖M_cross(v, G)‖_{sp} = O_{r,K}(√(log n) · (ℓ/n)^{1/4} · n^{3r/4} · ℓ^{3r/4 - 1/2})`). -/
theorem odd_cross_term_spectral_bound {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    ∀ (K : ℝ), 0 ≤ K →
      ∀ (C_sig : ℝ), 0 < C_sig →
        ∀ (ε : ℝ), 0 < ε →
          ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) →
            ∀ v : Fin n → ℝ, (∀ i, |v i| ≤ K) →
              (gaussianTensorMeasure n r).real
                {G | C_sig * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
                    (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) <
                  matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} ≤ ε := by
  intro K hK C_sig hC_sig ε hε
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, (1 : ℝ) / (4 : ℝ) ^ M₀ ≤ ε := by
    obtain ⟨M₀, hM₀⟩ := exists_pow_lt_of_lt_one hε (show (1 / 4 : ℝ) < 1 by norm_num)
    exact ⟨M₀, by simpa [one_div, inv_pow] using hM₀.le⟩
  have hlog_bound : ∀ m : ℕ, (m : ℝ) ≤ 48 * (2 : ℝ) ^ ((m : ℝ) / 24) := by
    intro m
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h1 := Real.add_one_le_exp ((m : ℝ) / 24 * Real.log 2)
    have h2 : Real.exp ((m : ℝ) / 24 * Real.log 2) = (2 : ℝ) ^ ((m : ℝ) / 24) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2] at h1; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  -- Choose `N₀` large enough so that `B_cross ≤ (C_sig / 2) * n^{3r/4} * ℓ^{(3r-2)/4}`.
  let C₁ : ℝ := 2 * (K ^ r * (4 * Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) +
    8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ))))
  let N₀ : ℕ := max 16 (Nat.ceil ((2 * C₁ / C_sig + 1) ^ 24) + 1)
  refine ⟨N₀, fun n hn ℓ hℓ1 hℓ_le v hv ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  let q : ℕ := ℓ * (Nat.log 2 n + 1) + M₀ + 1
  have hq1 : 1 ≤ q := by omega
  let D₁ : ℕ := 2 * n ^ r * ℓ ^ (r - 1)
  let D₂ : ℕ := 2 * r * n ^ (r / 2) * ℓ ^ (r / 2)
  let B₀ : ℝ := K ^ r * (2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) +
    (8 * (q : ℝ) ^ 2) * (D₂ : ℝ))
  have hlog_n : (Nat.log 2 n : ℝ) ≤ 48 * (n : ℝ) ^ (1 / 24 : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h1 : (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / 24) ≤ (n : ℝ) ^ (1 / 24 : ℝ) := by
      have hpow' : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by simpa [Real.rpow_natCast] using hpow
      calc (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / 24)
          = ((2 : ℝ) ^ (Nat.log 2 n : ℝ)) ^ (1 / 24 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ ≤ (n : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_le_rpow (by positivity) hpow' (by norm_num)
    linarith [hlog_bound (Nat.log 2 n)]
  have hn_24_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 24 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hq_le : (q : ℝ) ≤ (50 + (M₀ : ℝ)) * (ℓ : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) := by
    have h1 : (q : ℝ) = (ℓ : ℝ) * ((Nat.log 2 n : ℝ) + 1) + (M₀ : ℝ) + 1 := by
      dsimp only [q]; push_cast; ring
    have h2 : (Nat.log 2 n : ℝ) + 1 ≤ 49 * (n : ℝ) ^ (1 / 24 : ℝ) := by linarith
    have h3 : (M₀ : ℝ) + 1 ≤ ((M₀ : ℝ) + 1) * (ℓ : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) := by
      have hprod : (1 : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) := by nlinarith
      nlinarith [show (0 : ℝ) ≤ (M₀ : ℝ) + 1 by positivity]
    nlinarith
  -- Show `2 * B₀ ≤ C_sig * n^{3r/4} * ℓ^{(3r-2)/4}`!
  have hB_le : 2 * B₀ ≤ C_sig * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
      (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
    have hr_eq : 2 * (r / 2) + 1 = r := by rcases hr with ⟨k, rfl⟩; omega
    have hhalf : ((r / 2 : ℕ) : ℝ) = ((r : ℝ) - 1) / 2 := by
      have : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hr_eq
      linarith
    have hD1D2 : (D₁ : ℝ) * (D₂ : ℝ) =
        4 * (r : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
          (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2) := by
      have h1 : (D₁ : ℝ) = 2 * (n : ℝ) ^ (r : ℝ) * (ℓ : ℝ) ^ ((r : ℝ) - 1) := by
        dsimp only [D₁]; push_cast
        rw [← Real.rpow_natCast (n : ℝ) r, ← Real.rpow_natCast (ℓ : ℝ) (r - 1),
          Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have h2 : (D₂ : ℝ) = 2 * (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) *
          (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2) := by
        dsimp only [D₂]; push_cast
        rw [← Real.rpow_natCast (n : ℝ) (r / 2), ← Real.rpow_natCast (ℓ : ℝ) (r / 2), hhalf]
      rw [h1, h2]
      have hn_add : (n : ℝ) ^ (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) =
          (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hℓ_add : (ℓ : ℝ) ^ ((r : ℝ) - 1) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2) =
          (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2) := by
        rw [← Real.rpow_add hℓ_pos]; congr 1; ring
      calc 2 * (n : ℝ) ^ (r : ℝ) * (ℓ : ℝ) ^ ((r : ℝ) - 1) *
            (2 * (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2))
          = 4 * (r : ℝ) * ((n : ℝ) ^ (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) *
              ((ℓ : ℝ) ^ ((r : ℝ) - 1) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2)) := by ring
        _ = 4 * (r : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2) := by rw [hn_add, hℓ_add]
    have hsqrt_le : Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) ≤
        Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
          (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
          (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
      have hprod_le : (D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ)) ≤
          (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
            ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
              (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 2 := by
        have hsq_rhs : ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
            (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 2 =
            (n : ℝ) ^ ((3 * (r : ℝ)) / 2 - 1 / 6) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hℓ_pos.le, ← Real.rpow_mul hn_pos.le,
            mul_right_comm, ← Real.rpow_add hn_pos]
          congr 1 <;> [congr 1; congr 1] <;> ring
        rw [hsq_rhs]
        have hlhs_eq : (D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ)) =
            2 * (q : ℝ) * ((D₁ : ℝ) * (D₂ : ℝ)) := by ring
        rw [hlhs_eq, hD1D2]
        have hq_mult : (q : ℝ) * ((n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2)) ≤
            (50 + (M₀ : ℝ)) * ((n : ℝ) ^ ((3 * (r : ℝ)) / 2 - 1 / 6) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2)) := by
          have h1 := mul_le_mul_of_nonneg_right hq_le
            (show 0 ≤ (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2) by
              positivity)
          refine h1.trans ?_
          have hℓ_comb : (ℓ : ℝ) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2) =
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) := by
            conv_lhs => enter [1]; rw [← Real.rpow_one (ℓ : ℝ)]
            rw [← Real.rpow_add hℓ_pos]; congr 1; ring
          have hℓ_split : (ℓ : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) =
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2) * (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hℓ_pos]; congr 1; ring
          have hℓ_half : (ℓ : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
            calc (ℓ : ℝ) ^ (1 / 2 : ℝ) ≤ ((n : ℝ) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow hℓ_pos.le hℓ_le (by norm_num)
              _ = (n : ℝ) ^ (1 / 12 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
          have hn_comb : (n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
              (n : ℝ) ^ (1 / 12 : ℝ) ≤ (n : ℝ) ^ ((3 * (r : ℝ)) / 2 - 1 / 6) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
            linarith
          calc (50 + (M₀ : ℝ)) * (ℓ : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) *
                ((n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2))
              = (50 + (M₀ : ℝ)) * ((n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2)) *
                ((ℓ : ℝ) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 3) / 2)) := by ring
            _ = (50 + (M₀ : ℝ)) * ((n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2)) *
                ((ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2) * (ℓ : ℝ) ^ (1 / 2 : ℝ)) := by
                rw [hℓ_comb, hℓ_split]
            _ ≤ (50 + (M₀ : ℝ)) * ((n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2)) *
                ((ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2) * (n : ℝ) ^ (1 / 12 : ℝ)) := by gcongr
            _ = (50 + (M₀ : ℝ)) * (((n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ ((3 * (r : ℝ) - 1) / 2) *
                (n : ℝ) ^ (1 / 12 : ℝ)) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2)) := by ring
            _ ≤ (50 + (M₀ : ℝ)) * ((n : ℝ) ^ ((3 * (r : ℝ)) / 2 - 1 / 6) *
                (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 2)) := by gcongr
        have hr_nn : (0 : ℝ) ≤ 8 * (r : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hq_mult hr_nn]
      calc Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ)))
          ≤ Real.sqrt ((8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
              ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
                (n : ℝ) ^ (-(1 / 12 : ℝ))) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) *
              ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
                (n : ℝ) ^ (-(1 / 12 : ℝ))) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ = _ := by ring
    have hq2D2_le : (8 * (q : ℝ) ^ 2) * (D₂ : ℝ) ≤
        (8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ))) *
          (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
          (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
      have hq2 : (q : ℝ) ^ 2 ≤
        (50 + (M₀ : ℝ)) ^ 2 * (ℓ : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) := by
        have h1 := pow_le_pow_left₀ (by positivity) hq_le 2
        have h2 : ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        rw [mul_pow, mul_pow, h2] at h1
        simpa [Real.rpow_two] using h1
      have hD2_eq : (D₂ : ℝ) = 2 * (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) *
          (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2) := by
        dsimp only [D₂]; push_cast
        rw [← Real.rpow_natCast (n : ℝ) (r / 2), ← Real.rpow_natCast (ℓ : ℝ) (r / 2), hhalf]
      rw [hD2_eq]
      have h1 := mul_le_mul_of_nonneg_right hq2
        (show 0 ≤ 8 * (2 * (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) -
          1) / 2)) by
          positivity)
      -- Directly bound `ℓ^2 * n^{1/12} * n^{(r-1)/2} * ℓ^{(r-1)/2}`!
      have hexp_comb : (ℓ : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
            ((n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2)) ≤
          (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
            (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
        have hℓ_le_n : (ℓ : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          calc (ℓ : ℝ) ^ (2 : ℝ) ≤ ((n : ℝ) ^ (1 / 6 : ℝ)) ^ (2 : ℝ) :=
                Real.rpow_le_rpow hℓ_pos.le hℓ_le (by norm_num)
            _ = (n : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
        have hℓ_mono : (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2) ≤ (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le hℓ_ge1 ?_
          have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
          linarith
        have hn_mono : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
            (n : ℝ) ^ (((r : ℝ) - 1) / 2) ≤
            (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
          have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
          linarith
        calc (ℓ : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
              ((n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2))
            ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
              ((n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) := by gcongr
          _ = ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by ring
          _ ≤ ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (n : ℝ) ^ (-(1 / 12 : ℝ))) *
              (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by gcongr
          _ = _ := by ring
      have hc_nn : (0 : ℝ) ≤ 8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ)) := by positivity
      calc (8 * (q : ℝ) ^ 2) * (2 * (r : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) *
            (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2))
          ≤ (8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ))) *
            ((ℓ : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) *
              ((n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2))) := by
            have := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 8 * (2 * (r : ℝ)) *
              ((n : ℝ) ^ (((r : ℝ) - 1) / 2) * (ℓ : ℝ) ^ (((r : ℝ) - 1) / 2)) by positivity)
            linarith
        _ ≤ (8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ))) *
            ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
              (n : ℝ) ^ (-(1 / 12 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_comb hc_nn
        _ = _ := by ring
    -- Combine: `2 * B₀ ≤ C₁ * n^{-(1/12)} * n^{3r/4} * ℓ^{(3r-2)/4} ≤ C_sig * ...`.
    have h2B : 2 * B₀ ≤ C₁ * (n : ℝ) ^ (-(1 / 12 : ℝ)) *
        ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) := by
      have hsum : 2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) +
          (8 * (q : ℝ) ^ 2) * (D₂ : ℝ) ≤
          (4 * Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) +
            8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ))) *
          ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
            (n : ℝ) ^ (-(1 / 12 : ℝ))) := by
        have hsqrt_nn : 0 ≤ Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) := Real.sqrt_nonneg _
        have h24 : 2 * Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) ≤
            4 * Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) := by linarith
        have hprod_nn : 0 ≤ (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
            (n : ℝ) ^ (-(1 / 12 : ℝ)) := by positivity
        have hstep1 : 2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) +
            (8 * (q : ℝ) ^ 2) * (D₂ : ℝ) ≤
            (2 * Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) +
              8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ))) *
            ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
              (n : ℝ) ^ (-(1 / 12 : ℝ))) := by linarith
        exact hstep1.trans (mul_le_mul_of_nonneg_right (by linarith) hprod_nn)
      calc 2 * B₀
          = (2 * K ^ r) * (2 * Real.sqrt ((D₁ : ℝ) * ((2 * q : ℝ) * (D₂ : ℝ))) +
              (8 * (q : ℝ) ^ 2) * (D₂ : ℝ)) := by dsimp only [B₀]; ring
        _ ≤ (2 * K ^ r) * ((4 * Real.sqrt (8 * (r : ℝ) * (50 + (M₀ : ℝ))) +
              8 * (50 + (M₀ : ℝ)) ^ 2 * (2 * (r : ℝ))) *
            ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) *
              (n : ℝ) ^ (-(1 / 12 : ℝ)))) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = C₁ * (n : ℝ) ^ (-(1 / 12 : ℝ)) *
              ((n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4)) := by
            dsimp only [C₁]; ring
    have hC1_le : C₁ * (n : ℝ) ^ (-(1 / 12 : ℝ)) ≤ C_sig := by
      have hbase : 2 * C₁ / C_sig ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
        have hN : (2 * C₁ / C_sig + 1) ^ 24 ≤ (n : ℝ) := by
          have h1 : (2 * C₁ / C_sig + 1) ^ 24 ≤ (Nat.ceil ((2 * C₁ / C_sig + 1) ^ 24) : ℝ) :=
            Nat.le_ceil _
          have h2 : (Nat.ceil ((2 * C₁ / C_sig + 1) ^ 24) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
          exact h1.trans h2
        have hpos_b : 0 ≤ 2 * C₁ / C_sig := by positivity
        have h24_12 : 2 * C₁ / C_sig ≤ (n : ℝ) ^ (1 / 24 : ℝ) := by
          calc 2 * C₁ / C_sig ≤ 2 * C₁ / C_sig + 1 := by linarith
            _ = ((2 * C₁ / C_sig + 1) ^ 24) ^ (1 / 24 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ (n : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_le_rpow (by positivity) hN (by norm_num)
        exact h24_12.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num))
      have hinv : (n : ℝ) ^ (-(1 / 12 : ℝ)) = ((n : ℝ) ^ (1 / 12 : ℝ))⁻¹ :=
        Real.rpow_neg hn_pos.le (1 / 12 : ℝ)
      rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ hC_sig).mp hbase
      have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
      linarith
    have hprod_nn : 0 ≤ (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hC1_le hprod_nn]
  -- Apply Markov + `odd_cross_term_trace_moment_bound`!
  have hB₀_pos : 0 < B₀ ∨ B₀ = 0 := by
    rcases eq_or_lt_of_le hK with rfl | hKpos
    · right
      have hr0 : r ≠ 0 := by omega
      simp [B₀, zero_pow hr0]
    · left; dsimp only [B₀]; positivity
  rcases hB₀_pos with hB₀_pos | hB₀_zero
  · have h2q : 2 * q ≠ 0 := by omega
    have hint : Integrable (fun G : SymTensor n r ↦ (kikuchiCrossOdd n r ℓ v G ^ (2 * q)).trace)
        (gaussianTensorMeasure n r) := by
      simp_rw [Matrix.trace_pow_eq_sum_prod _ h2q]
      refine MeasureTheory.integrable_finsetSum _ fun w _ ↦ ?_
      by_cases hall : ∀ t : Fin (2 * q), ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2
      · have h1 : ∀ (t : Fin (2 * q)) (G : SymTensor n r),
            kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t)) =
            ∑ x : {cfg // cfg ∈ kikuchiOddStepSet (r := r) (w t) (w (finRotate (2 * q) t))} × Bool,
              let eP : SubsetIdx n r :=
                if x.2 then ⟨kikuchiOddEdge₁ x.1.1, card_kikuchiOddEdge₁ hr (hall t) x.1.2⟩
                else ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) x.1.1,
                  card_kikuchiOddEdge₂ hr (hall t) x.1.2⟩
              let eG : SubsetIdx n r :=
                if x.2 then ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) x.1.1,
                  card_kikuchiOddEdge₂ hr (hall t) x.1.2⟩
                else ⟨kikuchiOddEdge₁ x.1.1, card_kikuchiOddEdge₁ hr (hall t) x.1.2⟩
              plantedTensor v eP * G eG := by
          intro t G
          rw [kikuchiCrossOdd_apply, dite_eq_left ⟨hr, hall t⟩, Fintype.sum_prod_type]
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          refine Finset.sum_congr (by ext x; simp) fun x _ ↦ by ring
        have h2 : (fun G : SymTensor n r ↦
            ∏ t : Fin (2 * q), kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t))) =
            fun G ↦ ∑ s : ∀ t : Fin (2 * q),
              {cfg // cfg ∈ kikuchiOddStepSet (r := r) (w t) (w (finRotate (2 * q) t))} × Bool,
              (∏ t : Fin (2 * q),
                plantedTensor v
                  (if (s t).2 then
                    ⟨kikuchiOddEdge₁ (s t).1.1, card_kikuchiOddEdge₁ hr (hall t) (s t).1.2⟩
                  else ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) (s t).1.1,
                    card_kikuchiOddEdge₂ hr (hall t) (s t).1.2⟩)) *
              (∏ t : Fin (2 * q),
                G (if (s t).2 then
                    ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) (s t).1.1,
                      card_kikuchiOddEdge₂ hr (hall t) (s t).1.2⟩
                  else ⟨kikuchiOddEdge₁ (s t).1.1,
                    card_kikuchiOddEdge₁ hr (hall t) (s t).1.2⟩)) := by
          ext G; simp_rw [h1, Fintype.prod_sum, Finset.prod_mul_distrib]
        rw [h2]
        exact MeasureTheory.integrable_finsetSum _ fun s _ ↦ by
          rw [gaussianTensorMeasure_eq_pi]
          exact (integrable_prod_pi (fun _ m _ ↦ integrable_pow_gaussianReal_std m) _).const_mul _
      · push Not at hall
        rcases hall with ⟨t₀, ht₀⟩
        have hzero : (fun G : SymTensor n r ↦
            ∏ t : Fin (2 * q), kikuchiCrossOdd n r ℓ v G (w t) (w (finRotate (2 * q) t))) =
            fun _ ↦ 0 := by
          ext G
          exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by
            rw [kikuchiCrossOdd_apply, dite_eq_right (fun hc ↦ ht₀ hc.2)])
        rw [hzero]; exact integrable_zero _ _ _
    have htrace := odd_cross_term_trace_moment_bound hr hr3 hℓ1 hn1 hq1 hK hv
    have hmarkov := measureReal_spectralNorm_ge_le_of_trace_bound
      (kikuchiCrossOdd_isHermitian n r ℓ v) hq1 hint (show 0 < 2 * B₀ by positivity)
    have htail : (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) ≤ ε := by
      have hch : (n.choose ℓ : ℝ) ≤ (n : ℝ) ^ ℓ := by exact_mod_cast Nat.choose_le_pow n ℓ
      have hpow2 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
      have hpow_ℓ : (n : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := by
        rw [mul_comm ℓ, pow_mul]; exact pow_le_pow_left₀ hn_pos.le hpow2 ℓ
      have hden : (2 : ℝ) ^ (2 * q) =
          (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) *
            (4 : ℝ) ^ (M₀ + 1) := by
        have h4 : (4 : ℝ) ^ (M₀ + 1) = (2 : ℝ) ^ (2 * (M₀ + 1)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        rw [h4, ← pow_add, ← pow_add]; congr 1; dsimp only [q]; omega
      calc (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q)
          ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) / (2 : ℝ) ^ (2 * q) := by
            gcongr; exact hch.trans hpow_ℓ
        _ = 1 / ((2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (M₀ + 1)) := by
            rw [hden]
            have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := by positivity
            field_simp [hpos1.ne']
        _ ≤ 1 / (4 : ℝ) ^ M₀ := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := one_le_pow₀ (by norm_num)
            have h2 : (4 : ℝ) ^ M₀ ≤ (4 : ℝ) ^ (M₀ + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h3 : (4 : ℝ) ^ M₀ ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (M₀ + 1) :=
              calc (4 : ℝ) ^ M₀ = 1 * (4 : ℝ) ^ M₀ := (one_mul _).symm
                _ ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (M₀ + 1) :=
                    mul_le_mul h1 h2 (by positivity) (by positivity)
            exact one_div_le_one_div_of_le (by positivity) h3
        _ ≤ ε := hM₀
    calc (gaussianTensorMeasure n r).real
          {G | C_sig * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) * (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) <
            matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)}
        ≤ (gaussianTensorMeasure n r).real
            {G | 2 * B₀ ≤ matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} :=
          measureReal_mono (fun G hG ↦ hB_le.trans (le_of_lt hG))
      _ ≤ (∫ G, (kikuchiCrossOdd n r ℓ v G ^ (2 * q)).trace ∂(gaussianTensorMeasure n r)) /
            (2 * B₀) ^ (2 * q) := hmarkov
      _ ≤ ((n.choose ℓ : ℝ) * B₀ ^ (2 * q)) / (2 * B₀) ^ (2 * q) := by gcongr
      _ = (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) := by
          rw [show (2 * B₀) ^ (2 * q) = (2 : ℝ) ^ (2 * q) * B₀ ^ (2 * q) from mul_pow _ _ _,
            mul_div_mul_right _ _ (by positivity)]
      _ ≤ ε := htail
  · -- `K = 0` ⇒ `v = 0` ⇒ `kikuchiCrossOdd = 0`.
    have hv0 : ∀ i, v i = 0 := fun i ↦ by
      have h1 := hv i
      have hK0 : K = 0 := by
        by_contra hne
        have hpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hne)
        have : 0 < B₀ := by dsimp only [B₀]; positivity
        linarith
      rw [hK0] at h1
      exact abs_nonpos_iff.mp h1
    have hzero : ∀ G, kikuchiCrossOdd n r ℓ v G = 0 := by
      intro G; ext I J
      simp only [kikuchiCrossOdd_apply, Matrix.zero_apply]
      split_ifs with h
      · refine Finset.sum_eq_zero fun cfg _ ↦ ?_
        have hp1 : plantedTensor v ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ h.1 h.2 cfg.2⟩ =
            0 := by
          rw [plantedTensor_apply]
          exact Finset.prod_eq_zero (Finset.mem_insert_self _ _) (hv0 _)
        have hp2 : plantedTensor v ⟨kikuchiOddEdge₂ I J cfg.1,
            card_kikuchiOddEdge₂ h.1 h.2 cfg.2⟩ = 0 := by
          rw [plantedTensor_apply]
          exact Finset.prod_eq_zero (Finset.mem_insert_self _ _) (hv0 _)
        rw [hp1, hp2]; ring
      · rfl
    have hemp : {G : SymTensor n r | C_sig * (n : ℝ) ^ ((3 * (r : ℝ)) / 4) *
        (ℓ : ℝ) ^ ((3 * (r : ℝ) - 2) / 4) <
        matrixSpectralNorm (kikuchiCrossOdd n r ℓ v G)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        hzero G, matrixSpectralNorm_zero]
      positivity
    rw [hemp, measureReal_empty]
    exact hε.le

end OddCrossTermBound

end Papers.arxiv_2510_03061
