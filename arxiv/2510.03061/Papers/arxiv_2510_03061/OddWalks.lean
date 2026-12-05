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

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Odd-`r` Kikuchi Trace-Walk Geometry and Structural Combinatorics

This module establishes the step geometry, slot-status classification, vertex first/last
appearance accounting, meta-appearance bounds, and ideal `(L, L)` edge-recovery uniqueness for
closed even-multiplicity trace-walks of the odd-`r` Kikuchi matrix (`Section 3`,
`assignmentscheme.tex:8-515`).

## Main results

* `kikuchiOddEdge_inter_eq_singleton`, `kikuchiOddEdge_ne`, `kikuchiOddEdge_symmDiff_eq`:
  for any odd-`r` (`r ≥ 3`) step configuration `(w, S₁, T₁) ∈ kikuchiOddStepSet I J`, the two
  hyperedges intersect solely in `{w}`, are distinct, and satisfy `e₁ ∆ e₂ = I ∆ J`.
* `kikuchiOddStep_determined_by_edges`: `I`, `e₁`, and `e₂` uniquely determine both `J` and the
  step configuration `(w, S₁, T₁)`.
* `oddTraceWalk_card_first_eq_card_last`: equal counts of `.first` and `.last` edge slots.
* `odd_meta_appearance`: active vertex appearance constraints across all nine step-status pairs
  (`Claim 3.14`, `assignmentscheme.tex:507`).
* `odd_full_last_unique_edges`: at an `(L, L)` step where all `r = 2h + 1` outgoing/intermediate
  vertices make their final appearance, specifying `v_A ∈ S_t` and `w_t`'s index in `e_A`
  uniquely determines both `e_A` and `e_B` (`Proposition 3.10`, `assignmentscheme.tex:455-462`).
* `sum_firstVertexOdd_eq_sum_lastVertexOdd`: total first-appearance vertices equal total
  last-appearance vertices across `P`.
-/

public section

namespace Papers.arxiv_2510_03061

open scoped symmDiff

section OddStepGeometry

/-- For an odd-`r` step configuration `cfg ∈ kikuchiOddStepSet I J`, the intersection of the two
hyperedges `e₁` and `e₂` is the singleton `{cfg.1}`. -/
theorem kikuchiOddEdge_inter_eq_singleton {n r ℓ : ℕ} {I J : SubsetIdx n ℓ}
    {cfg : Fin n × Finset (Fin n) × Finset (Fin n)}
    (hcfg : cfg ∈ kikuchiOddStepSet (r := r) I J) :
    kikuchiOddEdge₁ cfg ∩ kikuchiOddEdge₂ I J cfg = {cfg.1} := by
  rcases cfg with ⟨w, S₁, T₁⟩
  simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg
  rcases hcfg with ⟨hw, ⟨hS₁sub, _⟩, ⟨hT₁sub, _⟩⟩
  ext x
  simp only [kikuchiOddEdge₁_eq_insert, kikuchiOddEdge₂_eq_insert, Finset.mem_inter,
    Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact h1
    · exact h1
    · exact h2
    · exfalso
      rcases h1 with hxS₁ | hxT₁
      · rcases h2 with ⟨_, h⟩ | ⟨hxJ, _⟩
        · exact h hxS₁
        · exact hxJ.2 (Finset.mem_sdiff.mp (hS₁sub hxS₁)).1
      · rcases h2 with ⟨hxI, _⟩ | ⟨_, h⟩
        · exact hxI.2 (Finset.mem_sdiff.mp (hT₁sub hxT₁)).1
        · exact h hxT₁
  · rintro rfl
    exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- The two hyperedges of any odd-`r` (`r ≥ 3`) step configuration are distinct. -/
theorem kikuchiOddEdge_ne {n r ℓ : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {I J : SubsetIdx n ℓ}
    (hIJ : (I.1 ∆ J.1).card = 2 * r - 2) {cfg : Fin n × Finset (Fin n) × Finset (Fin n)}
    (hcfg : cfg ∈ kikuchiOddStepSet (r := r) I J) :
    kikuchiOddEdge₁ cfg ≠ kikuchiOddEdge₂ I J cfg := by
  intro heq
  have hinter := kikuchiOddEdge_inter_eq_singleton hcfg
  rw [heq, Finset.inter_self] at hinter
  have hc1 := card_kikuchiOddEdge₂ hr hIJ hcfg
  rw [hinter, Finset.card_singleton] at hc1
  omega

/-- The symmetric difference of the two hyperedges of an odd-`r` step configuration equals
`I ∆ J`. -/
theorem kikuchiOddEdge_symmDiff_eq {n r ℓ : ℕ} {I J : SubsetIdx n ℓ}
    {cfg : Fin n × Finset (Fin n) × Finset (Fin n)}
    (hcfg : cfg ∈ kikuchiOddStepSet (r := r) I J) :
    kikuchiOddEdge₁ cfg ∆ kikuchiOddEdge₂ I J cfg = I.1 ∆ J.1 := by
  rcases cfg with ⟨w, S₁, T₁⟩
  simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg
  rcases hcfg with ⟨hw, ⟨hS₁sub, _⟩, ⟨hT₁sub, _⟩⟩
  ext x
  simp only [kikuchiOddEdge₁_eq_insert, kikuchiOddEdge₂_eq_insert, Finset.mem_symmDiff,
    Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨rfl | (hxS₁ | hxT₁), hnot⟩ | ⟨rfl | (⟨hxI, _⟩ | ⟨hxJ, _⟩), hnot⟩)
    · exact (hnot (Or.inl rfl)).elim
    · exact Or.inl (Finset.mem_sdiff.mp (hS₁sub hxS₁))
    · exact Or.inr (Finset.mem_sdiff.mp (hT₁sub hxT₁))
    · exact (hnot (Or.inl rfl)).elim
    · exact Or.inl hxI
    · exact Or.inr hxJ
  · rintro (hxIJ | hxJI)
    · by_cases hxS₁ : x ∈ S₁
      · left
        refine ⟨Or.inr (Or.inl hxS₁), ?_⟩
        rintro (rfl | (⟨_, h⟩ | ⟨hxJ, _⟩))
        · exact hw (Or.inl hxIJ.1)
        · exact h hxS₁
        · exact hxJ.2 hxIJ.1
      · right
        refine ⟨Or.inr (Or.inl ⟨hxIJ, hxS₁⟩), ?_⟩
        rintro (rfl | (hxS₁' | hxT₁'))
        · exact hw (Or.inl hxIJ.1)
        · exact hxS₁ hxS₁'
        · exact hxIJ.2 (Finset.mem_sdiff.mp (hT₁sub hxT₁')).1
    · by_cases hxT₁ : x ∈ T₁
      · left
        refine ⟨Or.inr (Or.inr hxT₁), ?_⟩
        rintro (rfl | (⟨hxI, _⟩ | ⟨_, h⟩))
        · exact hw (Or.inr hxJI.1)
        · exact hxI.2 hxJI.1
        · exact h hxT₁
      · right
        refine ⟨Or.inr (Or.inr ⟨hxJI, hxT₁⟩), ?_⟩
        rintro (rfl | (hxS₁' | hxT₁'))
        · exact hw (Or.inr hxJI.1)
        · exact hxJI.2 (Finset.mem_sdiff.mp (hS₁sub hxS₁')).1
        · exact hxT₁ hxT₁'

/-- Knowing the starting boundary `I` and the two hyperedges `e₁, e₂` of an odd-`r` step
configuration uniquely determines both the next boundary `J` and the configuration `cfg`. -/
theorem kikuchiOddStep_determined_by_edges {n r ℓ : ℕ} {I J₁ J₂ : SubsetIdx n ℓ}
    {cfg₁ cfg₂ : Fin n × Finset (Fin n) × Finset (Fin n)}
    (hcfg₁ : cfg₁ ∈ kikuchiOddStepSet (r := r) I J₁)
    (hcfg₂ : cfg₂ ∈ kikuchiOddStepSet (r := r) I J₂)
    (he₁ : kikuchiOddEdge₁ cfg₁ = kikuchiOddEdge₁ cfg₂)
    (he₂ : kikuchiOddEdge₂ I J₁ cfg₁ = kikuchiOddEdge₂ I J₂ cfg₂) :
    J₁ = J₂ ∧ cfg₁ = cfg₂ := by
  have hJ : J₁ = J₂ := by
    apply Subtype.ext
    have h1 : J₁.1 = I.1 ∆ (kikuchiOddEdge₁ cfg₁ ∆ kikuchiOddEdge₂ I J₁ cfg₁) := by
      rw [kikuchiOddEdge_symmDiff_eq hcfg₁, symmDiff_symmDiff_cancel_left]
    have h2 : J₂.1 = I.1 ∆ (kikuchiOddEdge₁ cfg₂ ∆ kikuchiOddEdge₂ I J₂ cfg₂) := by
      rw [kikuchiOddEdge_symmDiff_eq hcfg₂, symmDiff_symmDiff_cancel_left]
    rw [h1, h2, he₁, he₂]
  subst hJ
  refine ⟨rfl, ?_⟩
  have hw : cfg₁.1 = cfg₂.1 := by
    have h1 := kikuchiOddEdge_inter_eq_singleton hcfg₁
    have h2 := kikuchiOddEdge_inter_eq_singleton hcfg₂
    rw [he₁, he₂] at h1
    exact Finset.singleton_injective (h1.symm.trans h2)
  rcases cfg₁ with ⟨w₁, S₁, T₁⟩
  rcases cfg₂ with ⟨w₂, S₂, T₂⟩
  dsimp only at hw
  subst hw
  simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg₁ hcfg₂
  have hS : S₁ = S₂ := by
    have h1 : kikuchiOddEdge₁ (w₁, S₁, T₁) ∩ I.1 = S₁ := by
      ext x
      simp only [kikuchiOddEdge₁_eq_insert, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | (hxS | hxT), hxI⟩
        · exact (hcfg₁.1 (Or.inl hxI)).elim
        · exact hxS
        · exact ((Finset.mem_sdiff.mp (hcfg₁.2.2.1 hxT)).2 hxI).elim
      · intro hxS
        exact ⟨Or.inr (Or.inl hxS), (Finset.mem_sdiff.mp (hcfg₁.2.1.1 hxS)).1⟩
    have h2 : kikuchiOddEdge₁ (w₁, S₂, T₂) ∩ I.1 = S₂ := by
      ext x
      simp only [kikuchiOddEdge₁_eq_insert, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | (hxS | hxT), hxI⟩
        · exact (hcfg₂.1 (Or.inl hxI)).elim
        · exact hxS
        · exact ((Finset.mem_sdiff.mp (hcfg₂.2.2.1 hxT)).2 hxI).elim
      · intro hxS
        exact ⟨Or.inr (Or.inl hxS), (Finset.mem_sdiff.mp (hcfg₂.2.1.1 hxS)).1⟩
    rw [← h1, ← h2, he₁]
  have hT : T₁ = T₂ := by
    have h1 : (kikuchiOddEdge₁ (w₁, S₁, T₁)).erase w₁ \ I.1 = T₁ := by
      ext x
      simp only [kikuchiOddEdge₁_eq_insert, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_union]
      constructor
      · rintro ⟨⟨hne, rfl | (hxS | hxT)⟩, hxI⟩
        · exact (hne rfl).elim
        · exact (hxI (Finset.mem_sdiff.mp (hcfg₁.2.1.1 hxS)).1).elim
        · exact hxT
      · intro hxT
        have hxJI := Finset.mem_sdiff.mp (hcfg₁.2.2.1 hxT)
        exact ⟨⟨fun h ↦ hcfg₁.1 (Or.inr (h ▸ hxJI.1)), Or.inr (Or.inr hxT)⟩, hxJI.2⟩
    have h2 : (kikuchiOddEdge₁ (w₁, S₂, T₂)).erase w₁ \ I.1 = T₂ := by
      ext x
      simp only [kikuchiOddEdge₁_eq_insert, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_union]
      constructor
      · rintro ⟨⟨hne, rfl | (hxS | hxT)⟩, hxI⟩
        · exact (hne rfl).elim
        · exact (hxI (Finset.mem_sdiff.mp (hcfg₂.2.1.1 hxS)).1).elim
        · exact hxT
      · intro hxT
        have hxJI := Finset.mem_sdiff.mp (hcfg₂.2.2.1 hxT)
        exact ⟨⟨fun h ↦ hcfg₂.1 (Or.inr (h ▸ hxJI.1)), Or.inr (Or.inr hxT)⟩, hxJI.2⟩
    rw [← h1, ← h2, he₁]
  rw [hS, hT]

end OddStepGeometry

section OddWalkStructure

/-- Canonical linear-order bijection `Fin (2 * q) × Bool ≃ Fin (4 * q)` ordering edge slots as
`(0, false), (0, true), (1, false), (1, true), ...`. -/
@[expose] def oddSlotIdx {q : ℕ} (p : Fin (2 * q) × Bool) : Fin (4 * q) :=
  ⟨2 * p.1.val + if p.2 then 1 else 0, by
    have := p.1.isLt
    split_ifs <;> omega⟩

/-- Value formula for `oddSlotIdx`. -/
theorem oddSlotIdx_val {q : ℕ} (p : Fin (2 * q) × Bool) :
    (oddSlotIdx p).val = 2 * p.1.val + if p.2 then 1 else 0 := rfl

/-- Inverse of `oddSlotIdx`. -/
@[expose] def oddSlotIdxInv {q : ℕ} (i : Fin (4 * q)) : Fin (2 * q) × Bool :=
  (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))

/-- Equivalence between `Fin (2 * q) × Bool` and `Fin (4 * q)`. -/
@[expose] def oddSlotEquiv (q : ℕ) : Fin (2 * q) × Bool ≃ Fin (4 * q) where
  toFun := oddSlotIdx
  invFun := oddSlotIdxInv
  left_inv := by
    rintro ⟨t, b⟩
    apply Prod.ext
    · apply Fin.ext
      dsimp only [oddSlotIdx, oddSlotIdxInv]
      cases b
      · simp
      · simp; omega
    · dsimp only [oddSlotIdx, oddSlotIdxInv]
      cases b <;> simp
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only [oddSlotIdx, oddSlotIdxInv]
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h] <;> omega

/-- Edge-slot appearance status in an odd-`r` trace-walk `P`. -/
@[expose] def oddSlotStatus {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) (p : Fin (2 * q) × Bool) :
    EdgeAppearance :=
  if ∀ p' : Fin (2 * q) × Bool, oddSlotIdx p' < oddSlotIdx p → P.edge p' ≠ P.edge p then .first
  else if ∀ p' : Fin (2 * q) × Bool, oddSlotIdx p < oddSlotIdx p' → P.edge p' ≠ P.edge p then
    .last
  else .middle

/-- Characterization of `.first` status for `oddSlotStatus`. -/
theorem oddSlotStatus_eq_first_iff {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (p : Fin (2 * q) × Bool) :
    oddSlotStatus P p = .first ↔
      ∀ p' : Fin (2 * q) × Bool, oddSlotIdx p' < oddSlotIdx p → P.edge p' ≠ P.edge p := by
  dsimp only [oddSlotStatus]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ (h1 h).elim⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ (h1 h).elim⟩

/-- Characterization of `.last` status for `oddSlotStatus`. -/
theorem oddSlotStatus_eq_last_iff {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (p : Fin (2 * q) × Bool) :
    oddSlotStatus P p = .last ↔
      (∃ p' : Fin (2 * q) × Bool, oddSlotIdx p' < oddSlotIdx p ∧ P.edge p' = P.edge p) ∧
      ∀ p' : Fin (2 * q) × Bool, oddSlotIdx p < oddSlotIdx p' → P.edge p' ≠ P.edge p := by
  dsimp only [oddSlotStatus]
  split_ifs with h1 h2
  · constructor
    · rintro ⟨⟩
    · rintro ⟨⟨p', hp', he'⟩, _⟩; exact (h1 p' hp' he').elim
  · push Not at h1
    exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
  · constructor
    · rintro ⟨⟩
    · rintro ⟨_, h⟩; exact (h2 h).elim

/-- Characterization of `.middle` status for `oddSlotStatus`. -/
theorem oddSlotStatus_eq_middle_iff {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (p : Fin (2 * q) × Bool) :
    oddSlotStatus P p = .middle ↔
      (∃ p' : Fin (2 * q) × Bool, oddSlotIdx p' < oddSlotIdx p ∧ P.edge p' = P.edge p) ∧
      (∃ p' : Fin (2 * q) × Bool, oddSlotIdx p < oddSlotIdx p' ∧ P.edge p' = P.edge p) := by
  dsimp only [oddSlotStatus]
  split_ifs with h1 h2
  · constructor
    · rintro ⟨⟩
    · rintro ⟨⟨p', hp', he'⟩, _⟩; exact (h1 p' hp' he').elim
  · constructor
    · rintro ⟨⟩
    · rintro ⟨_, ⟨p', hp', he'⟩⟩; exact (h2 p' hp' he').elim
  · push Not at h1 h2
    exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩

/-- Every hyperedge appearing in an odd-`r` trace-walk has multiplicity at least `2`. -/
theorem oddTraceWalk_two_le_edgeMul {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (p : Fin (2 * q) × Bool) : 2 ≤ P.edgeMul (P.edge p) := by
  have heven := P.even_edgeMul (P.edge p)
  have hpos : 0 < P.edgeMul (P.edge p) := by
    rw [OddTraceWalk.edgeMul_eq_card_filter]
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rcases heven with ⟨k, hk⟩
  omega

/-- The two slots of the same step `t` in an odd-`r` (`r ≥ 3`) trace-walk always carry distinct
hyperedges. -/
theorem oddTraceWalk_edge_false_ne_true {n r ℓ q : ℕ} (hr3 : 3 ≤ r)
    (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    P.edge (t, false) ≠ P.edge (t, true) := by
  intro heq
  have hval := congrArg Subtype.val heq
  rw [OddTraceWalk.edge_val_false, OddTraceWalk.edge_val_true] at hval
  exact kikuchiOddEdge_ne (P.step_card t).1 hr3 (P.step_card t).2 (P.stepCfg_mem t) hval

/-- In an odd-`r` trace-walk, the total number of `.first` edge slots equals the total number of
`.last` edge slots. -/
theorem oddTraceWalk_card_first_eq_card_last {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) :
    (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ oddSlotStatus P p = .first).card =
      (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ oddSlotStatus P p = .last).card := by
  let Eused : Finset (SubsetIdx n r) := Finset.univ.image P.edge
  have hF : (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ oddSlotStatus P p = .first).card =
      Eused.card := by
    refine Finset.card_bij (fun p _ ↦ P.edge p)
      (fun p _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
    · have hp₁' : oddSlotStatus P p₁ = .first := (Finset.mem_filter.mp hp₁).2
      have hp₂' : oddSlotStatus P p₂ = .first := (Finset.mem_filter.mp hp₂).2
      simp only [oddSlotStatus] at hp₁' hp₂'
      have h1 : ∀ p', oddSlotIdx p' < oddSlotIdx p₁ → P.edge p' ≠ P.edge p₁ := by
        by_contra hc; split_ifs at hp₁'
      have h2 : ∀ p', oddSlotIdx p' < oddSlotIdx p₂ → P.edge p' ≠ P.edge p₂ := by
        by_contra hc; split_ifs at hp₂'
      rcases lt_trichotomy (oddSlotIdx p₁) (oddSlotIdx p₂) with hlt | heq' | hgt
      · exact (h2 p₁ hlt heq).elim
      · exact (oddSlotEquiv q).injective heq'
      · exact (h1 p₂ hgt heq.symm).elim
    · rcases Finset.mem_image.mp he with ⟨p₀, _, rfl⟩
      let F := (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ P.edge p = P.edge p₀).image
        oddSlotIdx
      have hne : F.Nonempty :=
        ⟨oddSlotIdx p₀, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
      let iMin := F.min' hne
      let pMin := (oddSlotEquiv q).symm iMin
      have hiMin : oddSlotIdx pMin = iMin := (oddSlotEquiv q).apply_symm_apply iMin
      have hpMin_mem : pMin ∈ Finset.univ.filter fun p : Fin (2 * q) × Bool ↦
          P.edge p = P.edge p₀ := by
        rcases Finset.mem_image.mp (Finset.min'_mem F hne) with ⟨p, hp, hpi⟩
        have hpeq : p = pMin := (oddSlotEquiv q).injective (hpi.trans hiMin.symm)
        rwa [← hpeq]
      have heq : P.edge pMin = P.edge p₀ := (Finset.mem_filter.mp hpMin_mem).2
      refine ⟨pMin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
      simp only [oddSlotStatus]
      rw [ite_eq_left]
      intro p' hp' he'
      have hmemF : oddSlotIdx p' ∈ F :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans heq⟩)
      rw [hiMin] at hp'
      exact not_lt_of_ge (Finset.min'_le F _ hmemF) hp'
  have hL : (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ oddSlotStatus P p = .last).card =
      Eused.card := by
    refine Finset.card_bij (fun p _ ↦ P.edge p)
      (fun p _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
    · have hp₁' : oddSlotStatus P p₁ = .last := (Finset.mem_filter.mp hp₁).2
      have hp₂' : oddSlotStatus P p₂ = .last := (Finset.mem_filter.mp hp₂).2
      simp only [oddSlotStatus] at hp₁' hp₂'
      have h1 : ∀ p', oddSlotIdx p₁ < oddSlotIdx p' → P.edge p' ≠ P.edge p₁ := by
        by_contra hc; split_ifs at hp₁'
      have h2 : ∀ p', oddSlotIdx p₂ < oddSlotIdx p' → P.edge p' ≠ P.edge p₂ := by
        by_contra hc; split_ifs at hp₂'
      rcases lt_trichotomy (oddSlotIdx p₁) (oddSlotIdx p₂) with hlt | heq' | hgt
      · exact (h1 p₂ hlt heq.symm).elim
      · exact (oddSlotEquiv q).injective heq'
      · exact (h2 p₁ hgt heq).elim
    · rcases Finset.mem_image.mp he with ⟨p₀, _, rfl⟩
      let S := Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ P.edge p = P.edge p₀
      let F := S.image oddSlotIdx
      have hne : F.Nonempty :=
        ⟨oddSlotIdx p₀, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
      let iMax := F.max' hne
      let pMax := (oddSlotEquiv q).symm iMax
      have hiMax : oddSlotIdx pMax = iMax := (oddSlotEquiv q).apply_symm_apply iMax
      have hpMax_mem : pMax ∈ S := by
        rcases Finset.mem_image.mp (Finset.max'_mem F hne) with ⟨p, hp, hpi⟩
        have hpeq : p = pMax := (oddSlotEquiv q).injective (hpi.trans hiMax.symm)
        rwa [← hpeq]
      have heq : P.edge pMax = P.edge p₀ := (Finset.mem_filter.mp hpMax_mem).2
      have hcard2 := oddTraceWalk_two_le_edgeMul P p₀
      refine ⟨pMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
      have hnotF : ¬ ∀ p', oddSlotIdx p' < oddSlotIdx pMax → P.edge p' ≠ P.edge pMax := by
        intro hall
        have hsub : S ⊆ {pMax} := by
          intro s hs
          rw [Finset.mem_singleton]
          have hsF : oddSlotIdx s ∈ F := Finset.mem_image_of_mem _ hs
          rcases lt_or_eq_of_le (Finset.le_max' F _ hsF) with hlt | heq'
          · exact (hall s (hiMax.symm ▸ hlt) ((Finset.mem_filter.mp hs).2.trans heq.symm)).elim
          · exact (oddSlotEquiv q).injective (heq'.trans hiMax.symm)
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        change P.edgeMul (P.edge p₀) ≤ 1 at this
        omega
      simp only [oddSlotStatus]
      rw [ite_eq_right hnotF, ite_eq_left]
      intro p' hp' he'
      have hmemF : oddSlotIdx p' ∈ F :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans heq⟩)
      rw [hiMax] at hp'
      exact not_lt_of_ge (Finset.le_max' F _ hmemF) hp'
  rw [hF, hL]

/-- All vertices appearing at step `t` of an odd-`r` trace-walk `P`:
`S_t ∪ S_{t+1} ∪ {w_t}`. -/
@[expose] def oddStepVerts {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    Finset (Fin n) :=
  insert (P.stepCfg t).1 ((P.boundary t).1 ∪ (P.boundary (finRotate (2 * q) t)).1)

/-- Membership characterization for `oddStepVerts`. -/
theorem mem_oddStepVerts {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q)) (v : Fin n) :
    v ∈ oddStepVerts P t ↔
      v = (P.stepCfg t).1 ∨ v ∈ (P.boundary t).1 ∨ v ∈ (P.boundary (finRotate (2 * q) t)).1 := by
  simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union]

/-- Both hyperedges at step `t` of an odd-`r` trace-walk are subsets of `oddStepVerts P t`. -/
theorem oddTraceWalk_edge_subset_stepVerts {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (t : Fin (2 * q)) (b : Bool) :
    (P.edge (t, b)).1 ⊆ oddStepVerts P t := by
  have hcfg := P.stepCfg_mem t
  rcases hcfg' : P.stepCfg t with ⟨w, S₁, T₁⟩
  rw [hcfg'] at hcfg
  simp only [mem_kikuchiOddStepSet, Finset.mem_union] at hcfg
  intro x hx
  simp only [oddStepVerts, hcfg', Finset.mem_insert, Finset.mem_union]
  cases b
  · rw [OddTraceWalk.edge_val_false, hcfg', kikuchiOddEdge₁_eq_insert] at hx
    simp only [Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hxS | hxT
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Finset.mem_sdiff.mp (hcfg.2.1.1 hxS)).1)
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mp (hcfg.2.2.1 hxT)).1)
  · rw [OddTraceWalk.edge_val_true, hcfg', kikuchiOddEdge₂_eq_insert] at hx
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff] at hx
    rcases hx with rfl | ⟨hxI, _⟩ | ⟨hxJ, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hxI.1)
    · exact Or.inr (Or.inr hxJ.1)

/-- Helper: `v` makes its first appearance (outside `S 0`) at step `t` of an odd-`r` trace-walk. -/
@[expose] def isFirstVertexOdd {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q))
    (v : Fin n) : Prop :=
  v ∉ (P.boundary ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩).1 ∧
  v ∈ insert (P.stepCfg t).1 ((P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1) ∧
  ∀ t' < t, v ∉ oddStepVerts P t'

/-- Computable decidability for `isFirstVertexOdd`. -/
instance instDecidableIsFirstVertexOdd {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q))
    (v : Fin n) : Decidable (isFirstVertexOdd P t v) := by
  unfold isFirstVertexOdd; infer_instance

/-- Helper: `v` makes its last appearance (outside `S 0`) at step `t` of an odd-`r` trace-walk. -/
@[expose] def isLastVertexOdd {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q))
    (v : Fin n) : Prop :=
  v ∉ (P.boundary ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩).1 ∧
  v ∈ insert (P.stepCfg t).1 ((P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1) ∧
  ∀ t' > t, v ∉ oddStepVerts P t'

/-- Computable decidability for `isLastVertexOdd`. -/
instance instDecidableIsLastVertexOdd {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q))
    (v : Fin n) : Decidable (isLastVertexOdd P t v) := by
  unfold isLastVertexOdd; infer_instance

/-- **Odd-`r` Meta-Appearance Claim** (`Claim 3.14`, `assignmentscheme.tex:507-514`):
if a vertex `v ∈ e_b` (`b ∈ {false, true}`) makes its first appearance at step `t`, then slot
`(t, b)` has status `.first`; if `v ∈ e_b` makes its last appearance at step `t`, then slot
`(t, b)` has status `.last`. -/
theorem odd_meta_appearance {n r ℓ q : ℕ} (hr3 : 3 ≤ r) (P : OddTraceWalk n r ℓ q)
    (t : Fin (2 * q)) (b : Bool) {v : Fin n} (hve : v ∈ (P.edge (t, b)).1) :
    (isFirstVertexOdd P t v → oddSlotStatus P (t, b) = .first) ∧
    (isLastVertexOdd P t v → oddSlotStatus P (t, b) = .last) := by
  have hne_pair := oddTraceWalk_edge_false_ne_true hr3 P t
  constructor
  · intro hv
    simp only [oddSlotStatus]
    rw [ite_eq_left]
    intro p' hp' he'
    have htlt : p'.1 < t := by
      dsimp only [oddSlotIdx] at hp'
      have hne_t : p'.1 ≠ t := by
        intro hEq
        subst hEq
        cases hp2 : p'.2 <;> cases b <;> simp [hp2] at hp'
        have hp_eq : p' = (p'.1, false) := Prod.ext rfl hp2
        rw [hp_eq] at he'
        exact hne_pair he'
      have hle : p'.1.val ≤ t.val := by
        cases hp2 : p'.2 <;> cases b <;> simp [hp2] at hp' <;> omega
      exact Fin.lt_def.mpr (lt_of_le_of_ne hle (fun h ↦ hne_t (Fin.ext h)))
    have hvin : v ∈ oddStepVerts P p'.1 :=
      oddTraceWalk_edge_subset_stepVerts P p'.1 p'.2 (he' ▸ hve)
    exact hv.2.2 p'.1 htlt hvin
  · intro hv
    have hnotF : ¬ ∀ p', oddSlotIdx p' < oddSlotIdx (t, b) → P.edge p' ≠ P.edge (t, b) := by
      intro hall
      have hmul := oddTraceWalk_two_le_edgeMul P (t, b)
      have hsub : (Finset.univ.filter fun s : Fin (2 * q) × Bool ↦ P.edge s = P.edge (t, b)) ⊆
          {(t, b)} := by
        intro s hs
        rw [Finset.mem_singleton]
        have hse : P.edge s = P.edge (t, b) := (Finset.mem_filter.mp hs).2
        rcases lt_trichotomy (oddSlotIdx s) (oddSlotIdx (t, b)) with hlt | heq | hgt
        · exact (hall s hlt hse).elim
        · exact (oddSlotEquiv q).injective heq
        · exfalso
          have htgt : t < s.1 := by
            dsimp only [oddSlotIdx] at hgt
            have hne_t : s.1 ≠ t := by
              intro hEq
              cases hs2 : s.2 <;> cases b <;> simp [hEq, hs2] at hgt
              have hs_eq : s = (t, true) := Prod.ext hEq hs2
              rw [hs_eq] at hse
              exact hne_pair hse.symm
            have hle : t.val ≤ s.1.val := by
              cases hs2 : s.2 <;> cases b <;> simp [hs2] at hgt <;> omega
            exact Fin.lt_def.mpr (lt_of_le_of_ne hle (fun h ↦ hne_t (Fin.ext h.symm)))
          exact hv.2.2 s.1 htgt (oddTraceWalk_edge_subset_stepVerts P s.1 s.2 (hse ▸ hve))
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      change P.edgeMul (P.edge (t, b)) ≤ 1 at this
      omega
    simp only [oddSlotStatus]
    rw [ite_eq_right hnotF, ite_eq_left]
    intro p' hp' he'
    have htgt : t < p'.1 := by
      dsimp only [oddSlotIdx] at hp'
      have hne_t : p'.1 ≠ t := by
        intro hEq
        cases hp2 : p'.2 <;> cases b <;> simp [hEq, hp2] at hp'
        have hp_eq : p' = (t, true) := Prod.ext hEq hp2
        rw [hp_eq] at he'
        exact hne_pair he'.symm
      have hle : t.val ≤ p'.1.val := by
        cases hp2 : p'.2 <;> cases b <;> simp [hp2] at hp' <;> omega
      exact Fin.lt_def.mpr (lt_of_le_of_ne hle (fun h ↦ hne_t (Fin.ext h.symm)))
    exact hv.2.2 p'.1 htgt (oddTraceWalk_edge_subset_stepVerts P p'.1 p'.2 (he' ▸ hve))

/-- **Uniqueness of open edge incident to a final-appearance vertex** (`Proposition 3.10`,
`assignmentscheme.tex:455-462`): if `v` makes its final appearance at step `t` of an odd-`r`
trace-walk `P`, then any open edge `e` before step `t` containing `v` must be either `e_A` or
`e_B` at step `t`. -/
theorem odd_open_edge_at_lastVertex_mem_pair {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (t : Fin (2 * q)) {v : Fin n} (hv : isLastVertexOdd P t v) {e : SubsetIdx n r}
    (he_prev : ∃ t' < t, ∃ b : Bool, P.edge (t', b) = e)
    (he_open : ∀ t' < t, ∀ b : Bool, P.edge (t', b) = e → oddSlotStatus P (t', b) ≠ .last)
    (hve : v ∈ e.1) :
    e = P.edge (t, false) ∨ e = P.edge (t, true) := by
  rcases he_prev with ⟨t₀, ht₀lt, b₀, hp₀eq⟩
  let S := Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ P.edge p = e
  let F := S.image oddSlotIdx
  have hne : F.Nonempty :=
    ⟨oddSlotIdx (t₀, b₀),
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀eq⟩)⟩
  let iMax := F.max' hne
  let pMax := (oddSlotEquiv q).symm iMax
  have hiMax : oddSlotIdx pMax = iMax := (oddSlotEquiv q).apply_symm_apply iMax
  have hpMax_mem : pMax ∈ S := by
    rcases Finset.mem_image.mp (Finset.max'_mem F hne) with ⟨p, hp, hpi⟩
    have hpeq : p = pMax := (oddSlotEquiv q).injective (hpi.trans hiMax.symm)
    rwa [← hpeq]
  have hpMax_eq : P.edge pMax = e := (Finset.mem_filter.mp hpMax_mem).2
  have hpMax_last : oddSlotStatus P pMax = .last := by
    have hcard2 : 2 ≤ S.card := by
      have := oddTraceWalk_two_le_edgeMul P (t₀, b₀)
      rwa [hp₀eq] at this
    have hnotF : ¬ ∀ p', oddSlotIdx p' < oddSlotIdx pMax → P.edge p' ≠ P.edge pMax := by
      intro hall
      have hsub : S ⊆ {pMax} := by
        intro s hs
        rw [Finset.mem_singleton]
        have hsF : oddSlotIdx s ∈ F := Finset.mem_image_of_mem _ hs
        rcases lt_or_eq_of_le (Finset.le_max' F _ hsF) with hlt | heq'
        · exact (hall s (hiMax.symm ▸ hlt) ((Finset.mem_filter.mp hs).2.trans hpMax_eq.symm)).elim
        · exact (oddSlotEquiv q).injective (heq'.trans hiMax.symm)
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
    simp only [oddSlotStatus]
    rw [ite_eq_right hnotF, ite_eq_left]
    intro p' hp' he'
    have hmemF : oddSlotIdx p' ∈ F :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans hpMax_eq⟩)
    rw [hiMax] at hp'
    exact not_lt_of_ge (Finset.le_max' F _ hmemF) hp'
  have hpMax_ge : t ≤ pMax.1 := by
    by_contra hlt
    push Not at hlt
    exact he_open pMax.1 hlt pMax.2 hpMax_eq hpMax_last
  have hpMax_le : pMax.1 ≤ t := by
    by_contra hgt
    push Not at hgt
    exact hv.2.2 pMax.1 hgt (oddTraceWalk_edge_subset_stepVerts P pMax.1 pMax.2 (hpMax_eq ▸ hve))
  have ht_eq : pMax.1 = t := le_antisymm hpMax_le hpMax_ge
  cases hb : pMax.2
  · left; rw [← hpMax_eq]; congr 1; exact Prod.ext ht_eq hb
  · right; rw [← hpMax_eq]; congr 1; exact Prod.ext ht_eq hb

/-- Total first-appearance vertices equal total last-appearance vertices across an odd-`r`
trace-walk. -/
theorem sum_firstVertexOdd_eq_sum_lastVertexOdd {n r ℓ q : ℕ} (hq : 1 ≤ q)
    (P : OddTraceWalk n r ℓ q) :
    (∑ t : Fin (2 * q),
        (Finset.univ.filter fun v : Fin n ↦ isFirstVertexOdd P t v).card) =
      ∑ t : Fin (2 * q),
        (Finset.univ.filter fun v : Fin n ↦ isLastVertexOdd P t v).card := by
  classical
  have h2q : 0 < 2 * q := by omega
  let z0 : Fin (2 * q) := ⟨0, h2q⟩
  let Vnew : Finset (Fin n) := Finset.univ.filter fun v ↦
    v ∉ (P.boundary z0).1 ∧ ∃ t : Fin (2 * q), v ∈ oddStepVerts P t
  have hLHS : (∑ t : Fin (2 * q),
      (Finset.univ.filter fun v : Fin n ↦ isFirstVertexOdd P t v).card) = Vnew.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun a ha b hb heq ↦ ?_)
      (fun v hv ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      have hv_in : p.2 ∈ oddStepVerts P p.1 := by
        simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union]
        rcases Finset.mem_insert.mp hp.2.1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mp h).1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, p.1, hv_in⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at ha hb
      have hveq : a.2 = b.2 := heq
      have ha_in : a.2 ∈ oddStepVerts P a.1 := by
        simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union]
        rcases Finset.mem_insert.mp ha.2.1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mp h).1)
      have hb_in : b.2 ∈ oddStepVerts P b.1 := by
        simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union]
        rcases Finset.mem_insert.mp hb.2.1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mp h).1)
      have hteq : a.1 = b.1 := by
        rcases lt_trichotomy a.1 b.1 with hlt | he | hgt
        · exact (hb.2.2 a.1 hlt (hveq ▸ ha_in)).elim
        · exact he
        · exact (ha.2.2 b.1 hgt (hveq.symm ▸ hb_in)).elim
      exact Sigma.ext hteq (heq_of_eq hveq)
    · simp only [Vnew, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨hv0, hex⟩
      let S := Finset.univ.filter fun t : Fin (2 * q) ↦ v ∈ oddStepVerts P t
      have hSne : S.Nonempty := by
        rcases hex with ⟨t, ht⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      let tMin := S.min' hSne
      have htMin := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hv_not_left : v ∉ (P.boundary tMin).1 := by
        by_cases ht0 : tMin.val = 0
        · have : tMin = z0 := Fin.ext ht0
          rwa [this]
        · let prev : Fin (2 * q) := ⟨tMin.val - 1, by omega⟩
          have hprev_lt : prev < tMin := by change tMin.val - 1 < tMin.val; omega
          have hrot : finRotate (2 * q) prev = tMin := by
            apply Fin.ext
            rw [finRotate_val_of_lt (by change tMin.val - 1 + 1 < 2 * q; have := tMin.isLt; omega)]
            change tMin.val - 1 + 1 = tMin.val; omega
          intro hmem
          have hprevS : prev ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union]
            exact Or.inr (Or.inr (hrot.symm ▸ hmem))⟩
          exact not_lt_of_ge (Finset.min'_le S prev hprevS) hprev_lt
      have hv_ins : v ∈ insert (P.stepCfg tMin).1
          ((P.boundary (finRotate (2 * q) tMin)).1 \ (P.boundary tMin).1) := by
        simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union] at htMin
        simp only [Finset.mem_insert, Finset.mem_sdiff]
        rcases htMin with h | h | h
        · exact Or.inl h
        · exact (hv_not_left h).elim
        · exact Or.inr ⟨h, hv_not_left⟩
      refine ⟨⟨tMin, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hv_ins,
          fun t' ht' hmem ↦ not_lt_of_ge (Finset.min'_le S t'
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)) ht'⟩⟩, rfl⟩
  have hRHS : (∑ t : Fin (2 * q),
      (Finset.univ.filter fun v : Fin n ↦ isLastVertexOdd P t v).card) = Vnew.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun a ha b hb heq ↦ ?_)
      (fun v hv ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      have hv_in : p.2 ∈ oddStepVerts P p.1 := by
        simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union]
        rcases Finset.mem_insert.mp hp.2.1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mp h).1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, p.1, hv_in⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at ha hb
      have hveq : a.2 = b.2 := heq
      have ha_in : a.2 ∈ oddStepVerts P a.1 := by
        simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union]
        rcases Finset.mem_insert.mp ha.2.1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mp h).1)
      have hb_in : b.2 ∈ oddStepVerts P b.1 := by
        simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union]
        rcases Finset.mem_insert.mp hb.2.1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mp h).1)
      have hteq : a.1 = b.1 := by
        rcases lt_trichotomy a.1 b.1 with hlt | he | hgt
        · exact (ha.2.2 b.1 hlt (hveq.symm ▸ hb_in)).elim
        · exact he
        · exact (hb.2.2 a.1 hgt (hveq ▸ ha_in)).elim
      exact Sigma.ext hteq (heq_of_eq hveq)
    · simp only [Vnew, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨hv0, hex⟩
      let S := Finset.univ.filter fun t : Fin (2 * q) ↦ v ∈ oddStepVerts P t
      have hSne : S.Nonempty := by
        rcases hex with ⟨t, ht⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      let tMax := S.max' hSne
      have htMax := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hv_not_right : v ∉ (P.boundary (finRotate (2 * q) tMax)).1 := by
        by_cases hlast : tMax.val = 2 * q - 1
        · have hrot : finRotate (2 * q) tMax = z0 := by
            apply Fin.ext; rw [finRotate_val_last (by omega)]
          rwa [hrot]
        · let nxt : Fin (2 * q) := ⟨tMax.val + 1, by have := tMax.isLt; omega⟩
          have hnxt_gt : tMax < nxt := by change tMax.val < tMax.val + 1; omega
          have hrot : finRotate (2 * q) tMax = nxt := by
            apply Fin.ext; rw [finRotate_val_of_lt (by have := tMax.isLt; omega)]
          rw [hrot]
          intro hmem
          have hnxtS : nxt ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union]
            exact Or.inr (Or.inl hmem)⟩
          exact not_lt_of_ge (Finset.le_max' S nxt hnxtS) hnxt_gt
      have hv_ins : v ∈ insert (P.stepCfg tMax).1
          ((P.boundary tMax).1 \ (P.boundary (finRotate (2 * q) tMax)).1) := by
        simp only [oddStepVerts, Finset.mem_insert, Finset.mem_union] at htMax
        simp only [Finset.mem_insert, Finset.mem_sdiff]
        rcases htMax with h | h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hv_not_right⟩
        · exact (hv_not_right h).elim
      refine ⟨⟨tMax, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hv_ins,
          fun t' ht' hmem ↦ not_lt_of_ge (Finset.le_max' S t'
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)) ht'⟩⟩, rfl⟩
  rw [hLHS, hRHS]

end OddWalkStructure

end Papers.arxiv_2510_03061
