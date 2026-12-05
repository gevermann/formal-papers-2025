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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Even-`r` Kikuchi Trace-Walk Structure and Folklore Rademacher Bound

This module establishes the structural combinatorics of closed even-multiplicity trace-walks for
even-`r` Kikuchi matrices (`Section 2.2` and `Section 3`, `main.tex:545-683`,
`assignmentscheme.tex:430-515`) together with the folklore Rademacher spectral norm bound
(`Claim 2.5` / `claim:naive-bound-log`, `main.tex:624-683`).

## Main results

* `card_kikuchiEven_neighbors`: each index `I ∈ SubsetIdx n ℓ` has exactly
  `choose (n - ℓ) (r / 2) * choose ℓ (r / 2)` neighbors in the even-`r` Kikuchi graph.
* `evenTraceWalk_card_first_eq_card_last`: every even-`r` trace-walk has equally many `.first`
  and `.last` steps (`main.tex:637-639`).
* `even_meta_appearance`: active vertices of `F`-steps cannot make their final appearance and
  active vertices of `L`-steps cannot make their first appearance (`Claim 3.14`,
  `assignmentscheme.tex:507`).
* `even_ideal_last_step_unique`: uniqueness of the final-appearance edge given a final-appearance
  outgoing vertex (`Claim 3.9`, `assignmentscheme.tex:430`).
* `sum_firstVertex_eq_sum_lastVertex`: total first-appearance incoming vertices equal total
  last-appearance outgoing vertices.
* `even_folklore_trace_bound` and `claim_naive_bound_log`: folklore Rademacher trace-moment and
  spectral-norm bounds (`Claim 2.5`, `main.tex:624-683`).
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff

section EvenNeighbors

/-- For even `r` (`h = r / 2`), every `I : SubsetIdx n ℓ` has exactly
`choose (n - ℓ) (r / 2) * choose ℓ (r / 2)` neighbors `J : SubsetIdx n ℓ` with `|I ∆ J| = r`. -/
theorem card_kikuchiEven_neighbors {n r ℓ : ℕ} (hr : Even r) (I : SubsetIdx n ℓ) :
    (Finset.univ.filter fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = r).card =
      (n - ℓ).choose (r / 2) * ℓ.choose (r / 2) := by
  classical
  let h := r / 2
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  let S_pair := (Finset.univ \ I.1).powersetCard h ×ˢ I.1.powersetCard h
  have hcard_S : S_pair.card = (n - ℓ).choose h * ℓ.choose h := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, I.2]
  rw [← hcard_S]
  symm
  refine Finset.card_bij
    (fun p hp ↦
      ⟨(I.1 \ p.2) ∪ p.1, by
        simp only [S_pair, Finset.mem_product, Finset.mem_powersetCard] at hp
        have hdisj : Disjoint (I.1 \ p.2) p.1 := by
          rw [Finset.disjoint_left]
          intro x hx hy
          exact (Finset.mem_sdiff.mp (hp.1.1 hy)).2 (Finset.mem_sdiff.mp hx).1
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hp.2.1,
          I.2, hp.2.2, hp.1.2]
        have : h ≤ ℓ := by rw [← hp.2.2, ← I.2]; exact Finset.card_le_card hp.2.1
        omega⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun J hJ ↦ ?_)
  · simp only [S_pair, Finset.mem_product, Finset.mem_powersetCard] at hp
    have hdisj : Disjoint (I.1 \ p.2) p.1 := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_sdiff.mp (hp.1.1 hy)).2 (Finset.mem_sdiff.mp hx).1
    have hJcard : ((I.1 \ p.2) ∪ p.1).card = ℓ := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hp.2.1,
        I.2, hp.2.2, hp.1.2]
      have : h ≤ ℓ := by rw [← hp.2.2, ← I.2]; exact Finset.card_le_card hp.2.1
      omega
    have hsd : I.1 \ ((I.1 \ p.2) ∪ p.1) = p.2 := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨hxI, hx⟩
        by_contra hxp2
        exact hx (Or.inl ⟨hxI, hxp2⟩)
      · intro hxp2
        refine ⟨hp.2.1 hxp2, ?_⟩
        rintro (⟨_, hxp2'⟩ | hxp1)
        · exact hxp2' hxp2
        · exact (Finset.mem_sdiff.mp (hp.1.1 hxp1)).2 (hp.2.1 hxp2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [card_symmDiff_eq_two_mul_card_sdiff (I.2.trans hJcard.symm), hsd, hp.2.2, hr2]
  · simp only [S_pair, Finset.mem_product, Finset.mem_powersetCard] at hp₁ hp₂
    have heq' : (I.1 \ p₁.2) ∪ p₁.1 = (I.1 \ p₂.2) ∪ p₂.1 := congrArg Subtype.val heq
    refine Prod.ext ?_ ?_
    · ext x
      have hx := congrArg (x ∈ ·) heq'
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx
      constructor
      · intro hxp1
        have hxI : x ∉ I.1 := (Finset.mem_sdiff.mp (hp₁.1.1 hxp1)).2
        have := hx.mp (Or.inr hxp1)
        tauto
      · intro hxp2
        have hxI : x ∉ I.1 := (Finset.mem_sdiff.mp (hp₂.1.1 hxp2)).2
        have := hx.mpr (Or.inr hxp2)
        tauto
    · ext x
      have hx := congrArg (x ∈ ·) heq'
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx
      constructor
      · intro hxp1
        have hxI : x ∈ I.1 := hp₁.2.1 hxp1
        by_contra hxp2
        have := hx.mpr (Or.inl ⟨hxI, hxp2⟩)
        rcases this with ⟨_, h⟩ | hxp1'
        · exact h hxp1
        · exact (Finset.mem_sdiff.mp (hp₁.1.1 hxp1')).2 hxI
      · intro hxp2
        have hxI : x ∈ I.1 := hp₂.2.1 hxp2
        by_contra hxp1
        have := hx.mp (Or.inl ⟨hxI, hxp1⟩)
        rcases this with ⟨_, h⟩ | hxp2'
        · exact h hxp2
        · exact (Finset.mem_sdiff.mp (hp₂.1.1 hxp2')).2 hxI
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    have hIJ_sd : (I.1 \ J.1).card = h := by
      have := card_symmDiff_eq_two_mul_card_sdiff (I.2.trans J.2.symm); omega
    have hJI_sd : (J.1 \ I.1).card = h := by
      have := card_symmDiff_eq_two_mul_card_sdiff (J.2.trans I.2.symm)
      rw [symmDiff_comm] at this; omega
    refine ⟨(J.1 \ I.1, I.1 \ J.1), ?_, ?_⟩
    · simp only [S_pair, Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩,
        hJI_sd⟩, ⟨Finset.sdiff_subset, hIJ_sd⟩⟩
    · apply Subtype.ext
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases hxI : x ∈ I.1 <;> tauto

end EvenNeighbors

section EvenTraceStructure

/-- Step-appearance status of step `t` in an even-`r` trace-walk `P`
(`Definition 3.4`, `assignmentscheme.tex:71-75`). -/
@[expose] def evenStepStatus {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    EdgeAppearance :=
  if ∀ t' < t, P.edge t' ≠ P.edge t then .first
  else if ∀ t' > t, P.edge t' ≠ P.edge t then .last
  else .middle

/-- Characterization of `.first` status for `evenStepStatus`. -/
theorem evenStepStatus_eq_first_iff {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    evenStepStatus P t = .first ↔ ∀ t' < t, P.edge t' ≠ P.edge t := by
  dsimp only [evenStepStatus]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ (h1 h).elim⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ (h1 h).elim⟩

/-- Characterization of `.last` status for `evenStepStatus`. -/
theorem evenStepStatus_eq_last_iff {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    evenStepStatus P t = .last ↔
      (∃ t' < t, P.edge t' = P.edge t) ∧ ∀ t' > t, P.edge t' ≠ P.edge t := by
  dsimp only [evenStepStatus]
  split_ifs with h1 h2
  · constructor
    · rintro ⟨⟩
    · rintro ⟨⟨t', ht', he'⟩, _⟩; exact (h1 t' ht' he').elim
  · push Not at h1
    exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
  · constructor
    · rintro ⟨⟩
    · rintro ⟨_, h⟩; exact (h2 h).elim

/-- Characterization of `.middle` status for `evenStepStatus`. -/
theorem evenStepStatus_eq_middle_iff {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    evenStepStatus P t = .middle ↔
      (∃ t' < t, P.edge t' = P.edge t) ∧ (∃ t' > t, P.edge t' = P.edge t) := by
  dsimp only [evenStepStatus]
  split_ifs with h1 h2
  · constructor
    · rintro ⟨⟩
    · rintro ⟨⟨t', ht', he'⟩, _⟩; exact (h1 t' ht' he').elim
  · constructor
    · rintro ⟨⟩
    · rintro ⟨_, ⟨t', ht', he'⟩⟩; exact (h2 t' ht' he').elim
  · push Not at h1 h2
    exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩

/-- Every edge appearing in an even-`r` trace-walk has multiplicity at least `2`. -/
theorem evenTraceWalk_two_le_edgeMul {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q)
    (t : Fin (2 * q)) : 2 ≤ P.edgeMul (P.edge t) := by
  have heven := P.even_edgeMul (P.edge t)
  have hpos : 0 < P.edgeMul (P.edge t) := by
    rw [EvenTraceWalk.edgeMul_eq_card_filter]
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rcases heven with ⟨k, hk⟩
  omega

/-- Every edge appearing in an even-`r` trace-walk has at least one `.first` and one `.last`
step, and the number of `.first` steps equals the number of `.last` steps (`main.tex:637-639`). -/
theorem evenTraceWalk_card_first_eq_card_last {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) :
    (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .first).card =
      (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .last).card := by
  let Eused : Finset (SubsetIdx n r) := Finset.univ.image P.edge
  have hF : (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .first).card =
      Eused.card := by
    refine Finset.card_bij (fun t _ ↦ P.edge t)
      (fun t _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun e he ↦ ?_)
    · have ht₁' : evenStepStatus P t₁ = .first := (Finset.mem_filter.mp ht₁).2
      have ht₂' : evenStepStatus P t₂ = .first := (Finset.mem_filter.mp ht₂).2
      simp only [evenStepStatus] at ht₁' ht₂'
      have h1 : ∀ t' < t₁, P.edge t' ≠ P.edge t₁ := by
        by_contra hc; split_ifs at ht₁'
      have h2 : ∀ t' < t₂, P.edge t' ≠ P.edge t₂ := by
        by_contra hc; split_ifs at ht₂'
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact (h2 t₁ hlt heq).elim
      · rfl
      · exact (h1 t₂ hgt heq.symm).elim
    · rcases Finset.mem_image.mp he with ⟨t₀, _, rfl⟩
      let F := Finset.univ.filter fun t : Fin (2 * q) ↦ P.edge t = P.edge t₀
      have hne : F.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let tMin := F.min' hne
      have htMin : tMin ∈ F := Finset.min'_mem F hne
      have heq : P.edge tMin = P.edge t₀ := (Finset.mem_filter.mp htMin).2
      refine ⟨tMin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
      simp only [evenStepStatus]
      rw [ite_eq_left]
      intro t' ht' he'
      have : t' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans heq⟩
      exact not_lt_of_ge (Finset.min'_le F t' this) ht'
  have hL : (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .last).card =
      Eused.card := by
    refine Finset.card_bij (fun t _ ↦ P.edge t)
      (fun t _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun e he ↦ ?_)
    · have ht₁' : evenStepStatus P t₁ = .last := (Finset.mem_filter.mp ht₁).2
      have ht₂' : evenStepStatus P t₂ = .last := (Finset.mem_filter.mp ht₂).2
      simp only [evenStepStatus] at ht₁' ht₂'
      have h1 : ∀ t' > t₁, P.edge t' ≠ P.edge t₁ := by
        by_contra hc
        split_ifs at ht₁'
      have h2 : ∀ t' > t₂, P.edge t' ≠ P.edge t₂ := by
        by_contra hc
        split_ifs at ht₂'
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact (h1 t₂ hlt heq.symm).elim
      · rfl
      · exact (h2 t₁ hgt heq).elim
    · rcases Finset.mem_image.mp he with ⟨t₀, _, rfl⟩
      let F := Finset.univ.filter fun t : Fin (2 * q) ↦ P.edge t = P.edge t₀
      have hne : F.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      let tMax := F.max' hne
      have htMax : tMax ∈ F := Finset.max'_mem F hne
      have heq : P.edge tMax = P.edge t₀ := (Finset.mem_filter.mp htMax).2
      have hcard2 := evenTraceWalk_two_le_edgeMul P t₀
      refine ⟨tMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
      simp only [evenStepStatus]
      have hnotF : ¬ ∀ t' < tMax, P.edge t' ≠ P.edge tMax := by
        intro hall
        have hsub : F ⊆ {tMax} := by
          intro s hs
          rw [Finset.mem_singleton]
          rcases lt_or_eq_of_le (Finset.le_max' F s hs) with hlt | heq'
          · exact (hall s hlt ((Finset.mem_filter.mp hs).2.trans heq.symm)).elim
          · exact heq'
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        have hFcard : F.card = P.edgeMul (P.edge t₀) := rfl
        omega
      rw [ite_eq_right hnotF, ite_eq_left]
      intro t' ht' he'
      have : t' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans heq⟩
      exact not_lt_of_ge (Finset.le_max' F t' this) ht'
  rw [hF, hL]

/-- Helper: `v` makes its first appearance (outside `S 0`) at step `t` of `P`. -/
@[expose] def isFirstVertexEven {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q))
    (v : Fin n) : Prop :=
  v ∉ (P.boundary ⟨0, by
      have : 0 < 2 * q := lt_of_le_of_lt (Nat.zero_le _) t.isLt
      exact this⟩).1 ∧
  v ∈ (P.boundary (finRotate (2 * q) t)).1 \ (P.boundary t).1 ∧
  ∀ t' < t, v ∉ (P.boundary t').1 ∪ (P.boundary (finRotate (2 * q) t')).1

/-- Computable decidability for `isFirstVertexEven`. -/
instance instDecidableIsFirstVertexEven {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q))
    (v : Fin n) : Decidable (isFirstVertexEven P t v) := by
  unfold isFirstVertexEven; infer_instance

/-- Helper: `v` makes its last appearance (outside `S 0`) at step `t` of `P`. -/
@[expose] def isLastVertexEven {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q))
    (v : Fin n) : Prop :=
  v ∉ (P.boundary ⟨0, by
      have : 0 < 2 * q := lt_of_le_of_lt (Nat.zero_le _) t.isLt
      exact this⟩).1 ∧
  v ∈ (P.boundary t).1 \ (P.boundary (finRotate (2 * q) t)).1 ∧
  ∀ t' > t, v ∉ (P.boundary t').1 ∪ (P.boundary (finRotate (2 * q) t')).1

/-- Computable decidability for `isLastVertexEven`. -/
instance instDecidableIsLastVertexEven {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q))
    (v : Fin n) : Decidable (isLastVertexEven P t v) := by
  unfold isLastVertexEven; infer_instance

/-- **Meta-appearance claim** (`Claim 3.14` / `claim: meta-appearance`,
`assignmentscheme.tex:507-514`): in an even-`r` trace-walk, a vertex cannot make its last
appearance at an `F`-step, and cannot make its first appearance at an `L`-step. -/
theorem even_meta_appearance {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q))
    (v : Fin n) :
    (evenStepStatus P t = .first → ¬ isLastVertexEven P t v) ∧
    (evenStepStatus P t = .last → ¬ isFirstVertexEven P t v) := by
  constructor
  · intro hF hlast
    have hmul := evenTraceWalk_two_le_edgeMul P t
    have hfirst_cond : ∀ t' < t, P.edge t' ≠ P.edge t := by
      simp only [evenStepStatus] at hF
      by_contra hc; split_ifs at hF
    have hex : ∃ t' > t, P.edge t' = P.edge t := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ.filter fun s : Fin (2 * q) ↦ P.edge s = P.edge t) ⊆ {t} := by
        intro s hs
        rw [Finset.mem_singleton]
        rcases lt_trichotomy s t with hlt | heq | hgt
        · exact (hfirst_cond s hlt (Finset.mem_filter.mp hs).2).elim
        · exact heq
        · exact (hall s hgt (Finset.mem_filter.mp hs).2).elim
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      change P.edgeMul (P.edge t) ≤ 1 at this
      omega
    rcases hex with ⟨t', ht'gt, ht'eq⟩
    have hv_in_e : v ∈ (P.edge t).1 :=
      Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hlast.2.1))
    rw [← ht'eq] at hv_in_e
    have hv_app : v ∈ (P.boundary t').1 ∪ (P.boundary (finRotate (2 * q) t')).1 := by
      rcases Finset.mem_symmDiff.mp hv_in_e with h | h
      · exact Finset.mem_union.mpr (Or.inl h.1)
      · exact Finset.mem_union.mpr (Or.inr h.1)
    exact hlast.2.2 t' ht'gt hv_app
  · intro hL hfirst
    have hnotF : ¬ ∀ t' < t, P.edge t' ≠ P.edge t := by
      simp only [evenStepStatus] at hL
      by_contra hc; rw [ite_eq_left hc] at hL; simp at hL
    push Not at hnotF
    rcases hnotF with ⟨t', ht'lt, ht'eq⟩
    have hv_in_e : v ∈ (P.edge t).1 :=
      Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hfirst.2.1))
    rw [← ht'eq] at hv_in_e
    have hv_app : v ∈ (P.boundary t').1 ∪ (P.boundary (finRotate (2 * q) t')).1 := by
      rcases Finset.mem_symmDiff.mp hv_in_e with h | h
      · exact Finset.mem_union.mpr (Or.inl h.1)
      · exact Finset.mem_union.mpr (Or.inr h.1)
    exact hfirst.2.2 t' ht'lt hv_app

/-- **Uniqueness of final-appearance edge** (`Claim 3.9` / `claim:retrun-fixed-given-vertex`,
`assignmentscheme.tex:430-437`): if `v` makes its final appearance at step `t` of an even-`r`
trace-walk `P`, then `P.edge t` is the unique open edge before step `t` incident to `v`. -/
theorem even_ideal_last_step_unique {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q))
    {v : Fin n} (hv : isLastVertexEven P t v) {e : SubsetIdx n r}
    (he_prev : ∃ t' < t, P.edge t' = e)
    (he_open : ∀ t' < t, P.edge t' = e → evenStepStatus P t' ≠ .last)
    (hve : v ∈ e.1) :
    e = P.edge t := by
  rcases he_prev with ⟨t₀, ht₀lt, ht₀eq⟩
  let F := Finset.univ.filter fun s : Fin (2 * q) ↦ P.edge s = e
  have hne : F.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀eq⟩⟩
  let tMax := F.max' hne
  have htMax_mem : tMax ∈ F := Finset.max'_mem F hne
  have htMax_eq : P.edge tMax = e := (Finset.mem_filter.mp htMax_mem).2
  have htMax_last : evenStepStatus P tMax = .last := by
    have hcard2 : 2 ≤ F.card := by
      have := evenTraceWalk_two_le_edgeMul P t₀
      rwa [ht₀eq] at this
    have hnotF : ¬ ∀ s < tMax, P.edge s ≠ P.edge tMax := by
      intro hall
      have hsub : F ⊆ {tMax} := by
        intro s hs
        rw [Finset.mem_singleton]
        rcases lt_or_eq_of_le (Finset.le_max' F s hs) with hlt | heq'
        · exact (hall s hlt ((Finset.mem_filter.mp hs).2.trans htMax_eq.symm)).elim
        · exact heq'
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
    simp only [evenStepStatus]
    rw [ite_eq_right hnotF, ite_eq_left]
    intro s hs he'
    exact not_lt_of_ge (Finset.le_max' F s
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans htMax_eq⟩)) hs
  have htMax_ge : t ≤ tMax := by
    by_contra hlt
    push Not at hlt
    exact he_open tMax hlt htMax_eq htMax_last
  have htMax_le : tMax ≤ t := by
    by_contra hgt
    push Not at hgt
    rw [← htMax_eq] at hve
    have hv_app : v ∈ (P.boundary tMax).1 ∪ (P.boundary (finRotate (2 * q) tMax)).1 := by
      rcases Finset.mem_symmDiff.mp hve with h | h
      · exact Finset.mem_union.mpr (Or.inl h.1)
      · exact Finset.mem_union.mpr (Or.inr h.1)
    exact hv.2.2 tMax hgt hv_app
  have ht_eq : tMax = t := le_antisymm htMax_le htMax_ge
  rw [← htMax_eq, ht_eq]

/-- Helper: every vertex making its first appearance outside `S 0` does so at an `F`-step. -/
theorem isFirstVertexEven_step_first {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q))
    {v : Fin n} (hv : isFirstVertexEven P t v) :
    evenStepStatus P t = .first := by
  simp only [evenStepStatus]
  rw [ite_eq_left]
  intro t' ht' he'
  have hv_in : v ∈ (P.edge t).1 := Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hv.2.1))
  rw [← he'] at hv_in
  have hv_app : v ∈ (P.boundary t').1 ∪ (P.boundary (finRotate (2 * q) t')).1 := by
    rcases Finset.mem_symmDiff.mp hv_in with h | h
    · exact Finset.mem_union.mpr (Or.inl h.1)
    · exact Finset.mem_union.mpr (Or.inr h.1)
  exact hv.2.2 t' ht' hv_app

/-- Helper: every vertex making its last appearance outside `S 0` does so at an `L`-step. -/
theorem isLastVertexEven_step_last {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q))
    {v : Fin n} (hv : isLastVertexEven P t v) :
    evenStepStatus P t = .last := by
  have hnotF : ¬ ∀ t' < t, P.edge t' ≠ P.edge t := by
    intro hall
    have hF : evenStepStatus P t = .first := by rw [evenStepStatus, ite_eq_left hall]
    exact (even_meta_appearance P t v).1 hF hv
  simp only [evenStepStatus]
  rw [ite_eq_right hnotF, ite_eq_left]
  intro t' ht' he'
  have hv_in : v ∈ (P.edge t).1 := Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hv.2.1))
  rw [← he'] at hv_in
  have hv_app : v ∈ (P.boundary t').1 ∪ (P.boundary (finRotate (2 * q) t')).1 := by
    rcases Finset.mem_symmDiff.mp hv_in with h | h
    · exact Finset.mem_union.mpr (Or.inl h.1)
    · exact Finset.mem_union.mpr (Or.inr h.1)
  exact hv.2.2 t' ht' hv_app

/-- Helper: the total number of first-appearance incoming vertices across `F`-steps equals the
total number of last-appearance outgoing vertices across `L`-steps (both count vertices outside
`S 0` appearing in `P`). -/
theorem sum_firstVertex_eq_sum_lastVertex {n r ℓ q : ℕ} (hq : 1 ≤ q)
    (P : EvenTraceWalk n r ℓ q) :
    (∑ t : Fin (2 * q),
        (Finset.univ.filter fun v : Fin n ↦ isFirstVertexEven P t v).card) =
      ∑ t : Fin (2 * q),
        (Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P t v).card := by
  classical
  have h2q : 0 < 2 * q := by omega
  let z0 : Fin (2 * q) := ⟨0, h2q⟩
  let Vnew : Finset (Fin n) := Finset.univ.filter fun v ↦
    v ∉ (P.boundary z0).1 ∧ ∃ t : Fin (2 * q),
      v ∈ (P.boundary t).1 ∪ (P.boundary (finRotate (2 * q) t)).1
  have hLHS : (∑ t : Fin (2 * q),
      (Finset.univ.filter fun v : Fin n ↦ isFirstVertexEven P t v).card) = Vnew.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun a ha b hb heq ↦ ?_)
      (fun v hv ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, p.1,
        Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hp.2.1).1)⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at ha hb
      have hveq : a.2 = b.2 := heq
      have hteq : a.1 = b.1 := by
        rcases lt_trichotomy a.1 b.1 with hlt | he | hgt
        · exact (hb.2.2 a.1 hlt (hveq ▸ Finset.mem_union.mpr
            (Or.inr (Finset.mem_sdiff.mp ha.2.1).1))).elim
        · exact he
        · exact (ha.2.2 b.1 hgt (hveq.symm ▸ Finset.mem_union.mpr
            (Or.inr (Finset.mem_sdiff.mp hb.2.1).1))).elim
      exact Sigma.ext hteq (heq_of_eq hveq)
    · simp only [Vnew, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨hv0, hex⟩
      let S := Finset.univ.filter fun t : Fin (2 * q) ↦
        v ∈ (P.boundary t).1 ∪ (P.boundary (finRotate (2 * q) t)).1
      have hSne : S.Nonempty := by
        rcases hex with ⟨t, ht⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      let tMin := S.min' hSne
      have htMin : tMin ∈ S := Finset.min'_mem S hSne
      have hv_not_left : v ∉ (P.boundary tMin).1 := by
        by_cases ht0 : tMin.val = 0
        · have : tMin = z0 := Fin.ext ht0
          rwa [this]
        · let prev : Fin (2 * q) := ⟨tMin.val - 1, by omega⟩
          have hprev_lt : prev < tMin := by
            change tMin.val - 1 < tMin.val; omega
          have hrot : finRotate (2 * q) prev = tMin := by
            apply Fin.ext
            rw [finRotate_val_of_lt (by change tMin.val - 1 + 1 < 2 * q; have := tMin.isLt; omega)]
            change tMin.val - 1 + 1 = tMin.val; omega
          intro hmem
          have hprevS : prev ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_union.mpr (Or.inr (hrot.symm ▸ hmem))⟩
          exact not_lt_of_ge (Finset.min'_le S prev hprevS) hprev_lt
      have hv_right : v ∈ (P.boundary (finRotate (2 * q) tMin)).1 := by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp htMin).2 with h | h
        · exact (hv_not_left h).elim
        · exact h
      refine ⟨⟨tMin, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0,
          Finset.mem_sdiff.mpr ⟨hv_right, hv_not_left⟩,
          fun t' ht' hmem ↦ not_lt_of_ge (Finset.min'_le S t'
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)) ht'⟩⟩, rfl⟩
  have hRHS : (∑ t : Fin (2 * q),
      (Finset.univ.filter fun v : Fin n ↦ isLastVertexEven P t v).card) = Vnew.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun a ha b hb heq ↦ ?_)
      (fun v hv ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, p.1,
        Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hp.2.1).1)⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at ha hb
      have hveq : a.2 = b.2 := heq
      have hteq : a.1 = b.1 := by
        rcases lt_trichotomy a.1 b.1 with hlt | he | hgt
        · exact (ha.2.2 b.1 hlt (hveq.symm ▸ Finset.mem_union.mpr
            (Or.inl (Finset.mem_sdiff.mp hb.2.1).1))).elim
        · exact he
        · exact (hb.2.2 a.1 hgt (hveq ▸ Finset.mem_union.mpr
            (Or.inl (Finset.mem_sdiff.mp ha.2.1).1))).elim
      exact Sigma.ext hteq (heq_of_eq hveq)
    · simp only [Vnew, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨hv0, hex⟩
      let S := Finset.univ.filter fun t : Fin (2 * q) ↦
        v ∈ (P.boundary t).1 ∪ (P.boundary (finRotate (2 * q) t)).1
      have hSne : S.Nonempty := by
        rcases hex with ⟨t, ht⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      let tMax := S.max' hSne
      have htMax : tMax ∈ S := Finset.max'_mem S hSne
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
          have hnxtS : nxt ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_union.mpr (Or.inl hmem)⟩
          exact not_lt_of_ge (Finset.le_max' S nxt hnxtS) hnxt_gt
      have hv_left : v ∈ (P.boundary tMax).1 := by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp htMax).2 with h | h
        · exact h
        · exact (hv_not_right h).elim
      refine ⟨⟨tMax, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0,
          Finset.mem_sdiff.mpr ⟨hv_left, hv_not_right⟩,
          fun t' ht' hmem ↦ not_lt_of_ge (Finset.le_max' S t'
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)) ht'⟩⟩, rfl⟩
  rw [hLHS, hRHS]

end EvenTraceStructure

section FolkloreRademacherBound

/-- Step-code type for the edge-based folklore factor assignment scheme (`main.tex:642-647`). -/
private inductive NaiveStepCode (D q : ℕ)
  | first (idx : Fin D)
  | middle (idx : Fin (2 * q))
  | last (idx : Fin (2 * q))
  deriving DecidableEq

private instance instFintypeNaiveStepCode (D q : ℕ) : Fintype (NaiveStepCode D q) :=
  Fintype.ofEquiv (Fin D ⊕ Fin (2 * q) ⊕ Fin (2 * q))
    { toFun := fun s ↦ match s with
        | .inl i => .first i
        | .inr (.inl i) => .middle i
        | .inr (.inr i) => .last i
      invFun := fun c ↦ match c with
        | .first i => .inl i
        | .middle i => .inr (.inl i)
        | .last i => .inr (.inr i)
      left_inv := fun s ↦ by rcases s with _ | _ | _ <;> rfl
      right_inv := fun c ↦ by rcases c with _ | _ | _ <;> rfl }

/-- **Folklore Rademacher trace-moment bound** (`Claim 2.5` / `claim:naive-bound-log`,
`main.tex:624-683`): for any even `r`, `ℓ, q ≥ 1`, and Rademacher symmetric tensor `G`,
`E[Tr(M_ℓ(G)^{2q})] ≤ choose n ℓ · (2 · √(D · 2q) + 2q)^{2q}` where
`D = choose (n - ℓ) (r / 2) · choose ℓ (r / 2)`. -/
theorem even_folklore_trace_bound {n r ℓ q : ℕ} (hr : Even r) (hq : 1 ≤ q) :
    let D := (n - ℓ).choose (r / 2) * ℓ.choose (r / 2)
    (∫ G : SymTensor n r, (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace
      ∂(rademacherTensorMeasure n r)) ≤
      (n.choose ℓ : ℝ) *
        (2 * Real.sqrt ((D : ℝ) * (2 * q : ℝ)) + (2 * q : ℝ)) ^ (2 * q) := by
  classical
  intro D
  rw [rademacherTensorMeasure_eq_pi,
    integral_trace_pow_kikuchiEven_eq_sum_walks hq
      (fun _ k ↦ by
        rw [TauCeti.Probability.integral_pow_rademacherMeasure,
          ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)])
      (fun _ m _ ↦ TauCeti.Probability.integrable_pow_rademacherMeasure m)]
  have hval : ∀ P : EvenTraceWalk n r ℓ q,
      (∏ e : SubsetIdx n r, ∫ y : ℝ, y ^ P.edgeMul e ∂TauCeti.Probability.rademacherMeasure) =
        1 := by
    intro P
    refine Finset.prod_eq_one fun e _ ↦ ?_
    rw [TauCeti.Probability.integral_pow_rademacherMeasure, ite_eq_left (P.even_edgeMul e)]
  simp_rw [hval]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  by_cases hD0 : D = 0
  · have hno : IsEmpty (EvenTraceWalk n r ℓ q) := by
      refine ⟨fun P ↦ ?_⟩
      let t0 : Fin (2 * q) := ⟨0, by omega⟩
      have hmem : P.boundary (finRotate (2 * q) t0) ∈
          Finset.univ.filter fun J : SubsetIdx n ℓ ↦ ((P.boundary t0).1 ∆ J.1).card = r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.step_card t0⟩
      have hpos : 0 < (Finset.univ.filter fun J : SubsetIdx n ℓ ↦
          ((P.boundary t0).1 ∆ J.1).card = r).card := Finset.card_pos.mpr ⟨_, hmem⟩
      rw [card_kikuchiEven_neighbors hr] at hpos
      change 0 < D at hpos
      omega
    rw [Fintype.card_eq_zero]
    simp only [CharP.cast_eq_zero]
    positivity
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have h2qpos : (0 : ℝ) < (2 * q : ℝ) := by positivity
  let ψ : NaiveStepCode D q → ℝ
    | .first _ => Real.sqrt ((2 * q : ℝ) / (D : ℝ))
    | .middle _ => 1
    | .last _ => Real.sqrt ((D : ℝ) / (2 * q : ℝ))
  have hψ_nonneg : ∀ c, 0 ≤ ψ c := by rintro (_ | _ | _) <;> positivity
  have hψ_sum : ∑ c : NaiveStepCode D q, ψ c =
      2 * Real.sqrt ((D : ℝ) * (2 * q : ℝ)) + (2 * q : ℝ) := by
    have hsplit : ∑ c : NaiveStepCode D q, ψ c =
        (∑ _i : Fin D, Real.sqrt ((2 * q : ℝ) / (D : ℝ))) +
        (∑ _i : Fin (2 * q), (1 : ℝ)) +
        (∑ _i : Fin (2 * q), Real.sqrt ((D : ℝ) / (2 * q : ℝ))) := by
      have heq := Fintype.sum_equiv
        { toFun := fun s : Fin D ⊕ Fin (2 * q) ⊕ Fin (2 * q) ↦ match s with
            | .inl i => NaiveStepCode.first i
            | .inr (.inl i) => NaiveStepCode.middle i
            | .inr (.inr i) => NaiveStepCode.last i
          invFun := fun c ↦ match c with
            | .first i => .inl i
            | .middle i => .inr (.inl i)
            | .last i => .inr (.inr i)
          left_inv := fun s ↦ by rcases s with _ | _ | _ <;> rfl
          right_inv := fun c ↦ by rcases c with _ | _ | _ <;> rfl }
        (fun s ↦ ψ (match s with
          | .inl i => .first i | .inr (.inl i) => .middle i | .inr (.inr i) => .last i))
        ψ (fun _ ↦ rfl)
      rw [← heq, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [ψ]; ring
    rw [hsplit]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_mul, Nat.cast_ofNat]
    have h1 : (D : ℝ) * Real.sqrt ((2 * q : ℝ) / (D : ℝ)) = Real.sqrt ((D : ℝ) * (2 * q : ℝ)) := by
      rw [Real.sqrt_div h2qpos.le, Real.sqrt_mul hDpos.le]
      have hsq : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
      field_simp [hsq.ne']
      rw [Real.sq_sqrt hDpos.le]
    have h2 : (2 * (q : ℝ)) * Real.sqrt ((D : ℝ) / (2 * q : ℝ)) =
        Real.sqrt ((D : ℝ) * (2 * q : ℝ)) := by
      rw [Real.sqrt_div hDpos.le, Real.sqrt_mul hDpos.le]
      have hsq : 0 < Real.sqrt (2 * (q : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hsq.ne']
      rw [Real.sq_sqrt (by positivity)]
    rw [h1, h2]
    ring
  let neighEquiv (I : SubsetIdx n ℓ) :
      {J : SubsetIdx n ℓ // (I.1 ∆ J.1).card = r} ≃ Fin D :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype]
      exact card_kikuchiEven_neighbors hr I)
  let prevEdges (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) : List (SubsetIdx n r) :=
    (List.finRange (2 * q)).filterMap fun t' ↦
      if t' < t ∧ evenStepStatus P t' = .first then some (P.edge t') else none
  let encode (P : EvenTraceWalk n r ℓ q) :
      SubsetIdx n ℓ × (Fin (2 * q) → NaiveStepCode D q) :=
    (P.boundary ⟨0, by omega⟩, fun t ↦
      match evenStepStatus P t with
      | .first =>
          .first (neighEquiv (P.boundary t) ⟨P.boundary (finRotate (2 * q) t), P.step_card t⟩)
      | .middle =>
          let L := prevEdges P t
          let idx := L.idxOf (P.edge t)
          if hlt : idx < 2 * q then .middle ⟨idx, hlt⟩ else .middle ⟨0, by omega⟩
      | .last =>
          let L := prevEdges P t
          let idx := L.idxOf (P.edge t)
          if hlt : idx < 2 * q then .last ⟨idx, hlt⟩ else .last ⟨0, by omega⟩)
  have hlen_prev : ∀ (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)),
      (prevEdges P t).length ≤ 2 * q := by
    intro P t
    have h1 := List.length_filterMap_le (fun t' : Fin (2 * q) ↦
      if t' < t ∧ evenStepStatus P t' = .first then some (P.edge t') else none)
      (List.finRange (2 * q))
    simpa [prevEdges, List.length_finRange] using h1
  have hmem_prev : ∀ (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)),
      evenStepStatus P t ≠ .first → P.edge t ∈ prevEdges P t := by
    intro P t hne
    have hnotF : ¬ ∀ t' < t, P.edge t' ≠ P.edge t := by
      intro hall; exact hne (by rw [evenStepStatus, ite_eq_left hall])
    push Not at hnotF
    let F := Finset.univ.filter fun t' : Fin (2 * q) ↦ P.edge t' = P.edge t
    have hFne : F.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let tMin := F.min' hFne
    have htMin_mem : tMin ∈ F := Finset.min'_mem F hFne
    have htMin_eq : P.edge tMin = P.edge t := (Finset.mem_filter.mp htMin_mem).2
    have htMin_lt : tMin < t := by
      rcases hnotF with ⟨t', ht'lt, ht'eq⟩
      exact lt_of_le_of_lt
        (Finset.min'_le F t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'eq⟩)) ht'lt
    have htMin_first : evenStepStatus P tMin = .first := by
      simp only [evenStepStatus]
      rw [ite_eq_left]
      intro s hs he'
      exact not_lt_of_ge (Finset.min'_le F s
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.trans htMin_eq⟩)) hs
    simp only [prevEdges, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨tMin, by simp [htMin_lt, htMin_first, htMin_eq]⟩
  have hinj : Function.Injective encode := by
    intro P₁ P₂ henc
    have hS0 : P₁.boundary ⟨0, by omega⟩ = P₂.boundary ⟨0, by omega⟩ :=
      congrArg Prod.fst henc
    have hcode : ∀ t, (encode P₁).2 t = (encode P₂).2 t :=
      fun t ↦ congrFun (congrArg Prod.snd henc) t
    have hind : ∀ k : ℕ, k ≤ 2 * q →
        (∀ t : Fin (2 * q), t.val < k →
          P₁.boundary t = P₂.boundary t ∧
          P₁.boundary (finRotate (2 * q) t) = P₂.boundary (finRotate (2 * q) t) ∧
          P₁.edge t = P₂.edge t ∧
          evenStepStatus P₁ t = evenStepStatus P₂ t) ∧
        (∀ hlt : k < 2 * q, P₁.boundary ⟨k, hlt⟩ = P₂.boundary ⟨k, hlt⟩) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨fun t ht ↦ (Nat.not_lt_zero _ ht).elim, fun _ ↦ hS0⟩
      | succ m ih =>
        obtain ⟨ih_prev, ih_cur⟩ := ih (by omega)
        have hltm : m < 2 * q := by omega
        let tm : Fin (2 * q) := ⟨m, hltm⟩
        have hSm : P₁.boundary tm = P₂.boundary tm := ih_cur hltm
        have hprev_eq : prevEdges P₁ tm = prevEdges P₂ tm := by
          simp only [prevEdges]
          refine List.filterMap_congr fun t' _ ↦ ?_
          by_cases hlt : t' < tm
          · have hprev := ih_prev t' hlt
            rw [hprev.2.2.1, hprev.2.2.2]
          · simp [hlt]
        have hcm := hcode tm
        have hstat : evenStepStatus P₁ tm = evenStepStatus P₂ tm := by
          dsimp only [encode] at hcm
          cases h1 : evenStepStatus P₁ tm <;> cases h2 : evenStepStatus P₂ tm <;>
            simp only [h1, h2] at hcm ⊢ <;> split_ifs at hcm
        have hedge : P₁.edge tm = P₂.edge tm := by
          dsimp only [encode] at hcm
          rw [← hstat] at hcm
          cases h1 : evenStepStatus P₁ tm
          · simp only [h1] at hcm
            have hinjN := NaiveStepCode.first.inj hcm
            have hnext : P₁.boundary (finRotate (2 * q) tm) =
                P₂.boundary (finRotate (2 * q) tm) := by
              have hhelper : ∀ {I₁ I₂ : SubsetIdx n ℓ} (_hI : I₁ = I₂)
                  {J₁ : {J : SubsetIdx n ℓ // (I₁.1 ∆ J.1).card = r}}
                  {J₂ : {J : SubsetIdx n ℓ // (I₂.1 ∆ J.1).card = r}},
                  neighEquiv I₁ J₁ = neighEquiv I₂ J₂ → J₁.1 = J₂.1 := by
                rintro I₁ _ rfl J₁ J₂ h
                exact congrArg Subtype.val ((neighEquiv I₁).injective h)
              exact hhelper hSm hinjN
            apply Subtype.ext
            change (P₁.boundary tm).1 ∆ (P₁.boundary (finRotate (2 * q) tm)).1 =
              (P₂.boundary tm).1 ∆ (P₂.boundary (finRotate (2 * q) tm)).1
            rw [hSm, hnext]
          · simp only [h1] at hcm
            have hmem1 : P₁.edge tm ∈ prevEdges P₁ tm := hmem_prev P₁ tm (by simp [h1])
            have hmem2 : P₂.edge tm ∈ prevEdges P₂ tm :=
              hmem_prev P₂ tm (by rw [← hstat]; simp [h1])
            have hlt1 : (prevEdges P₁ tm).idxOf (P₁.edge tm) < 2 * q :=
              lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem1) (hlen_prev P₁ tm)
            have hlt2 : (prevEdges P₂ tm).idxOf (P₂.edge tm) < 2 * q :=
              lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem2) (hlen_prev P₂ tm)
            rw [dite_eq_left hlt1, dite_eq_left hlt2] at hcm
            have hidx_eq : (prevEdges P₁ tm).idxOf (P₁.edge tm) =
                (prevEdges P₂ tm).idxOf (P₂.edge tm) :=
              congrArg Fin.val (NaiveStepCode.middle.inj hcm)
            rw [hprev_eq] at hidx_eq hmem1
            exact (List.idxOf_inj hmem1).mp hidx_eq
          · simp only [h1] at hcm
            have hmem1 : P₁.edge tm ∈ prevEdges P₁ tm := hmem_prev P₁ tm (by simp [h1])
            have hmem2 : P₂.edge tm ∈ prevEdges P₂ tm :=
              hmem_prev P₂ tm (by rw [← hstat]; simp [h1])
            have hlt1 : (prevEdges P₁ tm).idxOf (P₁.edge tm) < 2 * q :=
              lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem1) (hlen_prev P₁ tm)
            have hlt2 : (prevEdges P₂ tm).idxOf (P₂.edge tm) < 2 * q :=
              lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem2) (hlen_prev P₂ tm)
            rw [dite_eq_left hlt1, dite_eq_left hlt2] at hcm
            have hidx_eq : (prevEdges P₁ tm).idxOf (P₁.edge tm) =
                (prevEdges P₂ tm).idxOf (P₂.edge tm) :=
              congrArg Fin.val (NaiveStepCode.last.inj hcm)
            rw [hprev_eq] at hidx_eq hmem1
            exact (List.idxOf_inj hmem1).mp hidx_eq
        have hnext : P₁.boundary (finRotate (2 * q) tm) = P₂.boundary (finRotate (2 * q) tm) := by
          apply Subtype.ext
          have h1 : (P₁.boundary (finRotate (2 * q) tm)).1 =
              (P₁.boundary tm).1 ∆ (P₁.edge tm).1 := by
            change (P₁.boundary (finRotate (2 * q) tm)).1 =
              (P₁.boundary tm).1 ∆ ((P₁.boundary tm).1 ∆ (P₁.boundary (finRotate (2 * q) tm)).1)
            rw [symmDiff_symmDiff_cancel_left]
          have h2 : (P₂.boundary (finRotate (2 * q) tm)).1 =
              (P₂.boundary tm).1 ∆ (P₂.edge tm).1 := by
            change (P₂.boundary (finRotate (2 * q) tm)).1 =
              (P₂.boundary tm).1 ∆ ((P₂.boundary tm).1 ∆ (P₂.boundary (finRotate (2 * q) tm)).1)
            rw [symmDiff_symmDiff_cancel_left]
          rw [h1, h2, hSm, hedge]
        refine ⟨fun t ht ↦ ?_, fun hlt ↦ ?_⟩
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt' | heq'
          · exact ih_prev t hlt'
          · have hteq : t = tm := Fin.ext heq'
            rw [hteq]; exact ⟨hSm, hnext, hedge, hstat⟩
        · have hrot : finRotate (2 * q) tm = ⟨m + 1, hlt⟩ := by
            apply Fin.ext; rw [finRotate_val_of_lt (by change m + 1 < 2 * q; omega)]
          rw [← hrot]; exact hnext
    apply EvenTraceWalk.ext
    funext t
    exact ((hind (2 * q) le_rfl).1 t t.isLt).1
  have hprod_one : ∀ P : EvenTraceWalk n r ℓ q,
      (∏ t : Fin (2 * q), ψ ((encode P).2 t)) = 1 := by
    intro P
    have hval_t : ∀ t : Fin (2 * q), ψ ((encode P).2 t) =
        match evenStepStatus P t with
        | .first => Real.sqrt ((2 * q : ℝ) / (D : ℝ))
        | .middle => 1
        | .last => Real.sqrt ((D : ℝ) / (2 * q : ℝ)) := by
      intro t
      dsimp only [encode]
      cases evenStepStatus P t
      · rfl
      · dsimp only; split_ifs <;> rfl
      · dsimp only; split_ifs <;> rfl
    simp_rw [hval_t]
    let nF := (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .first).card
    let nL := (Finset.univ.filter fun t : Fin (2 * q) ↦ evenStepStatus P t = .last).card
    have hFL : nF = nL := evenTraceWalk_card_first_eq_card_last P
    have hsplit : (∏ t : Fin (2 * q),
        match evenStepStatus P t with
        | .first => Real.sqrt ((2 * q : ℝ) / (D : ℝ))
        | .middle => 1
        | .last => Real.sqrt ((D : ℝ) / (2 * q : ℝ))) =
        Real.sqrt ((2 * q : ℝ) / (D : ℝ)) ^ nF * Real.sqrt ((D : ℝ) / (2 * q : ℝ)) ^ nL := by
      have h1 : ∀ t : Fin (2 * q),
          (match evenStepStatus P t with
          | .first => Real.sqrt ((2 * q : ℝ) / (D : ℝ))
          | .middle => 1
          | .last => Real.sqrt ((D : ℝ) / (2 * q : ℝ))) =
          (if evenStepStatus P t = .first then Real.sqrt ((2 * q : ℝ) / (D : ℝ)) else 1) *
          (if evenStepStatus P t = .last then Real.sqrt ((D : ℝ) / (2 * q : ℝ)) else 1) := by
        intro t; cases evenStepStatus P t <;> simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      dsimp only [nF, nL]
    rw [hsplit, ← hFL, ← mul_pow, ← Real.sqrt_mul (by positivity)]
    have hcancel : (2 * q : ℝ) / (D : ℝ) * ((D : ℝ) / (2 * q : ℝ)) = 1 := by
      field_simp [hDpos.ne', h2qpos.ne']
    rw [hcancel, Real.sqrt_one, one_pow]
  calc ((Fintype.card (EvenTraceWalk n r ℓ q) : ℕ) : ℝ)
      = ∑ P : EvenTraceWalk n r ℓ q, (1 : ℝ) := by simp
    _ = ∑ P : EvenTraceWalk n r ℓ q, ∏ t : Fin (2 * q), ψ ((encode P).2 t) :=
        Finset.sum_congr rfl fun P _ ↦ (hprod_one P).symm
    _ ≤ ∑ x : SubsetIdx n ℓ × (Fin (2 * q) → NaiveStepCode D q),
          ∏ t : Fin (2 * q), ψ (x.2 t) := by
        rw [← Finset.sum_image (f := fun x ↦ ∏ t : Fin (2 * q), ψ (x.2 t)) (g := encode)
          (fun _ _ _ _ h ↦ hinj h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ ↦ Finset.prod_nonneg fun t _ ↦ hψ_nonneg _)
    _ = (n.choose ℓ : ℝ) * (∑ c : NaiveStepCode D q, ψ c) ^ (2 * q) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul,
          ← Fintype.prod_sum, Finset.prod_const, Fintype.card_fin]
    _ = (n.choose ℓ : ℝ) *
          (2 * Real.sqrt ((D : ℝ) * (2 * q : ℝ)) + (2 * q : ℝ)) ^ (2 * q) := by
        rw [hψ_sum]

/-- **Folklore Rademacher spectral norm bound** (`Claim 2.5` / `claim:naive-bound-log`,
`main.tex:624-683`): for any even `r`, `ℓ, q ≥ 1`, assuming `2 * q ≤ D` where
`D = choose (n - ℓ) (r / 2) * choose ℓ (r / 2)`,
`P[‖M_ℓ(G)‖_{sp} ≥ 6 · √(D · 2q)] ≤ choose n ℓ / 4^q`. -/
theorem claim_naive_bound_log {n r ℓ q : ℕ} (hr : Even r) (hq : 1 ≤ q)
    (hD : 2 * q ≤ (n - ℓ).choose (r / 2) * ℓ.choose (r / 2)) :
    let D := (n - ℓ).choose (r / 2) * ℓ.choose (r / 2)
    (rademacherTensorMeasure n r).real
      {G | 6 * Real.sqrt ((D : ℝ) * (2 * q : ℝ)) ≤
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} ≤
      (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) := by
  intro D
  have h2q_pos : (0 : ℝ) < (2 * q : ℝ) := by positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by omega
    exact_mod_cast this
  have hB_pos : 0 < 6 * Real.sqrt ((D : ℝ) * (2 * q : ℝ)) := by positivity
  have hint : Integrable (fun G : SymTensor n r ↦ (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace)
      (rademacherTensorMeasure n r) := by
    have h2q : 2 * q ≠ 0 := by omega
    simp_rw [Matrix.trace_pow_eq_sum_prod _ h2q]
    refine MeasureTheory.integrable_finsetSum _ fun w _ ↦ ?_
    by_cases hw : ∀ t : Fin (2 * q), ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = r
    · have hfun : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t))) =
          fun G : SymTensor n r ↦
            ∏ t : Fin (2 * q), G ⟨(w t).1 ∆ (w (finRotate (2 * q) t)).1, hw t⟩ := by
        ext G; refine Finset.prod_congr rfl fun t _ ↦ by
          rw [kikuchiMatrixEven_apply, dite_eq_left (hw t)]
      rw [hfun]
      exact integrable_prod_pi
        (fun _ m _ ↦ TauCeti.Probability.integrable_pow_rademacherMeasure m) _
    · have hfun : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiMatrixEven n r ℓ G (w t) (w (finRotate (2 * q) t))) = 0 := by
        ext G; push Not at hw; rcases hw with ⟨t, ht⟩
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by
          rw [kikuchiMatrixEven_apply, dite_eq_right ht])
      rw [hfun]; exact integrable_zero _ _ _
  have hmarkov := measureReal_spectralNorm_ge_le_of_trace_bound
    (kikuchiMatrixEven_isHermitian n r ℓ) hq hint hB_pos
  have htrace := even_folklore_trace_bound (n := n) (r := r) (ℓ := ℓ) (q := q) hr hq
  have hstep : 2 * Real.sqrt ((D : ℝ) * (2 * q : ℝ)) + (2 * q : ℝ) ≤
      3 * Real.sqrt ((D : ℝ) * (2 * q : ℝ)) := by
    have h2q_le : (2 * q : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hsq : (2 * q : ℝ) ≤ Real.sqrt ((D : ℝ) * (2 * q : ℝ)) := by
      calc (2 * q : ℝ) = Real.sqrt ((2 * q : ℝ) * (2 * q : ℝ)) :=
            (Real.sqrt_mul_self h2q_pos.le).symm
        _ ≤ Real.sqrt ((D : ℝ) * (2 * q : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h2q_le h2q_pos.le)
    linarith
  have hpow : (2 * Real.sqrt ((D : ℝ) * (2 * q : ℝ)) + (2 * q : ℝ)) ^ (2 * q) ≤
      (3 * Real.sqrt ((D : ℝ) * (2 * q : ℝ))) ^ (2 * q) :=
    pow_le_pow_left₀ (by positivity) hstep (2 * q)
  calc (rademacherTensorMeasure n r).real
        {G | 6 * Real.sqrt ((D : ℝ) * (2 * q : ℝ)) ≤
          matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)}
      ≤ (∫ G, (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace ∂(rademacherTensorMeasure n r)) /
          (6 * Real.sqrt ((D : ℝ) * (2 * q : ℝ))) ^ (2 * q) := hmarkov
    _ ≤ ((n.choose ℓ : ℝ) * (3 * Real.sqrt ((D : ℝ) * (2 * q : ℝ))) ^ (2 * q)) /
          (6 * Real.sqrt ((D : ℝ) * (2 * q : ℝ))) ^ (2 * q) := by
        gcongr; exact htrace.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ = (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) := by
        have h6 : 6 * Real.sqrt ((D : ℝ) * (2 * q : ℝ)) =
            2 * (3 * Real.sqrt ((D : ℝ) * (2 * q : ℝ))) := by ring
        rw [h6, mul_pow (2 : ℝ), mul_div_mul_right _ _ (by positivity)]

end FolkloreRademacherBound

end Papers.arxiv_2510_03061
