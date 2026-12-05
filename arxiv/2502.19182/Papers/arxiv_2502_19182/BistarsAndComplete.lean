module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S,
   "Erd\H{o}s Conjecture and AR-Labeling", arXiv:2502.19182 (v1), https://arxiv.org/abs/2502.19182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19182.Bounds
public import PaperLib.Combinatorics.Caterpillar.Basic

import PaperLib.Combinatorics.Additive.SumDistinctBitmask
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# $AR$-Labelings of Bistars and Complete Graphs

Formalizes the characterizations of $AR$-graphs among symmetric bistars $B_{n,n}$ and complete
graphs $K_n$ from Section 3 of Arun J Manattu and Aparna Lakshmanan S,
*Erdős Conjecture and $AR$-Labeling* (`arXiv:2502.19182v1`):

* `card_edgeFinset_doubleStar`, `maxDegree_doubleStar_self`, `isARGraph_doubleStar_self_iff`:
  a symmetric bistar $B_{n,n}$ (`SimpleGraph.doubleStar n n`) is an $AR$-graph iff `n ≤ 2`.
* `arIndex_doubleStar_three`, `isAlmostARGraph_doubleStar_three`:
  $ARI(B_{3,3}) = 8 = m(B_{3,3}) + 1$, so $B_{3,3}$ is an almost $AR$-graph.
* `card_edgeFinset_completeGraph`, `maxDegree_completeGraph`, `isARGraph_completeGraph_iff`,
  `isARGraph_completeGraph_iff_card`:
  a complete graph $K_n$ (`completeGraph (Fin n)` / `completeGraph V`) is an $AR$-graph iff
  `n ≤ 5`.
-/

public section

namespace Papers.arxiv_2502_19182

open SimpleGraph Finset

section Bistars

/-- Number of edges of `SimpleGraph.doubleStar m n` is `m + n + 1`. -/
theorem card_edgeFinset_doubleStar (m n : ℕ)
    [inst : Fintype (SimpleGraph.doubleStar m n).edgeSet] :
    (SimpleGraph.doubleStar m n).edgeFinset.card = m + n + 1 := by
  have hsum := (SimpleGraph.doubleStar m n).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option,
    SimpleGraph.degree_doubleStar_inl_none, SimpleGraph.degree_doubleStar_inr_none] at hsum
  simp only [SimpleGraph.degree_doubleStar_inl_some, SimpleGraph.degree_doubleStar_inr_some,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  clear inst
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

/-- Maximum degree of `SimpleGraph.doubleStar n n` is `n + 1`. -/
theorem maxDegree_doubleStar_self (n : ℕ)
    [DecidableRel (SimpleGraph.doubleStar n n).Adj] :
    (SimpleGraph.doubleStar n n).maxDegree = n + 1 := by
  classical
  have hdeg_c : (SimpleGraph.doubleStar n n).degree (.inl none) = n + 1 := by
    convert SimpleGraph.degree_doubleStar_inl_none n n
  apply le_antisymm
  · refine (SimpleGraph.doubleStar n n).maxDegree_le_of_forall_degree_le (n + 1) fun v ↦ ?_
    rcases v with (_ | i) | (_ | j)
    · exact hdeg_c.le
    · have h : (SimpleGraph.doubleStar n n).degree (.inl (some i)) = 1 := by
        convert SimpleGraph.degree_doubleStar_inl_some n n i
      omega
    · have h : (SimpleGraph.doubleStar n n).degree (.inr none) = n + 1 := by
        convert SimpleGraph.degree_doubleStar_inr_none n n
      omega
    · have h : (SimpleGraph.doubleStar n n).degree (.inr (some j)) = 1 := by
        convert SimpleGraph.degree_doubleStar_inr_some n n j
      omega
  · have hle := (SimpleGraph.doubleStar n n).degree_le_maxDegree (.inl none)
    rw [hdeg_c] at hle
    exact hle

private def doubleStarWeight {m n : ℕ} (l : Fin m → ℕ) (b : ℕ) (r : Fin n → ℕ) :
    Option (Fin m) ⊕ Option (Fin n) → Option (Fin m) ⊕ Option (Fin n) → ℕ
  | .inl none, .inl (some i) | .inl (some i), .inl none => l i
  | .inl none, .inr none | .inr none, .inl none => b
  | .inr none, .inr (some j) | .inr (some j), .inr none => r j
  | _, _ => 0

private lemma doubleStarWeight_symm {m n : ℕ} (l : Fin m → ℕ) (b : ℕ) (r : Fin n → ℕ)
    (u v : Option (Fin m) ⊕ Option (Fin n)) :
    doubleStarWeight l b r u v = doubleStarWeight l b r v u := by
  rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j') <;> rfl

private def doubleStarLabeling {m n : ℕ} (l : Fin m → ℕ) (b : ℕ) (r : Fin n → ℕ) :
    (SimpleGraph.doubleStar m n).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun u v _ ↦ doubleStarWeight l b r u v)
    (fun u v _ ↦ doubleStarWeight_symm l b r v u)

private lemma doubleStarLabeling_apply_eq {m n : ℕ} (l : Fin m → ℕ) (b : ℕ) (r : Fin n → ℕ)
    (e : (SimpleGraph.doubleStar m n).edgeSet) {u v : Option (Fin m) ⊕ Option (Fin n)}
    (h : e.1 = s(u, v)) :
    doubleStarLabeling l b r e = doubleStarWeight l b r u v := by
  rcases e with ⟨s, hs⟩
  dsimp at h
  subst h
  rw [← EdgeLabeling.get_eq (doubleStarLabeling l b r) u v
      ((SimpleGraph.doubleStar m n).mem_edgeSet.1 hs),
    doubleStarLabeling, EdgeLabeling.get_mk]

private lemma doubleStar_edge_cases {m n : ℕ} (e : (SimpleGraph.doubleStar m n).edgeSet) :
    (∃ i : Fin m, e.1 = s(.inl none, .inl (some i))) ∨
      e.1 = s(.inl none, .inr none) ∨
      (∃ j : Fin n, e.1 = s(.inr none, .inr (some j))) := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j')
  · simp at huv
  · exact Or.inl ⟨i', rfl⟩
  · exact Or.inr (Or.inl rfl)
  · simp at huv
  · exact Or.inl ⟨i, Sym2.eq_swap⟩
  · simp at huv
  · simp at huv
  · simp at huv
  · exact Or.inr (Or.inl Sym2.eq_swap)
  · simp at huv
  · simp at huv
  · exact Or.inr (Or.inr ⟨j', rfl⟩)
  · simp at huv
  · simp at huv
  · exact Or.inr (Or.inr ⟨j, Sym2.eq_swap⟩)
  · simp at huv

private lemma image_incidentEdges_doubleStar_inl_none {m n : ℕ}
    [Fintype (SimpleGraph.doubleStar m n).edgeSet]
    (l : Fin m → ℕ) (b : ℕ) (r : Fin n → ℕ) :
    (incidentEdges (SimpleGraph.doubleStar m n) (.inl none)).image
      (fun e ↦ doubleStarLabeling l b r e) =
      (b :: (List.finRange m).map l).toFinset := by
  ext x
  simp only [Finset.mem_image, mem_incidentEdges, List.mem_toFinset, List.mem_cons,
    List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases doubleStar_edge_cases e with ⟨i, h⟩ | h | ⟨j, h⟩
    · right
      refine ⟨i, ?_⟩
      simpa [doubleStarWeight] using (doubleStarLabeling_apply_eq l b r e h).symm
    · left
      simpa [doubleStarWeight] using doubleStarLabeling_apply_eq l b r e h
    · rw [h] at he
      simp at he
  · rintro (hx | ⟨i, rfl⟩)
    · rw [hx]
      refine ⟨⟨s(.inl none, .inr none), ⟨rfl, rfl⟩⟩, Sym2.mem_mk_left _ _, ?_⟩
      exact doubleStarLabeling_apply_eq l b r ⟨s(.inl none, .inr none), ⟨rfl, rfl⟩⟩ rfl
    · refine ⟨⟨s(.inl none, .inl (some i)), Or.inl ⟨rfl, by simp⟩⟩,
        Sym2.mem_mk_left _ _, ?_⟩
      exact doubleStarLabeling_apply_eq l b r
        ⟨s(.inl none, .inl (some i)), Or.inl ⟨rfl, by simp⟩⟩ rfl

private lemma image_incidentEdges_doubleStar_inr_none {m n : ℕ}
    [Fintype (SimpleGraph.doubleStar m n).edgeSet]
    (l : Fin m → ℕ) (b : ℕ) (r : Fin n → ℕ) :
    (incidentEdges (SimpleGraph.doubleStar m n) (.inr none)).image
      (fun e ↦ doubleStarLabeling l b r e) =
      (b :: (List.finRange n).map r).toFinset := by
  ext x
  simp only [Finset.mem_image, mem_incidentEdges, List.mem_toFinset, List.mem_cons,
    List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases doubleStar_edge_cases e with ⟨i, h⟩ | h | ⟨j, h⟩
    · rw [h] at he
      simp at he
    · left
      simpa [doubleStarWeight] using doubleStarLabeling_apply_eq l b r e h
    · right
      refine ⟨j, ?_⟩
      simpa [doubleStarWeight] using (doubleStarLabeling_apply_eq l b r e h).symm
  · rintro (hx | ⟨j, rfl⟩)
    · rw [hx]
      refine ⟨⟨s(.inl none, .inr none), ⟨rfl, rfl⟩⟩, Sym2.mem_mk_right _ _, ?_⟩
      exact doubleStarLabeling_apply_eq l b r ⟨s(.inl none, .inr none), ⟨rfl, rfl⟩⟩ rfl
    · refine ⟨⟨s(.inr none, .inr (some j)), Or.inl ⟨rfl, by simp⟩⟩,
        Sym2.mem_mk_left _ _, ?_⟩
      exact doubleStarLabeling_apply_eq l b r
        ⟨s(.inr none, .inr (some j)), Or.inl ⟨rfl, by simp⟩⟩ rfl

private lemma image_incidentEdges_doubleStar_inl_some {m n : ℕ}
    [Fintype (SimpleGraph.doubleStar m n).edgeSet]
    (l : Fin m → ℕ) (b : ℕ) (r : Fin n → ℕ) (i : Fin m) :
    (incidentEdges (SimpleGraph.doubleStar m n) (.inl (some i))).image
      (fun e ↦ doubleStarLabeling l b r e) = {l i} := by
  ext x
  simp only [Finset.mem_image, mem_incidentEdges, Finset.mem_singleton]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases doubleStar_edge_cases e with ⟨i', h⟩ | h | ⟨j, h⟩
    · rw [h] at he
      have hii' : i = i' := by simpa [Sym2.mem_iff] using he
      subst hii'
      exact doubleStarLabeling_apply_eq l b r e h
    · rw [h] at he
      simp at he
    · rw [h] at he
      simp at he
  · rintro rfl
    refine ⟨⟨s(.inl none, .inl (some i)), Or.inl ⟨rfl, by simp⟩⟩,
      Sym2.mem_mk_right _ _, ?_⟩
    exact doubleStarLabeling_apply_eq l b r
      ⟨s(.inl none, .inl (some i)), Or.inl ⟨rfl, by simp⟩⟩ rfl

private lemma image_incidentEdges_doubleStar_inr_some {m n : ℕ}
    [Fintype (SimpleGraph.doubleStar m n).edgeSet]
    (l : Fin m → ℕ) (b : ℕ) (r : Fin n → ℕ) (j : Fin n) :
    (incidentEdges (SimpleGraph.doubleStar m n) (.inr (some j))).image
      (fun e ↦ doubleStarLabeling l b r e) = {r j} := by
  ext x
  simp only [Finset.mem_image, mem_incidentEdges, Finset.mem_singleton]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases doubleStar_edge_cases e with ⟨i, h⟩ | h | ⟨j', h⟩
    · rw [h] at he
      simp at he
    · rw [h] at he
      simp at he
    · rw [h] at he
      have hjj' : j = j' := by simpa [Sym2.mem_iff] using he
      subst hjj'
      exact doubleStarLabeling_apply_eq l b r e h
  · rintro rfl
    refine ⟨⟨s(.inr none, .inr (some j)), Or.inl ⟨rfl, by simp⟩⟩,
      Sym2.mem_mk_right _ _, ?_⟩
    exact doubleStarLabeling_apply_eq l b r
      ⟨s(.inr none, .inr (some j)), Or.inl ⟨rfl, by simp⟩⟩ rfl

private lemma isKBoundedARLabeling_doubleStar {m n k : ℕ}
    [Fintype (SimpleGraph.doubleStar m n).edgeSet]
    (l : Fin m → ℕ) (b : ℕ) (r : Fin n → ℕ)
    (hl_inj : Function.Injective l) (hr_inj : Function.Injective r)
    (hlb : ∀ i, l i ≠ b) (hrb : ∀ j, r j ≠ b) (hlr : ∀ i j, l i ≠ r j)
    (hb : 1 ≤ b ∧ b ≤ k) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ k) (hr : ∀ j, 1 ≤ r j ∧ r j ≤ k)
    (hchkL : Nat.checkListSD 1 (b :: (List.finRange m).map l) = true)
    (hchkR : Nat.checkListSD 1 (b :: (List.finRange n).map r) = true) :
    IsKBoundedARLabeling (SimpleGraph.doubleStar m n) k (doubleStarLabeling l b r) := by
  have hval : ∀ e : (SimpleGraph.doubleStar m n).edgeSet,
      (∃ i, e.1 = s(.inl none, .inl (some i)) ∧ doubleStarLabeling l b r e = l i) ∨
      (e.1 = s(.inl none, .inr none) ∧ doubleStarLabeling l b r e = b) ∨
      (∃ j, e.1 = s(.inr none, .inr (some j)) ∧ doubleStarLabeling l b r e = r j) := by
    intro e
    rcases doubleStar_edge_cases e with ⟨i, h⟩ | h | ⟨j, h⟩
    · exact Or.inl ⟨i, h, doubleStarLabeling_apply_eq l b r e h⟩
    · exact Or.inr (Or.inl ⟨h, doubleStarLabeling_apply_eq l b r e h⟩)
    · exact Or.inr (Or.inr ⟨j, h, doubleStarLabeling_apply_eq l b r e h⟩)
  have hinj : Function.Injective (doubleStarLabeling l b r) := by
    intro e₁ e₂ heq
    rcases hval e₁ with ⟨i₁, h₁, hv₁⟩ | ⟨h₁, hv₁⟩ | ⟨j₁, h₁, hv₁⟩ <;>
      rcases hval e₂ with ⟨i₂, h₂, hv₂⟩ | ⟨h₂, hv₂⟩ | ⟨j₂, h₂, hv₂⟩
    · rw [hv₁, hv₂] at heq
      have hi : i₁ = i₂ := hl_inj heq
      exact Subtype.ext (h₁.trans (hi ▸ h₂.symm))
    · rw [hv₁, hv₂] at heq; exact absurd heq (hlb i₁)
    · rw [hv₁, hv₂] at heq; exact absurd heq (hlr i₁ j₂)
    · rw [hv₁, hv₂] at heq; exact absurd heq.symm (hlb i₂)
    · exact Subtype.ext (h₁.trans h₂.symm)
    · rw [hv₁, hv₂] at heq; exact absurd heq.symm (hrb j₂)
    · rw [hv₁, hv₂] at heq; exact absurd heq.symm (hlr i₂ j₁)
    · rw [hv₁, hv₂] at heq; exact absurd heq (hrb j₁)
    · rw [hv₁, hv₂] at heq
      have hj : j₁ = j₂ := hr_inj heq
      exact Subtype.ext (h₁.trans (hj ▸ h₂.symm))
  refine ⟨⟨hinj, fun v ↦ ?_⟩, fun e ↦ ?_⟩
  · refine isARVertex_of_injOn_of_hasDistinctSubsetSums hinj.injOn ?_
    rcases v with (_ | i) | (_ | j)
    · rw [image_incidentEdges_doubleStar_inl_none]
      exact (Nat.hasDistinctSubsetSums_of_checkListSD hchkL).1
    · rw [image_incidentEdges_doubleStar_inl_some]
      exact Finset.hasDistinctSubsetSums_singleton.2 (by have := (hl i).1; omega)
    · rw [image_incidentEdges_doubleStar_inr_none]
      exact (Nat.hasDistinctSubsetSums_of_checkListSD hchkR).1
    · rw [image_incidentEdges_doubleStar_inr_some]
      exact Finset.hasDistinctSubsetSums_singleton.2 (by have := (hr j).1; omega)
  · rcases hval e with ⟨i, _, hv⟩ | ⟨_, hv⟩ | ⟨j, _, hv⟩
    · rw [hv]; exact hl i
    · rw [hv]; exact hb
    · rw [hv]; exact hr j

private lemma two_mul_add_one_lt_esSeq_succ {n : ℕ} (hn : 7 ≤ n) :
    2 * n + 1 < Nat.esSeq (n + 1) := by
  have hexp : ∀ k, 7 ≤ k → (k + 1) * (2 * k + 1) + 1 < 2 ^ (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hquad : (m + 1 + 1) * (2 * (m + 1) + 1) + 1 ≤
          2 * ((m + 1) * (2 * m + 1) + 1) := by
        nlinarith
      calc
        (m + 1 + 1) * (2 * (m + 1) + 1) + 1
            ≤ 2 * ((m + 1) * (2 * m + 1) + 1) := hquad
        _ < 2 * 2 ^ (m + 1) := by omega
        _ = 2 ^ (m + 1 + 1) := by ring
  have h1 := hexp n hn
  have h2 := Nat.two_pow_sub_one_le_mul_esSeq (n + 1)
  have hmul : (n + 1) * (2 * n + 1) < (n + 1) * Nat.esSeq (n + 1) := by omega
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma not_isARGraph_doubleStar_three :
    ¬ IsARGraph (SimpleGraph.doubleStar 3 3) := by
  rintro ⟨f, hf, hbound⟩
  have hm : (SimpleGraph.doubleStar 3 3).edgeFinset.card = 7 :=
    card_edgeFinset_doubleStar 3 3
  rw [hm] at hbound
  let al := (incidentEdges (SimpleGraph.doubleStar 3 3) (.inl none)).image (fun e ↦ f e)
  let ar := (incidentEdges (SimpleGraph.doubleStar 3 3) (.inr none)).image (fun e ↦ f e)
  have hal_sub : al ⊆ Finset.Icc 1 7 := fun x hx ↦ by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_Icc.2 (hbound e)
  have har_sub : ar ⊆ Finset.Icc 1 7 := fun x hx ↦ by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_Icc.2 (hbound e)
  have hal_card : al.card = 4 := by
    rw [Finset.card_image_of_injOn hf.1.injOn, card_incidentEdges_eq_degree]
    convert SimpleGraph.degree_doubleStar_inl_none 3 3
  have har_card : ar.card = 4 := by
    rw [Finset.card_image_of_injOn hf.1.injOn, card_incidentEdges_eq_degree]
    convert SimpleGraph.degree_doubleStar_inr_none 3 3
  have hal_eq : al = {3, 5, 6, 7} :=
    Nat.eq_3567_of_hasDistinctSubsetSums_Icc_seven hal_sub hal_card
      (hf.2 (.inl none)).hasDistinctSubsetSums_image
  have har_eq : ar = {3, 5, 6, 7} :=
    Nat.eq_3567_of_hasDistinctSubsetSums_Icc_seven har_sub har_card
      (hf.2 (.inr none)).hasDistinctSubsetSums_image
  let e0 : (SimpleGraph.doubleStar 3 3).edgeSet :=
    ⟨s(.inl none, .inl (some 0)), Or.inl ⟨rfl, by simp⟩⟩
  have he0_l : e0 ∈ incidentEdges (SimpleGraph.doubleStar 3 3) (.inl none) :=
    mem_incidentEdges.2 (Sym2.mem_mk_left _ _)
  have hmem_ar : f e0 ∈ ar := by
    rw [har_eq, ← hal_eq]
    exact Finset.mem_image_of_mem _ he0_l
  obtain ⟨e', he', heq⟩ := Finset.mem_image.1 hmem_ar
  have he_eq : e' = e0 := hf.1 heq
  rw [he_eq] at he'
  have hcontra := mem_incidentEdges.1 he'
  simp [e0] at hcontra

/-- A symmetric bistar $B_{n,n}$ (`SimpleGraph.doubleStar n n`) is an $AR$-graph if and only if
`n ≤ 2`. -/
theorem isARGraph_doubleStar_self_iff (n : ℕ)
    [Fintype (SimpleGraph.doubleStar n n).edgeSet] :
    IsARGraph (SimpleGraph.doubleStar n n) ↔ n ≤ 2 := by
  constructor
  · intro hAR
    by_contra! hgt
    rcases eq_or_lt_of_le (by omega : 3 ≤ n) with rfl | h4
    · exact absurd (by convert hAR) not_isARGraph_doubleStar_three
    · have hm : (SimpleGraph.doubleStar n n).edgeFinset.card = 2 * n + 1 := by
        rw [card_edgeFinset_doubleStar]; omega
      have hlt : (SimpleGraph.doubleStar n n).edgeFinset.card <
          Nat.esSeq (SimpleGraph.doubleStar n n).maxDegree := by
        rw [hm, maxDegree_doubleStar_self]
        by_cases h7 : 7 ≤ n
        · exact two_mul_add_one_lt_esSeq_succ h7
        · interval_cases n
          · simp [Nat.esSeq_five]
          · simp [Nat.esSeq_six]
          · simp [Nat.esSeq_seven]
      exact not_isARGraph_of_card_edgeFinset_lt_esSeq_maxDegree _ hlt hAR
  · intro hn
    interval_cases n
    · refine isARGraph_of_card_edgeFinset_le_two _ ?_
      rw [card_edgeFinset_doubleStar]
      decide
    · refine ⟨doubleStarLabeling ![1] 2 ![3], ?_⟩
      rw [card_edgeFinset_doubleStar]
      refine isKBoundedARLabeling_doubleStar ![1] 2 ![3] (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · decide
      · decide
    · refine ⟨doubleStarLabeling ![1, 2] 4 ![3, 5], ?_⟩
      rw [card_edgeFinset_doubleStar]
      refine isKBoundedARLabeling_doubleStar ![1, 2] 4 ![3, 5] (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_
      · decide
      · decide

/-- Exact $AR$-index `ARI(B_{3,3}) = 8`. -/
theorem arIndex_doubleStar_three : arIndex (SimpleGraph.doubleStar 3 3) = 8 := by
  have hle : arIndex (SimpleGraph.doubleStar 3 3) ≤ 8 := by
    refine arIndex_le (f := doubleStarLabeling ![1, 2, 4] 8 ![3, 6, 7]) ?_
    exact isKBoundedARLabeling_doubleStar ![1, 2, 4] 8 ![3, 6, 7]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hge : 7 ≤ arIndex (SimpleGraph.doubleStar 3 3) := by
    simpa [card_edgeFinset_doubleStar] using
      card_edgeFinset_le_arIndex (SimpleGraph.doubleStar 3 3)
  have hne : arIndex (SimpleGraph.doubleStar 3 3) ≠ 7 := by
    intro h7
    have hAR : IsARGraph (SimpleGraph.doubleStar 3 3) := by
      rw [isARGraph_iff_arIndex_eq, card_edgeFinset_doubleStar]
      exact h7
    exact not_isARGraph_doubleStar_three hAR
  omega

/-- The symmetric bistar $B_{3,3}$ is an almost $AR$-graph (`ARI(B_{3,3}) = m(B_{3,3}) + 1`). -/
theorem isAlmostARGraph_doubleStar_three : IsAlmostARGraph (SimpleGraph.doubleStar 3 3) := by
  rw [isAlmostARGraph_iff, arIndex_doubleStar_three, card_edgeFinset_doubleStar]

end Bistars

section CompleteGraphs

private lemma degree_completeGraph_fin (n : ℕ) [DecidableRel (completeGraph (Fin n)).Adj]
    (v : Fin n) : (completeGraph (Fin n)).degree v = n - 1 := by
  classical
  have hset : (completeGraph (Fin n)).neighborSet v = ({v} : Set (Fin n))ᶜ := by
    ext w
    simp [ne_comm]
  rw [← SimpleGraph.ncard_neighborSet, hset, Set.ncard_compl, Set.ncard_singleton,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Number of edges of `completeGraph (Fin n)` is `n * (n - 1) / 2`. -/
theorem card_edgeFinset_completeGraph (n : ℕ)
    [inst : Fintype (completeGraph (Fin n)).edgeSet] :
    (completeGraph (Fin n)).edgeFinset.card = n * (n - 1) / 2 := by
  have hsum := (completeGraph (Fin n)).sum_degrees_eq_twice_card_edges
  simp only [degree_completeGraph_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  have hdiv : n * (n - 1) = 2 * (n * (n - 1) / 2) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · ring_nf; omega
    · cases k with
      | zero => simp
      | succ k =>
        have h : (2 * (k + 1) + 1) * (2 * (k + 1)) = 2 * ((2 * (k + 1) + 1) * (k + 1)) := by
          ring
        have h' : (2 * (k + 1) + 1) * (2 * (k + 1)) / 2 = (2 * (k + 1) + 1) * (k + 1) := by
          omega
        omega
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  clear inst
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

/-- Maximum degree of `completeGraph (Fin n)` is `n - 1`. -/
theorem maxDegree_completeGraph (n : ℕ)
    [DecidableRel (completeGraph (Fin n)).Adj] :
    (completeGraph (Fin n)).maxDegree = n - 1 := by
  cases n with
  | zero =>
    exact Nat.eq_zero_of_le_zero
      ((completeGraph (Fin 0)).maxDegree_le_of_forall_degree_le 0 fun v ↦ v.elim0)
  | succ m =>
    apply le_antisymm
    · refine (completeGraph (Fin (m + 1))).maxDegree_le_of_forall_degree_le m fun v ↦ ?_
      rw [degree_completeGraph_fin]
      omega
    · have hle := (completeGraph (Fin (m + 1))).degree_le_maxDegree 0
      rw [degree_completeGraph_fin] at hle
      exact hle

private def completeEdgeLabeling {n : ℕ} (lbl : Fin n → Fin n → ℕ)
    (hsymm : ∀ a b, lbl a b = lbl b a) :
    (completeGraph (Fin n)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun x y _ ↦ lbl x y) (fun x y _ ↦ hsymm y x)

private lemma completeEdgeLabeling_apply_eq {n : ℕ} (lbl : Fin n → Fin n → ℕ)
    (hsymm : ∀ a b, lbl a b = lbl b a) (e : (completeGraph (Fin n)).edgeSet)
    {x y : Fin n} (h : e.1 = s(x, y)) :
    completeEdgeLabeling lbl hsymm e = lbl x y := by
  rcases e with ⟨s, hs⟩
  dsimp at h
  subst h
  rw [← EdgeLabeling.get_eq (completeEdgeLabeling lbl hsymm) x y
      ((completeGraph (Fin n)).mem_edgeSet.1 hs),
    completeEdgeLabeling, EdgeLabeling.get_mk]

private lemma image_incidentEdges_completeGraph_eq {n : ℕ}
    [Fintype (completeGraph (Fin n)).edgeSet]
    (lbl : Fin n → Fin n → ℕ) (hsymm : ∀ a b, lbl a b = lbl b a) (v : Fin n) :
    (incidentEdges (completeGraph (Fin n)) v).image (fun e ↦ completeEdgeLabeling lbl hsymm e) =
      (((List.finRange n).filter (fun w ↦ decide (w ≠ v))).map (lbl v)).toFinset := by
  ext x
  simp only [Finset.mem_image, mem_incidentEdges, List.mem_toFinset, List.mem_map,
    List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨e, hv, rfl⟩
    rcases e with ⟨s, hs⟩
    obtain ⟨a, b⟩ := s
    have hab : a ≠ b := hs
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · refine ⟨b, hab.symm, ?_⟩
      exact (completeEdgeLabeling_apply_eq lbl hsymm ⟨s(v, b), hs⟩ rfl).symm
    · refine ⟨a, hab, ?_⟩
      exact (completeEdgeLabeling_apply_eq lbl hsymm ⟨s(a, v), hs⟩ Sym2.eq_swap).symm
  · rintro ⟨w, hwnv, rfl⟩
    refine ⟨⟨s(v, w), hwnv.symm⟩, Sym2.mem_mk_left _ _, ?_⟩
    exact completeEdgeLabeling_apply_eq lbl hsymm _ rfl

private lemma isKBoundedARLabeling_completeGraph_of_lbl {n k : ℕ}
    [Fintype (completeGraph (Fin n)).edgeSet]
    (lbl : Fin n → Fin n → ℕ) (hsymm : ∀ a b, lbl a b = lbl b a)
    (hinj : ∀ a b c d : Fin n, a < b → c < d → lbl a b = lbl c d → a = c ∧ b = d)
    (hbnd : ∀ a b : Fin n, a < b → 1 ≤ lbl a b ∧ lbl a b ≤ k)
    (hchk : ∀ v : Fin n,
      Nat.checkListSD 1 (((List.finRange n).filter (fun w ↦ decide (w ≠ v))).map (lbl v)) =
        true) :
    IsKBoundedARLabeling (completeGraph (Fin n)) k (completeEdgeLabeling lbl hsymm) := by
  have hnorm : ∀ e : (completeGraph (Fin n)).edgeSet,
      ∃ a b : Fin n, a < b ∧ e.1 = s(a, b) ∧ completeEdgeLabeling lbl hsymm e = lbl a b := by
    intro e
    rcases e with ⟨s, hs⟩
    obtain ⟨x, y⟩ := s
    have hne : x ≠ y := hs
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact ⟨x, y, hlt, rfl, completeEdgeLabeling_apply_eq lbl hsymm ⟨s(x, y), hs⟩ rfl⟩
    · exact absurd heq hne
    · exact ⟨y, x, hgt, Sym2.eq_swap,
        completeEdgeLabeling_apply_eq lbl hsymm ⟨s(x, y), hs⟩ Sym2.eq_swap⟩
  have hfinj : Function.Injective (completeEdgeLabeling lbl hsymm) := by
    intro e₁ e₂ heq
    obtain ⟨a₁, b₁, h1, hs₁, hv₁⟩ := hnorm e₁
    obtain ⟨a₂, b₂, h2, hs₂, hv₂⟩ := hnorm e₂
    rw [hv₁, hv₂] at heq
    obtain ⟨ha, hb⟩ := hinj a₁ b₁ a₂ b₂ h1 h2 heq
    subst ha; subst hb
    exact Subtype.ext (hs₁.trans hs₂.symm)
  refine ⟨⟨hfinj, fun v ↦ ?_⟩, fun e ↦ ?_⟩
  · refine isARVertex_of_injOn_of_hasDistinctSubsetSums hfinj.injOn ?_
    rw [image_incidentEdges_completeGraph_eq]
    exact (Nat.hasDistinctSubsetSums_of_checkListSD (hchk v)).1
  · obtain ⟨a, b, hab, _, hv⟩ := hnorm e
    rw [hv]
    exact hbnd a b hab

private def k3Lbl (a b : Fin 3) : ℕ :=
  let u := min a.1 b.1
  let v := max a.1 b.1
  match u, v with
  | 0, 1 => 1
  | 0, 2 => 2
  | 1, 2 => 3
  | _, _ => 0

private lemma k3Lbl_symm (a b : Fin 3) : k3Lbl a b = k3Lbl b a := by
  simp [k3Lbl, min_comm, max_comm]

private def k4Lbl (a b : Fin 4) : ℕ :=
  let u := min a.1 b.1
  let v := max a.1 b.1
  match u, v with
  | 0, 1 => 4
  | 0, 2 => 6
  | 0, 3 => 3
  | 1, 2 => 2
  | 1, 3 => 1
  | 2, 3 => 5
  | _, _ => 0

private lemma k4Lbl_symm (a b : Fin 4) : k4Lbl a b = k4Lbl b a := by
  simp [k4Lbl, min_comm, max_comm]

private def k5Lbl (a b : Fin 5) : ℕ :=
  let u := min a.1 b.1
  let v := max a.1 b.1
  match u, v with
  | 0, 1 => 6
  | 0, 2 => 5
  | 0, 3 => 10
  | 0, 4 => 3
  | 1, 2 => 1
  | 1, 3 => 4
  | 1, 4 => 8
  | 2, 3 => 2
  | 2, 4 => 9
  | 3, 4 => 7
  | _, _ => 0

private lemma k5Lbl_symm (a b : Fin 5) : k5Lbl a b = k5Lbl b a := by
  simp [k5Lbl, min_comm, max_comm]

private lemma union_three_card_le_five_of_inter {α : Type*} [DecidableEq α]
    {S T U : Finset α} (hS : S.card = 2) (hT : T.card = 2) (hU : U.card = 2)
    (hinter : (S ∩ T).Nonempty) : (S ∪ T ∪ U).card ≤ 5 := by
  have h1 : (S ∪ T).card ≤ 3 := by
    have hadd := Finset.card_union_add_card_inter S T
    have hpos : 1 ≤ (S ∩ T).card := Finset.card_pos.2 hinter
    omega
  have h2 : (S ∪ T ∪ U).card ≤ (S ∪ T).card + U.card := Finset.card_union_le (S ∪ T) U
  omega

private lemma not_isARGraph_completeGraph_six :
    ¬ IsARGraph (completeGraph (Fin 6)) := by
  rintro ⟨f, hf⟩
  have hm : (completeGraph (Fin 6)).edgeFinset.card = 15 := by
    rw [card_edgeFinset_completeGraph]
  have hf15 : IsKBoundedARLabeling (completeGraph (Fin 6)) 15 f := hm ▸ hf
  let A : Fin 6 → Finset ℕ := fun v ↦
    (incidentEdges (completeGraph (Fin 6)) v).image (fun e ↦ f e)
  have hA_sub : ∀ v : Fin 6, A v ⊆ Finset.Icc 1 15 := fun v x hx ↦ by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_Icc.2 (hf15.2 e)
  have hA_card : ∀ v : Fin 6, (A v).card = 5 := fun v ↦ by
    rw [Finset.card_image_of_injOn hf.1.1.injOn, card_incidentEdges_eq_degree,
      degree_completeGraph_fin]
  have hA_ge13 : ∀ v : Fin 6, ∃ x ∈ A v, 13 ≤ x := by
    intro v
    by_contra! hlt
    have hsub12 : A v ⊆ Finset.Icc 1 12 := fun x hx ↦ by
      have hx1 := (Finset.mem_Icc.1 (hA_sub v hx)).1
      exact Finset.mem_Icc.2 ⟨hx1, Nat.le_pred_of_lt (hlt x hx)⟩
    have hes := Nat.esSeq_le_of_subset_Icc hsub12 (hA_card v)
      (hf.1.2 v).hasDistinctSubsetSums_image
    rw [Nat.esSeq_five] at hes
    omega
  obtain ⟨e13, he13⟩ := hf.exists_edge_eq (x := 13) (by decide) (by rw [hm]; decide)
  obtain ⟨e14, he14⟩ := hf.exists_edge_eq (x := 14) (by decide) (by rw [hm]; decide)
  obtain ⟨e15, he15⟩ := hf.exists_edge_eq (x := 15) (by decide) (by rw [hm])
  have hcov : ∀ v : Fin 6, v ∈ e13.1.toFinset ∪ e14.1.toFinset ∪ e15.1.toFinset := by
    intro v
    obtain ⟨x, hxA, hx13⟩ := hA_ge13 v
    have hx15 : x ≤ 15 := (Finset.mem_Icc.1 (hA_sub v hxA)).2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hxA
    have hv_e : v ∈ e.1 := mem_incidentEdges.1 he
    simp only [Finset.mem_union, Sym2.mem_toFinset]
    interval_cases hxval : f e
    · left; left; exact (hf.1.1 (hxval.trans he13.symm)) ▸ hv_e
    · left; right; exact (hf.1.1 (hxval.trans he14.symm)) ▸ hv_e
    · right; exact (hf.1.1 (hxval.trans he15.symm)) ▸ hv_e
  have hc13 : e13.1.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ ((completeGraph (Fin 6)).not_isDiag_of_mem_edgeSet e13.2)
  have hc14 : e14.1.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ ((completeGraph (Fin 6)).not_isDiag_of_mem_edgeSet e14.2)
  have hc15 : e15.1.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ ((completeGraph (Fin 6)).not_isDiag_of_mem_edgeSet e15.2)
  have hdisj14 : Disjoint e13.1.toFinset e14.1.toFinset := by
    rw [Finset.disjoint_iff_ne]
    intro u hu v hv huv
    subst huv
    have hcard6 : (Finset.univ : Finset (Fin 6)).card ≤
        (e13.1.toFinset ∪ e14.1.toFinset ∪ e15.1.toFinset).card :=
      Finset.card_le_card fun x _ ↦ hcov x
    have hle5 := union_three_card_le_five_of_inter hc13 hc14 hc15 ⟨u, Finset.mem_inter.2 ⟨hu, hv⟩⟩
    rw [Finset.card_univ, Fintype.card_fin] at hcard6
    omega
  have hdisj15 : Disjoint e13.1.toFinset e15.1.toFinset := by
    rw [Finset.disjoint_iff_ne]
    intro u hu v hv huv
    subst huv
    have hcard6 : (Finset.univ : Finset (Fin 6)).card ≤
        (e13.1.toFinset ∪ e15.1.toFinset ∪ e14.1.toFinset).card :=
      Finset.card_le_card fun x _ ↦ by
        have hx := hcov x
        simp only [Finset.mem_union] at hx ⊢
        tauto
    have hle5 := union_three_card_le_five_of_inter hc13 hc15 hc14 ⟨u, Finset.mem_inter.2 ⟨hu, hv⟩⟩
    rw [Finset.card_univ, Fintype.card_fin] at hcard6
    omega
  rcases e13 with ⟨s13, hab⟩
  obtain ⟨a, b⟩ := s13
  have hab_ne : a ≠ b := hab
  have ha_mem : a ∈ (s(a, b) : Sym2 (Fin 6)).toFinset :=
    Sym2.mem_toFinset.2 (Sym2.mem_mk_left a b)
  have hb_mem : b ∈ (s(a, b) : Sym2 (Fin 6)).toFinset :=
    Sym2.mem_toFinset.2 (Sym2.mem_mk_right a b)
  have hsub13 : ∀ {v : Fin 6}, v ∈ (s(a, b) : Sym2 (Fin 6)).toFinset → A v ⊆ Finset.Icc 1 13 := by
    intro v hv x hx
    have hx15 := Finset.mem_Icc.1 (hA_sub v hx)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    have hv_e : v ∈ e.1.toFinset := Sym2.mem_toFinset.2 (mem_incidentEdges.1 he)
    have hne14 : f e ≠ 14 := fun h14 ↦ by
      have he_eq : e = e14 := hf.1.1 (h14.trans he14.symm)
      rw [he_eq] at hv_e
      exact Finset.disjoint_left.1 hdisj14 hv hv_e
    have hne15 : f e ≠ 15 := fun h15 ↦ by
      have he_eq : e = e15 := hf.1.1 (h15.trans he15.symm)
      rw [he_eq] at hv_e
      exact Finset.disjoint_left.1 hdisj15 hv hv_e
    exact Finset.mem_Icc.2 ⟨hx15.1, by omega⟩
  have h13_in : ∀ {v : Fin 6}, v ∈ (s(a, b) : Sym2 (Fin 6)).toFinset → 13 ∈ A v := by
    intro v hv
    rw [← he13]
    exact Finset.mem_image_of_mem _ (mem_incidentEdges.2 (Sym2.mem_toFinset.1 hv))
  have h12_a : 12 ∈ A a :=
    Nat.mem_twelve_of_hasDistinctSubsetSums_Icc_thirteen (hsub13 ha_mem) (hA_card a)
      (h13_in ha_mem) (hf.1.2 a).hasDistinctSubsetSums_image
  have h12_b : 12 ∈ A b :=
    Nat.mem_twelve_of_hasDistinctSubsetSums_Icc_thirteen (hsub13 hb_mem) (hA_card b)
      (h13_in hb_mem) (hf.1.2 b).hasDistinctSubsetSums_image
  obtain ⟨e12, he12⟩ := hf.exists_edge_eq (x := 12) (by decide) (by rw [hm]; decide)
  obtain ⟨ea, hea, hfea⟩ := Finset.mem_image.1 h12_a
  obtain ⟨eb, heb, hfeb⟩ := Finset.mem_image.1 h12_b
  have hea_eq : ea = e12 := hf.1.1 (hfea.trans he12.symm)
  have heb_eq : eb = e12 := hf.1.1 (hfeb.trans he12.symm)
  have ha12 : a ∈ e12.1 := hea_eq ▸ mem_incidentEdges.1 hea
  have hb12 : b ∈ e12.1 := heb_eq ▸ mem_incidentEdges.1 heb
  have he12_val : e12.1 = s(a, b) := by
    rcases e12 with ⟨s12, hcd⟩
    obtain ⟨c, d⟩ := s12
    rw [Sym2.mem_iff] at ha12 hb12
    rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
    · exact absurd rfl hab_ne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab_ne
  have he_eq : e12 = ⟨s(a, b), hab⟩ := Subtype.ext he12_val
  have hval_eq : (12 : ℕ) = 13 := by rw [← he12, ← he13, he_eq]
  omega

private lemma not_isARGraph_completeGraph_nine :
    ¬ IsARGraph (completeGraph (Fin 9)) := by
  have h36 : 36 < Nat.esSeq 8 := by
    by_contra! hle
    have h4 := Nat.four_pow_sub_one_le_three_mul_topSqSum_esSeq 8
    have hmono := Nat.topSqSum_mono_left (k := 8) hle
    have heval : 3 * Nat.topSqSum 36 8 = 25476 := by
      simp only [Nat.topSqSum_succ_right, Nat.topSqSum_zero_right]
      decide
    have hlt : 3 * Nat.topSqSum 36 8 < 4 ^ 8 - 1 := by
      rw [heval]
      decide
    omega
  refine not_isARGraph_of_card_edgeFinset_lt_esSeq_maxDegree _ ?_
  rw [card_edgeFinset_completeGraph, maxDegree_completeGraph]
  simpa using h36

private lemma not_isARGraph_completeGraph_ge_ten {n : ℕ} (hn : 10 ≤ n)
    [Fintype (completeGraph (Fin n)).edgeSet] :
    ¬ IsARGraph (completeGraph (Fin n)) := by
  have hexp : ∀ k, 9 ≤ k → k * (k * (k + 1)) + 2 < 2 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hcubic : (m + 1) * ((m + 1) * (m + 1 + 1)) + 2 ≤
          2 * (m * (m * (m + 1)) + 2) := by
        have h1 : 9 * m ≤ m * m := Nat.mul_le_mul_right m hm
        have h2 : 9 * (m * m) ≤ m * (m * m) := Nat.mul_le_mul_right (m * m) hm
        nlinarith
      calc
        (m + 1) * ((m + 1) * (m + 1 + 1)) + 2
            ≤ 2 * (m * (m * (m + 1)) + 2) := hcubic
        _ < 2 * (2 * 2 ^ m) := by omega
        _ = 2 * 2 ^ (m + 1) := by ring
  let k := n - 1
  have hk9 : 9 ≤ k := by omega
  have hnk : n = k + 1 := by omega
  have hmain := hexp k hk9
  have hdiv : 2 * (k * ((k + 1) * k / 2)) ≤ k * (k * (k + 1)) := by
    have hle : 2 * ((k + 1) * k / 2) ≤ (k + 1) * k := Nat.mul_div_le ((k + 1) * k) 2
    nlinarith
  have hpow : k * ((k + 1) * k / 2) < 2 ^ k - 1 := by omega
  have hes := Nat.two_pow_sub_one_le_mul_esSeq k
  have hmul : k * ((k + 1) * k / 2) < k * Nat.esSeq k := lt_of_lt_of_le hpow hes
  have hlt_es : (k + 1) * k / 2 < Nat.esSeq k := Nat.lt_of_mul_lt_mul_left hmul
  refine not_isARGraph_of_card_edgeFinset_lt_esSeq_maxDegree _ ?_
  rw [card_edgeFinset_completeGraph, maxDegree_completeGraph]
  simpa [k, ← hnk] using hlt_es

/-- The complete graph $K_n$ (`completeGraph (Fin n)`) is an $AR$-graph if and only if `n ≤ 5`. -/
theorem isARGraph_completeGraph_iff (n : ℕ)
    [Fintype (completeGraph (Fin n)).edgeSet] :
    IsARGraph (completeGraph (Fin n)) ↔ n ≤ 5 := by
  constructor
  · intro hAR
    by_contra! hgt
    by_cases h10 : 10 ≤ n
    · exact not_isARGraph_completeGraph_ge_ten h10 hAR
    · interval_cases n
      · exact absurd (by convert hAR) not_isARGraph_completeGraph_six
      · refine not_isARGraph_of_card_edgeFinset_lt_esSeq_maxDegree _ ?_ hAR
        rw [card_edgeFinset_completeGraph, maxDegree_completeGraph]
        simp [Nat.esSeq_six]
      · refine not_isARGraph_of_card_edgeFinset_lt_esSeq_maxDegree _ ?_ hAR
        rw [card_edgeFinset_completeGraph, maxDegree_completeGraph]
        simp [Nat.esSeq_seven]
      · exact absurd (by convert hAR) not_isARGraph_completeGraph_nine
  · intro hn
    interval_cases n
    · refine isARGraph_of_card_edgeFinset_le_two _ ?_
      rw [card_edgeFinset_completeGraph]; decide
    · refine isARGraph_of_card_edgeFinset_le_two _ ?_
      rw [card_edgeFinset_completeGraph]; decide
    · refine isARGraph_of_card_edgeFinset_le_two _ ?_
      rw [card_edgeFinset_completeGraph]; decide
    · refine ⟨completeEdgeLabeling k3Lbl k3Lbl_symm, ?_⟩
      rw [card_edgeFinset_completeGraph]
      exact isKBoundedARLabeling_completeGraph_of_lbl k3Lbl k3Lbl_symm
        (by decide) (by decide) (by decide)
    · refine ⟨completeEdgeLabeling k4Lbl k4Lbl_symm, ?_⟩
      rw [card_edgeFinset_completeGraph]
      exact isKBoundedARLabeling_completeGraph_of_lbl k4Lbl k4Lbl_symm
        (by decide) (by decide) (by decide)
    · refine ⟨completeEdgeLabeling k5Lbl k5Lbl_symm, ?_⟩
      rw [card_edgeFinset_completeGraph]
      exact isKBoundedARLabeling_completeGraph_of_lbl k5Lbl k5Lbl_symm
        (by decide) (by decide) (by decide)

/-- Universe-polymorphic characterization: a complete graph on a finite vertex type `V` is an
$AR$-graph if and only if `Fintype.card V ≤ 5`. -/
theorem isARGraph_completeGraph_iff_card {V : Type*} [Fintype V]
    [Fintype (completeGraph V).edgeSet] :
    IsARGraph (completeGraph V) ↔ Fintype.card V ≤ 5 := by
  classical
  let φ : completeGraph V ≃g completeGraph (Fin (Fintype.card V)) :=
    SimpleGraph.Iso.completeGraph (Fintype.equivFin V)
  exact (Iso.isARGraph_iff φ).trans (isARGraph_completeGraph_iff (Fintype.card V))

end CompleteGraphs

end Papers.arxiv_2502_19182
