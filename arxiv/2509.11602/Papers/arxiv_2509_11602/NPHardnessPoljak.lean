module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.NPHardnessLower

import Mathlib.Tactic.FinCases

/-!
# Poljak 2-Subdivision Gadgets and Vertex Cover Equivalence for Theorem 1

This module constructs the Poljak 2-subdivision digram gadgets `poljakGadgets E` on an edge list
`E` of length `m ≥ 1` (`3m` separated length-3 gadgets) and proves the exact two-sided link between
the minimum vertex cover size `τ(E)` and `ĉ(gadgetString (poljakGadgets E))`:

* **Admissibility (`goodGadgets_poljakGadgets`)**: `poljakGadgets E` satisfies `GoodGadgets`.
* **Digram-to-vertex-cover bound (`poljak_vertexCover_of_digrams`)**: every digram set `D` yields
  a vertex cover `S'` on active endpoints of `E` with `|S'| + |covered(D)| ≤ 2m + |D|`.
* **Exact alphabet size (`poljak_toFinset_card`)**: `|(gadgetString (poljakGadgets E)).toFinset|`
  equals `4m + 2a`, where `a` is the number of active vertices incident to `E`.
* **Block-saving counting bound (`poljak_upper_saved_bound`)**: counting helper for the
  truncation-free upper bound proved in `NPHardnessUpper.lean`.

## Main definitions

* `Papers.arxiv_2509_11602.poljakGadgets`: Poljak 2-subdivision gadget list for an edge list.

## Main results

* `Papers.arxiv_2509_11602.length_poljakGadgets`: length formula `3 * E.length`.
* `Papers.arxiv_2509_11602.goodGadgets_poljakGadgets`: admissibility of `poljakGadgets E`.
* `Papers.arxiv_2509_11602.poljak_vertexCover_of_digrams`: digram-to-vertex-cover bound.
* `Papers.arxiv_2509_11602.poljak_toFinset_card`: exact distinct-symbol count `4m + 2a`.
* `Papers.arxiv_2509_11602.poljak_upper_saved_bound`: block-saving counting bound.
-/

public section

namespace Papers.arxiv_2509_11602

/-- Poljak 2-subdivision gadget list for an edge list `E`: each edge `(u, v)` at index `j`
produces 3 gadgets `(4u, 4u+1, 4j+2)`, `(4u+1, 4j+2, 4v)`, `(4j+2, 4v, 4v+1)`. -/
@[expose]
def poljakGadgets (E : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  E.zipIdx.flatMap fun p =>
    [(4 * p.1.1, 4 * p.1.1 + 1, 4 * p.2 + 2),
     (4 * p.1.1 + 1, 4 * p.2 + 2, 4 * p.1.2),
     (4 * p.2 + 2, 4 * p.1.2, 4 * p.1.2 + 1)]

/-- Length of `poljakGadgets E` is `3 * E.length`. -/
theorem length_poljakGadgets (E : List (ℕ × ℕ)) :
    (poljakGadgets E).length = 3 * E.length := by
  unfold poljakGadgets
  have h : ∀ (l : List ((ℕ × ℕ) × ℕ)),
      (l.flatMap fun p =>
        [(4 * p.1.1, 4 * p.1.1 + 1, 4 * p.2 + 2),
         (4 * p.1.1 + 1, 4 * p.2 + 2, 4 * p.1.2),
         (4 * p.2 + 2, 4 * p.1.2, 4 * p.1.2 + 1)]).length = 3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih]; omega
  rw [h, List.length_zipIdx]

private theorem poljakGadgets_getElem_aux (E : List (ℕ × ℕ)) (j o : ℕ) (hj : j < E.length)
    (ho : o < 3) :
    (poljakGadgets E)[3 * j + o]'(by rw [length_poljakGadgets]; omega) =
      if o = 0 then (4 * (E[j]'hj).1, 4 * (E[j]'hj).1 + 1, 4 * j + 2)
      else if o = 1 then (4 * (E[j]'hj).1 + 1, 4 * j + 2, 4 * (E[j]'hj).2)
      else (4 * j + 2, 4 * (E[j]'hj).2, 4 * (E[j]'hj).2 + 1) := by
  have hgen : ∀ (l : List ((ℕ × ℕ) × ℕ)) (j o : ℕ) (hj : j < l.length) (ho : o < 3)
      (hr : 3 * j + o < (l.flatMap fun p =>
        [(4 * p.1.1, 4 * p.1.1 + 1, 4 * p.2 + 2),
         (4 * p.1.1 + 1, 4 * p.2 + 2, 4 * p.1.2),
         (4 * p.2 + 2, 4 * p.1.2, 4 * p.1.2 + 1)]).length),
      (l.flatMap fun p =>
        [(4 * p.1.1, 4 * p.1.1 + 1, 4 * p.2 + 2),
         (4 * p.1.1 + 1, 4 * p.2 + 2, 4 * p.1.2),
         (4 * p.2 + 2, 4 * p.1.2, 4 * p.1.2 + 1)])[3 * j + o]'hr =
        if o = 0 then (4 * (l[j]'hj).1.1, 4 * (l[j]'hj).1.1 + 1, 4 * (l[j]'hj).2 + 2)
        else if o = 1 then (4 * (l[j]'hj).1.1 + 1, 4 * (l[j]'hj).2 + 2, 4 * (l[j]'hj).1.2)
        else (4 * (l[j]'hj).2 + 2, 4 * (l[j]'hj).1.2, 4 * (l[j]'hj).1.2 + 1) := by
    intro l
    induction l with
    | nil => intro j _ hj; simp at hj
    | cons a tl ih =>
      intro j o hj ho hr
      simp only [List.flatMap_cons] at hr ⊢
      cases j with
      | zero =>
        rw [List.getElem_append_left (by simp; omega)]
        rcases (show o = 0 ∨ o = 1 ∨ o = 2 by omega) with rfl | rfl | rfl <;> rfl
      | succ j =>
        rw [List.getElem_append_right (by simp; omega)]
        have hr' : 3 * j + o < (tl.flatMap fun p =>
            [(4 * p.1.1, 4 * p.1.1 + 1, 4 * p.2 + 2),
             (4 * p.1.1 + 1, 4 * p.2 + 2, 4 * p.1.2),
             (4 * p.2 + 2, 4 * p.1.2, 4 * p.1.2 + 1)]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hr; omega
        have hsub : 3 * (j + 1) + o -
            [(4 * a.1.1, 4 * a.1.1 + 1, 4 * a.2 + 2),
             (4 * a.1.1 + 1, 4 * a.2 + 2, 4 * a.1.2),
             (4 * a.2 + 2, 4 * a.1.2, 4 * a.1.2 + 1)].length = 3 * j + o := by simp; omega
        simp only [hsub]
        exact ih j o (by simp at hj; omega) ho hr'
  have h1 := hgen E.zipIdx j o (by simp [hj]) ho (by
    change 3 * j + o < (poljakGadgets E).length; rw [length_poljakGadgets]; omega)
  have hzip : E.zipIdx[j]'(by simp [hj]) = (E[j]'hj, j) := by simp [List.getElem_zipIdx]
  simpa only [poljakGadgets, hzip] using h1

/-- Offset 0 gadget of edge `j` in `poljakGadgets E`. -/
theorem poljakGadgets_getElem_0 (E : List (ℕ × ℕ)) {j : ℕ} (hj : j < E.length) :
    (poljakGadgets E)[3 * j]'(by rw [length_poljakGadgets]; omega) =
      (4 * (E[j]'hj).1, 4 * (E[j]'hj).1 + 1, 4 * j + 2) := by
  simpa using poljakGadgets_getElem_aux E j 0 hj (by omega)

/-- Offset 1 gadget of edge `j` in `poljakGadgets E`. -/
theorem poljakGadgets_getElem_1 (E : List (ℕ × ℕ)) {j : ℕ} (hj : j < E.length) :
    (poljakGadgets E)[3 * j + 1]'(by rw [length_poljakGadgets]; omega) =
      (4 * (E[j]'hj).1 + 1, 4 * j + 2, 4 * (E[j]'hj).2) := by
  simpa using poljakGadgets_getElem_aux E j 1 hj (by omega)

/-- Offset 2 gadget of edge `j` in `poljakGadgets E`. -/
theorem poljakGadgets_getElem_2 (E : List (ℕ × ℕ)) {j : ℕ} (hj : j < E.length) :
    (poljakGadgets E)[3 * j + 2]'(by rw [length_poljakGadgets]; omega) =
      (4 * j + 2, 4 * (E[j]'hj).2, 4 * (E[j]'hj).2 + 1) := by
  simpa using poljakGadgets_getElem_aux E j 2 hj (by omega)

/-- General element lookup in `poljakGadgets E`. -/
theorem poljakGadgets_getElem (E : List (ℕ × ℕ)) {r : ℕ} (hr : r < (poljakGadgets E).length) :
    (poljakGadgets E)[r]'hr =
      if r % 3 = 0 then
        (4 * (E[r / 3]'(by rw [length_poljakGadgets] at hr; omega)).1,
         4 * (E[r / 3]'(by rw [length_poljakGadgets] at hr; omega)).1 + 1, 4 * (r / 3) + 2)
      else if r % 3 = 1 then
        (4 * (E[r / 3]'(by rw [length_poljakGadgets] at hr; omega)).1 + 1,
         4 * (r / 3) + 2, 4 * (E[r / 3]'(by rw [length_poljakGadgets] at hr; omega)).2)
      else
        (4 * (r / 3) + 2, 4 * (E[r / 3]'(by rw [length_poljakGadgets] at hr; omega)).2,
         4 * (E[r / 3]'(by rw [length_poljakGadgets] at hr; omega)).2 + 1) := by
  have hj : r / 3 < E.length := by rw [length_poljakGadgets] at hr; omega
  have h := poljakGadgets_getElem_aux E (r / 3) (r % 3) hj (Nat.mod_lt _ (by omega))
  have heq : 3 * (r / 3) + r % 3 = r := Nat.div_add_mod r 3
  simpa only [heq] using h

/-- For every nonempty edge list `E`, `poljakGadgets E` satisfies `GoodGadgets`. -/
theorem goodGadgets_poljakGadgets {E : List (ℕ × ℕ)} (hE : E ≠ []) :
    GoodGadgets (poljakGadgets E) := by
  rw [goodGadgets_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro hem
    have hlen : (poljakGadgets E).length = 0 := by rw [hem]; rfl
    rw [length_poljakGadgets] at hlen
    have := List.length_pos_of_ne_nil hE; omega
  · rw [List.nodup_iff_injective_getElem]
    intro r₁ r₂ hEq
    have hEq' : (poljakGadgets E)[r₁.1]'r₁.2 = (poljakGadgets E)[r₂.1]'r₂.2 := hEq
    rw [poljakGadgets_getElem E r₁.2, poljakGadgets_getElem E r₂.2] at hEq'
    have hm1 : r₁.1 % 3 = 0 ∨ r₁.1 % 3 = 1 ∨ r₁.1 % 3 = 2 := by omega
    have hm2 : r₂.1 % 3 = 0 ∨ r₂.1 % 3 = 1 ∨ r₂.1 % 3 = 2 := by omega
    apply Fin.ext
    rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
      simp only [h1, h2, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        Prod.mk.injEq] at hEq' <;> omega
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hg
    rw [poljakGadgets_getElem E hr]
    rcases (show r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 by omega) with hm | hm | hm <;>
      simp only [hm, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] <;> omega

/-- Poljak 2-subdivision digram-to-vertex-cover inequality:
from ANY digram set `D`, we construct a vertex cover `S'` (supported on endpoints of `E`) with
`S'.card + (coveredGadgets (poljakGadgets E) D).card ≤ 2 * E.length + D.card`. -/
theorem poljak_vertexCover_of_digrams (E : List (ℕ × ℕ)) (D : Finset (ℕ × ℕ)) :
    ∃ S' : Finset ℕ,
      (∀ w ∈ S', ∃ e ∈ E, w = e.1 ∨ w = e.2) ∧
      (∀ e ∈ E, e.1 ∈ S' ∨ e.2 ∈ S') ∧
      S'.card + (coveredGadgets (poljakGadgets E) D).card ≤ 2 * E.length + D.card := by
  classical
  set m := E.length
  set gs := poljakGadgets E
  have hgs_len : gs.length = 3 * m := length_poljakGadgets E
  let V_act : Finset ℕ := (E.flatMap fun e => [e.1, e.2]).toFinset
  let S_D : Finset ℕ := V_act.filter fun u => (4 * u, 4 * u + 1) ∈ D
  let uncov : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m => (E[j.1]).1 ∉ S_D ∧ (E[j.1]).2 ∉ S_D
  let S' : Finset ℕ := S_D ∪ uncov.image (fun j : Fin m => (E[j.1]).1)
  refine ⟨S', ?_, ?_, ?_⟩
  · intro w hw
    simp only [S', Finset.mem_union, S_D, Finset.mem_filter, V_act, List.mem_toFinset,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_image] at hw
    rcases hw with ⟨⟨e, he, hw'⟩, _⟩ | ⟨j, _, rfl⟩
    · exact ⟨e, he, hw'⟩
    · exact ⟨E[j.1], List.getElem_mem j.2, Or.inl rfl⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    by_cases hcov : (E[j]).1 ∈ S_D ∨ (E[j]).2 ∈ S_D
    · rcases hcov with h1 | h2
      · exact Or.inl (Finset.mem_union_left _ h1)
      · exact Or.inr (Finset.mem_union_left _ h2)
    · push Not at hcov
      left
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, hj⟩, ?_, rfl⟩)
      simp [uncov, hcov]
  · let D_V : Finset (ℕ × ℕ) := S_D.image fun u => (4 * u, 4 * u + 1)
    let D_E (j : Fin m) : Finset (ℕ × ℕ) :=
      D.filter fun p => p = (4 * (E[j.1]).1 + 1, 4 * j.1 + 2) ∨
        p = (4 * j.1 + 2, 4 * (E[j.1]).2)
    have hDV_card : D_V.card = S_D.card :=
      Finset.card_image_of_injective _ (fun u₁ u₂ h => by
        simp only [Prod.mk.injEq] at h; omega)
    have hDV_sub : D_V ⊆ D := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hu).2
    have hDE_sub : ∀ j : Fin m, D_E j ⊆ D := fun j => Finset.filter_subset _ _
    have hDE_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) D_E := by
      intro j₁ _ j₂ _ hne
      change Disjoint (D_E j₁) (D_E j₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [D_E, Finset.mem_filter] at hp1 hp2
      rcases hp1.2 with rfl | rfl <;> rcases hp2.2 with h | h <;>
        simp only [Prod.mk.injEq] at h <;> exact hne (Fin.ext (by omega))
    have hDV_DE_disj : Disjoint D_V (Finset.univ.biUnion D_E) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp1
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, D_E, Finset.mem_filter] at hp2
      obtain ⟨j, _, h | h⟩ := hp2 <;> simp only [Prod.mk.injEq] at h <;> omega
    have hD_ge : S_D.card + ∑ j : Fin m, (D_E j).card ≤ D.card := by
      rw [← hDV_card, ← Finset.card_biUnion hDE_disj,
        ← Finset.card_union_of_disjoint hDV_DE_disj]
      refine Finset.card_le_card (Finset.union_subset hDV_sub ?_)
      exact Finset.biUnion_subset.mpr fun j _ => hDE_sub j
    let covE (j : Fin m) : Finset (Fin 3) :=
      Finset.univ.filter fun t : Fin 3 =>
        (⟨3 * j.1 + t.1, by omega⟩ : Fin gs.length) ∈ coveredGadgets gs D
    have hcov_eq : (coveredGadgets gs D).card = ∑ j : Fin m, (covE j).card := by
      let f : (Σ _ : Fin m, Fin 3) → Fin gs.length :=
        fun p => ⟨3 * p.1.1 + p.2.1, by omega⟩
      have hbij : (coveredGadgets gs D) =
          (Finset.univ.sigma covE).image f := by
        ext r
        simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, covE,
          Finset.mem_filter]
        constructor
        · intro hr
          have hdiv : 3 * (r.1 / 3) + r.1 % 3 = r.1 := Nat.div_add_mod r.1 3
          refine ⟨⟨⟨r.1 / 3, by omega⟩, ⟨r.1 % 3, Nat.mod_lt _ (by omega)⟩⟩, ?_, ?_⟩
          · have heq : (⟨3 * (r.1 / 3) + r.1 % 3, by omega⟩ : Fin gs.length) = r := Fin.ext hdiv
            rwa [heq]
          · exact Fin.ext hdiv
        · rintro ⟨⟨j, t⟩, hmem, rfl⟩; exact hmem
      have hinj : Function.Injective f := by
        intro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
        simp only [f, Fin.mk.injEq] at h
        have hj : j₁ = j₂ := Fin.ext (by omega); subst hj
        have ht : t₁ = t₂ := Fin.ext (by omega); subst ht; rfl
      rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_sigma]
    have hper_edge : ∀ j : Fin m,
        (covE j).card + (if j ∈ uncov then 1 else 0) ≤ 2 + (D_E j).card := by
      intro j
      have h0_mem : (0 : Fin 3) ∈ covE j ↔
          (4 * (E[j.1]).1, 4 * (E[j.1]).1 + 1) ∈ D ∨
          (4 * (E[j.1]).1 + 1, 4 * j.1 + 2) ∈ D := by
        simp only [covE, Finset.mem_filter, Finset.mem_univ, true_and, mem_coveredGadgets_iff]
        have hg : gs[3 * j.1 + (0 : Fin 3).1]'(by omega) =
            (4 * (E[j.1]).1, 4 * (E[j.1]).1 + 1, 4 * j.1 + 2) := by
          simpa using poljakGadgets_getElem_0 E j.2
        rw [hg]
      have h1_mem : (1 : Fin 3) ∈ covE j ↔
          (4 * (E[j.1]).1 + 1, 4 * j.1 + 2) ∈ D ∨
          (4 * j.1 + 2, 4 * (E[j.1]).2) ∈ D := by
        simp only [covE, Finset.mem_filter, Finset.mem_univ, true_and, mem_coveredGadgets_iff]
        have hg : gs[3 * j.1 + (1 : Fin 3).1]'(by omega) =
            (4 * (E[j.1]).1 + 1, 4 * j.1 + 2, 4 * (E[j.1]).2) := by
          simpa using poljakGadgets_getElem_1 E j.2
        rw [hg]
      have h2_mem : (2 : Fin 3) ∈ covE j ↔
          (4 * j.1 + 2, 4 * (E[j.1]).2) ∈ D ∨
          (4 * (E[j.1]).2, 4 * (E[j.1]).2 + 1) ∈ D := by
        simp only [covE, Finset.mem_filter, Finset.mem_univ, true_and, mem_coveredGadgets_iff]
        have hg : gs[3 * j.1 + (2 : Fin 3).1]'(by omega) =
            (4 * j.1 + 2, 4 * (E[j.1]).2, 4 * (E[j.1]).2 + 1) := by
          simpa using poljakGadgets_getElem_2 E j.2
        rw [hg]
      have hcard3 : (covE j).card ≤ 3 := by simpa using Finset.card_le_univ (covE j)
      set p_j := (4 * (E[j.1]).1 + 1, 4 * j.1 + 2)
      set q_j := (4 * j.1 + 2, 4 * (E[j.1]).2)
      have hpq_ne : p_j ≠ q_j := by intro h; simp only [p_j, q_j, Prod.mk.injEq] at h; omega
      have hDE_p : p_j ∈ D → p_j ∈ D_E j := fun hp => Finset.mem_filter.mpr ⟨hp, Or.inl rfl⟩
      have hDE_q : q_j ∈ D → q_j ∈ D_E j := fun hq => Finset.mem_filter.mpr ⟨hq, Or.inr rfl⟩
      by_cases hju : j ∈ uncov
      · simp only [hju, ↓reduceIte]
        have hnot1 : (4 * (E[j.1]).1, 4 * (E[j.1]).1 + 1) ∉ D := by
          intro hmem
          have hv1 : (E[j.1]).1 ∈ V_act := by
            simp only [V_act, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
              or_false]
            exact ⟨E[j.1], List.getElem_mem j.2, Or.inl rfl⟩
          exact (Finset.mem_filter.mp hju).2.1 (Finset.mem_filter.mpr ⟨hv1, hmem⟩)
        have hnot2 : (4 * (E[j.1]).2, 4 * (E[j.1]).2 + 1) ∉ D := by
          intro hmem
          have hv2 : (E[j.1]).2 ∈ V_act := by
            simp only [V_act, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
              or_false]
            exact ⟨E[j.1], List.getElem_mem j.2, Or.inr rfl⟩
          exact (Finset.mem_filter.mp hju).2.2 (Finset.mem_filter.mpr ⟨hv2, hmem⟩)
        by_cases hp : p_j ∈ D <;> by_cases hq : q_j ∈ D
        · have hge2 : 2 ≤ (D_E j).card := by
            have hsub : ({p_j, q_j} : Finset (ℕ × ℕ)) ⊆ D_E j := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hDE_p hp
              · exact hDE_q hq
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hpq_ne] at hc; exact hc
          omega
        · have hge1 : 1 ≤ (D_E j).card := Finset.card_pos.mpr ⟨p_j, hDE_p hp⟩
          have hnot2' : (2 : Fin 3) ∉ covE j := by
            rw [h2_mem]; rintro (h | h)
            · exact hq h
            · exact hnot2 h
          have hlt3 : (covE j).card ≤ 2 := by
            have hsub : covE j ⊆ ({0, 1} : Finset (Fin 3)) := by
              intro t ht; fin_cases t
              · simp
              · simp
              · exact False.elim (hnot2' ht)
            exact le_trans (Finset.card_le_card hsub) (by decide)
          omega
        · have hge1 : 1 ≤ (D_E j).card := Finset.card_pos.mpr ⟨q_j, hDE_q hq⟩
          have hnot0' : (0 : Fin 3) ∉ covE j := by
            rw [h0_mem]; rintro (h | h)
            · exact hnot1 h
            · exact hp h
          have hlt3 : (covE j).card ≤ 2 := by
            have hsub : covE j ⊆ ({1, 2} : Finset (Fin 3)) := by
              intro t ht; fin_cases t
              · exact False.elim (hnot0' ht)
              · simp
              · simp
            exact le_trans (Finset.card_le_card hsub) (by decide)
          omega
        · have hemp : covE j = ∅ := by
            ext t; simp only [Finset.notMem_empty, iff_false]
            intro ht; fin_cases t
            · rcases h0_mem.mp ht with h | h
              · exact hnot1 h
              · exact hp h
            · rcases h1_mem.mp ht with h | h
              · exact hp h
              · exact hq h
            · rcases h2_mem.mp ht with h | h
              · exact hq h
              · exact hnot2 h
          rw [hemp]; simp; omega
      · simp only [hju, ↓reduceIte, add_zero]
        by_cases hpq : p_j ∈ D ∨ q_j ∈ D
        · have hge1 : 1 ≤ (D_E j).card := by
            rcases hpq with hp | hq
            · exact Finset.card_pos.mpr ⟨p_j, hDE_p hp⟩
            · exact Finset.card_pos.mpr ⟨q_j, hDE_q hq⟩
          omega
        · push Not at hpq
          have hnot1' : (1 : Fin 3) ∉ covE j := by
            rw [h1_mem]; rintro (h | h)
            · exact hpq.1 h
            · exact hpq.2 h
          have hle2 : (covE j).card ≤ 2 := by
            have hsub : covE j ⊆ ({0, 2} : Finset (Fin 3)) := by
              intro t ht; fin_cases t
              · simp
              · exact False.elim (hnot1' ht)
              · simp
            exact le_trans (Finset.card_le_card hsub) (by decide)
          omega
    have hsum_le : (∑ j : Fin m, (covE j).card) + uncov.card ≤
        2 * m + ∑ j : Fin m, (D_E j).card := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => hper_edge j
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm m 2] at h1
      have h2 : (∑ j : Fin m, if j ∈ uncov then 1 else 0) = uncov.card := by simp
      rw [h2] at h1; exact h1
    have hS'_le : S'.card ≤ S_D.card + uncov.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _)
    rw [hcov_eq]
    omega

/-- Exact distinct-symbol count of `gadgetString (poljakGadgets E)`:
`4 * E.length + 2 * a`, where `a` is the number of distinct vertices incident to at least one
edge in `E`. -/
theorem poljak_toFinset_card (E : List (ℕ × ℕ)) :
    (gadgetString (poljakGadgets E)).toFinset.card =
      4 * E.length + 2 * (E.flatMap fun e => [e.1, e.2]).toFinset.card := by
  set m := E.length
  set gs := poljakGadgets E
  set T := gadgetString gs
  set V := (E.flatMap fun e => [e.1, e.2]).toFinset
  have hgs_len : gs.length = 3 * m := length_poljakGadgets E
  have hT_len : T.length = 4 * (3 * m) := by rw [length_gadgetString, hgs_len]
  let S0 : Finset ℕ := V.image (fun v => 4 * v)
  let S1 : Finset ℕ := V.image (fun v => 4 * v + 1)
  let S2 : Finset ℕ := (Finset.range m).image (fun j => 4 * j + 2)
  let S3 : Finset ℕ := (Finset.range (3 * m)).image (fun r => 4 * r + 3)
  have hT_eq : T.toFinset = S0 ∪ S1 ∪ S2 ∪ S3 := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_union, S0, S1, S2, S3, Finset.mem_image,
      Finset.mem_range, V, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hx
      obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hx
      rw [gadgetString_getElem gs hpos]
      have hr : pos / 4 < gs.length := by rw [length_gadgetString] at hpos; omega
      have hge := poljakGadgets_getElem E hr
      have hj : (pos / 4) / 3 < m := by omega
      have hmem_e : E[(pos / 4) / 3]'hj ∈ E := List.getElem_mem hj
      rcases (show pos % 4 = 0 ∨ pos % 4 = 1 ∨ pos % 4 = 2 ∨ pos % 4 = 3 by omega) with
          hm4 | hm4 | hm4 | hm4
      · simp only [hm4, ↓reduceIte]
        rw [show gs[pos / 4]'(by rw [length_gadgetString] at hpos; omega) =
            (poljakGadgets E)[pos / 4]'hr from rfl, hge]
        rcases (show (pos / 4) % 3 = 0 ∨ (pos / 4) % 3 = 1 ∨ (pos / 4) % 3 = 2 by omega) with
            hm3 | hm3 | hm3
        · simp only [hm3, ↓reduceIte]
          exact Or.inl (Or.inl (Or.inl ⟨_, ⟨_, hmem_e, Or.inl rfl⟩, rfl⟩))
        · simp only [hm3, Nat.one_ne_zero, ↓reduceIte]
          exact Or.inl (Or.inl (Or.inr ⟨_, ⟨_, hmem_e, Or.inl rfl⟩, rfl⟩))
        · simp only [hm3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
          exact Or.inl (Or.inr ⟨(pos / 4) / 3, hj, rfl⟩)
      · simp only [hm4, Nat.one_ne_zero, ↓reduceIte]
        rw [show gs[pos / 4]'(by rw [length_gadgetString] at hpos; omega) =
            (poljakGadgets E)[pos / 4]'hr from rfl, hge]
        rcases (show (pos / 4) % 3 = 0 ∨ (pos / 4) % 3 = 1 ∨ (pos / 4) % 3 = 2 by omega) with
            hm3 | hm3 | hm3
        · simp only [hm3, ↓reduceIte]
          exact Or.inl (Or.inl (Or.inr ⟨_, ⟨_, hmem_e, Or.inl rfl⟩, rfl⟩))
        · simp only [hm3, Nat.one_ne_zero, ↓reduceIte]
          exact Or.inl (Or.inr ⟨(pos / 4) / 3, hj, rfl⟩)
        · simp only [hm3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
          exact Or.inl (Or.inl (Or.inl ⟨_, ⟨_, hmem_e, Or.inr rfl⟩, rfl⟩))
      · simp only [hm4, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        rw [show gs[pos / 4]'(by rw [length_gadgetString] at hpos; omega) =
            (poljakGadgets E)[pos / 4]'hr from rfl, hge]
        rcases (show (pos / 4) % 3 = 0 ∨ (pos / 4) % 3 = 1 ∨ (pos / 4) % 3 = 2 by omega) with
            hm3 | hm3 | hm3
        · simp only [hm3, ↓reduceIte]
          exact Or.inl (Or.inr ⟨(pos / 4) / 3, hj, rfl⟩)
        · simp only [hm3, Nat.one_ne_zero, ↓reduceIte]
          exact Or.inl (Or.inl (Or.inl ⟨_, ⟨_, hmem_e, Or.inr rfl⟩, rfl⟩))
        · simp only [hm3, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
          exact Or.inl (Or.inl (Or.inr ⟨_, ⟨_, hmem_e, Or.inr rfl⟩, rfl⟩))
      · simp only [hm4, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
        exact Or.inr ⟨pos / 4, by omega, rfl⟩
    · rintro (((⟨v, ⟨e, he, hv⟩, rfl⟩ | ⟨v, ⟨e, he, hv⟩, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨r, hr, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        rcases hv with rfl | rfl
        · have hval : T[4 * (3 * j)]'(by omega) = 4 * (E[j]'hj).1 := by
            rw [gadgetString_getElem_0 gs (by omega), poljakGadgets_getElem_0 E hj]
          rw [← hval]; exact List.getElem_mem _
        · have hval : T[4 * (3 * j + 1) + 2]'(by omega) = 4 * (E[j]'hj).2 := by
            rw [gadgetString_getElem_2 gs (by omega), poljakGadgets_getElem_1 E hj]
          rw [← hval]; exact List.getElem_mem _
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        rcases hv with rfl | rfl
        · have hval : T[4 * (3 * j) + 1]'(by omega) = 4 * (E[j]'hj).1 + 1 := by
            rw [gadgetString_getElem_1 gs (by omega), poljakGadgets_getElem_0 E hj]
          rw [← hval]; exact List.getElem_mem _
        · have hval : T[4 * (3 * j + 2) + 2]'(by omega) = 4 * (E[j]'hj).2 + 1 := by
            rw [gadgetString_getElem_2 gs (by omega), poljakGadgets_getElem_2 E hj]
          rw [← hval]; exact List.getElem_mem _
      · have hval : T[4 * (3 * j) + 2]'(by omega) = 4 * j + 2 := by
          rw [gadgetString_getElem_2 gs (by omega), poljakGadgets_getElem_0 E hj]
        rw [← hval]; exact List.getElem_mem _
      · have hval : T[4 * r + 3]'(by omega) = 4 * r + 3 :=
          gadgetString_getElem_3 gs (by omega)
        rw [← hval]; exact List.getElem_mem _
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; omega
  have hd01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with ha | hb
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp ha; omega
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hb; omega
  have hd012_3 : Disjoint (S0 ∪ S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h12 | hc
    · rcases Finset.mem_union.mp h12 with ha | hb
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp ha; omega
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hb; omega
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hc; omega
  have hc0 : S0.card = V.card := Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have hc1 : S1.card = V.card := Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have hc2 : S2.card = m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have hc3 : S3.card = 3 * m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  rw [hT_eq, Finset.card_union_of_disjoint hd012_3, Finset.card_union_of_disjoint hd01_2,
    Finset.card_union_of_disjoint hd01, hc0, hc1, hc2, hc3]
  omega

/-- Counting helper for the truncation-free upper bound: at least `2m` blocks belong to
`savedBlks ∪ firstBlks`. -/
theorem poljak_upper_saved_bound {E : List (ℕ × ℕ)} (S₀ : Finset ℕ)
    (hS0_cov : ∀ j : Fin E.length, (E[j.1]).1 ∈ S₀ ∨ (E[j.1]).2 ∈ S₀)
    (firstOcc : ℕ → ℕ)
    (hfirst_lt : ∀ u ∈ S₀, firstOcc u < 3 * E.length)
    (hfirst_le0 : ∀ u ∈ S₀, ∀ j : Fin E.length, (E[j.1]).1 = u → firstOcc u ≤ 3 * j.1)
    (hfirst_le2 : ∀ u ∈ S₀, ∀ j : Fin E.length, (E[j.1]).2 = u → firstOcc u ≤ 3 * j.1 + 2)
    (blockMode : ℕ → ℕ)
    (hbm0 : ∀ j : Fin E.length, (E[j.1]).1 ∈ S₀ → firstOcc (E[j.1]).1 < 3 * j.1 →
      blockMode (3 * j.1) ≠ 0)
    (hbm1 : ∀ j : Fin E.length, (E[j.1]).1 ∉ S₀ → blockMode (3 * j.1 + 1) ≠ 0)
    (hbm2_in : ∀ j : Fin E.length, (E[j.1]).2 ∈ S₀ → firstOcc (E[j.1]).2 < 3 * j.1 + 2 →
      blockMode (3 * j.1 + 2) ≠ 0)
    (hbm2_out : ∀ j : Fin E.length, (E[j.1]).2 ∉ S₀ → blockMode (3 * j.1 + 2) ≠ 0) :
    2 * E.length ≤
      (Finset.univ.filter fun r : Fin (3 * E.length) => blockMode r.1 ≠ 0).card + S₀.card := by
  classical
  set m := E.length
  let savedBlks : Finset (Fin (3 * m)) :=
    Finset.univ.filter fun r : Fin (3 * m) => blockMode r.1 ≠ 0
  let firstBlks : Finset (Fin (3 * m)) :=
    S₀.attach.image fun u => ⟨firstOcc u.1, hfirst_lt u.1 u.2⟩
  have hfirst_card : firstBlks.card ≤ S₀.card := le_trans Finset.card_image_le (by simp)
  let covJ (j : Fin m) : Finset (Fin 3) :=
    Finset.univ.filter fun t : Fin 3 =>
      (⟨3 * j.1 + t.1, by omega⟩ : Fin (3 * m)) ∈ savedBlks ∪ firstBlks
  have hcov_eq : (savedBlks ∪ firstBlks).card = ∑ j : Fin m, (covJ j).card := by
    let f : (Σ _ : Fin m, Fin 3) → Fin (3 * m) := fun p => ⟨3 * p.1.1 + p.2.1, by omega⟩
    have hbij : savedBlks ∪ firstBlks = (Finset.univ.sigma covJ).image f := by
      ext r
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, covJ,
        Finset.mem_filter]
      constructor
      · intro hr
        have hdiv : 3 * (r.1 / 3) + r.1 % 3 = r.1 := Nat.div_add_mod r.1 3
        refine ⟨⟨⟨r.1 / 3, by omega⟩, ⟨r.1 % 3, Nat.mod_lt _ (by omega)⟩⟩, ?_, ?_⟩
        · have heq : (⟨3 * (r.1 / 3) + r.1 % 3, by omega⟩ : Fin (3 * m)) = r := Fin.ext hdiv
          rwa [heq]
        · exact Fin.ext hdiv
      · rintro ⟨⟨j, t⟩, hmem, rfl⟩; exact hmem
    have hinj : Function.Injective f := by
      intro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
      simp only [f, Fin.mk.injEq] at h
      have hj : j₁ = j₂ := Fin.ext (by omega); subst hj
      have ht : t₁ = t₂ := Fin.ext (by omega); subst ht; rfl
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_sigma]
  have h2j : ∀ j : Fin m, 2 ≤ (covJ j).card := by
    intro j
    have hmem0_of_u : (E[j.1]).1 ∈ S₀ → (0 : Fin 3) ∈ covJ j := by
      intro hu
      simp only [covJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have hle := hfirst_le0 _ hu j rfl
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · right
        exact Finset.mem_image.mpr ⟨⟨(E[j.1]).1, hu⟩, Finset.mem_attach _ _, Fin.ext (by omega)⟩
      · left
        simp only [savedBlks, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hbm0 j hu hlt
    have hmem2_of_v : (E[j.1]).2 ∈ S₀ → (2 : Fin 3) ∈ covJ j := by
      intro hv
      simp only [covJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have hle := hfirst_le2 _ hv j rfl
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · right
        exact Finset.mem_image.mpr ⟨⟨(E[j.1]).2, hv⟩, Finset.mem_attach _ _, Fin.ext (by omega)⟩
      · left
        simp only [savedBlks, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hbm2_in j hv hlt
    by_cases hu : (E[j.1]).1 ∈ S₀ <;> by_cases hv : (E[j.1]).2 ∈ S₀
    · have h0 := hmem0_of_u hu
      have h2 := hmem2_of_v hv
      have hsub : ({0, 2} : Finset (Fin 3)) ⊆ covJ j := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact le_trans (by decide) (Finset.card_le_card hsub)
    · have h0 := hmem0_of_u hu
      have h2 : (2 : Fin 3) ∈ covJ j := by
        simp only [covJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        left; simp only [savedBlks, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hbm2_out j hv
      have hsub : ({0, 2} : Finset (Fin 3)) ⊆ covJ j := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact le_trans (by decide) (Finset.card_le_card hsub)
    · have h1 : (1 : Fin 3) ∈ covJ j := by
        simp only [covJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        left; simp only [savedBlks, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hbm1 j hu
      have h2 := hmem2_of_v hv
      have hsub : ({1, 2} : Finset (Fin 3)) ⊆ covJ j := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact le_trans (by decide) (Finset.card_le_card hsub)
    · exact False.elim ((hS0_cov j).elim hu hv)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => h2j j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hle_union := Finset.card_union_le savedBlks firstBlks
  change 2 * m ≤ savedBlks.card + S₀.card
  omega


end Papers.arxiv_2509_11602
