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
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import PaperLib.Combinatorics.Additive.SumDistinctBitmask
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# $AR$-Labelings of Complete Multipartite Graphs

Formalizes the complete multipartite characterization of Arun J Manattu and Aparna Lakshmanan S,
*Erdős Conjecture and $AR$-Labeling* (`arXiv:2502.19182v1`), stated on the canonical complete
multipartite graph carrier `SimpleGraph.completeMultipartiteGraphFin p` on
`Σ i : Fin t, Fin (p i)` under standard Lean axioms:

* `two_mul_card_edgeFinset_completeMultipartiteGraphFin`,
  `maxDegree_completeMultipartiteGraphFin`: exact twice-edge-count identity
  `2 * m = (∑ i, p i) ^ 2 - ∑ i, p i ^ 2` and maximum degree `(∑ i, p i) - inf' univ _ p`.
* `isARGraph_completeMultipartite_two_two_two`, `isARGraph_completeMultipartite_two_two_three`:
  explicit $AR$-labelings of $K_{2,2,2}$ and $K_{2,2,3}$ certified via `Nat.checkListSD`.
* `not_isARGraph_completeMultipartite_three_three_three`,
  `not_isARGraph_completeMultipartite_four_twos`: high-label incidence obstructions ruling out
  $K_{3,3,3}$ and $K_{2,2,2,2}$.
* `isARGraph_completeMultipartiteGraphFin_iff`: among complete multipartite graphs with `3 ≤ t`
  parts each of size at least `2`, the $AR$-graphs are precisely $K_{2,2,2}$ and $K_{2,2,3}$ (up
  to permutation of parts).

## Formalization Notes

In the proof of the complete multipartite theorem (`arXiv:2502.19182v1`), the authors state that
`m(G) < ES(Δ(G))` holds for all complete multipartite graphs with at least `3` parts of size `≥ 2`
except $K_{2,2,2}$, $K_{2,2,3}$, and $K_{3,3,3}$. For the 4-partite graph $K_{2,2,2,2}$, however,
`Δ(K_{2,2,2,2}) = 6` and `m(K_{2,2,2,2}) = 24 = ES(6)`, so strict inequality fails at equality
(`card_edgeFinset_completeMultipartite_four_twos_eq_esSeq`). The theorem statement itself remains
true because in any `24`-bounded $AR$-labeling of $K_{2,2,2,2}$ every one of the `8` vertices of
degree `6` must be incident to an edge with label `≥ 24`, while only the single edge labeled `24`
is available and covers at most `2 < 8` vertices (`not_isARGraph_completeMultipartite_four_twos`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_19182

open SimpleGraph Finset

section StructureAndDegrees

/-- Twice the number of edges of `SimpleGraph.completeMultipartiteGraphFin p` equals
`(∑ i, p i) ^ 2 - ∑ i, p i ^ 2`. -/
theorem two_mul_card_edgeFinset_completeMultipartiteGraphFin {t : ℕ} (p : Fin t → ℕ) :
    2 * (completeMultipartiteGraphFin p).edgeFinset.card =
      (∑ i, p i) ^ 2 - ∑ i, p i ^ 2 := by
  let N := ∑ i, p i
  have hle : ∀ i : Fin t, p i ≤ N := fun i ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hsum := (completeMultipartiteGraphFin p).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Σ i : Fin t, Fin (p i), (completeMultipartiteGraphFin p).degree v =
      ∑ i : Fin t, p i * (N - p i) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [degree_completeMultipartiteGraphFin]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hadd : (∑ i : Fin t, p i * (N - p i)) + ∑ i : Fin t, p i ^ 2 = N ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin t)),
        p i * (N - p i) + p i ^ 2 = p i * N := fun i _ ↦ by
      have hi := hle i
      rw [sq, ← mul_add, Nat.sub_add_cancel hi]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sq]
  rw [← hsum, hdeg]
  exact Nat.eq_sub_of_add_eq hadd

/-- For `1 ≤ t` and `∀ i, 1 ≤ p i`, the maximum degree of `completeMultipartiteGraphFin p` equals
`(∑ i, p i) - Finset.univ.inf' _ p`. -/
theorem maxDegree_completeMultipartiteGraphFin {t : ℕ} (ht : 1 ≤ t) (p : Fin t → ℕ)
    (hp : ∀ i, 1 ≤ p i) :
    (completeMultipartiteGraphFin p).maxDegree =
      (∑ i, p i) -
        Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p := by
  let hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let s := Finset.univ.inf' hne p
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne p
  let v₀ : Σ i : Fin t, Fin (p i) := ⟨i₀, ⟨0, by have := hp i₀; omega⟩⟩
  apply le_antisymm
  · refine (completeMultipartiteGraphFin p).maxDegree_le_of_forall_degree_le
      ((∑ i, p i) - s) fun v ↦ ?_
    rw [degree_completeMultipartiteGraphFin]
    have hsl : s ≤ p v.1 := Finset.inf'_le p (Finset.mem_univ v.1)
    omega
  · have hle := (completeMultipartiteGraphFin p).degree_le_maxDegree v₀
    rw [degree_completeMultipartiteGraphFin, ← hi₀] at hle
    exact hle

/-- Permuting the parts of a complete multipartite graph via `π : Equiv.Perm (Fin t)` induces a
graph isomorphism `completeMultipartiteGraphFin (p ∘ π) ≃g completeMultipartiteGraphFin p`. -/
private def completeMultipartitePermIso {t : ℕ} (p : Fin t → ℕ) (π : Equiv.Perm (Fin t)) :
    completeMultipartiteGraphFin (p ∘ π) ≃g completeMultipartiteGraphFin p where
  toFun u := ⟨π u.1, u.2⟩
  invFun v := ⟨π.symm v.1, Fin.cast (by simp) v.2⟩
  left_inv u := by
    rcases u with ⟨i, j⟩
    exact Sigma.ext (by simp) ((Fin.heq_ext_iff (by simp)).2 rfl)
  right_inv v := by
    rcases v with ⟨i, j⟩
    exact Sigma.ext (by simp) ((Fin.heq_ext_iff (by simp)).2 rfl)
  map_rel_iff' {u v} := by
    simp [π.injective.ne_iff]

/-- Equality of part-size functions induces a canonical graph isomorphism of
`completeMultipartiteGraphFin`. -/
private def completeMultipartiteCongrIso {t₁ t₂ : ℕ} {p₁ : Fin t₁ → ℕ} {p₂ : Fin t₂ → ℕ}
    (ht : t₁ = t₂) (hp : ∀ i : Fin t₁, p₁ i = p₂ (finCongr ht i)) :
    completeMultipartiteGraphFin p₁ ≃g completeMultipartiteGraphFin p₂ where
  toFun u := ⟨finCongr ht u.1, Fin.cast (hp u.1) u.2⟩
  invFun v := ⟨(finCongr ht).symm v.1,
    Fin.cast (by simpa using (hp ((finCongr ht).symm v.1)).symm) v.2⟩
  left_inv u := by
    rcases u with ⟨i, j⟩
    subst ht
    exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).2 rfl)
  right_inv v := by
    rcases v with ⟨i, j⟩
    subst ht
    exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).2 rfl)
  map_rel_iff' {u v} := by
    subst ht
    simp

end StructureAndDegrees

section PositiveWitnesses

private def multipartiteEdgeLabeling {t : ℕ} {p : Fin t → ℕ}
    (lbl : (Σ i : Fin t, Fin (p i)) → (Σ i : Fin t, Fin (p i)) → ℕ)
    (hsymm : ∀ u v, lbl u v = lbl v u) :
    (completeMultipartiteGraphFin p).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun u v _ ↦ lbl u v) (fun u v _ ↦ hsymm v u)

private lemma multipartiteEdgeLabeling_apply_eq {t : ℕ} {p : Fin t → ℕ}
    (lbl : (Σ i : Fin t, Fin (p i)) → (Σ i : Fin t, Fin (p i)) → ℕ)
    (hsymm : ∀ u v, lbl u v = lbl v u)
    (e : (completeMultipartiteGraphFin p).edgeSet)
    {u v : Σ i : Fin t, Fin (p i)} (h : e.1 = s(u, v)) :
    multipartiteEdgeLabeling lbl hsymm e = lbl u v := by
  rcases e with ⟨s, hs⟩
  dsimp at h
  subst h
  rw [← EdgeLabeling.get_eq (multipartiteEdgeLabeling lbl hsymm) u v
      ((completeMultipartiteGraphFin p).mem_edgeSet.1 hs),
    multipartiteEdgeLabeling, EdgeLabeling.get_mk]

private def allMultipartiteVertices {t : ℕ} (p : Fin t → ℕ) : List (Σ i : Fin t, Fin (p i)) :=
  (List.finRange t).flatMap fun i ↦ (List.finRange (p i)).map fun j ↦ ⟨i, j⟩

private lemma mem_allMultipartiteVertices {t : ℕ} (p : Fin t → ℕ)
    (v : Σ i : Fin t, Fin (p i)) : v ∈ allMultipartiteVertices p := by
  rcases v with ⟨i, j⟩
  rw [allMultipartiteVertices, List.mem_flatMap]
  exact ⟨i, List.mem_finRange i, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩

private def allOrderedMultipartitePairs {t : ℕ} (p : Fin t → ℕ) :
    List ((Σ i : Fin t, Fin (p i)) × (Σ i : Fin t, Fin (p i))) :=
  ((allMultipartiteVertices p).flatMap fun u ↦
    ((allMultipartiteVertices p).filter fun v ↦ decide (u.1 < v.1)).map fun v ↦ (u, v))

private lemma mem_allOrderedMultipartitePairs {t : ℕ} (p : Fin t → ℕ)
    {u v : Σ i : Fin t, Fin (p i)} (h : u.1 < v.1) :
    (u, v) ∈ allOrderedMultipartitePairs p := by
  rw [allOrderedMultipartitePairs, List.mem_flatMap]
  refine ⟨u, mem_allMultipartiteVertices p u, List.mem_map.2 ⟨v, ?_, rfl⟩⟩
  exact List.mem_filter.2 ⟨mem_allMultipartiteVertices p v, decide_eq_true h⟩

private lemma image_incidentEdges_completeMultipartiteGraphFin_eq {t : ℕ} {p : Fin t → ℕ}
    (lbl : (Σ i : Fin t, Fin (p i)) → (Σ i : Fin t, Fin (p i)) → ℕ)
    (hsymm : ∀ u v, lbl u v = lbl v u) (v : Σ i : Fin t, Fin (p i)) :
    (incidentEdges (completeMultipartiteGraphFin p) v).image
        (fun e ↦ multipartiteEdgeLabeling lbl hsymm e) =
      (((allMultipartiteVertices p).filter
        (fun w ↦ decide (w.1 ≠ v.1))).map (lbl v)).toFinset := by
  ext x
  simp only [Finset.mem_image, mem_incidentEdges, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, hv, rfl⟩
    rcases e with ⟨s, hs⟩
    obtain ⟨a, b⟩ := s
    have hab : a.1 ≠ b.1 := hs
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · refine ⟨b, ⟨mem_allMultipartiteVertices p b, hab.symm⟩, ?_⟩
      exact (multipartiteEdgeLabeling_apply_eq lbl hsymm ⟨s(v, b), hs⟩ rfl).symm
    · refine ⟨a, ⟨mem_allMultipartiteVertices p a, hab⟩, ?_⟩
      exact (multipartiteEdgeLabeling_apply_eq lbl hsymm ⟨s(a, v), hs⟩ Sym2.eq_swap).symm
  · rintro ⟨w, ⟨_, hwv⟩, rfl⟩
    refine ⟨⟨s(v, w), hwv.symm⟩, Sym2.mem_mk_left _ _, ?_⟩
    exact multipartiteEdgeLabeling_apply_eq lbl hsymm _ rfl

private lemma isKBoundedARLabeling_completeMultipartite_of_checks {t k : ℕ} {p : Fin t → ℕ}
    (lbl : (Σ i : Fin t, Fin (p i)) → (Σ i : Fin t, Fin (p i)) → ℕ)
    (hsymm : ∀ u v, lbl u v = lbl v u)
    (hnodup : ((allOrderedMultipartitePairs p).map (fun pr ↦ lbl pr.1 pr.2)).Nodup)
    (hbnd : (allOrderedMultipartitePairs p).all
      (fun pr ↦ decide (1 ≤ lbl pr.1 pr.2 ∧ lbl pr.1 pr.2 ≤ k)) = true)
    (hchk : (allMultipartiteVertices p).all (fun v ↦
      Nat.checkListSD 1
        (((allMultipartiteVertices p).filter (fun w ↦ decide (w.1 ≠ v.1))).map (lbl v))) =
        true) :
    IsKBoundedARLabeling (completeMultipartiteGraphFin p) k
      (multipartiteEdgeLabeling lbl hsymm) := by
  have hnorm : ∀ e : (completeMultipartiteGraphFin p).edgeSet,
      ∃ u v : Σ i : Fin t, Fin (p i),
        u.1 < v.1 ∧ e.1 = s(u, v) ∧ multipartiteEdgeLabeling lbl hsymm e = lbl u v := by
    intro e
    rcases e with ⟨s, hs⟩
    obtain ⟨a, b⟩ := s
    have hne : a.1 ≠ b.1 := hs
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact ⟨a, b, hlt, rfl, multipartiteEdgeLabeling_apply_eq lbl hsymm ⟨s(a, b), hs⟩ rfl⟩
    · exact absurd heq hne
    · exact ⟨b, a, hgt, Sym2.eq_swap,
        multipartiteEdgeLabeling_apply_eq lbl hsymm ⟨s(a, b), hs⟩ Sym2.eq_swap⟩
  have hinj_on := List.inj_on_of_nodup_map hnodup
  have hfinj : Function.Injective (multipartiteEdgeLabeling lbl hsymm) := by
    intro e₁ e₂ heq
    obtain ⟨u₁, v₁, h1, hs₁, hv₁⟩ := hnorm e₁
    obtain ⟨u₂, v₂, h2, hs₂, hv₂⟩ := hnorm e₂
    rw [hv₁, hv₂] at heq
    have hpr := hinj_on (mem_allOrderedMultipartitePairs p h1)
      (mem_allOrderedMultipartitePairs p h2) heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpr
    exact Subtype.ext (hs₁.trans hs₂.symm)
  refine ⟨⟨hfinj, fun v ↦ ?_⟩, fun e ↦ ?_⟩
  · refine isARVertex_of_injOn_of_hasDistinctSubsetSums hfinj.injOn ?_
    rw [image_incidentEdges_completeMultipartiteGraphFin_eq]
    have hv := (List.all_eq_true.1 hchk) v (mem_allMultipartiteVertices p v)
    exact (Nat.hasDistinctSubsetSums_of_checkListSD hv).1
  · obtain ⟨u, v, huv, _, hv⟩ := hnorm e
    rw [hv]
    have hpr := (List.all_eq_true.1 hbnd) (u, v) (mem_allOrderedMultipartitePairs p huv)
    exact of_decide_eq_true hpr

private def k222Idx (u : Σ i : Fin 3, Fin (![2, 2, 2] i)) : ℕ :=
  2 * u.1.val + u.2.val

private def k222LblNat (a b : ℕ) : ℕ :=
  match min a b, max a b with
  | 0, 2 => 11
  | 0, 3 => 7
  | 0, 4 => 1
  | 0, 5 => 2
  | 1, 2 => 4
  | 1, 3 => 8
  | 1, 4 => 6
  | 1, 5 => 9
  | 2, 4 => 3
  | 2, 5 => 5
  | 3, 4 => 12
  | 3, 5 => 10
  | _, _ => 0

private def k222Lbl (u v : Σ i : Fin 3, Fin (![2, 2, 2] i)) : ℕ :=
  k222LblNat (k222Idx u) (k222Idx v)

private lemma k222Lbl_symm (u v : Σ i : Fin 3, Fin (![2, 2, 2] i)) :
    k222Lbl u v = k222Lbl v u := by
  simp [k222Lbl, k222LblNat, min_comm, max_comm]

/-- Number of edges of $K_{2,2,2}$ (`completeMultipartiteGraphFin ![2, 2, 2]`) is `12`. -/
theorem card_edgeFinset_completeMultipartite_two_two_two :
    (completeMultipartiteGraphFin ![2, 2, 2]).edgeFinset.card = 12 := by
  have h := two_mul_card_edgeFinset_completeMultipartiteGraphFin ![2, 2, 2]
  have hs1 : (∑ i : Fin 3, (![2, 2, 2] : Fin 3 → ℕ) i) = 6 := by decide
  have hs2 : (∑ i : Fin 3, (![2, 2, 2] : Fin 3 → ℕ) i ^ 2) = 12 := by decide
  rw [hs1, hs2] at h
  omega

/-- Concrete positive witness: $K_{2,2,2}$ is an $AR$-graph. -/
theorem isARGraph_completeMultipartite_two_two_two :
    IsARGraph (completeMultipartiteGraphFin ![2, 2, 2]) := by
  refine ⟨multipartiteEdgeLabeling k222Lbl k222Lbl_symm, ?_⟩
  rw [card_edgeFinset_completeMultipartite_two_two_two]
  exact isKBoundedARLabeling_completeMultipartite_of_checks k222Lbl k222Lbl_symm
    (by decide) (by decide) (by decide)

private def k223Idx (u : Σ i : Fin 3, Fin (![2, 2, 3] i)) : ℕ :=
  2 * u.1.val + u.2.val

private def k223LblNat (a b : ℕ) : ℕ :=
  match min a b, max a b with
  | 0, 2 => 13
  | 0, 3 => 14
  | 0, 4 => 15
  | 0, 5 => 3
  | 0, 6 => 6
  | 1, 2 => 16
  | 1, 3 => 8
  | 1, 4 => 1
  | 1, 5 => 2
  | 1, 6 => 12
  | 2, 4 => 5
  | 2, 5 => 4
  | 2, 6 => 10
  | 3, 4 => 7
  | 3, 5 => 11
  | 3, 6 => 9
  | _, _ => 0

private def k223Lbl (u v : Σ i : Fin 3, Fin (![2, 2, 3] i)) : ℕ :=
  k223LblNat (k223Idx u) (k223Idx v)

private lemma k223Lbl_symm (u v : Σ i : Fin 3, Fin (![2, 2, 3] i)) :
    k223Lbl u v = k223Lbl v u := by
  simp [k223Lbl, k223LblNat, min_comm, max_comm]

/-- Number of edges of $K_{2,2,3}$ (`completeMultipartiteGraphFin ![2, 2, 3]`) is `16`. -/
theorem card_edgeFinset_completeMultipartite_two_two_three :
    (completeMultipartiteGraphFin ![2, 2, 3]).edgeFinset.card = 16 := by
  have h := two_mul_card_edgeFinset_completeMultipartiteGraphFin ![2, 2, 3]
  have hs1 : (∑ i : Fin 3, (![2, 2, 3] : Fin 3 → ℕ) i) = 7 := by decide
  have hs2 : (∑ i : Fin 3, (![2, 2, 3] : Fin 3 → ℕ) i ^ 2) = 17 := by decide
  rw [hs1, hs2] at h
  omega

/-- Concrete positive witness: $K_{2,2,3}$ is an $AR$-graph. -/
theorem isARGraph_completeMultipartite_two_two_three :
    IsARGraph (completeMultipartiteGraphFin ![2, 2, 3]) := by
  refine ⟨multipartiteEdgeLabeling k223Lbl k223Lbl_symm, ?_⟩
  rw [card_edgeFinset_completeMultipartite_two_two_three]
  exact isKBoundedARLabeling_completeMultipartite_of_checks k223Lbl k223Lbl_symm
    (by decide) (by decide) (by decide)

end PositiveWitnesses

section NegativeCases

/-- High-label vertex-covering obstruction: in any $AR$-graph `G`, if every vertex in `S` has
degree at least `d` (`1 ≤ d`), then `S.card ≤ 2 * (G.edgeFinset.card + 1 - ES(d))`. -/
private lemma card_vertices_le_two_mul_high_labels {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj] (hAR : IsARGraph G)
    {d : ℕ} (hd : 1 ≤ d) {S : Finset V} (hdeg : ∀ v ∈ S, d ≤ G.degree v) :
    S.card ≤ 2 * (G.edgeFinset.card + 1 - Nat.esSeq d) := by
  classical
  obtain ⟨f, hf, hbound⟩ := hAR
  let m := G.edgeFinset.card
  let Ehigh : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ Nat.esSeq d ≤ f e
  have hEhigh_card : Ehigh.card ≤ m + 1 - Nat.esSeq d := by
    have hinj : (Ehigh : Set G.edgeSet).InjOn f := fun _ _ _ _ h ↦ hf.1 h
    have hsub : Ehigh.image (fun e ↦ f e) ⊆ Finset.Icc (Nat.esSeq d) m := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 he).2, (hbound e).2⟩
    calc
      Ehigh.card = (Ehigh.image (fun e ↦ f e)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc (Nat.esSeq d) m).card := Finset.card_le_card hsub
      _ = m + 1 - Nat.esSeq d := by rw [Nat.card_Icc]
  have hcov : S ⊆ Ehigh.biUnion (fun e ↦ e.1.toFinset) := by
    intro v hv
    let Av := (incidentEdges G v).image (fun e ↦ f e)
    have hcardv : Av.card = G.degree v := by
      rw [Finset.card_image_of_injOn hf.1.injOn, card_incidentEdges_eq_degree]
    have hsdv := (hf.2 v).hasDistinctSubsetSums_image
    have hex : ∃ e ∈ incidentEdges G v, Nat.esSeq d ≤ f e := by
      by_contra! hlt
      have hsubv : Av ⊆ Finset.Icc 1 (Nat.esSeq d - 1) := fun x hx ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_Icc.2 ⟨(hbound e).1, Nat.le_pred_of_lt (hlt e he)⟩
      have hes := (Nat.esSeq_mono (hdeg v hv)).trans
        (Nat.esSeq_le_of_subset_Icc hsubv hcardv hsdv)
      have hpos : 0 < Nat.esSeq d := Nat.esSeq_pos hd
      omega
    obtain ⟨e, he, hfe⟩ := hex
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, hfe⟩,
      Sym2.mem_toFinset.2 (mem_incidentEdges.1 he)⟩
  calc
    S.card ≤ (Ehigh.biUnion fun e ↦ e.1.toFinset).card := Finset.card_le_card hcov
    _ ≤ ∑ e ∈ Ehigh, e.1.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ Ehigh, 2 := Finset.sum_le_sum fun e _ ↦ by
        rw [Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.2)]
    _ = 2 * Ehigh.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * (m + 1 - Nat.esSeq d) := Nat.mul_le_mul_left 2 hEhigh_card

/-- Number of edges of $K_{3,3,3}$ (`completeMultipartiteGraphFin ![3, 3, 3]`) is `27`. -/
theorem card_edgeFinset_completeMultipartite_three_three_three :
    (completeMultipartiteGraphFin ![3, 3, 3]).edgeFinset.card = 27 := by
  have h := two_mul_card_edgeFinset_completeMultipartiteGraphFin ![3, 3, 3]
  have hs1 : (∑ i : Fin 3, (![3, 3, 3] : Fin 3 → ℕ) i) = 9 := by decide
  have hs2 : (∑ i : Fin 3, (![3, 3, 3] : Fin 3 → ℕ) i ^ 2) = 27 := by decide
  rw [hs1, hs2] at h
  omega

/-- $K_{3,3,3}$ is not an $AR$-graph: all `9` vertices have degree `6` (`ES(6) = 24`), while at
most `4` labels in `{24, 25, 26, 27}` can cover at most `8` vertices. -/
theorem not_isARGraph_completeMultipartite_three_three_three :
    ¬ IsARGraph (completeMultipartiteGraphFin ![3, 3, 3]) := by
  intro hAR
  have hdeg : ∀ v ∈ (Finset.univ : Finset (Σ i : Fin 3, Fin (![3, 3, 3] i))),
      6 ≤ (completeMultipartiteGraphFin ![3, 3, 3]).degree v := by
    rintro ⟨i, _⟩ _
    rw [degree_completeMultipartiteGraphFin]
    dsimp only
    fin_cases i <;> decide
  have hcov := card_vertices_le_two_mul_high_labels (completeMultipartiteGraphFin ![3, 3, 3]) hAR
    (d := 6) (by decide) hdeg
  rw [card_edgeFinset_completeMultipartite_three_three_three, Nat.esSeq_six] at hcov
  have hcard : (Finset.univ : Finset (Σ i : Fin 3, Fin (![3, 3, 3] i))).card = 9 := by
    rw [Finset.card_univ, Fintype.card_sigma]
    decide
  rw [hcard] at hcov
  omega

/-- Proof-discrepancy witness: $K_{2,2,2,2}$ has `24` edges and maximum degree `6`, so
`m(K_{2,2,2,2}) = ES(Δ(K_{2,2,2,2})) = 24` (equality rather than strict inequality). -/
theorem card_edgeFinset_completeMultipartite_four_twos_eq_esSeq :
    (completeMultipartiteGraphFin ![2, 2, 2, 2]).edgeFinset.card = 24 ∧
      Nat.esSeq (completeMultipartiteGraphFin ![2, 2, 2, 2]).maxDegree = 24 := by
  have hm : (completeMultipartiteGraphFin ![2, 2, 2, 2]).edgeFinset.card = 24 := by
    have h := two_mul_card_edgeFinset_completeMultipartiteGraphFin ![2, 2, 2, 2]
    have hs1 : (∑ i : Fin 4, (![2, 2, 2, 2] : Fin 4 → ℕ) i) = 8 := by decide
    have hs2 : (∑ i : Fin 4, (![2, 2, 2, 2] : Fin 4 → ℕ) i ^ 2) = 16 := by decide
    rw [hs1, hs2] at h
    omega
  have hmax : (completeMultipartiteGraphFin ![2, 2, 2, 2]).maxDegree = 6 := by
    rw [maxDegree_completeMultipartiteGraphFin (by decide) ![2, 2, 2, 2]
      (fun i ↦ by fin_cases i <;> decide)]
    decide
  exact ⟨hm, by rw [hmax, Nat.esSeq_six]⟩

/-- $K_{2,2,2,2}$ is not an $AR$-graph: all `8` vertices have degree `6` (`ES(6) = 24`), while
only the single label `24` lies in `{24}` and covers at most `2` vertices. -/
theorem not_isARGraph_completeMultipartite_four_twos :
    ¬ IsARGraph (completeMultipartiteGraphFin ![2, 2, 2, 2]) := by
  intro hAR
  have hdeg : ∀ v ∈ (Finset.univ : Finset (Σ i : Fin 4, Fin (![2, 2, 2, 2] i))),
      6 ≤ (completeMultipartiteGraphFin ![2, 2, 2, 2]).degree v := by
    rintro ⟨i, _⟩ _
    rw [degree_completeMultipartiteGraphFin]
    dsimp only
    fin_cases i <;> decide
  have hcov :=
    card_vertices_le_two_mul_high_labels (completeMultipartiteGraphFin ![2, 2, 2, 2]) hAR
      (d := 6) (by decide) hdeg
  rw [card_edgeFinset_completeMultipartite_four_twos_eq_esSeq.1, Nat.esSeq_six] at hcov
  have hcard : (Finset.univ : Finset (Σ i : Fin 4, Fin (![2, 2, 2, 2] i))).card = 8 := by
    rw [Finset.card_univ, Fintype.card_sigma]
    decide
  rw [hcard] at hcov
  omega

/-- Structural edge-to-max-degree inequality for complete multipartite graphs with `3 ≤ t` parts:
`2 * s ≤ Δ`, `2 * N ≤ 3 * Δ`, and `4 * m ≤ 3 * Δ ^ 2`. -/
private lemma four_mul_card_edgeFinset_le_three_mul_maxDegree_sq {t : ℕ} (ht : 3 ≤ t)
    (p : Fin t → ℕ) (hp : ∀ i, 2 ≤ p i) :
    let s := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p
    let N := ∑ i, p i
    let d := (completeMultipartiteGraphFin p).maxDegree
    2 * s ≤ d ∧ 2 * N ≤ 3 * d ∧
      4 * (completeMultipartiteGraphFin p).edgeFinset.card ≤ 3 * d ^ 2 := by
  let hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let s := Finset.univ.inf' hne p
  let N := ∑ i, p i
  let d := (completeMultipartiteGraphFin p).maxDegree
  change 2 * s ≤ d ∧ 2 * N ≤ 3 * d ∧
    4 * (completeMultipartiteGraphFin p).edgeFinset.card ≤ 3 * d ^ 2
  have hp1 : ∀ i, 1 ≤ p i := fun i ↦ (by decide : 1 ≤ 2).trans (hp i)
  have hd_eq : d = N - s := maxDegree_completeMultipartiteGraphFin (by omega) p hp1
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne p
  have hs_eq : s = p i₀ := hi₀
  have hN_split : ∑ i ∈ Finset.univ.erase i₀, p i + p i₀ = N :=
    Finset.sum_erase_add Finset.univ p (Finset.mem_univ i₀)
  have herase_ge : (t - 1) * s ≤ ∑ i ∈ Finset.univ.erase i₀, p i := by
    calc
      (t - 1) * s = (Finset.univ.erase i₀).card * s := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      _ = ∑ _i ∈ Finset.univ.erase i₀, s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, p i :=
        Finset.sum_le_sum fun i _ ↦ Finset.inf'_le p (Finset.mem_univ i)
  have h2s : 2 * s ≤ d := by
    have ht2 : 2 * s ≤ (t - 1) * s := Nat.mul_le_mul_right s (by omega)
    omega
  have h2N : 2 * N ≤ 3 * d := by
    have hsN : s ≤ N := by
      rw [hs_eq]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    omega
  have h4m : 4 * (completeMultipartiteGraphFin p).edgeFinset.card ≤ 3 * d ^ 2 := by
    have hsum_deg := (completeMultipartiteGraphFin p).sum_degrees_eq_twice_card_edges
    have hsum_le : ∑ v : Σ i : Fin t, Fin (p i), (completeMultipartiteGraphFin p).degree v ≤
        N * d := by
      calc
        ∑ v : Σ i : Fin t, Fin (p i), (completeMultipartiteGraphFin p).degree v
            ≤ ∑ _v : Σ i : Fin t, Fin (p i), d :=
          Finset.sum_le_sum fun v _ ↦ (completeMultipartiteGraphFin p).degree_le_maxDegree v
        _ = N * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, smul_eq_mul]
          simp [N]
    have h2m_le : 2 * (completeMultipartiteGraphFin p).edgeFinset.card ≤ N * d := by
      rwa [hsum_deg] at hsum_le
    calc
      4 * (completeMultipartiteGraphFin p).edgeFinset.card
          = 2 * (2 * (completeMultipartiteGraphFin p).edgeFinset.card) := by ring
      _ ≤ 2 * (N * d) := Nat.mul_le_mul_left 2 h2m_le
      _ = 2 * N * d := by ring
      _ ≤ 3 * d * d := Nat.mul_le_mul_right d h2N
      _ = 3 * d ^ 2 := by ring
  exact ⟨h2s, h2N, h4m⟩

private lemma three_mul_cube_add_eight_le_four_mul_two_pow {d : ℕ} (hd : 10 ≤ d) :
    3 * d ^ 3 + 8 ≤ 4 * 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hstep : 3 * (10 + u + 1) ^ 3 + 8 ≤ 2 * (3 * (10 + u) ^ 3 + 8) := by
      have hid : 3 * (10 + u + 1) ^ 3 + 8 + (3 * u ^ 3 + 81 * u ^ 2 + 711 * u + 2015) =
          2 * (3 * (10 + u) ^ 3 + 8) := by ring
      omega
    calc
      3 * (10 + u + 1) ^ 3 + 8 ≤ 2 * (3 * (10 + u) ^ 3 + 8) := hstep
      _ ≤ 2 * (4 * 2 ^ (10 + u)) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (10 + u + 1) := by ring

private lemma sixty_lt_esSeq_nine : 60 < Nat.esSeq 9 := by
  by_contra! hle
  have h4 := Nat.four_pow_sub_one_le_three_mul_topSqSum_esSeq 9
  have hmono := Nat.topSqSum_mono_left (k := 9) hle
  have hlt : 3 * Nat.topSqSum 60 9 < 4 ^ 9 - 1 := by
    simp only [Nat.topSqSum_succ_right, Nat.topSqSum_zero_right]
    decide
  omega

private lemma forty_eight_lt_esSeq_eight : 48 < Nat.esSeq 8 := by
  by_contra! hle
  have h4 := Nat.four_pow_sub_one_le_three_mul_topSqSum_esSeq 8
  have hmono := Nat.topSqSum_mono_left (k := 8) hle
  have hlt : 3 * Nat.topSqSum 48 8 < 4 ^ 8 - 1 := by
    simp only [Nat.topSqSum_succ_right, Nat.topSqSum_zero_right]
    decide
  omega

private lemma not_isARGraph_of_maxDegree_ge_seven {t : ℕ} (ht : 3 ≤ t)
    (p : Fin t → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hd : 7 ≤ (completeMultipartiteGraphFin p).maxDegree) :
    ¬ IsARGraph (completeMultipartiteGraphFin p) := by
  obtain ⟨_, _, h4m⟩ := four_mul_card_edgeFinset_le_three_mul_maxDegree_sq ht p hp
  set m := (completeMultipartiteGraphFin p).edgeFinset.card
  set d := (completeMultipartiteGraphFin p).maxDegree
  change 4 * m ≤ 3 * d ^ 2 at h4m
  refine not_isARGraph_of_card_edgeFinset_lt_esSeq_maxDegree _ ?_
  change m < Nat.esSeq d
  by_cases hd10 : 10 ≤ d
  · have hcube := three_mul_cube_add_eight_le_four_mul_two_pow hd10
    have hdm : 4 * (d * m) ≤ 3 * d ^ 3 := by
      calc
        4 * (d * m) = d * (4 * m) := by ring
        _ ≤ d * (3 * d ^ 2) := Nat.mul_le_mul_left d h4m
        _ = 3 * d ^ 3 := by ring
    have h1le : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hlt_pow : d * m < 2 ^ d - 1 := by omega
    have hes := Nat.two_pow_sub_one_le_mul_esSeq d
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt_pow hes)
  · interval_cases d
    · rw [Nat.esSeq_seven]
      omega
    · exact lt_of_le_of_lt (by omega : m ≤ 48) forty_eight_lt_esSeq_eight
    · exact lt_of_le_of_lt (by omega : m ≤ 60) sixty_lt_esSeq_nine

private lemma not_isARGraph_of_maxDegree_eq_six {t : ℕ} (ht : 3 ≤ t)
    (p : Fin t → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hd : (completeMultipartiteGraphFin p).maxDegree = 6) :
    ¬ IsARGraph (completeMultipartiteGraphFin p) := by
  let hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set s := Finset.univ.inf' hne p
  set N := ∑ i, p i
  obtain ⟨h2s, _, _⟩ := four_mul_card_edgeFinset_le_three_mul_maxDegree_sq ht p hp
  change 2 * s ≤ (completeMultipartiteGraphFin p).maxDegree at h2s
  rw [hd] at h2s
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne p
  have hs_eq : s = p i₀ := hi₀
  have hs_ge2 : 2 ≤ s := by rw [hs_eq]; exact hp i₀
  have hp1 : ∀ i, 1 ≤ p i := fun i ↦ (by decide : 1 ≤ 2).trans (hp i)
  have hd_eq : 6 = N - s :=
    hd.symm.trans (maxDegree_completeMultipartiteGraphFin (by omega) p hp1)
  have hsN : s ≤ N := by
    rw [hs_eq]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have ht_sum : t * s ≤ N := by
    calc
      t * s = (Finset.univ : Finset (Fin t)).card * s := by
        rw [Finset.card_univ, Fintype.card_fin]
      _ = ∑ _i : Fin t, s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i : Fin t, p i := Finset.sum_le_sum fun i _ ↦ Finset.inf'_le p (Finset.mem_univ i)
  have hs_le3 : s ≤ 3 := by omega
  interval_cases hs_val : s
  · -- Case s = 2: N = 8 and 2 * t ≤ 8, so t = 3 or t = 4.
    have hN8 : N = 8 := by omega
    have ht_cases : t = 3 ∨ t = 4 := by
      have : t * 2 ≤ 8 := by simpa [hs_val, hN8] using ht_sum
      omega
    rcases ht_cases with rfl | rfl
    · -- t = 3, N = 8, each p i ≥ 2 ⇒ {p 0, p 1, p 2} is (2,2,4) or (2,3,3), so ∑ p i ^ 2 ≥ 22,
      -- giving 2 * m = 64 - ∑ p i ^ 2 ≤ 42 ⇒ m ≤ 21 < 24 = ES(6).
      have hsum3 : p 0 + p 1 + p 2 = 8 := by
        have h := hN8
        change ∑ i : Fin 3, p i = 8 at h
        rw [Fin.sum_univ_three] at h
        omega
      have hp0 := hp 0; have hp1' := hp 1; have hp2 := hp 2
      have hsq_ge : 22 ≤ ∑ i : Fin 3, p i ^ 2 := by
        rw [Fin.sum_univ_three]
        have hp0_le : p 0 ≤ 4 := by omega
        have hp1_le : p 1 ≤ 4 := by omega
        have hp2_le : p 2 ≤ 4 := by omega
        interval_cases p 0 <;> interval_cases p 1 <;> interval_cases p 2 <;> omega
      have h2m := two_mul_card_edgeFinset_completeMultipartiteGraphFin p
      change 2 * (completeMultipartiteGraphFin p).edgeFinset.card =
        N ^ 2 - ∑ i : Fin 3, p i ^ 2 at h2m
      rw [hN8] at h2m
      refine not_isARGraph_of_card_edgeFinset_lt_esSeq_maxDegree _ ?_
      rw [hd, Nat.esSeq_six]
      omega
    · -- t = 4, N = 8, each p i ≥ 2 ⇒ p i = 2 for all i, isomorphic to ![2, 2, 2, 2].
      have hsum4 : p 0 + p 1 + p 2 + p 3 = 8 := by
        have h := hN8
        change ∑ i : Fin 4, p i = 8 at h
        rw [Fin.sum_univ_four] at h
        omega
      have hp0 := hp 0; have hp1' := hp 1; have hp2 := hp 2; have hp3 := hp 3
      have hp_all2 : ∀ i : Fin 4, p i = 2 := by
        intro i
        fin_cases i
        · exact (by omega : p 0 = 2)
        · exact (by omega : p 1 = 2)
        · exact (by omega : p 2 = 2)
        · exact (by omega : p 3 = 2)
      let φ := completeMultipartiteCongrIso (p₁ := p) (p₂ := ![2, 2, 2, 2]) rfl
        (fun i ↦ by rw [hp_all2 i]; fin_cases i <;> rfl)
      rw [Iso.isARGraph_iff φ]
      exact not_isARGraph_completeMultipartite_four_twos
  · -- Case s = 3: N = 9 and 3 * t ≤ 9, so t = 3 and every p i = 3, isomorphic to ![3, 3, 3].
    have hN9 : N = 9 := by omega
    have ht_eq3 : t = 3 := by
      have : t * 3 ≤ 9 := by simpa [hs_val, hN9] using ht_sum
      omega
    subst ht_eq3
    have hsum3 : p 0 + p 1 + p 2 = 9 := by
      have h := hN9
      change ∑ i : Fin 3, p i = 9 at h
      rw [Fin.sum_univ_three] at h
      omega
    have hp0 : 3 ≤ p 0 := by
      have := Finset.inf'_le p (Finset.mem_univ (0 : Fin 3))
      change s ≤ p 0 at this
      omega
    have hp1' : 3 ≤ p 1 := by
      have := Finset.inf'_le p (Finset.mem_univ (1 : Fin 3))
      change s ≤ p 1 at this
      omega
    have hp2 : 3 ≤ p 2 := by
      have := Finset.inf'_le p (Finset.mem_univ (2 : Fin 3))
      change s ≤ p 2 at this
      omega
    have hp_all3 : ∀ i : Fin 3, p i = 3 := by
      intro i
      fin_cases i
      · exact (by omega : p 0 = 3)
      · exact (by omega : p 1 = 3)
      · exact (by omega : p 2 = 3)
    let φ := completeMultipartiteCongrIso (p₁ := p) (p₂ := ![3, 3, 3]) rfl
      (fun i ↦ by rw [hp_all3 i]; fin_cases i <;> rfl)
    rw [Iso.isARGraph_iff φ]
    exact not_isARGraph_completeMultipartite_three_three_three

end NegativeCases

section MainCharacterization

/-- Among complete multipartite graphs with `3 ≤ t` partite sets each having at least `2`
vertices, the only $AR$-graphs are $K_{2,2,2}$ and $K_{2,2,3}$ (up to permutation of parts). -/
theorem isARGraph_completeMultipartiteGraphFin_iff {t : ℕ} (ht : 3 ≤ t)
    (p : Fin t → ℕ) (hp : ∀ i, 2 ≤ p i) :
    IsARGraph (completeMultipartiteGraphFin p) ↔
      t = 3 ∧ ((∀ i, p i = 2) ∨ ∃ i₀ : Fin t, p i₀ = 3 ∧ ∀ i ≠ i₀, p i = 2) := by
  constructor
  · intro hAR
    let hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    set s := Finset.univ.inf' hne p
    set N := ∑ i, p i
    set d := (completeMultipartiteGraphFin p).maxDegree
    obtain ⟨h2s, _, _⟩ := four_mul_card_edgeFinset_le_three_mul_maxDegree_sq ht p hp
    change 2 * s ≤ d at h2s
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne p
    have hs_eq : s = p i₀ := hi₀
    have hs_ge2 : 2 ≤ s := by rw [hs_eq]; exact hp i₀
    have hd_ge4 : 4 ≤ d := by omega
    by_cases hd7 : 7 ≤ d
    · exact absurd hAR (not_isARGraph_of_maxDegree_ge_seven ht p hp hd7)
    · have hp1 : ∀ i, 1 ≤ p i := fun i ↦ (by decide : 1 ≤ 2).trans (hp i)
      have hd_eq : d = N - s := maxDegree_completeMultipartiteGraphFin (by omega) p hp1
      have hsN : s ≤ N := by
        rw [hs_eq]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      have ht_sum : t * 2 ≤ N := by
        calc
          t * 2 = (Finset.univ : Finset (Fin t)).card * 2 := by
            rw [Finset.card_univ, Fintype.card_fin]
          _ = ∑ _i : Fin t, 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i : Fin t, p i := Finset.sum_le_sum fun i _ ↦ hp i
      interval_cases hd_val : d
      · -- d = 4: 2 * s ≤ 4 ⇒ s = 2, N = 6, 2 * t ≤ 6 ⇒ t = 3 and ∀ i, p i = 2.
        have hs2 : s = 2 := by omega
        have hN6 : N = 6 := by omega
        have ht3 : t = 3 := by omega
        subst ht3
        refine ⟨rfl, Or.inl ?_⟩
        have hsum3 : p 0 + p 1 + p 2 = 6 := by
          have h := hN6
          change ∑ i : Fin 3, p i = 6 at h
          rw [Fin.sum_univ_three] at h
          omega
        have hp0 := hp 0; have hp1' := hp 1; have hp2 := hp 2
        intro i
        fin_cases i
        · exact (by omega : p 0 = 2)
        · exact (by omega : p 1 = 2)
        · exact (by omega : p 2 = 2)
      · -- d = 5: 2 * s ≤ 5 ⇒ s = 2, N = 7, 2 * t ≤ 7 ⇒ t = 3 and one part is 3, others 2.
        have hs2 : s = 2 := by omega
        have hN7 : N = 7 := by omega
        have ht3 : t = 3 := by omega
        subst ht3
        refine ⟨rfl, Or.inr ?_⟩
        have hsum3 : p 0 + p 1 + p 2 = 7 := by
          have h := hN7
          change ∑ i : Fin 3, p i = 7 at h
          rw [Fin.sum_univ_three] at h
          omega
        have hp0 := hp 0; have hp1' := hp 1; have hp2 := hp 2
        have hp0_le : p 0 ≤ 3 := by omega
        have hp1_le : p 1 ≤ 3 := by omega
        interval_cases h0 : p 0 <;> interval_cases h1 : p 1
        · have h2 : p 2 = 3 := by omega
          refine ⟨2, h2, fun i hi ↦ ?_⟩
          fin_cases i
          · exact h0
          · exact h1
          · exact absurd rfl hi
        · have h2 : p 2 = 2 := by omega
          refine ⟨1, h1, fun i hi ↦ ?_⟩
          fin_cases i
          · exact h0
          · exact absurd rfl hi
          · exact h2
        · have h2 : p 2 = 2 := by omega
          refine ⟨0, h0, fun i hi ↦ ?_⟩
          fin_cases i
          · exact absurd rfl hi
          · exact h1
          · exact h2
        · omega
      · exact absurd hAR (not_isARGraph_of_maxDegree_eq_six ht p hp hd_val)
  · rintro ⟨rfl, hcases⟩
    rcases hcases with hall2 | ⟨i₀, hi₀, hrest⟩
    · let φ := completeMultipartiteCongrIso (p₁ := p) (p₂ := ![2, 2, 2]) rfl
        (fun i ↦ by rw [hall2 i]; fin_cases i <;> rfl)
      exact (Iso.isARGraph_iff φ).2 isARGraph_completeMultipartite_two_two_two
    · let π : Equiv.Perm (Fin 3) := Equiv.swap i₀ 2
      have hcomp : ∀ i : Fin 3, (p ∘ π) i = (![2, 2, 3] : Fin 3 → ℕ) i := by
        intro i
        dsimp only [Function.comp_apply, π]
        fin_cases i
        · have hne : Equiv.swap i₀ (2 : Fin 3) 0 ≠ i₀ := by
            fin_cases i₀ <;> decide
          exact hrest _ hne
        · have hne : Equiv.swap i₀ (2 : Fin 3) 1 ≠ i₀ := by
            fin_cases i₀ <;> decide
          exact hrest _ hne
        · simpa [Equiv.swap_apply_right] using hi₀
      let φ₁ := completeMultipartitePermIso p π
      let φ₂ := completeMultipartiteCongrIso (p₁ := p ∘ π) (p₂ := ![2, 2, 3]) rfl
        (fun i ↦ by simpa using hcomp i)
      exact (Iso.isARGraph_iff φ₁).1
        ((Iso.isARGraph_iff φ₂).2 isARGraph_completeMultipartite_two_two_three)

end MainCharacterization

end Papers.arxiv_2502_19182
