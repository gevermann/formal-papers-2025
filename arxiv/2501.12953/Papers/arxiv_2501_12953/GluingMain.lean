module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Jun Gao, Hong Liu, "Bipartite Turán problems via graph gluing",
   arXiv:2501.12953, https://arxiv.org/abs/2501.12953 (DOI: https://doi.org/10.1112/blms.70243).
   Copyright © 2025 Zichao Dong, Jun Gao, Hong Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2501_12953.Defs
public import Papers.arxiv_2501_12953.GluingKey

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_12953.BasicLemmas
import Papers.arxiv_2501_12953.CriticalConstruction
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Main Gluing Theorems and Disproof of the Erdős–Simonovits Degeneracy Conjecture

This module deduces the same-part self-gluing theorem, the equivalence of the three gluing and
Zarankiewicz conjectures, and the disproof of the Erdős–Simonovits degeneracy conjecture for
every `r ≥ 2` from the key dense-bipartite gluing lemma in `GluingKey`, following Zichao Dong,
Jun Gao, and Hong Liu, *Bipartite Turán problems via graph gluing* (`arXiv:2501.12953`).

## Main declarations

- `SimpleGraph.extremalNumber_vertexGlue_isTheta_of_same_part`: for a connected bipartite graph
  `H` with at least two edges and vertices `u, v` in the same bipartition class,
  `ex(n, H^u ⊙ H^v) = Θ(ex(n, H))`.
- `SimpleGraph.gluing_conjectures_tfae`,
  `SimpleGraph.gluingExtremalConjecture_iff_gluingSelfExtremalConjecture`,
  `SimpleGraph.gluingSelfExtremalConjecture_iff_erdosSimonovitsZarankiewiczConjecture`,
  `SimpleGraph.gluingExtremalConjecture_iff_erdosSimonovitsZarankiewiczConjecture`:
  equivalence of the general gluing, self-gluing, and Erdős–Simonovits Zarankiewicz conjectures.
- `SimpleGraph.not_erdosSimonovitsDegeneracyConjecture`,
  `SimpleGraph.not_erdosSimonovitsDegeneracyConjecture_two`: disproof of the Erdős–Simonovits
  degeneracy conjecture for every `r ≥ 2` and in particular for `r = 2`.

## Source correspondence

Corresponds to `turan_merge_arxiv.tex` (`arXiv:2501.12953`):
- Section 1 (lines 108–189): disproof of `\label{conj:r}` (`\label{conj:r=2}`) via critical
  `r`-degenerate graphs and same-part gluing (`not_erdosSimonovitsDegeneracyConjecture`,
  `not_erdosSimonovitsDegeneracyConjecture_two`).
- Section 2 (lines 217–249): `\label{thm: main 1}` (`gluing_conjectures_tfae`) and
  `\label{thm: main 2}` (`extremalNumber_vertexGlue_isTheta_of_same_part`).
-/

@[expose] public section

open Asymptotics Filter Finset SimpleGraph

namespace Papers.arxiv_2501_12953

/-! ### 1. Zarankiewicz and Connected-Component Helpers -/

section ZarankiewiczHelpers

private lemma zarankiewiczGraph_eq_zero_of_card_edgeSet_le_one {W : Type*} [Fintype W]
    (H : SimpleGraph W) {A B : Set W} (hBip : H.IsBipartiteWith A B)
    (hE : H.edgeSet.ncard ≤ 1) {n : ℕ} (hn : Fintype.card W ≤ n) :
    zarankiewiczGraph n n H A B = 0 := by
  classical
  rw [← Nat.le_zero, zarankiewiczGraph_le_iff]; intro G _ hG hno
  by_contra hpos; push Not at hpos
  let L' : Finset (Fin n ⊕ Fin n) := (Finset.univ : Finset (Fin n)).image Sum.inl
  let R' : Finset (Fin n ⊕ Fin n) := (Finset.univ : Finset (Fin n)).image Sum.inr
  have hLR' : Disjoint L' R' := Finset.disjoint_left.mpr fun _ hL hR ↦ by
    rcases mem_image.mp hL with ⟨_, _, rfl⟩
    rcases mem_image.mp hR with ⟨_, _, h⟩; cases h
  have hcardL' : Fintype.card W ≤ L'.card := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]; exact hn
  have hcardR' : Fintype.card W ≤ R'.card := by
    rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]; exact hn
  suffices hcopy : ∃ g : Copy H G, (∀ x ∈ A, g x ∈ L') ∧ (∀ y ∈ B, g y ∈ R') ∧ ∀ w, g w ∈ L' ∪ R' by
    obtain ⟨g, hgA, hgB, -⟩ := hcopy
    exact hno ⟨g, fun x hx ↦ let ⟨a, _, ha⟩ := mem_image.mp (hgA x hx); ⟨a, ha.symm⟩,
      fun y hy ↦ let ⟨b, _, hb⟩ := mem_image.mp (hgB y hy); ⟨b, hb.symm⟩⟩
  by_cases h0 : H.edgeSet.ncard = 0
  · have hnoE : ∀ x y, ¬ H.Adj x y := fun x y hxy ↦ by
      have := (Set.ncard_pos (Set.toFinite H.edgeSet)).mpr ⟨s(x, y), hxy⟩; omega
    exact extend_bipartite_copy hBip hLR' hcardL' hcardR' ∅ (fun x y h ↦ (hnoE x y h).elim)
      (fun x ↦ absurd x.2 (notMem_empty _)) (fun x ↦ absurd x.2 (notMem_empty _))
      (fun x _ h ↦ (hnoE _ _ h).elim) (fun x ↦ absurd x.2 (notMem_empty _))
      (fun x ↦ absurd x.2 (notMem_empty _))
  · obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp (by omega : H.edgeSet.ncard = 1)
    induction e using Sym2.ind with | _ x₀ y₀ =>
      have hxy₀ : H.Adj x₀ y₀ := by have : s(x₀, y₀) ∈ H.edgeSet := he_eq ▸ rfl; exact this
      obtain ⟨a₀, b₀, ha₀, hb₀, hEdge⟩ : ∃ a₀ b₀ : W, a₀ ∈ A ∧ b₀ ∈ B ∧ H.edgeSet = {s(a₀, b₀)} :=
        (hBip.mem_of_adj hxy₀).elim (fun ⟨h1, h2⟩ ↦ ⟨x₀, y₀, h1, h2, he_eq⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨y₀, x₀, h2, h1, by rw [he_eq, Sym2.eq_swap]⟩)
      have ha₀B : a₀ ∉ B := Set.disjoint_left.mp hBip.disjoint ha₀
      obtain ⟨eG, heG⟩ := card_pos.mp hpos
      induction eG using Sym2.ind with | _ p q =>
        have hpq : G.Adj p q := mem_edgeFinset.mp heG
        obtain ⟨l₀, r₀, hlr⟩ : ∃ l₀ r₀ : Fin n, G.Adj (Sum.inl l₀) (Sum.inr r₀) := by
          have hcb := hG hpq
          rcases p with l | r <;> rcases q with l' | r'
          · simp at hcb
          · exact ⟨l, r', hpq⟩
          · exact ⟨l', r, hpq.symm⟩
          · simp at hcb
        refine extend_bipartite_copy hBip hLR' hcardL' hcardR' {a₀, b₀} ?_
          (fun w ↦ if w.1 = a₀ then Sum.inl l₀ else Sum.inr r₀) ?_ ?_ ?_ ?_
        · intro x y hxy
          have hmem : s(x, y) ∈ ({s(a₀, b₀)} : Set (Sym2 W)) := hEdge ▸ hxy
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp
        · rintro ⟨x, hx⟩ ⟨y, hy⟩ hEq
          simp only [mem_insert, mem_singleton] at hx hy
          by_cases hxa : x = a₀ <;> by_cases hya : y = a₀ <;>
            simp only [hxa, hya, ↓reduceIte] at hEq
          · exact Subtype.ext (hxa.trans hya.symm)
          · cases hEq
          · cases hEq
          · exact Subtype.ext ((hx.resolve_left hxa).trans (hy.resolve_left hya).symm)
        · rintro ⟨x, _⟩ ⟨y, _⟩ hxy
          have hmem : s(x, y) ∈ ({s(a₀, b₀)} : Set (Sym2 W)) := hEdge ▸ hxy
          have hab : a₀ ≠ b₀ := fun h ↦ ha₀B (h ▸ hb₀)
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hab.symm, hlr]
          · simp [hab.symm, hlr.symm]
        · rintro ⟨x, hx⟩ hxB
          have hxa : x = a₀ := (mem_insert.mp hx).resolve_right
            fun h ↦ hxB ((mem_singleton.mp h) ▸ hb₀)
          simp [hxa, L']
        · rintro ⟨x, hx⟩ hxB
          have hxa : x ≠ a₀ := fun h ↦ ha₀B (h ▸ hxB)
          simp [hxa, R']

private lemma isPartPreservingCopy_of_isAcyclic_of_minDegree {n : ℕ}
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    {S : Finset (Fin n ⊕ Fin n)} (M : ℕ)
    (hdeg : ∀ x : S, M ≤ (G.induce (S : Set (Fin n ⊕ Fin n))).degree x)
    (hLcard : M ≤ (Finset.univ.filter fun x : S ↦ x.1.isLeft).card)
    (hRcard : M ≤ (Finset.univ.filter fun x : S ↦ x.1.isRight).card) :
    ∀ (k : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) {A B : Set W},
      Fintype.card W = k → k ≤ M → H.IsAcyclic → H.IsBipartiteWith A B →
      ∃ f : Copy H (G.induce (S : Set (Fin n ⊕ Fin n))),
        (∀ x ∈ A, ∃ a, (f x : Fin n ⊕ Fin n) = Sum.inl a) ∧
        (∀ y ∈ B, ∃ b, (f y : Fin n ⊕ Fin n) = Sum.inr b)
  | 0, W, _, _, _, _, hcard, _, _, _ => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩, fun a ↦ isEmptyElim a⟩,
      fun x ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩
  | k + 1, W, _, H, A, B, hcard, hkM, hacyc, hBip => by
    classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w, hw_deg⟩ := hacyc.exists_degree_le_one
    let W' := {u : W // u ≠ w}
    have hcard' : Fintype.card W' = k := by
      have h1 : Fintype.card W' = (Finset.univ.erase w).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr ⟨fun ⟨u, hu⟩ ↦ ⟨u, mem_erase.mpr ⟨hu, mem_univ u⟩⟩,
          fun ⟨u, hu⟩ ↦ ⟨u, (mem_erase.mp hu).1⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      rw [h1, card_erase_of_mem (mem_univ w), card_univ, hcard]; omega
    obtain ⟨f, hfA, hfB⟩ := isPartPreservingCopy_of_isAcyclic_of_minDegree hG M hdeg hLcard hRcard
      k (H.induce {u : W | u ≠ w}) hcard' (by omega) (hacyc.embedding (Embedding.induce _))
      ⟨hBip.disjoint.preimage _, fun _ _ hadj ↦ hBip.mem_of_adj hadj⟩
    let img : Finset S := Finset.univ.image (fun u : W' ↦ f u)
    have himg_card : img.card ≤ k := card_image_le.trans (by rw [card_univ, hcard'])
    have hexists_y : ∃ y : S, y ∉ img ∧ (w ∈ A → ∃ a, y.1 = Sum.inl a) ∧
        (w ∈ B → ∃ b, y.1 = Sum.inr b) ∧
        ∀ u : W', H.Adj w u.1 → (G.induce (S : Set (Fin n ⊕ Fin n))).Adj y (f u) := by
      by_cases hnb : (H.neighborFinset w).Nonempty
      · obtain ⟨u₀, hu₀⟩ := hnb
        have hwu₀ : H.Adj w u₀ := (H.mem_neighborFinset w u₀).mp hu₀
        let u₀' : W' := ⟨u₀, hwu₀.ne.symm⟩
        have hlt : img.card < ((G.induce (S : Set (Fin n ⊕ Fin n))).neighborFinset (f u₀')).card :=
          by
          rw [card_neighborFinset_eq_degree]; have := hdeg (f u₀'); omega
        obtain ⟨y, hyN, hyNot⟩ := exists_mem_notMem_of_card_lt_card hlt
        have hyadj : (G.induce (S : Set (Fin n ⊕ Fin n))).Adj y (f u₀') :=
          (((G.induce (S : Set (Fin n ⊕ Fin n))).mem_neighborFinset (f u₀') y).mp hyN).symm
        have hcb : (completeBipartiteGraph (Fin n) (Fin n)).Adj y.1 (f u₀').1 := hG hyadj
        refine ⟨y, hyNot, fun hwA ↦ ?_, fun hwB ↦ ?_, fun u hu ↦ ?_⟩
        · obtain ⟨b, hb⟩ := hfB u₀' (hBip.mem_of_mem_adj hwA hwu₀)
          rw [hb] at hcb
          cases hy1 : y.1 with | inl a => exact ⟨a, rfl⟩ | inr _ => simp [hy1] at hcb
        · obtain ⟨a, ha⟩ := hfA u₀' (hBip.mem_of_mem_adj' hwB hwu₀.symm)
          rw [ha] at hcb
          cases hy1 : y.1 with | inl _ => simp [hy1] at hcb | inr b => exact ⟨b, rfl⟩
        · rw [← card_neighborFinset_eq_degree] at hw_deg
          exact (Subtype.ext (card_le_one.mp hw_deg u.1
            ((H.mem_neighborFinset w u.1).mpr hu) u₀ hu₀) : u = u₀') ▸ hyadj
      · by_cases hwB : w ∈ B
        · obtain ⟨y, hyR, hyNot⟩ := exists_mem_notMem_of_card_lt_card
            (by omega : img.card < (Finset.univ.filter fun y : S ↦ y.1.isRight).card)
          have hyr := (mem_filter.mp hyR).2
          cases hy1 : y.1 with
          | inl _ => simp [hy1] at hyr
          | inr b => exact ⟨y, hyNot, fun hwA ↦ (Set.disjoint_left.mp hBip.disjoint hwA hwB).elim,
              fun _ ↦ ⟨b, hy1⟩, fun u hu ↦ (hnb ⟨u.1, (H.mem_neighborFinset w u.1).mpr hu⟩).elim⟩
        · obtain ⟨y, hyL, hyNot⟩ := exists_mem_notMem_of_card_lt_card
            (by omega : img.card < (Finset.univ.filter fun y : S ↦ y.1.isLeft).card)
          have hyl := (mem_filter.mp hyL).2
          cases hy1 : y.1 with
          | inl a => exact ⟨y, hyNot, fun _ ↦ ⟨a, hy1⟩, fun h ↦ (hwB h).elim,
              fun u hu ↦ (hnb ⟨u.1, (H.mem_neighborFinset w u.1).mpr hu⟩).elim⟩
          | inr _ => simp [hy1] at hyl
    obtain ⟨y, hyNot, hyA, hyB, hyAdj⟩ := hexists_y
    let g : W → S := fun u ↦ if hu : u = w then y else f ⟨u, hu⟩
    have hginj : Function.Injective g := fun a b hab ↦ by
      by_cases ha : a = w <;> by_cases hb : b = w <;> simp only [g, ha, hb, ↓reduceDIte] at hab
      · exact ha.trans hb.symm
      · exact (hyNot (mem_image.mpr ⟨⟨b, hb⟩, mem_univ _, hab.symm⟩)).elim
      · exact (hyNot (mem_image.mpr ⟨⟨a, ha⟩, mem_univ _, hab⟩)).elim
      · exact congrArg Subtype.val (f.injective hab)
    refine ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, hginj⟩, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases ha : a = w
      · subst ha; simp only [g, hab.ne.symm, ↓reduceDIte]; exact hyAdj ⟨b, hab.ne.symm⟩ hab
      · by_cases hb : b = w
        · subst hb; simp only [g, ha, ↓reduceDIte]; exact (hyAdj ⟨a, ha⟩ hab.symm).symm
        · simp only [g, ha, hb, ↓reduceDIte]; exact f.toHom.map_rel' hab
    · by_cases hxw : x = w
      · subst hxw; simpa [g] using hyA hx
      · simpa [g, hxw] using hfA ⟨x, hxw⟩ hx
    · by_cases hzw : z = w
      · subst hzw; simpa [g] using hyB hz
      · simpa [g, hzw] using hfB ⟨z, hzw⟩ hz

private lemma zarankiewiczGraph_le_of_isAcyclic {W : Type*} [Fintype W] (H : SimpleGraph W)
    {A B : Set W} (hacyc : H.IsAcyclic) (hBip : H.IsBipartiteWith A B) (n : ℕ) :
    zarankiewiczGraph n n H A B ≤ 4 * Fintype.card W * n := by
  classical
  rw [zarankiewiczGraph_le_iff]; intro G _ hG hno; by_contra hgt; push Not at hgt
  obtain ⟨S, ⟨x₀, hx₀⟩, _, hmindeg⟩ :=
    exists_subgraph_card_edgeFinset_ge_half_and_minDegree G (by omega)
  let GS := G.induce (S : Set (Fin n ⊕ Fin n))
  have hdeg : ∀ x : S, Fintype.card W + 1 ≤ GS.degree x := fun x ↦ by
    have hx := hmindeg x; rw [Fintype.card_sum, Fintype.card_fin] at hx
    by_contra hlt; push Not at hlt; nlinarith
  have hsub_R : ∀ x : S, x.1.isLeft →
      Fintype.card W + 1 ≤ (Finset.univ.filter fun z : S ↦ z.1.isRight).card := fun x hxL ↦
    (hdeg x).trans <| (card_neighborFinset_eq_degree _ _).symm.trans_le <| card_le_card fun y hy ↦
      mem_filter.mpr ⟨mem_univ _, by
        have hcb := hG ((GS.mem_neighborFinset x y).mp hy)
        cases hx1 : x.1 <;> cases hy1 : y.1 <;> simp_all⟩
  have hsub_L : ∀ x : S, x.1.isRight →
      Fintype.card W + 1 ≤ (Finset.univ.filter fun z : S ↦ z.1.isLeft).card := fun x hxR ↦
    (hdeg x).trans <| (card_neighborFinset_eq_degree _ _).symm.trans_le <| card_le_card fun y hy ↦
      mem_filter.mpr ⟨mem_univ _, by
        have hcb := hG ((GS.mem_neighborFinset x y).mp hy)
        cases hx1 : x.1 <;> cases hy1 : y.1 <;> simp_all⟩
  have hLR : Fintype.card W + 1 ≤ (Finset.univ.filter fun z : S ↦ z.1.isLeft).card ∧
      Fintype.card W + 1 ≤ (Finset.univ.filter fun z : S ↦ z.1.isRight).card := by
    cases hx0 : x₀ with
    | inl a =>
      have hR := hsub_R ⟨x₀, hx₀⟩ (by simp [hx0])
      obtain ⟨y, hy⟩ :=
        card_pos.mp (by omega : 0 < (Finset.univ.filter fun z : S ↦ z.1.isRight).card)
      exact ⟨hsub_L y (mem_filter.mp hy).2, hR⟩
    | inr b =>
      have hL := hsub_L ⟨x₀, hx₀⟩ (by simp [hx0])
      obtain ⟨y, hy⟩ :=
        card_pos.mp (by omega : 0 < (Finset.univ.filter fun z : S ↦ z.1.isLeft).card)
      exact ⟨hL, hsub_R y (mem_filter.mp hy).2⟩
  obtain ⟨f, hfA, hfB⟩ := isPartPreservingCopy_of_isAcyclic_of_minDegree hG (Fintype.card W + 1)
    hdeg hLR.1 hLR.2 (Fintype.card W) H rfl (Nat.le_succ _) hacyc hBip
  exact hno ⟨(Copy.induce G (S : Set (Fin n ⊕ Fin n))).comp f, hfA, hfB⟩

private lemma connected_induce_connectedComponent {W : Type*} (H : SimpleGraph W)
    (c : H.ConnectedComponent) : (H.induce {w : W | H.connectedComponentMk w = c}).Connected := by
  classical
  have : Nonempty {w : W // H.connectedComponentMk w = c} :=
    let ⟨w, hw⟩ := c.exists_rep; ⟨⟨w, hw⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (x.2.trans y.2.symm)
  exact ⟨p.induce _ fun z hz ↦ (ConnectedComponent.sound ⟨p.takeUntil z hz⟩).symm.trans x.2⟩

private lemma two_le_card_edgeSet_of_not_isAcyclic {W : Type*} [Finite W]
    {H : SimpleGraph W} (hnot : ¬ H.IsAcyclic) : 2 ≤ H.edgeSet.ncard := by
  classical
  have : Fintype W := Fintype.ofFinite W
  unfold IsAcyclic at hnot; push Not at hnot
  obtain ⟨v, p, hp⟩ := hnot
  have hcard : 3 ≤ H.edgeFinset.card :=
    hp.three_le_length.trans <| p.length_edges.symm.trans_le <|
      (List.toFinset_card_of_nodup hp.edges_nodup).symm.trans_le <|
        card_le_card fun e he ↦
          mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset] at hcard; omega

private lemma zarankiewiczGraph_le_add_of_components_le {W : Type} [Fintype W]
    (H : SimpleGraph W) {A B : Set W} (hBip : H.IsBipartiteWith A B) {n M : ℕ}
    (hn : Fintype.card W ≤ n)
    (hM : ∀ c : H.ConnectedComponent, (∃ x y : W, H.connectedComponentMk x = c ∧ H.Adj x y) →
      zarankiewiczGraph n n (H.induce {w : W | H.connectedComponentMk w = c})
        (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) ≤ M) :
    zarankiewiczGraph n n H A B ≤ M + Fintype.card W * n := by
  classical
  let Cnt : Finset H.ConnectedComponent :=
    Finset.univ.filter fun c ↦ ∃ x y : W, H.connectedComponentMk x = c ∧ H.Adj x y
  rw [zarankiewiczGraph_le_iff]; intro G _ hG hno; by_contra hgt; push Not at hgt
  have hstep : ∀ T ⊆ Cnt,
      ∃ (f : {w : W // H.connectedComponentMk w ∈ T} → Fin n ⊕ Fin n),
        Function.Injective f ∧ (∀ x y, H.Adj x.1 y.1 → G.Adj (f x) (f y)) ∧
        (∀ x, x.1 ∈ A → ∃ a, f x = Sum.inl a) ∧ (∀ x, x.1 ∈ B → ∃ b, f x = Sum.inr b) := by
    intro T; induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun x ↦ absurd x.2 (notMem_empty _), fun x ↦ absurd x.2 (notMem_empty _),
        fun x ↦ absurd x.2 (notMem_empty _), fun x ↦ absurd x.2 (notMem_empty _),
        fun x ↦ absurd x.2 (notMem_empty _)⟩
    | @insert c T hcT ih =>
      intro hsub
      obtain ⟨fT, hfTinj, hfTadj, hfTA, hfTB⟩ := ih ((subset_insert c T).trans hsub)
      let U : Finset (Fin n ⊕ Fin n) := Finset.univ.image fT
      have hU_card : U.card ≤ Fintype.card W :=
        (card_image_le.trans (by rw [card_univ])).trans (Fintype.card_subtype_le _)
      let G' : SimpleGraph (Fin n ⊕ Fin n) :=
        { Adj := fun x y ↦ G.Adj x y ∧ x ∉ U ∧ y ∉ U
          symm := ⟨fun _ _ ⟨h, hx, hy⟩ ↦ ⟨h.symm, hy, hx⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩ }
      have hG'_le : G' ≤ G := fun _ _ h ↦ h.1
      have hdeg_le : ∀ x : Fin n ⊕ Fin n, G.degree x ≤ n := fun x ↦ by
        rw [← card_neighborFinset_eq_degree]
        rcases x with a | b
        · exact (card_le_card fun y hy ↦ by
            have hcb := hG ((G.mem_neighborFinset _ _).mp hy)
            rcases y with _ | b'
            · simp at hcb
            · exact mem_image.mpr ⟨b', mem_univ _, rfl⟩).trans
            (card_image_le.trans (by simp))
        · exact (card_le_card fun y hy ↦ by
            have hcb := hG ((G.mem_neighborFinset _ _).mp hy)
            rcases y with a' | _
            · exact mem_image.mpr ⟨a', mem_univ _, rfl⟩
            · simp at hcb).trans
            (card_image_le.trans (by simp))
      have hdel : (G.edgeFinset \ G'.edgeFinset).card ≤ Fintype.card W * n := by
        have hsub_inc : G.edgeFinset \ G'.edgeFinset ⊆ U.biUnion fun u ↦ G.incidenceFinset u := by
          intro e he; rcases mem_sdiff.mp he with ⟨heG, heG'⟩
          induction e using Sym2.ind with | _ x y =>
            rw [mem_edgeFinset, mem_edgeSet] at heG heG'
            have hxy : x ∈ U ∨ y ∈ U := by by_contra h; push Not at h; exact heG' ⟨heG, h.1, h.2⟩
            exact hxy.elim
              (fun h ↦ mem_biUnion.mpr ⟨x, h, mem_incidenceFinset.mpr ⟨heG, Sym2.mem_mk_left x y⟩⟩)
              (fun h ↦ mem_biUnion.mpr ⟨y, h, mem_incidenceFinset.mpr ⟨heG, Sym2.mem_mk_right x y⟩⟩)
        calc (G.edgeFinset \ G'.edgeFinset).card
            ≤ ∑ u ∈ U, (G.incidenceFinset u).card := (card_le_card hsub_inc).trans card_biUnion_le
          _ = ∑ u ∈ U, G.degree u := sum_congr rfl fun u _ ↦ G.card_incidenceFinset_eq_degree u
          _ ≤ U.card * n :=
            (sum_le_sum fun u _ ↦ hdeg_le u).trans_eq (by rw [sum_const, smul_eq_mul])
          _ ≤ Fintype.card W * n := Nat.mul_le_mul_right n hU_card
      have hcCnt : c ∈ Cnt := hsub (mem_insert_self c T)
      have hzc_lt : zarankiewiczGraph n n (H.induce {w : W | H.connectedComponentMk w = c})
          (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) < G'.edgeFinset.card := by
        have := card_sdiff_add_card_eq_card (fun e he ↦
          mem_edgeFinset.mpr (edgeSet_mono hG'_le (mem_edgeFinset.mp he)) :
          G'.edgeFinset ⊆ G.edgeFinset)
        have := hM c (mem_filter.mp hcCnt).2; omega
      obtain ⟨fc, hfcA, hfcB⟩ := exists_partPreservingCopy_of_zarankiewiczGraph_lt (hG'_le.trans hG)
        (by simpa [Fintype.card_fin] using hzc_lt)
      have hfc_notU : ∀ x : {w : W // H.connectedComponentMk w = c}, fc x ∉ U := fun x ↦ by
        obtain ⟨u₀, v₀, hu₀c, huv₀⟩ := (mem_filter.mp hcCnt).2
        have hnb : ∃ y : {w : W // H.connectedComponentMk w = c},
            (H.induce {w : W | H.connectedComponentMk w = c}).Adj x y := by
          by_cases hxu : x.1 = u₀
          · exact ⟨⟨v₀, (ConnectedComponent.sound huv₀.reachable).symm.trans hu₀c⟩,
              by simpa [hxu] using huv₀⟩
          · obtain ⟨p⟩ := connected_induce_connectedComponent H c x ⟨u₀, hu₀c⟩
            cases p with | nil => exact (hxu rfl).elim | @cons _ y _ hxy _ => exact ⟨y, hxy⟩
        obtain ⟨y, hxy⟩ := hnb; exact (fc.toHom.map_adj hxy).2.1
      let g : {w : W // H.connectedComponentMk w ∈ insert c T} → Fin n ⊕ Fin n := fun x ↦
        if hx : H.connectedComponentMk x.1 = c then fc ⟨x.1, hx⟩
        else fT ⟨x.1, (mem_insert.mp x.2).resolve_left hx⟩
      refine ⟨g, fun x y hEq ↦ ?_, fun x y hxy ↦ ?_, fun x hxA ↦ ?_, fun x hxB ↦ ?_⟩
      · by_cases hx : H.connectedComponentMk x.1 = c <;>
          by_cases hy : H.connectedComponentMk y.1 = c <;> simp only [g, hx, hy, ↓reduceDIte] at hEq
        · exact Subtype.ext (congrArg (Subtype.val : {w : W // H.connectedComponentMk w = c} → W)
            (fc.injective hEq))
        · exact (hfc_notU ⟨x.1, hx⟩ (mem_image.mpr ⟨_, mem_univ _, hEq.symm⟩)).elim
        · exact (hfc_notU ⟨y.1, hy⟩ (mem_image.mpr ⟨_, mem_univ _, hEq⟩)).elim
        · exact Subtype.ext (congrArg (Subtype.val : {w : W // H.connectedComponentMk w ∈ T} → W)
            (hfTinj hEq))
      · have hcomp := ConnectedComponent.sound hxy.reachable
        by_cases hx : H.connectedComponentMk x.1 = c
        · have hy : H.connectedComponentMk y.1 = c := hcomp.symm.trans hx
          simp only [g, hx, hy, ↓reduceDIte]; exact hG'_le (fc.toHom.map_adj hxy)
        · have hy : H.connectedComponentMk y.1 ≠ c := fun h ↦ hx (hcomp.trans h)
          simp only [g, hx, hy, ↓reduceDIte]; exact hfTadj _ _ hxy
      · by_cases hx : H.connectedComponentMk x.1 = c <;> simp only [g, hx, ↓reduceDIte]
        · exact hfcA ⟨x.1, hx⟩ hxA
        · exact hfTA _ hxA
      · by_cases hx : H.connectedComponentMk x.1 = c <;> simp only [g, hx, ↓reduceDIte]
        · exact hfcB ⟨x.1, hx⟩ hxB
        · exact hfTB _ hxB
  obtain ⟨f0, hf0inj, hf0adj, hf0A, hf0B⟩ := hstep Cnt Subset.rfl
  let S : Finset W := Finset.univ.filter fun w ↦ H.connectedComponentMk w ∈ Cnt
  let L' : Finset (Fin n ⊕ Fin n) := (Finset.univ : Finset (Fin n)).image Sum.inl
  let R' : Finset (Fin n ⊕ Fin n) := (Finset.univ : Finset (Fin n)).image Sum.inr
  have hLR' : Disjoint L' R' := Finset.disjoint_left.mpr fun _ hL hR ↦ by
    rcases mem_image.mp hL with ⟨_, _, rfl⟩
    rcases mem_image.mp hR with ⟨_, _, h⟩; cases h
  obtain ⟨g, hgA, hgB, -⟩ := extend_bipartite_copy hBip hLR'
    (by rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]; exact hn)
    (by rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]; exact hn)
    S (fun x y hxy ↦ ⟨mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, x, y, rfl, hxy⟩⟩,
      mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, y, x, rfl, hxy.symm⟩⟩⟩)
    (fun x ↦ f0 ⟨x.1, (mem_filter.mp x.2).2⟩)
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {w : W // H.connectedComponentMk w ∈ Cnt} → W)
      (hf0inj h))) (fun _ _ hxy ↦ hf0adj _ _ hxy)
    (fun x hxB ↦ by
      have hxC : H.connectedComponentMk x.1 ∈ Cnt := (mem_filter.mp x.2).2
      obtain ⟨u₀, v₀, hu₀, huv₀⟩ := (mem_filter.mp hxC).2
      have hnb : ∃ y, H.Adj x.1 y := by
        by_cases hxu : x.1 = u₀
        · exact ⟨v₀, hxu ▸ huv₀⟩
        · obtain ⟨p⟩ := connected_induce_connectedComponent H (H.connectedComponentMk x.1)
            ⟨x.1, rfl⟩ ⟨u₀, hu₀⟩
          cases p with | nil => exact (hxu rfl).elim | @cons _ y _ hxy _ => exact ⟨y.1, hxy⟩
      obtain ⟨y, hxy⟩ := hnb
      obtain ⟨a, ha⟩ := hf0A ⟨x.1, hxC⟩
        ((hBip.mem_of_adj hxy).elim (fun h ↦ h.1) (fun h ↦ (hxB h.1).elim))
      exact mem_image.mpr ⟨a, mem_univ _, ha.symm⟩)
    (fun x hxB ↦ let ⟨b, hb⟩ := hf0B ⟨x.1, (mem_filter.mp x.2).2⟩ hxB
      mem_image.mpr ⟨b, mem_univ _, hb.symm⟩)
  exact hno ⟨g, fun x hx ↦ let ⟨a, _, ha⟩ := mem_image.mp (hgA x hx); ⟨a, ha.symm⟩,
    fun y hy ↦ let ⟨b, _, hb⟩ := mem_image.mp (hgB y hy); ⟨b, hb.symm⟩⟩

end ZarankiewiczHelpers

/-! ### 2. Same-Part Self-Gluing Theorem -/

section SamePartGluing

private lemma exists_adj_of_connected_of_two_le_edges {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (hE : 2 ≤ H.edgeSet.ncard) (x : W) : ∃ y : W, H.Adj x y := by
  have hne : H.edgeSet.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hE
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ a b =>
    by_cases hxa : x = a
    · exact ⟨b, hxa ▸ he⟩
    · obtain ⟨p⟩ := hconn x a
      cases p with | nil => exact (hxa rfl).elim | @cons _ y _ hxy _ => exact ⟨y, hxy⟩

private lemma copy_side_or_swap_in_between {V W : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H : SimpleGraph W} {A B : Set W} (hconn : H.Connected) (hBip : H.IsBipartiteWith A B)
    {L R : Finset V} (hLR : Disjoint L R)
    (f : Copy H (G.between (L : Set V) (R : Set V))) (hrange : ∀ w, f w ∈ L ∪ R) :
    ((∀ x ∈ A, f x ∈ L) ∧ (∀ y ∈ B, f y ∈ R)) ∨ ((∀ x ∈ A, f x ∈ R) ∧ (∀ y ∈ B, f y ∈ L)) := by
  classical
  let e := (bipartiteSumEquiv hLR).symm
  let K : SimpleGraph ((L : Type _) ⊕ (R : Type _)) :=
    ((G.between (L : Set V) (R : Set V)).induce ((L ∪ R : Finset V) : Set V)).comap e.symm
  have hK_le : K ≤ completeBipartiteGraph L R := fun s t hst ↦ by
    rcases s with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rcases t with ⟨x', hx'⟩ | ⟨y', hy'⟩
    · exact hst.2.elim (fun h ↦ (Finset.disjoint_left.mp hLR hx' h.2).elim)
        (fun h ↦ (Finset.disjoint_left.mp hLR hx h.1).elim)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact hst.2.elim (fun h ↦ (Finset.disjoint_left.mp hLR h.1 hy).elim)
        (fun h ↦ (Finset.disjoint_left.mp hLR h.2 hy').elim)
  let fK : Copy H K :=
    ⟨⟨fun w ↦ e ⟨f w, hrange w⟩, fun {a b} hab ↦ by
      change (G.between (L : Set V) (R : Set V)).Adj
        (e.symm (e ⟨f a, hrange a⟩)).1 (e.symm (e ⟨f b, hrange b⟩)).1
      rw [e.symm_apply_apply, e.symm_apply_apply]; exact f.toHom.map_adj hab⟩,
      fun _ _ h ↦ f.injective (congrArg Subtype.val (e.injective h))⟩
  have hbackL : ∀ w (z : L), fK w = Sum.inl z → f w ∈ L := fun w ⟨z, hz⟩ hEq ↦ by
    have h := congrArg (fun s ↦ (e.symm s).1) hEq
    change (e.symm (e ⟨f w, hrange w⟩)).1 = z at h; rw [e.symm_apply_apply] at h; dsimp only at h
    exact h ▸ hz
  have hbackR : ∀ w (z : R), fK w = Sum.inr z → f w ∈ R := fun w ⟨z, hz⟩ hEq ↦ by
    have h := congrArg (fun s ↦ (e.symm s).1) hEq
    change (e.symm (e ⟨f w, hrange w⟩)).1 = z at h; rw [e.symm_apply_apply] at h; dsimp only at h
    exact h ▸ hz
  rcases copy_isPartPreserving_or_swap_of_connected hconn hBip hK_le fK with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact Or.inl ⟨fun x hx ↦ let ⟨z, hz⟩ := hA x hx; hbackL x z hz,
      fun y hy ↦ let ⟨z, hz⟩ := hB y hy; hbackR y z hz⟩
  · exact Or.inr ⟨fun x hx ↦ let ⟨z, hz⟩ := hA x hx; hbackR x z hz,
      fun y hy ↦ let ⟨z, hz⟩ := hB y hy; hbackL y z hz⟩

private lemma exists_copy_vertexGlue_of_no_right_copy {W : Type*} [Fintype W]
    {H : SimpleGraph W} {A B : Set W} (hconn : H.Connected) (hBip : H.IsBipartiteWith A B)
    (hE : 2 ≤ H.edgeSet.ncard) {u v : W} (huA : u ∈ A) (hvA : v ∈ A)
    {K α : ℝ} (hK : 0 < K) (hα : 0 < α) {N₀ n : ℕ}
    (hkey : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (L R : Finset V), Disjoint L R → L ∪ R = Finset.univ →
      (∀ x y, G.Adj x y → (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L)) → N₀ ≤ Fintype.card V →
      K * (Fintype.card V : ℝ) ^ (1 + α) ≤ (G.edgeFinset.card : ℝ) →
      (∀ L' R' : Finset V, L' ⊆ L → R' ⊆ R →
        (G.edgeFinset.card : ℝ) / (48 * (Fintype.card W : ℝ)) ≤
          ((G.between (L' : Set V) (R' : Set V)).edgeFinset.card : ℝ) →
        (∃ f₁ : Copy H (G.between (L' : Set V) (R' : Set V)), f₁ u ∈ R' ∧ ∀ x, f₁ x ∈ L' ∪ R') ∧
        (∃ f₂ : Copy H (G.between (L' : Set V) (R' : Set V)), f₂ v ∈ R' ∧ ∀ y, f₂ y ∈ L' ∪ R')) →
      vertexGlue H H u v ⊑ G)
    (hN₀sq : (N₀ : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (1 + α))
    (hpow : K * (n : ℝ) ^ (1 + α) ≤ (extremalNumber n H : ℝ))
    {Gb : SimpleGraph (Fin n)} [DecidableRel Gb.Adj] {L R L' R' : Finset (Fin n)}
    (hLR : Disjoint L R) (hGb_bip : ∀ x y, Gb.Adj x y → (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L))
    (hL' : L' ⊆ L) (hR' : R' ⊆ R)
    (hgt' : 48 * Fintype.card W * extremalNumber n H <
      (Gb.between (L' : Set (Fin n)) (R' : Set (Fin n))).edgeFinset.card)
    (hnoR' : ∀ f : Copy H (Gb.between (L' : Set (Fin n)) (R' : Set (Fin n))),
      (∀ x ∈ A, f x ∈ R') → ¬ ∀ x, f x ∈ L' ∪ R') :
    vertexGlue H H u v ⊑ Gb := by
  classical
  let U : Finset (Fin n) := L' ∪ R'
  let G' : SimpleGraph U := Gb.induce (U : Set (Fin n))
  let LU : Finset U := Finset.univ.filter fun x : U ↦ x.1 ∈ L'
  let RU : Finset U := Finset.univ.filter fun x : U ↦ x.1 ∈ R'
  have hRL_disj : Disjoint RU LU := Finset.disjoint_left.mpr fun _ hxR hxL ↦
    Finset.disjoint_left.mp hLR (hL' (mem_filter.mp hxL).2) (hR' (mem_filter.mp hxR).2)
  have hRL_union : RU ∪ LU = Finset.univ := by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, RU, LU]
    exact (mem_union.mp x.2).symm
  have hG'_bip : ∀ x y : U, G'.Adj x y → (x ∈ RU ∧ y ∈ LU) ∨ (x ∈ LU ∧ y ∈ RU) := fun x y hxy ↦
    (hGb_bip x.1 y.1 hxy).imp
      (fun ⟨hxL, hyR⟩ ↦ ⟨mem_filter.mpr ⟨mem_univ _, (mem_union.mp x.2).resolve_right
          fun h ↦ Finset.disjoint_left.mp hLR hxL (hR' h)⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_union.mp y.2).resolve_left
          fun h ↦ Finset.disjoint_left.mp hLR (hL' h) hyR⟩⟩)
      (fun ⟨hxR, hyL⟩ ↦ ⟨mem_filter.mpr ⟨mem_univ _, (mem_union.mp x.2).resolve_left
          fun h ↦ Finset.disjoint_left.mp hLR (hL' h) hxR⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_union.mp y.2).resolve_right
          fun h ↦ Finset.disjoint_left.mp hLR hyL (hR' h)⟩⟩) |>.symm
  have hG'_gt : 48 * Fintype.card W * extremalNumber n H < G'.edgeFinset.card :=
    (card_edgeFinset_induce_union_eq_between Gb hL' hR' hLR hGb_bip).symm ▸ hgt'
  have hm_pos : 0 < 48 * Fintype.card W := by have := Fintype.card_pos_iff.mpr ⟨u⟩; omega
  have hG'_ge_Kn : K * (n : ℝ) ^ (1 + α) ≤ (G'.edgeFinset.card : ℝ) :=
    hpow.trans (by exact_mod_cast (Nat.le_mul_of_pos_left _ hm_pos).trans hG'_gt.le)
  have hU_ge_N₀ : N₀ ≤ Fintype.card U := by
    have : (N₀ : ℝ) ^ 2 ≤ (Fintype.card U : ℝ) ^ 2 :=
      hN₀sq.trans (hG'_ge_Kn.trans (by exact_mod_cast card_edgeFinset_le_sq G'))
    exact_mod_cast (by nlinarith : (N₀ : ℝ) ≤ (Fintype.card U : ℝ))
  have hG'_dense : K * (Fintype.card U : ℝ) ^ (1 + α) ≤ (G'.edgeFinset.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by rw [Fintype.card_coe]; exact_mod_cast (card_le_univ U).trans_eq (Fintype.card_fin n))
      (by linarith)) hK.le).trans hG'_ge_Kn
  refine (hkey G' RU LU hRL_disj hRL_union hG'_bip hU_ge_N₀ hG'_dense
    fun R'' L'' hR'' hL'' hcard'' ↦ ?_).trans ⟨Copy.induce Gb (U : Set (Fin n))⟩
  have hL''V_sub : mapVal L'' ⊆ L' := fun _ hw ↦ (mem_filter.mp (hL'' (mem_mapVal_iff.mp hw).2)).2
  have hR''V_sub : mapVal R'' ⊆ R' := fun _ hw ↦ (mem_filter.mp (hR'' (mem_mapVal_iff.mp hw).2)).2
  have hRL''_eq : (G'.between (R'' : Set U) (L'' : Set U)).edgeFinset.card =
      (Gb.between (mapVal L'' : Set (Fin n)) (mapVal R'' : Set (Fin n))).edgeFinset.card := by
    rw [card_edgeFinset_between_induce_eq Gb U R'' L'' (hRL_disj.mono hR'' hL'')]
    exact congrArg Finset.card (by
      ext e; induction e using Sym2.ind with | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, between_adj, mem_coe]; tauto)
  have hex_lt : extremalNumber (Fintype.card (Fin n)) H <
      (Gb.between (mapVal L'' : Set (Fin n)) (mapVal R'' : Set (Fin n))).edgeFinset.card := by
    rw [Fintype.card_fin, ← hRL''_eq]; rw [div_le_iff₀ (by exact_mod_cast hm_pos)] at hcard''
    have hgtR : (48 * (Fintype.card W : ℝ)) * (extremalNumber n H : ℝ) <
      (G'.edgeFinset.card : ℝ) := by
      exact_mod_cast hG'_gt
    exact_mod_cast (by nlinarith only [hcard'', hgtR] : (extremalNumber n H : ℝ) <
      ((G'.between (R'' : Set U) (L'' : Set U)).edgeFinset.card : ℝ))
  obtain ⟨f⟩ := IsContained.of_extremalNumber_lt_card_edgeFinset hex_lt
  have hfrange : ∀ w : W, f w ∈ mapVal L'' ∪ mapVal R'' := fun w ↦ by
    obtain ⟨y, hwy⟩ := exists_adj_of_connected_of_two_le_edges hconn hE w
    exact (f.toHom.map_adj hwy).2.elim (fun h ↦ mem_union_left _ h.1)
      (fun h ↦ mem_union_right _ h.1)
  rcases copy_side_or_swap_in_between hconn hBip
      (hLR.mono (hL''V_sub.trans hL') (hR''V_sub.trans hR')) f hfrange with ⟨hfA_L, _⟩ | ⟨hfA_R, _⟩
  · have hf_inU : ∀ w : W, f w ∈ U := fun w ↦ (mem_union.mp (hfrange w)).elim
      (fun h ↦ (mem_mapVal_iff.mp h).1) (fun h ↦ (mem_mapVal_iff.mp h).1)
    let fU : Copy H (G'.between (R'' : Set U) (L'' : Set U)) :=
      ⟨⟨fun w ↦ ⟨f w, hf_inU w⟩, fun hab ↦ ⟨(f.toHom.map_adj hab).1,
        (f.toHom.map_adj hab).2.symm.imp (fun ⟨haR, hbL⟩ ↦ ⟨val_mem_mapVal_iff.mp haR,
          val_mem_mapVal_iff.mp hbL⟩)
          (fun ⟨haL, hbR⟩ ↦ ⟨val_mem_mapVal_iff.mp haL, val_mem_mapVal_iff.mp hbR⟩)⟩⟩,
        fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩
    have hfU_r : ∀ w, fU w ∈ R'' ∪ L'' := fun w ↦ (mem_union.mp (hfrange w)).elim
      (fun h ↦ mem_union_right R'' (val_mem_mapVal_iff.mp h))
      (fun h ↦ mem_union_left L'' (val_mem_mapVal_iff.mp h))
    exact ⟨⟨fU, val_mem_mapVal_iff.mp (hfA_L u huA), hfU_r⟩,
      ⟨fU, val_mem_mapVal_iff.mp (hfA_L v hvA), hfU_r⟩⟩
  · have hsub_bet : Gb.between (mapVal L'' : Set (Fin n)) (mapVal R'' : Set (Fin n)) ≤
        Gb.between (L' : Set (Fin n)) (R' : Set (Fin n)) := fun _ _ hxy ↦
      ⟨hxy.1, hxy.2.imp (fun h ↦ ⟨hL''V_sub h.1, hR''V_sub h.2⟩) (fun h ↦ ⟨hR''V_sub h.1,
        hL''V_sub h.2⟩)⟩
    exact (hnoR' ((Copy.ofLE _ _ hsub_bet).comp f) (fun x hx ↦ hR''V_sub (hfA_R x hx))
      (fun w ↦ (mem_union.mp (hfrange w)).elim (fun h ↦ mem_union_left R' (hL''V_sub h))
        (fun h ↦ mem_union_right L' (hR''V_sub h)))).elim

/-- For every connected bipartite graph `H` with bipartition `(A, B)` and at least two edges,
gluing two copies of `H` along vertices `u` and `v` from the same bipartition class preserves the
order of magnitude of the Turán number: `ex(n, H^u ⊙ H^v) = Θ(ex(n, H))`. -/
theorem extremalNumber_vertexGlue_isTheta_of_same_part {W : Type*} [Finite W]
    {H : SimpleGraph W} {A B : Set W} (hconn : H.Connected) (hBip : H.IsBipartiteWith A B)
    (hE : 2 ≤ H.edgeSet.ncard) {u v : W} (huv : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    (fun n : ℕ ↦ (extremalNumber n (vertexGlue H H u v) : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hlower : (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n (vertexGlue H H u v) : ℝ)) := by
    rw [isBigO_iff]; refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
    simp only [Real.norm_natCast, one_mul]
    exact_mod_cast (vertexGlue_isContained_left H H u v).extremalNumber_le (n := n)
  suffices hupper : (fun n : ℕ ↦ (extremalNumber n (vertexGlue H H u v) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) from ⟨hupper, hlower⟩
  obtain ⟨A', B', hBip', huA, hvA⟩ : ∃ A' B' : Set W, H.IsBipartiteWith A' B' ∧ u ∈ A' ∧ v ∈ A' :=
    huv.elim (fun ⟨hu, hv⟩ ↦ ⟨A, B, hBip, hu, hv⟩) (fun ⟨hu, hv⟩ ↦ ⟨B, A, hBip.symm, hu, hv⟩)
  by_cases hacyc : H.IsAcyclic
  · rw [isBigO_iff]
    refine ⟨3 * ((Fintype.card W + Fintype.card W : ℕ) : ℝ), eventually_atTop.mpr ⟨2,
      fun n hn ↦ ?_⟩⟩
    simp only [Real.norm_natCast]
    exact_mod_cast extremalNumber_vertexGlue_le_of_isAcyclic hacyc hacyc hE u v hn
  · obtain ⟨K, α, hK, hα, hpow⟩ := exists_rpow_le_extremalNumber_of_not_isAcyclic H hacyc
    obtain ⟨N₀, hkey⟩ := exists_copy_vertexGlue_of_dense_bipartite.{0} hK hα
    let m : ℕ := Fintype.card W
    have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨u⟩
    let N₁ : ℕ := max 2 (max N₀ (Nat.ceil ((N₀ : ℝ) ^ 2 / K)))
    rw [isBigO_iff]; refine ⟨(2 * (48 * m) ^ 2 : ℝ), eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩⟩
    simp only [Real.norm_natCast]
    have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
    have hnN₀ : N₀ ≤ n := ((le_max_left N₀ _).trans (le_max_right 2 _)).trans hn
    have hN₀sq : (N₀ : ℝ) ^ 2 ≤ K * (n : ℝ) ^ (1 + α) := by
      have hnCeil : (N₀ : ℝ) ^ 2 / K ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right N₀ _).trans
          (le_max_right 2 _)).trans hn)
      have hpow1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + α) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n) (by linarith : (1 : ℝ) ≤ 1 + α)
      have h1 : (N₀ : ℝ) ^ 2 ≤ K * (n : ℝ) := by linarith [(div_le_iff₀ hK).mp hnCeil]
      exact h1.trans (mul_le_mul_of_nonneg_left hpow1 hK.le)
    suffices hnat : extremalNumber n (vertexGlue H H u v) ≤ 2 * (48 * m) ^ 2 * extremalNumber n H by
      exact_mod_cast hnat
    rw [← Fintype.card_fin n, extremalNumber_le_iff]; intro G _ hfree
    by_contra hgt; push Not at hgt; rw [Fintype.card_fin] at hgt
    obtain ⟨L, R, hLR, hunion, _, hcut⟩ := exists_balanced_bipartite_subgraph G
    let Gb : SimpleGraph (Fin n) := G.between (L : Set (Fin n)) (R : Set (Fin n))
    change G.edgeFinset.card ≤ 2 * Gb.edgeFinset.card at hcut
    have hGb_gt : (48 * m) ^ 2 * extremalNumber n H < Gb.edgeFinset.card := by
      have : 2 * ((48 * m) ^ 2 * extremalNumber n H) < 2 * Gb.edgeFinset.card := by
        nlinarith only [hgt, hcut]
      omega
    have hGb_dense : K * (Fintype.card (Fin n) : ℝ) ^ (1 + α) ≤ (Gb.edgeFinset.card : ℝ) := by
      rw [Fintype.card_fin]
      exact (hpow n hn2).trans (by exact_mod_cast
        (Nat.le_mul_of_pos_left _ (by positivity : 0 < (48 * m) ^ 2)).trans hGb_gt.le)
    by_cases hall : ∀ L' R' : Finset (Fin n), L' ⊆ L → R' ⊆ R →
        (Gb.edgeFinset.card : ℝ) / (48 * (m : ℝ)) ≤
          ((Gb.between (L' : Set (Fin n)) (R' : Set (Fin n))).edgeFinset.card : ℝ) →
        ∃ f : Copy H (Gb.between (L' : Set (Fin n)) (R' : Set (Fin n))),
          (∀ x ∈ A', f x ∈ R') ∧ (∀ x, f x ∈ L' ∪ R')
    · exact hfree ((hkey H H u v Gb L R hLR hunion (fun _ _ h ↦ h.2) (by simpa using hnN₀) hGb_dense
        fun L' R' hL' hR' hcard ↦ let ⟨f, hfA, hfr⟩ := hall L' R' hL' hR' hcard
          ⟨⟨f, hfA u huA, hfr⟩, ⟨f, hfA v hvA, hfr⟩⟩).trans ⟨Copy.ofLE Gb G between_le⟩)
    · push Not at hall
      obtain ⟨L', R', hL', hR', hdense', hnoR'⟩ := hall
      have hgt' : 48 * m * extremalNumber n H <
          (Gb.between (L' : Set (Fin n)) (R' : Set (Fin n))).edgeFinset.card := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 48 * (m : ℝ))] at hdense'
        have hGbR : (48 * (m : ℝ)) * (48 * (m : ℝ) * (extremalNumber n H : ℝ)) <
          (Gb.edgeFinset.card : ℝ) := by
          have : (48 * m) ^ 2 * extremalNumber n H = 48 * m * (48 * m * extremalNumber n H) := by
            ring
          rw [this] at hGb_gt; exact_mod_cast hGb_gt
        exact_mod_cast (by nlinarith only [hdense',
          hGbR] : 48 * (m : ℝ) * (extremalNumber n H : ℝ) <
          ((Gb.between (L' : Set (Fin n)) (R' : Set (Fin n))).edgeFinset.card : ℝ))
      exact hfree ((exists_copy_vertexGlue_of_no_right_copy (Gb := Gb) hconn hBip' hE huA hvA hK hα
        (fun {V} _ _ G _ L R ↦ hkey H H u v G L R) hN₀sq (hpow n hn2) hLR (fun _ _ h ↦ h.2)
        hL' hR' hgt' (fun f hfA hfr ↦ let ⟨x, hx⟩ := hnoR' f hfA; hx (hfr x))).trans
        ⟨Copy.ofLE Gb G between_le⟩)

end SamePartGluing

/-! ### 3. Equivalence of the Three Gluing and Zarankiewicz Conjectures -/

section GluingConjecturesTFAE

private lemma gluingSelf_of_gluingExtremal (h : GluingExtremalConjecture) :
    GluingSelfExtremalConjecture := by
  intro W _ H hBip hE u v
  refine (h H H hBip hBip hE hE u v).trans ⟨?_, ?_⟩
  · exact isBigO_iff.mpr ⟨2, Eventually.of_forall fun _ ↦ by
      rw [← two_mul, norm_mul, Real.norm_ofNat]⟩
  · exact isBigO_iff.mpr ⟨1, Eventually.of_forall fun _ ↦ by
      rw [← two_mul, norm_mul, Real.norm_ofNat, Real.norm_natCast]; linarith⟩

private lemma erdosSimonovitsZarankiewicz_of_gluingSelf (hself : GluingSelfExtremalConjecture) :
    ErdosSimonovitsZarankiewiczConjecture := by
  classical
  intro W _ H A B hBip
  have hlower : (fun n : ℕ ↦ (bipartiteExtremalNumber n n H : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (zarankiewiczGraph n n H A B : ℝ)) := by
    rw [isBigO_iff]; refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
    simp only [Real.norm_natCast, one_mul]
    exact_mod_cast bipartiteExtremalNumber_le_zarankiewiczGraph n n H A B
  suffices hupper : (fun n : ℕ ↦ (zarankiewiczGraph n n H A B : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (bipartiteExtremalNumber n n H : ℝ)) from ⟨hupper, hlower⟩
  by_cases hE : H.edgeSet.ncard ≤ 1
  · rw [isBigO_iff]; refine ⟨0, eventually_atTop.mpr ⟨Fintype.card W, fun n hn ↦ ?_⟩⟩
    rw [zarankiewiczGraph_eq_zero_of_card_edgeSet_le_one H hBip hE hn]; simp
  · push Not at hE
    let Cnt : Finset H.ConnectedComponent :=
      Finset.univ.filter fun c ↦ ∃ x y : W, H.connectedComponentMk x = c ∧ H.Adj x y
    have hcomp_bound : ∀ c ∈ Cnt, ∃ (Kc : ℝ) (Nc : ℕ), 0 ≤ Kc ∧
        ∀ n ≥ Nc, (zarankiewiczGraph n n (H.induce {w : W | H.connectedComponentMk w = c})
          (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) : ℝ) ≤ Kc *
            (bipartiteExtremalNumber n n H : ℝ) := by
      intro c hc
      let Hc := H.induce {w : W | H.connectedComponentMk w = c}
      have hBipc : Hc.IsBipartiteWith (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) :=
        ⟨hBip.disjoint.preimage _, fun _ _ hadj ↦ hBip.mem_of_adj hadj⟩
      by_cases hacyc : Hc.IsAcyclic
      · refine ⟨8 * (Fintype.card W : ℝ), 0, by positivity, fun n _ ↦ ?_⟩
        have hle : zarankiewiczGraph n n Hc (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) ≤
            8 * Fintype.card W * bipartiteExtremalNumber n n H := by
          calc _ ≤ 4 * Fintype.card W * (2 * bipartiteExtremalNumber n n H) :=
                (zarankiewiczGraph_le_of_isAcyclic Hc hacyc hBipc n).trans
                  ((Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4
                    (Fintype.card_subtype_le _))).trans
                    (Nat.mul_le_mul_left _ (le_two_mul_bipartiteExtremalNumber H hE n)))
            _ = 8 * Fintype.card W * bipartiteExtremalNumber n n H := by ring
        exact_mod_cast hle
      · obtain ⟨x₀, y₀, hx₀, hxy₀⟩ := (mem_filter.mp hc).2
        have hy₀ : H.connectedComponentMk y₀ = c :=
          (ConnectedComponent.sound hxy₀.reachable).symm.trans hx₀
        obtain ⟨u₀, v₀, hu₀, hv₀⟩ : ∃ u₀ v₀ : {w : W // H.connectedComponentMk w = c},
            u₀ ∈ Subtype.val ⁻¹' A ∧ v₀ ∈ Subtype.val ⁻¹' B :=
          (hBip.mem_of_adj hxy₀).elim (fun ⟨h1, h2⟩ ↦ ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, h1, h2⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨⟨y₀, hy₀⟩, ⟨x₀, hx₀⟩, h2, h1⟩)
        obtain ⟨K₀, hK₀⟩ := isBigO_iff.mp
          (hself Hc hBipc.isBipartite (two_le_card_edgeSet_of_not_isAcyclic hacyc) u₀ v₀).isBigO
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hK₀
        refine ⟨2 * max 0 K₀, N₀, by positivity, fun n hn ↦ ?_⟩
        have hz1 : zarankiewiczGraph n n Hc (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) ≤
            extremalNumber (2 * n) (vertexGlue Hc Hc u₀ v₀) := by
          have h1 := zarankiewiczGraph_le_bipartiteExtremalNumber_vertexGlue
            (connected_induce_connectedComponent H c) hBipc hu₀ hv₀ (n := n) (m := n)
          have h2 := bipartiteExtremalNumber_le_extremalNumber n n (vertexGlue Hc Hc u₀ v₀)
          rw [← two_mul] at h2
          exact h1.trans h2
        have hbd := hN₀ (2 * n) (by omega); simp only [Real.norm_natCast] at hbd
        have hHc_le : extremalNumber (2 * n) Hc ≤ 2 * bipartiteExtremalNumber n n H :=
          (IsContained.extremalNumber_le ⟨Copy.induce H _⟩).trans
            (extremalNumber_two_mul_le_two_mul_bipartiteExtremalNumber H n)
        calc (zarankiewiczGraph n n Hc (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) : ℝ)
            ≤ (extremalNumber (2 * n) (vertexGlue Hc Hc u₀ v₀) : ℝ) := by exact_mod_cast hz1
          _ ≤ max 0 K₀ * (extremalNumber (2 * n) Hc : ℝ) :=
              hbd.trans (mul_le_mul_of_nonneg_right (le_max_right 0 K₀) (Nat.cast_nonneg _))
          _ ≤ max 0 K₀ * (2 * (bipartiteExtremalNumber n n H : ℝ)) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hHc_le) (le_max_left 0 K₀)
          _ = 2 * max 0 K₀ * (bipartiteExtremalNumber n n H : ℝ) := by ring
    choose Kc Nc hKc_nn hKc_bd using hcomp_bound
    let Ksum : ℝ := ∑ c : {c // c ∈ Cnt}, Kc c.1 c.2
    let Nmax : ℕ := max (Fintype.card W) (Finset.univ.sup fun c : {c // c ∈ Cnt} ↦ Nc c.1 c.2)
    rw [isBigO_iff]
    refine ⟨Ksum + 2 * (Fintype.card W : ℝ), eventually_atTop.mpr ⟨Nmax, fun n hn ↦ ?_⟩⟩
    simp only [Real.norm_natCast]
    have hKsum_nn : 0 ≤ Ksum := sum_nonneg fun c _ ↦ hKc_nn c.1 c.2
    let M : ℕ := Nat.floor (Ksum * (bipartiteExtremalNumber n n H : ℝ))
    have hM_le : (M : ℝ) ≤ Ksum * (bipartiteExtremalNumber n n H : ℝ) :=
      Nat.floor_le (by positivity)
    have hdecomp := zarankiewiczGraph_le_add_of_components_le H hBip ((le_max_left _ _).trans hn)
      (M := M) fun c hc ↦ by
        have hcCnt : c ∈ Cnt := mem_filter.mpr ⟨mem_univ _, hc⟩
        have hnc : Nc c hcCnt ≤ n :=
          ((le_sup (f := fun x : {x // x ∈ Cnt} ↦ Nc x.1 x.2)
            (mem_univ (⟨c, hcCnt⟩ : {x // x ∈ Cnt}))).trans (le_max_right _ _)).trans hn
        have hK_le : Kc c hcCnt ≤ Ksum :=
          single_le_sum (fun x _ ↦ hKc_nn x.1 x.2) (mem_univ (⟨c, hcCnt⟩ : {x // x ∈ Cnt}))
        exact Nat.le_floor ((hKc_bd c hcCnt n hnc).trans (mul_le_mul_of_nonneg_right hK_le
          (Nat.cast_nonneg _)))
    have hWn : (Fintype.card W * n : ℝ) ≤
      2 * (Fintype.card W : ℝ) * (bipartiteExtremalNumber n n H : ℝ) := by
      have : Fintype.card W * n ≤ 2 * Fintype.card W * bipartiteExtremalNumber n n H := by
        calc _ ≤ Fintype.card W * (2 * bipartiteExtremalNumber n n H) :=
              Nat.mul_le_mul_left _ (le_two_mul_bipartiteExtremalNumber H hE n)
          _ = 2 * Fintype.card W * bipartiteExtremalNumber n n H := by ring
      exact_mod_cast this
    have hdecompR : (zarankiewiczGraph n n H A B : ℝ) ≤ (M : ℝ) + (Fintype.card W : ℝ) * (n : ℝ) :=
      by
      exact_mod_cast hdecomp
    linarith

private lemma exists_isBipartiteWith_mem_right {W : Type*} {H : SimpleGraph W}
    (hBip : H.IsBipartite) (w : W) : ∃ A B : Set W, H.IsBipartiteWith A B ∧ w ∈ B := by
  obtain ⟨c⟩ := hBip
  have hfin2 : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b = d := by decide
  refine ⟨{x | c x ≠ c w}, {x | c x = c w}, ⟨Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁ h₂, ?_⟩, rfl⟩
  intro x y hadj
  by_cases hx : c x = c w
  · exact Or.inr ⟨hx, fun hy ↦ c.valid hadj (hx.trans hy.symm)⟩
  · exact Or.inl ⟨hx, hfin2 (c x) (c y) (c w) (c.valid hadj) hx⟩

private lemma exists_copy_between_of_zarankiewicz_lt {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} {A B : Set W}
    (hBip : H.IsBipartiteWith A B) {L R L' R' : Finset V} {k : ℕ}
    (hLR : Disjoint L R) (hLk : L.card = k) (hRk : R.card = k) (hL' : L' ⊆ L) (hR' : R' ⊆ R)
    (hcardL : Fintype.card W ≤ L'.card) (hcardR : Fintype.card W ≤ R'.card)
    (hlt : zarankiewiczGraph k k H A B < (G.between (L' : Set V) (R' : Set V)).edgeFinset.card) :
    ∃ g : Copy H (G.between (L' : Set V) (R' : Set V)),
      (∀ x ∈ A, g x ∈ L') ∧ (∀ y ∈ B, g y ∈ R') ∧ (∀ w, g w ∈ L' ∪ R') := by
  classical
  let eL : L ≃ Fin k := (Fintype.equivFin L).trans (finCongr (by rw [Fintype.card_coe, hLk]))
  let eR : R ≃ Fin k := (Fintype.equivFin R).trans (finCongr (by rw [Fintype.card_coe, hRk]))
  let Gb' : SimpleGraph V := G.between (L' : Set V) (R' : Set V)
  let embFun : Fin k ⊕ Fin k → V := Sum.elim (fun i ↦ (eL.symm i).1) (fun j ↦ (eR.symm j).1)
  have hemb_inj : Function.Injective embFun := fun s t hEq ↦ by
    rcases s with i | j <;> rcases t with i' | j'
    · exact congrArg Sum.inl (eL.symm.injective (Subtype.ext hEq))
    · exact (Finset.disjoint_left.mp hLR (eL.symm i).2 ((show (eL.symm i).1 =
      (eR.symm j').1 from hEq) ▸ (eR.symm j').2)).elim
    · exact (Finset.disjoint_left.mp hLR (eL.symm i').2 ((show (eL.symm i').1 =
      (eR.symm j).1 from hEq.symm) ▸ (eR.symm j).2)).elim
    · exact congrArg Sum.inr (eR.symm.injective (Subtype.ext hEq))
  let emb : (Fin k ⊕ Fin k) ↪ V := ⟨embFun, hemb_inj⟩
  let K : SimpleGraph (Fin k ⊕ Fin k) := Gb'.comap emb
  have hK_le : K ≤ completeBipartiteGraph (Fin k) (Fin k) := fun s t hst ↦ by
    rcases s with i | j <;> rcases t with i' | j'
    · exact hst.2.elim (fun h ↦ (Finset.disjoint_left.mp hLR (eL.symm i').2 (hR' h.2)).elim)
        (fun h ↦ (Finset.disjoint_left.mp hLR (eL.symm i).2 (hR' h.1)).elim)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact hst.2.elim (fun h ↦ (Finset.disjoint_left.mp hLR (hL' h.1) (eR.symm j).2).elim)
        (fun h ↦ (Finset.disjoint_left.mp hLR (hL' h.2) (eR.symm j').2).elim)
  have hK_edges : K.edgeFinset.card = Gb'.edgeFinset.card := by
    refine card_bij (fun e _ ↦ e.map emb) ?_ (fun _ _ _ _ h ↦ Sym2.map.injective emb.injective h) ?_
    · intro e he; induction e using Sym2.ind with | _ s t =>
        have hst : K.Adj s t := mem_edgeFinset.mp he
        change s(emb s, emb t) ∈ Gb'.edgeFinset; exact mem_edgeFinset.mpr hst
    · intro e he; induction e using Sym2.ind with | _ x y =>
        have hxy : Gb'.Adj x y := mem_edgeFinset.mp he
        rcases hxy.2 with ⟨hxL', hyR'⟩ | ⟨hxR', hyL'⟩
        · refine ⟨s(Sum.inl (eL ⟨x, hL' hxL'⟩), Sum.inr (eR ⟨y, hR' hyR'⟩)),
            mem_edgeFinset.mpr ?_, ?_⟩
          · change Gb'.Adj (eL.symm (eL ⟨x, hL' hxL'⟩)).1 (eR.symm (eR ⟨y, hR' hyR'⟩)).1
            simpa using hxy
          · change s((eL.symm (eL ⟨x, hL' hxL'⟩)).1, (eR.symm (eR ⟨y, hR' hyR'⟩)).1) = s(x, y)
            simp
        · refine ⟨s(Sum.inr (eR ⟨x, hR' hxR'⟩), Sum.inl (eL ⟨y, hL' hyL'⟩)),
            mem_edgeFinset.mpr ?_, ?_⟩
          · change Gb'.Adj (eR.symm (eR ⟨x, hR' hxR'⟩)).1 (eL.symm (eL ⟨y, hL' hyL'⟩)).1
            simpa using hxy
          · change s((eR.symm (eR ⟨x, hR' hxR'⟩)).1, (eL.symm (eL ⟨y, hL' hyL'⟩)).1) = s(x, y)
            simp
  rw [← hK_edges] at hlt
  obtain ⟨fK, hfKA, hfKB⟩ := exists_partPreservingCopy_of_zarankiewiczGraph_lt hK_le
    (by simpa [Fintype.card_fin] using hlt)
  refine extend_bipartite_copy hBip (hLR.mono hL' hR') hcardL hcardR
    (Finset.univ.filter fun w ↦ ∃ z, H.Adj w z)
    (fun x y hxy ↦ ⟨mem_filter.mpr ⟨mem_univ _, y, hxy⟩,
      mem_filter.mpr ⟨mem_univ _, x, hxy.symm⟩⟩)
    (fun x ↦ emb (fK x.1)) (fun _ _ h ↦ Subtype.ext (fK.injective (emb.injective h)))
    (fun _ _ hxy ↦ fK.toHom.map_adj hxy) ?_ ?_
  · rintro ⟨x, hxS⟩ hxB
    obtain ⟨y, hxy⟩ := (mem_filter.mp hxS).2
    obtain ⟨i, hi⟩ := hfKA x ((hBip.mem_of_adj hxy).elim (fun h ↦ h.1) (fun h ↦ (hxB h.1).elim))
    have hfxL : emb (fK x) ∈ L := by change embFun (fK x) ∈ L; rw [hi]; exact (eL.symm i).2
    exact (fK.toHom.map_adj hxy).2.elim (fun h ↦ h.1)
      (fun h ↦ (Finset.disjoint_left.mp hLR hfxL (hR' h.1)).elim)
  · rintro ⟨y, hyS⟩ hyB
    obtain ⟨x, hyx⟩ := (mem_filter.mp hyS).2
    obtain ⟨j, hj⟩ := hfKB y hyB
    have hfyR : emb (fK y) ∈ R := by change embFun (fK y) ∈ R; rw [hj]; exact (eR.symm j).2
    exact (fK.toHom.map_adj hyx).2.elim
      (fun h ↦ (Finset.disjoint_left.mp hLR (hL' h.1) hfyR).elim) (fun h ↦ h.1)

private lemma gluingExtremal_of_erdosSimonovitsZarankiewicz
    (hES : ErdosSimonovitsZarankiewiczConjecture) : GluingExtremalConjecture := by
  classical
  intro W₁ W₂ _ _ H₁ H₂ hBip₁ hBip₂ hE₁ hE₂ u v
  have hlower : (fun n : ℕ ↦ (extremalNumber n H₁ : ℝ) + (extremalNumber n H₂ : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n (vertexGlue H₁ H₂ u v) : ℝ)) := by
    rw [isBigO_iff]; refine ⟨2, Eventually.of_forall fun n ↦ ?_⟩
    have h1 : (extremalNumber n H₁ : ℝ) ≤ (extremalNumber n (vertexGlue H₁ H₂ u v) : ℝ) := by
      exact_mod_cast (vertexGlue_isContained_left H₁ H₂ u v).extremalNumber_le (n := n)
    have h2 : (extremalNumber n H₂ : ℝ) ≤ (extremalNumber n (vertexGlue H₁ H₂ u v) : ℝ) := by
      exact_mod_cast (vertexGlue_isContained_right H₁ H₂ u v).extremalNumber_le (n := n)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_natCast]; linarith
  suffices hupper : (fun n : ℕ ↦ (extremalNumber n (vertexGlue H₁ H₂ u v) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n H₁ : ℝ) + (extremalNumber n H₂ : ℝ)) from ⟨hupper, hlower⟩
  by_cases hacyc : H₁.IsAcyclic ∧ H₂.IsAcyclic
  · rw [isBigO_iff]
    refine ⟨3 * ((Fintype.card W₁ + Fintype.card W₂ : ℕ) : ℝ), eventually_atTop.mpr ⟨2,
      fun n hn ↦ ?_⟩⟩
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    have h1 : (extremalNumber n (vertexGlue H₁ H₂ u v) : ℝ) ≤
        3 * ((Fintype.card W₁ + Fintype.card W₂ : ℕ) : ℝ) * (extremalNumber n H₁ : ℝ) := by
      exact_mod_cast extremalNumber_vertexGlue_le_of_isAcyclic hacyc.1 hacyc.2 hE₁ u v hn
    nlinarith [Nat.cast_nonneg (α := ℝ) (extremalNumber n H₂)]
  · obtain ⟨K, α, hK, hα, hpow⟩ : ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ n : ℕ, 2 ≤ n →
        K * (n : ℝ) ^ (1 + α) ≤ (extremalNumber n H₁ : ℝ) + (extremalNumber n H₂ : ℝ) := by
      rw [not_and_or] at hacyc
      rcases hacyc with h1 | h2
      · obtain ⟨K, α, hK, hα, h⟩ := exists_rpow_le_extremalNumber_of_not_isAcyclic H₁ h1
        exact ⟨K, α, hK, hα,
          fun n hn ↦ (h n hn).trans (by linarith [Nat.cast_nonneg (α := ℝ) (extremalNumber n H₂)])⟩
      · obtain ⟨K, α, hK, hα, h⟩ := exists_rpow_le_extremalNumber_of_not_isAcyclic H₂ h2
        exact ⟨K, α, hK, hα,
          fun n hn ↦ (h n hn).trans (by linarith [Nat.cast_nonneg (α := ℝ) (extremalNumber n H₁)])⟩
    obtain ⟨A₁, B₁, hBW₁, huB₁⟩ := exists_isBipartiteWith_mem_right hBip₁ u
    obtain ⟨A₂, B₂, hBW₂, hvB₂⟩ := exists_isBipartiteWith_mem_right hBip₂ v
    obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp (hES H₁ A₁ B₁ hBW₁).isBigO
    obtain ⟨C₂, hC₂⟩ := isBigO_iff.mp (hES H₂ A₂ B₂ hBW₂).isBigO
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC₁
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hC₂
    let C : ℝ := max 1 (max C₁ C₂)
    have hC1 : 1 ≤ C := le_max_left _ _
    have hC_pos : 0 < C := by linarith
    let m₁ : ℕ := Fintype.card W₁; let m₂ : ℕ := Fintype.card W₂; let m : ℕ := max m₁ m₂
    have hm₁_pos : 1 ≤ m₁ := Fintype.card_pos_iff.mpr ⟨u⟩
    obtain ⟨N₀, hkey⟩ := exists_copy_vertexGlue_of_dense_bipartite.{0} hK hα
    let Nroom : ℕ := Nat.ceil (((m : ℝ) / K) ^ (1 / α))
    let Nfin : ℕ := max 4 (max (2 * N₀ + 2) (max (2 * max N₁ N₂ + 2) (max (2 * m + 2) Nroom)))
    rw [isBigO_iff]; refine ⟨4 * 48 * C * (m₁ : ℝ), eventually_atTop.mpr ⟨Nfin, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    have hn4 : 4 ≤ n := (le_max_left 4 _).trans hn
    have hr1 := (le_max_right 4 _).trans hn
    have hnN₀ : 2 * N₀ + 2 ≤ n := (le_max_left _ _).trans hr1
    have hr2 := (le_max_right _ _).trans hr1
    have hnN₁₂ : 2 * max N₁ N₂ + 2 ≤ n := (le_max_left _ _).trans hr2
    have hr3 := (le_max_right _ _).trans hr2
    have hnm : 2 * m + 2 ≤ n := (le_max_left _ _).trans hr3
    have hnRoom : Nroom ≤ n := (le_max_right _ _).trans hr3
    set k : ℕ := n / 2
    have h2k_le : 2 * k ≤ n := by omega
    have h2k_ge_m : m ≤ 2 * k := by omega
    have hroom : (m : ℝ) * (n : ℝ) ≤ K * (n : ℝ) ^ (1 + α) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) / K := by positivity
      have hrpow := Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil _).trans (by exact_mod_cast hnRoom : (Nroom : ℝ) ≤ (n : ℝ))) hα.le
      rw [← Real.rpow_mul hm_nn, one_div_mul_cancel hα.ne', Real.rpow_one] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow hK.le
      rw [mul_div_cancel₀ _ hK.ne'] at hmul
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Real.rpow_add hn_pos, Real.rpow_one]; nlinarith only [hmul, hn_pos]
    have hz1_bd : (zarankiewiczGraph k k H₁ A₁ B₁ : ℝ) ≤ C * (extremalNumber n H₁ : ℝ) := by
      have h1 := hN₁ k (by have := le_max_left N₁ N₂; omega); simp only [Real.norm_natCast] at h1
      have h2a := bipartiteExtremalNumber_le_extremalNumber k k H₁; rw [← two_mul] at h2a
      have h2 := h2a.trans (extremalNumber_mono_left_of_card_le H₁
        ((le_max_left m₁ m₂).trans h2k_ge_m) h2k_le)
      exact h1.trans ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hC_pos.le))
    have hz2_bd : (zarankiewiczGraph k k H₂ A₂ B₂ : ℝ) ≤ C * (extremalNumber n H₂ : ℝ) := by
      have h1 := hN₂ k (by have := le_max_right N₁ N₂; omega); simp only [Real.norm_natCast] at h1
      have h2a := bipartiteExtremalNumber_le_extremalNumber k k H₂; rw [← two_mul] at h2a
      have h2 := h2a.trans (extremalNumber_mono_left_of_card_le H₂
        ((le_max_right m₁ m₂).trans h2k_ge_m) h2k_le)
      exact h1.trans ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hC_pos.le))
    rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg _ (by positivity)]
    intro G _ hfree; by_contra hgt; push Not at hgt; rw [Fintype.card_fin] at hgt
    obtain ⟨S, hScard, hS_half⟩ := exists_even_induced_subgraph_ge_half hn4 G
    let G₀ : SimpleGraph S := G.induce (S : Set (Fin n))
    obtain ⟨L, R, hLR, hunion, hLcard, hcut⟩ := exists_balanced_bipartite_subgraph G₀
    have hLk : L.card = k := by rw [hLcard, Fintype.card_coe, hScard]; omega
    have hRk : R.card = k := by
      have := card_union_of_disjoint hLR
      rw [hunion, card_univ, Fintype.card_coe, hScard, hLk] at this; omega
    let Gb : SimpleGraph S := G₀.between (L : Set S) (R : Set S)
    have hGb_gt : 48 * C * (m₁ : ℝ) * ((extremalNumber n H₁ : ℝ) + (extremalNumber n H₂ : ℝ)) <
        (Gb.edgeFinset.card : ℝ) := by
      have h4 : (G.edgeFinset.card : ℝ) ≤ 4 * (Gb.edgeFinset.card : ℝ) := by
        change G.edgeFinset.card ≤ 2 * G₀.edgeFinset.card at hS_half
        change G₀.edgeFinset.card ≤ 2 * Gb.edgeFinset.card at hcut
        exact_mod_cast (by omega : G.edgeFinset.card ≤ 4 * Gb.edgeFinset.card)
      linarith
    have hGb_dense : K * (Fintype.card S : ℝ) ^ (1 + α) ≤ (Gb.edgeFinset.card : ℝ) := by
      have hS_le : (Fintype.card S : ℝ) ≤ (n : ℝ) := by
        rw [Fintype.card_coe, hScard]; exact_mod_cast h2k_le
      have hm1R : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁_pos
      have h48 : (1 : ℝ) ≤ 48 * C * (m₁ : ℝ) := by nlinarith only [hC1, hm1R]
      have h2 : (extremalNumber n H₁ : ℝ) + (extremalNumber n H₂ : ℝ) ≤ (Gb.edgeFinset.card : ℝ) :=
        by
        nlinarith only [hGb_gt, h48, Nat.cast_nonneg (α := ℝ) (extremalNumber n H₁),
          Nat.cast_nonneg (α := ℝ) (extremalNumber n H₂)]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hS_le (by linarith))
        hK.le).trans ((hpow n (by omega)).trans h2)
    have hsubGb : vertexGlue H₁ H₂ u v ⊑ Gb := by
      refine hkey H₁ H₂ u v Gb L R hLR hunion (fun _ _ h ↦ h.2)
        (by rw [Fintype.card_coe, hScard]; omega) hGb_dense fun L' R' hL' hR' hcard' ↦ ?_
      have hgt' : C * ((extremalNumber n H₁ : ℝ) + (extremalNumber n H₂ : ℝ)) <
          ((Gb.between (L' : Set S) (R' : Set S)).edgeFinset.card : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 48 * (m₁ : ℝ))] at hcard'
        nlinarith only [hcard', hGb_gt]
      have hz1_lt : zarankiewiczGraph k k H₁ A₁ B₁ <
          (Gb.between (L' : Set S) (R' : Set S)).edgeFinset.card := by
        have : (0 : ℝ) ≤ C * (extremalNumber n H₂ : ℝ) := by positivity
        exact_mod_cast (by linarith : (zarankiewiczGraph k k H₁ A₁ B₁ : ℝ) <
          ((Gb.between (L' : Set S) (R' : Set S)).edgeFinset.card : ℝ))
      have hz2_lt : zarankiewiczGraph k k H₂ A₂ B₂ <
          (Gb.between (L' : Set S) (R' : Set S)).edgeFinset.card := by
        have : (0 : ℝ) ≤ C * (extremalNumber n H₁ : ℝ) := by positivity
        exact_mod_cast (by linarith : (zarankiewiczGraph k k H₂ A₂ B₂ : ℝ) <
          ((Gb.between (L' : Set S) (R' : Set S)).edgeFinset.card : ℝ))
      have hedge_le_prod : (Gb.between (L' : Set S) (R' : Set S)).edgeFinset.card ≤
        L'.card * R'.card := by
        rw [card_edgeFinset_between_eq_sum Gb (hLR.mono hL' hR')]
        exact (sum_le_sum fun _ _ ↦ card_le_card inter_subset_right).trans_eq
          (by rw [sum_const, smul_eq_mul, Nat.mul_comm])
      have hmk_le : m * k ≤ L'.card * R'.card := by
        have h1 : (m : ℝ) * (k : ℝ) ≤ (m : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : k ≤ n)) (Nat.cast_nonneg _)
        have h2 : K * (n : ℝ) ^ (1 + α) ≤
          C * ((extremalNumber n H₁ : ℝ) + (extremalNumber n H₂ : ℝ)) := by
          have := hpow n (by omega)
          nlinarith only [this, hC1, Nat.cast_nonneg (α := ℝ) (extremalNumber n H₁),
            Nat.cast_nonneg (α := ℝ) (extremalNumber n H₂)]
        have hp : ((Gb.between (L' : Set S) (R' : Set S)).edgeFinset.card : ℝ) ≤
            ((L'.card * R'.card : ℕ) : ℝ) := by exact_mod_cast hedge_le_prod
        exact_mod_cast (by linarith : (m : ℝ) * (k : ℝ) ≤ ((L'.card * R'.card : ℕ) : ℝ))
      have hk_pos : 0 < k := by omega
      have hL'_card : m ≤ L'.card := by
        have hR'_le : R'.card ≤ k := (card_le_card hR').trans_eq hRk
        by_contra hlt; push Not at hlt
        exact absurd hmk_le (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left L'.card hR'_le)
          (Nat.mul_lt_mul_of_pos_right hlt hk_pos)))
      have hR'_card : m ≤ R'.card := by
        have hL'_le : L'.card ≤ k := (card_le_card hL').trans_eq hLk
        by_contra hlt; push Not at hlt
        have hlt' : k * R'.card < m * k := by
          rw [Nat.mul_comm m k]; exact Nat.mul_lt_mul_of_pos_left hlt hk_pos
        exact absurd hmk_le (not_le_of_gt (lt_of_le_of_lt
          (Nat.mul_le_mul_right R'.card hL'_le) hlt'))
      obtain ⟨f₁, _, hf₁B, hf₁r⟩ := exists_copy_between_of_zarankiewicz_lt hBW₁ hLR hLk hRk
        hL' hR' ((le_max_left m₁ m₂).trans hL'_card) ((le_max_left m₁ m₂).trans hR'_card) hz1_lt
      obtain ⟨f₂, _, hf₂B, hf₂r⟩ := exists_copy_between_of_zarankiewicz_lt hBW₂ hLR hLk hRk
        hL' hR' ((le_max_right m₁ m₂).trans hL'_card) ((le_max_right m₁ m₂).trans hR'_card) hz2_lt
      exact ⟨⟨f₁, hf₁B u huB₁, hf₁r⟩, ⟨f₂, hf₂B v hvB₂, hf₂r⟩⟩
    exact hfree ((hsubGb.trans ⟨Copy.ofLE Gb G₀ between_le⟩).trans ⟨Copy.induce G (S : Set
      (Fin n))⟩)

/-- The general bipartite gluing conjecture, the self-gluing conjecture, and the Erdős–Simonovits
Zarankiewicz conjecture are all equivalent. -/
theorem gluing_conjectures_tfae :
    List.TFAE
      [GluingExtremalConjecture,
       GluingSelfExtremalConjecture,
       ErdosSimonovitsZarankiewiczConjecture] := by
  tfae_have 1 → 2 := gluingSelf_of_gluingExtremal
  tfae_have 2 → 3 := erdosSimonovitsZarankiewicz_of_gluingSelf
  tfae_have 3 → 1 := gluingExtremal_of_erdosSimonovitsZarankiewicz
  tfae_finish

/-- Equivalence between the general gluing conjecture and the self-gluing conjecture. -/
theorem gluingExtremalConjecture_iff_gluingSelfExtremalConjecture :
    GluingExtremalConjecture ↔ GluingSelfExtremalConjecture :=
  gluing_conjectures_tfae.out 1 2

/-- Equivalence between the self-gluing conjecture and the Erdős–Simonovits Zarankiewicz
conjecture. -/
theorem gluingSelfExtremalConjecture_iff_erdosSimonovitsZarankiewiczConjecture :
    GluingSelfExtremalConjecture ↔ ErdosSimonovitsZarankiewiczConjecture :=
  gluing_conjectures_tfae.out 2 3

/-- Equivalence between the general gluing conjecture and the Erdős–Simonovits Zarankiewicz
conjecture. -/
theorem gluingExtremalConjecture_iff_erdosSimonovitsZarankiewiczConjecture :
    GluingExtremalConjecture ↔ ErdosSimonovitsZarankiewiczConjecture :=
  gluing_conjectures_tfae.out 1 3

end GluingConjecturesTFAE

/-! ### 4. Disproof of the Erdős–Simonovits Degeneracy Conjecture -/

section DegeneracyDisproof

/-- For every integer `r ≥ 2`, the Erdős–Simonovits degeneracy conjecture is false: gluing two
copies of the bipartite critical `r`-degenerate graph `criticalDegenerateGraph r` at its unique
degree-`r` vertex yields a bipartite graph that is not `r`-degenerate yet has the same extremal
order `Θ(ex(n, criticalDegenerateGraph r))`. -/
theorem not_erdosSimonovitsDegeneracyConjecture {r : ℕ} (hr : 2 ≤ r) :
    ¬ ErdosSimonovitsDegeneracyConjecture r := by
  classical
  intro hconj
  let H := criticalDegenerateGraph r
  have hBip : H.IsBipartite := criticalDegenerateGraph_isBipartite r
  have hDeg : H.IsSubgraphDegenerate r := criticalDegenerateGraph_isSubgraphDegenerate r
  have : Fintype (GluingVertex (vertexGlueIso H H .w .w)) :=
    Fintype.ofEquiv _ (gluingVertexEquivSum (vertexGlueIso H H .w .w)).symm
  have hTheta := extremalNumber_vertexGlue_isTheta_of_same_part
    (criticalDegenerateGraph_connected (by omega))
    (criticalDegenerateGraph_isBipartiteWith r)
    (two_le_card_edgeSet_criticalDegenerateGraph hr)
    (Or.inr ⟨mem_criticalDegenerateRightPart_w r, mem_criticalDegenerateRightPart_w r⟩)
  have hDeg_glue : (vertexGlue H H .w .w).IsSubgraphDegenerate r :=
    (hconj (vertexGlue H H .w .w) (vertexGlue_isBipartite hBip hBip)).mp
      (hTheta.isBigO.trans ((hconj H hBip).mpr hDeg))
  have hcrit : IsCriticalDegenerate H r :=
    ⟨hDeg, .w, degree_criticalDegenerateGraph_w r,
      fun v hv ↦ criticalDegenerateGraph_degree_ge_of_ne_w hr hv⟩
  exact not_isSubgraphDegenerate_vertexGlue_of_isCriticalDegenerate (by omega) hcrit
    (degree_criticalDegenerateGraph_w r) hDeg_glue

/-- Disproof of the `r = 2` Erdős–Simonovits degeneracy conjecture (`ex(n, H) = O(n^{3/2})` iff
`H` is `2`-degenerate). -/
theorem not_erdosSimonovitsDegeneracyConjecture_two :
    ¬ ErdosSimonovitsDegeneracyConjecture 2 :=
  not_erdosSimonovitsDegeneracyConjecture le_rfl

end DegeneracyDisproof

end Papers.arxiv_2501_12953
