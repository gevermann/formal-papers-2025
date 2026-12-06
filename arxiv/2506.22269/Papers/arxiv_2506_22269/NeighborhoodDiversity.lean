module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Dvořák, Dušan Knop, Michal Opler,
   Jan Pokorný, Ondřej Suchý, Krisztina Szilágyi, "Density of Traceable Graphs",
   arXiv:2506.22269v1, https://arxiv.org/abs/2506.22269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2506_22269.Preliminaries
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Edge Density of Traceable Graphs with Bounded Neighborhood Diversity

This module formalizes Theorems 7 and 8 of *Density of Traceable Graphs* (`arXiv:2506.22269v1`,
Section 3):

1. `lower_bound_nd` (`thm:lower_bound_nd`, Theorem 7): every traceable finite graph `G` on
   `n ≥ 2` vertices has at least `n^2 / (4 * G.neighborhoodDiversity)` edges.
2. `upper_bound_nd` (`thm:upper_bound_nd`, Theorem 8): for every `d ≥ 1` and infinitely many `n`,
   there exists a traceable graph on `n` vertices with `G.neighborhoodDiversity ≤ 2 * d` and at
   most `2 * n^2 / d` edges.

## Main declarations

- `Papers.arxiv_2506_22269.lower_bound_nd`
- `Papers.arxiv_2506_22269.upper_bound_nd`

## Source correspondence

- `main.tex`:
  - `thm:lower_bound_nd` (L290–312, Theorem 7): `lower_bound_nd`.
  - `thm:upper_bound_nd` (L314–319, Theorem 8): `upper_bound_nd`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_22269

open Finset SimpleGraph

/-! ### 1. Lower Bound via Twin-Partition Double Counting and Jensen -/

section LowerBound

private lemma card_cross_neighbors_aux {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} (hind : G.IsIndepSet (A : Set V)) :
    ∀ m : List V, m.Nodup → m.IsChain G.Adj →
      (m.filter fun v ↦ decide (v ∈ A)).length - 1 ≤
        (m.filter fun w ↦ decide (w ∉ A ∧ ∃ u ∈ A, G.Adj u w)).length
  | [], _, _ => by simp
  | [x], _, _ => by
    by_cases hx : x ∈ A <;> simp [hx]
  | x :: y :: t', hm_nd, hm_ch => by
    rw [List.isChain_cons_cons] at hm_ch
    have hxy : G.Adj x y := hm_ch.1
    have hnd_yt : (y :: t').Nodup := (List.nodup_cons.mp hm_nd).2
    have hnd_t : t'.Nodup := (List.nodup_cons.mp hnd_yt).2
    have hch_t : t'.IsChain G.Adj := hm_ch.2.tail
    by_cases hx : x ∈ A
    · have hy : y ∉ A := fun hyA ↦
        (G.isIndepSet_iff.mp hind) hx hyA (G.ne_of_adj hxy) hxy
      have iht := card_cross_neighbors_aux hind t' hnd_t hch_t
      have h1 : ((x :: y :: t').filter fun v ↦ decide (v ∈ A)).length =
          (t'.filter fun v ↦ decide (v ∈ A)).length + 1 := by
        have hxf : decide (x ∈ A) = true := decide_eq_true hx
        have hyf : decide (y ∈ A) = false := decide_eq_false hy
        rw [List.filter_cons, hxf]
        simp only [↓reduceIte, List.length_cons]
        rw [List.filter_cons, hyf]
        simp only [Bool.false_eq_true, ↓reduceIte]
      have h2 : ((x :: y :: t').filter fun w ↦ decide (w ∉ A ∧ ∃ u ∈ A, G.Adj u w)).length =
          (t'.filter fun w ↦ decide (w ∉ A ∧ ∃ u ∈ A, G.Adj u w)).length + 1 := by
        have hxf : decide (x ∉ A ∧ ∃ u ∈ A, G.Adj u x) = false :=
          decide_eq_false fun h ↦ h.1 hx
        have hyf : decide (y ∉ A ∧ ∃ u ∈ A, G.Adj u y) = true :=
          decide_eq_true ⟨hy, x, hx, hxy⟩
        rw [List.filter_cons, hxf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_cons, hyf]
        simp only [↓reduceIte, List.length_cons]
      omega
    · have iht := card_cross_neighbors_aux hind (y :: t') hnd_yt hm_ch.2
      have h1 : ((x :: y :: t').filter fun v ↦ decide (v ∈ A)).length =
          ((y :: t').filter fun v ↦ decide (v ∈ A)).length := by
        rw [List.filter_cons, decide_eq_false hx]
        simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hx_good : ∃ u ∈ A, G.Adj u x
      · have h2 : ((x :: y :: t').filter fun w ↦ decide (w ∉ A ∧ ∃ u ∈ A, G.Adj u w)).length =
            ((y :: t').filter fun w ↦ decide (w ∉ A ∧ ∃ u ∈ A, G.Adj u w)).length + 1 := by
          rw [List.filter_cons, decide_eq_true ⟨hx, hx_good⟩]
          simp only [↓reduceIte, List.length_cons]
        omega
      · have h2 : ((x :: y :: t').filter fun w ↦ decide (w ∉ A ∧ ∃ u ∈ A, G.Adj u w)).length =
            ((y :: t').filter fun w ↦ decide (w ∉ A ∧ ∃ u ∈ A, G.Adj u w)).length := by
          rw [List.filter_cons, decide_eq_false fun h ↦ hx_good h.2]
          simp only [Bool.false_eq_true, ↓reduceIte]
        omega

private lemma card_cross_neighbors_of_isIndepSet_isChain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} (hind : G.IsIndepSet (A : Set V))
    {l : List V} (hnd : l.Nodup) (hchain : l.IsChain G.Adj) (hsub : ∀ v ∈ A, v ∈ l) :
    A.card - 1 ≤
      (Finset.univ.filter fun w : V ↦ w ∉ A ∧ ∃ u ∈ A, G.Adj u w).card := by
  have hm := card_cross_neighbors_aux hind l hnd hchain
  have hA_le : A.card ≤ (l.filter fun v ↦ decide (v ∈ A)).length := by
    have hsub' : A ⊆ (l.filter fun v ↦ decide (v ∈ A)).toFinset := by
      intro v hv
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨hsub v hv, by simpa⟩
    exact (Finset.card_le_card hsub').trans (List.toFinset_card_le _)
  have hW_le : (l.filter fun w ↦ decide (w ∉ A ∧ ∃ u ∈ A, G.Adj u w)).length ≤
      (Finset.univ.filter fun w : V ↦ w ∉ A ∧ ∃ u ∈ A, G.Adj u w).card := by
    have hnd_f : (l.filter fun w ↦ decide (w ∉ A ∧ ∃ u ∈ A, G.Adj u w)).Nodup :=
      hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    refine Finset.card_le_card fun w hw ↦ ?_
    rw [List.mem_toFinset, List.mem_filter] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using hw.2
  omega

/-- **Theorem 7** (`thm:lower_bound_nd`, `arXiv:2506.22269v1`, Section 3):
Every traceable finite simple graph `G` on `n ≥ 2` vertices has at least
`n^2 / (4 * G.neighborhoodDiversity)` edges. -/
theorem lower_bound_nd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hham : G.HasHamiltonianPath) :
    (Fintype.card V : ℝ) ^ 2 / (4 * (G.neighborhoodDiversity : ℝ)) ≤
      (G.edgeFinset.card : ℝ) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let d := G.neighborhoodDiversity
  have hd_pos : 1 ≤ d := one_le_neighborhoodDiversity G
  by_cases hn2d : Fintype.card V ≤ 2 * d
  · have hedge : Fintype.card V - 1 ≤ G.edgeFinset.card :=
      card_sub_one_le_card_edgeFinset_of_hasHamiltonianPath hham
    have hedgeR : (Fintype.card V : ℝ) - 1 ≤ (G.edgeFinset.card : ℝ) := by
      have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
        exact_mod_cast hedge
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hcast
      exact hcast
    have hnR : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hn2dR : (Fintype.card V : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hn2d
    have h1 : (Fintype.card V : ℝ) ^ 2 / (4 * (d : ℝ)) ≤ (Fintype.card V : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · have h2d_le_n : 2 * d ≤ Fintype.card V := by omega
    obtain ⟨P, hP, hPne⟩ := G.exists_isTwinPartition_neighborhoodDiversity
    let Vof : Fin d → Finset V := fun i ↦ (P i).toFinset
    have hVof_eq : ∀ i : Fin d, (Vof i : Set V) = P i := fun i ↦ Set.coe_toFinset (P i)
    have hVof_disj : Pairwise fun i j : Fin d ↦ Disjoint (Vof i) (Vof j) := fun i j hij ↦ by
      dsimp only
      rw [← Finset.disjoint_coe, hVof_eq i, hVof_eq j]
      exact hP.disjoint hij
    have hsum_card : ∑ i : Fin d, (Vof i).card = Fintype.card V := by
      have h := hP.sum_card_eq
      simp_rw [← Set.fintypeCard_eq_ncard, ← Set.toFinset_card] at h
      exact h
    obtain ⟨u₀, v₀, p, hp⟩ := hham
    let cliqueEdges : Fin d → Finset (Sym2 V) := fun i ↦
      G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Vof i
    let crossEdges : Fin d → Finset (Sym2 V) := fun i ↦
      G.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ Vof i) ∧ (∃ y ∈ e, y ∉ Vof i)
    have hclique_card : ∀ i : Fin d, G.IsClique (P i) →
        2 * (cliqueEdges i).card = (Vof i).card * ((Vof i).card - 1) := by
      intro i hcl
      have heq : cliqueEdges i =
          (Vof i).offDiag.image (fun uv ↦ s(uv.1, uv.2)) := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [cliqueEdges, Finset.mem_filter, mem_edgeFinset, Sym2.mem_iff, forall_eq_or_imp,
            forall_eq, Finset.mem_image, Finset.mem_offDiag]
          constructor
          · rintro ⟨hadj, ha, hb⟩
            exact ⟨(a, b), ⟨ha, hb, G.ne_of_adj hadj⟩, rfl⟩
          · rintro ⟨⟨x, y⟩, ⟨hx, hy, hne⟩, hxy⟩
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hcl (by rwa [← hVof_eq i]) (by rwa [← hVof_eq i]) hne, hx, hy⟩
            · exact ⟨hcl (by rwa [← hVof_eq i]) (by rwa [← hVof_eq i]) hne.symm, hy, hx⟩
      have hcard_img : ((Vof i).offDiag.image (fun uv ↦ s(uv.1, uv.2))).card * 2 =
          (Vof i).offDiag.card := by
        let g : (Vof i).offDiag → cliqueEdges i := fun ⟨⟨a, b⟩, h⟩ ↦
          ⟨s(a, b), by
            rw [heq, Finset.mem_image]
            exact ⟨(a, b), h, rfl⟩⟩
        have hfib : ∀ e ∈ cliqueEdges i,
            ((Vof i).offDiag.filter fun uv ↦ s(uv.1, uv.2) = e).card = 2 := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [cliqueEdges, Finset.mem_filter, mem_edgeFinset, Sym2.mem_iff,
              forall_eq_or_imp, forall_eq] at he
            have hne : a ≠ b := G.ne_of_adj he.1
            have hset : ((Vof i).offDiag.filter fun uv ↦ s(uv.1, uv.2) = s(a, b)) =
                {(a, b), (b, a)} := by
              ext ⟨x, y⟩
              simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
              constructor
              · rintro ⟨_, hxy⟩
                exact hxy
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨he.2.1, he.2.2, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨⟨he.2.2, he.2.1, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
            rw [hset, Finset.card_pair]
            intro h
            exact hne (Prod.mk.inj h).1
        have hsum_off : (Vof i).offDiag.card =
            ∑ e ∈ cliqueEdges i, ((Vof i).offDiag.filter fun uv ↦ s(uv.1, uv.2) = e).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext ⟨a, b⟩
            simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro h
              refine ⟨s(a, b), ?_, h, rfl⟩
              rw [heq, Finset.mem_image]
              exact ⟨(a, b), Finset.mem_offDiag.mpr h, rfl⟩
            · rintro ⟨_, _, h, _⟩
              exact h
          · intro e₁ _ e₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            rintro ⟨a, b⟩ h1 h2
            rw [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        rw [hsum_off, Finset.sum_congr rfl hfib]
        simp [heq, mul_comm]
      rw [heq, mul_comm 2, hcard_img, Finset.offDiag_card]
      have hcard_pos : (Vof i).card * (Vof i).card - (Vof i).card =
          (Vof i).card * ((Vof i).card - 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      rw [← hcard_pos, mul_comm]
    have hcross_card : ∀ i : Fin d, G.IsIndepSet (P i) →
        (Vof i).card * ((Vof i).card - 1) ≤ (crossEdges i).card := by
      intro i hind
      have hind' : G.IsIndepSet (Vof i : Set V) := by rwa [hVof_eq i]
      have hnb := card_cross_neighbors_of_isIndepSet_isChain hind' hp.isPath.support_nodup
        p.isChain_adj_support (fun v _ ↦ hp.mem_support v)
      let W : Finset V := Finset.univ.filter fun w : V ↦ w ∉ Vof i ∧ ∃ u ∈ Vof i, G.Adj u w
      have hsub : (Vof i ×ˢ W).image (fun uw ↦ s(uw.1, uw.2)) ⊆ crossEdges i := by
        intro e he
        rw [Finset.mem_image] at he
        obtain ⟨⟨u, w⟩, huw, rfl⟩ := he
        rw [Finset.mem_product] at huw
        obtain ⟨hu, hw⟩ := huw
        rw [Finset.mem_filter] at hw
        obtain ⟨_, hw_out, u₀', hu₀', hadj₀⟩ := hw
        have hadj : G.Adj u w := by
          have hmod := (hP.isTwinClass i).isModule
          have hwP : w ∉ P i := by rwa [← hVof_eq i]
          have huP : u ∈ P i := by rwa [← hVof_eq i]
          have hu₀P : u₀' ∈ P i := by rwa [← hVof_eq i]
          exact (hmod.adj_iff_left hwP hu₀P huP).mp hadj₀
        dsimp only [crossEdges]
        rw [Finset.mem_filter, mem_edgeFinset]
        exact ⟨hadj, ⟨u, Sym2.mem_mk_left _ _, hu⟩, ⟨w, Sym2.mem_mk_right _ _, hw_out⟩⟩
      have hinj : Set.InjOn (fun uw : V × V ↦ s(uw.1, uw.2))
          ((Vof i ×ˢ W : Finset (V × V)) : Set (V × V)) := by
        rintro ⟨u₁, w₁⟩ h1 ⟨u₂, w₂⟩ h2 heq
        rw [Finset.mem_coe, Finset.mem_product] at h1 h2
        have hw₁ : w₁ ∉ Vof i := (Finset.mem_filter.mp h1.2).2.1
        have hw₂ : w₂ ∉ Vof i := (Finset.mem_filter.mp h2.2).2.1
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd h2.1 hw₁
      have hcard_img : ((Vof i ×ˢ W).image (fun uw ↦ s(uw.1, uw.2))).card =
          (Vof i).card * W.card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_product]
      have hmul : (Vof i).card * ((Vof i).card - 1) ≤ (Vof i).card * W.card :=
        Nat.mul_le_mul_left _ hnb
      exact hmul.trans (hcard_img ▸ Finset.card_le_card hsub)
    let contrib : Sym2 V → Fin d → ℕ := fun e i ↦
      if G.IsClique (P i) then (if e ∈ cliqueEdges i then 2 else 0)
      else (if e ∈ crossEdges i then 1 else 0)
    have hcontrib_row : ∀ e ∈ G.edgeFinset, ∑ i : Fin d, contrib e i ≤ 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨iu, hiu⟩ := hP.exists_unique_mem u
        obtain ⟨iv, hiv⟩ := hP.exists_unique_mem v
        have hu_mem : u ∈ Vof iu := Finset.mem_coe.mp ((hVof_eq iu).symm ▸ hiu.1)
        have hv_mem : v ∈ Vof iv := Finset.mem_coe.mp ((hVof_eq iv).symm ▸ hiv.1)
        by_cases hsame : iu = iv
        · subst hsame
          have hsum_single : ∑ i : Fin d, contrib s(u, v) i = contrib s(u, v) iu := by
            refine Finset.sum_eq_single iu (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
            have hu_not : u ∉ Vof i :=
              fun hu ↦ hi (hP.eq_of_mem ((hVof_eq i) ▸ (Finset.mem_coe.mpr hu)) hiu.1)
            have hv_not : v ∉ Vof i :=
              fun hv ↦ hi (hP.eq_of_mem ((hVof_eq i) ▸ (Finset.mem_coe.mpr hv)) hiv.1)
            have hnot_cl : s(u, v) ∉ cliqueEdges i := by
              simp [cliqueEdges, Sym2.mem_iff, hu_not]
            have hnot_cr : s(u, v) ∉ crossEdges i := by
              simp [crossEdges, Sym2.mem_iff, hu_not, hv_not]
            dsimp only [contrib]
            split_ifs <;> simp_all
          rw [hsum_single]
          dsimp only [contrib]
          split_ifs <;> omega
        · have hnot_cl : ∀ i : Fin d, s(u, v) ∉ cliqueEdges i := by
            intro i hmem
            dsimp only [cliqueEdges] at hmem
            rw [Finset.mem_filter] at hmem
            have hu_i := hmem.2 u (Sym2.mem_mk_left _ _)
            have hv_i := hmem.2 v (Sym2.mem_mk_right _ _)
            have h1 := hP.eq_of_mem ((hVof_eq i) ▸ (Finset.mem_coe.mpr hu_i)) hiu.1
            have h2 := hP.eq_of_mem ((hVof_eq i) ▸ (Finset.mem_coe.mpr hv_i)) hiv.1
            exact hsame (h1.symm.trans h2)
          have hcr_only : ∀ i : Fin d, s(u, v) ∈ crossEdges i → i = iu ∨ i = iv := by
            intro i hmem
            dsimp only [crossEdges] at hmem
            rw [Finset.mem_filter] at hmem
            obtain ⟨x, hx, hx_mem⟩ := hmem.2.1
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · left; exact hP.eq_of_mem ((hVof_eq i) ▸ (Finset.mem_coe.mpr hx_mem)) hiu.1
            · right; exact hP.eq_of_mem ((hVof_eq i) ▸ (Finset.mem_coe.mpr hx_mem)) hiv.1
          have hle_two : ∑ i : Fin d, contrib s(u, v) i ≤
              contrib s(u, v) iu + contrib s(u, v) iv := by
            have hzero : ∀ i : Fin d, i ≠ iu → i ≠ iv → contrib s(u, v) i = 0 := by
              intro i h1 h2
              have hnc := hnot_cl i
              have hnr : s(u, v) ∉ crossEdges i := fun hc ↦ by
                rcases hcr_only i hc with rfl | rfl <;> contradiction
              dsimp only [contrib]
              split_ifs <;> simp_all
            have hsub : ({iu, iv} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
            have heq : ∑ i : Fin d, contrib s(u, v) i =
                ∑ i ∈ ({iu, iv} : Finset (Fin d)), contrib s(u, v) i := by
              refine (Finset.sum_subset hsub fun i _ hi ↦ ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              exact hzero i hi.1 hi.2
            rw [heq, Finset.sum_pair hsame]
          have hiu_le : contrib s(u, v) iu ≤ 1 := by
            have hnc := hnot_cl iu
            dsimp only [contrib]
            split_ifs <;> simp_all
          have hiv_le : contrib s(u, v) iv ≤ 1 := by
            have hnc := hnot_cl iv
            dsimp only [contrib]
            split_ifs <;> simp_all
          omega
    have hcontrib_col : ∀ i : Fin d,
        (Vof i).card * ((Vof i).card - 1) ≤ ∑ e ∈ G.edgeFinset, contrib e i := by
      intro i
      rcases (hP.isTwinClass i).isClique_or_isIndepSet with hcl | hind
      · have hcl_eq : ∑ e ∈ G.edgeFinset, contrib e i = 2 * (cliqueEdges i).card := by
          have hsub : cliqueEdges i ⊆ G.edgeFinset := Finset.filter_subset _ _
          simp only [contrib, hcl, ↓reduceIte, Finset.sum_ite_mem]
          rw [Finset.inter_eq_right.mpr hsub, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hcl_eq, hclique_card i hcl]
      · by_cases hcl : G.IsClique (P i)
        · have hcl_eq : ∑ e ∈ G.edgeFinset, contrib e i = 2 * (cliqueEdges i).card := by
            have hsub : cliqueEdges i ⊆ G.edgeFinset := Finset.filter_subset _ _
            simp only [contrib, hcl, ↓reduceIte]
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const,
              smul_eq_mul, mul_comm]
          rw [hcl_eq, hclique_card i hcl]
        · have hcr_eq : ∑ e ∈ G.edgeFinset, contrib e i = (crossEdges i).card := by
            have hsub : crossEdges i ⊆ G.edgeFinset := Finset.filter_subset _ _
            simp only [contrib, hcl, ↓reduceIte]
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const,
              smul_eq_mul, mul_one]
          rw [hcr_eq]
          exact hcross_card i hind
    have hnat_total : ∑ i : Fin d, (Vof i).card * ((Vof i).card - 1) ≤ 2 * G.edgeFinset.card := by
      calc
        ∑ i : Fin d, (Vof i).card * ((Vof i).card - 1)
            ≤ ∑ i : Fin d, ∑ e ∈ G.edgeFinset, contrib e i :=
              Finset.sum_le_sum fun i _ ↦ hcontrib_col i
        _ = ∑ e ∈ G.edgeFinset, ∑ i : Fin d, contrib e i := Finset.sum_comm
        _ ≤ ∑ _e ∈ G.edgeFinset, 2 := Finset.sum_le_sum hcontrib_row
        _ = 2 * G.edgeFinset.card := by simp [mul_comm]
    have hreal_total :
        ∑ i : Fin d, ((Vof i).card : ℝ) * (((Vof i).card : ℝ) - 1) / 2 ≤
          (G.edgeFinset.card : ℝ) := by
      have hcast :
          ((∑ i : Fin d, (Vof i).card * ((Vof i).card - 1) : ℕ) : ℝ) ≤
            (2 * G.edgeFinset.card : ℝ) := by
        exact_mod_cast hnat_total
      have hsum_cast :
          ∑ i : Fin d, ((Vof i).card : ℝ) * (((Vof i).card : ℝ) - 1) =
            ((∑ i : Fin d, (Vof i).card * ((Vof i).card - 1) : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases hc : (Vof i).card with
        | zero => simp
        | succ m =>
          rw [Nat.cast_sub (by omega : 1 ≤ m + 1)]
          push_cast
          ring
      have hdiv : (∑ i : Fin d, ((Vof i).card : ℝ) * (((Vof i).card : ℝ) - 1)) / 2 ≤
          (G.edgeFinset.card : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        linarith
      simpa only [div_eq_mul_inv, Finset.sum_mul] using hdiv
    have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact Fin.pos_iff_nonempty.mp hd_pos
    have hj := jensen_half_mul_pred (Finset.univ : Finset (Fin d)) hne_univ
      (fun i : Fin d ↦ ((Vof i).card : ℝ))
    have hsumR : ∑ i : Fin d, ((Vof i).card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hsum_card
    rw [hsumR] at hj
    simp only [Finset.card_univ, Fintype.card_fin] at hj
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hn_geR : 2 * (d : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2d_le_n
    have halg : (Fintype.card V : ℝ) ^ 2 / (4 * (d : ℝ)) ≤
        (d : ℝ) * (((Fintype.card V : ℝ) / (d : ℝ)) *
          ((Fintype.card V : ℝ) / (d : ℝ) - 1) / 2) := by
      rw [div_le_iff₀ (by positivity)]
      have hmid : (Fintype.card V : ℝ) ^ 2 ≤
          (Fintype.card V : ℝ) * (2 * ((Fintype.card V : ℝ) - (d : ℝ))) := by
        nlinarith
      calc
        (Fintype.card V : ℝ) ^ 2 ≤
            (Fintype.card V : ℝ) * (2 * ((Fintype.card V : ℝ) - (d : ℝ))) := hmid
        _ = (d : ℝ) * (((Fintype.card V : ℝ) / (d : ℝ)) *
            ((Fintype.card V : ℝ) / (d : ℝ) - 1) / 2) * (4 * (d : ℝ)) := by
          field_simp
          ring
    exact halg.trans (hj.trans hreal_total)

end LowerBound

/-! ### 2. Upper Bound via Chained Clique–Singleton Construction -/

section UpperBound

private def ndUpperGraph (d k : ℕ) : SimpleGraph (Fin d × Fin k) where
  Adj a b :=
    (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
    (a.1.val + 1 = b.1.val ∧ 1 ≤ a.2.val ∧ b.2.val = 0) ∨
    (b.1.val + 1 = a.1.val ∧ 1 ≤ b.2.val ∧ a.2.val = 0)
  symm.symm _ _ h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  loopless.irrefl _ h := by
    rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega

private instance instDecidableRelNdUpperGraph (d k : ℕ) :
    DecidableRel (ndUpperGraph d k).Adj := fun a b ↦
  inferInstanceAs (Decidable ((a.1 = b.1 ∧ a.2 ≠ b.2) ∨
    (a.1.val + 1 = b.1.val ∧ 1 ≤ a.2.val ∧ b.2.val = 0) ∨
    (b.1.val + 1 = a.1.val ∧ 1 ≤ b.2.val ∧ a.2.val = 0)))

private lemma ndUpperGraph_hasNeighborhoodDiversity {d k : ℕ} (hk : 2 ≤ k) :
    (ndUpperGraph d k).HasNeighborhoodDiversity (2 * d) := by
  let G := ndUpperGraph d k
  let idxEquiv : Fin d × Bool ≃ Fin (2 * d) :=
    (Equiv.prodComm (Fin d) Bool).trans ((Equiv.boolProdEquivSum _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.refl _)).trans
        (by
          simpa [two_mul] using finSumFinEquiv (m := d) (n := d))))
  let P : Fin d × Bool → Set (Fin d × Fin k) := fun (i, b) ↦
    if b then {x | x.1 = i ∧ 1 ≤ x.2.val} else {(i, ⟨0, by omega⟩)}
  have hpart : G.IsTwinPartition P := by
    rw [isTwinPartition_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      dsimp only [P] at hx1 hx2
      cases b₁ <;> cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff] at hx1 hx2
        subst hx1
        exact hne (by simpa using (Prod.mk.inj hx2).1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff,
          Set.mem_ofPred_eq] at hx1 hx2
        subst hx1
        dsimp only at hx2
        exact absurd hx2.2 (by omega)
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
          Set.mem_singleton_iff] at hx1 hx2
        subst hx2
        dsimp only at hx1
        exact absurd hx1.2 (by omega)
      · simp only [↓reduceIte, Set.mem_ofPred_eq] at hx1 hx2
        exact hne (Prod.ext (hx1.1.symm.trans hx2.1) rfl)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx0 : x.2.val = 0
      · exact ⟨(x.1, false), by simp [P, Prod.ext_iff, Fin.ext_iff, hx0]⟩
      · exact ⟨(x.1, true), by simp [P]; omega⟩
    · rintro ⟨i, b⟩
      cases b
      · simp [P]
      · rw [isTwinClass_iff]
        intro u v hu hv huv
        simp only [P, ↓reduceIte, Set.mem_ofPred_eq] at hu hv
        refine ⟨huv, fun w hwu hwv ↦ ?_⟩
        by_cases hwi : w.1 = i
        · have hadj1 : G.Adj u w :=
            Or.inl ⟨hu.1.trans hwi.symm, fun h ↦ hwu (Prod.ext (hwi.trans hu.1.symm) h.symm)⟩
          have hadj2 : G.Adj v w :=
            Or.inl ⟨hv.1.trans hwi.symm, fun h ↦ hwv (Prod.ext (hwi.trans hv.1.symm) h.symm)⟩
          exact iff_of_true hadj1 hadj2
        · have ha_iff : ∀ x : Fin d × Fin k, x.1 = i → 1 ≤ x.2.val →
              (G.Adj x w ↔ i.val + 1 = w.1.val ∧ w.2.val = 0) := by
            intro x hx1 hx2
            constructor
            · rintro (⟨hxw, _⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩)
              · exact absurd (hx1.symm.trans hxw).symm hwi
              · exact ⟨hx1 ▸ h1, h2⟩
              · omega
            · rintro ⟨h1, h2⟩
              exact Or.inr (Or.inl ⟨hx1.symm ▸ h1, hx2, h2⟩)
          rw [ha_iff u hu.1 hu.2, ha_iff v hv.1 hv.2]
  exact hasNeighborhoodDiversity_iff.mpr ⟨P ∘ idxEquiv.symm, hpart.of_equiv idxEquiv.symm⟩

private lemma ndUpperGraph_hasHamiltonianPath {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    (ndUpperGraph d k).HasHamiltonianPath := by
  let G := ndUpperGraph d k
  let e : Fin (d * k) ≃ Fin d × Fin k := finProdFinEquiv.symm
  let l : List (Fin d × Fin k) := (List.finRange (d * k)).map e
  have hne : l ≠ [] := by
    intro h
    have : 0 < d * k := Nat.mul_pos hd (by omega)
    have hm := congrArg List.length h
    simp only [l, List.length_map, List.length_finRange, List.length_nil] at hm
    omega
  have hnd : l.Nodup := (List.nodup_finRange (d * k)).map e.injective
  have hchain : l.IsChain G.Adj := by
    rw [List.isChain_map, List.isChain_iff_getElem]
    intro idx hidx
    simp only [List.length_finRange] at hidx
    simp only [List.getElem_finRange]
    let a : Fin (d * k) := ⟨idx, by omega⟩
    let b : Fin (d * k) := ⟨idx + 1, hidx⟩
    change G.Adj (e a) (e b)
    have hmod_lt : a.val % k < k := Nat.mod_lt _ (by omega)
    have hea :
        e a = (⟨a.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (mul_comm d k))⟩,
          ⟨a.val % k, hmod_lt⟩) := rfl
    have heb :
        e b = (⟨b.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq b.isLt (mul_comm d k))⟩,
          ⟨b.val % k, Nat.mod_lt _ (by omega)⟩) := rfl
    by_cases hrem : a.val % k + 1 < k
    · have hdiv : b.val / k = a.val / k := by
        dsimp [a, b]
        have hdecomp := Nat.div_add_mod idx k
        exact Nat.div_eq_of_lt_le ((Nat.div_mul_le_self idx k).trans (Nat.le_succ _))
          (by nlinarith)
      have hmod_eq : b.val % k = a.val % k + 1 := by
        dsimp [a, b]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
        exact Nat.mod_eq_of_lt hrem
      refine Or.inl ⟨Fin.ext hdiv.symm, fun h ↦ ?_⟩
      have h2 := congrArg Fin.val h
      simp [hea, heb, hmod_eq] at h2
    · have hrem_eq : a.val % k = k - 1 := by omega
      have hdiv_b : b.val = a.val + 1 := rfl
      have hdiv_eq : a.val / k + 1 = b.val / k := by
        have hdecomp := Nat.div_add_mod idx k
        have hidx1 : idx + 1 = (idx / k + 1) * k := by
          nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        rw [show b.val = idx + 1 from rfl, hidx1, Nat.mul_div_left _ (by omega)]
      have hmod_b : b.val % k = 0 := by
        have hdecomp := Nat.div_add_mod idx k
        have hidx1 : idx + 1 = (idx / k + 1) * k := by
          nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        rw [show b.val = idx + 1 from rfl, hidx1, Nat.mul_mod_left]
      refine Or.inr (Or.inl ⟨hdiv_eq, ?_, hmod_b⟩)
      simp [hea, hrem_eq]
      omega
  let p := Walk.ofSupport l hne hchain
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact hnd
  refine ⟨l.head hne, l.getLast hne, p, hp_path.isHamiltonian_of_mem fun x ↦ ?_⟩
  rw [Walk.support_ofSupport]
  exact List.mem_map.mpr ⟨e.symm x, List.mem_finRange _, e.apply_symm_apply x⟩

private lemma ndUpperGraph_card_edgeFinset_le {d k : ℕ} (hk : 2 ≤ k) :
    (ndUpperGraph d k).edgeFinset.card ≤ d * k.choose 2 + (d - 1) * (k - 1) := by
  let G := ndUpperGraph d k
  let cliquePart : Fin d → Finset (Sym2 (Fin d × Fin k)) := fun i ↦
    ((⊤ : SimpleGraph (Fin k)).edgeFinset).map
      ⟨Sym2.map (fun j ↦ (i, j)), Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let bridgePart : Finset (Sym2 (Fin d × Fin k)) :=
    ((Finset.univ : Finset (Fin (d - 1))) ×ˢ
      ((Finset.univ : Finset (Fin k)).filter fun j ↦ 1 ≤ j.val)).image
      fun (i, j) ↦ s((⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩))
  have hsub : G.edgeFinset ⊆ (Finset.univ.biUnion cliquePart) ∪ bridgePart := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := (G.mem_edgeSet).mp ((mem_edgeFinset).mp he)
      rcases hadj with ⟨hab1, hab2⟩ | ⟨h1, ha2, hb2⟩ | ⟨h1, hb2, ha2⟩
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ _, ?_⟩)
        refine Finset.mem_map.mpr ⟨s(a.2, b.2),
          by rw [mem_edgeFinset, mem_edgeSet]; exact hab2, ?_⟩
        dsimp only [Function.Embedding.coeFn_mk]
        rw [Sym2.map_mk]
        exact congrArg₂ (fun x y ↦ s(x, y)) rfl (Prod.ext hab1 rfl)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(⟨a.1.val, by omega⟩, a.2), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩⟩, ?_⟩)
        have hEq1 : (⟨a.1.val, by omega⟩ : Fin d) = a.1 := Fin.ext rfl
        have hEq3 : (⟨a.1.val + 1, by omega⟩ : Fin d) = b.1 := Fin.ext h1
        have hEq4 : (⟨0, by omega⟩ : Fin k) = b.2 := Fin.ext hb2.symm
        simp [hEq1, hEq3, hEq4]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(⟨b.1.val, by omega⟩, b.2), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩⟩, ?_⟩)
        have hEq1 : (⟨b.1.val, by omega⟩ : Fin d) = b.1 := Fin.ext rfl
        have hEq3 : (⟨b.1.val + 1, by omega⟩ : Fin d) = a.1 := Fin.ext h1
        have hEq4 : (⟨0, by omega⟩ : Fin k) = a.2 := Fin.ext ha2.symm
        rw [Sym2.eq_swap]
        simp [hEq1, hEq3, hEq4]
  have hc_clique : ∀ i : Fin d, (cliquePart i).card = k.choose 2 := fun i ↦ by
    dsimp only [cliquePart]
    rw [Finset.card_map, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hc_union : (Finset.univ.biUnion cliquePart).card ≤ d * k.choose 2 := by
    calc
      (Finset.univ.biUnion cliquePart).card ≤ ∑ i : Fin d, (cliquePart i).card :=
        Finset.card_biUnion_le
      _ = ∑ _i : Fin d, k.choose 2 := Finset.sum_congr rfl fun i _ ↦ hc_clique i
      _ = d * k.choose 2 := by simp
  have hc_filter : ((Finset.univ : Finset (Fin k)).filter fun j ↦ 1 ≤ j.val).card ≤ k - 1 := by
    have hnot : (⟨0, by omega⟩ : Fin k) ∉
        ((Finset.univ : Finset (Fin k)).filter fun j ↦ 1 ≤ j.val) := by
      simp
    have hsubf : ((Finset.univ : Finset (Fin k)).filter fun j ↦ 1 ≤ j.val) ⊆
        Finset.univ.erase ⟨0, by omega⟩ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ hx), Finset.mem_univ _⟩
    exact (Finset.card_le_card hsubf).trans (by simp [Finset.card_erase_of_mem])
  have hc_bridge : bridgePart.card ≤ (d - 1) * (k - 1) := by
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hc_filter
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **Theorem 8** (`thm:upper_bound_nd`, `arXiv:2506.22269v1`, Section 3):
For every `d ≥ 1` and infinitely many `n`, there exists a traceable graph `G` on `n` vertices
with neighborhood diversity at most `2 * d` and at most `2 * n^2 / d` edges. -/
theorem upper_bound_nd (d : ℕ) (hd : 1 ≤ d) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ G.HasHamiltonianPath ∧ G.neighborhoodDiversity ≤ 2 * d ∧
        (G.edgeFinset.card : ℝ) ≤ 2 * (n : ℝ) ^ 2 / (d : ℝ) := by
  let k := max 2 N
  have hk2 : 2 ≤ k := le_max_left 2 N
  have hkN : N ≤ k := le_max_right 2 N
  let eEquiv : Fin d × Fin k ≃ Fin (d * k) := finProdFinEquiv
  let G₀ := ndUpperGraph d k
  let G : SimpleGraph (Fin (d * k)) := G₀.comap eEquiv.symm
  let instDecG : DecidableRel G.Adj := fun a b ↦
    inferInstanceAs (Decidable (G₀.Adj (eEquiv.symm a) (eEquiv.symm b)))
  let eIso : G₀ ≃g G :=
    { toFun := eEquiv
      invFun := eEquiv.symm
      left_inv := eEquiv.symm_apply_apply
      right_inv := eEquiv.apply_symm_apply
      map_rel_iff' := by simp [G] }
  have hn_ge : N ≤ d * k := hkN.trans (Nat.le_mul_of_pos_left k hd)
  have hham : G.HasHamiltonianPath :=
    eIso.hasHamiltonianPath_iff.mp (ndUpperGraph_hasHamiltonianPath hd hk2)
  have hnd_le : G.neighborhoodDiversity ≤ 2 * d := by
    rw [← eIso.neighborhoodDiversity_eq]
    exact (ndUpperGraph_hasNeighborhoodDiversity hk2).neighborhoodDiversity_le
  have hedge_eq : G.edgeFinset.card = G₀.edgeFinset.card := by
    let fSym : Sym2 (Fin d × Fin k) ≃ Sym2 (Fin (d * k)) :=
      { toFun := Sym2.map eEquiv
        invFun := Sym2.map eEquiv.symm
        left_inv := fun s ↦ by induction s using Sym2.ind with | _ x y => simp
        right_inv := fun s ↦ by induction s using Sym2.ind with | _ x y => simp }
    refine Finset.card_bij (fun s _ ↦ fSym.symm s) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ fSym.symm.injective h)
      (fun s hs ↦ ⟨fSym s, ?_, fSym.symm_apply_apply s⟩)
    · induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; simpa [fSym, G] using hs
    · induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; simpa [fSym, G] using hs
  have hedge_nat : G.edgeFinset.card ≤ d * k.choose 2 + (d - 1) * (k - 1) := by
    rw [hedge_eq]
    exact ndUpperGraph_card_edgeFinset_le hk2
  have hedge_R : (G.edgeFinset.card : ℝ) ≤ 2 * (d * k : ℝ) ^ 2 / (d : ℝ) := by
    have hchoose : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have h := Nat.choose_two_right k
      have hev : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
      have hcast : (k.choose 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
        rw [h, Nat.cast_div hev (by norm_num)]
        norm_num
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
      norm_num
    have hle1 : (G.edgeFinset.card : ℝ) ≤
        (d : ℝ) * (k.choose 2 : ℝ) + ((d : ℝ) - 1) * ((k : ℝ) - 1) := by
      have hcast :
          ((G.edgeFinset.card : ℕ) : ℝ) ≤
            ((d * k.choose 2 + (d - 1) * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hedge_nat
      simpa [Nat.cast_sub hd, Nat.cast_sub (by omega : 1 ≤ k)] using hcast
    rw [hchoose] at hle1
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hbound : (d : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) / 2) + ((d : ℝ) - 1) * ((k : ℝ) - 1) ≤
        2 * ((d : ℝ) * (k : ℝ)) ^ 2 / (d : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact hle1.trans hbound
  refine ⟨d * k, G, instDecG, hn_ge, hham, hnd_le, ?_⟩
  simpa [Nat.cast_mul] using hedge_R

end UpperBound

end Papers.arxiv_2506_22269
