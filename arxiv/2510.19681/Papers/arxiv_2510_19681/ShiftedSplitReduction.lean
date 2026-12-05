module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19681.ShiftedExtremal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clean Shifted Split-Graph Extremal Reduction

Clean shifted split-graph predicate `IsCleanShiftedSplit` and split-graph extremal reduction
lemmas showing the existence of extremal graphs in $\Phi(n, m, \ell, k)$ with $G[I \cup V_2]$
edgeless, formalized under standard Lean axioms (`arXiv:2510.19681`).

## Main declarations

* **Clean shifted split predicate**: `IsCleanShiftedSplit`, `isCleanShiftedSplit_def`,
  `IsCleanShiftedSplit.mem_extremalGraphFamily`, `IsCleanShiftedSplit.isOrderedConstrained`,
  `IsCleanShiftedSplit.isClique_prefix`, `IsCleanShiftedSplit.isIndepSet_suffix`,
  `IsCleanShiftedSplit.not_adj_of_ge`.
* **Split-graph extremal reduction**: `exists_cleanShiftedSplit`,
  `isIndepSet_pred_omegaThreshold_of_no_cross`, `exists_cleanShiftedSplit_of_split`.

## Source correspondence

Corresponds to Sections 4 and 5 (`Star_main_revision.tex`,
lines 805--835, 935--940, and 1110--1141): `\label{CLAIM:alpha-B_0-empty}`, and canonical
split-graph relabeling (`arXiv:2510.19681`).

## Formalization Notes

None in the split-graph reductions formalized in this module.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

/-! ### 1. Clean Shifted Split-Graph Predicate -/

/-- Clean shifted split-graph predicate on `Fin n`: `G` is a degree-ordered extremal graph in
`extremalGraphFamily n m l k` whose prefix `[0, omegaThreshold n l G)` is a clique and whose
complement `[omegaThreshold n l G, n)` (`= V_2 ∪ I`) is an independent set. -/
def IsCleanShiftedSplit (n m l k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G ∈ extremalGraphFamily n m l k ∧
    IsOrderedConstrained n m l k G ∧
    G.IsClique {x : Fin n | x.1 < omegaThreshold n l G} ∧
    G.IsIndepSet {x : Fin n | omegaThreshold n l G ≤ x.1}

/-- Definitional unfolding of `IsCleanShiftedSplit`. -/
theorem isCleanShiftedSplit_def (n m l k : ℕ) (G : SimpleGraph (Fin n)) :
    IsCleanShiftedSplit n m l k G ↔
      G ∈ extremalGraphFamily n m l k ∧
        IsOrderedConstrained n m l k G ∧
        G.IsClique {x : Fin n | x.1 < omegaThreshold n l G} ∧
        G.IsIndepSet {x : Fin n | omegaThreshold n l G ≤ x.1} := by rfl

/-- Projection from `IsCleanShiftedSplit` to `extremalGraphFamily`. -/
theorem IsCleanShiftedSplit.mem_extremalGraphFamily {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsCleanShiftedSplit n m l k G) : G ∈ extremalGraphFamily n m l k := h.1

/-- Projection from `IsCleanShiftedSplit` to `IsOrderedConstrained`. -/
theorem IsCleanShiftedSplit.isOrderedConstrained {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsCleanShiftedSplit n m l k G) : IsOrderedConstrained n m l k G := h.2.1

/-- Projection from `IsCleanShiftedSplit` to the clique property on
`[0, omegaThreshold n l G)`. -/
theorem IsCleanShiftedSplit.isClique_prefix {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsCleanShiftedSplit n m l k G) :
    G.IsClique {x : Fin n | x.1 < omegaThreshold n l G} := h.2.2.1

/-- Projection from `IsCleanShiftedSplit` to the independent-set property on
`[omegaThreshold n l G, n)`. -/
theorem IsCleanShiftedSplit.isIndepSet_suffix {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsCleanShiftedSplit n m l k G) :
    G.IsIndepSet {x : Fin n | omegaThreshold n l G ≤ x.1} := h.2.2.2

/-- In a `IsCleanShiftedSplit` graph, no two vertices in `[omegaThreshold n l G, n)` are
adjacent. -/
theorem IsCleanShiftedSplit.not_adj_of_ge {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsCleanShiftedSplit n m l k G) {x y : Fin n}
    (hx : omegaThreshold n l G ≤ x.1) (hy : omegaThreshold n l G ≤ y.1) : ¬ G.Adj x y := by
  by_cases hxy : x = y
  · subst hxy; exact G.loopless.irrefl x
  · exact h.isIndepSet_suffix hx hy hxy

/-! ### 2. Split-Graph Extremal Reduction -/

/-- Existence of a clean shifted split extremal graph: if `l ≤ n`,
`constrainedGraphFamily n m l k` is nonempty, and every degree-ordered extremal graph satisfies
`k ≤ omegaThreshold n l G`, then there exists `G ∈ extremalGraphFamily n m l k` satisfying
`IsCleanShiftedSplit n m l k G`. -/
theorem exists_cleanShiftedSplit {n m l k : ℕ} (hl : l ≤ n)
    (hne : (constrainedGraphFamily n m l k).Nonempty)
    (hω : ∀ G ∈ extremalGraphFamily n m l k, IsOrderedConstrained n m l k G →
      k ≤ omegaThreshold n l G) :
    ∃ G ∈ extremalGraphFamily n m l k, IsCleanShiftedSplit n m l k G := by
  classical
  let P : Finset (SimpleGraph (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p ↦
      p.1 ∈ extremalGraphFamily n m l k ∧
        p.1.IsIndepSet (p.2 : Set (Fin n)) ∧
        #p.2 = l ∧
        ∀ u ∈ p.2, k ≤ (p.1.neighborSet u).ncard
  have hPne : P.Nonempty := by
    obtain ⟨G₀, hG₀⟩ := extremalGraphFamily_nonempty hne
    obtain ⟨_, I₀, hI₀_ind, hI₀_card, hI₀_deg⟩ :=
      mem_constrainedGraphFamily_iff_degree.mp (mem_extremalGraphFamily_iff.mp hG₀).1
    refine ⟨(G₀, I₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG₀, hI₀_ind, hI₀_card, ?_⟩⟩
    intro u hu; rw [SimpleGraph.ncard_neighborSet]; exact hI₀_deg u hu
  obtain ⟨p₀, hp₀, hminP⟩ :=
    Finset.exists_min_image P (fun p ↦ ∑ u ∈ p.2, (p.1.neighborSet u).ncard) hPne
  rcases p₀ with ⟨G₀, I₀⟩
  obtain ⟨_, hG₀_ext, hI₀_ind, hI₀_card, hI₀_ncard⟩ := Finset.mem_filter.mp hp₀
  dsimp only at hG₀_ext hI₀_ind hI₀_card hI₀_ncard hminP
  have hI₀_deg : ∀ u ∈ I₀, k ≤ G₀.degree u := by
    intro u hu; rw [← SimpleGraph.ncard_neighborSet]; exact hI₀_ncard u hu
  obtain ⟨hG₀_c, hG₀_Z⟩ := mem_extremalGraphFamily_iff.mp hG₀_ext
  have hm₀ : #G₀.edgeFinset = m := (mem_constrainedGraphFamily_iff_degree.mp hG₀_c).1
  obtain ⟨σ, hOrd, _, hsum_eq⟩ := exists_orderedConstrained_iso hl hm₀ hI₀_ind hI₀_card hI₀_deg
  set G := G₀.comap σ
  have hG_ext : G ∈ extremalGraphFamily n m l k :=
    mem_extremalGraphFamily_iff.mpr
      ⟨hOrd.mem_constrainedGraphFamily hl, (firstZagrebIndex_comap_equiv G₀ σ).trans hG₀_Z⟩
  refine ⟨G, hG_ext, hG_ext, hOrd, isClique_lt_omegaThreshold n l G, ?_⟩
  set ω := omegaThreshold n l G
  have hkω : k ≤ ω := hω G hG_ext hOrd
  have hω_le : ω ≤ n - l := omegaThreshold_le n l G
  have hV₂_ind := isIndepSet_Ico_omegaThreshold hl hG_ext hOrd
  obtain ⟨hmG, hI_ind, hI_min, _, hdegI⟩ := isOrderedConstrained_iff_degree.mp hOrd
  have hno_cross : ∀ u v : Fin n, n - l ≤ u.1 → ω ≤ v.1 → v.1 < n - l → ¬ G.Adj u v := by
    intro u v hu hωv hv_lt huv
    let u₀ : Fin n := ⟨n - l, by omega⟩
    have hu₀_val : u₀.1 = n - l := rfl
    have hu₀ : n - l ≤ u₀.1 := le_rfl
    have hvu : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hv_deg : v.1 < G.degree u := by
      rw [(neighborFinset_of_orderedExtremal hl hG_ext hOrd hu).1] at hvu
      exact (Finset.mem_filter.mp hvu).2
    have hdu_le : G.degree u ≤ G.degree u₀ := hdegI u₀ u hu₀ hu
    obtain ⟨hnb_u₀, hdu₀_le⟩ := neighborFinset_of_orderedExtremal hl hG_ext hOrd hu₀
    have hω_lt_du₀ : ω < G.degree u₀ := by omega
    obtain ⟨j₁, hj₁_lt, hj₁_not⟩ :=
      exists_lt_omegaThreshold_not_adj hl hG_ext hOrd (by omega : ω < n - l)
    change j₁.1 < ω at hj₁_lt
    have hω_le_dj₁ : ω ≤ G.degree j₁ := by
      let T := Finset.univ.filter fun x : Fin n ↦ x.1 < ω
      let C := T.erase j₁
      have hj₁_memT : j₁ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_lt⟩
      have hu₀_not : u₀ ∉ C := by
        simp only [C, T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hu₀_val]
        omega
      have hsub : insert u₀ C ⊆ G.neighborFinset j₁ := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.mp hx with rfl | hxC
        · have hj₁_mem : j₁ ∈ G.neighborFinset u₀ := by
            rw [hnb_u₀]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_lt.trans hω_lt_du₀⟩
          exact ((G.mem_neighborFinset u₀ j₁).mp hj₁_mem).symm
        · obtain ⟨hne, hx_lt⟩ := Finset.mem_erase.mp hxC
          exact isClique_lt_omegaThreshold n l G hj₁_lt (Finset.mem_filter.mp hx_lt).2 hne.symm
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu₀_not, Finset.card_erase_of_mem hj₁_memT,
        card_fin_lt (hω_le.trans (Nat.sub_le n l)),
        G.card_neighborFinset_eq_degree] at hcard
      omega
    let S : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ ω ≤ w.1 ∧ w.1 < G.degree u₀
    have hScard : #S = G.degree u₀ - ω :=
      card_fin_Ico hω_lt_du₀.le (hdu₀_le.trans (Nat.sub_le n l))
    let Gstar : SimpleGraph (Fin n) :=
      { Adj := fun a b ↦
          (G.Adj a b ∧ ¬ ((a = u₀ ∧ b ∈ S) ∨ (b = u₀ ∧ a ∈ S))) ∨
            ((a = j₁ ∧ b ∈ S) ∨ (b = j₁ ∧ a ∈ S))
        symm := ⟨fun a b h ↦ by
          rcases h with ⟨hab, hnot⟩ | (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
          · exact Or.inl ⟨hab.symm, fun h' ↦ hnot h'.symm⟩
          · exact Or.inr (Or.inr ⟨rfl, hb⟩)
          · exact Or.inr (Or.inl ⟨rfl, ha⟩)⟩
        loopless := ⟨fun a h ↦ by
          rcases h with ⟨haa, _⟩ | (⟨rfl, ha⟩ | ⟨rfl, ha⟩)
          · exact G.loopless.irrefl a haa
          · have := (Finset.mem_filter.mp ha).2; omega
          · have := (Finset.mem_filter.mp ha).2; omega⟩ }
    have hu₀_not_S : u₀ ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hu₀_val]; omega
    have hj₁_not_S : j₁ ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hu₀_ne_j₁ : u₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; omega
    have hdeg_u₀ : Gstar.degree u₀ = ω := by
      rw [← Gstar.card_neighborFinset_eq_degree]
      have hnb : Gstar.neighborFinset u₀ = Finset.univ.filter fun w : Fin n ↦ w.1 < ω := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        have hwu₀ : G.Adj u₀ w ↔ w.1 < G.degree u₀ := by
          rw [← G.mem_neighborFinset, hnb_u₀]; simp
        refine ⟨fun h ↦ ?_, fun hw ↦ ?_⟩
        · rcases h with ⟨hGw, hnot⟩ | (⟨heq, _⟩ | ⟨_, hmem⟩)
          · have hwlt := hwu₀.mp hGw
            by_contra hge
            exact hnot (Or.inl ⟨rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hwlt⟩⟩)
          · exact absurd heq hu₀_ne_j₁
          · exact absurd hmem hu₀_not_S
        · refine Or.inl ⟨hwu₀.mpr (hw.trans hω_lt_du₀), ?_⟩
          rintro (⟨_, hwS⟩ | ⟨rfl, hwS⟩)
          · have := (Finset.mem_filter.mp hwS).2; omega
          · exact hu₀_not_S hwS
      rw [hnb, card_fin_lt (hω_le.trans (Nat.sub_le n l))]
    have hdeg_j₁ : Gstar.degree j₁ = G.degree j₁ + #S := by
      rw [← Gstar.card_neighborFinset_eq_degree]
      have hdisj : Disjoint (G.neighborFinset j₁) S := by
        rw [Finset.disjoint_left]
        intro w hwG hwS
        have hw := (Finset.mem_filter.mp hwS).2
        exact hj₁_not w hw.1 (hw.2.trans_le hdu₀_le) ((G.mem_neighborFinset j₁ w).mp hwG)
      have hnb : Gstar.neighborFinset j₁ = G.neighborFinset j₁ ∪ S := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with ⟨hGw, _⟩ | (⟨_, hwS⟩ | ⟨rfl, hwS⟩)
          · exact Or.inl hGw
          · exact Or.inr hwS
          · exact absurd hwS hj₁_not_S
        · rcases h with hwG | hwS
          · refine Or.inl ⟨hwG, ?_⟩
            rintro (⟨heq, _⟩ | ⟨rfl, hw'⟩)
            · exact hu₀_ne_j₁.symm heq
            · exact hj₁_not_S hw'
          · exact Or.inr (Or.inl ⟨rfl, hwS⟩)
      rw [hnb, Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree]
    have hdeg_other : ∀ x : Fin n, x ≠ u₀ → x ≠ j₁ → Gstar.degree x = G.degree x := by
      intro x hxu₀ hxj₁
      by_cases hxS : x ∈ S
      · have hGx_u₀ : u₀ ∈ G.neighborFinset x := by
          rw [SimpleGraph.mem_neighborFinset, G.adj_comm, ← G.mem_neighborFinset, hnb_u₀]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxS).2.2⟩
        have hGx_j₁ : j₁ ∉ G.neighborFinset x := by
          rw [SimpleGraph.mem_neighborFinset, G.adj_comm]
          have hx' := (Finset.mem_filter.mp hxS).2
          exact hj₁_not x hx'.1 (hx'.2.trans_le hdu₀_le)
        have hnb : Gstar.neighborFinset x = insert j₁ ((G.neighborFinset x).erase u₀) := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases h with ⟨hGy, hnot⟩ | (⟨heq, _⟩ | ⟨rfl, _⟩)
            · exact Or.inr ⟨fun hy ↦ hnot (Or.inr ⟨hy, hxS⟩), hGy⟩
            · exact absurd heq hxj₁
            · exact Or.inl rfl
          · rcases h with rfl | ⟨hyu₀, hGy⟩
            · exact Or.inr (Or.inr ⟨rfl, hxS⟩)
            · refine Or.inl ⟨hGy, ?_⟩
              rintro (⟨heq, _⟩ | ⟨hy, _⟩)
              · exact hxu₀ heq
              · exact hyu₀ hy
        rw [← Gstar.card_neighborFinset_eq_degree, hnb,
          Finset.card_insert_of_notMem (fun hm ↦ hGx_j₁ (Finset.mem_of_mem_erase hm)),
          Finset.card_erase_of_mem hGx_u₀, G.card_neighborFinset_eq_degree]
        have : 1 ≤ G.degree x := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.one_le_card.mpr ⟨u₀, hGx_u₀⟩
        omega
      · rw [← Gstar.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        congr 1; ext y
        simp only [SimpleGraph.mem_neighborFinset]
        refine ⟨fun h ↦ ?_, fun hGy ↦ Or.inl ⟨hGy, ?_⟩⟩
        · rcases h with ⟨hGy, _⟩ | (⟨heq, _⟩ | ⟨_, hmem⟩)
          · exact hGy
          · exact absurd heq hxj₁
          · exact absurd hmem hxS
        · rintro (⟨heq, _⟩ | ⟨_, hmem⟩)
          · exact hxu₀ heq
          · exact hxS hmem
    let U : Finset (Fin n) := {u₀, j₁}
    have hsum_deg_compl : ∀ f : Fin n → ℕ,
        ∑ x : Fin n, f x = f u₀ + f j₁ + ∑ x ∈ Finset.univ \ U, f x := by
      intro f
      rw [← Finset.sum_sdiff (Finset.subset_univ U), Finset.sum_pair hu₀_ne_j₁, add_comm]
    have hcompl_eq : ∑ x ∈ Finset.univ \ U, (Gstar.neighborSet x).ncard =
        ∑ x ∈ Finset.univ \ U, (G.neighborSet x).ncard :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hxU := (Finset.mem_sdiff.mp hx).2
        simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hxU
        rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet]
        exact hdeg_other x hxU.1 hxU.2
    have hm_star : #Gstar.edgeFinset = m := by
      have h1 : ∑ x : Fin n, (Gstar.neighborSet x).ncard = 2 * #Gstar.edgeFinset := by
        simp_rw [SimpleGraph.ncard_neighborSet]
        exact Gstar.sum_degrees_eq_twice_card_edges
      have h2 : ∑ x : Fin n, (G.neighborSet x).ncard = 2 * m := by
        simp_rw [SimpleGraph.ncard_neighborSet]
        exact G.sum_degrees_eq_twice_card_edges.trans (congrArg (2 * ·) hmG)
      rw [hsum_deg_compl (fun x ↦ (Gstar.neighborSet x).ncard), hcompl_eq,
        SimpleGraph.ncard_neighborSet, hdeg_u₀,
        SimpleGraph.ncard_neighborSet, hdeg_j₁, hScard] at h1
      rw [hsum_deg_compl (fun x ↦ (G.neighborSet x).ncard),
        SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet] at h2
      omega
    let I := Finset.univ.filter fun w : Fin n ↦ n - l ≤ w.1
    have hI_card : #I = l := by
      rw [card_fin_ge (Nat.sub_le n l)]; omega
    have hI_ind_star : Gstar.IsIndepSet (I : Set (Fin n)) := by
      intro a ha b hb hab hAdj
      have ha' : n - l ≤ a.1 := (Finset.mem_filter.mp ha).2
      have hb' : n - l ≤ b.1 := (Finset.mem_filter.mp hb).2
      rcases hAdj with ⟨hGa, _⟩ | (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hI_ind ha hb hab hGa
      · omega
      · omega
    have hI_ncard_star : ∀ w ∈ I, k ≤ (Gstar.neighborSet w).ncard := by
      intro w hw
      rw [SimpleGraph.ncard_neighborSet]
      by_cases hwu₀ : w = u₀
      · subst hwu₀; exact hdeg_u₀ ▸ hkω
      · have hw' : n - l ≤ w.1 := (Finset.mem_filter.mp hw).2
        have hwj₁ : w ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; omega
        rw [hdeg_other w hwu₀ hwj₁]
        exact hI_min w hw
    have hGstar_c : Gstar ∈ constrainedGraphFamily n m l k := by
      refine mem_constrainedGraphFamily_iff_degree.mpr
        ⟨hm_star, I, hI_ind_star, hI_card, fun w hw ↦ ?_⟩
      rw [← SimpleGraph.ncard_neighborSet]; exact hI_ncard_star w hw
    have hZ_ge : G.firstZagrebIndex ≤ Gstar.firstZagrebIndex := by
      rw [G.firstZagrebIndex_eq_sum_degree_sq, Gstar.firstZagrebIndex_eq_sum_degree_sq]
      simp_rw [← SimpleGraph.ncard_neighborSet]
      have hsplit : ∀ f : Fin n → ℝ,
          ∑ x : Fin n, f x = f u₀ + f j₁ + ∑ x ∈ Finset.univ \ U, f x := by
        intro f
        rw [← Finset.sum_sdiff (Finset.subset_univ U), Finset.sum_pair hu₀_ne_j₁, add_comm]
      rw [hsplit (fun x ↦ ((G.neighborSet x).ncard : ℝ) ^ 2),
        hsplit (fun x ↦ ((Gstar.neighborSet x).ncard : ℝ) ^ 2)]
      have hcomplR : ∑ x ∈ Finset.univ \ U, ((Gstar.neighborSet x).ncard : ℝ) ^ 2 =
          ∑ x ∈ Finset.univ \ U, ((G.neighborSet x).ncard : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hxU := (Finset.mem_sdiff.mp hx).2
          simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hxU
          rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet,
            hdeg_other x hxU.1 hxU.2]
      have hnc_u₀ : (Gstar.neighborSet u₀).ncard = ω := by
        rw [SimpleGraph.ncard_neighborSet]; exact hdeg_u₀
      have hnc_j₁ : (Gstar.neighborSet j₁).ncard = G.degree j₁ + #S := by
        rw [SimpleGraph.ncard_neighborSet]; exact hdeg_j₁
      rw [hcomplR, hnc_u₀, hnc_j₁, hScard,
        SimpleGraph.ncard_neighborSet G u₀, SimpleGraph.ncard_neighborSet G j₁]
      set s : ℕ := G.degree u₀ - ω
      have hs_pos : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hdu₀_eq : (G.degree u₀ : ℝ) = (ω : ℝ) + (s : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hω_lt_du₀.le).symm
      have hdj₁_ge : (ω : ℝ) ≤ G.degree j₁ := mod_cast hω_le_dj₁
      push_cast
      rw [hdu₀_eq]
      nlinarith
    have hGstar_ext : Gstar ∈ extremalGraphFamily n m l k :=
      mem_extremalGraphFamily_of_le hG_ext hGstar_c hZ_ge
    have hP_star : (Gstar, I) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGstar_ext, hI_ind_star, hI_card, hI_ncard_star⟩
    have hmin_le : ∑ u ∈ I₀, (G₀.neighborSet u).ncard ≤ ∑ u ∈ I, (Gstar.neighborSet u).ncard :=
      hminP (Gstar, I) hP_star
    have hu₀_mem_I : u₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩
    have hsum_I_star : ∑ w ∈ I, (Gstar.neighborSet w).ncard <
        ∑ w ∈ I, (G.neighborSet w).ncard := by
      rw [← Finset.add_sum_erase I _ hu₀_mem_I, ← Finset.add_sum_erase I _ hu₀_mem_I]
      have herase : ∑ w ∈ I.erase u₀, (Gstar.neighborSet w).ncard =
          ∑ w ∈ I.erase u₀, (G.neighborSet w).ncard :=
        Finset.sum_congr rfl fun w hw ↦ by
          obtain ⟨hwu₀, hwI⟩ := Finset.mem_erase.mp hw
          have hw' : n - l ≤ w.1 := (Finset.mem_filter.mp hwI).2
          rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet]
          exact hdeg_other w hwu₀ (fun h ↦ by have := congrArg Fin.val h; omega)
      rw [herase, SimpleGraph.ncard_neighborSet, hdeg_u₀, SimpleGraph.ncard_neighborSet]
      omega
    have hsum_eq' : ∑ w ∈ I, (G.neighborSet w).ncard = ∑ u ∈ I₀, (G₀.neighborSet u).ncard :=
      hsum_eq
    omega
  intro x hx y hy hxy hAdj
  by_cases hxI : x.1 < n - l
  · by_cases hyI : y.1 < n - l
    · exact hV₂_ind ⟨hx, hxI⟩ ⟨hy, hyI⟩ hxy hAdj
    · exact hno_cross y x (by omega) hx hxI hAdj.symm
  · by_cases hyI : y.1 < n - l
    · exact hno_cross x y (by omega) hy hyI hAdj
    · exact hI_ind (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hxy hAdj

/-- In a `IsCleanShiftedSplit` graph (`l ≤ n`, `1 ≤ omegaThreshold n l G`), if no vertex in
`I = [n - l, n)` is adjacent to the last clique vertex `⟨omegaThreshold n l G - 1, _⟩`, then
`{x : Fin n | omegaThreshold n l G - 1 ≤ x.1}` is an independent set in `G`. -/
theorem isIndepSet_pred_omegaThreshold_of_no_cross {n m l k : ℕ} (hl : l ≤ n)
    {G : SimpleGraph (Fin n)} (hG : IsCleanShiftedSplit n m l k G)
    (hω_pos : 1 ≤ omegaThreshold n l G)
    (hno_I : ∀ u : Fin n, n - l ≤ u.1 →
      ¬ G.Adj u ⟨omegaThreshold n l G - 1, by
        have := omegaThreshold_le n l G; omega⟩) :
    G.IsIndepSet {x : Fin n | omegaThreshold n l G - 1 ≤ x.1} := by
  set ω := omegaThreshold n l G
  have hω_le : ω ≤ n - l := omegaThreshold_le n l G
  let vlast : Fin n := ⟨ω - 1, by omega⟩
  have hvlast_val : vlast.1 = ω - 1 := rfl
  have hno_V₂ : ∀ x : Fin n, ω ≤ x.1 → x.1 < n - l → ¬ G.Adj vlast x := by
    intro x hx_ge hx_lt hAdj
    have hω1 : ω + 1 ≤ n - l := by omega
    have hclq : G.IsClique {a : Fin n | a.1 < ω + 1} := by
      intro a ha b hb hab
      have ha' : a.1 < ω + 1 := ha
      have hb' : b.1 < ω + 1 := hb
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hab_lt | hab_gt
      · by_cases hbω : b.1 < ω
        · exact hG.isClique_prefix (hab_lt.trans hbω) hbω hab
        · exact orderedExtremal_adj_internal hl hG.mem_extremalGraphFamily
            hG.isOrderedConstrained (by rw [hvlast_val]; omega) hx_lt
            (by rw [hvlast_val]; omega) (by omega) hab hAdj
      · by_cases haω : a.1 < ω
        · exact hG.isClique_prefix haω (hab_gt.trans haω) hab
        · exact (orderedExtremal_adj_internal hl hG.mem_extremalGraphFamily
            hG.isOrderedConstrained (by rw [hvlast_val]; omega) hx_lt
            (by rw [hvlast_val]; omega) (by omega) hab.symm hAdj).symm
    have hle : ω + 1 ≤ ω := le_omegaThreshold_of_isClique hω1 hclq
    omega
  intro x hx y hy hxy hAdj
  change ω - 1 ≤ x.1 at hx
  change ω - 1 ≤ y.1 at hy
  by_cases hxω : ω ≤ x.1
  · by_cases hyω : ω ≤ y.1
    · exact hG.isIndepSet_suffix hxω hyω hxy hAdj
    · have hy_eq : y = vlast := Fin.ext (by rw [hvlast_val]; omega)
      subst hy_eq
      by_cases hxI : x.1 < n - l
      · exact hno_V₂ x hxω hxI hAdj.symm
      · exact hno_I x (by omega) hAdj
  · have hx_eq : x = vlast := Fin.ext (by rw [hvlast_val]; omega)
    subst hx_eq
    have hyω : ω ≤ y.1 := by
      have := Fin.val_ne_of_ne hxy
      rw [hvlast_val] at this
      omega
    by_cases hyI : y.1 < n - l
    · exact hno_V₂ y hyω hyI hAdj
    · exact hno_I y (by omega) hAdj.symm

/-- Canonical degree-relabeling of any extremal split graph at threshold `c ≤ n - l`: produces
`G' ∈ extremalGraphFamily n m l k` satisfying `IsCleanShiftedSplit n m l k G'` with exact
`omegaThreshold` formula and preserved minimum clique-vertex degree. -/
theorem exists_cleanShiftedSplit_of_split {n m l k c : ℕ} (hl : l ≤ n) (hc : c ≤ n - l)
    {G₀ : SimpleGraph (Fin n)} [DecidableRel G₀.Adj]
    (hG₀ : G₀ ∈ extremalGraphFamily n m l k)
    (hclq : G₀.IsClique {x : Fin n | x.1 < c})
    (hind : G₀.IsIndepSet {x : Fin n | c ≤ x.1})
    {I₀ : Finset (Fin n)} (hI₀_sub : ∀ u ∈ I₀, c ≤ u.1) (hI₀_card : #I₀ = l)
    (hI₀_deg : ∀ u ∈ I₀, k ≤ G₀.degree u) :
    let W₀ := (Finset.univ.filter fun x : Fin n ↦ c ≤ x.1) \ I₀
    ∃ G' ∈ extremalGraphFamily n m l k,
      IsCleanShiftedSplit n m l k G' ∧
      omegaThreshold n l G' = (if ∃ w ∈ W₀, G₀.degree w = c then c + 1 else c) ∧
      (∀ hc1 : 1 ≤ c, (∀ w ∈ W₀, G₀.degree w < c) →
        (∃ v : Fin n, v.1 < c ∧ G₀.degree v = c - 1) →
        ∀ u : Fin n, n - l ≤ u.1 → ¬ G'.Adj u ⟨c - 1, by omega⟩) := by
  classical
  intro W₀
  let C₀ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 < c
  let S₀ : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ c ≤ x.1
  have hC₀_card : #C₀ = c := card_fin_lt (hc.trans (Nat.sub_le n l))
  have hS₀_card : #S₀ = n - c := card_fin_ge (hc.trans (Nat.sub_le n l))
  have hI₀_S₀ : I₀ ⊆ S₀ := fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀_sub u hu⟩
  have hW₀_card : #W₀ = n - l - c := by
    rw [Finset.card_sdiff_of_subset hI₀_S₀, hS₀_card, hI₀_card]; omega
  have hdeg_W₀_le_c : ∀ w ∈ W₀, G₀.degree w ≤ c := by
    intro w hw
    have hw_ge : c ≤ w.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    have hsub : G₀.neighborFinset w ⊆ C₀ := by
      intro y hy
      have hAdj := (G₀.mem_neighborFinset w y).mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hy_ge
        exact hind hw_ge (show c ≤ y.1 by omega) hAdj.ne hAdj⟩
    rw [← G₀.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans_eq hC₀_card
  have hdeg_W₀_eq_c_iff : ∀ w ∈ W₀, G₀.degree w = c ↔ ∀ v ∈ C₀, G₀.Adj w v := by
    intro w hw
    have hw_ge : c ≤ w.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    have hsub : G₀.neighborFinset w ⊆ C₀ := by
      intro y hy
      have hAdj := (G₀.mem_neighborFinset w y).mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hy_ge
        exact hind hw_ge (show c ≤ y.1 by omega) hAdj.ne hAdj⟩
    constructor
    · intro hdeg v hv
      have heq : G₀.neighborFinset w = C₀ :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [hC₀_card, G₀.card_neighborFinset_eq_degree, hdeg])
      exact (G₀.mem_neighborFinset w v).mp (heq ▸ hv)
    · intro hall
      have heq : G₀.neighborFinset w = C₀ :=
        Finset.Subset.antisymm hsub fun v hv ↦ (G₀.mem_neighborFinset w v).mpr (hall v hv)
      rw [← G₀.card_neighborFinset_eq_degree, heq, hC₀_card]
  have hdeg_C₀_ge : ∀ v ∈ C₀, c - 1 ≤ G₀.degree v := by
    intro v hv
    have hv_lt : v.1 < c := (Finset.mem_filter.mp hv).2
    have hsub : C₀.erase v ⊆ G₀.neighborFinset v := by
      intro y hy
      obtain ⟨hne, hyC⟩ := Finset.mem_erase.mp hy
      exact (G₀.mem_neighborFinset v y).mpr (hclq hv_lt (Finset.mem_filter.mp hyC).2 hne.symm)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv, hC₀_card, G₀.card_neighborFinset_eq_degree] at hcard
    exact hcard
  have hdeg_W₀_le_C₀ : ∀ v ∈ C₀, ∀ w ∈ W₀, G₀.degree w ≤ G₀.degree v := by
    intro v hv w hw
    have hle := hdeg_W₀_le_c w hw
    rcases eq_or_lt_of_le hle with hwc | hw_lt
    · have hwv : G₀.Adj w v := (hdeg_W₀_eq_c_iff w hw).mp hwc v hv
      have hw_not_C : w ∉ C₀.erase v := by
        have hw_ge := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
        simp only [C₀, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hsub : insert w (C₀.erase v) ⊆ G₀.neighborFinset v := by
        intro y hy
        rcases Finset.mem_insert.mp hy with hyw | hyC
        · rw [hyw]; exact (G₀.mem_neighborFinset v w).mpr hwv.symm
        · obtain ⟨hne, hyC'⟩ := Finset.mem_erase.mp hyC
          exact (G₀.mem_neighborFinset v y).mpr
            (hclq (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hyC').2 hne.symm)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hw_not_C, Finset.card_erase_of_mem hv, hC₀_card,
        G₀.card_neighborFinset_eq_degree] at hcard
      have hc_pos : 1 ≤ c := by have := (Finset.mem_filter.mp hv).2; omega
      omega
    · have hge := hdeg_C₀_ge v hv
      omega
  let eC := sortFinsetDesc C₀ hC₀_card (fun v ↦ G₀.degree v)
  let eW := sortFinsetDesc W₀ hW₀_card (fun w ↦ G₀.degree w)
  let eI := sortFinsetDesc I₀ hI₀_card (fun u ↦ G₀.degree u)
  let σFun : Fin n → Fin n := fun x ↦
    if hx1 : x.1 < c then (eC ⟨x.1, hx1⟩).1
    else if hx2 : x.1 < n - l then (eW ⟨x.1 - c, by omega⟩).1
    else (eI ⟨x.1 - (n - l), by omega⟩).1
  have hσ_inj : Function.Injective σFun := by
    intro x y hxy
    dsimp only [σFun] at hxy
    by_cases hx1 : x.1 < c
    · by_cases hy1 : y.1 < c
      · simp only [hx1, hy1, ↓reduceDIte] at hxy
        exact Fin.ext (Fin.mk.inj (eC.injective (Subtype.ext hxy)))
      · by_cases hy2 : y.1 < n - l
        · simp only [hx1, hy1, hy2, ↓reduceDIte] at hxy
          have h1 := (Finset.mem_filter.mp (eC ⟨x.1, hx1⟩).2).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
            (eW ⟨y.1 - c, by omega⟩).2).1).2
          rw [hxy] at h1; omega
        · simp only [hx1, hy1, hy2, ↓reduceDIte] at hxy
          have h1 := (Finset.mem_filter.mp (eC ⟨x.1, hx1⟩).2).2
          have h2 := hI₀_sub _ (eI ⟨y.1 - (n - l), by omega⟩).2
          rw [hxy] at h1; omega
    · by_cases hx2 : x.1 < n - l
      · by_cases hy1 : y.1 < c
        · simp only [hx1, hx2, hy1, ↓reduceDIte] at hxy
          have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp
            (eW ⟨x.1 - c, by omega⟩).2).1).2
          have h2 := (Finset.mem_filter.mp (eC ⟨y.1, hy1⟩).2).2
          rw [hxy] at h1; omega
        · by_cases hy2 : y.1 < n - l
          · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
            have heq := Fin.mk.inj (eW.injective (Subtype.ext hxy))
            ext; omega
          · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
            have h1 := (Finset.mem_sdiff.mp (eW ⟨x.1 - c, by omega⟩).2).2
            have h2 := (eI ⟨y.1 - (n - l), by omega⟩).2
            rw [hxy] at h1; exact False.elim (h1 h2)
      · by_cases hy1 : y.1 < c
        · simp only [hx1, hx2, hy1, ↓reduceDIte] at hxy
          have h1 := hI₀_sub _ (eI ⟨x.1 - (n - l), by omega⟩).2
          have h2 := (Finset.mem_filter.mp (eC ⟨y.1, hy1⟩).2).2
          rw [hxy] at h1; omega
        · by_cases hy2 : y.1 < n - l
          · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
            have h1 := (eI ⟨x.1 - (n - l), by omega⟩).2
            have h2 := (Finset.mem_sdiff.mp (eW ⟨y.1 - c, by omega⟩).2).2
            rw [hxy] at h1; exact False.elim (h2 h1)
          · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
            have heq := Fin.mk.inj (eI.injective (Subtype.ext hxy))
            ext; omega
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, rfl⟩)
  have hσ_C : ∀ (x : Fin n) (hx : x.1 < c), σ x = (eC ⟨x.1, hx⟩).1 := fun x hx ↦ by
    change σFun x = _; dsimp only [σFun]; simp [hx]
  have hσ_W : ∀ (x : Fin n) (hx1 : ¬ x.1 < c) (hx2 : x.1 < n - l),
      σ x = (eW ⟨x.1 - c, by omega⟩).1 := fun x hx1 hx2 ↦ by
    change σFun x = _; dsimp only [σFun]; simp [hx1, hx2]
  have hσ_I : ∀ (x : Fin n) (hx2 : ¬ x.1 < n - l),
      σ x = (eI ⟨x.1 - (n - l), by omega⟩).1 := fun x hx2 ↦ by
    have hx1 : ¬ x.1 < c := by omega
    change σFun x = _; dsimp only [σFun]; simp [hx1, hx2]
  have hσ_ge_c : ∀ x : Fin n, c ≤ x.1 → c ≤ (σ x).1 := by
    intro x hx
    by_cases hx2 : x.1 < n - l
    · rw [hσ_W x (by omega) hx2]
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (eW ⟨x.1 - c, by omega⟩).2).1).2
    · rw [hσ_I x hx2]
      exact hI₀_sub _ (eI ⟨x.1 - (n - l), by omega⟩).2
  set G' := G₀.comap σ
  obtain ⟨hG₀_c, hG₀_Z⟩ := mem_extremalGraphFamily_iff.mp hG₀
  have hm₀ : #G₀.edgeFinset = m := (mem_constrainedGraphFamily_iff_degree.mp hG₀_c).1
  have hG'_ind_c : G'.IsIndepSet {x : Fin n | c ≤ x.1} := by
    intro a ha b hb hab hAdj
    exact hind (hσ_ge_c a ha) (hσ_ge_c b hb) (σ.injective.ne hab) hAdj
  have hG'_clq_c : G'.IsClique {x : Fin n | x.1 < c} := by
    intro a ha b hb hab
    have ha' : a.1 < c := ha
    have hb' : b.1 < c := hb
    rw [SimpleGraph.comap_adj, hσ_C a ha', hσ_C b hb']
    exact hclq (Finset.mem_filter.mp (eC ⟨a.1, ha'⟩).2).2
      (Finset.mem_filter.mp (eC ⟨b.1, hb'⟩).2).2
      (by intro h; exact hab (σ.injective (by rw [hσ_C a ha', hσ_C b hb', h])))
  have hOrd : IsOrderedConstrained n m l k G' := by
    rw [isOrderedConstrained_iff_degree]
    refine ⟨(card_edgeFinset_comap_equiv G₀ σ).trans hm₀, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab hAdj
      have ha' : n - l ≤ a.1 := (Finset.mem_filter.mp ha).2
      have hb' : n - l ≤ b.1 := (Finset.mem_filter.mp hb).2
      exact hG'_ind_c (show c ≤ a.1 by omega) (show c ≤ b.1 by omega) hab hAdj
    · intro u hu
      have hu' : ¬ u.1 < n - l := by have := (Finset.mem_filter.mp hu).2; omega
      rw [degree_comap_equiv, hσ_I u hu']
      exact hI₀_deg _ (eI ⟨u.1 - (n - l), by omega⟩).2
    · intro i j hij hj
      rw [degree_comap_equiv, degree_comap_equiv]
      by_cases hjc : j.1 < c
      · have hic : i.1 < c := hij.trans_lt hjc
        rw [hσ_C j hjc, hσ_C i hic]
        exact antitone_sortFinsetDesc C₀ hC₀_card (fun v ↦ G₀.degree v) (Fin.mk_le_mk.mpr hij)
      · by_cases hic : i.1 < c
        · rw [hσ_C i hic, hσ_W j hjc hj]
          exact hdeg_W₀_le_C₀ _ (eC ⟨i.1, hic⟩).2 _ (eW ⟨j.1 - c, by omega⟩).2
        · rw [hσ_W j hjc hj, hσ_W i hic (hij.trans_lt hj)]
          exact antitone_sortFinsetDesc W₀ hW₀_card (fun w ↦ G₀.degree w)
            (Fin.mk_le_mk.mpr (by omega))
    · intro i j hi hij
      have hi' : ¬ i.1 < n - l := by omega
      have hj' : ¬ j.1 < n - l := by omega
      rw [degree_comap_equiv, degree_comap_equiv, hσ_I j hj', hσ_I i hi']
      exact antitone_sortFinsetDesc I₀ hI₀_card (fun u ↦ G₀.degree u)
        (Fin.mk_le_mk.mpr (by omega))
  have hG'_ext : G' ∈ extremalGraphFamily n m l k :=
    mem_extremalGraphFamily_iff.mpr
      ⟨hOrd.mem_constrainedGraphFamily hl, (firstZagrebIndex_comap_equiv G₀ σ).trans hG₀_Z⟩
  have hc_le_ω : c ≤ omegaThreshold n l G' := le_omegaThreshold_of_isClique hc hG'_clq_c
  have hω_eq : omegaThreshold n l G' = if ∃ w ∈ W₀, G₀.degree w = c then c + 1 else c := by
    by_cases hex : ∃ w ∈ W₀, G₀.degree w = c
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h]
      obtain ⟨w₀, hw₀W, hw₀_deg⟩ := hex
      have hc_lt : c < n - l := by
        have : 0 < #W₀ := Finset.card_pos.mpr ⟨w₀, hw₀W⟩
        omega
      let k₀ : Fin (n - l - c) := eW.symm ⟨w₀, hw₀W⟩
      let vc : Fin n := ⟨c, by omega⟩
      have hvc_σ : σ vc = (eW ⟨0, by omega⟩).1 := by
        simpa [vc] using hσ_W vc (by simp [vc]) (by simpa [vc] using hc_lt)
      have hdeg_eW0 : G₀.degree (eW ⟨0, by omega⟩).1 = c := by
        have hge : c ≤ G₀.degree (eW ⟨0, by omega⟩).1 := by
          have hanti : G₀.degree (eW k₀).1 ≤ G₀.degree (eW ⟨0, by omega⟩).1 :=
            antitone_sortFinsetDesc W₀ hW₀_card (fun w ↦ G₀.degree w)
              (Fin.mk_le_mk.mpr (Nat.zero_le k₀.1))
          have hk₀ : (eW k₀).1 = w₀ := congrArg Subtype.val (eW.apply_symm_apply ⟨w₀, hw₀W⟩)
          rwa [hk₀, hw₀_deg] at hanti
        exact le_antisymm (hdeg_W₀_le_c _ (eW ⟨0, by omega⟩).2) hge
      have hclq_c1 : G'.IsClique {x : Fin n | x.1 < c + 1} := by
        intro a ha b hb hab
        have ha' : a.1 < c + 1 := ha
        have hb' : b.1 < c + 1 := hb
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ha') with ha_eq | ha_lt
        · have hb_lt : b.1 < c := by have := Fin.val_ne_of_ne hab; omega
          have havc : a = vc := Fin.ext ha_eq
          subst havc
          rw [SimpleGraph.comap_adj, hvc_σ, hσ_C b hb_lt]
          exact (hdeg_W₀_eq_c_iff _ (eW ⟨0, by omega⟩).2).mp hdeg_eW0 _ (eC ⟨b.1, hb_lt⟩).2
        · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hb') with hb_eq | hb_lt
          · have hbvc : b = vc := Fin.ext hb_eq
            subst hbvc
            rw [SimpleGraph.comap_adj, hσ_C a ha_lt, hvc_σ, G₀.adj_comm]
            exact (hdeg_W₀_eq_c_iff _ (eW ⟨0, by omega⟩).2).mp hdeg_eW0 _ (eC ⟨a.1, ha_lt⟩).2
          · exact hG'_clq_c ha_lt hb_lt hab
      have hc1_le : c + 1 ≤ omegaThreshold n l G' :=
        le_omegaThreshold_of_isClique (by omega) hclq_c1
      have hle_c1 : omegaThreshold n l G' ≤ c + 1 := by
        by_contra! hgt
        have hc2_le : c + 2 ≤ omegaThreshold n l G' := hgt
        have hω_le := omegaThreshold_le n l G'
        let x₁ : Fin n := ⟨c, by omega⟩
        let x₂ : Fin n := ⟨c + 1, by omega⟩
        have hAdj := isClique_lt_omegaThreshold n l G'
          (show x₁.1 < omegaThreshold n l G' by simp [x₁]; omega)
          (show x₂.1 < omegaThreshold n l G' by simp [x₂]; omega)
          (by simp [x₁, x₂, Fin.ext_iff])
        exact hG'_ind_c (show c ≤ x₁.1 by simp [x₁]) (show c ≤ x₂.1 by simp [x₂])
          (by simp [x₁, x₂, Fin.ext_iff]) hAdj
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex]
      push Not at hex
      have hle_c : omegaThreshold n l G' ≤ c := by
        by_contra! hgt
        have hc1_le : c + 1 ≤ omegaThreshold n l G' := hgt
        have hω_le := omegaThreshold_le n l G'
        let vc : Fin n := ⟨c, by omega⟩
        have hvc_lt : vc.1 < n - l := by simp [vc]; omega
        have hvc_W : σ vc ∈ W₀ := by
          rw [hσ_W vc (by simp [vc]) hvc_lt]; exact (eW ⟨vc.1 - c, by omega⟩).2
        have hsub : C₀ ⊆ G₀.neighborFinset (σ vc) := by
          intro y hy
          let j : Fin c := eC.symm ⟨y, hy⟩
          let x : Fin n := ⟨j.1, by omega⟩
          have hx_σ : σ x = y := by
            rw [hσ_C x j.2]
            exact congrArg Subtype.val (eC.apply_symm_apply ⟨y, hy⟩)
          have hAdj' : G'.Adj vc x :=
            isClique_lt_omegaThreshold n l G'
              (show vc.1 < omegaThreshold n l G' by simp [vc]; omega)
              (show x.1 < omegaThreshold n l G' by simp [x]; omega)
              (by simp [vc, x, Fin.ext_iff]; omega)
          exact (G₀.mem_neighborFinset (σ vc) y).mpr (hx_σ ▸ hAdj')
        have hcard : c ≤ #(G₀.neighborFinset (σ vc)) :=
          hC₀_card ▸ Finset.card_le_card hsub
        rw [G₀.card_neighborFinset_eq_degree] at hcard
        have hlt := lt_of_le_of_ne (hdeg_W₀_le_c _ hvc_W) (hex _ hvc_W)
        omega
      omega
  have hClean : IsCleanShiftedSplit n m l k G' :=
    ⟨hG'_ext, hOrd, isClique_lt_omegaThreshold n l G',
      hG'_ind_c.mono fun x hx ↦ hc_le_ω.trans hx⟩
  refine ⟨G', hG'_ext, hClean, hω_eq, ?_⟩
  intro hc1 _ ⟨v₀, hv₀_lt, hv₀_deg⟩ u hu hAdj
  let vlast : Fin n := ⟨c - 1, by omega⟩
  have hvlast_lt : vlast.1 < c := by simp [vlast]; omega
  have hv₀C : v₀ ∈ C₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀_lt⟩
  let j₀ : Fin c := eC.symm ⟨v₀, hv₀C⟩
  have hdeg_vlast : G'.degree vlast = c - 1 := by
    rw [degree_comap_equiv, hσ_C vlast hvlast_lt]
    have hle : G₀.degree (eC ⟨c - 1, by omega⟩).1 ≤ c - 1 := by
      have hanti : G₀.degree (eC ⟨c - 1, by omega⟩).1 ≤ G₀.degree (eC j₀).1 :=
        antitone_sortFinsetDesc C₀ hC₀_card (fun v ↦ G₀.degree v)
          (Fin.mk_le_mk.mpr (by have := j₀.isLt; omega))
      have hj₀ : (eC j₀).1 = v₀ := congrArg Subtype.val (eC.apply_symm_apply ⟨v₀, hv₀C⟩)
      rwa [hj₀, hv₀_deg] at hanti
    exact le_antisymm hle (hdeg_C₀_ge _ (eC ⟨c - 1, by omega⟩).2)
  let K : Finset (Fin n) := C₀.erase vlast
  have hu_not_K : u ∉ K := by
    simp only [K, C₀, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsub : insert u K ⊆ G'.neighborFinset vlast := by
    intro y hy
    rcases Finset.mem_insert.mp hy with hyu | hyK
    · rw [hyu]; exact (G'.mem_neighborFinset vlast u).mpr hAdj.symm
    · obtain ⟨hne, hy_lt⟩ := Finset.mem_erase.mp hyK
      exact (G'.mem_neighborFinset vlast y).mpr
        (hG'_clq_c hvlast_lt (Finset.mem_filter.mp hy_lt).2 hne.symm)
  have hcard := Finset.card_le_card hsub
  have hvlast_mem : vlast ∈ C₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvlast_lt⟩
  rw [Finset.card_insert_of_notMem hu_not_K, Finset.card_erase_of_mem hvlast_mem,
    hC₀_card, G'.card_neighborFinset_eq_degree, hdeg_vlast] at hcard
  omega

end Papers.arxiv_2510_19681
