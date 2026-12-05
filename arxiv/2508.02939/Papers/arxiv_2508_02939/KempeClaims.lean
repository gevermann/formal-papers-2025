module
/- Source paper attribution (adapted work):
   Adapted from: Rachel Galindo, Jessica McDonald, and Songling Shan,
   "Cliques and High Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree",
   arXiv:2508.02939v2 (2025-08-13), https://arxiv.org/abs/2508.02939.
   Copyright (c) 2025 Rachel Galindo, Jessica McDonald, and Songling Shan; retained under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import Papers.arxiv_2508_02939.Defs

import PaperLib.Combinatorics.SimpleGraph.Brooks
import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Vertex-Critical Bounds and Kempe-Chain Neighborhood Claims

This module formalizes the vertex-critical induced subgraph degree bounds and Claims 1–2 from
Section 2 (lines 106–121) of Rachel Galindo, Jessica McDonald, and Songling Shan, *Cliques and High
Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree* (`arXiv:2508.02939v2`,
`2025-08-13`):

1. **Vertex-critical induced subgraph degree bounds**: any `G.maxDegree`-vertex-critical induced
   subgraph `G.induce S` has minimum degree at least `G.maxDegree - 1` and maximum degree equal to
   `G.maxDegree` (`minDegree_induce_ge_and_maxDegree_induce_eq`).
2. **Adjacency of uniquely colored neighbors (Claim 1)**: in a `(G.maxDegree - 1)`-coloring of the
   deletion of a vertex `x` from a `G.maxDegree`-vertex-critical induced subgraph, any two neighbors
   of `x` carrying distinct colors that appear nowhere else on the neighborhood of `x` are adjacent
   (`adj_of_unique_colors_on_neighbors`, `adj_of_unique_colors_on_neighbors_of_isVertexCritical`).
3. **Global criticality and regularity (Claim 2)**: every `G.maxDegree`-vertex-critical induced
   subgraph of `G` equals `G` (`S = Set.univ`), so `G` itself is `G.maxDegree`-vertex-critical and
   `G.maxDegree`-regular (`eq_univ_and_isRegularOfDegree_of_isVertexCritical`,
   `isVertexCritical_and_isRegularOfDegree_of_no_clique_no_highOddHole`).

Every declaration is in `namespace Papers.«arxiv-2508.02939»` under standard Lean axioms.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2508_02939

/-! ### 1. Private Induced-Subgraph, Kempe-Chain, and Shortest-Walk Helpers -/

section Helpers

private lemma degree_induce_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj] (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun w hw ↦ Finset.mem_coe.mpr
      ((mem_neighborFinset G v.1 w.1).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma mem_of_degree_le_degree_induce {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj] {v : S}
    (hdeg : G.degree v.1 ≤ (G.induce S).degree v) {w : V} (hvw : G.Adj v.1 w) :
    w ∈ S := by
  classical
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : ((G.induce S).neighborFinset v).map emb ⊆ G.neighborFinset v.1 := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    exact (mem_neighborFinset G v.1 u.1).mpr ((mem_neighborFinset (G.induce S) v u).mp hu)
  have heq : ((G.induce S).neighborFinset v).map emb = G.neighborFinset v.1 :=
    Finset.eq_of_subset_of_card_le hsub (by
      rwa [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree])
  have hw_mem : w ∈ ((G.induce S).neighborFinset v).map emb :=
    heq.symm ▸ (mem_neighborFinset G v.1 w).mpr hvw
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw_mem
  exact u.2

private lemma cliqueFree_induce {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (h : G.CliqueFree m) (S : Set V) :
    (G.induce S).CliqueFree m := by
  intro s hs
  refine h (s.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, by simpa using hs.2⟩
  rintro _ ha _ hb hab
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
  exact hs.1 ha' hb' (fun hEq ↦ hab (congrArg Subtype.val hEq))

private lemma colorable_of_coloring_compl_singleton {W : Type*} {H : SimpleGraph W} {k : ℕ}
    {x : W} (φ : (H.induce ({x}ᶜ : Set W)).Coloring (Fin k)) (c₀ : Fin k)
    (havoid : ∀ (w : W) (hxw : H.Adj x w), φ ⟨w, hxw.ne'⟩ ≠ c₀) :
    H.Colorable k := by
  classical
  refine ⟨Coloring.mk (fun u ↦ if hu : u = x then c₀ else φ ⟨u, hu⟩) ?_⟩
  intro a b hab
  by_cases ha : a = x <;> by_cases hb : b = x
  · exact absurd (ha.trans hb.symm) hab.ne
  · simp only [ha, hb, ↓reduceDIte]
    exact (havoid b (ha ▸ hab)).symm
  · simp only [ha, hb, ↓reduceDIte]
    exact havoid a (hb ▸ hab.symm)
  · simp only [ha, hb, ↓reduceDIte]
    exact φ.valid hab

private lemma cycleGraph_adj_lt_iff {n : ℕ} (hn : 4 ≤ n) {a b : Fin n} (hab : a.val < b.val) :
    (cycleGraph n).Adj a b ↔ b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = n - 1) := by
  rw [cycleGraph_adj', Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hab),
    Fin.sub_val_of_le (Fin.le_def.mpr hab.le)]
  have ha := a.isLt
  have hb := b.isLt
  omega

private lemma hasOddHole_of_apex_path {W : Type*} {H : SimpleGraph W} {m : ℕ}
    (hm_odd : Odd m) (hm3 : 3 ≤ m) {x : W} {u : ℕ → W}
    (hne_x : ∀ i ≤ m, u i ≠ x)
    (hinj : ∀ {i j : ℕ}, i ≤ m → j ≤ m → u i = u j → i = j)
    (hstep : ∀ i < m, H.Adj (u i) (u (i + 1)))
    (hno_chord : ∀ {i j : ℕ}, i + 1 < j → j ≤ m → ¬ H.Adj (u i) (u j))
    (hx0 : H.Adj x (u 0)) (hxm : H.Adj x (u m))
    (hno_x : ∀ {i : ℕ}, 0 < i → i < m → ¬ H.Adj x (u i)) :
    H.HasOddHole := by
  obtain ⟨r_odd, hm_eq⟩ := hm_odd
  let g : Fin (m + 2) → W := fun a ↦ if a.val = 0 then x else u (a.val - 1)
  have hg_lt_adj : ∀ {a b : Fin (m + 2)}, a.val < b.val →
      (H.Adj (g a) (g b) ↔ b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = m + 1)) := by
    intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    by_cases ha0 : a.val = 0
    · have hb0 : b.val ≠ 0 := by omega
      simp only [g, ha0, hb0, ↓reduceIte, zero_add, true_and]
      refine ⟨fun hadj ↦ by_contra fun hne ↦ hno_x (by omega) (by omega) hadj, ?_⟩
      rintro (hb1 | hbm)
      · rw [hb1]; exact hx0
      · rw [show b.val - 1 = m by omega]; exact hxm
    · have hb0 : b.val ≠ 0 := by omega
      simp only [g, ha0, hb0, ↓reduceIte, false_and, or_false]
      refine ⟨fun hadj ↦ by_contra fun hne ↦
        hno_chord (i := a.val - 1) (j := b.val - 1) (by omega) (by omega) hadj, fun hsucc ↦ ?_⟩
      rw [show b.val - 1 = (a.val - 1) + 1 by omega]; exact hstep _ (by omega)
  let emb : cycleGraph (m + 2) ↪g H :=
    { toFun := g
      inj' := fun a b heq ↦ by
        have ha_lt := a.isLt; have hb_lt := b.isLt
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · exact Fin.ext (ha0.trans hb0.symm)
        · simp only [g, ha0, hb0, ↓reduceIte] at heq
          exact absurd heq.symm (hne_x _ (by omega))
        · simp only [g, ha0, hb0, ↓reduceIte] at heq
          exact absurd heq (hne_x _ (by omega))
        · simp only [g, ha0, hb0, ↓reduceIte] at heq
          have hij := hinj (by omega) (by omega) heq
          exact Fin.ext (by omega)
      map_rel_iff' := fun {a b} ↦ by
        change H.Adj (g a) (g b) ↔ (cycleGraph (m + 2)).Adj a b
        rcases lt_trichotomy a.val b.val with hab | heq | hba
        · rw [hg_lt_adj hab, cycleGraph_adj_lt_iff (by omega) hab]; omega
        · rw [Fin.ext heq]; simp
        · rw [adj_comm, (cycleGraph (m + 2)).adj_comm, hg_lt_adj hba,
            cycleGraph_adj_lt_iff (by omega) hba]; omega }
  exact hasOddHole_iff.mpr ⟨m + 2, ⟨r_odd + 1, by omega⟩, by omega, ⟨emb⟩⟩

/-- Given a shortest walk in a `{c₁, c₂}`-bicolored induced subgraph of `H - x` from a neighbor `u`
of `x` (colored `c₁`) to a target subset `T` of neighbors of `x` (colored `c₂`), where no other
neighbor of `x` has color `c₁` or lies outside `T` with color `c₂`, if `H` has no odd hole then `u`
is directly adjacent to some vertex of `T`. -/
private lemma exists_adj_of_kempeComponent_inter
    {W : Type*} {H : SimpleGraph W} (hno_odd : ¬ H.HasOddHole)
    {x u : W} (hxu : H.Adj x u) {T : Set W} (hTx : ∀ t ∈ T, H.Adj x t)
    {α : Type*} (φ : (H.induce ({x}ᶜ : Set W)).Coloring α) {c₁ c₂ : α} (hc_ne : c₁ ≠ c₂)
    (hu_col : φ ⟨u, hxu.ne'⟩ = c₁)
    (hT_col : ∀ (t : W) (ht : t ∈ T), φ ⟨t, (hTx t ht).ne'⟩ = c₂)
    (huniq₁ : ∀ (w : W) (hxw : H.Adj x w), φ ⟨w, hxw.ne'⟩ = c₁ → w = u)
    (huniq₂ : ∀ (w : W) (hxw : H.Adj x w), φ ⟨w, hxw.ne'⟩ = c₂ → w ∈ T)
    (hkempe : ∃ (t : W) (ht : t ∈ T),
      (⟨t, (hTx t ht).ne'⟩ : ({x}ᶜ : Set W)) ∈ φ.kempeComponent c₁ c₂ ⟨u, hxu.ne'⟩) :
    ∃ t ∈ T, H.Adj u t := by
  classical
  let S_bi : Set ({x}ᶜ : Set W) := {z | φ z = c₁ ∨ φ z = c₂}
  let B := (H.induce ({x}ᶜ : Set W)).induce S_bi
  let u_B : S_bi := ⟨⟨u, hxu.ne'⟩, Or.inl hu_col⟩
  obtain ⟨t₀, ht₀, hmem₀⟩ := hkempe
  obtain ⟨_, hu_t₀, ⟨p₀⟩⟩ := Coloring.mem_kempeComponent_iff.mp hmem₀
  have hex : ∃ m : ℕ, ∃ (v : S_bi), v.1.1 ∈ T ∧ ∃ (p : B.Walk u_B v), p.length = m :=
    ⟨p₀.length, ⟨⟨t₀, (hTx t₀ ht₀).ne'⟩, hu_t₀⟩, ht₀, p₀, rfl⟩
  set m := Nat.find hex with hm_def
  obtain ⟨v_end, hv_end, p, hp_len⟩ := Nat.find_spec hex
  rw [← hm_def] at hp_len
  have hmin : ∀ (v : S_bi), v.1.1 ∈ T → ∀ (q : B.Walk u_B v), m ≤ q.length :=
    fun v hv q ↦ Nat.find_min' hex ⟨v, hv, q, rfl⟩
  have hcol_even : ∀ {a b : S_bi} (q : B.Walk a b), φ a.1 = φ b.1 ↔ Even q.length := by
    intro a b q
    induction q with
    | nil => simp
    | @cons a₁ a₂ b' hadj r ih =>
      have hflip : φ a₁.1 = φ b'.1 ↔ φ a₂.1 ≠ φ b'.1 := by
        rcases a₁.2 with h1 | h1 <;> rcases a₂.2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (φ.valid hadj)
        · rcases b'.2 with h3 | h3 <;> simp [h1, h2, h3, hc_ne, hc_ne.symm]
        · rcases b'.2 with h3 | h3 <;> simp [h1, h2, h3, hc_ne, hc_ne.symm]
        · exact absurd (h1.trans h2.symm) (φ.valid hadj)
      rw [Walk.length_cons, Nat.even_add_one, ← ih, hflip]
  have hv_end_col : φ v_end.1 = c₂ :=
    (Subtype.ext rfl : v_end.1 = ⟨v_end.1.1, (hTx v_end.1.1 hv_end).ne'⟩) ▸
      hT_col v_end.1.1 hv_end
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd, ← hp_len, ← hcol_even p]
    change φ ⟨u, hxu.ne'⟩ ≠ φ v_end.1
    rw [hu_col, hv_end_col]; exact hc_ne
  rcases eq_or_ne m 1 with hm1 | hm_ne1
  · have hp1 : p.length = 1 := hp_len.trans hm1
    cases p with
    | nil => simp at hp1
    | @cons _ _ _ hadj r =>
      cases r with
      | nil => exact ⟨v_end.1.1, hv_end, hadj⟩
      | @cons _ _ _ _ _ => simp at hp1
  · exfalso
    obtain ⟨r_odd, hm_eq⟩ := hm_odd
    have hget_inj : ∀ {i j : ℕ}, i ≤ m → j ≤ m →
        (p.getVert i).1.1 = (p.getVert j).1.1 → i = j := by
      have hlt_false : ∀ {i j : ℕ}, i < j → j ≤ m →
          (p.getVert i).1.1 = (p.getVert j).1.1 → False := fun {i j} hij hjm heq ↦ by
        let q : B.Walk u_B v_end :=
          (p.take i).append ((p.drop j).copy (Subtype.ext (Subtype.ext heq)).symm rfl)
        have hq_len : q.length = i + (m - j) := by
          simp only [q, Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length,
            hp_len]; omega
        have := hmin v_end hv_end q; omega
      intro i j him hjm heq
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (hlt_false hij hjm heq).elim
      · rfl
      · exact (hlt_false hji him heq.symm).elim
    refine hno_odd (hasOddHole_of_apex_path ⟨r_odd, hm_eq⟩ (by omega)
      (u := fun i ↦ (p.getVert i).1.1)
      (fun i _ ↦ Set.mem_compl_singleton_iff.mp (p.getVert i).1.2) hget_inj
      (fun i hi ↦ p.adj_getVert_succ (hp_len ▸ hi))
      (fun {i j} hij hjm hadj ↦ by
        let q : B.Walk u_B v_end :=
          ((p.take i).concat (show B.Adj _ _ from hadj)).append (p.drop j)
        have hq_len : q.length = i + 1 + (m - j) := by
          simp only [q, Walk.length_append, Walk.length_concat, Walk.take_length, Walk.drop_length,
            hp_len]; omega
        have := hmin v_end hv_end q; omega)
      (by simpa [u_B] using hxu)
      (by rw [← hp_len, Walk.getVert_length]; exact hTx v_end.1.1 hv_end)
      (fun {i} hi0 him hadj ↦ by
        have hsub_eq : (p.getVert i).1 = ⟨(p.getVert i).1.1, hadj.ne'⟩ := Subtype.ext rfl
        rcases (p.getVert i).2 with hcol1 | hcol2
        · rw [hsub_eq] at hcol1
          have hi_eq := hget_inj (by omega) (by omega)
            (show (p.getVert i).1.1 = (p.getVert 0).1.1 by simpa [u_B] using huniq₁ _ hadj hcol1)
          omega
        · rw [hsub_eq] at hcol2
          have hle := hmin (p.getVert i) (huniq₂ _ hadj hcol2) (p.take i)
          rw [Walk.take_length, hp_len] at hle; omega))

/-- Master Kempe-swap + shortest-walk lemma: if `H` is not `k`-colorable and has no odd hole,
`φ` is a `k`-coloring of `H - x`, `u` is a neighbor of `x` whose color `c₁` is unique among
neighbors of `x`, and `T` is a set of neighbors of `x` colored `c₂ ≠ c₁` containing all `c₂`-colored
neighbors of `x`, then `u` is adjacent in `H` to at least one vertex of `T`. -/
private lemma exists_adj_mem_of_unique_color_on_neighbors
    {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (hncol : ¬ H.Colorable k) (hno_odd : ¬ H.HasOddHole)
    {x u : W} (hxu : H.Adj x u) {T : Set W} (hTx : ∀ t ∈ T, H.Adj x t)
    (φ : (H.induce ({x}ᶜ : Set W)).Coloring (Fin k))
    {c₁ c₂ : Fin k} (hc_ne : c₁ ≠ c₂)
    (hu_col : φ ⟨u, hxu.ne'⟩ = c₁)
    (hT_col : ∀ (t : W) (ht : t ∈ T), φ ⟨t, (hTx t ht).ne'⟩ = c₂)
    (huniq₁ : ∀ (w : W) (hxw : H.Adj x w), φ ⟨w, hxw.ne'⟩ = c₁ → w = u)
    (huniq₂ : ∀ (w : W) (hxw : H.Adj x w), φ ⟨w, hxw.ne'⟩ = c₂ → w ∈ T) :
    ∃ t ∈ T, H.Adj u t := by
  have hkempe : ∃ (t : W) (ht : t ∈ T),
      (⟨t, (hTx t ht).ne'⟩ : ({x}ᶜ : Set W)) ∈ φ.kempeComponent c₁ c₂ ⟨u, hxu.ne'⟩ := by
    by_contra hdisj
    push Not at hdisj
    let u' : ({x}ᶜ : Set W) := ⟨u, hxu.ne'⟩
    let φ' := φ.kempeSwap c₁ c₂ u'
    refine hncol (colorable_of_coloring_compl_singleton φ' c₁ fun w hxw ↦ ?_)
    let w' : ({x}ᶜ : Set W) := ⟨w, hxw.ne'⟩
    by_cases hw_mem : w' ∈ φ.kempeComponent c₁ c₂ u'
    · rcases φ.kempeComponent_subset_bicolor c₁ c₂ u' hw_mem with hcol1 | hcol2
      · rw [φ.kempeSwap_apply_of_mem_left hw_mem hcol1]
        exact hc_ne.symm
      · have hwT : w ∈ T := huniq₂ w hxw hcol2
        exact (hdisj w hwT hw_mem).elim
    · rw [φ.kempeSwap_apply_of_notMem hw_mem]
      intro hcol1
      have hwu : w = u := huniq₁ w hxw hcol1
      have hw'_eq : w' = u' := Subtype.ext hwu
      rw [hw'_eq] at hw_mem
      exact hw_mem (Coloring.mem_kempeComponent_self_iff.mpr (Or.inl hu_col))
  exact exists_adj_of_kempeComponent_inter hno_odd hxu hTx φ hc_ne hu_col hT_col huniq₁ huniq₂
    hkempe

end Helpers

/-! ### 2. Vertex-Critical Subgraph Bounds and Claims 1–2 -/

section CriticalAndRegular

/-- If `G` is a finite simple graph with `4 ≤ G.maxDegree` and `G.CliqueFree G.maxDegree`, then
every `G.maxDegree`-vertex-critical induced subgraph `G.induce S` satisfies
`G.maxDegree - 1 ≤ (G.induce S).minDegree` and `(G.induce S).maxDegree = G.maxDegree`. -/
theorem minDegree_induce_ge_and_maxDegree_induce_eq
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : 4 ≤ G.maxDegree) (hcl : G.CliqueFree G.maxDegree)
    {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    (hcrit : (G.induce S).IsVertexCritical G.maxDegree) :
    G.maxDegree - 1 ≤ (G.induce S).minDegree ∧ (G.induce S).maxDegree = G.maxDegree := by
  have hmin : G.maxDegree - 1 ≤ (G.induce S).minDegree := hcrit.sub_one_le_minDegree (by omega)
  refine ⟨hmin, ?_⟩
  obtain ⟨v₀⟩ := (hcrit.connected (by omega)).nonempty
  have hmin_le_max : (G.induce S).minDegree ≤ (G.induce S).maxDegree :=
    ((G.induce S).minDegree_le_degree v₀).trans ((G.induce S).degree_le_maxDegree v₀)
  have hmax_le : (G.induce S).maxDegree ≤ G.maxDegree :=
    maxDegree_le_of_forall_degree_le _ _ fun v ↦
      (degree_induce_le_degree v).trans (G.degree_le_maxDegree v.1)
  by_contra hne
  have heq : (G.induce S).maxDegree = G.maxDegree - 1 := by omega
  have hsucc : G.maxDegree - 1 + 1 = G.maxDegree := by omega
  have hcol : (G.induce S).Colorable (G.maxDegree - 1) :=
    colorable_of_maxDegree_le_of_cliqueFree (by omega) heq.le
      (hsucc.symm ▸ cliqueFree_induce hcl S)
  have hncol : ¬ (G.induce S).Colorable (G.maxDegree - 1) :=
    (isVertexCritical_succ_iff_colorable.mp (hsucc ▸ hcrit)).1
  exact hncol hcol

/-- Let `G` be a finite simple graph with no high odd hole and `2 ≤ G.maxDegree`, and let
`G.induce S` be a `G.maxDegree`-vertex-critical induced subgraph. For any vertex `x : S`, any
`(G.maxDegree - 1)`-coloring `φ` of `(G.induce S) - x`, and any two neighbors `y, z` of `x` in
`G.induce S` whose colors under `φ` are distinct and occur on no other neighbors of `x` in
`G.induce S`, `y` and `z` are adjacent in `G.induce S`. -/
theorem adj_of_unique_colors_on_neighbors
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno_hole : ¬ HasHighOddHole G)
    {S : Set V} (hcrit : (G.induce S).IsVertexCritical G.maxDegree) (hΔ : 2 ≤ G.maxDegree)
    {x y z : S} (hxy : (G.induce S).Adj x y) (hxz : (G.induce S).Adj x z)
    (φ : ((G.induce S).induce ({x}ᶜ : Set S)).Coloring (Fin (G.maxDegree - 1)))
    (hcol_ne : φ ⟨y, hxy.ne'⟩ ≠ φ ⟨z, hxz.ne'⟩)
    (huniq_y : ∀ (w : S) (hxw : (G.induce S).Adj x w),
      φ ⟨w, hxw.ne'⟩ = φ ⟨y, hxy.ne'⟩ → w = y)
    (huniq_z : ∀ (w : S) (hxw : (G.induce S).Adj x w),
      φ ⟨w, hxw.ne'⟩ = φ ⟨z, hxz.ne'⟩ → w = z) :
    (G.induce S).Adj y z := by
  classical
  have hsucc : G.maxDegree - 1 + 1 = G.maxDegree := by omega
  have hncol : ¬ (G.induce S).Colorable (G.maxDegree - 1) :=
    (isVertexCritical_succ_iff_colorable.mp (hsucc ▸ hcrit)).1
  have hno_odd : ¬ (G.induce S).HasOddHole :=
    fun hodd ↦ hno_hole (hasHighOddHole_of_induce hodd hcrit.sub_one_le_degree)
  obtain ⟨t, rfl, hadj⟩ := exists_adj_mem_of_unique_color_on_neighbors hncol hno_odd hxy
    (T := {z}) (by rintro _ rfl; exact hxz) φ hcol_ne rfl (by rintro _ rfl; rfl) huniq_y huniq_z
  exact hadj

/-- Direct specialization of `adj_of_unique_colors_on_neighbors` to `G` itself when `G` is
`G.maxDegree`-vertex-critical. -/
theorem adj_of_unique_colors_on_neighbors_of_isVertexCritical
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno_hole : ¬ HasHighOddHole G)
    (hcrit : G.IsVertexCritical G.maxDegree) (hΔ : 2 ≤ G.maxDegree)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (φ : (G.induce ({x}ᶜ : Set V)).Coloring (Fin (G.maxDegree - 1)))
    (hcol_ne : φ ⟨y, hxy.ne'⟩ ≠ φ ⟨z, hxz.ne'⟩)
    (huniq_y : ∀ (w : V) (hxw : G.Adj x w),
      φ ⟨w, hxw.ne'⟩ = φ ⟨y, hxy.ne'⟩ → w = y)
    (huniq_z : ∀ (w : V) (hxw : G.Adj x w),
      φ ⟨w, hxw.ne'⟩ = φ ⟨z, hxz.ne'⟩ → w = z) :
    G.Adj y z := by
  have hsucc : G.maxDegree - 1 + 1 = G.maxDegree := by omega
  have hncol : ¬ G.Colorable (G.maxDegree - 1) :=
    (isVertexCritical_succ_iff_colorable.mp (hsucc ▸ hcrit)).1
  have hno_odd : ¬ G.HasOddHole := fun hodd ↦ hno_hole <| by
    rw [hasOddHole_iff] at hodd
    obtain ⟨n, hn_odd, hn, ⟨f⟩⟩ := hodd
    exact hasHighOddHole_iff.mpr ⟨n, hn_odd, hn, f, fun i ↦ hcrit.sub_one_le_degree (f i)⟩
  obtain ⟨t, rfl, hadj⟩ := exists_adj_mem_of_unique_color_on_neighbors hncol hno_odd hxy
    (T := {z}) (by rintro _ rfl; exact hxz) φ hcol_ne rfl (by rintro _ rfl; rfl) huniq_y huniq_z
  exact hadj

/-- If `G` is a connected finite simple graph with `4 ≤ G.maxDegree`, `G.CliqueFree G.maxDegree`,
and `¬ HasHighOddHole G`, then any `G.maxDegree`-vertex-critical induced subgraph `G.induce S` has
`S = Set.univ`, and `G` itself is both `G.maxDegree`-vertex-critical and `G.maxDegree`-regular. -/
theorem eq_univ_and_isRegularOfDegree_of_isVertexCritical
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : 4 ≤ G.maxDegree)
    (hcl : G.CliqueFree G.maxDegree) (hno_hole : ¬ HasHighOddHole G)
    {S : Set V} (hcrit : (G.induce S).IsVertexCritical G.maxDegree) :
    S = Set.univ ∧ G.IsVertexCritical G.maxDegree ∧ G.IsRegularOfDegree G.maxDegree := by
  classical
  let H := G.induce S
  have hsucc : G.maxDegree - 1 + 1 = G.maxDegree := by omega
  obtain ⟨hncol, hcol⟩ := isVertexCritical_succ_iff_colorable.mp (hsucc ▸ hcrit)
  have hH_deg : ∀ v : S, H.degree v = G.maxDegree := by
    intro v
    have hge : G.maxDegree - 1 ≤ H.degree v := hcrit.sub_one_le_degree v
    have hle : H.degree v ≤ G.maxDegree :=
      (degree_induce_le_degree v).trans (G.degree_le_maxDegree v.1)
    by_contra hne
    have hdeg_v : H.degree v = G.maxDegree - 1 := by omega
    obtain ⟨φ⟩ := hcol v
    let g : H.neighborFinset v → Fin (G.maxDegree - 1) :=
      fun w ↦ φ ⟨w.1, ((mem_neighborFinset H v w.1).mp w.2).ne'⟩
    have hg_surj : Function.Surjective g := fun c ↦ by
      by_contra hmiss; push Not at hmiss
      exact hncol (colorable_of_coloring_compl_singleton φ c
        fun w hvw ↦ hmiss ⟨w, (mem_neighborFinset H v w).mpr hvw⟩)
    have hcard_eq : Fintype.card (H.neighborFinset v) = Fintype.card (Fin (G.maxDegree - 1)) := by
      rw [Fintype.card_coe, card_neighborFinset_eq_degree, hdeg_v, Fintype.card_fin]
    have hg_inj : Function.Injective g :=
      ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, hcard_eq⟩).1
    have huniq : ∀ (u w : S) (hvu : H.Adj v u) (hvw : H.Adj v w),
        φ ⟨w, hvw.ne'⟩ = φ ⟨u, hvu.ne'⟩ → w = u := fun u w hvu hvw heq ↦
      let hgeq : g ⟨w, (mem_neighborFinset H v w).mpr hvw⟩ =
        g ⟨u, (mem_neighborFinset H v u).mpr hvu⟩ := heq
      congrArg Subtype.val (hg_inj hgeq)
    have hN_clique : H.IsClique (H.neighborFinset v : Set S) := fun y hy z hz hyz ↦
      let hvy := (mem_neighborFinset H v y).mp hy
      let hvz := (mem_neighborFinset H v z).mp hz
      adj_of_unique_colors_on_neighbors hno_hole hcrit (by omega) hvy hvz φ
        (fun heq ↦ hyz (huniq z y hvz hvy heq))
        (fun w hvw ↦ huniq y w hvy hvw) (fun w hvw ↦ huniq z w hvz hvw)
    let Q : Finset S := insert v (H.neighborFinset v)
    have hQ_clique : H.IsClique (Q : Set S) := by
      rw [Finset.coe_insert, isClique_insert]
      exact ⟨hN_clique, fun w hw _ ↦ (mem_neighborFinset H v w).mp hw⟩
    have hQ_card : Q.card = G.maxDegree := by
      rw [Finset.card_insert_of_notMem (notMem_neighborFinset_self H v),
        card_neighborFinset_eq_degree, hdeg_v]; omega
    exact cliqueFree_induce hcl S Q ⟨hQ_clique, hQ_card⟩
  have hclosed : ∀ x ∈ S, ∀ y : V, G.Adj x y → y ∈ S := fun x hx y hxy ↦
    mem_of_degree_le_degree_induce (v := ⟨x, hx⟩)
      (hH_deg ⟨x, hx⟩ ▸ G.degree_le_maxDegree x) hxy
  obtain ⟨v₀⟩ := (hcrit.connected (by omega)).nonempty
  have hS_univ : S = Set.univ := Set.eq_univ_of_forall fun u ↦ by
    obtain ⟨p⟩ := hconn v₀.1 u
    have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S := fun q ↦ by
      induction q with
      | nil => exact id
      | @cons x y _ hxy _ ih => exact fun hx ↦ ih (hclosed x hx y hxy)
    exact hwalk p v₀.2
  have hG_deg : ∀ x ∈ S, G.degree x = G.maxDegree := fun x hx ↦
    le_antisymm (G.degree_le_maxDegree x)
      (hH_deg ⟨x, hx⟩ ▸ degree_induce_le_degree ⟨x, hx⟩)
  subst hS_univ
  exact ⟨rfl, (induceUnivIso G).isVertexCritical_iff.mp hcrit, fun u ↦ hG_deg u trivial⟩

/-- Every connected finite simple graph satisfying `G.chromaticNumber = G.maxDegree`,
`4 ≤ G.maxDegree`, `G.CliqueFree G.maxDegree`, and `¬ HasHighOddHole G` is both
`G.maxDegree`-vertex-critical and `G.maxDegree`-regular. -/
theorem isVertexCritical_and_isRegularOfDegree_of_no_clique_no_highOddHole
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 4 ≤ G.maxDegree)
    (hcl : G.CliqueFree G.maxDegree) (hno_hole : ¬ HasHighOddHole G) :
    G.IsVertexCritical G.maxDegree ∧ G.IsRegularOfDegree G.maxDegree := by
  obtain ⟨S, hcrit⟩ := exists_induce_isVertexCritical hchi
  exact (eq_univ_and_isRegularOfDegree_of_isVertexCritical hconn hΔ hcl hno_hole hcrit).2

end CriticalAndRegular

end Papers.arxiv_2508_02939
