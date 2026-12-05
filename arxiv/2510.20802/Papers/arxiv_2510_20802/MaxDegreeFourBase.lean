module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.DegreeOne
public import Papers.arxiv_2510_20802.FamiliesForwardTables
public import Papers.arxiv_2510_20802.FamiliesForwardTriple

/-!
# Section 5 Base Machinery: Degree-`≤ 4` Bounds and Observations 5.2–5.3

This module develops the foundational reverse-engineering infrastructure for Section 5 (`sec:max4`,
`main.tex:887-954`) of Sandra Kiefer and T. Devini de Mel, *A Classification of Long-Refinement
Graphs for Colour Refinement* (`arXiv:2510.20802`), under standard Lean axioms:

* Target classification predicate `IsClassifiedMax4` covering all `{1, 3}`, `{2, 3}`, `{2, 4}`,
  and `{3, 4}` long-refinement graphs up to graph isomorphism, together with isomorphism builders
  from `LRTemplate` to `mkLRTemplate` and `stringGraph`.
* Connectedness/regularity exclusion `not_degInto_eq_const_of_isLongRefinement` and split-pair
  stopping dichotomy `isSplitPair_dichotomy`.
* Universal `max deg(G) ≤ 4` template bounds (`k22Count`, `spCount`, `pairDegVal`,
  `ValidLRTemplate.k22_zero_at_zero`, `k22_zero_at_a`, `k22_zero_at_b_of_ell_pos`,
  `k22Count_le_one`, `interior_of_k22_eq_true`, `not_isolated_sing_set`, `not_all_pairs_deg_four`,
  `c4_non_singleton_zero`, `StandardEndData.mt_non_singleton_zero`).
* **Observation 5.2** (`StandardEndData.obs_degree_middle6`, `main.tex:913-915`) and
  **Observation 5.3** (`StandardEndData.obs_degree_bottom6`, `main.tex:920-928`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

/-! ### Target max-degree-`≤ 4` classification predicate and isomorphism constructors -/

/-- Complete catalog predicate for a finite graph `G` to be isomorphic to one of the classified
long-refinement graphs of maximum degree at most `4`:
* one of the `11` `{2, 3}` string families (`IsLR23String`),
* the unique `{1, 3}` graph `graphDeg13`,
* one of the `19` sporadic `{2, 4}` graphs (`sporadicDeg24`),
* one of the `18` sporadic `{3, 4}` graphs (`sporadicDeg34`), or
* one of the `6` infinite `{3, 4}` families (`IsInfiniteDeg34Template`). -/
@[expose] def IsClassifiedMax4 {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ w, IsLR23String w ∧ Nonempty (G ≃g stringGraph w)) ∨
  Nonempty (G ≃g graphDeg13.toGraph) ∨
  (∃ i : Fin 19, Nonempty (G ≃g (sporadicDeg24 i).toGraph)) ∨
  (∃ i : Fin 18, Nonempty (G ≃g (sporadicDeg34 i).toGraph)) ∨
  (∃ T, IsInfiniteDeg34Template T ∧ Nonempty (G ≃g T.toGraph))

theorem IsClassifiedMax4.of_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hH : IsClassifiedMax4 H) :
    IsClassifiedMax4 G := by
  rcases hH with ⟨w, hw, ⟨f⟩⟩ | h13 | ⟨i, ⟨f⟩⟩ | ⟨i, ⟨f⟩⟩ | ⟨T, hT, ⟨f⟩⟩
  · exact Or.inl ⟨w, hw, ⟨e.trans f⟩⟩
  · obtain ⟨f⟩ := h13; exact Or.inr (Or.inl ⟨e.trans f⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, ⟨e.trans f⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ⟨e.trans f⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨T, hT, ⟨e.trans f⟩⟩)))

theorem IsClassifiedMax4.of_even23 {V : Type*} {G : SimpleGraph V}
    {w : List LRSymbol} (hw : IsEvenLR23String w) (hiso : Nonempty (G ≃g stringGraph w)) :
    IsClassifiedMax4 G :=
  Or.inl ⟨w, Or.inl hw, hiso⟩

theorem IsClassifiedMax4.of_odd23 {V : Type*} {G : SimpleGraph V}
    {w : List LRSymbol} (hw : IsOddLR23String w) (hiso : Nonempty (G ≃g stringGraph w)) :
    IsClassifiedMax4 G :=
  Or.inl ⟨w, Or.inr hw, hiso⟩

theorem IsClassifiedMax4.of_deg13 {V : Type*} {G : SimpleGraph V}
    (hiso : Nonempty (G ≃g graphDeg13.toGraph)) : IsClassifiedMax4 G :=
  Or.inr (Or.inl hiso)

theorem IsClassifiedMax4.of_sporadic24 {V : Type*} {G : SimpleGraph V}
    (m : ℕ) (hm : m < 19) (hiso : Nonempty (G ≃g (sporadicDeg24 ⟨m, hm⟩).toGraph)) :
    IsClassifiedMax4 G :=
  Or.inr (Or.inr (Or.inl ⟨⟨m, hm⟩, hiso⟩))

theorem IsClassifiedMax4.of_sporadic34 {V : Type*} {G : SimpleGraph V}
    (m : ℕ) (hm : m < 18) (hiso : Nonempty (G ≃g (sporadicDeg34 ⟨m, hm⟩).toGraph)) :
    IsClassifiedMax4 G :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨m, hm⟩, hiso⟩)))

theorem IsClassifiedMax4.of_infinite34 {V : Type*} {G : SimpleGraph V}
    {T : LRTemplate} (hT : IsInfiniteDeg34Template T) (hiso : Nonempty (G ≃g T.toGraph)) :
    IsClassifiedMax4 G :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨T, hT, hiso⟩)))

/-- Build an isomorphism `T.toGraph ≃g stringGraph w` from an `EvenStringSpec`. -/
theorem LRTemplate.iso_evenString_of_spec {T : LRTemplate} {w : List LRSymbol} {N a b : ℕ}
    {sym : ℕ → LRSymbol} (hw : EvenStringSpec w N a b sym)
    (hP : T.nP = N) (hS : T.nS = 0) (ha : T.a = a) (hb : T.b = b)
    (hintr : ∀ i < N, T.intr i = (sym i).internalAt i N)
    (hk22 : ∀ i < N, ∀ j < N, T.k22 i j = false) :
    Nonempty (T.toGraph ≃g stringGraph w) := by
  obtain ⟨wP, wS, wa, wb, wintr, wk22⟩ := hw.params
  exact ⟨T.isoOfNoSing (hP.trans wP.symm) hS wS (ha.trans wa.symm) (hb.trans wb.symm)
    (fun i hi ↦ (hintr i (hP ▸ hi)).trans (wintr i (hP ▸ hi)).symm)
    (fun i hi j hj ↦ (hk22 i (hP ▸ hi) j (hP ▸ hj)).trans (wk22 i j).symm)⟩

/-- Build an isomorphism `T.toGraph ≃g stringGraph w` from an `OddStringSpec`. -/
theorem LRTemplate.iso_oddString_of_spec {T : LRTemplate} {w : List LRSymbol} {N a b i_s : ℕ}
    {sym : ℕ → LRSymbol} (hw : OddStringSpec w N a b i_s sym)
    (hP : T.nP = N) (hS : T.nS = 1) (ha : T.a = a) (hb : T.b = b)
    (hintr : ∀ i < N, T.intr i = (sym i).internalAt i N)
    (hk22 : ∀ i < N, ∀ j < N, T.k22 i j = false)
    (hsp : ∀ (s : Fin T.nS), ∀ i < N, T.sp s i = decide (i = i_s)) :
    Nonempty (T.toGraph ≃g stringGraph w) := by
  obtain ⟨wP, wS, wa, wb, wintr, wk22, wsp⟩ := hw.params
  exact ⟨T.isoOfOneSing (hP.trans wP.symm) hS wS (ha.trans wa.symm) (hb.trans wb.symm)
    (fun i hi ↦ (hintr i (hP ▸ hi)).trans (wintr i (hP ▸ hi)).symm)
    (fun i hi j hj ↦ (hk22 i (hP ▸ hi) j (hP ▸ hj)).trans (wk22 i j).symm)
    (fun i hi ↦ (hsp _ i (hP ▸ hi)).trans (wsp _ i (hP ▸ hi)).symm)⟩

/-- Build an isomorphism `T.toGraph ≃g (mkLRTemplate nP nS a b intrL k22L spL seL).toGraph` via a
singleton bijection `σ : Fin T.nS ≃ Fin nS`. -/
theorem LRTemplate.iso_mkLRTemplate {T : LRTemplate} {nP nS a b : ℕ}
    {intrL : List ℕ} {k22L spL seL : List (ℕ × ℕ)}
    (hP : T.nP = nP) (ha : T.a = a) (hb : T.b = b) (σ : Fin T.nS ≃ Fin nS)
    (hintr : ∀ i < nP, T.intr i = decide (i ∈ intrL))
    (hk22 : ∀ i < nP, ∀ j < nP,
      ¬ ((i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = a ∨ j = b)) ∨ (j = 0 ∧ (i = a ∨ i = b))) →
      T.k22 i j = decide ((i, j) ∈ k22L ∨ (j, i) ∈ k22L))
    (hsp : ∀ (s : Fin T.nS) (i : ℕ), i < nP → T.sp s i = decide (((σ s).1, i) ∈ spL))
    (hse : ∀ s₁ s₂ : Fin T.nS, s₁ ≠ s₂ →
      T.singEdge s₁ s₂ =
        decide (((σ s₁).1, (σ s₂).1) ∈ seL ∨ ((σ s₂).1, (σ s₁).1) ∈ seL)) :
    Nonempty (T.toGraph ≃g (mkLRTemplate nP nS a b intrL k22L spL seL).toGraph) := by
  refine ⟨T.isoOfSingEquiv hP ha hb σ
    (fun i hi ↦ (hintr i (hP ▸ hi)).trans (mkLRTemplate_intr (hP ▸ hi)).symm)
    (fun i hi j hj ↦ ?_)
    (fun s i hi ↦ (hsp s i (hP ▸ hi)).trans (mkLRTemplate_sp (σ s) (hP ▸ hi)).symm)
    (fun s₁ s₂ ↦ ?_)⟩
  · have hi' : i < nP := hP ▸ hi
    have hj' : j < nP := hP ▸ hj
    by_cases hc : (i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = a ∨ j = b)) ∨
        (j = 0 ∧ (i = a ∨ i = b))
    · have hcT : (i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = T.a ∨ j = T.b)) ∨
          (j = 0 ∧ (i = T.a ∨ i = T.b)) := by rwa [ha, hb]
      rw [T.k22_clean i j hcT, (mkLRTemplate nP nS a b intrL k22L spL seL).k22_clean i j hc]
    · exact (hk22 i hi' j hj' hc).trans (mkLRTemplate_k22 hi' hj' hc).symm
  · by_cases he : s₁ = s₂
    · subst he
      rw [T.singEdge_irrefl, (mkLRTemplate nP nS a b intrL k22L spL seL).singEdge_irrefl]
    · have hne_val : (σ s₁).1 ≠ (σ s₂).1 := fun e ↦ he (σ.injective (Fin.ext e))
      exact (hse s₁ s₂ he).trans (mkLRTemplate_singEdge hne_val).symm

/-! ### Connectedness / regularity exclusion, `colorPartition` degree sum, and stopping dichotomy -/

/-- No proper nonempty vertex subset `S` of a long-refinement graph can be closed under adjacency
(since every long-refinement graph of order `≥ 2` is connected). -/
theorem not_closed_subset_of_isLongRefinement {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsLongRefinement G)
    {S : Finset V} (hS : S.Nonempty) (hne : S ≠ univ)
    (hcl : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) : False := by
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra hall; push Not at hall
    exact hne (eq_univ_iff_forall.2 hall)
  have huv : u ≠ v := fun e ↦ hv (e ▸ hu)
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
  have hconn := hG.connected hcard
  obtain ⟨p⟩ := hconn u v
  have hwalk : ∀ {x y : V}, G.Walk x y → x ∈ S → y ∈ S := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih => exact fun ha ↦ ih (hcl a ha b hab)
  exact hv (hwalk p hu)

/-- No proper nonempty vertex subset `S` of a long-refinement graph can satisfy
`degInto G S u = G.degree u` for all `u ∈ S`. -/
theorem not_degInto_eq_degree_of_isLongRefinement {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsLongRefinement G)
    {S : Finset V} (hS : S.Nonempty) (hne : S ≠ univ)
    (hdeg : ∀ u ∈ S, degInto G S u = G.degree u) : False := by
  refine not_closed_subset_of_isLongRefinement hG hS hne fun u hu w huw ↦ ?_
  have heq : G.neighborFinset u ∩ S = G.neighborFinset u :=
    eq_of_subset_of_card_le inter_subset_left (by
      have := hdeg u hu
      rw [degInto_eq_card_inter, ← G.card_neighborFinset_eq_degree] at this
      omega)
  have hm : w ∈ G.neighborFinset u ∩ S := by rw [heq]; exact (G.mem_neighborFinset u w).2 huw
  exact (mem_inter.1 hm).2

/-- Unified connectedness + regularity exclusion: in any long-refinement graph of order `|V| > 1`,
no nonempty subset `S` can have `degInto G S u = d` and `G.degree u = d` for all `u ∈ S` (if
`S ≠ univ`, `G` would be disconnected; if `S = univ`, `G` would be `d`-regular). -/
theorem not_degInto_eq_const_of_isLongRefinement {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : IsLongRefinement G)
    (hcard : 1 < Fintype.card V) {S : Finset V} (hS : S.Nonempty) {d : ℕ}
    (hdeg : ∀ u ∈ S, degInto G S u = d ∧ G.degree u = d) : False := by
  by_cases hne : S = univ
  · subst hne
    obtain ⟨u₀, _⟩ := hS
    have hall : ∀ v : V, G.degree v = G.degree u₀ := fun v ↦
      (hdeg v (mem_univ v)).2.trans (hdeg u₀ (mem_univ u₀)).2.symm
    have hcc : colorClass G 1 u₀ = univ := by
      rw [colorClass_one_eq_filter_degree]
      exact filter_true_of_mem fun v _ ↦ hall v
    have hπ1 : colorPartition G 1 = {univ} := by
      ext C; simp only [mem_colorPartition_iff, mem_singleton]
      refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun h ↦ ⟨u₀, hcc.trans h.symm⟩⟩
      rw [← hv, ← hcc, colorClass_eq_iff, crColor_eq_refinementColoring,
        PaperLib.SimpleGraph.refinementColoring_one_const_eq_iff]
      exact hall v
    have hcp := card_colorPartition_eq hG (i := 1) hcard
    rw [hπ1, card_singleton] at hcp
    omega
  · exact not_degInto_eq_degree_of_isLongRefinement hG hS hne
      (fun u hu ↦ (hdeg u hu).1.trans (hdeg u hu).2.symm)

/-- Total vertex degree equals the sum of `degInto G C x` across `C ∈ colorPartition G r`. -/
theorem sum_degInto_colorPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (r : ℕ) (x : V) :
    ∑ C ∈ colorPartition G r, degInto G C x = G.degree x := by
  have huniv : (colorPartition G r).biUnion id = univ := by
    ext v; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
    exact ⟨colorClass G r v, colorClass_mem_colorPartition r v, self_mem_colorClass r v⟩
  have hpw : (colorPartition G r : Set (Finset V)).PairwiseDisjoint id :=
    fun _ h1 _ h2 hne ↦ disjoint_of_mem_colorPartition h1 h2 hne
  change ∑ C ∈ colorPartition G r, degInto G (id C) x = G.degree x
  rw [← degInto_biUnion _ _ hpw, huniv, degInto_univ]

/-- If all edges from `x` into classes of `colorPartition G r` outside `S ⊆ colorPartition G r`
are `0`, then `G.degree x = ∑ C ∈ S, degInto G C x`. -/
theorem degree_eq_sum_of_colorPartition_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} {S : Finset (Finset V)}
    (hS : S ⊆ colorPartition G r) {x : V}
    (hzero : ∀ C ∈ colorPartition G r, C ∉ S → degInto G C x = 0) :
    G.degree x = ∑ C ∈ S, degInto G C x := by
  rw [← sum_degInto_colorPartition G r x, ← sum_subset hS hzero]

/-- Stopping dichotomy for `IsSplitPair G r A B` (`1 ≤ r < |V|`) in a long-refinement graph:
either `r = 1` with `A ∪ B = univ` and distinct uniform vertex degrees on `A` vs `B`, or `2 ≤ r`
with `A ∪ B ≠ univ` and identical vertex degree across all of `A ∪ B`. -/
theorem isSplitPair_dichotomy {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsLongRefinement G) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r < Fintype.card V) {A B : Finset V} (hAB : IsSplitPair G r A B) :
    (r = 1 ∧ A ∪ B = univ ∧ ∀ u ∈ A, ∀ v ∈ B, G.degree u ≠ G.degree v) ∨
    (2 ≤ r ∧ A ∪ B ≠ univ ∧ ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, G.degree u = G.degree v) := by
  obtain ⟨hAm, hBm, hdisj, hC, hπ⟩ := splitClass_eq_union_of_isSplitPair hG hr hAB
  by_cases hr_eq1 : r = 1
  · subst hr_eq1; left
    have hC0 : splitClass hG 0 (by omega) ∈ colorPartition G 0 :=
      (splitClass_spec hG (i := 0) (by omega)).1
    obtain ⟨w, hw⟩ := mem_colorPartition_iff.1 hC0
    have hw_univ : colorClass G 0 w = univ := by
      ext x; simp only [mem_colorClass, mem_univ, iff_true]; rfl
    have huniv : A ∪ B = univ := hC.symm.trans (hw.symm.trans hw_univ)
    refine ⟨rfl, huniv, fun u hu v hv heq ↦ ?_⟩
    have hv_in_u : v ∈ colorClass G 1 u := by
      rw [colorClass_one_eq_filter_degree]; exact mem_filter.2 ⟨mem_univ v, heq.symm⟩
    rw [eq_colorClass_of_mem hAm hu] at hv_in_u
    exact disjoint_left.1 hdisj hv_in_u hv
  · right
    have hr2 : 2 ≤ r := by omega
    have hCm : A ∪ B ∈ colorPartition G (r - 1) := by rw [hπ]; exact mem_insert_self _ _
    have hne_univ : A ∪ B ≠ univ := by
      intro hu
      have hcp := card_colorPartition_eq hG (i := r - 1) (by omega)
      obtain ⟨D, hD, hDne⟩ := exists_mem_ne (by omega : 1 < (colorPartition G (r - 1)).card) (A ∪ B)
      obtain ⟨x, hx⟩ := nonempty_of_mem_colorPartition hD
      exact disjoint_left.1 (disjoint_of_mem_colorPartition hD hCm hDne) hx (hu ▸ mem_univ x)
    exact ⟨hr2, hne_univ, fun u hu v hv ↦
      degree_eq_of_mem_colorPartition (by omega) hCm hu hv⟩

/-- If `classDeg G C D = some d` and every vertex in `G` has degree at most `4`, then `d ≤ 4`. -/
theorem le_of_classDeg_of_maxDeg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hmax : ∀ v : V, G.degree v ≤ 4) {C D : Finset V} {d : ℕ}
    (h : classDeg G C D = some d) : d ≤ 4 := by
  obtain ⟨⟨u, hu⟩, f⟩ := classDeg_eq_some_iff.1 h
  have hle : degInto G D u ≤ G.degree u := by
    rw [degInto_eq_card_inter, ← G.card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  have := hmax u; have := f u hu; omega

/-- If `C₁, C₂` are disjoint and `classDeg G X C₁ = some d₁`, `classDeg G X C₂ = some d₂`, then
`d₁ + d₂ ≤ 4` under `max deg ≤ 4`. -/
theorem add_le_four_of_classDeg_disjoint {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hmax : ∀ v : V, G.degree v ≤ 4)
    {X C₁ C₂ : Finset V} {d₁ d₂ : ℕ} (hd : Disjoint C₁ C₂)
    (h1 : classDeg G X C₁ = some d₁) (h2 : classDeg G X C₂ = some d₂) :
    d₁ + d₂ ≤ 4 :=
  le_of_classDeg_of_maxDeg hmax (classDeg_union_right hd h1 h2)

/-! ### Universal `max deg ≤ 4` bounds on `LRTemplate` and `ValidLRTemplate` -/

/-- Number of `K_{2,2}` edges incident to pair `P_i` (`i : ℕ`). -/
@[expose] def LRTemplate.k22Count (T : LRTemplate) (i : ℕ) : ℕ :=
  ((range T.nP).filter (fun j ↦ T.k22 i j)).card

theorem LRTemplate.k22Count_eq_card (T : LRTemplate) (i : ℕ) :
    T.k22Count i = ((range T.nP).filter (fun j ↦ T.k22 i j)).card := rfl

/-- Number of singletons adjacent to pair `P_i` (`i : ℕ`). -/
@[expose] def LRTemplate.spCount (T : LRTemplate) (i : ℕ) : ℕ :=
  (univ.filter (fun s : Fin T.nS ↦ T.sp s i)).card

theorem LRTemplate.spCount_eq_card (T : LRTemplate) (i : ℕ) :
    T.spCount i = (univ.filter (fun s : Fin T.nS ↦ T.sp s i)).card := rfl

/-- Number of pairs adjacent to singleton `s : Fin T.nS`. -/
@[expose] def LRTemplate.singPairCount (T : LRTemplate) (s : Fin T.nS) : ℕ :=
  ((range T.nP).filter (fun i ↦ T.sp s i)).card

theorem LRTemplate.singPairCount_eq_card (T : LRTemplate) (s : Fin T.nS) :
    T.singPairCount s = ((range T.nP).filter (fun i ↦ T.sp s i)).card := rfl

/-- Number of singletons adjacent to singleton `s : Fin T.nS`. -/
@[expose] def LRTemplate.singSingCount (T : LRTemplate) (s : Fin T.nS) : ℕ :=
  (univ.filter (fun s' : Fin T.nS ↦ T.singEdge s s')).card

theorem LRTemplate.singSingCount_eq_card (T : LRTemplate) (s : Fin T.nS) :
    T.singSingCount s = (univ.filter (fun s' : Fin T.nS ↦ T.singEdge s s')).card := rfl

/-- Uniform degree value on `T.pSet i` (`i < T.nP`). -/
@[expose] def LRTemplate.pairDegVal (T : LRTemplate) (i : ℕ) : ℕ :=
  (T.intr i).toNat + (if 0 < i then 1 else 0) + (if i + 1 < T.nP then 1 else 0) +
    (if i = 0 then 2 else if i = T.a ∨ i = T.b then 1 else 0) +
    2 * T.k22Count i + T.spCount i

theorem LRTemplate.pairDegVal_eq_sum (T : LRTemplate) (i : ℕ) :
    T.pairDegVal i =
      (T.intr i).toNat + (if 0 < i then 1 else 0) + (if i + 1 < T.nP then 1 else 0) +
        (if i = 0 then 2 else if i = T.a ∨ i = T.b then 1 else 0) +
        2 * T.k22Count i + T.spCount i := rfl

theorem LRTemplate.degree_of_mem_pSet (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) {i : ℕ} (hi : i < T.nP) {x : LRVertex T} (hx : x ∈ T.pSet i) :
    T.toGraph.degree x = T.pairDegVal i := by
  obtain ⟨β, rfl⟩ := (T.mem_pSet_iff hi).1 hx
  rw [T.degree_pair ha hab hb]
  have hk : (univ.filter (fun j : Fin T.nP ↦ T.pairK22 ⟨i, hi⟩ j = true)).card = T.k22Count i := by
    dsimp [LRTemplate.k22Count]
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ mem_filter.2 ⟨mem_range.2 j.2, by
        simpa [LRTemplate.k22_eq_dite, hi, j.2] using (mem_filter.1 hj).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, mem_range.1 (mem_filter.1 hm).1⟩, mem_filter.2 ⟨mem_univ _, by
        have hm' := (mem_filter.1 hm).2
        have hlt := mem_range.1 (mem_filter.1 hm).1
        simpa [LRTemplate.k22_eq_dite, hi, hlt] using hm'⟩, rfl⟩)
  have hs : (univ.filter (fun s : Fin T.nS ↦ T.singPair s ⟨i, hi⟩ = true)).card = T.spCount i := by
    dsimp [LRTemplate.spCount]; congr 1; ext s; simp [LRTemplate.sp_eq_dite, hi]
  have hint : T.internalEdge ⟨i, hi⟩ = T.intr i := by simp [LRTemplate.intr_eq_dite, hi]
  rw [hk, hs, hint]; rfl

theorem LRTemplate.degree_sing_eq (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (s : Fin T.nS) :
    T.toGraph.degree (.inr s) = 2 * T.singPairCount s + T.singSingCount s := by
  rw [T.degree_sing ha hab]
  congr 2
  dsimp [LRTemplate.singPairCount]
  refine Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ mem_filter.2 ⟨mem_range.2 j.2, by
      simpa [LRTemplate.sp_eq_dite, j.2] using (mem_filter.1 hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, mem_range.1 (mem_filter.1 hm).1⟩, mem_filter.2 ⟨mem_univ _, by
      have hm' := (mem_filter.1 hm).2
      have hlt := mem_range.1 (mem_filter.1 hm).1
      simpa [LRTemplate.sp_eq_dite, hlt] using hm'⟩, rfl⟩)

theorem LRTemplate.k22Count_eq_zero_iff (T : LRTemplate) (i : ℕ) :
    T.k22Count i = 0 ↔ ∀ j, T.k22 i j = false := by
  dsimp [LRTemplate.k22Count]
  rw [card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ by simp [h j]⟩
  by_cases hj : j < T.nP
  · simpa using h (mem_range.2 hj)
  · simp [LRTemplate.k22_eq_dite, hj]

theorem LRTemplate.spCount_eq_zero_iff (T : LRTemplate) (i : ℕ) :
    T.spCount i = 0 ↔ ∀ s : Fin T.nS, T.sp s i = false := by
  dsimp [LRTemplate.spCount]
  rw [card_eq_zero, filter_eq_empty_iff]
  exact ⟨fun h s ↦ by simpa using h (mem_univ s), fun h s _ ↦ by simp [h s]⟩

theorem LRTemplate.singPairCount_eq_zero_iff (T : LRTemplate) (s : Fin T.nS) :
    T.singPairCount s = 0 ↔ ∀ i, T.sp s i = false := by
  dsimp [LRTemplate.singPairCount]
  rw [card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  by_cases hi : i < T.nP
  · simpa using h (mem_range.2 hi)
  · simp [LRTemplate.sp_eq_dite, hi]

theorem LRTemplate.singSingCount_eq_zero_iff (T : LRTemplate) (s : Fin T.nS) :
    T.singSingCount s = 0 ↔ ∀ s' : Fin T.nS, T.singEdge s s' = false := by
  dsimp [LRTemplate.singSingCount]
  rw [card_eq_zero, filter_eq_empty_iff]
  exact ⟨fun h s' ↦ by simpa using h (mem_univ s'), fun h s' _ ↦ by simp [h s']⟩

theorem LRTemplate.one_le_k22Count_of_k22 (T : LRTemplate) {i j : ℕ}
    (hk : T.k22 i j = true) : 1 ≤ T.k22Count i ∧ i < T.nP ∧ j < T.nP := by
  by_cases hij : i < T.nP ∧ j < T.nP
  · refine ⟨card_pos.2 ⟨j, mem_filter.2 ⟨mem_range.2 hij.2, hk⟩⟩, hij.1, hij.2⟩
  · simp [LRTemplate.k22_eq_dite, hij] at hk

theorem LRTemplate.one_le_spCount_of_sp (T : LRTemplate) {s : Fin T.nS} {i : ℕ}
    (hs : T.sp s i = true) : 1 ≤ T.spCount i ∧ i < T.nP := by
  by_cases hi : i < T.nP
  · exact ⟨card_pos.2 ⟨s, mem_filter.2 ⟨mem_univ s, hs⟩⟩, hi⟩
  · simp [LRTemplate.sp_eq_dite, hi] at hs

theorem LRTemplate.eq_of_spCount_eq_one (T : LRTemplate) {i : ℕ} (hc : T.spCount i = 1)
    {s₁ s₂ : Fin T.nS} (h1 : T.sp s₁ i = true) (h2 : T.sp s₂ i = true) : s₁ = s₂ := by
  by_contra hne
  have hsub : ({s₁, s₂} : Finset (Fin T.nS)) ⊆ univ.filter (fun s ↦ T.sp s i) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx'
    · exact mem_filter.2 ⟨mem_univ _, h1⟩
    · rw [mem_singleton.1 hx']; exact mem_filter.2 ⟨mem_univ _, h2⟩
  have hle := card_le_card hsub
  rw [card_pair hne] at hle
  dsimp [LRTemplate.spCount] at hc
  omega

theorem LRTemplate.two_le_k22Count_of_ne (T : LRTemplate) {i j₁ j₂ : ℕ} (hne : j₁ ≠ j₂)
    (h1 : T.k22 i j₁ = true) (h2 : T.k22 i j₂ = true) : 2 ≤ T.k22Count i := by
  have hj1 := (T.one_le_k22Count_of_k22 h1).2.2
  have hj2 := (T.one_le_k22Count_of_k22 h2).2.2
  have hsub : ({j₁, j₂} : Finset ℕ) ⊆ (range T.nP).filter (fun j ↦ T.k22 i j) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx'
    · exact mem_filter.2 ⟨mem_range.2 hj1, h1⟩
    · rw [mem_singleton.1 hx']; exact mem_filter.2 ⟨mem_range.2 hj2, h2⟩
  have hc := card_le_card hsub
  rwa [card_pair hne] at hc

theorem LRTemplate.two_le_singPairCount_of_ne (T : LRTemplate) {s : Fin T.nS} {i₁ i₂ : ℕ}
    (hne : i₁ ≠ i₂) (h1 : T.sp s i₁ = true) (h2 : T.sp s i₂ = true) :
    2 ≤ T.singPairCount s := by
  have hi1 := (T.one_le_spCount_of_sp h1).2
  have hi2 := (T.one_le_spCount_of_sp h2).2
  have hsub : ({i₁, i₂} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s i) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx'
    · exact mem_filter.2 ⟨mem_range.2 hi1, h1⟩
    · rw [mem_singleton.1 hx']; exact mem_filter.2 ⟨mem_range.2 hi2, h2⟩
  have hc := card_le_card hsub
  rwa [card_pair hne] at hc

section MaxFourValidBounds

variable {T : LRTemplate} (hT : ValidLRTemplate T) (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hT in
/-- Connectivity exclusion for isolated singleton subsets: no singleton `s_bad ∉ S_keep` can have
`0` edges to all pairs and `0` edges to `S_keep`. -/
theorem ValidLRTemplate.not_isolated_sing_set {S_keep : Finset (Fin T.nS)} {s_bad : Fin T.nS}
    (hbad : s_bad ∉ S_keep)
    (hsp : ∀ s : Fin T.nS, s ∉ S_keep → ∀ i < T.nP, T.sp s i = false)
    (hse : ∀ s ∈ S_keep, ∀ s' : Fin T.nS, s' ∉ S_keep → T.singEdge s s' = false) :
    False := by
  classical
  let S : Finset (LRVertex T) := univ.filter (fun v ↦ match v with
    | .inl _ => True
    | .inr s => s ∈ S_keep)
  have hSne : S.Nonempty :=
    ⟨.inl (⟨0, by have := hT.hnP4; omega⟩, false), by simp [S]⟩
  have hS_ne_univ : S ≠ univ := fun e ↦ by
    have hm : (.inr s_bad : LRVertex T) ∈ S := e ▸ mem_univ _
    simp [S, hbad] at hm
  refine not_closed_subset_of_isLongRefinement hT.isLR hSne hS_ne_univ fun u hu w hadj ↦ ?_
  rcases w with ⟨j, β'⟩ | s'
  · simp [S]
  · by_cases hs' : s' ∈ S_keep
    · simp [S, hs']
    · exfalso
      rw [T.toGraph_adj_iff hT.ha2 hT.hab] at hadj
      rcases u with ⟨i, β⟩ | s
      · simp only [LRTemplate.adjBool_eq_match] at hadj
        have h1 := hsp s' hs' i.1 i.2
        simp [LRTemplate.sp_eq_dite, i.2, hadj] at h1
      · simp only [S, mem_filter, mem_univ, true_and] at hu
        simp only [LRTemplate.adjBool_eq_match] at hadj
        rw [hse s hu s' hs'] at hadj
        cases hadj

include hT in
theorem ValidLRTemplate.nS_eq_zero_of_sp_false
    (hsp : ∀ (s : Fin T.nS) (i : ℕ), i < T.nP → T.sp s i = false) : T.nS = 0 := by
  by_contra hne
  exact hT.not_isolated_sing_set (S_keep := ∅) (s_bad := ⟨0, Nat.pos_of_ne_zero hne⟩)
    (notMem_empty _) (fun s _ i hi ↦ hsp s i hi) (fun _ hm ↦ absurd hm (notMem_empty _))

include hT in
theorem ValidLRTemplate.nS_eq_one_of_unique_sing (s₀ : Fin T.nS)
    (hsp : ∀ (s : Fin T.nS), s ≠ s₀ → ∀ i < T.nP, T.sp s i = false)
    (hse : ∀ (s' : Fin T.nS), s' ≠ s₀ → T.singEdge s₀ s' = false) : T.nS = 1 := by
  by_contra hne
  have hpos := Fin.pos s₀
  have hgt1 : 1 < T.nS := by omega
  obtain ⟨s_bad, hs_ne⟩ : ∃ s_bad : Fin T.nS, s_bad ≠ s₀ := by
    by_cases h0 : s₀.1 = 0
    · exact ⟨⟨1, hgt1⟩, fun e ↦ by have := congrArg Fin.val e; simp [h0] at this⟩
    · exact ⟨⟨0, by omega⟩, fun e ↦ h0 (congrArg Fin.val e).symm⟩
  exact hT.not_isolated_sing_set (S_keep := {s₀}) (mem_singleton.not.2 hs_ne)
    (fun s hs i hi ↦ hsp s (mem_singleton.not.1 hs) i hi)
    (fun s hs s' hs' ↦ mem_singleton.1 hs ▸ hse s' (mem_singleton.not.1 hs'))

include hT hmax in
theorem ValidLRTemplate.pairDegVal_le_four {i : ℕ} (hi : i < T.nP) :
    T.pairDegVal i ≤ 4 := by
  obtain ⟨x, hx⟩ := T.pSet_nonempty hi
  rw [← T.degree_of_mem_pSet hT.ha2 hT.hab hT.hb_lt hi hx]
  exact hmax x

include hT hmax in
theorem ValidLRTemplate.k22Count_le_one (i : ℕ) : T.k22Count i ≤ 1 := by
  by_cases hi : i < T.nP
  · have hle := hT.pairDegVal_le_four hmax hi
    have hnP := hT.hnP4
    dsimp [LRTemplate.pairDegVal] at hle
    split_ifs at hle <;> omega
  · rw [(T.k22Count_eq_zero_iff i).2 (fun j ↦ by simp [LRTemplate.k22_eq_dite, hi])]; decide

include hT hmax in
theorem ValidLRTemplate.k22_unique {i j₁ j₂ : ℕ}
    (h1 : T.k22 i j₁ = true) (h2 : T.k22 i j₂ = true) : j₁ = j₂ := by
  by_contra hne
  have := T.two_le_k22Count_of_ne hne h1 h2
  have := hT.k22Count_le_one hmax i
  omega

include hT hmax in
theorem ValidLRTemplate.k22_zero_at_zero (j : ℕ) :
    T.k22 0 j = false ∧ T.k22 j 0 = false := by
  have hle := hT.pairDegVal_le_four hmax (i := 0) (by have := hT.hnP4; omega)
  have hnP := hT.hnP4
  dsimp [LRTemplate.pairDegVal] at hle
  have hk0 : T.k22Count 0 = 0 := by split_ifs at hle <;> omega
  have hz := (T.k22Count_eq_zero_iff 0).1 hk0 j
  exact ⟨hz, (T.k22_symm j 0).trans hz⟩

include hT hmax in
theorem ValidLRTemplate.k22_zero_at_a (j : ℕ) :
    T.k22 T.a j = false ∧ T.k22 j T.a = false := by
  have hle := hT.pairDegVal_le_four hmax hT.ha_lt
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  dsimp [LRTemplate.pairDegVal] at hle
  have hk0 : T.k22Count T.a = 0 := by split_ifs at hle <;> omega
  have hz := (T.k22Count_eq_zero_iff T.a).1 hk0 j
  exact ⟨hz, (T.k22_symm j T.a).trans hz⟩

include hT hmax in
theorem ValidLRTemplate.k22_zero_at_b_of_ell_pos (hell : 0 < T.ell) (j : ℕ) :
    T.k22 T.b j = false ∧ T.k22 j T.b = false := by
  have hle := hT.pairDegVal_le_four hmax hT.hb_lt
  have ha2 := hT.ha2; have hab := hT.hab
  have hb1 : T.b + 1 < T.nP := by simp only [LRTemplate.ell_eq_sub] at hell; omega
  dsimp [LRTemplate.pairDegVal] at hle
  have hk0 : T.k22Count T.b = 0 := by split_ifs at hle <;> omega
  have hz := (T.k22Count_eq_zero_iff T.b).1 hk0 j
  exact ⟨hz, (T.k22_symm j T.b).trans hz⟩

include hT hmax in
theorem ValidLRTemplate.interior_of_k22_eq_true {i j : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < T.nP)
    (hk : T.k22 i j = true) :
    T.intr i = false ∧ (∀ s : Fin T.nS, T.sp s i = false) ∧
    i ≠ T.a ∧ i ≠ T.b ∧ T.pairDegVal i = 4 := by
  have hle := hT.pairDegVal_le_four hmax (by omega : i < T.nP)
  have hk1 : 1 ≤ T.k22Count i := (T.one_le_k22Count_of_k22 hk).1
  have hk_le : T.k22Count i ≤ 1 := hT.k22Count_le_one hmax i
  have hke : T.k22Count i = 1 := by omega
  have hna : i ≠ T.a := fun e ↦ by rw [e, (hT.k22_zero_at_a hmax j).1] at hk; cases hk
  have hnb : i ≠ T.b := fun e ↦ by
    have hl : 0 < T.ell := by simp only [LRTemplate.ell_eq_sub]; omega
    rw [e, (hT.k22_zero_at_b_of_ell_pos hmax hl j).1] at hk; cases hk
  have hi_ne0 : i ≠ 0 := by omega
  have his : (T.intr i).toNat + T.spCount i = 0 ∧ T.pairDegVal i = 4 := by
    dsimp [LRTemplate.pairDegVal] at hle ⊢
    simp only [hi0, hi1, ↓reduceIte, hi_ne0, hna, hnb, or_self, hke] at hle ⊢
    omega
  exact ⟨by cases h : T.intr i <;> simp [h] at his ⊢,
    (T.spCount_eq_zero_iff i).1 (by omega), hna, hnb, his.2⟩

include hT hmax in
theorem ValidLRTemplate.singPairCount_le_two (s : Fin T.nS) :
    T.singPairCount s ≤ 2 := by
  have h := hmax (.inr s)
  rw [T.degree_sing_eq hT.ha2 hT.hab s] at h
  omega

include hT hmax in
theorem ValidLRTemplate.sing_full_of_two_pairs {s : Fin T.nS} {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂)
    (h1 : T.sp s i₁ = true) (h2 : T.sp s i₂ = true) :
    T.toGraph.degree (.inr s) = 4 ∧
    (∀ i, i ≠ i₁ → i ≠ i₂ → T.sp s i = false) ∧
    (∀ s' : Fin T.nS, T.singEdge s s' = false) := by
  have hge2 := T.two_le_singPairCount_of_ne hne h1 h2
  have hdeg_le := hmax (.inr s)
  rw [T.degree_sing_eq hT.ha2 hT.hab s] at hdeg_le
  have hc2 : T.singPairCount s = 2 := by omega
  have hss0 : T.singSingCount s = 0 := by omega
  refine ⟨by rw [T.degree_sing_eq hT.ha2 hT.hab s, hc2, hss0], fun i hn1 hn2 ↦ ?_,
    (T.singSingCount_eq_zero_iff s).1 hss0⟩
  by_cases hi : i < T.nP
  · by_contra hsp_t
    have ht : T.sp s i = true := by cases b : T.sp s i <;> simp_all
    have hi1 := (T.one_le_spCount_of_sp h1).2
    have hi2 := (T.one_le_spCount_of_sp h2).2
    have hsub : ({i₁, i₂, i} : Finset ℕ) ⊆ (range T.nP).filter (fun m ↦ T.sp s m) := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx'
      · exact mem_filter.2 ⟨mem_range.2 hi1, h1⟩
      · rcases mem_insert.1 hx' with rfl | hx''
        · exact mem_filter.2 ⟨mem_range.2 hi2, h2⟩
        · rw [mem_singleton.1 hx'']; exact mem_filter.2 ⟨mem_range.2 hi, ht⟩
    have h3 : ({i₁, i₂, i} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [hne, hn1.symm]), card_pair hn2.symm]
    have hle3 := card_le_card hsub
    dsimp [LRTemplate.singPairCount] at hc2
    omega
  · simp [LRTemplate.sp_eq_dite, hi]

include hT hmax in
/-- Under `max deg ≤ 4`, if every singleton adjacent to one pair is also adjacent to a second
distinct pair, then it is impossible for *all* pairs `P_0, ..., P_{nP - 1}` to have degree `4`
(otherwise the pairs together with pair-attached singletons form a nonempty `4`-regular closed set,
violating `not_degInto_eq_const_of_isLongRefinement`). -/
theorem ValidLRTemplate.not_all_pairs_deg_four
    (hsp2 : ∀ (s : Fin T.nS) (i : ℕ), i < T.nP → T.sp s i = true →
      ∃ j < T.nP, j ≠ i ∧ T.sp s j = true)
    (hall : ∀ i < T.nP, T.pairDegVal i = 4) : False := by
  classical
  let S : Finset (LRVertex T) := univ.filter (fun v ↦ match v with
    | .inl _ => True
    | .inr s => ∃ i < T.nP, T.sp s i = true)
  have hSne : S.Nonempty :=
    ⟨.inl (⟨0, by have := hT.hnP4; omega⟩, false), by simp [S]⟩
  refine not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1 hSne (d := 4) fun u hu ↦ ?_
  have hdeg_and_cl : T.toGraph.degree u = 4 ∧ ∀ w, T.toGraph.Adj u w → w ∈ S := by
    rcases u with ⟨i, β⟩ | s
    · have hx : (.inl (i, β) : LRVertex T) ∈ T.pSet i.1 := by
        cases β <;> simp [LRTemplate.pSet_eq_dite, i.2, LRTemplate.pairSet_eq_pair]
      refine ⟨(T.degree_of_mem_pSet hT.ha2 hT.hab hT.hb_lt i.2 hx).trans (hall i.1 i.2),
        fun w hadj ↦ ?_⟩
      rcases w with ⟨j, β'⟩ | s'
      · simp [S]
      · rw [T.toGraph_adj_iff hT.ha2 hT.hab] at hadj
        simp only [LRTemplate.adjBool_eq_match] at hadj
        have hsp_t : T.sp s' i.1 = true := by simp [LRTemplate.sp_eq_dite, i.2, hadj]
        simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨i.1, i.2, hsp_t⟩
    · simp only [S, mem_filter, mem_univ, true_and] at hu
      obtain ⟨i, hi, hspi⟩ := hu
      obtain ⟨j, _, hji, hspj⟩ := hsp2 s i hi hspi
      obtain ⟨hds, _, hse0⟩ := hT.sing_full_of_two_pairs hmax hji.symm hspi hspj
      refine ⟨hds, fun w hadj ↦ ?_⟩
      rcases w with ⟨j', β'⟩ | s'
      · simp [S]
      · exfalso
        rw [T.toGraph_adj_iff hT.ha2 hT.hab] at hadj
        simp only [LRTemplate.adjBool_eq_match] at hadj
        rw [hse0 s'] at hadj; cases hadj
  have hinter : T.toGraph.neighborFinset u ∩ S = T.toGraph.neighborFinset u :=
    inter_eq_left.2 fun w hw ↦ hdeg_and_cl.2 w ((T.toGraph.mem_neighborFinset u w).1 hw)
  exact ⟨by rw [degInto_eq_card_inter, hinter,
    T.toGraph.card_neighborFinset_eq_degree]; exact hdeg_and_cl.1,
    hdeg_and_cl.1⟩

include hT hmax in
/-- At `h = 0 < T.ell`, `c4 0` and `c4 1` always have `k22 = false` and `classDeg = some 1`. -/
theorem ValidLRTemplate.c4_zero_consec (hell : 0 < T.ell) :
    T.k22 T.a (T.b + 1) = false ∧
    T.k22 (T.a - 1) T.b = false ∧
    classDeg T.toGraph (T.c4 0) (T.c4 1) = some 1 ∧
    classDeg T.toGraph (T.c4 1) (T.c4 0) = some 1 := by
  have hl42 : T.l42 = T.ell := hT.first_symmetry_end.2.1
  have hka : T.k22 T.a (T.b + 1) = false := (hT.k22_zero_at_a hmax (T.b + 1)).1
  have hkb : T.k22 (T.a - 1) T.b = false :=
    (hT.first_symmetry.2 0 (hl42 ▸ hell)).symm.trans hka
  obtain ⟨_, g1, g2, _⟩ := hT.first_symmetry_neighbours.1 0 (hl42 ▸ hell)
  simp only [Nat.sub_zero, hka, Bool.toNat_false, mul_zero, add_zero] at g1 g2
  exact ⟨hka, hkb, g1, g2⟩

include hT hmax in
/-- Under `max deg ≤ 4`, no *non-singleton* class `C` (`2 ≤ C.card`) in `π^{p - h - 2}` outside
the consecutive neighbors of `c4 h` can have `classDeg C (c4 h) = some 4`, so every such class has
`(some 0, some 0)` attachment with `c4 h`. -/
theorem ValidLRTemplate.c4_non_singleton_zero {h : ℕ} (hh : h < T.ell)
    {C : Finset (LRVertex T)} (hC : C ∈ colorPartition T.toGraph (pairRound hT.isLR - h - 2))
    (hcard2 : 2 ≤ C.card)
    (hn0 : C ≠ if h = 0 then T.pSet 0 else T.c4 (h - 1))
    (hn1 : C ≠ T.c4 h) (hn2 : C ≠ T.c4 (h + 1))
    (hn_mid : ¬ (h = 0 ∧ T.b = T.a + 2 ∧ C = T.pSet (T.a + 1))) :
    classDeg T.toGraph (T.c4 h) C = some 0 ∧ classDeg T.toGraph C (T.c4 h) = some 0 := by
  have hl42 : T.l42 = T.ell := hT.first_symmetry_end.2.1
  have hh' : h < T.l42 := hl42 ▸ hh
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  have hle_la : T.ell ≤ T.a := hT.first_symmetry_end.1
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hfn1, hfn2⟩ := hT.first_symmetry_neighbours
  rcases hfn2 h hh' C hC hn0 hn1 hn2 hn_mid with h0 | ⟨gC, rC⟩
  · exact h0
  · exfalso
    have hπ := (hT.first_symmetry.1 (h + 1) (hl42 ▸ hh)).2.2.2
    rw [show pairRound hT.isLR - (h + 1) - 1 = pairRound hT.isLR - h - 2 by
      have := (hT.first_symmetry.1 (h + 1) (hl42 ▸ hh)).1; omega] at hπ
    rw [hπ] at hC
    simp only [mem_union, mem_image, mem_univ, true_and, mem_Iic, mem_filter, mem_range] at hC
    rcases hC with (⟨s, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨u, ⟨hu, hcond⟩, rfl⟩
    · rw [T.card_singSet] at hcard2; omega
    · have hj_lt : j < h + 1 := by
        have hne : j ≠ h + 1 := fun e ↦ hn2 (e ▸ rfl); omega
      have hcard4 : (T.c4 j).card = 4 := by
        simp only [LRTemplate.c4_eq_union]
        rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)]
      rw [hcard4] at gC
      have hdisj : Disjoint (T.c4 j) (T.c4 (h + 1)) := by
        simp only [LRTemplate.c4_eq_union]
        exact disjoint_union_left.2
          ⟨disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩,
           disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩
      have g_next := (hfn1 h hh').2.1
      have hle4 := add_le_four_of_classDeg_disjoint hmax hdisj gC g_next
      omega
    · have hnu0 : ¬ (h = 0 ∧ u = 0) := fun ⟨eh, eu⟩ ↦ hn0 (by simp [eh, eu])
      have hnu_mid : ¬ (h = 0 ∧ u = T.a + 1) := fun ⟨eh, eu⟩ ↦
        hn_mid ⟨eh, by omega, eu ▸ rfl⟩
      have hdisj_c4 : Disjoint (T.pSet (T.a - h)) (T.pSet (T.b + h)) :=
        T.pSet_disjoint (by omega)
      have gu1 := T.classDeg_pSet_k22 ha2 hab (i := u) (j := T.a - h)
        hu (by omega) (by omega) (by omega) (by omega)
      have gu2 := T.classDeg_pSet_k22 ha2 hab (i := u) (j := T.b + h)
        hu (by omega) (by omega) (by omega) (by omega)
      have gu := classDeg_union_right hdisj_c4 gu1 gu2
      change classDeg T.toGraph (T.pSet u) (T.c4 h) = _ at gu
      have heq4 : 2 * (T.k22 u (T.a - h)).toNat + 2 * (T.k22 u (T.b + h)).toNat = 4 :=
        Option.some.inj (gu.symm.trans rC)
      have hk1 : T.k22 u (T.a - h) = true := by
        cases b1 : T.k22 u (T.a - h) <;> cases b2 : T.k22 u (T.b + h) <;> simp [b1, b2] at heq4 ⊢
      have hk2 : T.k22 u (T.b + h) = true := by
        cases b1 : T.k22 u (T.a - h) <;> cases b2 : T.k22 u (T.b + h) <;> simp [b1, b2] at heq4 ⊢
      have := hT.k22_unique hmax hk1 hk2
      omega

end MaxFourValidBounds

/-! ### `StandardEndData` under `max deg ≤ 4`: Corollary 4.12, Lemma 4.10, Observations 5.2 & 5.3 -/

section StandardMax4

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

include hmax in
/-- Under `max deg ≤ 4`, consecutive `6`-classes `c6 h` and `c6 (h + 1)` (`h < E.lp`) always have
`k22 (c + h) (nP - 2 - h) = false` and `classDeg = some 1`, and *every* external class `C`
(including singletons!) outside the consecutive neighbors (and `M_1` at `h = 0, t = 1`) has
`(some 0, some 0)` attachment with `c6 h`. -/
theorem StandardEndData.c6_consec_max4 {h : ℕ} (hh : h < E.lp) :
    T.k22 (E.c + h) (T.nP - 2 - h) = false ∧
    classDeg T.toGraph (T.c6 E.d E.c h) (T.c6 E.d E.c (h + 1)) = some 1 ∧
    classDeg T.toGraph (T.c6 E.d E.c (h + 1)) (T.c6 E.d E.c h) = some 1 ∧
    (∀ C ∈ colorPartition T.toGraph (E.q - h - 2),
      C ≠ T.c6 E.d E.c (h + 1) → C ≠ T.c6 E.d E.c h →
      (h = 0 → E.t = 1 → ∀ sq, E.singQ = some sq → C ≠ T.pSet (E.c - 1) ∪ T.singSet sq) →
      (0 < h → C ≠ T.c6 E.d E.c (h - 1)) →
      classDeg T.toGraph (T.c6 E.d E.c h) C = some 0 ∧
      classDeg T.toGraph C (T.c6 E.d E.c h) = some 0) := by
  obtain ⟨⟨_, g1, g2⟩, _, htriv⟩ := E.second_symmetry_neighbours h hh
  have hle4 := le_of_classDeg_of_maxDeg hmax g1
  have hk_f : T.k22 (E.c + h) (T.nP - 2 - h) = false := by
    cases b : T.k22 (E.c + h) (T.nP - 2 - h) <;> simp [b] at hle4 ⊢
  refine ⟨hk_f, by simpa [hk_f] using g1, by simpa [hk_f] using g2,
    fun C hC hn1 hn2 hnM hn_prev ↦ ?_⟩
  rcases htriv C hC hn1 hn2 hnM hn_prev with h0 | ⟨_, r6⟩
  · exact h0
  · exfalso; have := le_of_classDeg_of_maxDeg hmax r6; omega

include E hmax in
/-- In `StandardEndData` under `max deg ≤ 4`, *every* `h < T.ell` satisfies
`k22 (a - h - 1) (b + h) = false`, `k22 (a - h) (b + h + 1) = false`, and `classDeg = some 1`
between `c4 h` and `c4 (h + 1)`. -/
theorem StandardEndData.c4_all_consec_false {h : ℕ} (hh : h < T.ell) :
    T.k22 (T.a - h - 1) (T.b + h) = false ∧
    T.k22 (T.a - h) (T.b + h + 1) = false ∧
    classDeg T.toGraph (T.c4 h) (T.c4 (h + 1)) = some 1 ∧
    classDeg T.toGraph (T.c4 (h + 1)) (T.c4 h) = some 1 := by
  by_cases hh0 : h = 0
  · subst hh0
    obtain ⟨hka, hkb, g1, g2⟩ := hT.c4_zero_consec hmax hh
    exact ⟨hkb, hka, g1, g2⟩
  · have hl_le_d : T.ell ≤ E.d := E.value_of_d.1
    have hlp_ge : T.ell - 1 ≤ E.lp := le_min (by omega) (by omega)
    have hj_lt : T.ell - 1 - h < E.lp := by omega
    have hca : E.c + T.ell = T.a := by have := E.hc_eq; have := hT.first_symmetry_end.1; omega
    have hbl : T.b + T.ell = T.nP - 1 := by
      have := hT.hb_lt; simp only [LRTemplate.ell_eq_sub]; omega
    have hl42 : T.l42 = T.ell := hT.first_symmetry_end.2.1
    have hk_c := (E.c6_consec_max4 hmax hj_lt).1
    have hk2 : T.k22 (T.a - h) (T.b + h + 1) = false := by
      have e1 : E.c + (T.ell - 1 - h) = T.a - h - 1 := by omega
      have e2 : T.nP - 2 - (T.ell - 1 - h) = T.b + h := by omega
      rw [e1, e2] at hk_c
      exact (hT.first_symmetry.2 h (hl42 ▸ hh)).trans hk_c
    have hk1 : T.k22 (T.a - h - 1) (T.b + h) = false :=
      (hT.first_symmetry.2 h (hl42 ▸ hh)).symm.trans hk2
    obtain ⟨_, g1, g2, _⟩ := hT.first_symmetry_neighbours.1 h (hl42 ▸ hh)
    exact ⟨hk1, hk2, by simpa [hk2] using g1, by simpa [hk2] using g2⟩

include hmax in
/-- Under `max deg ≤ 4`, when `E.singQ = some sq` (`t = 1`), the `3`-class
`M_1 = P_{c - 1} ∪ {sq}` has `(some 0, some 0)` attachment with every *non-singleton* class `C`
(`2 ≤ C.card`) in `π^{q - 1} \ {M_1, c6 0}`. -/
theorem StandardEndData.mt_non_singleton_zero {sq : Fin T.nS} (hsq : E.singQ = some sq)
    {C : Finset (LRVertex T)} (hC : C ∈ colorPartition T.toGraph (E.q - 1))
    (hcard2 : 2 ≤ C.card) (hnM : C ≠ T.pSet (E.c - 1) ∪ T.singSet sq)
    (hnc6 : C ≠ T.c6 E.d E.c 0) :
    classDeg T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) C = some 0 ∧
    classDeg T.toGraph C (T.pSet (E.c - 1) ∪ T.singSet sq) = some 0 := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hspec := E.ht1_spec sq hsq
  have ht1 : E.t = 1 := hspec.1
  have hdc : E.d + 1 = E.c := by have := E.hd_eq; have := E.hd_pos; omega
  have hca : E.c + T.ell = T.a := by have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  rcases hspec.2.2.2.2.2.2.2.2.2.2 C hC hnM hnc6 with h0 | ⟨gC, rC⟩
  · exact h0
  · exfalso
    have gc6 := hspec.2.2.2.2.2.2.2.2.2.1
    have hMc6_in : T.c6 E.d E.c 0 ∈ colorPartition T.toGraph (E.q - 1) := by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <| mem_singleton_self _
    have hdisj_Cc6 : Disjoint C (T.c6 E.d E.c 0) :=
      disjoint_of_mem_colorPartition hC hMc6_in hnc6
    have hle4 := add_le_four_of_classDeg_disjoint hmax hdisj_Cc6 gC gc6
    have hcard_eq2 : C.card = 2 := by omega
    have hC' := hC; rw [E.partition_q_pred] at hC'
    simp only [hsq, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_range,
      mem_singleton] at hC'
    rcases hC' with (((⟨s, _, rfl⟩ | ⟨j, hj, rfl⟩) | rfl) | ⟨u, ⟨hu, hcond⟩, rfl⟩) | hM
    · rw [T.card_singSet] at hcard_eq2; omega
    · have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
      simp only [LRTemplate.c4_eq_union] at hcard_eq2
      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
        T.card_pSet (by omega), T.card_pSet (by omega)] at hcard_eq2
      omega
    · exact hnc6 rfl
    · have gu_M : classDeg T.toGraph (T.pSet u) (T.pSet (E.c - 1) ∪ T.singSet sq) =
          some (2 * (T.k22 u (E.c - 1)).toNat + (T.sp sq u).toNat) :=
        classDeg_union_right (T.pSet_disjoint_singSet _ _)
          (T.classDeg_pSet_k22 ha2 hab hu (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_singSet ha2 hab hu sq).1
      have he3 : 2 * (T.k22 u (E.c - 1)).toNat + (T.sp sq u).toNat = 3 :=
        Option.some.inj (gu_M.symm.trans rC)
      have hku : T.k22 u (E.c - 1) = true := by
        cases b1 : T.k22 u (E.c - 1) <;> cases b2 : T.sp sq u <;> simp [b1, b2] at he3 ⊢
      have hspu : T.sp sq u = true := by
        cases b1 : T.k22 u (E.c - 1) <;> cases b2 : T.sp sq u <;> simp [b1, b2] at he3 ⊢
      by_cases hu0 : u = 0
      · subst hu0; rw [(hT.k22_zero_at_zero hmax _).1] at hku; cases hku
      · have hsp_f := (hT.interior_of_k22_eq_true hmax (by omega) (by omega) hku).2.1 sq
        rw [hsp_f] at hspu; cases hspu
    · split at hM
      · simp at hM
      · simp_all

include hmax in
/-- **Observation 5.2** (`degree-middle6`, `main.tex:913-915`): for `1 ≤ h < E.lp`, every vertex
of `c6 h = P_{d - 1 - h} ∪ P_{c + h} ∪ P_{nP - 1 - h}` has degree `2 + (T.intr (c + h)).toNat`
(`2` or `3`), with `1` edge into `c6 (h - 1)`, `1` edge into `c6 (h + 1)`, `(intr (c + h)).toNat`
internal edge, `intr (d - 1 - h) = intr (c + h) = intr (nP - 1 - h)`, and `0` `K_{2,2}` or
singleton edges on all three pairs. -/
theorem StandardEndData.obs_degree_middle6 {h : ℕ} (hh0 : 0 < h) (hh : h < E.lp) :
    let v := (T.intr (E.c + h)).toNat
    classDeg T.toGraph (T.c6 E.d E.c h) (T.c6 E.d E.c h) = some v ∧
    (∀ x ∈ T.c6 E.d E.c h, T.toGraph.degree x = 2 + v) ∧
    T.intr (E.d - 1 - h) = T.intr (E.c + h) ∧
    T.intr (T.nP - 1 - h) = T.intr (E.c + h) ∧
    T.k22Count (E.d - 1 - h) = 0 ∧ T.k22Count (E.c + h) = 0 ∧
    T.k22Count (T.nP - 1 - h) = 0 ∧
    T.spCount (E.d - 1 - h) = 0 ∧ T.spCount (E.c + h) = 0 ∧
    T.spCount (T.nP - 1 - h) = 0 := by
  dsimp only []
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hlp : E.lp ≤ T.ell ∧ E.lp ≤ E.d - 1 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hca : E.c + T.ell = T.a := by have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hdc : E.d + E.t = E.c := by have := E.hd_eq; have := E.hd_pos; have := E.ht; omega
  obtain ⟨_, g_next, _, htriv⟩ := E.c6_consec_max4 hmax hh
  obtain ⟨_, _, g_prev_raw, _⟩ := E.c6_consec_max4 hmax (h := h - 1) (by omega)
  have g_prev : classDeg T.toGraph (T.c6 E.d E.c h) (T.c6 E.d E.c (h - 1)) = some 1 := by
    simpa [show h - 1 + 1 = h by omega] using g_prev_raw
  obtain ⟨_, ⟨s, hs_mem, g_self⟩, _⟩ := E.second_symmetry_neighbours h hh
  have hπ2 := (E.second_symmetry.1 (h + 1) hh).2.2.2
  rw [show E.q - (h + 1) - 1 = E.q - h - 2 by omega] at hπ2
  have hm_prev : T.c6 E.d E.c (h - 1) ∈ colorPartition T.toGraph (E.q - h - 2) := by
    rw [hπ2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨h - 1, mem_Iic.2 (by omega), rfl⟩
  have hm_cur : T.c6 E.d E.c h ∈ colorPartition T.toGraph (E.q - h - 2) := by
    rw [hπ2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨h, mem_Iic.2 (by omega), rfl⟩
  have hm_next : T.c6 E.d E.c (h + 1) ∈ colorPartition T.toGraph (E.q - h - 2) := by
    rw [hπ2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨h + 1, mem_Iic.2 le_rfl, rfl⟩
  have hc6_inj : ∀ i ≤ h + 1, ∀ j ≤ h + 1, T.c6 E.d E.c i = T.c6 E.d E.c j → i = j := by
    intro i hi j hj he
    by_contra hne
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := E.c + i) (by omega)
    have hx' : x ∈ T.c6 E.d E.c j := he ▸ mem_union_right _ (mem_union_left _ hx)
    rcases mem_union.1 hx' with h1 | h2
    · exact disjoint_left.1 (T.pSet_disjoint (i := E.c + i) (j := E.d - 1 - j) (by omega)) hx h1
    · rcases mem_union.1 h2 with h2a | h2b
      · exact disjoint_left.1 (T.pSet_disjoint (i := E.c + i) (j := E.c + j) (by omega)) hx h2a
      · exact disjoint_left.1 (T.pSet_disjoint (i := E.c + i) (j := T.nP - 1 - j) (by omega)) hx h2b
  have hdeg_all : ∀ x ∈ T.c6 E.d E.c h, T.toGraph.degree x = 2 + s := fun x hx ↦ by
    let S3 : Finset (Finset (LRVertex T)) :=
      {T.c6 E.d E.c (h - 1), T.c6 E.d E.c h, T.c6 E.d E.c (h + 1)}
    have hS3_sub : S3 ⊆ colorPartition T.toGraph (E.q - h - 2) := by
      intro C hC; simp only [S3, mem_insert, mem_singleton] at hC
      rcases hC with rfl | rfl | rfl; exacts [hm_prev, hm_cur, hm_next]
    rw [degree_eq_sum_of_colorPartition_subset hS3_sub (fun C hC hnS ↦ by
      simp only [S3, mem_insert, mem_singleton, not_or] at hnS
      exact (classDeg_eq_some_iff.1
        (htriv C hC hnS.2.2 hnS.2.1 (fun eh ↦ by omega) (fun _ ↦ hnS.1)).1).2 x hx)]
    have ne12 : T.c6 E.d E.c (h - 1) ≠ T.c6 E.d E.c h :=
      fun e ↦ by have := hc6_inj (h - 1) (by omega) h (by omega) e; omega
    have ne13 : T.c6 E.d E.c (h - 1) ≠ T.c6 E.d E.c (h + 1) :=
      fun e ↦ by have := hc6_inj (h - 1) (by omega) (h + 1) le_rfl e; omega
    have ne23 : T.c6 E.d E.c h ≠ T.c6 E.d E.c (h + 1) :=
      fun e ↦ by have := hc6_inj h (by omega) (h + 1) le_rfl e; omega
    dsimp [S3]
    rw [sum_insert (by simp [ne12, ne13]), sum_pair ne23,
      (classDeg_eq_some_iff.1 g_prev).2 x hx,
      (classDeg_eq_some_iff.1 g_self).2 x hx,
      (classDeg_eq_some_iff.1 g_next).2 x hx]
    omega
  obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := E.c + h) (by omega)
  have hs_le1 : s ≤ 1 := by
    have := hmax x₀
    have := hdeg_all x₀ (mem_union_right _ (mem_union_left _ hx₀))
    simp only [mem_insert, mem_singleton] at hs_mem
    omega
  -- Apply `pairDegVal` to each of `d - 1 - h`, `c + h`, `nP - 1 - h`.
  have hp_spec : ∀ u v w, (u = E.d - 1 - h ∨ u = E.c + h ∨ u = T.nP - 1 - h) →
      (v = E.d - 1 - h ∨ v = E.c + h ∨ v = T.nP - 1 - h) →
      (w = E.d - 1 - h ∨ w = E.c + h ∨ w = T.nP - 1 - h) →
      u ≠ v → u ≠ w → v ≠ w →
      T.c6 E.d E.c h = T.pSet u ∪ (T.pSet v ∪ T.pSet w) →
      (T.intr u).toNat = s ∧ T.k22Count u = 0 ∧ T.spCount u = 0 := by
    intro u v w hu hv hw huv huw hvw hc6_eq
    have hu_lt : u < T.nP := by omega
    have hv_lt : v < T.nP := by omega
    have hw_lt : w < T.nP := by omega
    obtain ⟨xu, hxu⟩ := T.pSet_nonempty hu_lt
    have hxu_c6 : xu ∈ T.c6 E.d E.c h := hc6_eq ▸ mem_union_left _ hxu
    have hdu := (hdeg_all xu hxu_c6).symm.trans (T.degree_of_mem_pSet ha2 hab hb hu_lt hxu)
    have hself_eq : (T.intr u).toNat = s := by
      have e2 := (classDeg_eq_some_iff.1 g_self).2 xu hxu_c6
      have hfar_v : ¬ (u ≤ v + 1 ∧ v ≤ u + 1) := by omega
      have hfar_w : ¬ (u ≤ w + 1 ∧ w ≤ u + 1) := by omega
      have gu_c6 := classDeg_union_right
        (disjoint_union_right.2 ⟨T.pSet_disjoint huv, T.pSet_disjoint huw⟩)
        (T.classDeg_pSet_self ha2 hab hu_lt)
        (classDeg_union_right (T.pSet_disjoint hvw)
          (T.classDeg_pSet_k22 ha2 hab hu_lt hv_lt hfar_v (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab hu_lt hw_lt hfar_w (by omega) (by omega)))
      have e1 := (classDeg_eq_some_iff.1 (hc6_eq ▸ gu_c6)).2 xu hxu
      omega
    have hu0 : 0 < u := by omega
    have hu1 : u + 1 < T.nP := by omega
    have hne0 : u ≠ 0 := by omega
    have hna : u ≠ T.a := by omega
    have hnb : u ≠ T.b := by omega
    dsimp [LRTemplate.pairDegVal] at hdu
    simp only [hu0, hu1, ↓reduceIte, hne0, hna, hnb, or_self] at hdu
    exact ⟨hself_eq, by omega, by omega⟩
  obtain ⟨s1, k1, sp1⟩ := hp_spec (E.d - 1 - h) (E.c + h) (T.nP - 1 - h)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    (by omega) (by omega) (by omega) rfl
  obtain ⟨s2, k2, sp2⟩ := hp_spec (E.c + h) (E.d - 1 - h) (T.nP - 1 - h)
    (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
    (by omega) (by omega) (by omega) (by simp only [LRTemplate.c6_eq_union]; ac_rfl)
  obtain ⟨s3, k3, sp3⟩ := hp_spec (T.nP - 1 - h) (E.d - 1 - h) (E.c + h)
    (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
    (by omega) (by omega) (by omega) (by simp only [LRTemplate.c6_eq_union]; ac_rfl)
  have hi12 : T.intr (E.d - 1 - h) = T.intr (E.c + h) := by
    cases b1 : T.intr (E.d - 1 - h) <;> cases b2 : T.intr (E.c + h) <;>
      simp [b1, b2] at s1 s2 ⊢ <;> omega
  have hi32 : T.intr (T.nP - 1 - h) = T.intr (E.c + h) := by
    cases b1 : T.intr (T.nP - 1 - h) <;> cases b2 : T.intr (E.c + h) <;>
      simp [b1, b2] at s3 s2 ⊢ <;> omega
  exact ⟨s2 ▸ g_self, fun x hx ↦ s2 ▸ hdeg_all x hx, hi12, hi32, k1, k2, k3, sp1, sp2, sp3⟩

include hmax in
/-- **Observation 5.3 (`t = 0`)** (`degree-bottom6`, `main.tex:920-923`): when `0 < E.lp` and
`E.t = 0`, `c6 0 = P_{c - 1} ∪ P_c ∪ P_{nP - 1}` has `classDeg (c6 0) (c6 0) = some 1`, total
degree `2`, `intr (c - 1) = false`, `intr c = false`, `intr (nP - 1) = true`, and `0` `K_{2,2}` or
singleton edges on all three pairs. -/
theorem StandardEndData.obs_degree_bottom6_t0 (hlp0 : 0 < E.lp) (ht0 : E.t = 0) :
    classDeg T.toGraph (T.c6 E.d E.c 0) (T.c6 E.d E.c 0) = some 1 ∧
    (∀ x ∈ T.c6 E.d E.c 0, T.toGraph.degree x = 2) ∧
    T.intr (E.c - 1) = false ∧ T.intr E.c = false ∧ T.intr (T.nP - 1) = true ∧
    T.k22Count (E.c - 1) = 0 ∧ T.k22Count E.c = 0 ∧ T.k22Count (T.nP - 1) = 0 ∧
    T.spCount (E.c - 1) = 0 ∧ T.spCount E.c = 0 ∧ T.spCount (T.nP - 1) = 0 := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hlp : E.lp ≤ T.ell ∧ E.lp ≤ E.d - 1 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hca : E.c + T.ell = T.a := by have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hdc : E.d = E.c := by have := E.hd_eq; omega
  obtain ⟨_, hk_end, hi_end⟩ := E.ht0_spec ht0
  obtain ⟨_, g_next, _, htriv⟩ := E.c6_consec_max4 hmax hlp0
  obtain ⟨_, ⟨s, hs_mem, g_self⟩, _⟩ := E.second_symmetry_neighbours 0 hlp0
  have hπ2 := (E.second_symmetry.1 1 hlp0).2.2.2
  rw [show E.q - 1 - 1 = E.q - 0 - 2 by omega] at hπ2
  have hm_cur : T.c6 E.d E.c 0 ∈ colorPartition T.toGraph (E.q - 0 - 2) := by
    rw [hπ2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨0, mem_Iic.2 (by omega), rfl⟩
  have hm_next : T.c6 E.d E.c 1 ∈ colorPartition T.toGraph (E.q - 0 - 2) := by
    rw [hπ2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨1, mem_Iic.2 le_rfl, rfl⟩
  have hne01 : T.c6 E.d E.c 0 ≠ T.c6 E.d E.c 1 := fun e ↦ by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := E.c) (by omega)
    have hx' : x ∈ T.c6 E.d E.c 1 := e ▸ mem_union_right _ (mem_union_left _ (by simpa using hx))
    rcases mem_union.1 hx' with h1 | h2
    · exact disjoint_left.1 (T.pSet_disjoint (i := E.c) (j := E.d - 1 - 1) (by omega)) hx h1
    · rcases mem_union.1 h2 with h2a | h2b
      · exact disjoint_left.1 (T.pSet_disjoint (i := E.c) (j := E.c + 1) (by omega)) hx h2a
      · exact disjoint_left.1 (T.pSet_disjoint (i := E.c) (j := T.nP - 1 - 1) (by omega)) hx h2b
  have hdeg_all : ∀ x ∈ T.c6 E.d E.c 0, T.toGraph.degree x = 1 + s := fun x hx ↦ by
    let S2 : Finset (Finset (LRVertex T)) := {T.c6 E.d E.c 0, T.c6 E.d E.c 1}
    have hS2_sub : S2 ⊆ colorPartition T.toGraph (E.q - 0 - 2) := by
      intro C hC; simp only [S2, mem_insert, mem_singleton] at hC
      rcases hC with rfl | rfl; exacts [hm_cur, hm_next]
    rw [degree_eq_sum_of_colorPartition_subset hS2_sub (fun C hC hnS ↦ by
      simp only [S2, mem_insert, mem_singleton, not_or] at hnS
      exact (classDeg_eq_some_iff.1
        (htriv C hC hnS.2 hnS.1 (fun _ ht1 ↦ by omega) (fun h0 ↦ by omega)).1).2 x hx)]
    dsimp [S2]
    rw [sum_pair hne01, (classDeg_eq_some_iff.1 g_self).2 x hx,
      (classDeg_eq_some_iff.1 g_next).2 x hx]
    omega
  obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := E.c - 1) (by omega)
  have hx₁_c6 : x₁ ∈ T.c6 E.d E.c 0 := mem_union_left _ (by simpa [hdc] using hx₁)
  have hs_le1 : s ≤ 1 := by
    have := hmax x₁; have := hdeg_all x₁ hx₁_c6
    simp only [mem_insert, mem_singleton] at hs_mem; omega
  have hd1 := (hdeg_all x₁ hx₁_c6).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
  dsimp [LRTemplate.pairDegVal] at hd1
  have c1_pos : 0 < E.c - 1 := by omega
  have c1_lt : E.c - 1 + 1 < T.nP := by omega
  have c1_n0 : E.c - 1 ≠ 0 := by omega
  have c1_na : E.c - 1 ≠ T.a := by omega
  have c1_nb : E.c - 1 ≠ T.b := by omega
  simp only [c1_pos, c1_lt, ↓reduceIte, c1_n0, c1_na, c1_nb, or_self] at hd1
  have hs1 : s = 1 := by omega
  have hk_cm1 : T.k22Count (E.c - 1) = 0 := by omega
  have hsp_cm1 : T.spCount (E.c - 1) = 0 := by omega
  have hi_cm1 : T.intr (E.c - 1) = false := by
    cases b : T.intr (E.c - 1) <;> simp [b] at hd1 ⊢; omega
  have hk_f : T.k22 (E.c - 1) (T.nP - 1) = false := (T.k22Count_eq_zero_iff _).1 hk_cm1 _
  have hi_c : T.intr E.c = false := hk_end.symm.trans hk_f
  have hi_n : T.intr (T.nP - 1) = true := by rw [hi_end, hi_c]; rfl
  obtain ⟨x₂, hx₂⟩ := T.pSet_nonempty (m := E.c) (by omega)
  have hd2 := (hdeg_all x₂ (mem_union_right _ (mem_union_left _ (by simpa using hx₂)))).symm.trans
    (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₂)
  dsimp [LRTemplate.pairDegVal] at hd2
  simp only [show 0 < E.c by omega, show E.c + 1 < T.nP by omega, ↓reduceIte,
    show E.c ≠ 0 by omega, show E.c ≠ T.a by omega, show E.c ≠ T.b by omega, or_self,
    hi_c, Bool.toNat_false, hs1] at hd2
  obtain ⟨x₃, hx₃⟩ := T.pSet_nonempty (m := T.nP - 1) (by omega)
  have hd3 := (hdeg_all x₃ (mem_union_right _ (mem_union_right _ (by simpa using hx₃)))).symm.trans
    (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₃)
  dsimp [LRTemplate.pairDegVal] at hd3
  simp only [show 0 < T.nP - 1 by omega, show ¬ (T.nP - 1 + 1 < T.nP) by omega, ↓reduceIte,
    show T.nP - 1 ≠ 0 by omega, show T.nP - 1 ≠ T.a by omega, show T.nP - 1 ≠ T.b by omega,
    or_self, hi_n, Bool.toNat_true, hs1] at hd3
  exact ⟨hs1 ▸ g_self, fun x hx ↦ by rw [hdeg_all x hx, hs1], hi_cm1, hi_c, hi_n,
    hk_cm1, by omega, by omega, hsp_cm1, by omega, by omega⟩

include hmax in
/-- **Observation 5.3 (`t = 1`)** (`degree-bottom6`, `main.tex:925-928`): when `0 < E.lp` and
`E.singQ = some sq` (`t = 1`, `d = c - 1`, `M_1 = P_{c - 1} ∪ {sq}`), `c6 0` has
`classDeg (c6 0) (c6 0) = some (intr c).toNat`, `classDeg (c6 0) M_1 = some (1 + (sp sq c).toNat)`,
total degree `2 + (intr c).toNat + (sp sq c).toNat ∈ {2, 3, 4}`,
`intr (d - 1) = intr c = intr (nP - 1)`, and exact `k22Count` / `spCount` on all three pairs
(plus full degree-`4` closure of `M_1` when `sp sq c = true`, Layout 1B). -/
theorem StandardEndData.obs_degree_bottom6_t1 (hlp0 : 0 < E.lp) {sq : Fin T.nS}
    (hsq : E.singQ = some sq) :
    let v := (T.intr E.c).toNat
    let b := (T.sp sq E.c).toNat
    classDeg T.toGraph (T.c6 E.d E.c 0) (T.c6 E.d E.c 0) = some v ∧
    classDeg T.toGraph (T.c6 E.d E.c 0) (T.pSet (E.c - 1) ∪ T.singSet sq) = some (1 + b) ∧
    (∀ x ∈ T.c6 E.d E.c 0, T.toGraph.degree x = 2 + v + b) ∧
    T.intr (E.d - 1) = T.intr E.c ∧ T.intr (T.nP - 1) = T.intr E.c ∧
    T.k22Count (E.d - 1) = 0 ∧ T.k22Count E.c = 0 ∧ T.k22Count (T.nP - 1) = b ∧
    T.spCount (E.d - 1) = b ∧ T.spCount E.c = b ∧ T.spCount (T.nP - 1) = (!T.sp sq E.c).toNat ∧
    (T.sp sq E.c = true →
      (∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 4) ∧
      T.intr (E.c - 1) = false ∧ T.spCount (E.c - 1) = 0 ∧
      T.toGraph.degree (.inr sq) = 4 ∧
      (∀ i, i ≠ E.d - 1 → i ≠ E.c → T.sp sq i = false) ∧
      (∀ s' : Fin T.nS, T.singEdge sq s' = false)) := by
  dsimp only []
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hlp : E.lp ≤ T.ell ∧ E.lp ≤ E.d - 1 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hca : E.c + T.ell = T.a := by have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hspec := E.ht1_spec sq hsq
  have ht1 : E.t = 1 := hspec.1
  have hdc : E.d + 1 = E.c := by have := E.hd_eq; have := E.hd_pos; omega
  have hk_end := hspec.2.2.2.2.1
  have hsp_end := hspec.2.2.2.2.2.1
  have hsp_dm1 := hspec.2.2.2.2.2.2.1
  have hi_end := hspec.2.2.2.2.2.2.2.1
  have g_M1 := hspec.2.2.2.2.2.2.2.2.1
  have r_M1 := hspec.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, g_next, _, htriv⟩ := E.c6_consec_max4 hmax hlp0
  obtain ⟨_, ⟨s, hs_mem, g_self⟩, _⟩ := E.second_symmetry_neighbours 0 hlp0
  have hπ2 := (E.second_symmetry.1 1 hlp0).2.2.2
  rw [show E.q - 1 - 1 = E.q - 0 - 2 by omega] at hπ2
  let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
  have hm_cur : T.c6 E.d E.c 0 ∈ colorPartition T.toGraph (E.q - 0 - 2) := by
    rw [hπ2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨0, mem_Iic.2 (by omega), rfl⟩
  have hm_next : T.c6 E.d E.c 1 ∈ colorPartition T.toGraph (E.q - 0 - 2) := by
    rw [hπ2]; exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨1, mem_Iic.2 le_rfl, rfl⟩
  have hm_M1 : M1 ∈ colorPartition T.toGraph (E.q - 0 - 2) := by
    rw [hπ2]; exact mem_union_right _ (by simp [StandardEndData.mt_eq_cases, hsq, M1])
  have hcard_c6 : ∀ j ≤ 1, (T.c6 E.d E.c j).card = 6 := fun j hj ↦ by
    simp only [LRTemplate.c6_eq_union]
    rw [card_union_of_disjoint (disjoint_union_right.2
        ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
      card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)]
  have hcard_M1 : M1.card = 3 := by
    dsimp [M1]
    rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
      T.card_pSet (by omega), T.card_singSet]
  have hne01 : T.c6 E.d E.c 0 ≠ T.c6 E.d E.c 1 := fun e ↦ by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := E.c) (by omega)
    have hx' : x ∈ T.c6 E.d E.c 1 := e ▸ mem_union_right _ (mem_union_left _ (by simpa using hx))
    rcases mem_union.1 hx' with h1 | h2
    · exact disjoint_left.1 (T.pSet_disjoint (i := E.c) (j := E.d - 1 - 1) (by omega)) hx h1
    · rcases mem_union.1 h2 with h2a | h2b
      · exact disjoint_left.1 (T.pSet_disjoint (i := E.c) (j := E.c + 1) (by omega)) hx h2a
      · exact disjoint_left.1 (T.pSet_disjoint (i := E.c) (j := T.nP - 1 - 1) (by omega)) hx h2b
  have hne0M : T.c6 E.d E.c 0 ≠ M1 := fun e ↦ by
    have hc := congrArg Finset.card e; rw [hcard_c6 0 (by omega), hcard_M1] at hc; omega
  have hne1M : T.c6 E.d E.c 1 ≠ M1 := fun e ↦ by
    have hc := congrArg Finset.card e; rw [hcard_c6 1 le_rfl, hcard_M1] at hc; omega
  have hdeg_all : ∀ x ∈ T.c6 E.d E.c 0,
      T.toGraph.degree x = 2 + s + (T.sp sq E.c).toNat := fun x hx ↦ by
    let S3 : Finset (Finset (LRVertex T)) := {T.c6 E.d E.c 0, T.c6 E.d E.c 1, M1}
    have hS3_sub : S3 ⊆ colorPartition T.toGraph (E.q - 0 - 2) := by
      intro C hC; simp only [S3, mem_insert, mem_singleton] at hC
      rcases hC with rfl | rfl | rfl; exacts [hm_cur, hm_next, hm_M1]
    rw [degree_eq_sum_of_colorPartition_subset hS3_sub (fun C hC hnS ↦ by
      simp only [S3, mem_insert, mem_singleton, not_or] at hnS
      exact (classDeg_eq_some_iff.1
        (htriv C hC hnS.2.1 hnS.1 (fun _ _ sq' hsq' ↦ by
          cases hsq.symm.trans hsq'; exact hnS.2.2) (fun h0 ↦ by omega)).1).2 x hx)]
    dsimp [S3]
    rw [sum_insert (by simp [hne01, hne0M]), sum_pair hne1M,
      (classDeg_eq_some_iff.1 g_self).2 x hx,
      (classDeg_eq_some_iff.1 g_next).2 x hx,
      (classDeg_eq_some_iff.1 g_M1).2 x hx]
    omega
  obtain ⟨x₂, hx₂⟩ := T.pSet_nonempty (m := E.c) (by omega)
  have hx₂_c6 : x₂ ∈ T.c6 E.d E.c 0 := mem_union_right _ (mem_union_left _ (by simpa using hx₂))
  have hs_le1 : s ≤ 1 := by
    have := hmax x₂; have := hdeg_all x₂ hx₂_c6
    simp only [mem_insert, mem_singleton] at hs_mem; omega
  -- Pair `c`:
  have hs_eq : s = (T.intr E.c).toNat := by
    have e2 := (classDeg_eq_some_iff.1 g_self).2 x₂ hx₂_c6
    have hc6_eq : T.c6 E.d E.c 0 = T.pSet E.c ∪ (T.pSet (E.d - 1) ∪ T.pSet (T.nP - 1)) := by
      simp only [LRTemplate.c6_eq_union, Nat.sub_zero, Nat.add_zero]; ac_rfl
    have g := classDeg_union_right
      (disjoint_union_right.2 ⟨T.pSet_disjoint (i := E.c) (j := E.d - 1) (by omega),
        T.pSet_disjoint (i := E.c) (j := T.nP - 1) (by omega)⟩)
      (T.classDeg_pSet_self ha2 hab (i := E.c) (by omega))
      (classDeg_union_right (T.pSet_disjoint (i := E.d - 1) (j := T.nP - 1) (by omega))
        (T.classDeg_pSet_k22 ha2 hab (i := E.c) (j := E.d - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega))
        (T.classDeg_pSet_k22 ha2 hab (i := E.c) (j := T.nP - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)))
    have e1 := (classDeg_eq_some_iff.1 (hc6_eq ▸ g)).2 x₂ hx₂
    omega
  have hsp_le_c : (T.sp sq E.c).toNat ≤ T.spCount E.c := by
    cases h : T.sp sq E.c
    · simp
    · exact (T.one_le_spCount_of_sp h).1
  have hd2 := (hdeg_all x₂ hx₂_c6).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₂)
  dsimp [LRTemplate.pairDegVal] at hd2
  simp only [show 0 < E.c by omega, show E.c + 1 < T.nP by omega, ↓reduceIte,
    show E.c ≠ 0 by omega, show E.c ≠ T.a by omega, show E.c ≠ T.b by omega, or_self] at hd2
  have hk_c : T.k22Count E.c = 0 := by omega
  have hspc_c : T.spCount E.c = (T.sp sq E.c).toNat := by omega
  -- Pair `d - 1`:
  obtain ⟨x₁, hx₁⟩ := T.pSet_nonempty (m := E.d - 1) (by omega)
  have hx₁_c6 : x₁ ∈ T.c6 E.d E.c 0 := mem_union_left _ (by simpa using hx₁)
  have hself_d_eq : (T.intr (E.d - 1)).toNat = s := by
    have e2 := (classDeg_eq_some_iff.1 g_self).2 x₁ hx₁_c6
    have hc6_eq : T.c6 E.d E.c 0 = T.pSet (E.d - 1) ∪ (T.pSet E.c ∪ T.pSet (T.nP - 1)) := by
      simp only [LRTemplate.c6_eq_union, Nat.sub_zero, Nat.add_zero]
    have g := classDeg_union_right
      (disjoint_union_right.2 ⟨T.pSet_disjoint (i := E.d - 1) (j := E.c) (by omega),
        T.pSet_disjoint (i := E.d - 1) (j := T.nP - 1) (by omega)⟩)
      (T.classDeg_pSet_self ha2 hab (i := E.d - 1) (by omega))
      (classDeg_union_right (T.pSet_disjoint (i := E.c) (j := T.nP - 1) (by omega))
        (T.classDeg_pSet_k22 ha2 hab (i := E.d - 1) (j := E.c)
          (by omega) (by omega) (by omega) (by omega) (by omega))
        (T.classDeg_pSet_k22 ha2 hab (i := E.d - 1) (j := T.nP - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)))
    have e1 := (classDeg_eq_some_iff.1 (hc6_eq ▸ g)).2 x₁ hx₁
    omega
  have hsp_le_d : (T.sp sq E.c).toNat ≤ T.spCount (E.d - 1) := by
    rw [← hsp_dm1]
    cases h : T.sp sq (E.d - 1)
    · simp
    · exact (T.one_le_spCount_of_sp h).1
  have hd1 := (hdeg_all x₁ hx₁_c6).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₁)
  dsimp [LRTemplate.pairDegVal] at hd1
  simp only [show 0 < E.d - 1 by omega, show E.d - 1 + 1 < T.nP by omega, ↓reduceIte,
    show E.d - 1 ≠ 0 by omega, show E.d - 1 ≠ T.a by omega, show E.d - 1 ≠ T.b by omega,
    or_self] at hd1
  have hi_dm1 : T.intr (E.d - 1) = T.intr E.c := by
    have : (T.intr (E.d - 1)).toNat = (T.intr E.c).toNat := by omega
    cases b1 : T.intr (E.d - 1) <;> cases b2 : T.intr E.c <;> simp [b1, b2] at this ⊢
  have hk_dm1 : T.k22Count (E.d - 1) = 0 := by omega
  have hspc_dm1 : T.spCount (E.d - 1) = (T.sp sq E.c).toNat := by omega
  -- Pair `nP - 1`:
  obtain ⟨x₃, hx₃⟩ := T.pSet_nonempty (m := T.nP - 1) (by omega)
  have hx₃_c6 : x₃ ∈ T.c6 E.d E.c 0 := mem_union_right _ (mem_union_right _ (by simpa using hx₃))
  have hk_le_n : (T.sp sq E.c).toNat ≤ T.k22Count (T.nP - 1) := by
    rw [← hk_end, T.k22_symm]
    cases h : T.k22 (T.nP - 1) (E.c - 1)
    · simp
    · exact (T.one_le_k22Count_of_k22 h).1
  have hsp_le_n : (!T.sp sq E.c).toNat ≤ T.spCount (T.nP - 1) := by
    rw [← hsp_end]
    cases h : T.sp sq (T.nP - 1)
    · simp
    · exact (T.one_le_spCount_of_sp h).1
  have hd3 := (hdeg_all x₃ hx₃_c6).symm.trans (T.degree_of_mem_pSet ha2 hab hb (by omega) hx₃)
  dsimp [LRTemplate.pairDegVal] at hd3
  simp only [show 0 < T.nP - 1 by omega, show ¬ (T.nP - 1 + 1 < T.nP) by omega, ↓reduceIte,
    show T.nP - 1 ≠ 0 by omega, show T.nP - 1 ≠ T.a by omega, show T.nP - 1 ≠ T.b by omega,
    or_self, ← hi_end, hs_eq] at hd3
  have hbool_sum : 2 * (T.sp sq E.c).toNat + (!T.sp sq E.c).toNat = 1 + (T.sp sq E.c).toNat := by
    cases T.sp sq E.c <;> rfl
  refine ⟨hs_eq ▸ g_self, g_M1, fun x hx ↦ hs_eq ▸ hdeg_all x hx, hi_dm1, hi_end.symm,
    hk_dm1, hk_c, by omega, hspc_dm1, hspc_c, by omega, fun hsp_true ↦ ?_⟩
  -- Layout 1B (`sp sq c = true`): `M_1` has `degInto (c6 0) = 4`, so `deg = 4` on `M_1`.
  have r4 : classDeg T.toGraph M1 (T.c6 E.d E.c 0) = some 4 := by
    simpa [hsp_true] using r_M1
  have hdeg_M1 : ∀ y ∈ M1, T.toGraph.degree y = 4 := fun y hy ↦ by
    have e := (classDeg_eq_some_iff.1 r4).2 y hy
    have hle : degInto T.toGraph (T.c6 E.d E.c 0) y ≤ T.toGraph.degree y := by
      rw [degInto_eq_card_inter, ← T.toGraph.card_neighborFinset_eq_degree]
      exact card_le_card inter_subset_left
    have := hmax y; omega
  have hsp_d_t : T.sp sq (E.d - 1) = true := hsp_dm1.trans hsp_true
  obtain ⟨hd_sq, hsp_sq_o, hse_sq⟩ := hT.sing_full_of_two_pairs hmax (by omega) hsp_d_t hsp_true
  have hk_cm1_t : T.k22 (E.c - 1) (T.nP - 1) = true := hk_end.trans hsp_true
  obtain ⟨hi_cm1, hsp_cm1_f, _⟩ := hT.interior_of_k22_eq_true hmax (by omega) (by omega) hk_cm1_t
  exact ⟨hdeg_M1, hi_cm1, (T.spCount_eq_zero_iff _).2 hsp_cm1_f, hd_sq, hsp_sq_o, hse_sq⟩

include hmax in
/-- **Observation 5.3** (`degree-bottom6`, `main.tex:920-928`), combined statement across
`t = 0` and `t = 1` when `0 < E.lp`. -/
theorem StandardEndData.obs_degree_bottom6 (hlp0 : 0 < E.lp) :
    (E.t = 0 →
      classDeg T.toGraph (T.c6 E.d E.c 0) (T.c6 E.d E.c 0) = some 1 ∧
      (∀ x ∈ T.c6 E.d E.c 0, T.toGraph.degree x = 2)) ∧
    (E.t = 1 → ∀ sq, E.singQ = some sq →
      classDeg T.toGraph (T.c6 E.d E.c 0) (T.c6 E.d E.c 0) = some (T.intr E.c).toNat ∧
      classDeg T.toGraph (T.c6 E.d E.c 0) (T.pSet (E.c - 1) ∪ T.singSet sq) =
        some (1 + (T.sp sq E.c).toNat) ∧
      (∀ x ∈ T.c6 E.d E.c 0,
        T.toGraph.degree x = 2 + (T.intr E.c).toNat + (T.sp sq E.c).toNat)) :=
  ⟨fun ht0 ↦ ⟨(E.obs_degree_bottom6_t0 hmax hlp0 ht0).1,
      (E.obs_degree_bottom6_t0 hmax hlp0 ht0).2.1⟩,
   fun _ _ hsq ↦ ⟨(E.obs_degree_bottom6_t1 hmax hlp0 hsq).1,
      (E.obs_degree_bottom6_t1 hmax hlp0 hsq).2.1,
      (E.obs_degree_bottom6_t1 hmax hlp0 hsq).2.2.1⟩⟩

end StandardMax4

end Papers.arxiv_2510_20802
