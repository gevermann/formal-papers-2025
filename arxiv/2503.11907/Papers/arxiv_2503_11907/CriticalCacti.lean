module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, Miloš Stojaković, "Criticality for Maker-Breaker domination games with
   predomination", arXiv:2503.11907v1, https://arxiv.org/abs/2503.11907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11907.CactusSubstructures
public import Papers.arxiv_2503_11907.OddReplacementCriticality
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# MBD Critical Cactus Graphs, Cactus Substructures, and Open Problem 5.4

Formalization of Theorem 5.2 (`\label{thm:cC}`, `main.tex:872-1000`), Corollary 5.3
(`\label{cor:cactus-substr}`, `main.tex:1002-1005`), Problem 5.4 (`main.tex:1009-1013`), and the
two concrete atomic MBD critical cactus witnesses `H₁` and `H₂` from Figure 4 (`\label{fig:cactus}`,
`main.tex:766-863`) of `arXiv:2503.11907v1` (*Criticality for Maker-Breaker domination games with
predomination* by Csilla Bujtás, Pakanun Dokyeesun, Sandi Klavžar, and Miloš Stojaković), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».isAtomicMBDCritical_of_inClassC`: Theorem 5.2 (`\label{thm:cC}`).
- `Papers.«arxiv-2503.11907».isMBDCritical_of_isCactusSubstructure`: Corollary 5.3
  (`\label{cor:cactus-substr}`).
- `Papers.«arxiv-2503.11907».IsCactus.connected_subgraph`,
  `Papers.«arxiv-2503.11907».cactus_substructure_problem_iff_atomic_inClassC`: connected subgraphs
  of cactus graphs are cactus graphs, and equivalence of Problem 5.4 with `𝒞` exhausting all
  atomic MBD critical cactus graphs.
- `Papers.«arxiv-2503.11907».figCactusOne`, `Papers.«arxiv-2503.11907».figCactusOnePredom`,
  `Papers.«arxiv-2503.11907».inClassC_figCactusOne`,
  `Papers.«arxiv-2503.11907».isCactus_figCactusOne`,
  `Papers.«arxiv-2503.11907».isAtomicMBDCritical_figCactusOne`,
  `Papers.«arxiv-2503.11907».figCactusTwo`, `Papers.«arxiv-2503.11907».figCactusTwoPredom`,
  `Papers.«arxiv-2503.11907».inClassC_figCactusTwo`,
  `Papers.«arxiv-2503.11907».isCactus_figCactusTwo`,
  `Papers.«arxiv-2503.11907».isAtomicMBDCritical_figCactusTwo`:
  concrete `fig:cactus` atomic MBD critical cactus witnesses `H₁` and `H₂`.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`, `main.tex:760-1013`).
-/

public section
namespace Papers.arxiv_2503_11907
open SimpleGraph Hypergraph

universe u

/-! ### 1. Theorem 5.2 (`thm:cC`) and Corollary 5.3 (`cor:cactus-substr`) -/
section CriticalCactiTheorems

/-- **Theorem 5.2** (`\label{thm:cC}`): for every finite `(H, X) ∈ 𝒞`, the predominated graph
`(H, Xᶜ)` is atomic MBD critical. -/
theorem isAtomicMBDCritical_of_inClassC {U : Type u} [Finite U] {H : SimpleGraph U} {X : Set U}
    (hC : InClassC H X) : IsAtomicMBDCritical H Xᶜ :=
  isAtomicMBDCritical_of_inClassA hC.inClassA

/-- **Corollary 5.3** (`\label{cor:cactus-substr}`): if a cactus substructure `(H, X) ∈ 𝒞` is
present in a finite graph `G`, then `(G, Xᶜ)` is MBD critical. -/
theorem isMBDCritical_of_isCactusSubstructure {V : Type*} [Finite V] {G : SimpleGraph V}
    {H : G.Subgraph} {X : Set V} (hH : IsCactusSubstructure G H X) : IsMBDCritical G Xᶜ := by
  let XH : Set H.verts := {u : H.verts | u.1 ∈ X}
  have hMBCrit : IsMakerBreakerCritical (closedNeighborHypergraph H.coe XHᶜ) :=
    (isAtomicMakerBreakerCritical_iff.mp
      (isAtomicMBDCritical_of_inClassC
        hH.inClassC).isAtomicMakerBreakerCritical_closedNeighborHypergraph).1
  have hImgCrit :
      IsMakerBreakerCritical ((closedNeighborHypergraph H.coe XHᶜ).image Subtype.val) :=
    (isMakerBreakerCritical_image_iff_of_injOn Subtype.val_injective.injOn).mpr hMBCrit
  have hEq : (closedNeighborHypergraph H.coe XHᶜ).image Subtype.val =
      (closedNeighborHypergraph G Xᶜ).induce H.verts := by
    ext x
    · simp [Hypergraph.image_vertexSet]
    · simp only [mem_edgeSet_image, mem_induce_edgeSet_iff,
        mem_closedNeighborHypergraph_edgeSet_iff, Set.mem_compl_iff, not_not]
      constructor
      · rintro ⟨_, ⟨⟨v, hvH⟩, hvX, rfl⟩, rfl⟩
        have hvX' : v ∈ X := hvX
        refine ⟨⟨v, hvX', (hH.closedNeighborSet_eq hvX').symm⟩, ?_⟩
        rintro _ ⟨u, _, rfl⟩
        exact u.2
      · rintro ⟨⟨v, hvX, rfl⟩, _⟩
        exact ⟨H.coe.closedNeighborSet ⟨v, (isCactusSubstructure_iff.mp hH).1 hvX⟩,
          ⟨⟨v, (isCactusSubstructure_iff.mp hH).1 hvX⟩, hvX, rfl⟩, hH.closedNeighborSet_eq hvX⟩
  have hIso : ∀ v ∈ H.vertsᶜ, (closedNeighborHypergraph G Xᶜ).IsIsolated v := by
    intro v hv e he hve
    rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact hv (hH.verts_eq_biUnion_closedNeighborSet ▸ Set.mem_biUnion (not_not.mp hx) hve)
  have hGCrit : IsMakerBreakerCritical (closedNeighborHypergraph G Xᶜ) := by
    rw [isMakerBreakerCritical_iff_induce_sdiff_of_isIsolated (Set.toFinite _) hIso,
      closedNeighborHypergraph_vertexSet, Set.sdiff_compl, Set.univ_inter, ← hEq]
    exact hImgCrit
  have hInj : Set.InjOn G.closedNeighborSet X := by
    intro x hx y hy hN
    by_contra hne
    have hadjG : G.Adj x y := ((G.mem_closedNeighborSet x y).mp
      (hN ▸ G.self_mem_closedNeighborSet y)).resolve_left (Ne.symm hne)
    have hadjH : H.coe.Adj ⟨x, (isCactusSubstructure_iff.mp hH).1 hx⟩
        ⟨y, (isCactusSubstructure_iff.mp hH).1 hy⟩ :=
      (SimpleGraph.Subgraph.mem_neighborSet _ _ _).mp ((hH.neighborSet_eq hx).symm ▸ hadjG)
    exact hH.inClassC.isIndepSet_black hx hy (fun h ↦ hne (congrArg Subtype.val h)) hadjH
  obtain ⟨hGM, hGBr⟩ := isMakerBreakerCritical_iff.mp hGCrit
  refine isMBDCritical_iff.mpr
    ⟨stallerWins_iff_makerWins_closedNeighborHypergraph.mpr hGM, fun v hv ↦ ?_⟩
  rw [dominatorWins_iff_breakerWins_closedNeighborHypergraph]
  have hSpan : closedNeighborHypergraph G (insert v Xᶜ) =
      (closedNeighborHypergraph G Xᶜ).spanningSub
        (E(closedNeighborHypergraph G Xᶜ) \ {G.closedNeighborSet v}) := by
    ext x
    · simp
    · simp only [spanningSub_edgeSet, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        mem_closedNeighborHypergraph_edgeSet_iff, Set.mem_insert_iff, not_or]
      constructor
      · rintro ⟨w, ⟨hwv, hwX⟩, rfl⟩
        exact ⟨⟨⟨w, hwX, rfl⟩, fun hE ↦ hwv (hInj (not_not.mp hwX) (not_not.mp hv) hE)⟩,
          ⟨w, hwX, rfl⟩⟩
      · rintro ⟨⟨⟨w, hwX, rfl⟩, hne⟩, _⟩
        exact ⟨w, ⟨fun hE ↦ hne (congrArg _ hE), hwX⟩, rfl⟩
  rw [hSpan]
  exact hGBr _ (closedNeighborSet_mem_closedNeighborHypergraph hv)

end CriticalCactiTheorems

/-! ### 2. Connected Subgraphs of Cactus Graphs and Open Problem 5.4 -/
section ProblemFiveFour
variable {V : Type*}

private lemma cycleGraph_deleteEdges_iso_pathGraph {i : ℕ} (hi : 3 ≤ i) {a b : Fin i}
    (hab : (cycleGraph i).Adj a b) :
    Nonempty ((cycleGraph i).deleteEdges {s(a, b)} ≃g pathGraph i) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
  wlog hba : b = a + 1 generalizing a b
  · rw [Sym2.eq_swap]
    rcases cycleGraph_adj.mp hab with h | h
    · exact this hab.symm ((sub_eq_iff_eq_add.mp h).trans (add_comm 1 b))
    · exact (hba ((sub_eq_iff_eq_add.mp h).trans (add_comm 1 a))).elim
  rcases hba with rfl
  let φ : Fin (m + 3) ≃ Fin (m + 3) := Equiv.addLeft (a + 1)
  refine ⟨{ toEquiv := φ.symm, map_rel_iff' := fun {x y} ↦ ?_ }⟩
  have hAdjIso : ∀ u v : Fin (m + 3),
      (cycleGraph (m + 3)).Adj (a + 1 + u) (a + 1 + v) ↔ (cycleGraph (m + 3)).Adj u v :=
    fun u v ↦ by simp [cycleGraph_adj, add_sub_add_left_eq_sub]
  have hPair : ∀ u v : Fin (m + 3),
      s(a + 1 + u, a + 1 + v) = s(a, a + 1) ↔
        (u.1 = m + 2 ∧ v.1 = 0) ∨ (u.1 = 0 ∧ v.1 = m + 2) := fun u v ↦ by
    have hOne : (1 : Fin (m + 3)) + ⟨m + 2, by omega⟩ = 0 := by
      ext
      simp only [Fin.val_add, Fin.val_one, Fin.val_zero]
      rw [show 1 + (m + 2) = m + 3 by omega, Nat.mod_self]
    have hWrap : a + 1 + ⟨m + 2, by omega⟩ = a := by rw [add_assoc, hOne, add_zero]
    have hZero : a + 1 + (0 : Fin (m + 3)) = a + 1 := add_zero _
    rw [Sym2.eq_iff]
    refine ⟨fun h ↦ h.elim
      (fun ⟨h1, h2⟩ ↦ Or.inl ⟨Fin.ext_iff.mp (add_left_cancel (h1.trans hWrap.symm)),
        Fin.ext_iff.mp (add_left_cancel (h2.trans hZero.symm))⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨Fin.ext_iff.mp (add_left_cancel (h1.trans hZero.symm)),
        Fin.ext_iff.mp (add_left_cancel (h2.trans hWrap.symm))⟩),
      fun h ↦ h.elim
        (fun ⟨hu, hv⟩ ↦ Or.inl ⟨by rw [show u = ⟨m + 2, by omega⟩ from Fin.ext hu, hWrap],
          by rw [show v = 0 from Fin.ext hv, hZero]⟩)
        (fun ⟨hu, hv⟩ ↦ Or.inr ⟨by rw [show u = 0 from Fin.ext hu, hZero],
          by rw [show v = ⟨m + 2, by omega⟩ from Fin.ext hv, hWrap]⟩)⟩
  have hSub : ∀ u v : Fin (m + 3),
      u - v = 1 ↔ u.1 = v.1 + 1 ∨ (u.1 = 0 ∧ v.1 = m + 2) := fun u v ↦ by
    rw [sub_eq_iff_eq_add, add_comm (1 : Fin (m + 3)), Fin.ext_iff, Fin.val_add, Fin.val_one]
    have := u.2; have := v.2
    by_cases hv : v.1 = m + 2
    · rw [show (v.1 + 1) % (m + 3) = 0 by rw [hv, Nat.mod_self]]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hφ : ∀ z : Fin (m + 3), φ z = a + 1 + z := fun _ ↦ rfl
  change (pathGraph (m + 3)).Adj (φ.symm x) (φ.symm y) ↔
    ((cycleGraph (m + 3)).deleteEdges {s(a, a + 1)}).Adj x y
  obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
  simp only [Equiv.symm_apply_apply]
  simp only [hφ, pathGraph_adj, deleteEdges_adj, Set.mem_singleton_iff, hAdjIso, hPair,
    cycleGraph_adj, hSub]
  have := u.2; have := v.2; omega

private lemma card_le_two_of_isTree_forall_not_isCutVertex {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) (hNoCut : ∀ v, ¬ T.IsCutVertex v) :
    Fintype.card W ≤ 2 := by
  classical
  by_contra hGe3
  have hNontriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, _, _, hdeg, _⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨u, huv, hUniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hCardPair : ({v, u} : Finset W).card < (Finset.univ : Finset W).card := by
    have := Finset.card_le_two (a := v) (b := u)
    rw [Finset.card_univ]; omega
  obtain ⟨w, -, hwNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hCardPair
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwNot
  refine hNoCut u (isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨v, w, huv.ne, hwNot.2, hT.connected v w, fun p ↦ ?_⟩)
  cases p with
  | nil => exact False.elim (hwNot.1 rfl)
  | @cons _ y _ hvy q =>
    obtain rfl := hUniq y hvy
    exact Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ q.start_mem_support

/-- Every connected subgraph `H` of a finite cactus graph `G` is a cactus graph. -/
theorem IsCactus.connected_subgraph [Finite V] {G : SimpleGraph V} (hG : G.IsCactus)
    {H : G.Subgraph} (hConn : H.Connected) : H.coe.IsCactus := by
  classical
  refine isCactus_iff.mpr ⟨hConn, fun B hB ↦ ?_⟩
  by_cases hSub : B.Subsingleton
  · exact Or.inl hSub
  · have hBN : B.Nontrivial := Set.not_subsingleton_iff.mp hSub
    let B' : Set V := Subtype.val '' B
    have hBN' : B'.Nontrivial := hBN.image Subtype.val_injective
    let ι : B ≃ B' :=
      { toFun := fun b ↦ ⟨b.1.1, b.1, b.2, rfl⟩
        invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
        left_inv := fun b ↦
          Subtype.ext (Subtype.ext (Classical.choose_spec (⟨b.1, b.2, rfl⟩ : b.1.1 ∈ B')).2)
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2).2 }
    let ιHom : H.coe.induce B →g G.induce B' :=
      { toFun := ι
        map_rel' := fun h ↦ h.adj_sub }
    have hConnB' : (G.induce B').Connected := by
      obtain ⟨b₀⟩ := hB.connected.nonempty
      refine @SimpleGraph.Connected.mk _ (G.induce B') (fun y₁ y₂ ↦ ?_) ⟨ι b₀⟩
      obtain ⟨p⟩ := hB.connected (ι.symm y₁) (ι.symm y₂)
      exact ⟨(p.map ιHom).copy (ι.apply_symm_apply y₁) (ι.apply_symm_apply y₂)⟩
    have hNoCutB' : ∀ y : B', ¬ (G.induce B').IsCutVertex y := fun y hCut ↦ by
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hCut
      obtain ⟨u', w', hu', hw', _, hAll⟩ := hCut
      have hux : ι.symm u' ≠ ι.symm y := fun h ↦ hu' (ι.symm.injective h)
      have hwx : ι.symm w' ≠ ι.symm y := fun h ↦ hw' (ι.symm.injective h)
      obtain ⟨p, hp⟩ := (hB.connected _ _).exists_walk_notMem_support_of_not_isCutVertex
        (hB.not_isCutVertex (ι.symm y)) hux hwx
      have hyMem := hAll ((p.map ιHom).copy (ι.apply_symm_apply u') (ι.apply_symm_apply w'))
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hyMem
      obtain ⟨z, hz, hzEq⟩ := hyMem
      exact hp ((ι.eq_symm_apply.mpr hzEq).symm ▸ hz)
    obtain ⟨C, hC, hBC⟩ := G.exists_isBlock_superset hConnB' hNoCutB'
    have hNotSubC : ¬ C.Subsingleton := fun hSC ↦
      hBN'.not_subsingleton (fun _ hx _ hy ↦ hSC (hBC hx) (hBC hy))
    have h2B : 2 ≤ B.ncard := by
      obtain ⟨a, ha, b, hb, hab⟩ := hBN
      exact (Set.one_lt_ncard_iff (Set.toFinite B)).mpr ⟨a, b, ha, hb, hab⟩
    rcases ((isCactus_iff.mp hG).2 C hC).resolve_left hNotSubC with hEdgeC | hCycC
    · refine Or.inr (Or.inl (isEdgeBlock_iff.mpr ⟨hB, le_antisymm ?_ h2B⟩))
      calc B.ncard = B'.ncard := (Set.ncard_image_of_injective B Subtype.val_injective).symm
        _ ≤ C.ncard := Set.ncard_le_ncard hBC (Set.toFinite C)
        _ = 2 := (isEdgeBlock_iff.mp hEdgeC).2
    · obtain ⟨_, i, hi3, ⟨φ⟩⟩ := isCycleBlock_iff.mp hCycC
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
      let ψ : B → Fin (m + 3) := fun b ↦ φ ⟨b.1.1, hBC ⟨b.1, b.2, rfl⟩⟩
      have hψInj : Function.Injective ψ := fun b₁ b₂ hEq ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : C → V) (φ.injective hEq)))
      let K : (cycleGraph (m + 3)).Subgraph :=
        { verts := Set.range ψ
          Adj x y := ∃ a b : B, (H.coe.induce B).Adj a b ∧ ψ a = x ∧ ψ b = y
          adj_sub := by rintro _ _ ⟨a, b, hab, rfl, rfl⟩; exact φ.map_rel_iff.mpr hab.adj_sub
          edge_vert := by rintro _ _ ⟨a, _, _, rfl, _⟩; exact ⟨a, rfl⟩
          symm := ⟨fun _ _ ⟨a, b, hab, ha, hb⟩ ↦ ⟨b, a, hab.symm, hb, ha⟩⟩ }
      let eBK : H.coe.induce B ≃g K.coe :=
        { toEquiv := Equiv.ofInjective ψ hψInj
          map_rel_iff' := fun {a b} ↦
            ⟨by rintro ⟨a', b', hab, ha, hb⟩
                obtain rfl := hψInj ha
                obtain rfl := hψInj hb
                exact hab,
             fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩ }
      by_cases hAll : ∀ x y : Fin (m + 3), (cycleGraph (m + 3)).Adj x y → K.Adj x y
      · have hAllV : ∀ x : Fin (m + 3), x ∈ K.verts := fun x ↦ by
          have hadj : (cycleGraph (m + 3)).Adj x (x + 1) := by
            rw [cycleGraph_adj]; right; simp
          exact K.edge_vert (hAll x (x + 1) hadj)
        let eKC : K.coe ≃g cycleGraph (m + 3) :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, hAllV x⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := fun {x y} ↦ ⟨fun h ↦ hAll x.1 y.1 h, fun h ↦ K.adj_sub h⟩ }
        exact Or.inr (Or.inr (isCycleBlock_iff.mpr ⟨hB, m + 3, hi3, ⟨eBK.trans eKC⟩⟩))
      · push Not at hAll
        obtain ⟨a, b, hab, hNotK⟩ := hAll
        obtain ⟨eDC⟩ := cycleGraph_deleteEdges_iso_pathGraph hi3 hab
        let G' := (cycleGraph (m + 3)).deleteEdges {s(a, b)}
        let K' : G'.Subgraph :=
          { verts := K.verts
            Adj x y := K.Adj x y
            adj_sub := fun {x y} hxy ↦ deleteEdges_adj.mpr ⟨K.adj_sub hxy, fun hEq ↦
              (Sym2.eq_iff.mp hEq).elim (fun ⟨hx, hy⟩ ↦ hNotK (hx ▸ hy ▸ hxy))
                (fun ⟨hx, hy⟩ ↦ hNotK (hx ▸ hy ▸ hxy.symm))⟩
            edge_vert := K.edge_vert
            symm := K.symm }
        let eKK' : K.coe ≃g K'.coe := { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }
        let eBK' : H.coe.induce B ≃g K'.coe := eBK.trans eKK'
        have hAcycG' : G'.IsAcyclic := fun v p hp ↦
          (isAcyclic_pathGraph (m + 3)) (p.map eDC.toHom) (hp.map eDC.injective)
        have hTreeK' : K'.coe.IsTree := ⟨eBK'.connected_iff.mp hB.connected, hAcycG'.subgraph K'⟩
        have hNoCutK' : ∀ v, ¬ K'.coe.IsCutVertex v := fun v hCut ↦ by
          obtain ⟨u, rfl⟩ := eBK'.surjective v
          exact hB.not_isCutVertex u ((eBK'.isCutVertex_iff (v := u)).mp hCut)
        let _ : Fintype K'.verts := Fintype.ofFinite _
        let _ : Fintype B := Fintype.ofFinite _
        have hCardB : B.ncard ≤ 2 := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_congr eBK'.toEquiv]
          exact card_le_two_of_isTree_forall_not_isCutVertex hTreeK' hNoCutK'
        exact Or.inr (Or.inl (isEdgeBlock_iff.mpr ⟨hB, le_antisymm hCardB h2B⟩))

/-- **Problem 5.4** (`main.tex:1009-1013`): classifying all MBD critical cactus graphs via
cactus substructures is equivalent to every atomic MBD critical cactus graph belonging to `𝒞`. -/
theorem cactus_substructure_problem_iff_atomic_inClassC :
    (∀ {V : Type u} [Finite V] (G : SimpleGraph V) (D : Set V), G.IsCactus →
      (IsMBDCritical G D ↔ ∃ (H : G.Subgraph) (X : Set V), IsCactusSubstructure G H X ∧ D = Xᶜ)) ↔
    (∀ {V : Type u} [Finite V] (G : SimpleGraph V) (D : Set V), G.IsCactus →
      IsAtomicMBDCritical G D → InClassC G Dᶜ) := by
  constructor
  · intro hProb V _ G D hG hAtom
    obtain ⟨hCrit, hIndep, hNoIso⟩ := isAtomicMBDCritical_iff.mp hAtom
    obtain ⟨H, X, hH, rfl⟩ := (hProb G D hG).mp hCrit
    have hVerts : H.verts = Set.univ := by
      ext u; simp only [Set.mem_univ, iff_true]
      by_cases hu : u ∈ X
      · exact (isCactusSubstructure_iff.mp hH).1 hu
      · obtain ⟨w, hadj⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hNoIso u hu)
        have hwX : w ∈ X := by by_contra hwD; exact hIndep hu hwD hadj.ne hadj
        exact H.edge_vert ((SimpleGraph.Subgraph.mem_neighborSet _ _ _).mp
          (hH.neighborSet_eq hwX ▸ (SimpleGraph.mem_neighborSet G w u).mpr hadj.symm)).symm
    let eH : H.coe ≃g G :=
      { toFun := Subtype.val
        invFun := fun v ↦ ⟨v, hVerts ▸ Set.mem_univ v⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ ⟨fun hadj ↦ by
          by_cases ha : a.1 ∈ X
          · exact (SimpleGraph.Subgraph.mem_neighborSet _ _ _).mp (hH.neighborSet_eq ha ▸ hadj)
          · have hb : b.1 ∈ X := by
              by_contra hbD
              exact hIndep ha hbD hadj.ne hadj
            exact ((SimpleGraph.Subgraph.mem_neighborSet _ _ _).mp
              (hH.neighborSet_eq hb ▸ hadj.symm)).symm, fun h ↦ h.adj_sub⟩ }
    have hImg : eH '' {u : H.verts | u.1 ∈ X} = Xᶜᶜ := by
      rw [compl_compl]; ext v
      exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hv ↦ ⟨⟨v, hVerts ▸ Set.mem_univ v⟩, hv, rfl⟩⟩
    exact hImg ▸ (inClassC_iso_iff eH _).mpr hH.inClassC
  · intro hAt V _ G D hG
    refine ⟨fun hCrit ↦ ⟨atomicCoreSubgraph G D, Dᶜ, ?_, (compl_compl D).symm⟩,
      fun ⟨H, X, hH, hD⟩ ↦ hD ▸ isMBDCritical_of_isCactusSubstructure hH⟩
    obtain ⟨hAtom', hConn', _⟩ := isAtomicMBDCritical_atomicCoreGraph hCrit
    have hCactusH : (atomicCoreSubgraph G D).coe.IsCactus :=
      IsCactus.connected_subgraph hG ⟨(atomicCoreSubgraphIso G D).symm.connected_iff.mp hConn'⟩
    have hCactusCore : (atomicCoreGraph G D).IsCactus :=
      (atomicCoreSubgraphIso G D).isCactus_iff.mpr hCactusH
    have hInC := hAt (atomicCoreGraph G D) (atomicCorePredom G D) hCactusCore hAtom'
    have hImg : (atomicCoreSubgraphIso G D).symm '' (atomicCorePredom G D)ᶜ =
        {u : (atomicCoreSubgraph G D).verts | u.1 ∈ Dᶜ} := by
      ext ⟨u, hu⟩
      simp only [Set.mem_image, Set.mem_compl_iff, mem_atomicCorePredom_iff]
      refine ⟨fun ⟨v, hvD, hvEq⟩ ↦ ?_, fun huD ↦
        ⟨(atomicCoreSubgraphIso G D) ⟨u, hu⟩, by simpa using huD, by simp⟩⟩
      have hvU : v.1 = u := by simpa using congrArg Subtype.val hvEq
      exact hvU ▸ hvD
    refine isCactusSubstructure_iff.mpr ⟨fun v hv ↦ ?_,
      hImg ▸ (inClassC_iso_iff (atomicCoreSubgraphIso G D).symm _).mpr hInC, fun v hv ↦ ?_⟩
    · rw [mem_atomicCoreSubgraph_verts_iff, atomicCoreVerts_eq_biUnion_closedNeighborSet]
      exact Set.mem_biUnion hv (G.self_mem_closedNeighborSet v)
    · rw [atomicCoreSubgraph_neighborSet_eq_of_notMem hv]

end ProblemFiveFour

/-! ### 3. Concrete `fig:cactus` Critical Cactus Witnesses (`H₁` and `H₂`) -/
section FigCactusWitnesses

private abbrev DoubleOddV {V : Type*} (F : SimpleGraph V) (r : F.edgeSet → Fin 2 → ℕ) :=
  V ⊕ Σ (e : F.edgeSet) (i : Fin 2), Fin (2 * r e i)

private lemma mem_iso_image {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) {S : Set α} {z : β} : z ∈ φ '' S ↔ φ.symm z ∈ S :=
  ⟨fun ⟨w, hw, h⟩ ↦ by subst h; simpa using hw, fun h ↦ ⟨_, h, by simp⟩⟩

private def pairListGraph {n : ℕ} (edges : List (ℕ × ℕ))
    (hIrr : ∀ p ∈ edges, p.1 ≠ p.2) : SimpleGraph (Fin n) where
  Adj a b := decide ((a.1, b.1) ∈ edges ∨ (b.1, a.1) ∈ edges) = true
  symm := ⟨fun _ _ h ↦ by simp only [decide_eq_true_eq] at h ⊢; exact h.symm⟩
  loopless := ⟨fun _ h ↦ by
    simp only [decide_eq_true_eq] at h
    exact h.elim (fun hm ↦ hIrr _ hm rfl) (fun hm ↦ hIrr _ hm rfl)⟩

private lemma pairListGraph_adj {n : ℕ} {edges : List (ℕ × ℕ)}
    {hIrr : ∀ p ∈ edges, p.1 ≠ p.2} (a b : Fin n) :
    (pairListGraph (n := n) edges hIrr).Adj a b ↔ (a.1, b.1) ∈ edges ∨ (b.1, a.1) ∈ edges :=
  decide_eq_true_iff

private instance {n : ℕ} (edges : List (ℕ × ℕ)) (hIrr : ∀ p ∈ edges, p.1 ≠ p.2) :
    DecidableRel (pairListGraph (n := n) edges hIrr).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (decide ((a.1, b.1) ∈ edges ∨ (b.1, a.1) ∈ edges) = true))

private def figBaseTree5 : SimpleGraph (Fin 5) :=
  pairListGraph [(0, 1), (1, 2), (2, 3), (2, 4)] (by decide)

private instance : DecidableRel figBaseTree5.Adj :=
  inferInstanceAs (DecidableRel (pairListGraph _ _).Adj)

private lemma isTree_figBaseTree5 : figBaseTree5.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun x y ↦ ?_⟩, ?_⟩
  · have h2 : ∀ z : Fin 5, figBaseTree5.Reachable z 2 := fun z ↦ by
      fin_cases z
      · exact (Adj.reachable (show figBaseTree5.Adj 0 1 by decide)).trans
          (Adj.reachable (show figBaseTree5.Adj 1 2 by decide))
      · exact Adj.reachable (by decide)
      · exact Reachable.refl 2
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
    exact (h2 x).trans (h2 y).symm
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h4 : figBaseTree5.edgeFinset.card = 4 := by decide
    omega

private def figBaseTree9 : SimpleGraph (Fin 9) :=
  pairListGraph [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (4, 7), (7, 8)] (by decide)

private instance : DecidableRel figBaseTree9.Adj :=
  inferInstanceAs (DecidableRel (pairListGraph _ _).Adj)

private def figBaseBlack9 : Set (Fin 9) := {0, 2, 4, 6, 8}

private lemma mem_figBaseBlack9_iff (k : Fin 9) :
    k ∈ figBaseBlack9 ↔ k ∈ ({0, 2, 4, 6, 8} : Finset (Fin 9)) := by
  simp [figBaseBlack9]

private lemma inClassS_figBaseTree9 : InClassS figBaseTree9 figBaseBlack9 := by
  have hEdges : ∀ e : figBaseTree5.edgeSet, (e : Sym2 (Fin 5)) = s(0, 1) ∨
      (e : Sym2 (Fin 5)) = s(1, 2) ∨ (e : Sym2 (Fin 5)) = s(2, 3) ∨
      (e : Sym2 (Fin 5)) = s(2, 4) := fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at hs
    change s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨ s(a, b) = s(2, 4)
    fin_cases a <;> fin_cases b <;> first | exact absurd hs (by decide) | exact (by decide)
  let e01 : figBaseTree5.edgeSet := ⟨s(0, 1), by rw [mem_edgeSet]; decide⟩
  let e12 : figBaseTree5.edgeSet := ⟨s(1, 2), by rw [mem_edgeSet]; decide⟩
  let e23 : figBaseTree5.edgeSet := ⟨s(2, 3), by rw [mem_edgeSet]; decide⟩
  let e24 : figBaseTree5.edgeSet := ⟨s(2, 4), by rw [mem_edgeSet]; decide⟩
  let toF : Fin 5 ⊕ figBaseTree5.edgeSet → Fin 9
    | .inl i => ⟨2 * i.1, by omega⟩
    | .inr e => if (e : Sym2 (Fin 5)) = s(0, 1) then 1 else if (e : Sym2 (Fin 5)) = s(1, 2)
        then 3 else if (e : Sym2 (Fin 5)) = s(2, 3) then 5 else 7
  let ofF : Fin 9 → Fin 5 ⊕ figBaseTree5.edgeSet := fun k ↦ match k.1 with
    | 0 => .inl 0 | 2 => .inl 1 | 4 => .inl 2 | 6 => .inl 3 | 8 => .inl 4
    | 1 => .inr e01 | 3 => .inr e12 | 5 => .inr e23 | _ => .inr e24
  let eqv : Fin 5 ⊕ figBaseTree5.edgeSet ≃ Fin 9 :=
    { toFun := toF, invFun := ofF
      left_inv := fun x ↦ by
        rcases x with i | e
        · fin_cases i <;> rfl
        · rcases hEdges e with h | h | h | h <;>
            [have : e = e01 := Subtype.ext h; have : e = e12 := Subtype.ext h;
             have : e = e23 := Subtype.ext h; have : e = e24 := Subtype.ext h] <;>
            subst this <;> simp [toF, ofF, e01, e12, e23, e24]
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  have hAdj01 : ∀ (i : Fin 5),
      (figBaseTree9.Adj ⟨2 * i.1, by omega⟩ 1 ↔ i ∈ s((0 : Fin 5), 1)) ∧
      (figBaseTree9.Adj ⟨2 * i.1, by omega⟩ 3 ↔ i ∈ s((1 : Fin 5), 2)) ∧
      (figBaseTree9.Adj ⟨2 * i.1, by omega⟩ 5 ↔ i ∈ s((2 : Fin 5), 3)) ∧
      (figBaseTree9.Adj ⟨2 * i.1, by omega⟩ 7 ↔ i ∈ s((2 : Fin 5), 4)) := by decide
  have hNoEven : ∀ i j : Fin 5,
      ¬ figBaseTree9.Adj ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩ := by decide
  have hToF : toF (.inr e01) = 1 ∧ toF (.inr e12) = 3 ∧ toF (.inr e23) = 5 ∧
      toF (.inr e24) = 7 := by simp only [toF, e01, e12, e23, e24]; decide
  have hOdd : ∀ e, toF (.inr e) ∈ ({1, 3, 5, 7} : Finset (Fin 9)) := fun e ↦ by
    dsimp only [toF]; split_ifs <;> decide
  have hNoOdd : ∀ u ∈ ({1, 3, 5, 7} : Finset (Fin 9)),
      ∀ v ∈ ({1, 3, 5, 7} : Finset (Fin 9)), ¬ figBaseTree9.Adj u v := by decide
  let iso : subdivideGraph figBaseTree5 ≃g figBaseTree9 :=
    { toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ by
        change figBaseTree9.Adj (toF a) (toF b) ↔ (subdivideGraph figBaseTree5).Adj a b
        rcases a with i | e <;> rcases b with j | e'
        · dsimp only [toF]
          exact iff_of_false (hNoEven i j) (subdivideGraph_adj_inl_inl _ _ _)
        · rw [subdivideGraph_adj_inl_inr]
          rcases hEdges e' with h | h | h | h <;>
            [have : e' = e01 := Subtype.ext h; have : e' = e12 := Subtype.ext h;
             have : e' = e23 := Subtype.ext h; have : e' = e24 := Subtype.ext h] <;>
            subst this
          · rw [hToF.1]; exact (hAdj01 i).1
          · rw [hToF.2.1]; exact (hAdj01 i).2.1
          · rw [hToF.2.2.1]; exact (hAdj01 i).2.2.1
          · rw [hToF.2.2.2]; exact (hAdj01 i).2.2.2
        · rw [figBaseTree9.adj_comm, (subdivideGraph figBaseTree5).adj_comm,
            subdivideGraph_adj_inl_inr]
          rcases hEdges e with h | h | h | h <;>
            [have : e = e01 := Subtype.ext h; have : e = e12 := Subtype.ext h;
             have : e = e23 := Subtype.ext h; have : e = e24 := Subtype.ext h] <;>
            subst this
          · rw [hToF.1]; exact (hAdj01 j).1
          · rw [hToF.2.1]; exact (hAdj01 j).2.1
          · rw [hToF.2.2.1]; exact (hAdj01 j).2.2.1
          · rw [hToF.2.2.2]; exact (hAdj01 j).2.2.2
        · exact iff_of_false (hNoOdd _ (hOdd e) _ (hOdd e')) (subdivideGraph_adj_inr_inr _ _ _) }
  have hIsoApply : ∀ z, iso z = toF z := fun _ ↦ rfl
  refine inClassS_iff_exists_tree.mpr ⟨Fin 5, figBaseTree5, iso, isTree_figBaseTree5, ?_⟩
  ext k
  simp only [Set.mem_image, subdivideBlackSet_def, Set.mem_range, mem_figBaseBlack9_iff, hIsoApply]
  refine ⟨fun ⟨_, ⟨i, rfl⟩, hk⟩ ↦ hk ▸ by fin_cases i <;> decide, fun hk ↦ ?_⟩
  fin_cases k <;> try exact absurd hk (by decide)
  · exact ⟨.inl 0, ⟨0, rfl⟩, rfl⟩
  · exact ⟨.inl 1, ⟨1, rfl⟩, rfl⟩
  · exact ⟨.inl 2, ⟨2, rfl⟩, rfl⟩
  · exact ⟨.inl 3, ⟨3, rfl⟩, rfl⟩
  · exact ⟨.inl 4, ⟨4, rfl⟩, rfl⟩

/-- First concrete atomic MBD critical cactus graph `H₁` from Figure 4 (`\label{fig:cactus}`,
`main.tex:766-806`). -/
def figCactusOne : SimpleGraph (Fin 13) :=
  pairListGraph [(0, 9), (9, 10), (10, 1), (0, 11), (11, 12), (12, 1),
    (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (4, 7), (7, 8)] (by decide)

theorem figCactusOne_adj (a b : Fin 13) :
    figCactusOne.Adj a b ↔
      (a.1, b.1) ∈ [(0, 9), (9, 10), (10, 1), (0, 11), (11, 12), (12, 1),
        (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (4, 7), (7, 8)] ∨
      (b.1, a.1) ∈ [(0, 9), (9, 10), (10, 1), (0, 11), (11, 12), (12, 1),
        (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (4, 7), (7, 8)] :=
  pairListGraph_adj a b

private instance : DecidableRel figCactusOne.Adj :=
  inferInstanceAs (DecidableRel (pairListGraph _ _).Adj)

/-- Predominated (white) vertex set `{1, 3, 5, 7, 9, 11}` (`v2, v4, v6, v8, v10, v12`) of `H₁`
(`main.tex:796-803`). -/
def figCactusOnePredom : Set (Fin 13) := {1, 3, 5, 7, 9, 11}

theorem figCactusOnePredom_def :
    figCactusOnePredom = ({1, 3, 5, 7, 9, 11} : Set (Fin 13)) := by rfl

@[simp] theorem mem_figCactusOnePredom_iff (k : Fin 13) :
    k ∈ figCactusOnePredom ↔ k ∈ ({1, 3, 5, 7, 9, 11} : Finset (Fin 13)) := by
  simp [figCactusOnePredom_def]

/-- `(H₁, X(H₁))` belongs to the cactus class `𝒞`. -/
theorem inClassC_figCactusOne : InClassC figCactusOne figCactusOnePredomᶜ := by
  let e01 : figBaseTree9.edgeSet := ⟨s(0, 1), by rw [mem_edgeSet]; decide⟩
  let r : figBaseTree9.edgeSet → Fin 2 → ℕ := fun e _ ↦ if e = e01 then 1 else 0
  have hS : ∀ {e i}, Fin (2 * r e i) → e = e01 := fun {e _} j ↦
    by_contra fun hne ↦ absurd j.2 (by simp [r, hne])
  have hJ : ∀ {e i} (j : Fin (2 * r e i)), j.1 < 2 := fun {e i} j ↦ by
    obtain rfl := @hS e i j; exact Nat.lt_of_lt_of_eq j.2 (by simp [r])
  have hBW := eq_edgeBlackEnd_edgeWhiteEnd_of_eq inClassS_figBaseTree9 (e := e01)
    (by simp [mem_figBaseBlack9_iff]) rfl
  let toF : DoubleOddV figBaseTree9 r → Fin 13
    | .inl k => k.castLT (by omega)
    | .inr ⟨_, 0, j⟩ => if j.1 = 0 then 9 else 10
    | .inr ⟨_, 1, j⟩ => if j.1 = 0 then 11 else 12
  let ofF : Fin 13 → DoubleOddV figBaseTree9 r := fun k ↦
    if hk : k.1 < 9 then .inl ⟨k.1, hk⟩
    else match k.1 with
      | 9 => .inr ⟨e01, 0, ⟨0, by simp [r]⟩⟩ | 10 => .inr ⟨e01, 0, ⟨1, by simp [r]⟩⟩
      | 11 => .inr ⟨e01, 1, ⟨0, by simp [r]⟩⟩ | _ => .inr ⟨e01, 1, ⟨1, by simp [r]⟩⟩
  have hLeft : ∀ z, ofF (toF z) = z := fun z ↦ by
    rcases z with k | ⟨e, i, j⟩
    · have := k.2; simp [toF, ofF, this]
    · obtain rfl := @hS e i j
      have hj := @hJ e01 i j
      fin_cases i <;> rcases (show j.1 = 0 ∨ j.1 = 1 by omega) with h0 | h0 <;>
        simp [toF, ofF, h0, Fin.ext_iff]
  have hRight : ∀ k : Fin 13, toF (ofF k) = k := fun k ↦ by fin_cases k <;> simp [toF, ofF]
  have hTL : ∀ x, toF (.inl x) = x.castLT (by omega) := fun _ ↦ rfl
  have hTR : ∀ i j, toF (.inr ⟨e01, i, j⟩) =
      if i = 0 then (if j.1 = 0 then 9 else 10) else (if j.1 = 0 then 11 else 12) :=
    fun i j ↦ by fin_cases i <;> rfl
  have hBase : ∀ x y : Fin 9, figCactusOne.Adj (x.castLT (by omega)) (y.castLT (by omega)) ↔
      figBaseTree9.Adj x y ∧ s(x, y) ≠ s(0, 1) := by decide
  have hInlInr : ∀ (x : Fin 9) (i j : Fin 2),
      figCactusOne.Adj (x.castLT (by omega)) (if i = 0 then (if j.1 = 0 then 9 else 10)
        else (if j.1 = 0 then 11 else 12)) ↔ ((x = 0 ∧ j.1 = 0) ∨ (x = 1 ∧ j.1 + 1 = 2)) := by
    decide
  have hInrInr : ∀ (i₁ j₁ i₂ j₂ : Fin 2),
      figCactusOne.Adj (if i₁ = 0 then (if j₁.1 = 0 then 9 else 10)
          else (if j₁.1 = 0 then 11 else 12))
        (if i₂ = 0 then (if j₂.1 = 0 then 9 else 10)
          else (if j₂.1 = 0 then 11 else 12)) ↔
        (i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)) := by decide
  let eIso : doubleOddReplaceFamily figBaseTree9 inClassS_figBaseTree9 r ≃g figCactusOne :=
    { toEquiv := ⟨toF, ofF, hLeft, hRight⟩
      map_rel_iff' := fun {a b} ↦ by
        change figCactusOne.Adj (toF a) (toF b) ↔
          (doubleOddReplaceFamily figBaseTree9 inClassS_figBaseTree9 r).Adj a b
        rcases a with x | ⟨e₁, i₁, j₁⟩ <;> rcases b with y | ⟨e₂, i₂, j₂⟩
        · rw [hTL, hTL, doubleOddReplaceFamily_adj_inl_inl, hBase x y]
          refine and_congr_right fun hxy ↦ ⟨fun h e he ↦ ?_, fun h heq ↦ ?_⟩
          · by_cases heq : e = e01
            · subst heq; exact absurd he.symm h
            · left; simp [r, heq]
          · have h01 := h ⟨s(x, y), figBaseTree9.mem_edgeSet.mpr hxy⟩ rfl
            have : (⟨s(x, y), figBaseTree9.mem_edgeSet.mpr hxy⟩ : figBaseTree9.edgeSet) = e01 :=
              Subtype.ext heq
            simp [r, this] at h01
        · obtain rfl := @hS e₂ i₂ j₂
          rw [hTL, hTR, doubleOddReplaceFamily_adj_inl_inr]
          simpa [r, hBW.1, hBW.2] using hInlInr x i₂ ⟨j₂.1, @hJ e01 i₂ j₂⟩
        · obtain rfl := @hS e₁ i₁ j₁
          rw [hTR, hTL, doubleOddReplaceFamily_adj_inr_inl, SimpleGraph.adj_comm]
          simpa [r, hBW.1, hBW.2] using hInlInr y i₁ ⟨j₁.1, @hJ e01 i₁ j₁⟩
        · obtain rfl := @hS e₁ i₁ j₁; obtain rfl := @hS e₂ i₂ j₂
          rw [hTR, hTR, doubleOddReplaceFamily_adj_inr_inr]
          simpa using hInrInr i₁ ⟨j₁.1, @hJ e01 i₁ j₁⟩ i₂ ⟨j₂.1, @hJ e01 i₂ j₂⟩ }
  have hImg : eIso '' doubleOddReplaceFamilyBlack figBaseBlack9 r = figCactusOnePredomᶜ := by
    ext k; rw [mem_iso_image]
    fin_cases k <;> simp [eIso, toF, ofF, mem_figBaseBlack9_iff]
  exact hImg ▸
    (inClassC_iso_iff eIso _).mpr (InClassC.of_doubleOddReplaceFamily inClassS_figBaseTree9 r)

/-- `H₁` is a cactus graph. -/
theorem isCactus_figCactusOne : figCactusOne.IsCactus := inClassC_figCactusOne.isCactus

/-- `(H₁, {1, 3, 5, 7, 9, 11})` is atomic MBD critical (`fig:cactus`). -/
theorem isAtomicMBDCritical_figCactusOne :
    IsAtomicMBDCritical figCactusOne figCactusOnePredom :=
  (compl_compl figCactusOnePredom) ▸ isAtomicMBDCritical_of_inClassC inClassC_figCactusOne

/-- Second concrete atomic MBD critical cactus graph `H₂` from Figure 4 (`\label{fig:cactus}`,
`main.tex:809-860`). -/
def figCactusTwo : SimpleGraph (Fin 15) :=
  pairListGraph [(0, 1), (1, 9), (9, 10), (10, 2), (1, 11), (11, 12), (12, 2), (2, 3),
    (2, 13), (13, 14), (14, 3), (3, 4), (4, 5), (5, 6), (4, 7), (7, 8)] (by decide)

theorem figCactusTwo_adj (a b : Fin 15) :
    figCactusTwo.Adj a b ↔
      (a.1, b.1) ∈ [(0, 1), (1, 9), (9, 10), (10, 2), (1, 11), (11, 12), (12, 2), (2, 3),
        (2, 13), (13, 14), (14, 3), (3, 4), (4, 5), (5, 6), (4, 7), (7, 8)] ∨
      (b.1, a.1) ∈ [(0, 1), (1, 9), (9, 10), (10, 2), (1, 11), (11, 12), (12, 2), (2, 3),
        (2, 13), (13, 14), (14, 3), (3, 4), (4, 5), (5, 6), (4, 7), (7, 8)] :=
  pairListGraph_adj a b

private instance : DecidableRel figCactusTwo.Adj :=
  inferInstanceAs (DecidableRel (pairListGraph _ _).Adj)

/-- Predominated (white) vertex set `{1, 3, 5, 7, 10, 12, 13}` (`v2, v4, v6, v8, v11, v13, v14`)
of `H₂` (`main.tex:849-856`). -/
def figCactusTwoPredom : Set (Fin 15) := {1, 3, 5, 7, 10, 12, 13}

theorem figCactusTwoPredom_def :
    figCactusTwoPredom = ({1, 3, 5, 7, 10, 12, 13} : Set (Fin 15)) := by rfl

@[simp] theorem mem_figCactusTwoPredom_iff (k : Fin 15) :
    k ∈ figCactusTwoPredom ↔ k ∈ ({1, 3, 5, 7, 10, 12, 13} : Finset (Fin 15)) := by
  simp [figCactusTwoPredom_def]

/-- `(H₂, X(H₂))` belongs to the cactus class `𝒞`. -/
theorem inClassC_figCactusTwo : InClassC figCactusTwo figCactusTwoPredomᶜ := by
  let e21 : figBaseTree9.edgeSet := ⟨s(2, 1), by rw [mem_edgeSet]; decide⟩
  let e23 : figBaseTree9.edgeSet := ⟨s(2, 3), by rw [mem_edgeSet]; decide⟩
  have h21_23 : e21 ≠ e23 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  let r : figBaseTree9.edgeSet → Fin 2 → ℕ :=
    fun e i ↦ if e = e21 then 1 else if e = e23 ∧ i = 1 then 1 else 0
  have hS : ∀ {e i}, Fin (2 * r e i) → (e = e21 ∨ (e = e23 ∧ i = 1)) := fun {e i} j ↦ by
    by_contra hNot; have := j.2; push Not at hNot
    by_cases he3 : e = e23
    · subst he3; simp [r, h21_23.symm, hNot.2 rfl] at this
    · simp [r, hNot.1, he3] at this
  have hJ : ∀ {e i} (j : Fin (2 * r e i)), j.1 < 2 := fun {e i} j ↦ by
    rcases @hS e i j with rfl | ⟨rfl, rfl⟩
    · exact Nat.lt_of_lt_of_eq j.2 (by simp [r])
    · exact Nat.lt_of_lt_of_eq j.2 (by simp [r, h21_23.symm])
  have hBW1 := eq_edgeBlackEnd_edgeWhiteEnd_of_eq inClassS_figBaseTree9 (e := e21)
    (by simp [mem_figBaseBlack9_iff]) rfl
  have hBW3 := eq_edgeBlackEnd_edgeWhiteEnd_of_eq inClassS_figBaseTree9 (e := e23)
    (by simp [mem_figBaseBlack9_iff]) rfl
  let toF : DoubleOddV figBaseTree9 r → Fin 15
    | .inl k => k.castLT (by omega)
    | .inr ⟨e, i, j⟩ => if e = e21 then
        (if i = 0 then (if j.1 = 0 then 10 else 9) else (if j.1 = 0 then 12 else 11))
      else (if j.1 = 0 then 13 else 14)
  let ofF : Fin 15 → DoubleOddV figBaseTree9 r := fun k ↦
    if hk : k.1 < 9 then .inl ⟨k.1, hk⟩
    else match k.1 with
      | 9 => .inr ⟨e21, 0, ⟨1, by simp [r]⟩⟩ | 10 => .inr ⟨e21, 0, ⟨0, by simp [r]⟩⟩
      | 11 => .inr ⟨e21, 1, ⟨1, by simp [r]⟩⟩ | 12 => .inr ⟨e21, 1, ⟨0, by simp [r]⟩⟩
      | 13 => .inr ⟨e23, 1, ⟨0, by simp [r, h21_23.symm]⟩⟩
      | _ => .inr ⟨e23, 1, ⟨1, by simp [r, h21_23.symm]⟩⟩
  have hTL : ∀ x, toF (.inl x) = x.castLT (by omega) := fun _ ↦ rfl
  have hT21 : ∀ i j, toF (.inr ⟨e21, i, j⟩) =
      if i = 0 then (if j.1 = 0 then 10 else 9) else (if j.1 = 0 then 12 else 11) :=
    fun _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hT23 : ∀ i j, toF (.inr ⟨e23, i, j⟩) = if j.1 = 0 then 13 else 14 :=
    fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h h21_23.symm
  have hLeft : ∀ z, ofF (toF z) = z := fun z ↦ by
    rcases z with k | ⟨e, i, j⟩
    · have := k.2; simp [toF, ofF, this]
    · rcases @hS e i j with rfl | ⟨rfl, rfl⟩
      · fin_cases i <;> rcases (show j.1 = 0 ∨ j.1 = 1 by have := hJ j; omega) with h0 | h0
        · obtain rfl : j = ⟨0, by simp [r]⟩ := Fin.ext h0; rw [hT21]; rfl
        · obtain rfl : j = ⟨1, by simp [r]⟩ := Fin.ext h0; rw [hT21]; rfl
        · obtain rfl : j = ⟨0, by simp [r]⟩ := Fin.ext h0; rw [hT21]; rfl
        · obtain rfl : j = ⟨1, by simp [r]⟩ := Fin.ext h0; rw [hT21]; rfl
      · rcases (show j.1 = 0 ∨ j.1 = 1 by have := hJ j; omega) with h0 | h0
        · obtain rfl : j = ⟨0, by simp [r, h21_23.symm]⟩ := Fin.ext h0; rw [hT23]; rfl
        · obtain rfl : j = ⟨1, by simp [r, h21_23.symm]⟩ := Fin.ext h0; rw [hT23]; rfl
  have hRight : ∀ k : Fin 15, toF (ofF k) = k := fun k ↦ by
    fin_cases k <;> simp [toF, ofF] <;> simp [h21_23.symm]
  have hBase : ∀ x y : Fin 9, figCactusTwo.Adj (x.castLT (by omega)) (y.castLT (by omega)) ↔
      figBaseTree9.Adj x y ∧ s(x, y) ≠ s(2, 1) := by decide
  have hInl21 : ∀ (x : Fin 9) (i j : Fin 2),
      figCactusTwo.Adj (x.castLT (by omega)) (if i = 0 then (if j.1 = 0 then 10 else 9)
        else (if j.1 = 0 then 12 else 11)) ↔ ((x = 2 ∧ j.1 = 0) ∨ (x = 1 ∧ j.1 + 1 = 2)) := by
    decide
  have hInl23 : ∀ (x : Fin 9) (j : Fin 2),
      figCactusTwo.Adj (x.castLT (by omega)) (if j.1 = 0 then 13 else 14) ↔
        ((x = 2 ∧ j.1 = 0) ∨ (x = 3 ∧ j.1 + 1 = 2)) := by decide
  have h2121 : ∀ (i₁ j₁ i₂ j₂ : Fin 2),
      figCactusTwo.Adj (if i₁ = 0 then (if j₁.1 = 0 then 10 else 9)
          else (if j₁.1 = 0 then 12 else 11))
        (if i₂ = 0 then (if j₂.1 = 0 then 10 else 9)
          else (if j₂.1 = 0 then 12 else 11)) ↔
        (i₁ = i₂ ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)) := by decide
  have h2323 : ∀ (j₁ j₂ : Fin 2),
      figCactusTwo.Adj (if j₁.1 = 0 then 13 else 14) (if j₂.1 = 0 then 13 else 14) ↔
        (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) := by decide
  have h2123 : ∀ (i₁ j₁ j₂ : Fin 2), ¬ figCactusTwo.Adj (if i₁ = 0 then (if j₁.1 = 0 then 10
      else 9) else (if j₁.1 = 0 then 12 else 11)) (if j₂.1 = 0 then 13 else 14) := by decide
  let eIso : doubleOddReplaceFamily figBaseTree9 inClassS_figBaseTree9 r ≃g figCactusTwo :=
    { toEquiv := ⟨toF, ofF, hLeft, hRight⟩
      map_rel_iff' := fun {a b} ↦ by
        change figCactusTwo.Adj (toF a) (toF b) ↔
          (doubleOddReplaceFamily figBaseTree9 inClassS_figBaseTree9 r).Adj a b
        rcases a with x | ⟨e₁, i₁, j₁⟩ <;> rcases b with y | ⟨e₂, i₂, j₂⟩
        · rw [hTL, hTL, doubleOddReplaceFamily_adj_inl_inl, hBase x y]
          refine and_congr_right fun hxy ↦ ⟨fun h e he ↦ ?_, fun h heq ↦ ?_⟩
          · by_cases heq1 : e = e21
            · subst heq1; exact absurd he.symm h
            · left; by_cases heq3 : e = e23
              · subst heq3; simp [r, heq1]
              · simp [r, heq1, heq3]
          · have h21 := h ⟨s(x, y), figBaseTree9.mem_edgeSet.mpr hxy⟩ rfl
            have : (⟨s(x, y), figBaseTree9.mem_edgeSet.mpr hxy⟩ : figBaseTree9.edgeSet) = e21 :=
              Subtype.ext heq
            simp [r, this] at h21
        · rcases @hS e₂ i₂ j₂ with rfl | ⟨rfl, rfl⟩
          · rw [hTL, hT21, doubleOddReplaceFamily_adj_inl_inr]
            simpa [r, hBW1.1, hBW1.2] using hInl21 x i₂ ⟨j₂.1, hJ j₂⟩
          · rw [hTL, hT23, doubleOddReplaceFamily_adj_inl_inr]
            simpa [r, h21_23.symm, hBW3.1, hBW3.2] using hInl23 x ⟨j₂.1, hJ j₂⟩
        · rcases @hS e₁ i₁ j₁ with rfl | ⟨rfl, rfl⟩
          · rw [hT21, hTL, doubleOddReplaceFamily_adj_inr_inl, SimpleGraph.adj_comm]
            simpa [r, hBW1.1, hBW1.2] using hInl21 y i₁ ⟨j₁.1, hJ j₁⟩
          · rw [hT23, hTL, doubleOddReplaceFamily_adj_inr_inl, SimpleGraph.adj_comm]
            simpa [r, h21_23.symm, hBW3.1, hBW3.2] using hInl23 y ⟨j₁.1, hJ j₁⟩
        · rcases @hS e₁ i₁ j₁ with rfl | ⟨rfl, rfl⟩ <;> rcases @hS e₂ i₂ j₂ with rfl | ⟨rfl, rfl⟩
          · rw [hT21, hT21, doubleOddReplaceFamily_adj_inr_inr]
            simpa using h2121 i₁ ⟨j₁.1, hJ j₁⟩ i₂ ⟨j₂.1, hJ j₂⟩
          · rw [hT21, hT23, doubleOddReplaceFamily_adj_inr_inr]
            simp only [h21_23, false_and, iff_false]
            exact h2123 i₁ ⟨j₁.1, hJ j₁⟩ ⟨j₂.1, hJ j₂⟩
          · rw [hT23, hT21, doubleOddReplaceFamily_adj_inr_inr, SimpleGraph.adj_comm]
            simp only [h21_23.symm, false_and, iff_false]
            exact h2123 i₂ ⟨j₂.1, hJ j₂⟩ ⟨j₁.1, hJ j₁⟩
          · rw [hT23, hT23, doubleOddReplaceFamily_adj_inr_inr]
            simpa using h2323 ⟨j₁.1, hJ j₁⟩ ⟨j₂.1, hJ j₂⟩ }
  have hImg : eIso '' doubleOddReplaceFamilyBlack figBaseBlack9 r = figCactusTwoPredomᶜ := by
    ext k; rw [mem_iso_image]
    fin_cases k <;> simp [eIso, toF, ofF, mem_figBaseBlack9_iff]
  exact hImg ▸
    (inClassC_iso_iff eIso _).mpr (InClassC.of_doubleOddReplaceFamily inClassS_figBaseTree9 r)

/-- `H₂` is a cactus graph. -/
theorem isCactus_figCactusTwo : figCactusTwo.IsCactus := inClassC_figCactusTwo.isCactus

/-- `(H₂, {1, 3, 5, 7, 10, 12, 13})` is atomic MBD critical (`fig:cactus`). -/
theorem isAtomicMBDCritical_figCactusTwo :
    IsAtomicMBDCritical figCactusTwo figCactusTwoPredom :=
  (compl_compl figCactusTwoPredom) ▸ isAtomicMBDCritical_of_inClassC inClassC_figCactusTwo

end FigCactusWitnesses
end Papers.arxiv_2503_11907
