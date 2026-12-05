module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, Peter F. Stadler,
   "Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs",
   arXiv:2502.11791, https://arxiv.org/abs/2502.11791. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11791.QuasiBestMatch

/-!
# Forbidden Induced Subgraphs for Undirected 2-Quasi Best Match Graphs

Formalizes Section 3 (`\label{thm:P6free}`–`\label{cor:strictly_P6_C6}`) of Korchmaros and
Stadler, *Forbidden configurations and dominating bicliques in undirected 2-quasi best match
graphs* (`arXiv:2502.11791`), under standard Lean axioms:

1. **$(P_6, C_6)$-freeness (`thm:P6free`)**:
   every `un2qBMG` is `P_6`-free (`isPathFree_six_of_isUnTwoQBMG`), `C_6`-free
   (`isCycleFree_six_of_isUnTwoQBMG`), and `C_l`-free for every `l ≥ 6`
   (`isCycleFree_of_six_le_of_isUnTwoQBMG`).
2. **Chordal bipartiteness (`cor:chordal_bip`)**:
   every `un2qBMG` is a `P_6`-free chordal bipartite graph (`isChordalBipartite_of_isUnTwoQBMG`).
3. **$\mathrm{Sunlet}_4$ and strict containment (`thm:extra_forbidden`, `cor:strictly_P6_C6`)**:
   defines the `8`-vertex `sunletFourGraph` ($\mathrm{Sunlet}_4$), proves it is `(P_6, C_6)`-free
   and bipartite (hence `P_6`-free chordal bipartite), yet is not an `un2qBMG`
   (`not_isUnTwoQBMG_sunletFourGraph`, `isSunletFourFree_of_isUnTwoQBMG`), establishing
   strict containment of `un2qBMG`s in `P_6`-free chordal bipartite graphs
   (`exists_isChordalBipartite_isPathFree_six_not_isUnTwoQBMG`).

## Main declarations

- `isPathFree_six_of_isUnTwoQBMG`, `isCycleFree_six_of_isUnTwoQBMG`,
  `isCycleFree_of_six_le_of_isUnTwoQBMG`, `isChordalBipartite_of_isUnTwoQBMG`
- `sunletFourGraph`, `isBipartite_sunletFourGraph`, `isPathFree_six_sunletFourGraph`,
  `isCycleFree_six_sunletFourGraph`, `not_isUnTwoQBMG_sunletFourGraph`,
  `exists_isChordalBipartite_isPathFree_six_not_isUnTwoQBMG`

## Source correspondence

- `\label{thm:P6free}`: `isPathFree_six_of_isUnTwoQBMG`, `isCycleFree_six_of_isUnTwoQBMG`.
- `\label{cor:chordal_bip}`: `isChordalBipartite_of_isUnTwoQBMG`.
- `\label{thm:extra_forbidden}`: `not_isUnTwoQBMG_sunletFourGraph`,
  `isSunletFourFree_of_isUnTwoQBMG`.
- `\label{cor:strictly_P6_C6}`: `exists_isChordalBipartite_isPathFree_six_not_isUnTwoQBMG`.
-/

@[expose] public section

namespace Papers.arxiv_2502_11791

universe u

/-! ### 1. `(P_6, C_6)`-Freeness and Chordal Bipartiteness (`thm:P6free`, `cor:chordal_bip`) -/

section P6C6Free

/-- No finite `2qBMG` can have `pathGraph 6` as its inclusive underlying simple graph. -/
private lemma not_isTwoQBMG_of_toSimpleGraph_eq_pathSix
    {D : Digraph (Fin 6)} (hD : IsTwoQBMG D)
    (hG : D.toSimpleGraphInclusive = SimpleGraph.pathGraph 6) : False := by
  obtain ⟨hloop, -, hN1, hN2, hN3⟩ := isTwoQBMG_iff_loopless_bipartite.mp hD
  have hN1' := (isN1Free_iff_not_hasN1Config_of_isLoopless hloop).mp hN1
  have hadj_iff : ∀ u v : Fin 6, (D.Adj u v ∨ D.Adj v u) ↔
      (SimpleGraph.pathGraph 6).Adj u v := by
    intro u v
    rw [← hG, toSimpleGraphInclusive_adj_iff hloop]
  have adj_or : ∀ i : Fin 5, D.Adj i.castSucc i.succ ∨ D.Adj i.succ i.castSucc := fun i ↦ by
    refine (hadj_iff i.castSucc i.succ).mpr ?_
    simp [SimpleGraph.pathGraph_adj, Fin.val_castSucc]
  have no_edge : ∀ u v : Fin 6, ¬ (SimpleGraph.pathGraph 6).Adj u v → ¬ D.Adj u v := fun u v h h1 ↦
    h ((hadj_iff u v).mp (.inl h1))
  have no_03 : ¬ D.Adj 0 3 := no_edge 0 3 (by decide)
  have no_30 : ¬ D.Adj 3 0 := no_edge 3 0 (by decide)
  have no_14 : ¬ D.Adj 1 4 := no_edge 1 4 (by decide)
  have no_41 : ¬ D.Adj 4 1 := no_edge 4 1 (by decide)
  have no_25 : ¬ D.Adj 2 5 := no_edge 2 5 (by decide)
  have no_52 : ¬ D.Adj 5 2 := no_edge 5 2 (by decide)
  have hN2' := isBiTransitive_iff.mp hN2
  rcases adj_or 0 with h01 | h10
  · rcases adj_or 1 with h12 | h21
    · rcases adj_or 2 with h23 | h32
      · exact no_03 (hN2' h01 h12 h23)
      · exact hN1' 0 1 2 3 ⟨by decide, no_03, no_30, h01, h32, h12⟩
    · have h23 : D.Adj 2 3 := (adj_or 2).resolve_right fun h32 ↦
        hN1' 3 2 1 0 ⟨by decide, no_30, no_03, h32, h01, h21⟩
      have h43 : D.Adj 4 3 := (adj_or 3).resolve_left fun h34 ↦ by
        rcases adj_or 4 with h45 | h54
        · exact no_25 (hN2' h23 h34 h45)
        · exact hN1' 2 3 4 5 ⟨by decide, no_25, no_52, h23, h54, h34⟩
      have h45 : D.Adj 4 5 := (adj_or 4).resolve_right fun h54 ↦
        hN1' 5 4 3 2 ⟨by decide, no_52, no_25, h54, h23, h43⟩
      rcases hN3 (by decide : (2 : Fin 6) ≠ 4) ⟨3, h23, h43⟩ with hsub | hsub
      · exact no_41 (hsub h21)
      · exact no_25 (hsub h45)
  · rcases adj_or 1 with h12 | h21
    · have h23 : D.Adj 2 3 := (adj_or 2).resolve_right fun h32 ↦ by
        rcases adj_or 3 with h34 | h43
        · rcases hN3 (by decide : (1 : Fin 6) ≠ 3) ⟨2, h12, h32⟩ with hsub | hsub
          · exact no_30 (hsub h10)
          · exact no_14 (hsub h34)
        · exact hN1' 4 3 2 1 ⟨by decide, no_41, no_14, h43, h12, h32⟩
      rcases adj_or 3 with h34 | h43
      · exact no_14 (hN2' h12 h23 h34)
      · exact hN1' 1 2 3 4 ⟨by decide, no_14, no_41, h12, h43, h23⟩
    · have h23 : D.Adj 2 3 := (adj_or 2).resolve_right fun h32 ↦
        no_30 (hN2' h32 h21 h10)
      have h34 : D.Adj 3 4 := (adj_or 3).resolve_right fun h43 ↦ by
        rcases adj_or 4 with h45 | h54
        · rcases hN3 (by decide : (2 : Fin 6) ≠ 4) ⟨3, h23, h43⟩ with hsub | hsub
          · exact no_41 (hsub h21)
          · exact no_25 (hsub h45)
        · exact hN1' 5 4 3 2 ⟨by decide, no_52, no_25, h54, h23, h43⟩
      rcases adj_or 4 with h45 | h54
      · exact no_25 (hN2' h23 h34 h45)
      · exact hN1' 2 3 4 5 ⟨by decide, no_25, no_52, h23, h54, h34⟩

/-- No finite `2qBMG` can have `cycleGraph 6` as its inclusive underlying simple graph. -/
private lemma not_isTwoQBMG_of_toSimpleGraph_eq_cycleSix
    {D : Digraph (Fin 6)} (hD : IsTwoQBMG D)
    (hG : D.toSimpleGraphInclusive = SimpleGraph.cycleGraph 6) : False := by
  obtain ⟨hloop, -, hN1, hN2, hN3⟩ := isTwoQBMG_iff_loopless_bipartite.mp hD
  have hN1' := (isN1Free_iff_not_hasN1Config_of_isLoopless hloop).mp hN1
  have hadj_iff : ∀ u v : Fin 6, (D.Adj u v ∨ D.Adj v u) ↔
      (SimpleGraph.cycleGraph 6).Adj u v := by
    intro u v
    rw [← hG, toSimpleGraphInclusive_adj_iff hloop]
  have adj_or : ∀ i : Fin 5, D.Adj i.castSucc i.succ ∨ D.Adj i.succ i.castSucc := fun i ↦ by
    refine (hadj_iff i.castSucc i.succ).mpr ?_
    fin_cases i <;> decide
  have no_edge : ∀ u v : Fin 6, ¬ (SimpleGraph.cycleGraph 6).Adj u v → ¬ D.Adj u v := fun u v h h1 ↦
    h ((hadj_iff u v).mp (.inl h1))
  have no_03 : ¬ D.Adj 0 3 := no_edge 0 3 (by decide)
  have no_30 : ¬ D.Adj 3 0 := no_edge 3 0 (by decide)
  have no_14 : ¬ D.Adj 1 4 := no_edge 1 4 (by decide)
  have no_41 : ¬ D.Adj 4 1 := no_edge 4 1 (by decide)
  have no_25 : ¬ D.Adj 2 5 := no_edge 2 5 (by decide)
  have no_52 : ¬ D.Adj 5 2 := no_edge 5 2 (by decide)
  have hN2' := isBiTransitive_iff.mp hN2
  rcases adj_or 0 with h01 | h10
  · rcases adj_or 1 with h12 | h21
    · rcases adj_or 2 with h23 | h32
      · exact no_03 (hN2' h01 h12 h23)
      · exact hN1' 0 1 2 3 ⟨by decide, no_03, no_30, h01, h32, h12⟩
    · have h23 : D.Adj 2 3 := (adj_or 2).resolve_right fun h32 ↦
        hN1' 3 2 1 0 ⟨by decide, no_30, no_03, h32, h01, h21⟩
      have h43 : D.Adj 4 3 := (adj_or 3).resolve_left fun h34 ↦ by
        rcases adj_or 4 with h45 | h54
        · exact no_25 (hN2' h23 h34 h45)
        · exact hN1' 2 3 4 5 ⟨by decide, no_25, no_52, h23, h54, h34⟩
      have h45 : D.Adj 4 5 := (adj_or 4).resolve_right fun h54 ↦
        hN1' 5 4 3 2 ⟨by decide, no_52, no_25, h54, h23, h43⟩
      rcases hN3 (by decide : (2 : Fin 6) ≠ 4) ⟨3, h23, h43⟩ with hsub | hsub
      · exact no_41 (hsub h21)
      · exact no_25 (hsub h45)
  · rcases adj_or 1 with h12 | h21
    · have h23 : D.Adj 2 3 := (adj_or 2).resolve_right fun h32 ↦ by
        rcases adj_or 3 with h34 | h43
        · rcases hN3 (by decide : (1 : Fin 6) ≠ 3) ⟨2, h12, h32⟩ with hsub | hsub
          · exact no_30 (hsub h10)
          · exact no_14 (hsub h34)
        · exact hN1' 4 3 2 1 ⟨by decide, no_41, no_14, h43, h12, h32⟩
      rcases adj_or 3 with h34 | h43
      · exact no_14 (hN2' h12 h23 h34)
      · exact hN1' 1 2 3 4 ⟨by decide, no_14, no_41, h12, h43, h23⟩
    · have h23 : D.Adj 2 3 := (adj_or 2).resolve_right fun h32 ↦
        no_30 (hN2' h32 h21 h10)
      have h34 : D.Adj 3 4 := (adj_or 3).resolve_right fun h43 ↦ by
        rcases adj_or 4 with h45 | h54
        · rcases hN3 (by decide : (2 : Fin 6) ≠ 4) ⟨3, h23, h43⟩ with hsub | hsub
          · exact no_41 (hsub h21)
          · exact no_25 (hsub h45)
        · exact hN1' 5 4 3 2 ⟨by decide, no_52, no_25, h54, h23, h43⟩
      rcases adj_or 4 with h45 | h54
      · exact no_25 (hN2' h23 h34 h45)
      · exact hN1' 2 3 4 5 ⟨by decide, no_25, no_52, h23, h54, h34⟩

/-- `SimpleGraph.pathGraph 6` is not an `un2qBMG`. -/
theorem not_isUnTwoQBMG_pathGraph_six : ¬ IsUnTwoQBMG (SimpleGraph.pathGraph 6) := by
  rintro ⟨D, hD, hG⟩
  exact not_isTwoQBMG_of_toSimpleGraph_eq_pathSix hD hG

/-- `SimpleGraph.cycleGraph 6` is not an `un2qBMG`. -/
theorem not_isUnTwoQBMG_cycleGraph_six : ¬ IsUnTwoQBMG (SimpleGraph.cycleGraph 6) := by
  rintro ⟨D, hD, hG⟩
  exact not_isTwoQBMG_of_toSimpleGraph_eq_cycleSix hD hG

private noncomputable def isoInduceRange {V : Type u} {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (e : H ↪g G) : H ≃g G.induce (Set.range e) where
  toFun i := ⟨e i, i, rfl⟩
  invFun x := Classical.choose x.2
  left_inv i := e.injective (Classical.choose_spec (⟨e i, i, rfl⟩ : Set.range e).2)
  right_inv x := Subtype.ext (Classical.choose_spec x.2)
  map_rel_iff' {i j} := by
    change G.Adj (e i) (e j) ↔ H.Adj i j
    exact e.map_adj_iff

private lemma false_of_isUnTwoQBMG_embedding {V : Type u} {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} [Nonempty W] (hG : IsUnTwoQBMG G) (hH : ¬ IsUnTwoQBMG H)
    (e : H ↪g G) : False := by
  have hS : (Set.range e).Nonempty := ⟨e (Classical.arbitrary W), Classical.arbitrary W, rfl⟩
  exact hH ((hG.induce hS).of_iso (isoInduceRange e).symm)

/-- Any `un2qBMG` is `P_6`-free. -/
theorem isPathFree_six_of_isUnTwoQBMG {V : Type u} {G : SimpleGraph V}
    (hG : IsUnTwoQBMG G) : IsPathFree G 6 :=
  ⟨fun e ↦ false_of_isUnTwoQBMG_embedding hG not_isUnTwoQBMG_pathGraph_six e⟩

/-- Any `un2qBMG` is `C_6`-free. -/
theorem isCycleFree_six_of_isUnTwoQBMG {V : Type u} {G : SimpleGraph V}
    (hG : IsUnTwoQBMG G) : IsCycleFree G 6 :=
  ⟨fun e ↦ false_of_isUnTwoQBMG_embedding hG not_isUnTwoQBMG_cycleGraph_six e⟩

/-- Every `un2qBMG` is `C_l`-free for every `l ≥ 6`. -/
theorem isCycleFree_of_six_le_of_isUnTwoQBMG {V : Type u} {G : SimpleGraph V}
    (hG : IsUnTwoQBMG G) {l : ℕ} (hl : 6 ≤ l) : IsCycleFree G l := by
  rcases eq_or_lt_of_le hl with rfl | hgt
  · exact isCycleFree_six_of_isUnTwoQBMG hG
  · exact (isPathFree_six_of_isUnTwoQBMG hG).isCycleFree_of_seven_le hgt

/-- Every `un2qBMG` is a `P_6`-free chordal bipartite graph. -/
theorem isChordalBipartite_of_isUnTwoQBMG {V : Type u} {G : SimpleGraph V}
    (hG : IsUnTwoQBMG G) : IsChordalBipartite G ∧ IsPathFree G 6 :=
  ⟨isChordalBipartite_of_isBipartite_of_isPathFree_six_of_isCycleFree_six
      hG.isBipartite (isPathFree_six_of_isUnTwoQBMG hG) (isCycleFree_six_of_isUnTwoQBMG hG),
    isPathFree_six_of_isUnTwoQBMG hG⟩

end P6C6Free

/-! ### 2. The $\mathrm{Sunlet}_4$ Graph and Strict Inclusion (`thm:extra_forbidden`,
`cor:strictly_P6_C6`) -/

section SunletFour

/-- Boolean adjacency predicate for the `8`-vertex $\mathrm{Sunlet}_4$ graph. -/
def sunletAdjBool (u v : Fin 8) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 2 && v == 4) || (u == 4 && v == 2) ||
  (u == 4 && v == 6) || (u == 6 && v == 4) ||
  (u == 6 && v == 0) || (u == 0 && v == 6) ||
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 4 && v == 5) || (u == 5 && v == 4) ||
  (u == 6 && v == 7) || (u == 7 && v == 6)

/-- The 8-vertex $\mathrm{Sunlet}_4$ graph: a `4`-cycle `0-2-4-6-0` with pendant leaves
`1, 3, 5, 7` attached respectively via `0-1, 2-3, 4-5, 6-7`. -/
def sunletFourGraph : SimpleGraph (Fin 8) where
  Adj u v := sunletAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance for `sunletFourGraph`. -/
instance : DecidableRel sunletFourGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (sunletAdjBool u v = true))

/-- Explicit adjacency characterization for `sunletFourGraph`. -/
lemma sunletFourGraph_adj_iff (u v : Fin 8) :
    sunletFourGraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
      (u = 4 ∧ v = 6) ∨ (u = 6 ∧ v = 4) ∨
      (u = 6 ∧ v = 0) ∨ (u = 0 ∧ v = 6) ∨
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
      (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 6) := by
  fin_cases u <;> fin_cases v <;> decide

/-- `sunletFourGraph` is bipartite. -/
theorem isBipartite_sunletFourGraph : sunletFourGraph.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun i : Fin 8 ↦ if i = 0 ∨ i = 4 ∨ i = 3 ∨ i = 7 then 0 else 1) ?_⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

private lemma mem_core_of_two_adj_sunlet {u x y : Fin 8} (hxy : x ≠ y)
    (hux : sunletFourGraph.Adj u x) (huy : sunletFourGraph.Adj u y) :
    u ∈ ({0, 2, 4, 6} : Finset (Fin 8)) := by
  rw [sunletFourGraph_adj_iff] at hux huy
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hxy' : x.val ≠ y.val := Fin.val_ne_of_ne hxy
  rcases hux with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp_all

private lemma sunlet_core_adj_of_ne_adj {a b c : Fin 8}
    (ha : a ∈ ({0, 2, 4, 6} : Finset (Fin 8)))
    (hb : b ∈ ({0, 2, 4, 6} : Finset (Fin 8)))
    (hc : c ∈ ({0, 2, 4, 6} : Finset (Fin 8)))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnab : ¬ sunletFourGraph.Adj a b) : sunletFourGraph.Adj a c := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    simp_all [sunletFourGraph_adj_iff]

/-- `sunletFourGraph` is `P_6`-free. -/
theorem isPathFree_six_sunletFourGraph : IsPathFree sunletFourGraph 6 := by
  refine ⟨fun e ↦ ?_⟩
  have hcore : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
      e i ∈ ({0, 2, 4, 6} : Finset (Fin 8)) := by
    intro i hi
    have hpair : ∃ j₁ j₂ : Fin 6, j₁ ≠ j₂ ∧
        (SimpleGraph.pathGraph 6).Adj i j₁ ∧ (SimpleGraph.pathGraph 6).Adj i j₂ := by
      fin_cases i
      · exact absurd hi (by decide)
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨1, 3, by decide, by decide, by decide⟩
      · exact ⟨2, 4, by decide, by decide, by decide⟩
      · exact ⟨3, 5, by decide, by decide, by decide⟩
      · exact absurd hi (by decide)
    obtain ⟨j₁, j₂, hne, h1, h2⟩ := hpair
    exact mem_core_of_two_adj_sunlet (e.injective.ne hne)
      (e.map_adj_iff.mpr h1) (e.map_adj_iff.mpr h2)
  have h1 : e 1 ∈ ({0, 2, 4, 6} : Finset (Fin 8)) := hcore 1 (by decide)
  have h3 : e 3 ∈ ({0, 2, 4, 6} : Finset (Fin 8)) := hcore 3 (by decide)
  have h4 : e 4 ∈ ({0, 2, 4, 6} : Finset (Fin 8)) := hcore 4 (by decide)
  have h13 : ¬ sunletFourGraph.Adj (e 1) (e 3) := mt e.map_adj_iff.mp (by decide)
  have h14 : sunletFourGraph.Adj (e 1) (e 4) :=
    sunlet_core_adj_of_ne_adj h1 h3 h4 (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) h13
  exact absurd (e.map_adj_iff.mp h14) (by decide)

/-- `sunletFourGraph` is `C_6`-free. -/
theorem isCycleFree_six_sunletFourGraph : IsCycleFree sunletFourGraph 6 := by
  refine ⟨fun e ↦ ?_⟩
  have hcore : ∀ i : Fin 6, e i ∈ ({0, 2, 4, 6} : Finset (Fin 8)) := by
    intro i
    have hpair : ∃ j₁ j₂ : Fin 6, j₁ ≠ j₂ ∧
        (SimpleGraph.cycleGraph 6).Adj i j₁ ∧ (SimpleGraph.cycleGraph 6).Adj i j₂ := by
      fin_cases i
      · exact ⟨5, 1, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨1, 3, by decide, by decide, by decide⟩
      · exact ⟨2, 4, by decide, by decide, by decide⟩
      · exact ⟨3, 5, by decide, by decide, by decide⟩
      · exact ⟨4, 0, by decide, by decide, by decide⟩
    obtain ⟨j₁, j₂, hne, h1, h2⟩ := hpair
    exact mem_core_of_two_adj_sunlet (e.injective.ne hne)
      (e.map_adj_iff.mpr h1) (e.map_adj_iff.mpr h2)
  have hcard : (Finset.univ.image e).card ≤ ({0, 2, 4, 6} : Finset (Fin 8)).card :=
    Finset.card_le_card fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hcore i
  rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin] at hcard
  have h4 : ({0, 2, 4, 6} : Finset (Fin 8)).card = 4 := by decide
  omega

/-- `sunletFourGraph` is a `P_6`-free chordal bipartite graph. -/
theorem isChordalBipartite_sunletFourGraph :
    IsChordalBipartite sunletFourGraph ∧ IsPathFree sunletFourGraph 6 :=
  ⟨isChordalBipartite_of_isBipartite_of_isPathFree_six_of_isCycleFree_six
      isBipartite_sunletFourGraph isPathFree_six_sunletFourGraph isCycleFree_six_sunletFourGraph,
    isPathFree_six_sunletFourGraph⟩

/-- $\mathrm{Sunlet}_4$ is not an `un2qBMG`.
In `sunletFourGraph` (`0-2-4-6-0` with pendants `0-1, 2-3, 4-5, 6-7`), the two cases on the
orientation of pendant `1-0` both force a violation of `(N1)`, `(N2)`, or `(N3)`. -/
theorem not_isUnTwoQBMG_sunletFourGraph : ¬ IsUnTwoQBMG sunletFourGraph := by
  rintro ⟨D, hD, hG⟩
  obtain ⟨hloop, -, hN1, hN2, hN3⟩ := isTwoQBMG_iff_loopless_bipartite.mp hD
  have hN1' := (isN1Free_iff_not_hasN1Config_of_isLoopless hloop).mp hN1
  have hadj_iff : ∀ u v : Fin 8, (D.Adj u v ∨ D.Adj v u) ↔ sunletFourGraph.Adj u v := by
    intro u v
    rw [← hG, toSimpleGraphInclusive_adj_iff hloop]
  have adj_or : ∀ u v : Fin 8, sunletFourGraph.Adj u v → D.Adj u v ∨ D.Adj v u := fun u v h ↦
    (hadj_iff u v).mpr h
  have no_edge : ∀ u v : Fin 8, ¬ sunletFourGraph.Adj u v → ¬ D.Adj u v := fun u v h h1 ↦
    h ((hadj_iff u v).mp (.inl h1))
  have no_05 : ¬ D.Adj 0 5 := no_edge 0 5 (by decide)
  have no_63 : ¬ D.Adj 6 3 := no_edge 6 3 (by decide)
  have hN2' := isBiTransitive_iff.mp hN2
  have no_pendant_in : ∀ (p₁ c₁ c₂ p₂ c₃ p₃ : Fin 8),
      [p₁, c₁, c₂, p₂].Nodup → [p₁, c₁, c₃, p₃].Nodup →
      [p₃, c₃, c₁, p₁].Nodup → [p₂, c₂, c₁, p₁].Nodup → c₂ ≠ c₃ →
      D.Adj p₁ c₁ →
      sunletFourGraph.Adj c₁ c₂ → sunletFourGraph.Adj c₂ p₂ →
      sunletFourGraph.Adj c₁ c₃ → sunletFourGraph.Adj c₃ p₃ →
      ¬ sunletFourGraph.Adj p₁ p₂ → ¬ sunletFourGraph.Adj p₁ p₃ →
      ¬ sunletFourGraph.Adj c₂ p₃ → ¬ sunletFourGraph.Adj c₃ p₂ →
      False := by
    intro p₁ c₁ c₂ p₂ c₃ p₃ hnd4a hnd4b hnd4c hnd4d hne₂₃
      hp₁c₁ hc₁₂ hc₂p₂ hc₁₃ hc₃p₃ hp₁p₂ hp₁p₃ hc₂p₃ hc₃p₂
    have hc₂c₁ : D.Adj c₂ c₁ := (adj_or c₁ c₂ hc₁₂).resolve_left fun hc₁c₂ ↦ by
      rcases adj_or c₂ p₂ hc₂p₂ with hc₂p₂_d | hp₂c₂_d
      · exact no_edge p₁ p₂ hp₁p₂ (hN2' hp₁c₁ hc₁c₂ hc₂p₂_d)
      · exact hN1' p₁ c₁ c₂ p₂ ⟨hnd4a, no_edge p₁ p₂ hp₁p₂,
          no_edge p₂ p₁ (fun h ↦ hp₁p₂ h.symm), hp₁c₁, hp₂c₂_d, hc₁c₂⟩
    have hc₃c₁ : D.Adj c₃ c₁ := (adj_or c₁ c₃ hc₁₃).resolve_left fun hc₁c₃ ↦ by
      rcases adj_or c₃ p₃ hc₃p₃ with hc₃p₃_d | hp₃c₃_d
      · exact no_edge p₁ p₃ hp₁p₃ (hN2' hp₁c₁ hc₁c₃ hc₃p₃_d)
      · exact hN1' p₁ c₁ c₃ p₃ ⟨hnd4b, no_edge p₁ p₃ hp₁p₃,
          no_edge p₃ p₁ (fun h ↦ hp₁p₃ h.symm), hp₁c₁, hp₃c₃_d, hc₁c₃⟩
    have hc₃p₃' : D.Adj c₃ p₃ := (adj_or c₃ p₃ hc₃p₃).resolve_right fun hp₃c₃_d ↦
      hN1' p₃ c₃ c₁ p₁ ⟨hnd4c, no_edge p₃ p₁ (fun h ↦ hp₁p₃ h.symm), no_edge p₁ p₃ hp₁p₃,
        hp₃c₃_d, hp₁c₁, hc₃c₁⟩
    have hc₂p₂' : D.Adj c₂ p₂ := (adj_or c₂ p₂ hc₂p₂).resolve_right fun hp₂c₂_d ↦
      hN1' p₂ c₂ c₁ p₁ ⟨hnd4d, no_edge p₂ p₁ (fun h ↦ hp₁p₂ h.symm), no_edge p₁ p₂ hp₁p₂,
        hp₂c₂_d, hp₁c₁, hc₂c₁⟩
    rcases hN3 hne₂₃ ⟨c₁, hc₂c₁, hc₃c₁⟩ with hsub | hsub
    · exact no_edge c₃ p₂ (fun h ↦ hc₃p₂ h) (hsub hc₂p₂')
    · exact no_edge c₂ p₃ (fun h ↦ hc₂p₃ h) (hsub hc₃p₃')
  have h01 : D.Adj 0 1 := (adj_or 0 1 (by decide)).resolve_right fun h10 ↦
    no_pendant_in 1 0 2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
      h10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have h23 : D.Adj 2 3 := (adj_or 2 3 (by decide)).resolve_right fun h32 ↦
    no_pendant_in 3 2 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      h32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have h45 : D.Adj 4 5 := (adj_or 4 5 (by decide)).resolve_right fun h54 ↦
    no_pendant_in 5 4 2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
      h54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have h67 : D.Adj 6 7 := (adj_or 6 7 (by decide)).resolve_right fun h76 ↦
    no_pendant_in 7 6 4 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      h76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have case_dir : ∀ (a b c pa pb pc : Fin 8),
      a ≠ c → D.Adj a pa → D.Adj b pb → D.Adj c pc →
      sunletFourGraph.Adj b c → ¬ D.Adj c pa → ¬ D.Adj a pc → D.Adj a b → False := by
    intro a b c pa pb pc hac hapa hbpb hcpc hbc hcpa hapc hab
    have hbc_d : D.Adj b c := (adj_or b c hbc).resolve_right fun hcb ↦ by
      rcases hN3 hac ⟨b, hab, hcb⟩ with hsub | hsub
      · exact hcpa (hsub hapa)
      · exact hapc (hsub hcpc)
    exact hapc (hN2' hab hbc_d hcpc)
  rcases adj_or 0 2 (by decide) with h02 | h20
  · exact case_dir 0 2 4 1 3 5 (by decide) h01 h23 h45 (by decide)
      (no_edge 4 1 (by decide)) no_05 h02
  · exact case_dir 2 0 6 3 1 7 (by decide) h23 h01 h67 (by decide) no_63
      (no_edge 2 7 (by decide)) h20

/-- Every `un2qBMG` is `sunletFourGraph`-free. -/
theorem isSunletFourFree_of_isUnTwoQBMG {V : Type u} {G : SimpleGraph V}
    (hG : IsUnTwoQBMG G) : IsEmpty (sunletFourGraph ↪g G) :=
  ⟨fun e ↦ false_of_isUnTwoQBMG_embedding hG not_isUnTwoQBMG_sunletFourGraph e⟩

/-- Strict inclusion: there exists a finite `(P_6, C_6)`-free chordal bipartite graph that is not
an `un2qBMG`. -/
theorem exists_isChordalBipartite_isPathFree_six_not_isUnTwoQBMG :
    ∃ G : SimpleGraph (Fin 8), IsChordalBipartite G ∧ IsPathFree G 6 ∧ ¬ IsUnTwoQBMG G :=
  ⟨sunletFourGraph, isChordalBipartite_sunletFourGraph.1, isPathFree_six_sunletFourGraph,
    not_isUnTwoQBMG_sunletFourGraph⟩

end SunletFour

end Papers.arxiv_2502_11791
