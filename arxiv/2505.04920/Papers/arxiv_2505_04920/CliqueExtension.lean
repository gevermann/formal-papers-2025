module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Attach
public import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.KSudoku

/-!
# Edge-Clique Attachments and Clique-Apex Extension Bounds

Formalization under standard Lean axioms of edge-clique attachments `attachCliqueOnEdge G u v m`
and Theorems 3.5--3.6 and Corollary 3.7 of Nair, Lakshmanan S., and Arumugam (`arXiv:2505.04920v1`,
`k-sudoku_number.tex`, lines 323--330, 364--388): the bipartite
edge-clique supergraph bound $\mathrm{sn}(H) \le \mathrm{sn}(G, m) + m - 3$, the two-sided
bounds $\mathrm{sn}(H) \le \mathrm{sn}(G, \omega(G) + 1) \le \mathrm{sn}(H) + \omega(G) - 1$ for
clique-apex extensions, and the sufficient equality criterion $|K \setminus S| \le 1$ or
$w \notin S$.

## Main declarations

- **Edge-clique attachment carrier**: `attachCliqueOnEdge`, `attachCliqueOnEdge_def`,
  `attachCliqueOnEdge_adj_inl_inl`, `attachCliqueOnEdge_adj_inr_inr`,
  `attachCliqueOnEdge_adj_inl_inr`, `attachCliqueOnEdge_adj_inr_inl`,
  `instDecidableRelAttachCliqueOnEdgeAdj`, `attachCliqueOnEdgeInlEmb`,
  `connected_attachCliqueOnEdge`, `attachCliqueSet`, `attachCliqueSet_def`,
  `mem_attachCliqueSet_inl`, `mem_attachCliqueSet_inr`, `attachCliqueInduceIso`,
  `chromaticNumber_attachCliqueOnEdge_of_isBipartite`.
- **Edge-clique supergraph bound (Theorem 3.5)**: `chromaticSudokuNumber_attachCliqueOnEdge_le`.
- **Clique-apex extension bounds (Theorem 3.6 & Corollary 3.7)**:
  `connected_attachGraph_bot_unit`, `chromaticNumber_attachGraph_clique`,
  `chromaticSudokuNumber_attachGraph_clique_le`,
  `kSudokuNumber_le_chromaticSudokuNumber_attachGraph_clique_add`,
  `chromaticSudokuNumber_attachGraph_clique_eq_of_sub_le_one`,
  `chromaticNumber_and_cliqueNum_of_isBipartite_of_adj`,
  `chromaticSudokuNumber_attachGraph_edge_le`,
  `kSudokuNumber_three_le_chromaticSudokuNumber_attachGraph_edge_add_one`.

## Source correspondence

Corresponds to Section 3 of `k-sudoku_number.tex`
(`arXiv:2505.04920v1`, lines 323--330, 364--388):
- Edge-clique carrier & Theorem 3.5: `attachCliqueOnEdge`, `attachCliqueInduceIso`,
  `chromaticNumber_attachCliqueOnEdge_of_isBipartite`,
  `chromaticSudokuNumber_attachCliqueOnEdge_le`.
- Theorem 3.6 & Corollary 3.7: `chromaticSudokuNumber_attachGraph_clique_le`,
  `kSudokuNumber_le_chromaticSudokuNumber_attachGraph_clique_add`,
  `chromaticSudokuNumber_attachGraph_clique_eq_of_sub_le_one`,
  `chromaticSudokuNumber_attachGraph_edge_le`,
  `kSudokuNumber_three_le_chromaticSudokuNumber_attachGraph_edge_add_one`.

## Formalization Notes

In Theorem 3.6 and Corollary 3.7 (lines 371--388), $\mathrm{sn}(H) \le \mathrm{sn}(G, \chi(G) + 1)$
always holds, whereas the reverse inequality fails in general; the sharp general reverse bound
$\mathrm{sn}(G, \omega(G) + 1) \le \mathrm{sn}(H) + \omega(G) - 1$, sufficient equality
criterion, and a $10$-vertex connected bipartite counterexample are formalized across this module
and `CliqueExtCounterexample.lean`.
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

/-! ### 1. Canonical Edge-Clique Attachment `attachCliqueOnEdge` -/

section AttachCliqueOnEdge

/-- The graph obtained from `G` by attaching `m - 2` new pairwise-adjacent vertices `Fin (m - 2)`
each joined precisely to `u` and `v` in `G`. When `G.Adj u v` and `2 ≤ m`, the vertices `u`, `v`,
and `Fin (m - 2)` form an induced `m`-clique sharing the edge `{u, v}` with `G`. -/
def attachCliqueOnEdge {V : Type*} (G : SimpleGraph V) (u v : V) (m : ℕ) :
    SimpleGraph (V ⊕ Fin (m - 2)) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr a, .inr b => a ≠ b
    | .inl x, .inr _ => x = u ∨ x = v
    | .inr _, .inl x => x = u ∨ x = v
  symm := ⟨fun p q h ↦ by cases p <;> cases q <;> [exact h.symm; exact h; exact h; exact h.symm]⟩
  loopless := ⟨fun p h ↦ by cases p with | inl x => exact G.irrefl h | inr a => exact h rfl⟩

/-- Definitional characterization of adjacency in `attachCliqueOnEdge`. -/
lemma attachCliqueOnEdge_def {V : Type*} (G : SimpleGraph V) (u v : V) (m : ℕ)
    {p q : V ⊕ Fin (m - 2)} :
    (attachCliqueOnEdge G u v m).Adj p q ↔ match p, q with
      | .inl x, .inl y => G.Adj x y
      | .inr a, .inr b => a ≠ b
      | .inl x, .inr _ => x = u ∨ x = v
      | .inr _, .inl x => x = u ∨ x = v := by
  unfold attachCliqueOnEdge
  cases p <;> cases q <;> rfl

/-- Adjacency of two base vertices in `attachCliqueOnEdge G u v m`. -/
@[simp, grind =] theorem attachCliqueOnEdge_adj_inl_inl {V : Type*} {G : SimpleGraph V}
    {u v x y : V} {m : ℕ} : (attachCliqueOnEdge G u v m).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  unfold attachCliqueOnEdge; rfl

/-- Adjacency of two clique-extension vertices in `attachCliqueOnEdge G u v m`. -/
@[simp, grind =] theorem attachCliqueOnEdge_adj_inr_inr {V : Type*} {G : SimpleGraph V} {u v : V}
    {m : ℕ} {a b : Fin (m - 2)} :
    (attachCliqueOnEdge G u v m).Adj (.inr a) (.inr b) ↔ a ≠ b := by
  unfold attachCliqueOnEdge; rfl

/-- Adjacency between a base vertex and an attached clique vertex in `attachCliqueOnEdge`. -/
@[simp, grind =] theorem attachCliqueOnEdge_adj_inl_inr {V : Type*} {G : SimpleGraph V}
    {u v x : V} {m : ℕ} {a : Fin (m - 2)} :
    (attachCliqueOnEdge G u v m).Adj (.inl x) (.inr a) ↔ x = u ∨ x = v := by
  unfold attachCliqueOnEdge; rfl

/-- Adjacency between an attached clique vertex and a base vertex in `attachCliqueOnEdge`. -/
@[simp, grind =] theorem attachCliqueOnEdge_adj_inr_inl {V : Type*} {G : SimpleGraph V}
    {u v x : V} {m : ℕ} {a : Fin (m - 2)} :
    (attachCliqueOnEdge G u v m).Adj (.inr a) (.inl x) ↔ x = u ∨ x = v := by
  unfold attachCliqueOnEdge; rfl

/-- Decidable adjacency instance for `attachCliqueOnEdge`. -/
instance instDecidableRelAttachCliqueOnEdgeAdj {V : Type*} (G : SimpleGraph V) (u v : V) (m : ℕ)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (attachCliqueOnEdge G u v m).Adj
  | .inl _, .inl _ => decidable_of_iff _ attachCliqueOnEdge_adj_inl_inl.symm
  | .inr _, .inr _ => decidable_of_iff _ attachCliqueOnEdge_adj_inr_inr.symm
  | .inl _, .inr _ => decidable_of_iff _ attachCliqueOnEdge_adj_inl_inr.symm
  | .inr _, .inl _ => decidable_of_iff _ attachCliqueOnEdge_adj_inr_inl.symm

/-- Canonical induced graph embedding of `G` into `attachCliqueOnEdge G u v m` via `Sum.inl`. -/
@[expose, simps!] def attachCliqueOnEdgeInlEmb {V : Type*} (G : SimpleGraph V) (u v : V) (m : ℕ) :
    G ↪g attachCliqueOnEdge G u v m where
  toFun := Sum.inl; inj' := Sum.inl_injective; map_rel_iff' := attachCliqueOnEdge_adj_inl_inl

/-- Attaching `Fin (m - 2)` on any vertex pair `(u, v)` of a connected graph `G` preserves
connectedness. -/
theorem connected_attachCliqueOnEdge {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) (m : ℕ) : (attachCliqueOnEdge G u v m).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl u, fun p ↦ ?_⟩
  rcases p with x | a
  · exact (hG.preconnected u x).map (attachCliqueOnEdgeInlEmb G u v m).toHom
  · exact Adj.reachable (by simp)

/-- The vertex subset `{Sum.inl u, Sum.inl v} ∪ Set.range Sum.inr` spanning the attached clique in
`attachCliqueOnEdge G u v m`. -/
def attachCliqueSet {V : Type*} (u v : V) (m : ℕ) : Set (V ⊕ Fin (m - 2)) :=
  {Sum.inl u, Sum.inl v} ∪ Set.range Sum.inr

/-- Definitional unfolding of `attachCliqueSet`. -/
lemma attachCliqueSet_def {V : Type*} (u v : V) (m : ℕ) :
    attachCliqueSet u v m = {Sum.inl u, Sum.inl v} ∪ Set.range Sum.inr := by
  unfold attachCliqueSet; rfl

/-- Membership characterization for `Sum.inl x ∈ attachCliqueSet u v m`. -/
@[simp, grind =] theorem mem_attachCliqueSet_inl {V : Type*} {u v x : V} {m : ℕ} :
    Sum.inl x ∈ attachCliqueSet u v m ↔ x = u ∨ x = v := by
  rw [attachCliqueSet_def]
  simp

/-- Every right summand `Sum.inr a` belongs to `attachCliqueSet u v m`. -/
@[simp] theorem mem_attachCliqueSet_inr {V : Type*} {u v : V} {m : ℕ} (a : Fin (m - 2)) :
    Sum.inr a ∈ attachCliqueSet u v m := by
  rw [attachCliqueSet_def]
  exact Or.inr ⟨a, rfl⟩

/-- When `G.Adj u v` and `2 ≤ m`, the induced subgraph on `attachCliqueSet u v m` in
`attachCliqueOnEdge G u v m` is isomorphic to `completeGraph (Fin m)`. -/
noncomputable def attachCliqueInduceIso {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {m : ℕ} (hm : 2 ≤ m) :
    (attachCliqueOnEdge G u v m).induce (attachCliqueSet u v m) ≃g completeGraph (Fin m) := by
  classical
  have huv_ne : u ≠ v := G.ne_of_adj huv
  refine
    { toFun := fun z ↦ match z.1 with
        | .inl x => if x = u then ⟨0, by omega⟩ else ⟨1, by omega⟩
        | .inr a => ⟨a.1 + 2, by omega⟩
      invFun := fun k ↦ if h0 : k.1 = 0 then ⟨.inl u, by simp⟩
        else if h1 : k.1 = 1 then ⟨.inl v, by simp⟩
        else ⟨.inr ⟨k.1 - 2, by omega⟩, mem_attachCliqueSet_inr _⟩
      left_inv := fun ⟨z, hz⟩ ↦ ?_, right_inv := fun k ↦ ?_, map_rel_iff' := @fun x y ↦ ?_ }
  · rcases z with x | a
    · rcases mem_attachCliqueSet_inl.mp hz with rfl | rfl <;> simp [huv_ne.symm]
    · ext; have h1 : ¬ a.1 + 2 = 1 := by omega
      simp [h1]
  · by_cases h0 : k.1 = 0
    · ext; simp [h0]
    · by_cases h1 : k.1 = 1
      · ext; simp [h1, huv_ne.symm]
      · ext; simp [h0, h1]; omega
  · refine ⟨fun hne ↦ ?_, fun hadj heq ↦ ?_⟩
    · have hxy : x ≠ y := fun h ↦ hne (congrArg _ h)
      rcases x with ⟨x | a, hx⟩ <;> rcases y with ⟨y | b, hy⟩
      · rcases mem_attachCliqueSet_inl.mp hx with rfl | rfl <;>
          rcases mem_attachCliqueSet_inl.mp hy with rfl | rfl
        · exact absurd rfl hxy
        · exact huv
        · exact huv.symm
        · exact absurd rfl hxy
      · exact (attachCliqueOnEdge_adj_inl_inr (G := G) (m := m) (a := b)).mpr
          (mem_attachCliqueSet_inl.mp hx)
      · exact (attachCliqueOnEdge_adj_inr_inl (G := G) (m := m) (a := a)).mpr
          (mem_attachCliqueSet_inl.mp hy)
      · exact (attachCliqueOnEdge_adj_inr_inr (G := G) (u := u) (v := v)).mpr
          fun hab ↦ hxy (Subtype.ext (congrArg Sum.inr hab))
    · rcases x with ⟨x | a, hx⟩ <;> rcases y with ⟨y | b, hy⟩
      · by_cases hxu : x = u <;> by_cases hyu : y = u
        · subst hxu; subst hyu; exact G.irrefl hadj
        · simp [hxu, hyu, Fin.ext_iff] at heq
        · simp [hxu, hyu, Fin.ext_iff] at heq
        · have hxv := (mem_attachCliqueSet_inl.mp hx).resolve_left hxu
          have hyv := (mem_attachCliqueSet_inl.mp hy).resolve_left hyu
          subst hxv; subst hyv; exact G.irrefl hadj
      · by_cases hxu : x = u <;> simp [hxu, Fin.ext_iff] at heq
      · by_cases hyu : y = u <;> simp [hyu, Fin.ext_iff] at heq
      · change (⟨a.1 + 2, _⟩ : Fin m) = ⟨b.1 + 2, _⟩ at heq
        have hval := Fin.mk.inj heq
        exact ((attachCliqueOnEdge_adj_inr_inr (G := G) (u := u) (v := v)).mp hadj)
          (Fin.ext (by omega))

/-- Attaching an `m`-clique (`2 ≤ m`) along an edge `G.Adj u v` of a bipartite graph `G` produces a
graph of chromatic number `m`. -/
theorem chromaticNumber_attachCliqueOnEdge_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u v : V} (huv : G.Adj u v) {m : ℕ} (hm : 2 ≤ m) :
    (attachCliqueOnEdge G u v m).chromaticNumber = m := by
  apply le_antisymm
  · rw [chromaticNumber_le_iff_colorable]
    obtain ⟨c₂⟩ := hbip
    refine ⟨Coloring.mk
      (fun p ↦ match p with | .inl x => ⟨(c₂ x).1, by omega⟩ | .inr a => ⟨a.1 + 2, by omega⟩)
      fun {p q} hpq heq ↦ ?_⟩
    rcases p with x | a <;> rcases q with y | b
    · exact c₂.valid hpq (Fin.ext (Fin.mk.inj heq))
    · have hlt := (c₂ x).2; have hval := Fin.mk.inj heq; omega
    · have hlt := (c₂ y).2; have hval := Fin.mk.inj heq; omega
    · have hval := Fin.mk.inj heq
      exact (attachCliqueOnEdge_adj_inr_inr.mp hpq) (Fin.ext (by omega))
  · have emb : completeGraph (Fin m) ↪g attachCliqueOnEdge G u v m :=
      (attachCliqueInduceIso huv hm).symm.toEmbedding.trans (Embedding.induce _)
    simpa using chromaticNumber_mono_of_hom emb.toHom

end AttachCliqueOnEdge

/-! ### 2. Supergraph Bound for Edge-Clique Attachments on Bipartite Graphs -/

section EdgeCliqueSudokuBound

/-- For any finite bipartite graph `G`, edge `G.Adj u v`, and `3 ≤ m`, attaching `K_m` on `{u, v}`
satisfies `(attachCliqueOnEdge G u v m).chromaticSudokuNumber ≤ G.kSudokuNumber m + m - 3`. -/
theorem chromaticSudokuNumber_attachCliqueOnEdge_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u v : V} (huv : G.Adj u v) {m : ℕ} (hm : 3 ≤ m) :
    (attachCliqueOnEdge G u v m).chromaticSudokuNumber ≤ G.kSudokuNumber m + m - 3 := by
  classical
  let H := attachCliqueOnEdge G u v m
  rw [chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq
    (chromaticNumber_attachCliqueOnEdge_of_isBipartite hbip huv (by omega))]
  obtain ⟨SG, c₀, hSG_card, hSG⟩ := exists_isKSudokuColoring_ncard_eq (hbip.mono (by omega : 2 ≤ m))
  obtain ⟨c, hc_ext, hc_uniq⟩ := isKSudokuColoring_iff.mp hSG
  have hcuv : c u ≠ c v := c.valid huv
  let P : Finset (Fin m) := Finset.univ \ {c u, c v}
  have hP_card : P.card = m - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hcuv]
  let e : Fin (m - 2) ≃ P := (Fintype.equivFinOfCardEq (by simpa using hP_card)).symm
  have he_ne : ∀ a : Fin (m - 2), (e a).1 ≠ c u ∧ (e a).1 ≠ c v := fun a ↦ by
    have hmem := (Finset.mem_sdiff.mp (e a).2).2
    simpa [not_or] using hmem
  let C : H.Coloring (Fin m) :=
    Coloring.mk (Sum.elim c fun a ↦ (e a).1) fun {p q} hpq ↦ by
      rcases p with x | a <;> rcases q with y | b
      · exact c.valid hpq
      · rcases attachCliqueOnEdge_adj_inl_inr.mp hpq with rfl | rfl
        · exact (he_ne b).1.symm
        · exact (he_ne b).2.symm
      · rcases attachCliqueOnEdge_adj_inr_inl.mp hpq with rfl | rfl
        · exact (he_ne a).1
        · exact (he_ne a).2
      · exact fun heq ↦ (attachCliqueOnEdge_adj_inr_inr.mp hpq) (e.injective (Subtype.ext heq))
  let T : Set (Fin (m - 2)) := Set.range fun i : Fin (m - 3) ↦ (⟨i.1, by omega⟩ : Fin (m - 2))
  let SH : Set (V ⊕ Fin (m - 2)) := Sum.inl '' SG ∪ Sum.inr '' T
  have hSH_sudoku : H.IsKSudokuColoring m (C.comap (Embedding.induce SH).toHom) := by
    rw [isKSudokuColoring_iff]
    refine ⟨C, fun _ ↦ rfl, fun C' hC' ↦ DFunLike.ext _ _ fun p ↦ ?_⟩
    have hc'_eq : C'.comap (attachCliqueOnEdgeInlEmb G u v m).toHom = c := by
      refine hc_uniq _ fun x ↦ ?_
      have hxSH : (Sum.inl x.1 : V ⊕ Fin (m - 2)) ∈ SH := Or.inl ⟨x.1, x.2, rfl⟩
      exact (hC' ⟨.inl x.1, hxSH⟩).trans (hc_ext x)
    have hinl : ∀ x : V, C' (.inl x) = c x := fun x ↦ DFunLike.congr_fun hc'_eq x
    rcases p with x | a
    · exact hinl x
    · by_cases ha : a.1 < m - 3
      · have haT : a ∈ T := ⟨⟨a.1, ha⟩, rfl⟩
        exact hC' ⟨.inr a, Or.inr ⟨a, haT, rfl⟩⟩
      · let a₀ : Fin (m - 2) := ⟨m - 3, by omega⟩
        have ha_eq : a = a₀ := Fin.ext (show a.1 = m - 3 by have := a.2; omega)
        rw [ha_eq]
        have hcolP : C' (.inr a₀) ∈ P := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ C'.valid (attachCliqueOnEdge_adj_inr_inl.mpr (Or.inl rfl) :
              H.Adj (.inr a₀) (.inl u)) (h.trans (hinl u).symm),
            fun h ↦ C'.valid (attachCliqueOnEdge_adj_inr_inl.mpr (Or.inr rfl) :
              H.Adj (.inr a₀) (.inl v)) (h.trans (hinl v).symm)⟩
        obtain ⟨b, hb⟩ := e.surjective ⟨C' (.inr a₀), hcolP⟩
        have hba : b = a₀ := by
          by_contra hne
          have hblt : b.1 < m - 3 := by
            have hb_ne : b.1 ≠ m - 3 := fun hv ↦ hne (Fin.ext hv)
            omega
          have hCb : C' (.inr b) = (e b).1 := hC' ⟨.inr b, Or.inr ⟨b, ⟨⟨b.1, hblt⟩, rfl⟩, rfl⟩⟩
          exact C'.valid (attachCliqueOnEdge_adj_inr_inr.mpr hne : H.Adj (.inr b) (.inr a₀))
            (hCb.trans (congrArg Subtype.val hb))
        subst hba; exact (congrArg Subtype.val hb).symm
  have hle : (attachCliqueOnEdge G u v m).kSudokuNumber m ≤ SH.ncard :=
    kSudokuNumber_le_of_isKSudokuColoring hSH_sudoku
  have hdisj : Disjoint (Sum.inl '' SG : Set (V ⊕ Fin (m - 2))) (Sum.inr '' T) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  have hT_ncard : T.ncard = m - 3 := by
    rw [Set.ncard_range_of_injective (fun i j hij ↦ Fin.ext (Fin.mk.inj hij)), Nat.card_fin]
  have hSH_ncard : SH.ncard = G.kSudokuNumber m + (m - 3) := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective SG Sum.inl_injective,
      Set.ncard_image_of_injective T Sum.inr_injective, hSG_card, hT_ncard]
  rw [hSH_ncard] at hle; omega

end EdgeCliqueSudokuBound

/-! ### 3. Clique-Apex Extensions: Sharp Repaired Bounds and Equality Criterion -/

section CliqueApexBounds

/-- Joining a single new vertex `Sum.inl ()` to a nonempty subset `A` of a connected graph `G`
produces a connected graph. -/
theorem connected_attachGraph_bot_unit {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hG : G.Connected) (hA : A.Nonempty) :
    (attachGraph (⊥ : SimpleGraph Unit) () A G).Connected :=
  connected_attachGraph_of_connected
    ((connected_iff_exists_forall_reachable _).mpr ⟨(), fun _ ↦ Reachable.refl ()⟩) hG hA

private lemma not_colorable_of_isNClique_succ {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Finset V} (hK : G.IsNClique (k + 1) K) : ¬ G.Colorable k := by
  classical
  rintro ⟨c⟩
  have hinj : Set.InjOn c (K : Set V) := fun x hx y hy heq ↦
    Classical.byContradiction fun hne ↦ c.valid (hK.isClique hx hy hne) heq
  have hcard : (K.image c).card = k + 1 := by rw [Finset.card_image_of_injOn hinj, hK.card_eq]
  have hle : (K.image c).card ≤ k := by simpa using Finset.card_le_univ (K.image c)
  omega

/-- If `G.chromaticNumber = k` and `K` is a `k`-clique in `G`, then adding a new vertex adjacent to
every vertex of `K` yields a graph of chromatic number `k + 1`. -/
theorem chromaticNumber_attachGraph_clique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hχ : G.chromaticNumber = k) {K : Finset V} (hK : G.IsNClique k K) :
    (attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).chromaticNumber = (k + 1 : ℕ) := by
  classical
  let H := attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G
  apply le_antisymm
  · rw [chromaticNumber_le_iff_colorable]
    obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp (by rw [hχ] : G.chromaticNumber ≤ k)
    refine ⟨Coloring.mk (Sum.elim (fun _ ↦ Fin.last k) fun x ↦ (c x).castSucc) fun {p q} hpq ↦ ?_⟩
    rcases p with ⟨⟩ | x <;> rcases q with ⟨⟩ | y
    · exact False.elim hpq
    · exact (Fin.castSucc_ne_last (c y)).symm
    · exact Fin.castSucc_ne_last (c x)
    · exact (Fin.castSucc_injective k).ne (c.valid hpq)
  · have hK' : H.IsNClique (k + 1) (insert (Sum.inl ()) (K.map ⟨Sum.inr, Sum.inr_injective⟩)) := by
      refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
          Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
        rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
        · exact absurd rfl hab
        · exact ⟨rfl, hy⟩
        · exact ⟨rfl, hx⟩
        · exact hK.isClique hx hy fun hxy ↦ hab (congrArg Sum.inr hxy)
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hK.card_eq]
    by_contra hlt; push Not at hlt
    exact not_colorable_of_isNClique_succ hK'
      (chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one hlt))

/-- Upper bound for clique-apex extensions: when `G.chromaticNumber = G.cliqueNum` and `K` is a
clique of size `G.cliqueNum`, adding a new vertex joined to `K` satisfies
`(attachGraph ⊥ () K G).chromaticSudokuNumber ≤ G.kSudokuNumber (G.cliqueNum + 1)`. -/
theorem chromaticSudokuNumber_attachGraph_clique_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hχ : G.chromaticNumber = G.cliqueNum) {K : Finset V} (hK : G.IsNClique G.cliqueNum K) :
    (attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).chromaticSudokuNumber ≤
      G.kSudokuNumber (G.cliqueNum + 1) := by
  classical
  let k := G.cliqueNum
  let H := attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G
  rw [chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq
    (chromaticNumber_attachGraph_clique hχ hK)]
  obtain ⟨SG, c₀, hSG_card, hSG⟩ := exists_isKSudokuColoring_ncard_eq
    ((chromaticNumber_le_iff_colorable.mp (by rw [hχ] : G.chromaticNumber ≤ k)).mono
      (Nat.le_succ k))
  obtain ⟨c, hc_ext, hc_uniq⟩ := isKSudokuColoring_iff.mp hSG
  have hinj : Set.InjOn c (K : Set V) := fun x hx y hy heq ↦
    Classical.byContradiction fun hne ↦ c.valid (hK.isClique hx hy hne) heq
  have hsdiff_card : (Finset.univ \ K.image c).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn hinj, hK.card_eq]; omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have ha_not : a ∉ K.image c := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).2
  let C : H.Coloring (Fin (k + 1)) :=
    Coloring.mk (Sum.elim (fun _ ↦ a) c) fun {p q} hpq ↦ by
      rcases p with ⟨⟩ | x <;> rcases q with ⟨⟩ | y
      · exact False.elim hpq
      · intro h; change a = c y at h; exact ha_not (h ▸ Finset.mem_image_of_mem c hpq.2)
      · intro h; change c x = a at h; exact ha_not (h.symm ▸ Finset.mem_image_of_mem c hpq.2)
      · exact c.valid hpq
  let SH : Set (Unit ⊕ V) := Sum.inr '' SG
  have hSH : H.IsKSudokuColoring (k + 1) (C.comap (Embedding.induce SH).toHom) := by
    rw [isKSudokuColoring_iff]
    refine ⟨C, fun _ ↦ rfl, fun C' hC' ↦ DFunLike.ext _ _ fun p ↦ ?_⟩
    have hc'_eq : C'.comap (attachGraphInrEmb (⊥ : SimpleGraph Unit) () (K : Set V) G).toHom = c :=
      hc_uniq _ fun x ↦ (hC' ⟨.inr x.1, x.1, x.2, rfl⟩).trans (hc_ext x)
    have hinr : ∀ x : V, C' (.inr x) = c x := fun x ↦ DFunLike.congr_fun hc'_eq x
    rcases p with ⟨⟩ | x
    · have hnot : C' (.inl ()) ∉ K.image c := fun hmem ↦ by
        obtain ⟨u, huK, hcu⟩ := Finset.mem_image.mp hmem
        exact C'.valid (show H.Adj (.inl ()) (.inr u) from ⟨rfl, huK⟩)
          (hcu.symm.trans (hinr u).symm)
      exact Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    · exact hinr x
  have hle := kSudokuNumber_le_of_isKSudokuColoring hSH
  rwa [Set.ncard_image_of_injective SG Sum.inr_injective, hSG_card] at hle

private lemma kSudokuNumber_le_of_isKSudokuColoring_attachGraph_clique {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} {K : Finset V} (hK : G.IsNClique k K)
    {S : Set (Unit ⊕ V)}
    {C₀ : ((attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).induce S).Coloring (Fin (k + 1))}
    (hS : (attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).IsKSudokuColoring (k + 1) C₀) :
    (Sum.inl () ∉ S ∧ G.kSudokuNumber (k + 1) ≤ S.ncard) ∨
      (Sum.inl () ∈ S ∧ 1 ≤ S.ncard ∧
        G.kSudokuNumber (k + 1) ≤ S.ncard - 1 + ((K : Set V) \ {x : V | Sum.inr x ∈ S}).ncard) := by
  classical
  let H := attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G
  obtain ⟨C, hC_ext, hC_uniq⟩ := isKSudokuColoring_iff.mp hS
  let c : G.Coloring (Fin (k + 1)) :=
    C.comap (attachGraphInrEmb (⊥ : SimpleGraph Unit) () (K : Set V) G).toHom
  let Sbase : Set V := {x : V | Sum.inr x ∈ S}
  by_cases hw : Sum.inl () ∈ S
  · refine Or.inr ⟨hw, (Set.ncard_pos (Set.toFinite S)).mpr ⟨Sum.inl (), hw⟩, ?_⟩
    let SG : Set V := Sbase ∪ (K : Set V)
    have hSG : G.IsKSudokuColoring (k + 1) (c.comap (Embedding.induce SG).toHom) := by
      rw [isKSudokuColoring_iff]
      refine ⟨c, fun _ ↦ rfl, fun c' hc' ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
      let C' : H.Coloring (Fin (k + 1)) :=
        Coloring.mk (Sum.elim (fun _ ↦ C (.inl ())) c') fun {p q} hpq ↦ by
          rcases p with ⟨⟩ | u <;> rcases q with ⟨⟩ | v
          · exact False.elim hpq
          · rw [Sum.elim_inl, Sum.elim_inr, hc' ⟨v, Or.inr hpq.2⟩]; exact C.valid hpq
          · rw [Sum.elim_inr, Sum.elim_inl, hc' ⟨u, Or.inr hpq.2⟩]; exact C.valid hpq
          · exact c'.valid hpq
      have hC'_eq : C' = C := hC_uniq C' fun z ↦ by
        rcases z with ⟨⟨⟩ | u, hz⟩
        · exact hC_ext ⟨.inl (), hz⟩
        · exact (hc' ⟨u, Or.inl hz⟩).trans (hC_ext ⟨.inr u, hz⟩)
      exact DFunLike.congr_fun hC'_eq (.inr x)
    have hle : G.kSudokuNumber (k + 1) ≤ SG.ncard := kSudokuNumber_le_of_isKSudokuColoring hSG
    have hS_decomp : S = insert (Sum.inl ()) (Sum.inr '' Sbase) := by
      ext (⟨⟩ | x) <;> simp [hw, Sbase]
    have hS_ncard : S.ncard = Sbase.ncard + 1 := by
      rw [hS_decomp, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_image_of_injective Sbase Sum.inr_injective]
    have hSG_ncard : SG.ncard = Sbase.ncard + ((K : Set V) \ {x : V | Sum.inr x ∈ S}).ncard := by
      rw [show SG = Sbase ∪ ((K : Set V) \ Sbase) from Set.union_sdiff_self.symm,
        Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _)]
    omega
  · refine Or.inl ⟨hw, ?_⟩
    have hSbase : G.IsKSudokuColoring (k + 1) (c.comap (Embedding.induce Sbase).toHom) := by
      rw [isKSudokuColoring_iff]
      refine ⟨c, fun _ ↦ rfl, fun c' hc' ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
      have hinj : Set.InjOn c' (K : Set V) := fun u hu v hv heq ↦
        Classical.byContradiction fun hne ↦ c'.valid (hK.isClique hu hv hne) heq
      have himg_lt : (K.image c').card < (Finset.univ : Finset (Fin (k + 1))).card := by
        rw [Finset.card_image_of_injOn hinj, hK.card_eq, Finset.card_univ, Fintype.card_fin]
        exact Nat.lt_succ_self k
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
      let C' : H.Coloring (Fin (k + 1)) :=
        Coloring.mk (Sum.elim (fun _ ↦ a) c') fun {p q} hpq ↦ by
          rcases p with ⟨⟩ | u <;> rcases q with ⟨⟩ | v
          · exact False.elim hpq
          · intro h; change a = c' v at h; exact ha (h ▸ Finset.mem_image_of_mem c' hpq.2)
          · intro h; change c' u = a at h; exact ha (h.symm ▸ Finset.mem_image_of_mem c' hpq.2)
          · exact c'.valid hpq
      have hC'_eq : C' = C := hC_uniq C' fun z ↦ by
        rcases z with ⟨⟨⟩ | u, hz⟩
        · exact absurd hz hw
        · exact (hc' ⟨u, hz⟩).trans (hC_ext ⟨.inr u, hz⟩)
      exact DFunLike.congr_fun hC'_eq (.inr x)
    have hS_eq : S = Sum.inr '' Sbase := by ext (⟨⟩ | x) <;> simp [hw, Sbase]
    have hle := kSudokuNumber_le_of_isKSudokuColoring hSbase
    rwa [hS_eq, Set.ncard_image_of_injective Sbase Sum.inr_injective]

/-- Sharp reverse bound for clique-apex extensions: for any nonempty finite graph `G` with
`G.chromaticNumber = G.cliqueNum` and a maximum clique `K`, adding a new vertex joined to `K`
satisfies
`G.kSudokuNumber (G.cliqueNum + 1) ≤ (attachGraph ⊥ () K G).chromaticSudokuNumber +
G.cliqueNum - 1`. -/
theorem kSudokuNumber_le_chromaticSudokuNumber_attachGraph_clique_add {V : Type*} [Finite V]
    {G : SimpleGraph V} [Nonempty V] (hχ : G.chromaticNumber = G.cliqueNum) {K : Finset V}
    (hK : G.IsNClique G.cliqueNum K) :
    G.kSudokuNumber (G.cliqueNum + 1) ≤
      (attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).chromaticSudokuNumber +
        G.cliqueNum - 1 := by
  have hk1 : 1 ≤ G.cliqueNum := by
    by_contra hk0; have h0 : G.cliqueNum = 0 := by omega
    have hcol0 : G.Colorable 0 := chromaticNumber_le_iff_colorable.mp (by rw [hχ, h0])
    exact not_isEmpty_of_nonempty V (colorable_zero_iff.mp hcol0)
  have hχH := chromaticNumber_attachGraph_clique hχ hK
  obtain ⟨S, C₀, hS_card, hS⟩ := exists_isKSudokuColoring_ncard_eq
    (chromaticNumber_le_iff_colorable.mp (by rw [hχH]) :
      (attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).Colorable (G.cliqueNum + 1))
  have hsn : (attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).chromaticSudokuNumber =
      S.ncard :=
    (chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq hχH).trans hS_card.symm
  have hsub_le : ((K : Set V) \ {x : V | Sum.inr x ∈ S}).ncard ≤ G.cliqueNum :=
    (Set.ncard_le_ncard Set.sdiff_subset).trans (by rw [Set.ncard_coe_finset, hK.card_eq])
  rcases kSudokuNumber_le_of_isKSudokuColoring_attachGraph_clique hK hS with
      ⟨_, hle⟩ | ⟨_, hpos, hle⟩ <;> omega

/-- Sufficient condition for exact equality
`(attachGraph ⊥ () K G).chromaticSudokuNumber = G.kSudokuNumber (G.cliqueNum + 1)`: if some
minimum-size chromatic Sudoku coloring of `attachGraph ⊥ () K G` either omits the apex vertex
`Sum.inl ()` or leaves at most one vertex of `K` uncolored, then equality holds. -/
theorem chromaticSudokuNumber_attachGraph_clique_eq_of_sub_le_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hχ : G.chromaticNumber = G.cliqueNum) {K : Finset V}
    (hK : G.IsNClique G.cliqueNum K) {S : Set (Unit ⊕ V)}
    {c₀ : ((attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).induce S).Coloring
      (Fin (attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).chromaticNumber.toNat)}
    (hS : (attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).IsChromaticSudokuColoring c₀)
    (hcard : S.ncard = (attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).chromaticSudokuNumber)
    (hsub : Sum.inl () ∉ S ∨ ((K : Set V) \ {x : V | Sum.inr x ∈ S}).ncard ≤ 1) :
    (attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G).chromaticSudokuNumber =
      G.kSudokuNumber (G.cliqueNum + 1) := by
  let k := G.cliqueNum
  let H := attachGraph (⊥ : SimpleGraph Unit) () (K : Set V) G
  apply le_antisymm (chromaticSudokuNumber_attachGraph_clique_le hχ hK)
  have hχH := chromaticNumber_attachGraph_clique hχ hK
  have htoNat : H.chromaticNumber.toNat = k + 1 := by rw [hχH, ENat.toNat_natCast]
  have hS_k : H.IsKSudokuColoring (k + 1)
      ((H.induce S).recolorOfEquiv (finCongr htoNat) c₀) :=
    isKSudokuColoring_iff_uniqueExtension.mpr
      ((isKSudokuColoring_iff_uniqueExtension.mp
        (isChromaticSudokuColoring_iff_kSudoku.mp hS)).recolorOfEquiv (finCongr htoNat))
  rcases kSudokuNumber_le_of_isKSudokuColoring_attachGraph_clique hK hS_k with
      ⟨_, hle⟩ | ⟨hw, hpos, hle⟩
  · exact hcard ▸ hle
  · have hle1 := hsub.resolve_left (not_not.mpr hw)
    rw [← hcard]; change G.kSudokuNumber (G.cliqueNum + 1) ≤ _ at hle; omega

/-- Every finite bipartite graph containing an edge `G.Adj u v` has chromatic number `2`, clique
number `2`, and `{u, v}` as a `2`-clique. -/
lemma chromaticNumber_and_cliqueNum_of_isBipartite_of_adj {V : Type*} [Finite V]
    [DecidableEq V] {G : SimpleGraph V} (hbip : G.IsBipartite) {u v : V} (huv : G.Adj u v) :
    G.chromaticNumber = 2 ∧ G.cliqueNum = 2 ∧ G.IsNClique 2 ({u, v} : Finset V) := by
  classical
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hcl : G.IsNClique 2 ({u, v} : Finset V) := by
    refine ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair huv_ne⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      [exact absurd rfl hxy; exact huv; exact huv.symm; exact absurd rfl hxy]
  have hω_le : G.cliqueNum ≤ 2 := by
    obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum; obtain ⟨c⟩ := hbip
    have hinj : Set.InjOn c (K : Set V) := fun x hx y hy heq ↦
      Classical.byContradiction fun hne ↦ c.valid (hK.isClique hx hy hne) heq
    have hcard : (K.image c).card = G.cliqueNum := by
      rw [Finset.card_image_of_injOn hinj, hK.card_eq]
    have hle : (K.image c).card ≤ 2 := by simpa using Finset.card_le_univ (K.image c)
    omega
  exact ⟨le_antisymm (chromaticNumber_le_iff_colorable.mpr hbip)
      (two_le_chromaticNumber_iff_ne_bot.mpr (ne_bot_iff_exists_adj.mpr ⟨u, v, huv⟩)),
    le_antisymm hω_le (by simpa [hcl.card_eq] using hcl.isClique.card_le_cliqueNum), hcl⟩

/-- Upper bound for joining a new vertex to the endpoints of an edge `{u, v}` in a finite bipartite
graph `G`: `(attachGraph ⊥ () {u, v} G).chromaticSudokuNumber ≤ G.kSudokuNumber 3`. -/
theorem chromaticSudokuNumber_attachGraph_edge_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u v : V} (huv : G.Adj u v) :
    (attachGraph (⊥ : SimpleGraph Unit) () ({u, v} : Set V) G).chromaticSudokuNumber ≤
      G.kSudokuNumber 3 := by
  classical
  obtain ⟨hχ, hω, hcl⟩ := chromaticNumber_and_cliqueNum_of_isBipartite_of_adj hbip huv
  have h := chromaticSudokuNumber_attachGraph_clique_le (G := G) (K := {u, v})
    (by simp [hχ, hω]) (hω.symm ▸ hcl)
  simpa [hω] using h

/-- Sharp reverse bound for joining a new vertex to the endpoints of an edge `{u, v}` in a finite
bipartite graph `G`:
`G.kSudokuNumber 3 ≤ (attachGraph ⊥ () {u, v} G).chromaticSudokuNumber + 1`. -/
theorem kSudokuNumber_three_le_chromaticSudokuNumber_attachGraph_edge_add_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) {u v : V} (huv : G.Adj u v) :
    G.kSudokuNumber 3 ≤
      (attachGraph (⊥ : SimpleGraph Unit) () ({u, v} : Set V) G).chromaticSudokuNumber + 1 := by
  classical
  have : Nonempty V := ⟨u⟩
  obtain ⟨hχ, hω, hcl⟩ := chromaticNumber_and_cliqueNum_of_isBipartite_of_adj hbip huv
  have h := kSudokuNumber_le_chromaticSudokuNumber_attachGraph_clique_add (G := G) (K := {u, v})
    (by simp [hχ, hω]) (hω.symm ▸ hcl)
  simpa [hω] using h

end CliqueApexBounds

end Papers.arxiv_2505_04920
