module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10136.Defs
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian
import PaperLib.Combinatorics.CactusGraph.Basic
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Outerplanar Graphs: Inner Faces, Block-Gate Isometry, and Cyclic Embedding

Formalizes the inner-face (induced cycle) theory, `maxInnerFaceLen`, acyclicity and girth
characterizations, block-gate projection and block isometry, and cyclic-order noncrossing
block embedding of an inner face from Section 5.1 (`\label{sec:outerplanar}`,
`main.tex`, lines 375–394) of Tanja Dravec, Vesna Iršič
Chenoweth, and Andrej Taranenko, *The radius capture number* (`arXiv:2502.10136`), verified under
standard Lean axioms.

## Source correspondence

* Section 5.1 (`\label{sec:outerplanar}`, `main.tex:375–394`):
  * Inner faces (`main.tex:382–383`): `IsInnerFace`, `maxInnerFaceLen`,
    `maxInnerFaceLen_eq_zero_iff_isAcyclic`, `exists_isInnerFace_card_eq_girth`.
  * Block-gate projection and isometry: `mem_of_mem_support_of_isBlock`, `edist_induce_isBlock`,
    `isometric_isBlock`, `existsUnique_gate_isBlock`, `blockGate`,
    `mem_support_of_walk_blockGate`, `blockGate_eq_self`, `isStepOrStay_blockGate`,
    `dist_eq_dist_blockGate_add`.
  * Cyclic-order noncrossing block embedding: `exists_noncrossing_cycleEmb_of_isInnerFace`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2502_10136

/-! ### 1. Inner Faces (Induced Cycles), Girth, and `maxInnerFaceLen` -/

section InnerFaces

variable {V W : Type*}

/-- An **inner face** (induced chordless cycle) of `G` is a finite vertex subset `S : Finset V`
with `3 ≤ S.card` whose induced subgraph `G.induce (S : Set V)` is isomorphic to
`cycleGraph S.card`. -/
@[expose]
def IsInnerFace (G : SimpleGraph V) (S : Finset V) : Prop :=
  3 ≤ S.card ∧ Nonempty (G.induce (S : Set V) ≃g cycleGraph S.card)

/-- Definitional expansion of `IsInnerFace`. -/
theorem isInnerFace_def (G : SimpleGraph V) (S : Finset V) :
    IsInnerFace G S = (3 ≤ S.card ∧ Nonempty (G.induce (S : Set V) ≃g cycleGraph S.card)) :=
  rfl

/-- Logical characterization of `IsInnerFace`. -/
@[simp, grind =]
theorem isInnerFace_iff {G : SimpleGraph V} {S : Finset V} :
    IsInnerFace G S ↔ 3 ≤ S.card ∧ Nonempty (G.induce (S : Set V) ≃g cycleGraph S.card) :=
  Iff.rfl

/-- An inner face has at least three vertices. -/
theorem IsInnerFace.three_le_card {G : SimpleGraph V} {S : Finset V} (hS : IsInnerFace G S) :
    3 ≤ S.card :=
  hS.1

/-- An inner face is nonempty. -/
theorem IsInnerFace.nonempty {G : SimpleGraph V} {S : Finset V} (hS : IsInnerFace G S) :
    S.Nonempty :=
  Finset.card_pos.mp (by have := hS.1; omega)

/-- The subgraph induced by an inner face is connected. -/
theorem IsInnerFace.connected_induce {G : SimpleGraph V} {S : Finset V} (hS : IsInnerFace G S) :
    (G.induce (S : Set V)).Connected := by
  obtain ⟨e⟩ := hS.2
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by have := hS.1; omega⟩
  exact e.symm.connected_iff.mp (hk ▸ connected_cycleGraph_add_one)

/-- The subgraph induced by an inner face has no cut vertices. -/
theorem IsInnerFace.not_isCutVertex_induce {G : SimpleGraph V} {S : Finset V}
    (hS : IsInnerFace G S) (x : (S : Set V)) : ¬ (G.induce (S : Set V)).IsCutVertex x := by
  obtain ⟨e⟩ := hS.2
  rw [← e.isCutVertex_iff (v := x)]
  exact not_isCutVertex_cycleGraph hS.1 (e x)

/-- Graph embeddings preserve inner faces. -/
theorem IsInnerFace.map_embedding {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G)
    {S : Finset W} (hS : IsInnerFace H S) : IsInnerFace G (S.map f.toEmbedding) := by
  refine ⟨by simpa using hS.1, ?_⟩
  obtain ⟨e⟩ := hS.2
  let S' : Finset V := S.map f.toEmbedding
  let g : ↥(S : Set W) → ↥(S' : Set V) :=
    fun x ↦ ⟨f x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun _ _ h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)), fun y ↦ ?_⟩
    obtain ⟨w, hw, hfw⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
    exact ⟨⟨w, hw⟩, Subtype.ext hfw⟩
  let iso : H.induce (S : Set W) ≃g G.induce (S' : Set V) :=
    { toEquiv := Equiv.ofBijective g hbij, map_rel_iff' := f.map_rel_iff }
  rw [Finset.card_map]
  exact ⟨iso.symm.trans e⟩

/-- An inner face `S` contained in `U : Set V` remains an inner face of `G.induce U`. -/
theorem IsInnerFace.induce_subset {G : SimpleGraph V} {U : Set V} {S : Finset V}
    (hS : IsInnerFace G S) (hSU : (S : Set V) ⊆ U) :
    IsInnerFace (G.induce U) (S.preimage Subtype.val Subtype.val_injective.injOn) := by
  classical
  let T : Finset U := S.preimage Subtype.val Subtype.val_injective.injOn
  have hcard : T.card = S.card := by
    rw [Finset.card_preimage]
    congr 1
    ext x
    simp only [Finset.mem_filter, Set.mem_range, Subtype.exists, and_iff_left_iff_imp]
    exact fun hx ↦ ⟨x, hSU hx, rfl⟩
  refine ⟨hcard ▸ hS.1, ?_⟩
  obtain ⟨e⟩ := hS.2
  let g : ↥(T : Set U) → ↥(S : Set V) :=
    fun u ↦ ⟨u.1.1, Finset.mem_preimage.mp (Finset.mem_coe.mp u.2)⟩
  have hbij : Function.Bijective g :=
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
     fun x ↦ ⟨⟨⟨x.1, hSU x.2⟩, Finset.mem_coe.mpr (Finset.mem_preimage.mpr x.2)⟩, rfl⟩⟩
  let iso : (G.induce U).induce (T : Set U) ≃g G.induce (S : Set V) :=
    { toEquiv := Equiv.ofBijective g hbij, map_rel_iff' := Iff.rfl }
  rw [hcard]
  exact ⟨iso.trans e⟩

/-- Graph isomorphisms preserve and reflect `IsInnerFace`. -/
theorem Iso.isInnerFace_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (S : Finset V) : IsInnerFace H (S.map φ.toEmbedding.toEmbedding) ↔ IsInnerFace G S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_embedding φ.toEmbedding⟩
  have heq : (S.map φ.toEmbedding.toEmbedding).map φ.symm.toEmbedding.toEmbedding = S := by
    ext x
    refine ⟨fun hmem ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hmem
      obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hy
      change φ z = y at hzy
      change φ.symm y = x at hyx
      rwa [← hyx, ← hzy, φ.symm_apply_apply]
    · exact Finset.mem_map.mpr ⟨φ x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
  exact heq ▸ h.map_embedding φ.symm.toEmbedding

/-- Maximum cardinality of an inner face of `G` (equals `0` iff `G` is acyclic). -/
@[expose]
noncomputable def maxInnerFaceLen [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter (IsInnerFace G)).sup Finset.card

/-- Definitional expansion of `maxInnerFaceLen`. -/
theorem maxInnerFaceLen_def [Fintype V] (G : SimpleGraph V) :
    maxInnerFaceLen G =
      let _ := Classical.propDecidable
      (Finset.univ.filter (IsInnerFace G)).sup Finset.card :=
  rfl

/-- Every inner face of a finite graph has cardinality at most `maxInnerFaceLen G`. -/
theorem IsInnerFace.card_le_maxInnerFaceLen [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsInnerFace G S) : S.card ≤ maxInnerFaceLen G := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

private lemma cycleGraph_walk_of_nat {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (d : ℕ) :
    ∃ p : (cycleGraph m).Walk i (i + ⟨d % m, Nat.mod_lt _ (by omega)⟩), p.length ≤ d := by
  let _ : NeZero m := ⟨by omega⟩
  induction d with
  | zero =>
    have h0 : i + ⟨0 % m, Nat.mod_lt _ (by omega)⟩ = i := by
      ext; simp
    refine ⟨Walk.nil.copy rfl h0.symm, ?_⟩
    rw [Walk.length_copy]; simp
  | succ d ih =>
    obtain ⟨p, hp⟩ := ih
    let u := i + ⟨d % m, Nat.mod_lt _ (by omega)⟩
    let v := i + ⟨(d + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hv : v = u + 1 := by
      ext
      have h1 : (1 : Fin m).val = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      simp only [u, v, Fin.val_add, h1, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    have hadj : (cycleGraph m).Adj u v := hv ▸ TauCeti.cycleGraph_adj_add_one hm u
    have hlen : (p.concat hadj).length ≤ d + 1 := by
      rw [Walk.length_concat]; exact Nat.succ_le_succ hp
    exact ⟨p.concat hadj, hlen⟩

/-- Every non-acyclic graph contains an inner face of cardinality `G.girth` (any shortest cycle
is an induced cycle). -/
theorem exists_isInnerFace_card_eq_girth {G : SimpleGraph V} (hG : ¬ G.IsAcyclic) :
    ∃ C : Finset V, IsInnerFace G C ∧ C.card = G.girth := by
  classical
  obtain ⟨v₀, w, hw, hg⟩ := exists_girth_eq_length.mpr hG
  let m := w.length
  have hm3 : 3 ≤ m := hw.three_le_length
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨f⟩ := (cycleGraph_isContained_iff (G := G) (n := m) (by omega)).mpr ⟨v₀, w, hw, rfl⟩
  let C : Finset V := Finset.univ.image f
  have hcard : C.card = m := by
    have hinj : Function.Injective (fun i : Fin m ↦ f i) := fun _ _ h ↦ f.injective h
    exact (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_fin m)
  have hmem : ∀ i : Fin m, f i ∈ (C : Set V) := fun i ↦
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hbwd : ∀ i j : Fin m, G.Adj (f i) (f j) → (cycleGraph m).Adj i j := by
    intro i j hadj
    by_contra hnot
    let k := (j - i).val
    have hk_lt : k < m := (j - i).isLt
    have hk2 : 2 ≤ k := by
      by_contra hlt
      rcases (by omega : k = 0 ∨ k = 1) with h0 | h1
      · exact hadj.ne (congrArg f (sub_eq_zero.mp (Fin.ext h0)).symm)
      · exact hnot (cycleGraph_adj'.mpr (Or.inr h1))
    have hk_le : k ≤ m - 2 := by
      by_contra hge
      have hkm1 : k = m - 1 := by omega
      have hij : (i - j).val = 1 := by
        have hji : j - i ≠ 0 := fun h ↦ by have := congrArg Fin.val h; dsimp [k] at this; omega
        rw [show i - j = -(j - i) from (neg_sub j i).symm, Fin.val_neg,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
        omega
      exact hnot (cycleGraph_adj'.mpr (Or.inl hij))
    have hadd : i + ⟨k % m, Nat.mod_lt _ (by omega)⟩ = j := by
      have hkmod : (⟨k % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j - i :=
        Fin.ext (Nat.mod_eq_of_lt hk_lt)
      rw [hkmod]; exact add_sub_cancel i j
    obtain ⟨q₀, hq₀⟩ := cycleGraph_walk_of_nat hm3 i k
    let q : (cycleGraph m).Walk i j := q₀.copy rfl hadd
    let p : G.Walk (f i) (f j) := q.bypass.map f.toHom
    have hp_path : p.IsPath := q.bypass_isPath.map f.injective
    have hq_len : q.length ≤ k := by rw [Walk.length_copy]; exact hq₀
    have hp_len : p.length ≤ m - 2 := by
      rw [show p.length = q.bypass.length from Walk.length_map _ _]
      exact q.length_bypass_le_length.trans (hq_len.trans hk_le)
    have hne_edge : s(f j, f i) ∉ p.edges := by
      intro hedges
      simp only [p, Walk.edges_map, List.mem_map] at hedges
      obtain ⟨e, he, hfe⟩ := hedges
      rcases e with ⟨a, b⟩
      have hadj_ab : (cycleGraph m).Adj a b := q.bypass.adj_of_mem_edges he
      change Sym2.map f s(a, b) = s(f j, f i) at hfe
      rw [Sym2.map_mk, Sym2.eq_iff] at hfe
      rcases hfe with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hnot ((f.injective ha ▸ f.injective hb ▸ hadj_ab).symm)
      · exact hnot (f.injective ha ▸ f.injective hb ▸ hadj_ab)
    have hcyc : (Walk.cons hadj.symm p).IsCycle :=
      (Walk.cons_isCycle_iff p hadj.symm).mpr ⟨hp_path, hne_edge⟩
    have hgle := hcyc.girth_le_length
    have hclen : (Walk.cons hadj.symm p).length = p.length + 1 := rfl
    omega
  let g : Fin m → (C : Set V) := fun i ↦ ⟨f i, hmem i⟩
  have hbij : Function.Bijective g :=
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun z ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp z.2)
      exact ⟨i, Subtype.ext hi⟩⟩
  let iso : cycleGraph m ≃g G.induce (C : Set V) :=
    { toEquiv := Equiv.ofBijective g hbij
      map_rel_iff' := fun {i j} ↦ ⟨fun h ↦ hbwd i j h, fun h ↦ f.toHom.map_rel h⟩ }
  exact ⟨C, ⟨by omega, ⟨by rw [hcard]; exact iso.symm⟩⟩, by omega⟩

/-- A graph is acyclic iff it contains no inner face. -/
theorem isAcyclic_iff_forall_not_isInnerFace {G : SimpleGraph V} :
    G.IsAcyclic ↔ ∀ S : Finset V, ¬ IsInnerFace G S := by
  refine ⟨fun hG S hS ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨e⟩ := hS.2
    exact not_isAcyclic_cycleGraph hS.1 (e.symm.isAcyclic_iff.mpr (hG.induce (S : Set V)))
  · by_contra hna
    obtain ⟨S, hS, _⟩ := exists_isInnerFace_card_eq_girth hna
    exact hnot S hS

/-- For any finite graph `G`, `maxInnerFaceLen G = 0` iff `G` is acyclic. -/
theorem maxInnerFaceLen_eq_zero_iff_isAcyclic [Fintype V] {G : SimpleGraph V} :
    maxInnerFaceLen G = 0 ↔ G.IsAcyclic := by
  classical
  refine ⟨fun h0 ↦ ?_, fun hG ↦ ?_⟩
  · rw [isAcyclic_iff_forall_not_isInnerFace]
    intro S hS
    have hle := hS.card_le_maxInnerFaceLen
    have h3 := hS.three_le_card
    omega
  · rw [maxInnerFaceLen_def, ← Nat.le_zero]
    refine Finset.sup_le fun S hS ↦ ?_
    exact absurd (Finset.mem_filter.mp hS).2 (isAcyclic_iff_forall_not_isInnerFace.mp hG S)

end InnerFaces

/-! ### 2. Block-Gate Projection and Block Isometry -/

section BlockGates

variable {V : Type*}

/-- Every path between two vertices of a block `B` stays completely inside `B`. -/
theorem mem_of_mem_support_of_isBlock {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B)
    {a b : V} (ha : a ∈ B) (hb : b ∈ B) {p : G.Walk a b} (hp : p.IsPath)
    {z : V} (hz : z ∈ p.support) : z ∈ B := by
  classical
  let C : Set V := B ∪ {y | y ∈ p.support}
  have hconn : (G.induce C).Connected := by
    have hpre : (G.induce C).Preconnected := fun u v ↦ by
      have hreachB : ∀ w : C, ∃ b', ∃ hb' : b' ∈ B,
          (G.induce C).Reachable w ⟨b', Or.inl hb'⟩ := by
        intro w
        rcases w.2 with hwB | hwp
        · exact ⟨w.1, hwB, Reachable.refl _⟩
        · have hsub_C : ∀ y ∈ (p.takeUntil w.1 hwp).support, y ∈ C := fun y hy ↦
            Or.inr ((p.isSubwalk_takeUntil hwp).support_subset hy)
          exact ⟨a, ha, ⟨((p.takeUntil w.1 hwp).induce C hsub_C).reverse⟩⟩
      obtain ⟨b₁, hb₁, hrb₁⟩ := hreachB u
      obtain ⟨b₂, hb₂, hrb₂⟩ := hreachB v
      obtain ⟨q⟩ := hB.connected ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
      let incl : G.induce B →g G.induce C :=
        { toFun := fun x ↦ ⟨x.1, Or.inl x.2⟩, map_rel' := id }
      exact (hrb₁.trans ⟨q.map incl⟩).trans hrb₂.symm
    let _ : Nonempty C := ⟨⟨a, Or.inl ha⟩⟩
    exact ⟨hpre⟩
  have hcut : ∀ x : C, ¬ (G.induce C).IsCutVertex x :=
    fun x ↦ hp.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex ha hb x
  have hBC : B = C := hB.eq_of_subset hconn hcut Set.subset_union_left
  exact hBC ▸ Or.inr hz

/-- Every block `B` is an isometric subgraph of `G` (`edist` version). -/
theorem edist_induce_isBlock {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B) (a b : B) :
    (G.induce B).edist a b = G.edist a.1 b.1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨q₀⟩ := hB.connected a b
    have hreach : G.Reachable a.1 b.1 := ⟨q₀.map (Embedding.induce B).toHom⟩
    obtain ⟨r, hr⟩ := hreach.exists_walk_length_eq_edist
    rw [← hr]
    let r' := r.bypass
    have hr'B : ∀ z ∈ r'.support, z ∈ B :=
      fun z hz ↦ mem_of_mem_support_of_isBlock hB a.2 b.2 r.bypass_isPath hz
    have hlen : (r'.induce B hr'B).length = r'.length :=
      (Walk.length_map (Embedding.induce B).toHom (r'.induce B hr'B)).symm.trans
        (congrArg Walk.length (Walk.map_induce r' hr'B))
    exact (SimpleGraph.edist_le (r'.induce B hr'B)).trans
      (Nat.cast_le.mpr (hlen ▸ r.length_bypass_le_length))
  · obtain ⟨q, hq⟩ := (hB.connected a b).exists_walk_length_eq_edist
    rw [← hq, ← Walk.length_map (Embedding.induce B).toHom q]
    exact SimpleGraph.edist_le (q.map (Embedding.induce B).toHom)

/-- Every block `B` is an isometric subgraph of `G` (`dist` version). -/
theorem isometric_isBlock {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B) (a b : B) :
    (G.induce B).dist a b = G.dist a.1 b.1 := by
  have hrB : (G.induce B).Reachable a b := hB.connected a b
  have hrG : G.Reachable a.1 b.1 := hrB.map (Embedding.induce B).toHom
  have he := edist_induce_isBlock hB a b
  rwa [← hrB.coe_dist_eq_edist, ← hrG.coe_dist_eq_edist, Nat.cast_inj] at he

private lemma exists_first_mem_walk {G : SimpleGraph V} {B : Set V} {y : V} (hy : y ∈ B) :
    ∀ {x : V}, G.Walk x y →
      ∃ (g : V) (_ : g ∈ B) (q : G.Walk x g), ∀ z ∈ q.support, z ∈ B → z = g
  | x, .nil => ⟨x, hy, Walk.nil, fun z hz _ ↦ by simpa using hz⟩
  | u, .cons hadj p' => by
    by_cases hu : u ∈ B
    · exact ⟨u, hu, Walk.nil, fun z hz _ ↦ by simpa using hz⟩
    · obtain ⟨g, hg, q, hq⟩ := exists_first_mem_walk hy p'
      refine ⟨g, hg, Walk.cons hadj q, fun z hz hzB ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact absurd hzB hu
      · exact hq z hz' hzB

/-- Unique block-gate theorem: in a connected graph `G`, for every block `B` and every vertex
`x : V`, there is a unique vertex `g : B` lying on every `G`-walk from `x` to any vertex of `B`. -/
theorem existsUnique_gate_isBlock {G : SimpleGraph V} (hG : G.Connected) {B : Set V}
    (hB : G.IsBlock B) (x : V) :
    ∃! g : B, ∀ b ∈ B, ∀ p : G.Walk x b, g.1 ∈ p.support := by
  classical
  by_cases hx : x ∈ B
  · refine ⟨⟨x, hx⟩, fun _ _ p ↦ p.start_mem_support, fun g hg ↦ Subtype.ext ?_⟩
    have hmem := hg x hx Walk.nil
    simpa using hmem
  · obtain ⟨y₀, hy₀⟩ := hB.nonempty
    obtain ⟨p₀⟩ := hG x y₀
    obtain ⟨g, hg, q₀, hq₀⟩ := exists_first_mem_walk hy₀ p₀
    let q := q₀.bypass
    have hq_mem : ∀ z ∈ q.support, z ∈ B → z = g :=
      fun z hz ↦ hq₀ z (q₀.support_bypass_subset_support hz)
    refine ⟨⟨g, hg⟩, fun b hb r ↦ ?_, fun g' hg' ↦ Subtype.ext ?_⟩
    · by_contra hng
      let r' := r.bypass
      have hr'_not : g ∉ r'.support := fun h ↦ hng (r.support_bypass_subset_support h)
      have hex : ∃ y ∈ q.reverse.support, y ∈ r'.support.toFinset :=
        ⟨x, by simp, List.mem_toFinset.mpr r'.start_mem_support⟩
      obtain ⟨z, B₁, W₂, hsplit, hz_fin, hB₁_avoid, _⟩ :=
        q.reverse.exists_eq_append_of_exists_mem_support r'.support.toFinset hex
      have hz_r' : z ∈ r'.support := List.mem_toFinset.mp hz_fin
      have hz_q : z ∈ q.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, hsplit, Walk.mem_support_append_iff]
        exact Or.inl B₁.end_mem_support
      have hz_ne_g : z ≠ g := fun h ↦ hr'_not (h ▸ hz_r')
      have hz_nB : z ∉ B := fun hzB ↦ hz_ne_g (hq_mem z hz_q hzB)
      have hB₁_path : B₁.IsPath := by
        have hqr : q.reverse.IsPath := q₀.bypass_isPath.reverse
        rw [hsplit] at hqr
        exact hqr.of_append_left
      let r₂ := r'.dropUntil z hz_r'
      have hr₂_path : r₂.IsPath := r.bypass_isPath.dropUntil hz_r'
      have hcomb : (B₁.append r₂).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨hB₁_path.support_nodup, hr₂_path.support_nodup.tail, fun a haB b hbr hab ↦ ?_⟩
        subst hab
        have ha_r' : a ∈ r'.support :=
          (r'.isSubwalk_dropUntil hz_r').support_subset (List.mem_of_mem_tail hbr)
        have ha_ne_z : a ≠ z := by
          rintro rfl
          have hnd : r₂.support.Nodup := hr₂_path.support_nodup
          cases hr₂ : r₂ with
          | nil => simp [hr₂, Walk.support_nil] at hbr
          | cons _ r₂' =>
            rw [hr₂, Walk.support_cons, List.nodup_cons] at hnd
            rw [hr₂, Walk.support_cons, List.tail_cons] at hbr
            exact hnd.1 hbr
        exact hB₁_avoid a haB ha_ne_z (List.mem_toFinset.mpr ha_r')
      exact hz_nB (mem_of_mem_support_of_isBlock hB hg hb hcomb
        (by rw [Walk.mem_support_append_iff]; exact Or.inl B₁.end_mem_support))
    · exact hq_mem g'.1 (hg' g hg q) g'.2

/-- Canonical block-gate projection `blockGate hG hB x : B`: the unique vertex of `B` through
which every `G`-walk from `x` to `B` must pass. -/
noncomputable def blockGate {G : SimpleGraph V} (hG : G.Connected) {B : Set V}
    (hB : G.IsBlock B) (x : V) : B :=
  (existsUnique_gate_isBlock hG hB x).choose

/-- Every walk from `x` to any vertex `b ∈ B` passes through `blockGate hG hB x`. -/
theorem mem_support_of_walk_blockGate {G : SimpleGraph V} (hG : G.Connected) {B : Set V}
    (hB : G.IsBlock B) {x b : V} (hb : b ∈ B) (p : G.Walk x b) :
    (blockGate hG hB x).1 ∈ p.support :=
  (existsUnique_gate_isBlock hG hB x).choose_spec.1 b hb p

/-- Any vertex `x ∈ B` is its own block gate. -/
@[simp]
theorem blockGate_eq_self {G : SimpleGraph V} (hG : G.Connected) {B : Set V}
    (hB : G.IsBlock B) {x : V} (hx : x ∈ B) :
    blockGate hG hB x = ⟨x, hx⟩ :=
  ((existsUnique_gate_isBlock hG hB x).choose_spec.2 ⟨x, hx⟩
    fun _ _ p ↦ p.start_mem_support).symm

/-- `blockGate` is a `1`-Lipschitz contraction: step-or-stay moves in `G` map to step-or-stay
moves in `G.induce B`. -/
theorem isStepOrStay_blockGate {G : SimpleGraph V} (hG : G.Connected) {B : Set V}
    (hB : G.IsBlock B) {u v : V} (huv : G.IsStepOrStay u v) :
    (G.induce B).IsStepOrStay (blockGate hG hB u) (blockGate hG hB v) := by
  rcases huv with rfl | hadj
  · exact (G.induce B).isStepOrStay_refl _
  · by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
    · rw [blockGate_eq_self hG hB hu, blockGate_eq_self hG hB hv]
      exact Or.inr hadj
    · refine Or.inl ?_
      have hmem := mem_support_of_walk_blockGate hG hB hu (Walk.cons hadj.symm Walk.nil)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      have hv_eq : (blockGate hG hB v).1 = u :=
        hmem.resolve_left fun h ↦ hv (h ▸ (blockGate hG hB v).2)
      exact Subtype.ext ((congrArg Subtype.val (blockGate_eq_self hG hB hu)).trans hv_eq.symm)
    · refine Or.inl ?_
      have hmem := mem_support_of_walk_blockGate hG hB hv (Walk.cons hadj Walk.nil)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      have hu_eq : (blockGate hG hB u).1 = v :=
        hmem.resolve_left fun h ↦ hu (h ▸ (blockGate hG hB u).2)
      exact Subtype.ext (hu_eq.trans (congrArg Subtype.val (blockGate_eq_self hG hB hv)).symm)
    · refine Or.inl ?_
      obtain ⟨p₀⟩ := hG v (blockGate hG hB v).1
      obtain ⟨g, hg, q, hq⟩ := exists_first_mem_walk (blockGate hG hB v).2 p₀
      have hgv : g = (blockGate hG hB v).1 :=
        (hq (blockGate hG hB v).1 (mem_support_of_walk_blockGate hG hB hg q)
          (blockGate hG hB v).2).symm
      have hmem := mem_support_of_walk_blockGate hG hB hg (Walk.cons hadj q)
      rw [Walk.support_cons, List.mem_cons] at hmem
      have hgu : (blockGate hG hB u).1 = g :=
        hq _ (hmem.resolve_left fun h ↦ hu (h ▸ (blockGate hG hB u).2)) (blockGate hG hB u).2
      exact Subtype.ext (hgu.trans hgv)

/-- Distance decomposition through the block gate: for any `x : V` and `b : B`,
`G.dist x b.1 = G.dist x (blockGate hG hB x).1 + (G.induce B).dist (blockGate hG hB x) b`. -/
theorem dist_eq_dist_blockGate_add {G : SimpleGraph V} (hG : G.Connected) {B : Set V}
    (hB : G.IsBlock B) (x : V) (b : B) :
    G.dist x b.1 = G.dist x (blockGate hG hB x).1 + (G.induce B).dist (blockGate hG hB x) b := by
  classical
  rw [isometric_isBlock hB]
  refine le_antisymm hG.dist_triangle ?_
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x b.1
  have hg : (blockGate hG hB x).1 ∈ p.support := mem_support_of_walk_blockGate hG hB b.2 p
  have hspec : (p.takeUntil _ hg).length + (p.dropUntil _ hg).length = p.length := by
    have := congrArg Walk.length (p.take_spec hg)
    rwa [Walk.length_append] at this
  have h1 : G.dist x (blockGate hG hB x).1 ≤ (p.takeUntil _ hg).length := G.dist_le _
  have h2 : G.dist (blockGate hG hB x).1 b.1 ≤ (p.dropUntil _ hg).length := G.dist_le _
  omega

end BlockGates

/-! ### 3. Cyclic-Order Embedding of an Inner Face in a Noncrossing Block -/

section NoncrossingCycleEmbedding

variable {V : Type*}

private def cycleRev {m : ℕ} : cycleGraph m ≃g cycleGraph m where
  toEquiv := Equiv.neg (Fin m)
  map_rel_iff' := by
    intro a b
    rcases m with _ | _ | k
    · exact a.elim0
    · simp [cycleGraph_one_adj]
    · simp only [Equiv.neg_apply, cycleGraph_adj]
      have h1 : -a - -b = b - a := by abel
      have h2 : -b - -a = a - b := by abel
      rw [h1, h2, or_comm]

private lemma cycleWalkUp {m N : ℕ} {H : SimpleGraph (Fin N)} (hm : 3 ≤ m)
    (φ : cycleGraph m ↪g H) (a d : ℕ) (had : a + d < m) :
    ∃ W : H.Walk (φ ⟨a, by omega⟩) (φ ⟨a + d, had⟩),
      ∀ z ∈ W.support, ∃ t : Fin m, a ≤ t.val ∧ t.val ≤ a + d ∧ z = φ t := by
  let _ : NeZero m := ⟨by omega⟩
  induction d generalizing a with
  | zero => exact ⟨Walk.nil, fun z hz ↦ ⟨⟨a, had⟩, le_rfl, by simp, by simpa using hz⟩⟩
  | succ d ih =>
    obtain ⟨W, hW⟩ := ih (a + 1) (by omega)
    have hsucc : (⟨a, by omega⟩ : Fin m) + 1 = ⟨a + 1, by omega⟩ := by
      ext
      have h1 : (1 : Fin m).val = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : a + 1 < m)]
    have hadj : H.Adj (φ ⟨a, by omega⟩) (φ ⟨a + 1, by omega⟩) :=
      φ.map_rel_iff.mpr (hsucc ▸ TauCeti.cycleGraph_adj_add_one hm ⟨a, by omega⟩)
    let W' : H.Walk (φ ⟨a + 1, by omega⟩) (φ ⟨a + (d + 1), had⟩) :=
      W.copy rfl (congrArg φ (Fin.ext (by dsimp; omega)))
    refine ⟨Walk.cons hadj W', fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨⟨a, by omega⟩, le_rfl, by dsimp; omega, rfl⟩
    · have hz' : z ∈ W.support := by simpa [W', Walk.support_copy] using hz
      obtain ⟨t, ht1, ht2, rfl⟩ := hW z hz'
      exact ⟨t, by omega, by omega, rfl⟩

private lemma cycleImage_strictMono_of_noncrossing {m N : ℕ} {H : SimpleGraph (Fin N)}
    (hH : H.HasNoncrossingEdges) (hm : 3 ≤ m) (φ : cycleGraph m ↪g H)
    (h0 : φ ⟨0, by omega⟩ = ⟨0, by have := (φ ⟨0, by omega⟩).isLt; omega⟩)
    (h1m : φ ⟨1, by omega⟩ < φ ⟨m - 1, by omega⟩) : StrictMono φ := by
  let _ : NeZero m := ⟨by omega⟩
  have hN0 : N ≠ 0 := by have := (φ ⟨0, by omega⟩).isLt; omega
  let _ : NeZero N := ⟨hN0⟩
  have h0_lt : ∀ t : ℕ, (ht : t < m) → t ≠ 0 → φ ⟨0, by omega⟩ < φ ⟨t, ht⟩ := fun t ht hne ↦ by
    rw [h0]
    exact Fin.pos_iff_ne_zero.mpr fun h ↦ by
      have hv := congrArg Fin.val (φ.injective (h.trans h0.symm))
      exact hne (by simpa using hv)
  have hstep : ∀ (k : ℕ) (hk : k + 1 < m), φ ⟨k, by omega⟩ < φ ⟨k + 1, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact h0_lt 1 (by omega) (by omega)
    | succ k _ =>
      intro hk
      by_contra hnot
      have hne_kk1 : φ ⟨k + 2, hk⟩ ≠ φ ⟨k + 1, by omega⟩ :=
        φ.injective.ne (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
      have hlt_rev : φ ⟨k + 2, hk⟩ < φ ⟨k + 1, by omega⟩ :=
        lt_of_le_of_ne (le_of_not_gt hnot) hne_kk1
      have hne_1 : φ ⟨k + 2, hk⟩ ≠ φ ⟨1, by omega⟩ :=
        φ.injective.ne (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
      rcases lt_or_gt_of_ne hne_1 with hlt1 | hgt1
      · have hk_lt_m1 : k + 2 < m - 1 := by
          by_contra hge
          have heq : (⟨k + 2, hk⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at hlt1
          exact lt_asymm h1m hlt1
        have hs : (⟨0, by omega⟩ : Fin m) + 1 = ⟨1, by omega⟩ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m)])
        let P : H.Walk (φ ⟨0, by omega⟩) (φ ⟨1, by omega⟩) :=
          Walk.cons (φ.map_rel_iff.mpr (hs ▸ TauCeti.cycleGraph_adj_add_one hm ⟨0, by omega⟩))
            Walk.nil
        obtain ⟨Q, hQ⟩ := cycleWalkUp hm φ (k + 2) ((m - 1) - (k + 2)) (by omega)
        let Q' : H.Walk (φ ⟨k + 2, hk⟩) (φ ⟨m - 1, by omega⟩) :=
          Q.copy rfl (congrArg φ (Fin.ext (by dsimp; omega)))
        obtain ⟨z, hzP, hzQ⟩ :=
          hH.exists_mem_support_of_lt (h0_lt (k + 2) hk (by omega)) hlt1 h1m P Q'
        obtain ⟨t, ht1, ht2, rfl⟩ := hQ z (by simpa [Q', Walk.support_copy] using hzQ)
        simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hzP
        rcases hzP with h | h <;> have hv := congrArg Fin.val (φ.injective h) <;> dsimp at hv <;>
          omega
      · obtain ⟨Q₀, hQ₀⟩ := cycleWalkUp hm φ (k + 2) ((m - 1) - (k + 2)) (by omega)
        have hstep_m0 : (⟨m - 1, by omega⟩ : Fin m) + 1 = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_add, show m - 1 + 1 = m by omega]
        have hadj_m0 : H.Adj (φ ⟨m - 1, by omega⟩) (φ ⟨0, by omega⟩) :=
          φ.map_rel_iff.mpr (hstep_m0 ▸ TauCeti.cycleGraph_adj_add_one hm ⟨m - 1, by omega⟩)
        let Q₀' : H.Walk (φ ⟨k + 2, hk⟩) (φ ⟨m - 1, by omega⟩) :=
          Q₀.copy rfl (congrArg φ (Fin.ext (by dsimp; omega)))
        let P : H.Walk (φ ⟨0, by omega⟩) (φ ⟨k + 2, hk⟩) := (Q₀'.concat hadj_m0).reverse
        obtain ⟨Q, hQ⟩ := cycleWalkUp hm φ 1 k (by omega)
        let Q' : H.Walk (φ ⟨1, by omega⟩) (φ ⟨k + 1, by omega⟩) :=
          Q.copy rfl (congrArg φ (Fin.ext (by dsimp; omega)))
        obtain ⟨z, hzP, hzQ⟩ := hH.exists_mem_support_of_lt (h0_lt 1 (by omega) (by omega))
          hgt1 hlt_rev P Q'
        obtain ⟨t, ht1, ht2, rfl⟩ := hQ z (by simpa [Q', Walk.support_copy] using hzQ)
        have hzP' : φ t ∈ Q₀'.support ∨ φ t = φ ⟨0, by omega⟩ := by
          change φ t ∈ (Q₀'.concat hadj_m0).reverse.support at hzP
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_concat Q₀' hadj_m0,
            List.mem_append, List.mem_singleton] at hzP
          exact hzP
        rcases hzP' with hz0 | heq0
        · obtain ⟨s, hs1, _, hs_eq⟩ := hQ₀ (φ t) (by simpa [Q₀', Walk.support_copy] using hz0)
          have hv := congrArg Fin.val (φ.injective hs_eq)
          omega
        · have hv := congrArg Fin.val (φ.injective heq0)
          dsimp at hv; omega
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  subst hm'
  exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ hstep i.val (by omega)

/-- **Cyclic-order embedding of an inner face inside a noncrossing Hamiltonian block**:
for any finite outerplanar graph `G` and inner face `C` (`eC : cycleGraph C.card ≃g G.induce C`),
there exist a block `B ⊇ C`, a Hamiltonian noncrossing ordering `e : Fin N ≃ B`, an order
embedding `c : Fin C.card ↪o Fin N` starting at `0`, and a cycle orientation `rev : Bool`
realizing `C` as an induced cycle in `H := (G.induce B).comap e.toEmbedding`. -/
theorem exists_noncrossing_cycleEmb_of_isInnerFace [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {C : Finset V} (hC : IsInnerFace G C)
    (eC : cycleGraph C.card ≃g G.induce (C : Set V)) :
    ∃ (B : Set V) (N : ℕ) (e : Fin N ≃ B) (c : Fin C.card ↪o Fin N) (rev : Bool),
      G.IsBlock B ∧ (C : Set V) ⊆ B ∧ 3 ≤ N ∧
      ((G.induce B).comap e.toEmbedding).HasNoncrossingEdges ∧
      (c ⟨0, by have := hC.three_le_card; omega⟩).val = 0 ∧
      (∀ i j : Fin C.card,
        ((G.induce B).comap e.toEmbedding).Adj (c i) (c j) ↔ (cycleGraph C.card).Adj i j) ∧
      (∀ i : Fin C.card, (e (c i)).1 = (eC (if rev then -i else i)).1) := by
  classical
  have hm3 : 3 ≤ C.card := hC.three_le_card
  let _ : NeZero C.card := ⟨by omega⟩
  obtain ⟨B, hB, hCB⟩ := G.exists_isBlock_superset hC.connected_induce hC.not_isCutVertex_induce
  have hN3 : 3 ≤ Nat.card B := by
    have hcardC : Nat.card (C : Set V) = C.card :=
      Nat.card_eq_fintype_card.trans (Fintype.card_coe C)
    have hinj : Function.Injective (fun x : (C : Set V) ↦ (⟨x.1, hCB x.2⟩ : B)) :=
      fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : B → V) hab)
    exact hm3.trans (hcardC ▸ Nat.card_le_card_of_injective _ hinj)
  let N := Nat.card B
  let _ : NeZero N := ⟨by omega⟩
  let v₀ : B := ⟨(eC ⟨0, by omega⟩).1, hCB (eC ⟨0, by omega⟩).2⟩
  obtain ⟨e, he0, hNI, _⟩ := (hO.induce B).exists_noncrossingInterval_equiv_of_not_isCutVertex
    hB.connected hB.not_isCutVertex hN3 v₀
  let H : SimpleGraph (Fin N) := (G.induce B).comap e.toEmbedding
  let φ₀ : cycleGraph C.card ↪g H :=
    { toEmbedding :=
        ⟨fun i ↦ e.symm ⟨(eC i).1, hCB (eC i).2⟩, fun i j hij ↦ by
          have := congrArg (fun x ↦ (e x).1) hij
          simp only [Equiv.apply_symm_apply] at this
          exact eC.injective (Subtype.ext this)⟩
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (e (e.symm ⟨(eC i).1, hCB (eC i).2⟩)).1
          (e (e.symm ⟨(eC j).1, hCB (eC j).2⟩)).1 ↔ (cycleGraph C.card).Adj i j
        simp only [Equiv.apply_symm_apply]
        exact eC.map_rel_iff }
  have hφ₀_0 : φ₀ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    apply e.injective
    rw [he0]
    exact e.apply_symm_apply v₀
  by_cases h1m : φ₀ ⟨1, by omega⟩ < φ₀ ⟨C.card - 1, by omega⟩
  · have hmono := cycleImage_strictMono_of_noncrossing hNI.hasNoncrossingEdges hm3 φ₀ hφ₀_0 h1m
    refine ⟨B, N, e, OrderEmbedding.ofStrictMono φ₀ hmono, false, hB, hCB, hN3,
      hNI.hasNoncrossingEdges, congrArg Fin.val hφ₀_0, fun i j ↦ φ₀.map_rel_iff,
      fun i ↦ congrArg Subtype.val (e.apply_symm_apply _)⟩
  · have hne1m : φ₀ ⟨1, by omega⟩ ≠ φ₀ ⟨C.card - 1, by omega⟩ :=
      φ₀.injective.ne (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
    have hm1 : φ₀ ⟨C.card - 1, by omega⟩ < φ₀ ⟨1, by omega⟩ :=
      lt_of_le_of_ne (le_of_not_gt h1m) hne1m.symm
    let φ₁ : cycleGraph C.card ↪g H := cycleRev.toEmbedding.trans φ₀
    have hneg0 : -(⟨0, by omega⟩ : Fin C.card) = ⟨0, by omega⟩ := Fin.ext (by simp)
    have hneg1 : -(⟨1, by omega⟩ : Fin C.card) = ⟨C.card - 1, by omega⟩ := by
      ext
      simp only [Fin.val_neg]
      rw [ite_eq_right_iff.mpr (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
    have hnegm1 : -(⟨C.card - 1, by omega⟩ : Fin C.card) = ⟨1, by omega⟩ := by
      rw [← hneg1, neg_neg]
    have hφ₁_0 : φ₁ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      change φ₀ (-(⟨0, by omega⟩ : Fin C.card)) = ⟨0, by omega⟩
      rw [hneg0, hφ₀_0]
    have hφ₁_1m : φ₁ ⟨1, by omega⟩ < φ₁ ⟨C.card - 1, by omega⟩ := by
      change φ₀ (-(⟨1, by omega⟩ : Fin C.card)) < φ₀ (-(⟨C.card - 1, by omega⟩ : Fin C.card))
      rw [hneg1, hnegm1]; exact hm1
    have hmono := cycleImage_strictMono_of_noncrossing hNI.hasNoncrossingEdges hm3 φ₁ hφ₁_0 hφ₁_1m
    refine ⟨B, N, e, OrderEmbedding.ofStrictMono φ₁ hmono, true, hB, hCB, hN3,
      hNI.hasNoncrossingEdges, congrArg Fin.val hφ₁_0, fun i j ↦ φ₁.map_rel_iff,
      fun i ↦ congrArg Subtype.val (e.apply_symm_apply _)⟩

end NoncrossingCycleEmbedding

end Papers.arxiv_2502_10136
