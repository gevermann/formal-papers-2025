module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Graph Constructions and Complexity Languages (`arXiv:2502.15982`)

Defines the paper's graph operations (`bipartiteLift` `B_G`, `loopedCliqueLift` `C_G^p`,
`simpleCliqueLift`, `digraphJoin` `D₁ ∇ D₂`, `layeredDigraph` `L(G, l)`, and `stCutNum` `ca(G, l)`)
together with canonical decision-problem instances, polynomial-time encodings, and languages for
restricted, digraph, simple, bipartite, and bounded-time hunting numbers.
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

/-! ### Section 1: Graph Constructions (`B_G`, `C_G^p`, `G ∇ H`, `L(G, l)`) -/

/-- Bipartite double lift `B_G` of a (possibly looped) digraph `D` on `V ⊕ V`: left vertices are
`Sum.inl v` and right vertices are `Sum.inr v`. A loop `D.Adj w w` maps to edge `w w'`. -/
def bipartiteLift {V : Type*} (D : Digraph V) : SimpleGraph (V ⊕ V) where
  Adj x y := match x, y with
    | .inl u, .inr v => D.Adj u v
    | .inr u, .inl v => D.Adj v u
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

@[simp]
lemma bipartiteLift_adj_inl_inr {V : Type*} (D : Digraph V) (u v : V) :
    (bipartiteLift D).Adj (.inl u) (.inr v) ↔ D.Adj u v := by rfl

@[simp]
lemma bipartiteLift_adj_inr_inl {V : Type*} (D : Digraph V) (u v : V) :
    (bipartiteLift D).Adj (.inr u) (.inl v) ↔ D.Adj v u := by rfl

@[simp]
lemma bipartiteLift_adj_inl_inl {V : Type*} (D : Digraph V) (u v : V) :
    ¬ (bipartiteLift D).Adj (.inl u) (.inl v) := not_false

@[simp]
lemma bipartiteLift_adj_inr_inr {V : Type*} (D : Digraph V) (u v : V) :
    ¬ (bipartiteLift D).Adj (.inr u) (.inr v) := not_false

lemma isBipartiteWith_bipartiteLift {V : Type*} (D : Digraph V) :
    (bipartiteLift D).IsBipartiteWith {x | x.isLeft} {x | x.isRight} := by
  refine ⟨Set.disjoint_left.mpr fun x hxL hxR ↦ by cases x <;> simp_all, ?_⟩
  rintro x y h
  cases x <;> cases y <;> simp at h ⊢

lemma isBipartite_bipartiteLift {V : Type*} (D : Digraph V) : (bipartiteLift D).IsBipartite :=
  (isBipartiteWith_bipartiteLift D).isBipartite

lemma bipartiteLift_toDigraph_eq {V : Type*} (G : SimpleGraph V) :
    bipartiteLift G.toDigraph = G.bipartiteDoubleCover := by
  ext x y
  cases x <;> cases y <;> simp [SimpleGraph.bipartiteDoubleCover, G.adj_comm]

/-- Tensor product `C_G^p = G ⊗ K^\circ_p` on `V × Fin p`. -/
def loopedCliqueLift {V : Type*} (D : Digraph V) (p : ℕ) : Digraph (V × Fin p) where
  Adj a b := D.Adj a.1 b.1

@[simp]
lemma loopedCliqueLift_adj {V : Type*} (D : Digraph V) (p : ℕ) (a b : V × Fin p) :
    (loopedCliqueLift D p).Adj a b ↔ D.Adj a.1 b.1 := by rfl

lemma loopedCliqueLift_isSymmetric {V : Type*} {D : Digraph V} (hD : D.IsSymmetric) (p : ℕ) :
    (loopedCliqueLift D p).IsSymmetric := fun _ _ h ↦ hD h

/-- Simple-graph tensor lift `G ⊗ K^\circ_p` for simple graphs `G`. -/
def simpleCliqueLift {V : Type*} (G : SimpleGraph V) (p : ℕ) : SimpleGraph (V × Fin p) where
  Adj a b := G.Adj a.1 b.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ G.loopless.irrefl a.1 h⟩

@[simp]
lemma simpleCliqueLift_adj {V : Type*} (G : SimpleGraph V) (p : ℕ) (a b : V × Fin p) :
    (simpleCliqueLift G p).Adj a b ↔ G.Adj a.1 b.1 := by rfl

lemma simpleCliqueLift_toDigraph {V : Type*} (G : SimpleGraph V) (p : ℕ) :
    (simpleCliqueLift G p).toDigraph = loopedCliqueLift G.toDigraph p := by
  ext a b; rfl

lemma isBipartite_simpleCliqueLift {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) (p : ℕ) :
    (simpleCliqueLift G p).IsBipartite := by
  obtain ⟨s, t, hst⟩ := hG.exists_isBipartiteWith
  have hbw : (simpleCliqueLift G p).IsBipartiteWith {a | a.1 ∈ s} {a | a.1 ∈ t} :=
    ⟨Set.disjoint_left.mpr fun a ha1 ha2 ↦ Set.disjoint_left.mp hst.disjoint ha1 ha2,
      fun a b hab ↦ hst.mem_of_adj hab⟩
  exact hbw.isBipartite

/-- Join `D₁ ∇ D₂` of two digraphs on `V ⊕ W`, adding all arcs in both directions between
`V` and `W`. -/
def digraphJoin {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W) : Digraph (V ⊕ W) where
  Adj x y := match x, y with
    | .inl u, .inl v => D₁.Adj u v
    | .inr u, .inr v => D₂.Adj u v
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True

@[simp]
lemma digraphJoin_adj_inl {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W) (u v : V) :
    (digraphJoin D₁ D₂).Adj (.inl u) (.inl v) ↔ D₁.Adj u v := by rfl

@[simp]
lemma digraphJoin_adj_inr {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W) (u v : W) :
    (digraphJoin D₁ D₂).Adj (.inr u) (.inr v) ↔ D₂.Adj u v := by rfl

@[simp]
lemma digraphJoin_adj_inl_inr {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W) (u : V) (w : W) :
    (digraphJoin D₁ D₂).Adj (.inl u) (.inr w) := trivial

@[simp]
lemma digraphJoin_adj_inr_inl {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W) (w : W) (u : V) :
    (digraphJoin D₁ D₂).Adj (.inr w) (.inl u) := trivial

lemma digraphJoin_isSymmetric {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) : (digraphJoin D₁ D₂).IsSymmetric := by
  intro x y h
  cases x <;> cases y <;> simp_all [h₁ _, h₂ _]

lemma simpleGraphJoin_toDigraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).toDigraph = digraphJoin G.toDigraph H.toDigraph := by
  ext x y
  cases x <;> cases y <;>
    simp [SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inr,
      SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr_inl]

/-- Vertices of the layered digraph `L(G, l)` (`source`, `sink`, and `l` layers of `V`). -/
inductive LayeredVertex (V : Type*) (l : ℕ) : Type _
  | source
  | sink
  | layer (v : V) (i : Fin l)
  deriving DecidableEq

instance {V : Type*} [Finite V] (l : ℕ) : Finite (LayeredVertex V l) := by
  let f : LayeredVertex V l → Unit ⊕ Unit ⊕ (V × Fin l)
    | .source => .inl ()
    | .sink => .inr (.inl ())
    | .layer v i => .inr (.inr (v, i))
  refine Finite.of_injective f fun a b h ↦ ?_
  cases a <;> cases b <;> simp_all [f]

/-- Layered digraph `L(G, l)` from Section 5.2 (`mainTCS.tex`, L592–599). -/
def layeredDigraph {V : Type*} (D : Digraph V) (l : ℕ) : Digraph (LayeredVertex V l) where
  Adj x y := match x, y with
    | .source, .layer _ i => i.1 = 0
    | .layer u i, .layer v j => i.1 + 1 = j.1 ∧ D.Adj u v
    | .layer _ i, .sink => i.1 + 1 = l
    | _, _ => False

@[simp]
lemma layeredDigraph_adj_source_layer {V : Type*} (D : Digraph V) (l : ℕ) (v : V)
    (i : Fin l) :
    (layeredDigraph D l).Adj .source (.layer v i) ↔ i.1 = 0 := by rfl

@[simp]
lemma layeredDigraph_adj_layer_layer {V : Type*} (D : Digraph V) (l : ℕ) (u v : V)
    (i j : Fin l) :
    (layeredDigraph D l).Adj (.layer u i) (.layer v j) ↔ i.1 + 1 = j.1 ∧ D.Adj u v := by rfl

@[simp]
lemma layeredDigraph_adj_layer_sink {V : Type*} (D : Digraph V) (l : ℕ) (v : V) (i : Fin l) :
    (layeredDigraph D l).Adj (.layer v i) .sink ↔ i.1 + 1 = l := by rfl

/-- An internal `s-t` vertex cut in `L(G, l)` hits every directed walk from `source` to `sink`. -/
def IsLayeredSTCut {V : Type*} (D : Digraph V) (l : ℕ) (C : Set (V × Fin l)) : Prop :=
  ∀ (w : TauCeti.ArrowWalk (layeredDigraph D l).AdjHom .source .sink),
    ∃ p : V × Fin l, p ∈ C ∧ LayeredVertex.layer p.1 p.2 ∈ w.vertices

private lemma exists_isLayeredSTCut_univ {V : Type*} [Finite V] (D : Digraph V) {l : ℕ}
    (_ : 1 ≤ l) :
    ∃ k : ℕ, ∃ C : Set (V × Fin l), C.Finite ∧ C.ncard ≤ k ∧ IsLayeredSTCut D l C := by
  refine ⟨Nat.card (V × Fin l), Set.univ, Set.toFinite _, by simp, fun w ↦ ?_⟩
  cases w with
  | cons p e =>
    rename_i y
    cases y with
    | source => exact False.elim e.down
    | sink => exact False.elim e.down
    | layer v i =>
      refine ⟨(v, i), Set.mem_univ _, ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ (List.mem_of_getLast? (TauCeti.ArrowWalk.vertices_getLast? p))

/-- Minimum `s-t` vertex-cut size `ca(G, l)` in `L(G, l)` (`1 ≤ l`). -/
noncomputable def stCutNum {V : Type*} [Finite V] (D : Digraph V) (l : ℕ) : ℕ :=
  let _ := Classical.decPred fun k ↦
    ∃ C : Set (V × Fin l), C.Finite ∧ C.ncard ≤ k ∧ IsLayeredSTCut D l C
  if hl : 1 ≤ l then Nat.find (exists_isLayeredSTCut_univ D hl) else 0

lemma stCutNum_le_iff {V : Type*} [Finite V] (D : Digraph V) {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    stCutNum D l ≤ k ↔
      ∃ C : Set (V × Fin l), C.Finite ∧ C.ncard ≤ k ∧ IsLayeredSTCut D l C := by
  classical
  simp only [stCutNum, hl, ↓reduceDIte]
  constructor
  · intro h
    obtain ⟨C, hfin, hC, hcut⟩ := Nat.find_spec (exists_isLayeredSTCut_univ D hl)
    exact ⟨C, hfin, hC.trans h, hcut⟩
  · intro h
    exact Nat.find_le h

/-! ### Section 2: Complexity Instances, Encodings, and Languages -/

private lemma encodeProdList_inj {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  intro p₁ p₂ h
  have h1 : ea p₁.1 = ea p₂.1 := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeProdList_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have h2 : eb p₁.2 = eb p₂.2 := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeProdList_def, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (ha h1) (hb h2)

private lemma unaryUnit_inj : Function.Injective unaryUnit := fun a b h ↦ by
  simpa [length_unaryUnit] using congrArg List.length h

/-- Canonical carrier for finite undirected graphs with optional loops (`D.IsSymmetric`). -/
abbrev FinSymmetricDigraph : Type := Σ n : ℕ, {D : Digraph (Fin n) // D.IsSymmetric}

/-- Row-major `n × n` adjacency bit-string encoding of `I : FinSymmetricDigraph`. -/
noncomputable def encodeFinSymmetricDigraph (I : FinSymmetricDigraph) : List Bool :=
  let _ := Classical.decRel I.2.1.Adj
  (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.1.Adj i j)

lemma encodeFinSymmetricDigraph_def (I : FinSymmetricDigraph) :
    encodeFinSymmetricDigraph I =
      let _ := Classical.decRel I.2.1.Adj
      (List.finRange I.1).flatMap fun i ↦
        (List.finRange I.1).map fun j ↦ decide (I.2.1.Adj i j) := by rfl

@[simp]
lemma length_encodeFinSymmetricDigraph (I : FinSymmetricDigraph) :
    (encodeFinSymmetricDigraph I).length = I.1 * I.1 := by
  simp [encodeFinSymmetricDigraph, List.length_flatMap, List.sum_replicate]

private lemma encodeFinSymmetricDigraph_getElem (I : FinSymmetricDigraph) (i j : Fin I.1) :
    (encodeFinSymmetricDigraph I)[i.1 * I.1 + j.1]'(by
        rw [length_encodeFinSymmetricDigraph]; nlinarith [i.2, j.2]) =
      let _ := Classical.decRel I.2.1.Adj; decide (I.2.1.Adj i j) := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.1.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.2]) =
        (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * I.1 + j.1 - (f a).length = k * I.1 + j.1 := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa [encodeFinSymmetricDigraph, f] using haux (List.finRange I.1) i.1 (by simp)

theorem encodeFinSymmetricDigraph_injective :
    Function.Injective encodeFinSymmetricDigraph := by
  rintro ⟨n, D, hD⟩ ⟨m, E, hE⟩ h
  have hlen : n * n = m * m := by
    simpa [length_encodeFinSymmetricDigraph] using congrArg List.length h
  have hnm : n = m := by nlinarith
  subst hnm
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  ext i j
  have hidx : i.1 * n + j.1 < (encodeFinSymmetricDigraph ⟨n, D, hD⟩).length := by
    rw [length_encodeFinSymmetricDigraph]; nlinarith [i.2, j.2]
  have hget : (encodeFinSymmetricDigraph ⟨n, D, hD⟩)[i.1 * n + j.1]'hidx =
      (encodeFinSymmetricDigraph ⟨n, E, hE⟩)[i.1 * n + j.1]'(h ▸ hidx) := by simp [h]
  rw [encodeFinSymmetricDigraph_getElem ⟨n, D, hD⟩ i j,
    encodeFinSymmetricDigraph_getElem ⟨n, E, hE⟩ i j] at hget
  simpa using congrArg (· = true) hget

/-- Instance `( (G, S_bits), k )` of the restricted hunting-number decision problem `h_S(G) ≤ k`. -/
abbrev RestrictedHuntingInstance : Type := (SimpleGraph.FinGraph × List Bool) × ℕ

/-- Decoded starting vertex set `S ⊆ Fin G.1` from bitmask `S_bits`. -/
def restrictedStartSet (G : SimpleGraph.FinGraph) (S_bits : List Bool) : Set (Fin G.1) :=
  {i : Fin G.1 | S_bits.getD i.1 false = true}

@[simp]
lemma mem_restrictedStartSet_iff (G : SimpleGraph.FinGraph) (S_bits : List Bool) (u : Fin G.1) :
    u ∈ restrictedStartSet G S_bits ↔ S_bits.getD u.1 false = true := Iff.rfl

/-- Polynomial-time canonical encoding of `RestrictedHuntingInstance`. -/
noncomputable def encodeRestrictedHunting :
    RestrictedHuntingInstance → List ((Bool ⊕ Bool) ⊕ Unit) :=
  encodeProdList (encodeProdList SimpleGraph.encodeFinGraph id) unaryUnit

lemma encodeRestrictedHunting_def (I : RestrictedHuntingInstance) :
    encodeRestrictedHunting I =
      encodeProdList (encodeProdList SimpleGraph.encodeFinGraph id) unaryUnit I := by rfl

theorem encodeRestrictedHunting_injective : Function.Injective encodeRestrictedHunting :=
  encodeProdList_inj
    (encodeProdList_inj SimpleGraph.encodeFinGraph_injective Function.injective_id)
    unaryUnit_inj

/-- Language `{((G, S_bits), k) | restrictedHuntingNumber G.2.toDigraph S ≤ k}`. -/
def restrictedHuntingLanguage : Set RestrictedHuntingInstance :=
  {I | restrictedHuntingNumber I.1.1.2.toDigraph (restrictedStartSet I.1.1 I.1.2) ≤ I.2}

@[simp]
lemma mem_restrictedHuntingLanguage_iff (I : RestrictedHuntingInstance) :
    I ∈ restrictedHuntingLanguage ↔
      restrictedHuntingNumber I.1.1.2.toDigraph (restrictedStartSet I.1.1 I.1.2) ≤ I.2 := Iff.rfl

/-- Instance `(D, k)` of the hunting-number decision problem on symmetric graphs with loops. -/
abbrev DigraphHuntingInstance : Type := FinSymmetricDigraph × ℕ

/-- Polynomial-time canonical encoding of `DigraphHuntingInstance`. -/
noncomputable def encodeDigraphHunting : DigraphHuntingInstance → List (Bool ⊕ Unit) :=
  encodeProdList encodeFinSymmetricDigraph unaryUnit

lemma encodeDigraphHunting_def (I : DigraphHuntingInstance) :
    encodeDigraphHunting I = encodeProdList encodeFinSymmetricDigraph unaryUnit I := by rfl

theorem encodeDigraphHunting_injective : Function.Injective encodeDigraphHunting :=
  encodeProdList_inj encodeFinSymmetricDigraph_injective unaryUnit_inj

/-- Language `{(D, k) | huntingNumber D ≤ k}` on finite symmetric graphs with loops. -/
def digraphHuntingLanguage : Set DigraphHuntingInstance :=
  {I | huntingNumber I.1.2.1 ≤ I.2}

@[simp]
lemma mem_digraphHuntingLanguage_iff (I : DigraphHuntingInstance) :
    I ∈ digraphHuntingLanguage ↔ huntingNumber I.1.2.1 ≤ I.2 := Iff.rfl

/-- Instance `(G, k)` of the hunting-number decision problem on finite simple graphs. -/
abbrev SimpleHuntingInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Polynomial-time canonical encoding of `SimpleHuntingInstance`. -/
noncomputable def encodeSimpleHunting : SimpleHuntingInstance → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

lemma encodeSimpleHunting_def (I : SimpleHuntingInstance) :
    encodeSimpleHunting I = encodeProdList SimpleGraph.encodeFinGraph unaryUnit I := by rfl

theorem encodeSimpleHunting_injective : Function.Injective encodeSimpleHunting :=
  encodeProdList_inj SimpleGraph.encodeFinGraph_injective unaryUnit_inj

/-- Language `{(G, k) | huntingNumber G.2.toDigraph ≤ k}` on finite simple graphs. -/
def simpleHuntingLanguage : Set SimpleHuntingInstance :=
  {I | huntingNumber I.1.2.toDigraph ≤ I.2}

@[simp]
lemma mem_simpleHuntingLanguage_iff (I : SimpleHuntingInstance) :
    I ∈ simpleHuntingLanguage ↔ huntingNumber I.1.2.toDigraph ≤ I.2 := Iff.rfl

/-- Bipartite hunting-number decision language `{(G, k) | G.IsBipartite ∧ h(G) ≤ k}`. -/
def bipartiteHuntingLanguage : Set SimpleHuntingInstance :=
  {I | I.1.2.IsBipartite ∧ huntingNumber I.1.2.toDigraph ≤ I.2}

@[simp]
lemma mem_bipartiteHuntingLanguage_iff (I : SimpleHuntingInstance) :
    I ∈ bipartiteHuntingLanguage ↔
      I.1.2.IsBipartite ∧ huntingNumber I.1.2.toDigraph ≤ I.2 := Iff.rfl

/-- Instance `((G, l), k)` of the bounded-time hunting-number problem `h(G, l) ≤ k`. -/
abbrev BoundedHuntingInstance : Type := (SimpleGraph.FinGraph × ℕ) × ℕ

/-- Polynomial-time canonical encoding of `BoundedHuntingInstance` (unary time limit `l`). -/
noncomputable def encodeBoundedHunting : BoundedHuntingInstance → List ((Bool ⊕ Unit) ⊕ Unit) :=
  encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit

lemma encodeBoundedHunting_def (I : BoundedHuntingInstance) :
    encodeBoundedHunting I =
      encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit I := by rfl

theorem encodeBoundedHunting_injective : Function.Injective encodeBoundedHunting :=
  encodeProdList_inj
    (encodeProdList_inj SimpleGraph.encodeFinGraph_injective unaryUnit_inj)
    unaryUnit_inj

/-- Language `{((G, l), k) | 1 ≤ l ∧ boundedHuntingNumber G.2.toDigraph l ≤ k}`. -/
def boundedHuntingLanguage : Set BoundedHuntingInstance :=
  {I | 1 ≤ I.1.2 ∧ boundedHuntingNumber I.1.1.2.toDigraph I.1.2 ≤ I.2}

@[simp]
lemma mem_boundedHuntingLanguage_iff (I : BoundedHuntingInstance) :
    I ∈ boundedHuntingLanguage ↔
      1 ≤ I.1.2 ∧ boundedHuntingNumber I.1.1.2.toDigraph I.1.2 ≤ I.2 := Iff.rfl

/-- Fixed time-limit language `{(G, k) | 1 ≤ l ∧ boundedHuntingNumber G.2.toDigraph l ≤ k}`. -/
def boundedHuntingFixedLanguage (l : ℕ) : Set SimpleHuntingInstance :=
  {I | 1 ≤ l ∧ boundedHuntingNumber I.1.2.toDigraph l ≤ I.2}

@[simp]
lemma mem_boundedHuntingFixedLanguage_iff (l : ℕ) (I : SimpleHuntingInstance) :
    I ∈ boundedHuntingFixedLanguage l ↔
      1 ≤ l ∧ boundedHuntingNumber I.1.2.toDigraph l ≤ I.2 := Iff.rfl

end Papers.arxiv_2502_15982
