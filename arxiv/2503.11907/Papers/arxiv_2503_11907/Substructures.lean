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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2503_11907.Defs

/-!
# Edge-Subdivided Trees `S(T)`, Substructures `𝒮`, and Hypergraph Family `ℱ`

Definitions and structural API for 1-subdivided trees `subdivideGraph T` (`S(T)`), the class `𝒮`
(`InClassS`), substructures in graphs (`IsTreeSubstructure`), and the hypergraph family `ℱ`
(`InClassF`) from Section 4.1 of `arXiv:2503.11907v1`, formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».subdivideGraph`, `Papers.«arxiv-2503.11907».subdivideBlackSet`,
  `Papers.«arxiv-2503.11907».isTree_subdivideGraph`: 1-subdivision `S(G)` of a graph `G`, its
  fixed-degree (black) vertex set `X(S(G))`, and preservation of `SimpleGraph.IsTree`.
- `Papers.«arxiv-2503.11907».InClassS`, `Papers.«arxiv-2503.11907».InClassS.isTree`,
  `Papers.«arxiv-2503.11907».InClassS.nonempty_and_bipartite_and_deg_two`: the subdivided-tree
  class `𝒮` (`F ≅ S(T)` for a tree `T` with `X(F)` corresponding to `V(T)`).
- `Papers.«arxiv-2503.11907».IsTreeSubstructure`,
  `Papers.«arxiv-2503.11907».IsTreeSubstructure.verts_eq_biUnion_closedNeighborSet`,
  `Papers.«arxiv-2503.11907».InClassF`: substructures `F ∈ 𝒮` in a graph `G` with fixed-degree
  set `X` and the predominated closed-neighborhood hypergraph family `ℱ`.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - `\label{def:cS}` (`main.tex:267-273`): `subdivideGraph`, `subdivideBlackSet`, `InClassS`, and
    `subdivideGraphBotIsoOfSubsingleton` (`S(P_1) = P_1`, `X(P_1) = V(P_1)`).
  - `\label{def:substructure}` (`main.tex:275-277`): `IsTreeSubstructure`.
  - `main.tex:403-405`: hypergraph family `InClassF` (`ℱ`).
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

section SubdividedTrees
universe u
variable {U : Type u} {V W : Type*}

/-- The graph `S(G)` obtained from `G` by subdividing every edge `e ∈ G.edgeSet` once, on vertex
type `W ⊕ G.edgeSet`. -/
def subdivideGraph (G : SimpleGraph W) : SimpleGraph (W ⊕ G.edgeSet) where
  Adj a b :=
    match a, b with
    | .inl w, .inr e => w ∈ (e : Sym2 W)
    | .inr e, .inl w => w ∈ (e : Sym2 W)
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

@[simp] theorem subdivideGraph_adj_inl_inl (G : SimpleGraph W) (u v : W) :
    ¬ (subdivideGraph G).Adj (.inl u) (.inl v) := by
  simp [subdivideGraph]

@[simp] theorem subdivideGraph_adj_inr_inr (G : SimpleGraph W) (e₁ e₂ : G.edgeSet) :
    ¬ (subdivideGraph G).Adj (.inr e₁) (.inr e₂) := by
  simp [subdivideGraph]

@[simp] theorem subdivideGraph_adj_inl_inr (G : SimpleGraph W) (w : W) (e : G.edgeSet) :
    (subdivideGraph G).Adj (.inl w) (.inr e) ↔ w ∈ (e : Sym2 W) := by rfl

@[simp] theorem subdivideGraph_adj_inr_inl (G : SimpleGraph W) (e : G.edgeSet) (w : W) :
    (subdivideGraph G).Adj (.inr e) (.inl w) ↔ w ∈ (e : Sym2 W) := by rfl

/-- The set `X(S(G)) = Set.range Sum.inl` of original (fixed-degree / black) vertices in
`subdivideGraph G`. -/
def subdivideBlackSet (G : SimpleGraph W) : Set (W ⊕ G.edgeSet) :=
  Set.range Sum.inl

lemma subdivideBlackSet_def (G : SimpleGraph W) :
    subdivideBlackSet G = Set.range Sum.inl := by rfl

@[simp] theorem mem_subdivideBlackSet_inl (G : SimpleGraph W) (w : W) :
    Sum.inl w ∈ subdivideBlackSet G := ⟨w, rfl⟩

@[simp] theorem notMem_subdivideBlackSet_inr (G : SimpleGraph W) (e : G.edgeSet) :
    Sum.inr e ∉ subdivideBlackSet G := by
  rw [subdivideBlackSet_def]
  rintro ⟨w, h⟩; cases h

@[simp] theorem compl_subdivideBlackSet (G : SimpleGraph W) :
    (subdivideBlackSet G)ᶜ = Set.range Sum.inr := by
  ext x; cases x <;> simp [subdivideBlackSet_def]

/-- `subdivideGraph G` is bipartite with bipartition `(subdivideBlackSet G,
(subdivideBlackSet G)ᶜ)`. -/
theorem isBipartiteWith_subdivideGraph (G : SimpleGraph W) :
    (subdivideGraph G).IsBipartiteWith (subdivideBlackSet G) (subdivideBlackSet G)ᶜ := by
  refine ⟨Disjoint.symm disjoint_compl_left, fun a b hadj ↦ ?_⟩
  rcases a with w | e <;> rcases b with w' | e' <;> simp at hadj ⊢

/-- On a 1-vertex edgeless graph `P₁`, `subdivideGraph G` is canonically isomorphic to `G` with
`subdivideBlackSet G = Set.univ`. -/
def subdivideGraphBotIsoOfSubsingleton [Subsingleton W] (G : SimpleGraph W) :
    subdivideGraph G ≃g G where
  toEquiv :=
    { toFun := fun x ↦ match x with
        | .inl w => w
        | .inr e => False.elim <| by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ a b =>
              exact G.ne_of_adj (G.mem_edgeSet.mp he) (Subsingleton.elim a b)
      invFun := Sum.inl
      left_inv := fun x ↦ by
        rcases x with w | ⟨e, he⟩
        · rfl
        · induction e using Sym2.ind with | _ a b =>
            exact False.elim (G.ne_of_adj (G.mem_edgeSet.mp he) (Subsingleton.elim a b))
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {a b} := by
    rcases a with w₁ | ⟨e, he⟩
    · rcases b with w₂ | ⟨e, he⟩
      · simp [Subsingleton.elim w₁ w₂]
      · induction e using Sym2.ind with | _ x y =>
          exact False.elim (G.ne_of_adj (G.mem_edgeSet.mp he) (Subsingleton.elim x y))
    · induction e using Sym2.ind with | _ x y =>
        exact False.elim (G.ne_of_adj (G.mem_edgeSet.mp he) (Subsingleton.elim x y))

@[simp] theorem subdivideGraphBotIsoOfSubsingleton_apply_inl [Subsingleton W]
    (G : SimpleGraph W) (w : W) :
    subdivideGraphBotIsoOfSubsingleton G (.inl w) = w := by
  change w = w
  rfl

/-- Every subdivision vertex `.inr e` in `subdivideGraph G` has open neighborhood `{.inl u, .inl v}`
of cardinality `2` where `e = s(u, v)`. -/
theorem ncard_neighborSet_subdivideGraph_inr (G : SimpleGraph W) (e : G.edgeSet) :
    ((subdivideGraph G).neighborSet (.inr e)).ncard = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp he)
    have hEq : (subdivideGraph G).neighborSet (.inr ⟨s(u, v), he⟩) = {.inl u, .inl v} := by
      ext z; rcases z with w | e' <;> simp [SimpleGraph.mem_neighborSet]
    rw [hEq, Set.ncard_pair (fun h ↦ huv (Sum.inl.inj h))]

/-- For every original vertex `w : W`, `(subdivideGraph G).neighborSet (.inl w)` is in bijection
with `G.neighborSet w`. -/
noncomputable def neighborSetSubdivideGraphInlEquiv (G : SimpleGraph W) (w : W) :
    G.neighborSet w ≃ (subdivideGraph G).neighborSet (.inl w) where
  toFun u := ⟨.inr ⟨s(w, u.1), G.mem_edgeSet.mpr u.2⟩, by simp [SimpleGraph.mem_neighborSet]⟩
  invFun z := by
    rcases z with ⟨w' | ⟨e, he⟩, hz⟩
    · exact False.elim (by simp [SimpleGraph.mem_neighborSet] at hz)
    · have hwe : w ∈ e := by simpa [SimpleGraph.mem_neighborSet] using hz
      exact ⟨Sym2.Mem.other hwe, G.mem_edgeSet.mp (by rwa [Sym2.other_spec hwe])⟩
  left_inv u := by
    ext; dsimp
    have hmem : w ∈ (s(w, u.1) : Sym2 W) := Sym2.mem_mk_left w u.1
    have hspec := Sym2.other_spec hmem
    rw [Sym2.eq_iff] at hspec
    rcases hspec with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (G.ne_of_adj u.2)
  right_inv z := by
    rcases z with ⟨w' | ⟨e, he⟩, hz⟩
    · exact False.elim (by simp [SimpleGraph.mem_neighborSet] at hz)
    · have hwe : w ∈ e := by simpa [SimpleGraph.mem_neighborSet] using hz
      ext; simp [Sym2.other_spec hwe]

theorem ncard_neighborSet_subdivideGraph_inl (G : SimpleGraph W) (w : W) :
    ((subdivideGraph G).neighborSet (.inl w)).ncard = (G.neighborSet w).ncard := by
  symm
  exact Set.ncard_congr (fun u hu ↦ (neighborSetSubdivideGraphInlEquiv G w ⟨u, hu⟩).1)
    (fun u hu ↦ (neighborSetSubdivideGraphInlEquiv G w ⟨u, hu⟩).2)
    (fun u₁ u₂ hu₁ hu₂ hEq ↦ congrArg Subtype.val <|
      (neighborSetSubdivideGraphInlEquiv G w).injective (Subtype.ext hEq))
    (fun z hz ↦ ⟨((neighborSetSubdivideGraphInlEquiv G w).symm ⟨z, hz⟩).1,
      ((neighborSetSubdivideGraphInlEquiv G w).symm ⟨z, hz⟩).2,
      congrArg Subtype.val ((neighborSetSubdivideGraphInlEquiv G w).apply_symm_apply ⟨z, hz⟩)⟩)

private lemma reachable_inl_subdivideGraph {G : SimpleGraph W} {u v : W} (h : G.Reachable u v) :
    (subdivideGraph G).Reachable (.inl u) (.inl v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    let ed : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
    exact (Adj.reachable (subdivideGraph_adj_inl_inr G a ed |>.mpr (Sym2.mem_mk_left a b))).trans <|
      (Adj.reachable (subdivideGraph_adj_inr_inl G ed b |>.mpr (Sym2.mem_mk_right a b))).trans ih

private lemma isBridge_inl_inr_subdivideGraph {T : SimpleGraph W} (hT : T.IsTree) (u : W)
    (e : T.edgeSet) (hue : u ∈ (e : Sym2 W)) :
    (subdivideGraph T).IsBridge s(Sum.inl u, Sum.inr e) := by
  classical
  let v : W := Sym2.Mem.other hue
  have he_eq : (e : Sym2 W) = s(u, v) := (Sym2.other_spec hue).symm
  have huv_adj : T.Adj u v := T.mem_edgeSet.mp (he_eq ▸ e.2)
  have hBridge : T.IsBridge s(u, v) :=
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) huv_adj
  rw [isBridge_iff] at hBridge ⊢
  have hExEnd : ∀ e' : T.edgeSet, ∃ x : W, x ∈ (e' : Sym2 W) := fun ⟨s', _⟩ ↦ by
    induction s' using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  let pickEnd : T.edgeSet → W := fun e' ↦
    if e' = e then v else (hExEnd e').choose
  have hPickMem : ∀ e' : T.edgeSet, pickEnd e' ∈ (e' : Sym2 W) := fun e' ↦ by
    dsimp [pickEnd]
    split_ifs with hEq
    · subst hEq; rw [he_eq]; exact Sym2.mem_mk_right u v
    · exact (hExEnd e').choose_spec
  let proj : W ⊕ T.edgeSet → W := Sum.elim id pickEnd
  have hStep : ∀ {a b : W ⊕ T.edgeSet},
      ((subdivideGraph T).deleteEdges {s(Sum.inl u, Sum.inr e)}).Adj a b →
      (T.deleteEdges {s(u, v)}).Reachable (proj a) (proj b) := by
    intro a b hadj
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
    obtain ⟨hadj, hne⟩ := hadj
    have hInlInr : ∀ (w : W) (e' : T.edgeSet), w ∈ (e' : Sym2 W) → s(Sum.inl w, Sum.inr e') ≠
        s(Sum.inl u, Sum.inr e) → (T.deleteEdges {s(u, v)}).Reachable w (pickEnd e') := by
      intro w e' hwe' hne'
      by_cases hEq : e' = e
      · subst hEq
        have hwv : w = v := by
          rw [he_eq, Sym2.mem_iff] at hwe'
          rcases hwe' with rfl | rfl
          · exact False.elim (hne' rfl)
          · rfl
        subst hwv; simp [pickEnd]
      · set z : W := pickEnd e'
        have hp : z ∈ (e' : Sym2 W) := hPickMem e'
        rcases eq_or_ne w z with hEqW | hNeW
        · rw [hEqW]
        · refine Adj.reachable (deleteEdges_adj.mpr ⟨?_, ?_⟩)
          · rcases e' with ⟨s', hs'⟩
            induction s' using Sym2.ind with | _ x y =>
              have hxy : T.Adj x y := T.mem_edgeSet.mp hs'
              change w ∈ s(x, y) at hwe'
              change z ∈ s(x, y) at hp
              rw [Sym2.mem_iff] at hwe' hp
              rcases hwe' with hwx | hwy <;> rcases hp with hzx | hzy
              · exact absurd (hwx.trans hzx.symm) hNeW
              · rw [hwx, hzy]; exact hxy
              · rw [hwy, hzx]; exact hxy.symm
              · exact absurd (hwy.trans hzy.symm) hNeW
          · rw [Set.mem_singleton_iff]
            intro hPair
            refine hEq (Subtype.ext ?_)
            rw [he_eq, ← hPair]
            rcases e' with ⟨s', hs'⟩
            induction s' using Sym2.ind with | _ x y =>
              change w ∈ s(x, y) at hwe'
              change z ∈ s(x, y) at hp
              rw [Sym2.mem_iff] at hwe' hp
              rcases hwe' with hwx | hwy <;> rcases hp with hzx | hzy
              · exact absurd (hwx.trans hzx.symm) hNeW
              · rw [hwx, hzy]
              · rw [hwy, hzx]; exact Sym2.eq_swap
              · exact absurd (hwy.trans hzy.symm) hNeW
    rcases a with w | e' <;> rcases b with w' | e''
    · exact False.elim (subdivideGraph_adj_inl_inl T w w' hadj)
    · exact hInlInr w e'' hadj hne
    · exact (hInlInr w' e' hadj (by rwa [Sym2.eq_swap])).symm
    · exact False.elim (subdivideGraph_adj_inr_inr T e' e'' hadj)
  rintro ⟨p⟩
  have hWalk : ∀ {x y : W ⊕ T.edgeSet}
      (q : ((subdivideGraph T).deleteEdges {s(Sum.inl u, Sum.inr e)}).Walk x y),
      (T.deleteEdges {s(u, v)}).Reachable (proj x) (proj y) := by
    intro x y q
    induction q with
    | nil => exact Reachable.refl _
    | cons hq _ ih => exact (hStep hq).trans ih
  exact hBridge (by simpa [proj, pickEnd] using hWalk p)

/-- Subdividing every edge of a tree `T` once produces a tree `subdivideGraph T`. -/
theorem isTree_subdivideGraph {T : SimpleGraph W} (hT : T.IsTree) :
    (subdivideGraph T).IsTree := by
  have hne : Nonempty W := hT.connected.nonempty
  obtain ⟨w₀⟩ := hne
  have : Nonempty (W ⊕ T.edgeSet) := ⟨Sum.inl w₀⟩
  refine ⟨⟨fun a b ↦ ?_⟩, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hadj ↦ ?_⟩
  · have hInl : ∀ x : W ⊕ T.edgeSet, (subdivideGraph T).Reachable (.inl w₀) x := by
      rintro (w | e)
      · exact reachable_inl_subdivideGraph (hT.connected w₀ w)
      · rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with | _ u v =>
          exact (reachable_inl_subdivideGraph (hT.connected w₀ u)).trans
            (Adj.reachable (subdivideGraph_adj_inl_inr T u ⟨s(u, v), hs⟩ |>.mpr
              (Sym2.mem_mk_left u v)))
    exact (hInl a).symm.trans (hInl b)
  · rcases a with u | e <;> rcases b with u' | e'
    · exact False.elim (subdivideGraph_adj_inl_inl T u u' hadj)
    · exact isBridge_inl_inr_subdivideGraph hT u e' hadj
    · rw [Sym2.eq_swap]
      exact isBridge_inl_inr_subdivideGraph hT u' e hadj
    · exact False.elim (subdivideGraph_adj_inr_inr T e e' hadj)

/-- A graph `F` with designated fixed-degree (black) vertex set `X` belongs to the subdivided-tree
family `𝒮` (`F ≅ S(T)` for a tree `T` with `X(F)` corresponding to `V(T)`). -/
def InClassS (F : SimpleGraph U) (X : Set U) : Prop :=
  ∃ (T : SimpleGraph X) (e : subdivideGraph T ≃g F), T.IsTree ∧ e '' subdivideBlackSet T = X

lemma inClassS_def (F : SimpleGraph U) (X : Set U) :
    InClassS F X ↔
      ∃ (T : SimpleGraph X) (e : subdivideGraph T ≃g F),
        T.IsTree ∧ e '' subdivideBlackSet T = X := by rfl

@[simp, grind =] theorem inClassS_iff {F : SimpleGraph U} {X : Set U} :
    InClassS F X ↔
      ∃ (T : SimpleGraph X) (e : subdivideGraph T ≃g F),
        T.IsTree ∧ e '' subdivideBlackSet T = X := by rfl

/-- Every graph `(F, X) ∈ 𝒮` is a tree. -/
theorem InClassS.isTree {F : SimpleGraph U} {X : Set U} (h : InClassS F X) : F.IsTree := by
  rw [inClassS_iff] at h
  obtain ⟨T, e, hT, _⟩ := h
  have hSub : (subdivideGraph T).IsTree := isTree_subdivideGraph hT
  exact ⟨e.connected_iff.mp hSub.connected,
    fun _ p hp ↦ hSub.isAcyclic (p.map e.symm.toHom) (hp.map e.symm.injective)⟩

/-- Universe-same arbitrary-tree characterization of `InClassS`: `(F, X) ∈ 𝒮` iff `F ≅ S(T)` for
some tree `T : SimpleGraph W` (`W : Type u`) mapping `V(T)` onto `X`. -/
theorem inClassS_iff_exists_tree {F : SimpleGraph U} {X : Set U} :
    InClassS F X ↔
      ∃ (W : Type u) (T : SimpleGraph W) (e : subdivideGraph T ≃g F),
        T.IsTree ∧ e '' subdivideBlackSet T = X := by
  rw [inClassS_iff]
  refine ⟨fun ⟨T, e, hT, hX⟩ ↦ ⟨X, T, e, hT, hX⟩, ?_⟩
  rintro ⟨W, T, e, hT, hX⟩
  have hMem : ∀ w : W, e (.inl w) ∈ X := fun w ↦ hX ▸ ⟨.inl w, mem_subdivideBlackSet_inl T w, rfl⟩
  let φ : W ≃ X := Equiv.ofBijective (fun w ↦ ⟨e (.inl w), hMem w⟩)
    ⟨fun w₁ w₂ hEq ↦ Sum.inl.inj (e.injective (congrArg Subtype.val hEq)),
      fun ⟨x, hx⟩ ↦ by
        rw [← hX, subdivideBlackSet_def] at hx
        obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hx
        exact ⟨w, rfl⟩⟩
  let T' : SimpleGraph X := T.comap φ.symm
  let eT : T ≃g T' :=
    { toEquiv := φ
      map_rel_iff' := by intro a b; simp [T'] }
  have hT' : T'.IsTree := by
    refine ⟨eT.connected_iff.mp hT.connected, fun _ p hp ↦ ?_⟩
    exact hT.isAcyclic (p.map eT.symm.toHom) (hp.map eT.symm.injective)
  let edgeEquiv : T'.edgeSet ≃ T.edgeSet :=
    { toFun := fun ⟨s, hs⟩ ↦
        ⟨Sym2.map φ.symm s, by
          induction s using Sym2.ind with | _ a b =>
            simpa [T'] using T'.mem_edgeSet.mp hs⟩
      invFun := fun ⟨s, hs⟩ ↦
        ⟨Sym2.map φ s, by
          induction s using Sym2.ind with | _ a b =>
            simpa [T'] using T.mem_edgeSet.mp hs⟩
      left_inv := fun ⟨s, _⟩ ↦ by ext; simp [Sym2.map_map]
      right_inv := fun ⟨s, _⟩ ↦ by ext; simp [Sym2.map_map] }
  let subIso : subdivideGraph T' ≃g subdivideGraph T :=
    { toEquiv := Equiv.sumCongr φ.symm edgeEquiv
      map_rel_iff' := fun {a b} ↦ by
        rcases a with x | ⟨s, hs⟩ <;> rcases b with y | ⟨t, ht⟩
        · simp
        · dsimp [edgeEquiv]
          induction t using Sym2.ind with | _ u v => simp [φ.symm.injective.eq_iff]
        · dsimp [edgeEquiv]
          induction s using Sym2.ind with | _ u v => simp [φ.symm.injective.eq_iff]
        · simp }
  refine ⟨T', subIso.trans e, hT', ?_⟩
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [subdivideBlackSet_def] at hp
    obtain ⟨x, rfl⟩ := hp
    exact hMem (φ.symm x)
  · intro hz
    have hz' : z ∈ e '' subdivideBlackSet T := hX.symm ▸ hz
    rw [subdivideBlackSet_def] at hz'
    obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hz'
    exact ⟨.inl (φ w), mem_subdivideBlackSet_inl T' (φ w), by simp [subIso]⟩

/-- For any tree `T`, `(subdivideGraph T, subdivideBlackSet T)` belongs to `𝒮`. -/
theorem inClassS_subdivideGraph_of_isTree {T : SimpleGraph U} (hT : T.IsTree) :
    InClassS (subdivideGraph T) (subdivideBlackSet T) :=
  inClassS_iff_exists_tree.mpr ⟨U, T, SimpleGraph.Iso.refl, hT, by simp⟩

/-- Graph isomorphisms transport membership in `𝒮`. -/
theorem inClassS_iso_iff {F₁ : SimpleGraph V} {F₂ : SimpleGraph W} (e : F₁ ≃g F₂) (X : Set V) :
    InClassS F₂ (e '' X) ↔ InClassS F₁ X := by
  rw [inClassS_iff, inClassS_iff]
  let φX : X ≃ (e '' X : Set W) :=
    { toFun := fun x ↦ ⟨e x.1, Set.mem_image_of_mem e x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨x, hx, hEq⟩ := y.2
        simpa [← hEq] using hx⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  constructor
  · rintro ⟨T₂, ψ, hT₂, hX₂⟩
    let T₁ : SimpleGraph X := T₂.comap φX
    let eT : T₁ ≃g T₂ := { toEquiv := φX, map_rel_iff' := Iff.rfl }
    have hT₁ : T₁.IsTree :=
      ⟨eT.symm.connected_iff.mp hT₂.connected,
        fun _ p hp ↦ hT₂.isAcyclic (p.map eT.toHom) (hp.map eT.injective)⟩
    let edgeEqv : T₁.edgeSet ≃ T₂.edgeSet :=
      { toFun := fun ⟨s, hs⟩ ↦
          ⟨Sym2.map φX s, by
            induction s using Sym2.ind with | _ a b =>
              simpa [T₁] using T₁.mem_edgeSet.mp hs⟩
        invFun := fun ⟨s, hs⟩ ↦
          ⟨Sym2.map φX.symm s, by
            induction s using Sym2.ind with | _ a b =>
              simpa [T₁, φX] using T₂.mem_edgeSet.mp hs⟩
        left_inv := fun ⟨s, _⟩ ↦ by ext; simp [Sym2.map_map]
        right_inv := fun ⟨s, _⟩ ↦ by ext; simp [Sym2.map_map] }
    let subEqv : subdivideGraph T₁ ≃g subdivideGraph T₂ :=
      { toEquiv := Equiv.sumCongr φX edgeEqv
        map_rel_iff' := fun {a b} ↦ by
          rcases a with x | ⟨s, hs⟩ <;> rcases b with y | ⟨t, ht⟩
          · simp
          · dsimp [edgeEqv]; induction t using Sym2.ind with | _ u v => simp [φX.injective.eq_iff]
          · dsimp [edgeEqv]; induction s using Sym2.ind with | _ u v => simp [φX.injective.eq_iff]
          · simp }
    refine ⟨T₁, (subEqv.trans ψ).trans e.symm, hT₁, ?_⟩
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hmem : ψ (subEqv p) ∈ ψ '' subdivideBlackSet T₂ := by
        refine ⟨subEqv p, ?_, rfl⟩
        rw [subdivideBlackSet_def] at hp ⊢
        obtain ⟨x, rfl⟩ := hp; exact ⟨φX x, rfl⟩
      rw [hX₂] at hmem
      obtain ⟨x, hx, hEq⟩ := hmem
      simpa [← hEq] using hx
    · intro hv
      have hmem : e v ∈ ψ '' subdivideBlackSet T₂ := hX₂.symm ▸ Set.mem_image_of_mem e hv
      rw [subdivideBlackSet_def] at hmem
      obtain ⟨_, ⟨y, rfl⟩, hEq⟩ := hmem
      refine ⟨.inl (φX.symm y), mem_subdivideBlackSet_inl T₁ (φX.symm y), ?_⟩
      have hsub : subEqv (.inl (φX.symm y)) = .inl y := by simp [subEqv]
      change e.symm (ψ (subEqv (.inl (φX.symm y)))) = v
      rw [hsub, hEq]; simp
  · rintro ⟨T₁, ψ, hT₁, hX₁⟩
    let T₂ : SimpleGraph (e '' X) := T₁.comap φX.symm
    let eT : T₂ ≃g T₁ := { toEquiv := φX.symm, map_rel_iff' := Iff.rfl }
    have hT₂ : T₂.IsTree :=
      ⟨eT.symm.connected_iff.mp hT₁.connected,
        fun _ p hp ↦ hT₁.isAcyclic (p.map eT.toHom) (hp.map eT.injective)⟩
    let edgeEqv : T₂.edgeSet ≃ T₁.edgeSet :=
      { toFun := fun ⟨s, hs⟩ ↦
          ⟨Sym2.map φX.symm s, by
            induction s using Sym2.ind with | _ a b =>
              simpa [T₂] using T₂.mem_edgeSet.mp hs⟩
        invFun := fun ⟨s, hs⟩ ↦
          ⟨Sym2.map φX s, by
            induction s using Sym2.ind with | _ a b =>
              simpa [T₂, φX] using T₁.mem_edgeSet.mp hs⟩
        left_inv := fun ⟨s, _⟩ ↦ by ext; simp [Sym2.map_map]
        right_inv := fun ⟨s, _⟩ ↦ by ext; simp [Sym2.map_map] }
    let subEqv : subdivideGraph T₂ ≃g subdivideGraph T₁ :=
      { toEquiv := Equiv.sumCongr φX.symm edgeEqv
        map_rel_iff' := fun {a b} ↦ by
          rcases a with x | ⟨s, hs⟩ <;> rcases b with y | ⟨t, ht⟩
          · simp
          · dsimp [edgeEqv]
            induction t using Sym2.ind with | _ u v => simp [φX.symm.injective.eq_iff]
          · dsimp [edgeEqv]
            induction s using Sym2.ind with | _ u v => simp [φX.symm.injective.eq_iff]
          · simp }
    refine ⟨T₂, (subEqv.trans ψ).trans e, hT₂, ?_⟩
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [subdivideBlackSet_def] at hp
      obtain ⟨y, rfl⟩ := hp
      have hmem : ψ (.inl (φX.symm y)) ∈ ψ '' subdivideBlackSet T₁ :=
        ⟨.inl (φX.symm y), mem_subdivideBlackSet_inl T₁ (φX.symm y), rfl⟩
      rw [hX₁] at hmem
      exact Set.mem_image_of_mem e hmem
    · rintro ⟨v, hv, rfl⟩
      have hmem : v ∈ ψ '' subdivideBlackSet T₁ := hX₁.symm ▸ hv
      rw [subdivideBlackSet_def] at hmem
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hmem
      refine ⟨.inl (φX x), mem_subdivideBlackSet_inl T₂ (φX x), ?_⟩
      change e (ψ (subEqv (.inl (φX x)))) = e (ψ (.inl x))
      simp [subEqv]

/-- Every `(F, X) ∈ 𝒮` has nonempty black set `X`, bipartition `(X, Xᶜ)`, and degree `2` at every
white vertex `y ∈ Xᶜ`. -/
theorem InClassS.nonempty_and_bipartite_and_deg_two {F : SimpleGraph U} {X : Set U}
    (h : InClassS F X) :
    X.Nonempty ∧ F.IsBipartiteWith X Xᶜ ∧ ∀ y ∈ Xᶜ, (F.neighborSet y).ncard = 2 := by
  rw [inClassS_iff] at h
  obtain ⟨T, e, hT, hX⟩ := h
  have hneX : Nonempty X := hT.connected.nonempty
  obtain ⟨x₀⟩ := hneX
  have hCompl : e '' (subdivideBlackSet T)ᶜ = Xᶜ := by
    ext u; simp only [Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩ huX
      have hu' : e z ∈ e '' subdivideBlackSet T := hX.symm ▸ huX
      obtain ⟨z', hz', hEq⟩ := hu'
      exact hz (e.injective hEq ▸ hz')
    · intro hNot
      refine ⟨e.symm u, fun hz ↦ hNot ?_, by simp⟩
      exact hX.subset ⟨e.symm u, hz, by simp⟩
  refine ⟨⟨x₀.1, x₀.2⟩,
    ⟨Disjoint.symm disjoint_compl_left, fun u v huv ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have hadj : (subdivideGraph T).Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
    rcases h1 : e.symm u with x | ed <;> rcases h2 : e.symm v with x' | ed'
    · rw [h1, h2] at hadj; exact False.elim (subdivideGraph_adj_inl_inl T x x' hadj)
    · refine Or.inl ⟨hX.subset ⟨Sum.inl x, mem_subdivideBlackSet_inl T x, ?_⟩, ?_⟩
      · rw [← h1]; simp
      · rw [← hCompl]; refine ⟨Sum.inr ed', notMem_subdivideBlackSet_inr T ed', ?_⟩
        rw [← h2]; simp
    · refine Or.inr ⟨?_, hX.subset ⟨Sum.inl x', mem_subdivideBlackSet_inl T x', ?_⟩⟩
      · rw [← hCompl]; refine ⟨Sum.inr ed, notMem_subdivideBlackSet_inr T ed, ?_⟩
        rw [← h1]; simp
      · rw [← h2]; simp
    · rw [h1, h2] at hadj; exact False.elim (subdivideGraph_adj_inr_inr T ed ed' hadj)
  · rw [← hCompl, compl_subdivideBlackSet] at hy
    obtain ⟨_, ⟨ed, rfl⟩, rfl⟩ := hy
    have hImg : F.neighborSet (e (.inr ed)) = e '' (subdivideGraph T).neighborSet (.inr ed) := by
      ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      exact ⟨fun hz ↦ ⟨e.symm z, by simpa using e.symm.map_rel_iff.mpr hz, by simp⟩,
        fun ⟨w, hw, hEq⟩ ↦ hEq ▸ e.map_rel_iff.mpr hw⟩
    rw [hImg, Set.ncard_image_of_injective _ e.injective]
    exact ncard_neighborSet_subdivideGraph_inr T ed

/-- A subgraph `F` of `G` with designated black vertex set `X` is a *substructure* (`F ∈ 𝒮` in
`G`) if `X ⊆ F.verts`, `(F.coe, X) ∈ 𝒮`, and every `v ∈ X` has the same neighborhood cardinality
in `G` and `F` (`deg_G(v) = deg_F(v)`). -/
def IsTreeSubstructure (G : SimpleGraph V) (F : G.Subgraph) (X : Set V) : Prop :=
  X ⊆ F.verts ∧ InClassS F.coe {u : F.verts | u.1 ∈ X} ∧
    ∀ v ∈ X, (G.neighborSet v).ncard = (F.neighborSet v).ncard

lemma isTreeSubstructure_def (G : SimpleGraph V) (F : G.Subgraph) (X : Set V) :
    IsTreeSubstructure G F X ↔
      X ⊆ F.verts ∧ InClassS F.coe {u : F.verts | u.1 ∈ X} ∧
        ∀ v ∈ X, (G.neighborSet v).ncard = (F.neighborSet v).ncard := by rfl

@[simp, grind =] theorem isTreeSubstructure_iff {G : SimpleGraph V} {F : G.Subgraph} {X : Set V} :
    IsTreeSubstructure G F X ↔
      X ⊆ F.verts ∧ InClassS F.coe {u : F.verts | u.1 ∈ X} ∧
        ∀ v ∈ X, (G.neighborSet v).ncard = (F.neighborSet v).ncard := by rfl

/-- Every substructure `F ∈ 𝒮` in `G` is a tree (`F.coe.IsTree`). -/
theorem IsTreeSubstructure.isTree {G : SimpleGraph V} {F : G.Subgraph} {X : Set V}
    (h : IsTreeSubstructure G F X) : F.coe.IsTree :=
  (isTreeSubstructure_iff.mp h).2.1.isTree

/-- On a finite graph `G`, `IsTreeSubstructure G F X` implies `F.neighborSet v = G.neighborSet v`
for every fixed-degree vertex `v ∈ X`. -/
theorem IsTreeSubstructure.neighborSet_eq [Finite V] {G : SimpleGraph V} {F : G.Subgraph}
    {X : Set V} (h : IsTreeSubstructure G F X) {v : V} (hv : v ∈ X) :
    F.neighborSet v = G.neighborSet v := by
  rw [isTreeSubstructure_iff] at h
  exact Set.eq_of_subset_of_ncard_le (F.neighborSet_subset v) (h.2.2 v hv).le (Set.toFinite _)

/-- On a finite graph `G`, the closed neighborhood in `F.coe` of any `v ∈ X` pushes forward onto
`G.closedNeighborSet v`. -/
theorem IsTreeSubstructure.closedNeighborSet_eq [Finite V] {G : SimpleGraph V} {F : G.Subgraph}
    {X : Set V} (h : IsTreeSubstructure G F X) {v : V} (hv : v ∈ X) :
    Subtype.val '' F.coe.closedNeighborSet ⟨v, (isTreeSubstructure_iff.mp h).1 hv⟩ =
      G.closedNeighborSet v := by
  have hN := h.neighborSet_eq hv
  have hvF : v ∈ F.verts := (isTreeSubstructure_iff.mp h).1 hv
  ext w
  simp only [Set.mem_image, SimpleGraph.mem_closedNeighborSet, Subgraph.coe_adj]
  constructor
  · rintro ⟨⟨u, hu⟩, hEq | hadj, rfl⟩
    · exact Or.inl (congrArg Subtype.val hEq)
    · exact Or.inr hadj.adj_sub
  · rintro (rfl | hadj)
    · exact ⟨⟨w, hvF⟩, Or.inl rfl, rfl⟩
    · have hwMem : w ∈ F.neighborSet v := hN.symm ▸ hadj
      have hwF : F.Adj v w := by simpa [SimpleGraph.Subgraph.mem_neighborSet] using hwMem
      exact ⟨⟨w, F.edge_vert hwF.symm⟩, Or.inr hwF, rfl⟩

/-- On a finite graph `G`, the vertex set of any substructure `(F, X)` equals
`⋃ x ∈ X, G.closedNeighborSet x`. -/
theorem IsTreeSubstructure.verts_eq_biUnion_closedNeighborSet [Finite V] {G : SimpleGraph V}
    {F : G.Subgraph} {X : Set V} (h : IsTreeSubstructure G F X) :
    F.verts = ⋃ x ∈ X, G.closedNeighborSet x := by
  obtain ⟨hXF, hInS, _⟩ := isTreeSubstructure_iff.mp h
  obtain ⟨_, hBip, hDeg2⟩ := hInS.nonempty_and_bipartite_and_deg_two
  ext v
  simp only [Set.mem_iUnion]
  constructor
  · intro hvF
    by_cases hvX : v ∈ X
    · exact ⟨v, hvX, G.self_mem_closedNeighborSet v⟩
    · have hDeg := hDeg2 ⟨v, hvF⟩ hvX
      have hNe : (F.coe.neighborSet ⟨v, hvF⟩).Nonempty := by
        by_contra hEmp
        rw [Set.not_nonempty_iff_eq_empty] at hEmp
        rw [hEmp, Set.ncard_empty] at hDeg
        omega
      obtain ⟨⟨x, hxF⟩, hadj⟩ := hNe
      have hxX : x ∈ X := by
        rcases hBip.2 hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (hvX h1)
        · exact h2
      exact ⟨x, hxX, Or.inr hadj.adj_sub.symm⟩
  · rintro ⟨x, hxX, hvN⟩
    rw [← h.closedNeighborSet_eq hxX] at hvN
    obtain ⟨⟨u, huF⟩, _, rfl⟩ := hvN
    exact huF

/-- The hypergraph family `ℱ = {𝒩(F, V(F) \ X(F)) : F ∈ 𝒮}` (up to injective vertex relabeling onto
`V(H)`). -/
def InClassF (H : Hypergraph V) : Prop :=
  ∃ (F : SimpleGraph V(H)) (X : Set V(H)),
    InClassS F X ∧ H = (closedNeighborHypergraph F Xᶜ).image Subtype.val

lemma inClassF_def (H : Hypergraph V) :
    InClassF H ↔ ∃ (F : SimpleGraph V(H)) (X : Set V(H)),
      InClassS F X ∧ H = (closedNeighborHypergraph F Xᶜ).image Subtype.val := by rfl

@[simp, grind =] theorem inClassF_iff {H : Hypergraph V} :
    InClassF H ↔ ∃ (F : SimpleGraph V(H)) (X : Set V(H)),
      InClassS F X ∧ H = (closedNeighborHypergraph F Xᶜ).image Subtype.val := by rfl

/-- For every `(F, X) ∈ 𝒮`, the predominated closed-neighborhood hypergraph `𝒩(F, Xᶜ)` belongs to
`ℱ`. -/
theorem InClassS.inClassF_closedNeighborHypergraph {F : SimpleGraph V} {X : Set V}
    (h : InClassS F X) : InClassF (closedNeighborHypergraph F Xᶜ) := by
  rw [inClassF_iff]
  let V' := V(closedNeighborHypergraph F Xᶜ)
  have hMemV' : ∀ z : V, z ∈ V' := fun z ↦ by simp [V']
  let eqv : V ≃ V' :=
    { toFun := fun v ↦ ⟨v, hMemV' v⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e : F ≃g F.comap Subtype.val :=
    { toEquiv := eqv
      map_rel_iff' := Iff.rfl }
  refine ⟨F.comap Subtype.val, e '' X, (inClassS_iso_iff e X).mpr h, ?_⟩
  ext s
  · simp [Hypergraph.image_vertexSet]
  · simp only [mem_closedNeighborHypergraph_edgeSet_iff, mem_edgeSet_image, Set.mem_compl_iff,
      not_not]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(F.comap Subtype.val).closedNeighborSet (e v),
        ⟨e v, Set.mem_image_of_mem e hv, rfl⟩, ?_⟩
      ext w; simp only [Set.mem_image, SimpleGraph.mem_closedNeighborSet, comap_adj]
      constructor
      · rintro ⟨⟨u, _⟩, hEq | hadj, rfl⟩
        · exact Or.inl (congrArg Subtype.val hEq)
        · exact Or.inr hadj
      · rintro (rfl | hadj)
        · exact ⟨⟨w, hMemV' w⟩, Or.inl rfl, rfl⟩
        · exact ⟨⟨w, hMemV' w⟩, Or.inr hadj, rfl⟩
    · rintro ⟨_, ⟨⟨v, _⟩, ⟨u, hu, hEq⟩, rfl⟩, rfl⟩
      have huv : u = v := congrArg Subtype.val hEq
      subst huv
      refine ⟨u, hu, ?_⟩
      ext w; simp only [Set.mem_image, SimpleGraph.mem_closedNeighborSet, comap_adj]
      constructor
      · rintro (rfl | hadj)
        · exact ⟨⟨w, hMemV' w⟩, Or.inl rfl, rfl⟩
        · exact ⟨⟨w, hMemV' w⟩, Or.inr hadj, rfl⟩
      · rintro ⟨⟨z, _⟩, hEq' | hadj, rfl⟩
        · exact Or.inl (congrArg Subtype.val hEq')
        · exact Or.inr hadj

end SubdividedTrees

end Papers.arxiv_2503_11907
