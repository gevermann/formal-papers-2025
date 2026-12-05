module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Joachim Böckenhauer, Melvin Jahn,
   Dennis Komm, Moritz Stocker, "Forbidden Subgraph Problems with Predictions",
   arXiv:2501.14537, https://arxiv.org/abs/2501.14537. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Papers.arxiv_2501_14537.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Blow-Up Gadgets, Chain Geometry, and Single-Vertex Online Extensions

This module defines the twin-free blow-up gadgets, gadget-combination modes, chain geometry, and
single-vertex online extension primitives used in Sections 4 and 5 (`lem:unadv_cl`, `lem:unadv_tr`,
`rem:properties`, `thm:boundLower`, `thm:boundLowerTight`, `lemma:paths`) of Hans-Joachim
Böckenhauer, Melvin Jahn, Dennis Komm, and Moritz Stocker, *"Forbidden Subgraph Problems with
Predictions"* (`arXiv:2501.14537`).

## Main definitions

* `TwinFreeFor H trueTwinMode`: twin-freedom condition (`¬ ∃ u v, H.IsFalseTwin u v` when
  `trueTwinMode = false`; `¬ ∃ u v, H.IsTrueTwin u v` when `trueTwinMode = true`), reusing
  `SimpleGraph.IsFalseTwin` and `SimpleGraph.IsTrueTwin` from
  `PaperLib.Combinatorics.StructuralDecomposition.Twin`.
* `IsGadgetBlowup H trueTwinMode G S cls`: induced blow-up of `H` on vertex set `S` with class
  assignment `cls : Fin n → Fin k`.
* `CombineMode`: the three gadget-combination modes (`disjoint`, `shareNoEdges`, `shareComplete`).
* `GadgetData`, `ChainGeom`, `HasNoCrossGadgetCopy`: geometric specification of a chain of
  blow-up gadgets and the absence of cross-gadget induced copies of `H`.
* `liftGadgetData`, `extendGraph`, `extendAdvice`: one-vertex online extension operations.

## Main results

* `IsGadgetBlowup.cls_bijective_of_embedding`, `IsGadgetBlowup.hits_unique_class`,
  `IsGadgetBlowup.embedding_of_section`, `IsGadgetBlowup.exists_empty_class`: structural
  properties of induced copies of `H` in twin-free blow-ups.
-/

public section

namespace Papers.arxiv_2501_14537

open SimpleGraph

/-! ### Twin-free blow-up properties -/

section Blowup

/-- Twin-freedom predicate matching the two gadget constructions: when `trueTwinMode = false`,
`H` has no false twins (`lem:unadv_cl`); when `trueTwinMode = true`, `H` has no true twins
(`lem:unadv_tr`). -/
def TwinFreeFor {W : Type*} (H : SimpleGraph W) (trueTwinMode : Bool) : Prop :=
  if trueTwinMode then ∀ u v : W, ¬ H.IsTrueTwin u v
  else ∀ u v : W, ¬ H.IsFalseTwin u v

/-- A vertex subset `S ⊆ Fin n` with class assignment `cls : Fin n → Fin k` forms a blow-up
gadget of `H : SimpleGraph (Fin k)` inside `G` (independent-set blow-up for `false`, clique
blow-up for `true`). -/
def IsGadgetBlowup {k n : ℕ} (H : SimpleGraph (Fin k)) (trueTwinMode : Bool)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (cls : Fin n → Fin k) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S,
    G.Adj u v ↔ u ≠ v ∧ (H.Adj (cls u) (cls v) ∨ (trueTwinMode = true ∧ cls u = cls v))

/-- Characterization of `TwinFreeFor`. -/
theorem twinFreeFor_iff {W : Type*} (H : SimpleGraph W) (trueTwinMode : Bool) :
    TwinFreeFor H trueTwinMode ↔
      if trueTwinMode then ∀ u v : W, ¬ H.IsTrueTwin u v
      else ∀ u v : W, ¬ H.IsFalseTwin u v :=
  Iff.rfl

/-- Characterization of `IsGadgetBlowup`. -/
theorem isGadgetBlowup_iff {k n : ℕ} (H : SimpleGraph (Fin k)) (trueTwinMode : Bool)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (cls : Fin n → Fin k) :
    IsGadgetBlowup H trueTwinMode G S cls ↔
      ∀ u ∈ S, ∀ v ∈ S,
        G.Adj u v ↔ u ≠ v ∧ (H.Adj (cls u) (cls v) ∨ (trueTwinMode = true ∧ cls u = cls v)) :=
  Iff.rfl

/-- In a blow-up of a twin-free graph `H`, every induced copy `f : H ↪g G` inside `S` maps
distinct vertices of `H` to distinct classes. -/
theorem IsGadgetBlowup.cls_injective_of_embedding {k n : ℕ} {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {cls : Fin n → Fin k}
    (htf : TwinFreeFor H trueTwinMode) (hb : IsGadgetBlowup H trueTwinMode G S cls)
    (f : H ↪g G) (hS : ∀ x : Fin k, f x ∈ S) :
    Function.Injective (cls ∘ f) := by
  intro x y hxy
  by_contra hne
  have hfn : f x ≠ f y := f.injective.ne hne
  have hcl : cls (f x) = cls (f y) := hxy
  have hext : ∀ z : Fin k, z ≠ x → z ≠ y → (H.Adj x z ↔ H.Adj y z) := by
    intro z hzx hzy
    have hfxz : f x ≠ f z := f.injective.ne hzx.symm
    have hfyz : f y ≠ f z := f.injective.ne hzy.symm
    rw [← f.map_adj_iff, ← f.map_adj_iff, hb _ (hS x) _ (hS z), hb _ (hS y) _ (hS z)]
    simp [hfxz, hfyz, hcl]
  cases hmode : trueTwinMode with
  | true =>
    have hnot : ∀ u v : Fin k, ¬ H.IsTrueTwin u v := by simpa [TwinFreeFor, hmode] using htf
    have hadj : H.Adj x y := by
      rw [← f.map_adj_iff, hb _ (hS x) _ (hS y)]
      exact ⟨hfn, Or.inr ⟨hmode, hcl⟩⟩
    exact hnot x y ((SimpleGraph.isTrueTwin_iff).mpr ⟨hadj, hext⟩)
  | false =>
    have hnot : ∀ u v : Fin k, ¬ H.IsFalseTwin u v := by simpa [TwinFreeFor, hmode] using htf
    have hnadj : ¬ H.Adj x y := by
      rw [← f.map_adj_iff, hb _ (hS x) _ (hS y)]
      rintro ⟨_, h1 | ⟨h2, _⟩⟩
      · rw [hcl] at h1
        exact H.loopless.irrefl _ h1
      · exact Bool.false_ne_true (hmode.symm.trans h2)
    exact hnot x y ((SimpleGraph.isFalseTwin_iff).mpr ⟨hne, hnadj, hext⟩)

/-- Every induced copy of `H` inside a twin-free blow-up `S` induces a bijection on classes
`Fin k → Fin k`, hence contains exactly one vertex from each equivalence class. -/
theorem IsGadgetBlowup.cls_bijective_of_embedding {k n : ℕ} {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {cls : Fin n → Fin k}
    (htf : TwinFreeFor H trueTwinMode) (hb : IsGadgetBlowup H trueTwinMode G S cls)
    (f : H ↪g G) (hS : ∀ x : Fin k, f x ∈ S) :
    Function.Bijective (cls ∘ f) :=
  (Finite.injective_iff_bijective).mp (hb.cls_injective_of_embedding htf f hS)

/-- Every induced copy of `H` inside a twin-free blow-up `S` hits every class `j : Fin k`. -/
theorem IsGadgetBlowup.exists_cls_eq_of_embedding {k n : ℕ} {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {cls : Fin n → Fin k}
    (htf : TwinFreeFor H trueTwinMode) (hb : IsGadgetBlowup H trueTwinMode G S cls)
    (f : H ↪g G) (hS : ∀ x : Fin k, f x ∈ S) (j : Fin k) :
    ∃ x : Fin k, cls (f x) = j :=
  (hb.cls_bijective_of_embedding htf f hS).2 j

/-- If class `i` has a unique vertex `o` in `S`, then every induced copy of `H` inside `S`
contains `o`. -/
theorem IsGadgetBlowup.hits_unique_class {k n : ℕ} {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {cls : Fin n → Fin k}
    (htf : TwinFreeFor H trueTwinMode) (hb : IsGadgetBlowup H trueTwinMode G S cls)
    {i : Fin k} {o : Fin n} (huniq : ∀ v ∈ S, cls v = i → v = o)
    (f : H ↪g G) (hS : ∀ x : Fin k, f x ∈ S) :
    ∃ x : Fin k, f x = o := by
  obtain ⟨x, hx⟩ := hb.exists_cls_eq_of_embedding htf f hS i
  exact ⟨x, huniq (f x) (hS x) hx⟩

/-- Any section choosing one vertex of `S` from each class `j : Fin k` induces a copy of `H`. -/
def IsGadgetBlowup.embedding_of_section {k n : ℕ} {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {cls : Fin n → Fin k}
    (hb : IsGadgetBlowup H trueTwinMode G S cls) (sec : Fin k → Fin n)
    (hmem : ∀ j : Fin k, sec j ∈ S) (hcls : ∀ j : Fin k, cls (sec j) = j) :
    H ↪g G where
  toFun := sec
  inj' := Function.LeftInverse.injective hcls
  map_rel_iff' := by
    intro a b
    change G.Adj (sec a) (sec b) ↔ H.Adj a b
    rw [hb _ (hmem a) _ (hmem b), hcls a, hcls b]
    constructor
    · rintro ⟨hne, hadj | ⟨_, hab⟩⟩
      · exact hadj
      · exact (hne (congrArg sec hab)).elim
    · intro hadj
      refine ⟨fun h ↦ H.ne_of_adj hadj (by have := congrArg cls h; rwa [hcls a, hcls b] at this),
        Or.inl hadj⟩

@[simp]
theorem IsGadgetBlowup.embedding_of_section_apply {k n : ℕ} {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {cls : Fin n → Fin k}
    (hb : IsGadgetBlowup H trueTwinMode G S cls) (sec : Fin k → Fin n)
    (hmem : ∀ j : Fin k, sec j ∈ S) (hcls : ∀ j : Fin k, cls (sec j) = j) (j : Fin k) :
    hb.embedding_of_section sec hmem hcls j = sec j := by
  rfl

/-- In a blow-up gadget, if `D` is an `H`-hitting set of `G`, then some class `j : Fin k`
has no undeleted vertex in `S`. -/
theorem IsGadgetBlowup.exists_empty_class {k n : ℕ} {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {cls : Fin n → Fin k}
    (hb : IsGadgetBlowup H trueTwinMode G S cls) {D : Finset (Fin n)}
    (hD : IsHittingSet H G D) :
    ∃ j : Fin k, ∀ v ∈ S, cls v = j → v ∈ D := by
  by_contra hall
  push Not at hall
  choose sec hsec_mem hsec_cls hsec_notD using hall
  let emb := hb.embedding_of_section sec hsec_mem hsec_cls
  obtain ⟨j, hj⟩ := (isHittingSet_iff_forall_embedding H G D).mp hD emb
  exact hsec_notD j hj

end Blowup

/-! ### Gadget combination modes and chain geometry -/

section ChainGeometry

/-- The three ways consecutive blow-up gadgets are combined in the paper:
* `disjoint`: vertex-disjoint with no cross-gadget edges (`lem:unadv_cl`, `lem:unadv_tr`,
  `thm:boundLower`).
* `shareNoEdges`: reuse the unique surviving advice-1 vertex, no other cross-gadget edges
  (`thm:boundLowerTight` and `H = P_2`).
* `shareComplete`: reuse the unique surviving advice-1 vertex, complete edges between vertices
  not sharing a gadget (`lemma:paths`). -/
inductive CombineMode
  | disjoint
  | shareNoEdges
  | shareComplete
  deriving DecidableEq

/-- Data recording a single blow-up gadget embedded inside a graph on `Fin n`. -/
structure GadgetData (n k : ℕ) where
  /-- Vertex set of this gadget. -/
  verts : Finset (Fin n)
  /-- Equivalence class `cls v ∈ Fin k` for vertices of this gadget. -/
  cls : Fin n → Fin k
  /-- The `k` originally presented vertices of this gadget (`orig j` has class `j`). -/
  orig : Fin k → Fin n
  /-- Class index whose unique vertex `orig optIdx` hits all `H`-copies inside this gadget. -/
  optIdx : Fin k

/-- Purely geometric invariants of a chain `gs` of blow-up gadgets in `G : SimpleGraph (Fin n)`. -/
structure ChainGeom {k : ℕ} (H : SimpleGraph (Fin k)) (trueTwinMode : Bool)
    (mode : CombineMode) {n : ℕ} (G : SimpleGraph (Fin n))
    (gs : List (GadgetData n k)) : Prop where
  /-- Every vertex of `G` belongs to at least one gadget. -/
  cover : ∀ v : Fin n, ∃ i : Fin gs.length, v ∈ (gs.get i).verts
  /-- Every gadget induces a blow-up of `H`. -/
  blowup : ∀ i : Fin gs.length, IsGadgetBlowup H trueTwinMode G (gs.get i).verts (gs.get i).cls
  /-- Non-consecutive gadgets are vertex-disjoint. -/
  disjoint_far : ∀ i₁ i₂ : Fin gs.length, i₁.1 + 1 < i₂.1 →
    Disjoint (gs.get i₁).verts (gs.get i₂).verts
  /-- In `disjoint` mode, all distinct gadgets are vertex-disjoint. -/
  disjoint_mode : mode = .disjoint → ∀ i₁ i₂ : Fin gs.length, i₁ ≠ i₂ →
    Disjoint (gs.get i₁).verts (gs.get i₂).verts
  /-- Any vertex shared by consecutive gadgets `i₁` and `i₁ + 1` is `orig 0` of gadget `i₁ + 1`
  and has class `0` in both gadgets. -/
  share_adj : ∀ i₁ i₂ : Fin gs.length, i₂.1 = i₁.1 + 1 →
    ∀ v ∈ (gs.get i₁).verts, v ∈ (gs.get i₂).verts →
      (∃ hk : 0 < k, v = (gs.get i₂).orig ⟨0, hk⟩ ∧
        (gs.get i₁).cls v = ⟨0, hk⟩ ∧ (gs.get i₂).cls v = ⟨0, hk⟩)
  /-- Two distinct vertices not belonging to a common gadget are adjacent iff
  `mode = shareComplete`. -/
  cross_edge : ∀ x y : Fin n, x ≠ y →
    (¬ ∃ i : Fin gs.length, x ∈ (gs.get i).verts ∧ y ∈ (gs.get i).verts) →
    (if mode = .shareComplete then G.Adj x y else ¬ G.Adj x y)

/-- Hypothesis asserting that no induced copy of `H` can span multiple gadgets in any valid
`ChainGeom` for `(H, trueTwinMode, mode)`. -/
def HasNoCrossGadgetCopy {k : ℕ} (H : SimpleGraph (Fin k)) (trueTwinMode : Bool)
    (mode : CombineMode) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {gs : List (GadgetData n k)},
    ChainGeom H trueTwinMode mode G gs →
    ∀ f : H ↪g G, ∃ i : Fin gs.length, ∀ x : Fin k, f x ∈ (gs.get i).verts

/-- Characterization of `HasNoCrossGadgetCopy`. -/
theorem hasNoCrossGadgetCopy_iff {k : ℕ} (H : SimpleGraph (Fin k)) (trueTwinMode : Bool)
    (mode : CombineMode) :
    HasNoCrossGadgetCopy H trueTwinMode mode ↔
      ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {gs : List (GadgetData n k)},
        ChainGeom H trueTwinMode mode G gs →
        ∀ f : H ↪g G, ∃ i : Fin gs.length, ∀ x : Fin k, f x ∈ (gs.get i).verts :=
  Iff.rfl

/-- Applying `HasNoCrossGadgetCopy` to an embedding `f : H ↪g G` yields a single gadget containing
its entire image. -/
theorem HasNoCrossGadgetCopy.exists_gadget {k : ℕ} {H : SimpleGraph (Fin k)}
    {trueTwinMode : Bool} {mode : CombineMode}
    (h : HasNoCrossGadgetCopy H trueTwinMode mode)
    {n : ℕ} {G : SimpleGraph (Fin n)} {gs : List (GadgetData n k)}
    (hgeom : ChainGeom H trueTwinMode mode G gs) (f : H ↪g G) :
    ∃ i : Fin gs.length, ∀ x : Fin k, f x ∈ (gs.get i).verts :=
  h hgeom f

end ChainGeometry

/-! ### Single-vertex online extension primitives -/

section OnlineExtension

variable {k : ℕ}

/-- Lift a `GadgetData n k` to `Fin (n + 1)` along `Fin.castSucc`. -/
def liftGadgetData {n : ℕ} (hk : 0 < k) (g : GadgetData n k) : GadgetData (n + 1) k where
  verts := g.verts.map Fin.castSuccEmb
  cls := Fin.lastCases ⟨0, hk⟩ g.cls
  orig := fun j ↦ Fin.castSucc (g.orig j)
  optIdx := g.optIdx

@[simp]
theorem mem_liftGadgetData_verts {n : ℕ} (hk : 0 < k) (g : GadgetData n k) (v : Fin n) :
    Fin.castSucc v ∈ (liftGadgetData hk g).verts ↔ v ∈ g.verts := by
  simp [liftGadgetData]

@[simp]
theorem notMem_liftGadgetData_last {n : ℕ} (hk : 0 < k) (g : GadgetData n k) :
    Fin.last n ∉ (liftGadgetData hk g).verts := by
  simp [liftGadgetData, Fin.castSucc_ne_last]

@[simp]
theorem liftGadgetData_cls_castSucc {n : ℕ} (hk : 0 < k) (g : GadgetData n k) (v : Fin n) :
    (liftGadgetData hk g).cls (Fin.castSucc v) = g.cls v := by
  simp [liftGadgetData]

@[simp]
theorem liftGadgetData_orig {n : ℕ} (hk : 0 < k) (g : GadgetData n k) (j : Fin k) :
    (liftGadgetData hk g).orig j = Fin.castSucc (g.orig j) := by
  rfl

@[simp]
theorem liftGadgetData_optIdx {n : ℕ} (hk : 0 < k) (g : GadgetData n k) :
    (liftGadgetData hk g).optIdx = g.optIdx := by
  rfl

/-- Every vertex of `(liftGadgetData hk g).verts` has the form `Fin.castSucc w` with
`w ∈ g.verts`. -/
theorem exists_of_mem_liftGadgetData_verts {n : ℕ} {hk : 0 < k} {g : GadgetData n k}
    {v : Fin (n + 1)} (hv : v ∈ (liftGadgetData hk g).verts) :
    ∃ w : Fin n, w ∈ g.verts ∧ Fin.castSucc w = v := by
  simpa [liftGadgetData] using hv

/-- Extend `G : SimpleGraph (Fin n)` by adding one fresh vertex `Fin.last n` in class `j` of the
current gadget `cur`. -/
def extendGraph (H : SimpleGraph (Fin k)) (trueTwinMode : Bool) (mode : CombineMode)
    {n : ℕ} (G : SimpleGraph (Fin n)) (cur : Finset (Fin n)) (cls : Fin n → Fin k)
    (j : Fin k) : SimpleGraph (Fin (n + 1)) where
  Adj a b :=
    Fin.lastCases
      (Fin.lastCases False (fun w ↦
        if w ∈ cur then H.Adj j (cls w) ∨ (trueTwinMode = true ∧ j = cls w)
        else mode = .shareComplete) b)
      (fun u ↦ Fin.lastCases
        (if u ∈ cur then H.Adj (cls u) j ∨ (trueTwinMode = true ∧ cls u = j)
         else mode = .shareComplete)
        (fun w ↦ G.Adj u w) b)
      a
  symm := ⟨by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => simp at hab
      | cast w =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab ⊢
        split_ifs at hab ⊢
        · rcases hab with h1 | ⟨h2, h3⟩
          · exact Or.inl h1.symm
          · exact Or.inr ⟨h2, h3.symm⟩
        · exact hab
    | cast u =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab ⊢
        split_ifs at hab ⊢
        · rcases hab with h1 | ⟨h2, h3⟩
          · exact Or.inl h1.symm
          · exact Or.inr ⟨h2, h3.symm⟩
        · exact hab
      | cast w =>
        simp only [Fin.lastCases_castSucc] at hab ⊢
        exact hab.symm⟩
  loopless := ⟨by
    intro a ha
    induction a using Fin.lastCases with
    | last => simp at ha
    | cast u =>
      simp only [Fin.lastCases_castSucc] at ha
      exact G.loopless.irrefl u ha⟩

@[simp]
theorem extendGraph_adj_castSucc {H : SimpleGraph (Fin k)} {trueTwinMode : Bool}
    {mode : CombineMode} {n : ℕ} {G : SimpleGraph (Fin n)} {cur : Finset (Fin n)}
    {cls : Fin n → Fin k} {j : Fin k} (u w : Fin n) :
    (extendGraph H trueTwinMode mode G cur cls j).Adj (Fin.castSucc u) (Fin.castSucc w) ↔
      G.Adj u w := by
  simp [extendGraph]

@[simp]
theorem extendGraph_adj_last_castSucc {H : SimpleGraph (Fin k)} {trueTwinMode : Bool}
    {mode : CombineMode} {n : ℕ} {G : SimpleGraph (Fin n)} {cur : Finset (Fin n)}
    {cls : Fin n → Fin k} {j : Fin k} (w : Fin n) :
    (extendGraph H trueTwinMode mode G cur cls j).Adj (Fin.last n) (Fin.castSucc w) ↔
      if w ∈ cur then H.Adj j (cls w) ∨ (trueTwinMode = true ∧ j = cls w)
      else mode = .shareComplete := by
  simp [extendGraph]

@[simp]
theorem extendGraph_adj_castSucc_last {H : SimpleGraph (Fin k)} {trueTwinMode : Bool}
    {mode : CombineMode} {n : ℕ} {G : SimpleGraph (Fin n)} {cur : Finset (Fin n)}
    {cls : Fin n → Fin k} {j : Fin k} (u : Fin n) :
    (extendGraph H trueTwinMode mode G cur cls j).Adj (Fin.castSucc u) (Fin.last n) ↔
      if u ∈ cur then H.Adj (cls u) j ∨ (trueTwinMode = true ∧ cls u = j)
      else mode = .shareComplete := by
  simp [extendGraph]

theorem prefixGraph_extendGraph (H : SimpleGraph (Fin k)) (trueTwinMode : Bool)
    (mode : CombineMode) {n : ℕ} (G : SimpleGraph (Fin n)) (cur : Finset (Fin n))
    (cls : Fin n → Fin k) (j : Fin k) :
    prefixGraph (extendGraph H trueTwinMode mode G cur cls j) (Nat.le_succ n) = G := by
  ext u w
  rw [prefixGraph_adj]
  exact extendGraph_adj_castSucc u w

/-- Extend advice `u : Fin n → Bool` with `decide (j.1 = 0)` on the newly added vertex. -/
def extendAdvice {n : ℕ} (u : Fin n → Bool) (j : Fin k) : Fin (n + 1) → Bool :=
  Fin.lastCases (decide (j.1 = 0)) u

@[simp]
theorem extendAdvice_last {n : ℕ} (u : Fin n → Bool) (j : Fin k) :
    extendAdvice u j (Fin.last n) = decide (j.1 = 0) := by
  simp [extendAdvice]

@[simp]
theorem extendAdvice_castSucc {n : ℕ} (u : Fin n → Bool) (j : Fin k) (v : Fin n) :
    extendAdvice u j (Fin.castSucc v) = u v := by
  simp [extendAdvice]

theorem extendAdvice_comp_castLE {n : ℕ} (u : Fin n → Bool) (j : Fin k) :
    extendAdvice u j ∘ Fin.castLE (Nat.le_succ n) = u := by
  ext v
  change extendAdvice u j (Fin.castSucc v) = u v
  exact extendAdvice_castSucc u j v

/-- Monotonicity of `alg` across a single `extendGraph` step. -/
theorem alg_mono_extend {H : SimpleGraph (Fin k)} {trueTwinMode : Bool}
    {mode : CombineMode} (alg : OnlinePredictionAlg H) {n : ℕ}
    {G : SimpleGraph (Fin n)} {cur : Finset (Fin n)} {cls : Fin n → Fin k}
    {u : Fin n → Bool} {j : Fin k} {v : Fin n} (hv : v ∈ alg.run G u) :
    Fin.castSucc v ∈ alg.run (extendGraph H trueTwinMode mode G cur cls j) (extendAdvice u j) := by
  have h := alg.mono (Nat.le_succ n) (extendGraph H trueTwinMode mode G cur cls j)
    (extendAdvice u j) v
  rw [prefixGraph_extendGraph, extendAdvice_comp_castLE] at h
  exact h hv

end OnlineExtension

end Papers.arxiv_2501_14537
