module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.Defs
public import Papers.arxiv_2504_21329.OLAHardness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Reeb Graph Crossing Number (RGCN) Problem & Reduction Gadget (Section 4.2)

This module defines the **Generic Reeb Graph Crossing Number (`RGCN`)** decision problem
(`thm:NP-hardness`, `main.tex:548-552`) and constructs the polynomial-time many-one reduction
`olaToRGCN : OLAInstance → RGCNInstance` from Optimal Linear Arrangement (`OLA`).

## Design of the Generic Brick-Wall Reduction Gadget

For a nontrivial `OLA` instance `(G, k)` with `n = |V(G)| ≥ 2` and `1 ≤ k < n^3`, we set
`W = n^4 + 1`, `C = 2W + n`, `R = 2W n^3 + n^4 + 1`, and `k' = 2Wk + n^4`. Every vertex `u < n`
of `G` is expanded into a vertical bundle of `C` columns: `W` left pure columns (`0 .. W - 1`),
`n` middle dedicated port columns (`W .. W + n - 1`), and `W` right pure columns
(`W + n .. 2W + n - 1`). Each bundle is locked in rigid column order by `R` shared bottom brick-wall
layers and `R` shared top brick-wall layers in which every vertex has degree `3` (`downDeg ≤ 2`,
`upDeg ≤ 2`), terminated by degree-`1` bottom and top leaves. Across the middle port band, each
undirected edge `{a, b}` (`a < b`) of `G` receives a dedicated height pair `(y_e, y_e + 1)`
connecting `port(a, b)` on column `(a, W + b)` to `port(b, a)` on column `(b, W + a)`.

Every vertex ID equals its integer height (`heights := verts.map Nat.cast`), making height
injectivity immediate while ensuring every vertex of the constructed graph is strictly generic
(`deg ∈ {1, 3}`, `downDeg ≤ 2`, `upDeg ≤ 2`).

## Main definitions

* `RGCNInstance`, `encRGCN`, `RGCN`: decision problem for `thm:NP-hardness` (`main.tex:548-552`).
* `rgcnYesInstance`, `rgcnNoInstance`: trivial generic boundary instances.
* `rgcnW`, `rgcnC`, `rgcnR`, `rgcnVertices`, `rgcnEdges`, `olaToRGCN`: the reduction gadget.

## Main results

* `exists_nondegenerate_rgcn_yes`: non-degenerate generic witness (with a degree-`3` vertex).
* `rgcnVertices_pairwise_lt`, `rgcnVertices_nodup`: strictly increasing vertex IDs.
* `rgcnMain_toHeight`: every vertex `v` of the gadget satisfies `toHeight v = (v.val : ℝ)`.
-/

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace Papers.arxiv_2504_21329

public section

/-! ### The RGCN Decision Problem (`thm:NP-hardness`, `main.tex:548-552`) -/

/-- An instance of the **Generic Reeb Graph Crossing Number (`RGCN`)** decision problem
(`thm:NP-hardness`, `main.tex:548-552`): a finite simple graph `graph`, integer vertex heights
`heights` indexed by `graph.distinctVertices`, and a crossing-number threshold `bound`. -/
@[ext]
structure RGCNInstance where
  /-- The underlying finite simple graph encoded as a `Cslib.Complexity.Graph`. -/
  graph : Cslib.Complexity.Graph
  /-- Integer height values aligned with `graph.distinctVertices`. -/
  heights : List ℤ
  /-- Strict upper bound `k` on the crossing number (`crossingNumber < k`). -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Canonical binary encoding of `RGCNInstance` via `encPair`, `encGraph`, `encList encIntBin`,
and `encNat`. -/
def encRGCN : RGCNInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encPair encGraph (encList encIntBin)) encNat ((x.graph, x.heights), x.bound),
    fun x y h ↦ by
      have hp := (encPair (encPair encGraph (encList encIntBin)) encNat).injective h
      cases x; cases y
      simp only [Prod.mk.injEq] at hp
      rw [hp.1.1, hp.1.2, hp.2]⟩

/-- Evaluation equation for `encRGCN`. -/
theorem encRGCN_apply (x : RGCNInstance) :
    encRGCN x = encPair (encPair encGraph (encList encIntBin)) encNat
      ((x.graph, x.heights), x.bound) := by
  rfl

/-- The real-valued height function decoded from `x.heights` on `{w // w ∈ x.graph.vertices}`. -/
def RGCNInstance.toHeight (x : RGCNInstance) (v : {w // w ∈ x.graph.vertices}) : ℝ :=
  ((x.heights.getD (x.graph.vertexEquiv.symm v).val 0 : ℤ) : ℝ)

/-- The **Generic Reeb Graph Crossing Number (`RGCN`)** decision language
(`thm:NP-hardness`, `main.tex:548-552`): instances encoding a generic Reeb graph `(G, h)` whose
crossing number is strictly less than `x.bound`. -/
def RGCN : Set RGCNInstance :=
  { x | ∃ (hvalid : ∀ ⦃u v⦄, x.graph.induced.Adj u v → x.toHeight u ≠ x.toHeight v),
      let R : ReebGraph {w // w ∈ x.graph.vertices} := ⟨x.graph.induced, x.toHeight, hvalid⟩
      R.IsGeneric ∧ R.crossingNumber < (x.bound : ℕ∞) }

/-- Membership characterization for `RGCN`. -/
theorem mem_RGCN_iff {x : RGCNInstance} :
    x ∈ RGCN ↔
      ∃ (hvalid : ∀ ⦃u v⦄, x.graph.induced.Adj u v → x.toHeight u ≠ x.toHeight v),
        let R : ReebGraph {w // w ∈ x.graph.vertices} := ⟨x.graph.induced, x.toHeight, hvalid⟩
        R.IsGeneric ∧ R.crossingNumber < (x.bound : ℕ∞) :=
  Iff.rfl

/-- Trivial YES instance of `RGCN`: a single generic edge `(0, 1)` with heights `[0, 1]` and
bound `1`. -/
@[expose] def rgcnYesInstance : RGCNInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, [0, 1], 1⟩

/-- Trivial NO instance of `RGCN`: a single generic edge `(0, 1)` with heights `[0, 1]` and
bound `0`. -/
@[expose] def rgcnNoInstance : RGCNInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, [0, 1], 0⟩

/-- `rgcnNoInstance ∉ RGCN`, since no `ℕ∞` crossing number is strictly less than `0`. -/
theorem rgcnNoInstance_not_mem : rgcnNoInstance ∉ RGCN := by
  rw [mem_RGCN_iff]
  rintro ⟨_, _, hlt⟩
  exact not_lt_zero hlt

/-- Helper: when `G.vertices` is `Nodup`, `G.distinctVertices = G.vertices`. -/
theorem graph_distinctVertices_eq_of_nodup {G : Cslib.Complexity.Graph}
    (hnodup : G.vertices.Nodup) : G.distinctVertices = G.vertices := by
  unfold Graph.distinctVertices selectDistinct
  have hfilt : (G.vertices.zipIdx.filter fun e ↦
      (List.replicate G.vertices.length true).getD e.2 false &&
        decide (G.vertices.idxOf e.1 = e.2)) = G.vertices.zipIdx := by
    rw [List.filter_eq_self]
    intro ⟨u, j⟩ hmem
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hj : j < G.vertices.length := by
      rcases List.getElem?_eq_some_iff.mp hmem with ⟨hj, _⟩; exact hj
    have hget : G.vertices[j] = u := by
      rcases List.getElem?_eq_some_iff.mp hmem with ⟨_, h⟩; exact h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt hj]; rfl
    · rw [← hget]; exact hnodup.idxOf_getElem j hj
  rw [hfilt]
  exact List.ext_getElem (by simp) (fun j hj _ ↦ by simp)

/-- Helper: indexing `(l.map Nat.cast).getD j 0` for `j < l.length` returns `(l[j] : ℤ)`. -/
private theorem list_getD_map_natCast (l : List ℕ) (j : ℕ) (hj : j < l.length) :
    (l.map fun w ↦ (w : ℤ)).getD j 0 = (l[j] : ℤ) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (by simpa using hj)

/-- Helper: when `x.graph.vertices` is `Nodup` and `x.heights = x.graph.vertices.map Nat.cast`,
`x.toHeight v = (v.val : ℝ)` for every vertex `v`. -/
theorem toHeight_eq_natCast_of_nodup {G : Cslib.Complexity.Graph} {b : ℕ}
    (hnodup : G.vertices.Nodup) (v : {w // w ∈ G.vertices}) :
    (RGCNInstance.mk G (G.vertices.map fun w ↦ (w : ℤ)) b).toHeight v = (v.val : ℝ) := by
  unfold RGCNInstance.toHeight
  have hdv : G.distinctVertices = G.vertices := graph_distinctVertices_eq_of_nodup hnodup
  set i := G.vertexEquiv.symm v
  have hveq : (G.vertexEquiv i).val = v.val :=
    congrArg Subtype.val (G.vertexEquiv.apply_symm_apply v)
  have hget : G.distinctVertices[i.val] = v.val := by
    simpa [Graph.vertexEquiv] using hveq
  have hi_lt : i.val < G.vertices.length := by rw [← hdv]; exact i.isLt
  have hmap : (G.vertices.map fun w ↦ (w : ℤ)).getD i.val 0 = (G.vertices[i.val] : ℤ) :=
    list_getD_map_natCast G.vertices i.val hi_lt
  rw [hmap]
  have hval : G.vertices[i.val] = v.val := by
    rw [← hget]
    exact List.getElem_of_eq hdv.symm hi_lt
  rw [hval]
  norm_cast

/-- `rgcnYesInstance ∈ RGCN`. -/
theorem rgcnYesInstance_mem : rgcnYesInstance ∈ RGCN := by
  classical
  rw [mem_RGCN_iff]
  have hnodup : rgcnYesInstance.graph.vertices.Nodup := by decide
  have hht : ∀ v : {w // w ∈ rgcnYesInstance.graph.vertices},
      rgcnYesInstance.toHeight v = (v.val : ℝ) := fun v ↦
    toHeight_eq_natCast_of_nodup (G := rgcnYesInstance.graph) (b := 1) hnodup v
  have hvalid : ∀ ⦃u v⦄, rgcnYesInstance.graph.induced.Adj u v →
      rgcnYesInstance.toHeight u ≠ rgcnYesInstance.toHeight v := by
    intro u v hadj heq
    rw [hht u, hht v] at heq
    have hval : u.val = v.val := by exact_mod_cast heq
    exact hadj.ne (Subtype.ext hval)
  refine ⟨hvalid, ?_, ?_⟩
  · let R : ReebGraph {w // w ∈ rgcnYesInstance.graph.vertices} :=
      ⟨rgcnYesInstance.graph.induced, rgcnYesInstance.toHeight, hvalid⟩
    have hinj : Function.Injective R.height := fun u v h ↦ by
      change rgcnYesInstance.toHeight u = rgcnYesInstance.toHeight v at h
      rw [hht u, hht v] at h
      exact Subtype.ext (by exact_mod_cast h)
    have hdeg : ∀ v, R.downDeg v ≤ 1 ∧ R.upDeg v ≤ 1 ∧ R.deg v = 1 := by
      intro v
      have hv : v.val = 0 ∨ v.val = 1 := by
        have := v.2; simp only [rgcnYesInstance, List.mem_cons, List.not_mem_nil, or_false] at this
        exact this
      have h0 : (0 : ℕ) ∈ rgcnYesInstance.graph.vertices := by simp [rgcnYesInstance]
      have h1 : (1 : ℕ) ∈ rgcnYesInstance.graph.vertices := by simp [rgcnYesInstance]
      let v0 : {w // w ∈ rgcnYesInstance.graph.vertices} := ⟨0, h0⟩
      let v1 : {w // w ∈ rgcnYesInstance.graph.vertices} := ⟨1, h1⟩
      have hadj01 : R.graph.Adj v0 v1 := by
        change rgcnYesInstance.graph.induced.Adj v0 v1
        simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, rgcnYesInstance, v0, v1]
        exact ⟨by omega, Or.inl (List.mem_singleton.mpr rfl)⟩
      rcases hv with hv0 | hv1
      · have heqv : v = v0 := Subtype.ext hv0
        subst heqv
        have hdn : R.downNeighbors v0 = ∅ := by
          ext w; simp only [ReebGraph.mem_downNeighbors_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hlt⟩
          change rgcnYesInstance.toHeight w < rgcnYesInstance.toHeight v0 at hlt
          rw [hht w, hht v0] at hlt
          have : (0 : ℝ) ≤ (w.val : ℝ) := Nat.cast_nonneg _
          dsimp [v0] at hlt; rw [Nat.cast_zero] at hlt; linarith
        have hup : R.upNeighbors v0 = {v1} := by
          ext w; simp only [ReebGraph.mem_upNeighbors_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hadj, _⟩
            have hw := w.2
            simp only [rgcnYesInstance, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with hw0 | hw1
            · exact absurd (Subtype.ext hw0) hadj.ne'
            · exact Subtype.ext hw1
          · rintro rfl
            refine ⟨hadj01, ?_⟩
            change rgcnYesInstance.toHeight v0 < rgcnYesInstance.toHeight v1
            rw [hht v0, hht v1]; dsimp [v0, v1]; norm_num
        have hdd : R.downDeg v0 = 0 := by rw [ReebGraph.downDeg_eq_ncard, hdn, Set.ncard_empty]
        have hud : R.upDeg v0 = 1 := by rw [ReebGraph.upDeg_eq_ncard, hup, Set.ncard_singleton]
        have hdg := R.downDeg_add_upDeg v0
        omega
      · have heqv : v = v1 := Subtype.ext hv1
        subst heqv
        have hup : R.upNeighbors v1 = ∅ := by
          ext w; simp only [ReebGraph.mem_upNeighbors_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hlt⟩
          change rgcnYesInstance.toHeight v1 < rgcnYesInstance.toHeight w at hlt
          rw [hht w, hht v1] at hlt
          have hw := w.2
          simp only [rgcnYesInstance, List.mem_cons, List.not_mem_nil, or_false] at hw
          dsimp [v1] at hlt
          rcases hw with hw | hw <;> rw [hw] at hlt <;> norm_num at hlt
        have hdn : R.downNeighbors v1 = {v0} := by
          ext w; simp only [ReebGraph.mem_downNeighbors_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hadj, _⟩
            have hw := w.2
            simp only [rgcnYesInstance, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with hw0 | hw1
            · exact Subtype.ext hw0
            · exact absurd (Subtype.ext hw1) hadj.ne'
          · rintro rfl
            refine ⟨hadj01.symm, ?_⟩
            change rgcnYesInstance.toHeight v0 < rgcnYesInstance.toHeight v1
            rw [hht v0, hht v1]; dsimp [v0, v1]; norm_num
        have hdd : R.downDeg v1 = 1 := by rw [ReebGraph.downDeg_eq_ncard, hdn, Set.ncard_singleton]
        have hud : R.upDeg v1 = 0 := by rw [ReebGraph.upDeg_eq_ncard, hup, Set.ncard_empty]
        have hdg := R.downDeg_add_upDeg v1
        omega
    change R.IsGeneric
    exact ReebGraph.isGeneric_iff.mpr ⟨hinj, fun v ↦ Or.inl (hdeg v).2.2,
      fun v ↦ ⟨by have := (hdeg v).1; omega, by have := (hdeg v).2.1; omega⟩⟩
  · let R : ReebGraph {w // w ∈ rgcnYesInstance.graph.vertices} :=
      ⟨rgcnYesInstance.graph.induced, rgcnYesInstance.toHeight, hvalid⟩
    have hinj : Function.Injective (fun v : {w // w ∈ rgcnYesInstance.graph.vertices} ↦
        ((0 : ℝ), R.height v)) := fun u v h ↦ by
      have hy := congrArg Prod.snd h
      change rgcnYesInstance.toHeight u = rgcnYesInstance.toHeight v at hy
      rw [hht u, hht v] at hy
      exact Subtype.ext (by exact_mod_cast hy)
    have havoid : ∀ ⦃u v : {w // w ∈ rgcnYesInstance.graph.vertices}⦄, R.graph.Adj u v →
        ∀ w, R.lo u v < R.height w → R.height w < R.hi u v →
        linearInterp 0 (R.height u) 0 (R.height v) (R.height w) ≠ 0 := by
      intro u v _ w hlo hhi _
      have hu := u.2; have hv := v.2; have hw := w.2
      simp only [rgcnYesInstance, List.mem_cons, List.not_mem_nil, or_false] at hu hv hw
      simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, R] at hlo hhi
      change min (rgcnYesInstance.toHeight u) (rgcnYesInstance.toHeight v) <
        rgcnYesInstance.toHeight w at hlo
      change rgcnYesInstance.toHeight w <
        max (rgcnYesInstance.toHeight u) (rgcnYesInstance.toHeight v) at hhi
      rw [hht u, hht v, hht w] at hlo hhi
      have hlo' : min u.val v.val < w.val := by exact_mod_cast hlo
      have hhi' : w.val < max u.val v.val := by exact_mod_cast hhi
      omega
    let D := ReebDrawing.ofStraightLine R (fun _ ↦ 0) hinj havoid
    have hzero : D.crossingCount = 0 := by
      rw [ReebDrawing.crossingCount_eq_encard]
      suffices h : D.crossingSet = ∅ by rw [h, Set.encard_empty]
      ext ⟨p, y⟩
      simp only [ReebDrawing.mem_crossingSet_iff, Set.mem_empty_iff_false, iff_false]
      rw [ReebDrawing.edgeCrossesAt_iff]
      rintro ⟨u₁, v₁, u₂, v₂, h₁, h₂, _, hne, _⟩
      have hu₁ := u₁.2; have hv₁ := v₁.2; have hu₂ := u₂.2; have hv₂ := v₂.2
      simp only [rgcnYesInstance, List.mem_cons, List.not_mem_nil, or_false] at hu₁ hv₁ hu₂ hv₂
      have hne1 : u₁.val ≠ v₁.val := fun heq ↦ h₁.ne (Subtype.ext heq)
      have hne2 : u₂.val ≠ v₂.val := fun heq ↦ h₂.ne (Subtype.ext heq)
      apply hne
      rcases hu₁ with hu₁ | hu₁ <;> rcases hv₁ with hv₁ | hv₁ <;>
        rcases hu₂ with hu₂ | hu₂ <;> rcases hv₂ with hv₂ | hv₂
      all_goals try omega
      all_goals
        rw [Sym2.eq_iff]
        first
        | exact Or.inl ⟨Subtype.ext (by omega), Subtype.ext (by omega)⟩
        | exact Or.inr ⟨Subtype.ext (by omega), Subtype.ext (by omega)⟩
    calc R.crossingNumber ≤ D.crossingCount := ReebGraph.crossingNumber_le R D
      _ = 0 := hzero
      _ < ((1 : ℕ) : ℕ∞) := by norm_num

/-- **Non-degenerate intended-domain witness for `RGCN`**: the 4-vertex generic Y-tree
(`0 — 2`, `1 — 2`, `2 — 3`, heights `[0, 1, 2, 3]`, bound `1`) has a genuine degree-`3` vertex
(`downDeg = 2`, `upDeg = 1`), belongs to `RGCN`, and admits a crossing-free drawing. -/
theorem exists_nondegenerate_rgcn_yes :
    ∃ x : RGCNInstance, x ∈ RGCN ∧ x.graph.vertices.length = 4 ∧
      ∃ (hvalid : ∀ ⦃u v⦄, x.graph.induced.Adj u v → x.toHeight u ≠ x.toHeight v),
        let R : ReebGraph {w // w ∈ x.graph.vertices} := ⟨x.graph.induced, x.toHeight, hvalid⟩
        ∃ v, R.deg v = 3 := by
  classical
  let x : RGCNInstance := ⟨⟨[0, 1, 2, 3], [(0, 2), (1, 2), (2, 3)]⟩, [0, 1, 2, 3], 1⟩
  have hnodup : x.graph.vertices.Nodup := by decide
  have hht : ∀ v : {w // w ∈ x.graph.vertices}, x.toHeight v = (v.val : ℝ) := fun v ↦
    toHeight_eq_natCast_of_nodup (G := x.graph) (b := 1) hnodup v
  have hvalid : ∀ ⦃u v⦄, x.graph.induced.Adj u v → x.toHeight u ≠ x.toHeight v := by
    intro u v hadj heq
    rw [hht u, hht v] at heq
    exact hadj.ne (Subtype.ext (by exact_mod_cast heq))
  let R : ReebGraph {w // w ∈ x.graph.vertices} := ⟨x.graph.induced, x.toHeight, hvalid⟩
  have h0m : (0 : ℕ) ∈ x.graph.vertices := by simp [x]
  have h1m : (1 : ℕ) ∈ x.graph.vertices := by simp [x]
  have h2m : (2 : ℕ) ∈ x.graph.vertices := by simp [x]
  have h3m : (3 : ℕ) ∈ x.graph.vertices := by simp [x]
  let v0 : {w // w ∈ x.graph.vertices} := ⟨0, h0m⟩
  let v1 : {w // w ∈ x.graph.vertices} := ⟨1, h1m⟩
  let v2 : {w // w ∈ x.graph.vertices} := ⟨2, h2m⟩
  let v3 : {w // w ∈ x.graph.vertices} := ⟨3, h3m⟩
  have hadj_iff : ∀ a b : {w // w ∈ x.graph.vertices}, R.graph.Adj a b ↔
      (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨
      (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨
      (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) := by
    intro a b
    change x.graph.induced.Adj a b ↔ _
    simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, x, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨_, (h | h | h) | (h | h | h)⟩ <;> omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        refine ⟨by omega, ?_⟩ <;> simp [h1, h2]
  have hdeg_v2 : R.downDeg v2 = 2 ∧ R.upDeg v2 = 1 ∧ R.deg v2 = 3 := by
    have hdn : R.downNeighbors v2 = {v0, v1} := by
      ext w; simp only [ReebGraph.mem_downNeighbors_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        hadj_iff]
      constructor
      · rintro ⟨h, hlt⟩; dsimp [v2] at h
        rcases h with ⟨_, _⟩ | ⟨_, hw⟩ | ⟨_, _⟩ | ⟨_, hw⟩ | ⟨_, hw⟩ | ⟨_, _⟩
        all_goals try omega
        · exact Or.inl (Subtype.ext hw)
        · exact Or.inr (Subtype.ext hw)
        · exfalso
          change x.toHeight w < x.toHeight v2 at hlt
          rw [hht w, hht v2] at hlt; dsimp [v2] at hlt; rw [hw] at hlt; norm_num at hlt
      · rintro (rfl | rfl)
        · refine ⟨by simp [v0, v2], ?_⟩
          change x.toHeight v0 < x.toHeight v2; rw [hht v0, hht v2]; dsimp [v0, v2]; norm_num
        · refine ⟨by simp [v1, v2], ?_⟩
          change x.toHeight v1 < x.toHeight v2; rw [hht v1, hht v2]; dsimp [v1, v2]; norm_num
    have hup : R.upNeighbors v2 = {v3} := by
      ext w; simp only [ReebGraph.mem_upNeighbors_iff, Set.mem_singleton_iff, hadj_iff]
      constructor
      · rintro ⟨h, hlt⟩; dsimp [v2] at h
        change x.toHeight v2 < x.toHeight w at hlt
        rw [hht w, hht v2] at hlt; dsimp [v2] at hlt
        rcases h with ⟨_, _⟩ | ⟨_, hw⟩ | ⟨_, _⟩ | ⟨_, hw⟩ | ⟨_, hw⟩ | ⟨_, _⟩
        all_goals try omega
        · rw [hw] at hlt; norm_num at hlt
        · rw [hw] at hlt; norm_num at hlt
        · exact Subtype.ext hw
      · rintro rfl
        refine ⟨by simp [v2, v3], ?_⟩
        change x.toHeight v2 < x.toHeight v3; rw [hht v2, hht v3]; dsimp [v2, v3]; norm_num
    have hdd : R.downDeg v2 = 2 := by
      rw [ReebGraph.downDeg_eq_ncard, hdn, Set.ncard_pair (fun h ↦ by
        have := congrArg Subtype.val h; dsimp [v0, v1] at this; omega)]
    have hud : R.upDeg v2 = 1 := by rw [ReebGraph.upDeg_eq_ncard, hup, Set.ncard_singleton]
    have hdg := R.downDeg_add_upDeg v2
    exact ⟨hdd, hud, by omega⟩
  have hgen : R.IsGeneric := by
    rw [ReebGraph.isGeneric_iff]
    refine ⟨fun a b h ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · change x.toHeight a = x.toHeight b at h; rw [hht a, hht b] at h
      exact Subtype.ext (by exact_mod_cast h)
    · have hv := v.2
      simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv | hv
      · left
        have hdn : R.downNeighbors v = ∅ := by
          ext w; simp only [ReebGraph.mem_downNeighbors_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hlt⟩; change x.toHeight w < x.toHeight v at hlt
          rw [hht w, hht v, hv, Nat.cast_zero] at hlt; linarith [Nat.cast_nonneg (α := ℝ) w.val]
        have hup : R.upNeighbors v = {v2} := by
          ext w; simp only [ReebGraph.mem_upNeighbors_iff, Set.mem_singleton_iff, hadj_iff]
          constructor
          · rintro ⟨h, _⟩; rw [hv] at h
            rcases h with ⟨_, hw⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
            exact Subtype.ext hw
          · rintro rfl; refine ⟨by simp [hv, v2], ?_⟩
            change x.toHeight v < x.toHeight v2; rw [hht v, hht v2, hv]; dsimp [v2]; norm_num
        have hdg := R.downDeg_add_upDeg v
        rw [ReebGraph.downDeg_eq_ncard, hdn, Set.ncard_empty,
          ReebGraph.upDeg_eq_ncard, hup, Set.ncard_singleton] at hdg
        omega
      · left
        have hdn : R.downNeighbors v = ∅ := by
          ext w; simp only [ReebGraph.mem_downNeighbors_iff, Set.mem_empty_iff_false, iff_false,
            hadj_iff]
          rintro ⟨h, hlt⟩; rw [hv] at h
          change x.toHeight w < x.toHeight v at hlt; rw [hht w, hht v, hv] at hlt
          rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hw⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
          rw [hw] at hlt; norm_num at hlt
        have hup : R.upNeighbors v = {v2} := by
          ext w; simp only [ReebGraph.mem_upNeighbors_iff, Set.mem_singleton_iff, hadj_iff]
          constructor
          · rintro ⟨h, _⟩; rw [hv] at h
            rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hw⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
            exact Subtype.ext hw
          · rintro rfl; refine ⟨by simp [hv, v2], ?_⟩
            change x.toHeight v < x.toHeight v2; rw [hht v, hht v2, hv]; dsimp [v2]; norm_num
        have hdg := R.downDeg_add_upDeg v
        rw [ReebGraph.downDeg_eq_ncard, hdn, Set.ncard_empty,
          ReebGraph.upDeg_eq_ncard, hup, Set.ncard_singleton] at hdg
        omega
      · right; rw [show v = v2 from Subtype.ext hv]; exact hdeg_v2.2.2
      · left
        have hup : R.upNeighbors v = ∅ := by
          ext w; simp only [ReebGraph.mem_upNeighbors_iff, Set.mem_empty_iff_false, iff_false,
            hadj_iff]
          rintro ⟨h, hlt⟩; rw [hv] at h
          change x.toHeight v < x.toHeight w at hlt; rw [hht w, hht v, hv] at hlt
          rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hw⟩ <;> try omega
          rw [hw] at hlt; norm_num at hlt
        have hdn : R.downNeighbors v = {v2} := by
          ext w; simp only [ReebGraph.mem_downNeighbors_iff, Set.mem_singleton_iff, hadj_iff]
          constructor
          · rintro ⟨h, _⟩; rw [hv] at h
            rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hw⟩ <;> try omega
            exact Subtype.ext hw
          · rintro rfl; refine ⟨by simp [hv, v2], ?_⟩
            change x.toHeight v2 < x.toHeight v; rw [hht v, hht v2, hv]; dsimp [v2]; norm_num
        have hdg := R.downDeg_add_upDeg v
        rw [ReebGraph.downDeg_eq_ncard, hdn, Set.ncard_singleton,
          ReebGraph.upDeg_eq_ncard, hup, Set.ncard_empty] at hdg
        omega
    · have hv := v.2
      simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | hv | hv | hv
      · have hdn : R.downNeighbors v = ∅ := by
          ext w; simp only [ReebGraph.mem_downNeighbors_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hlt⟩; change x.toHeight w < x.toHeight v at hlt
          rw [hht w, hht v, hv, Nat.cast_zero] at hlt; linarith [Nat.cast_nonneg (α := ℝ) w.val]
        have hup : R.upNeighbors v = {v2} := by
          ext w; simp only [ReebGraph.mem_upNeighbors_iff, Set.mem_singleton_iff, hadj_iff]
          constructor
          · rintro ⟨h, _⟩; rw [hv] at h
            rcases h with ⟨_, hw⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
            exact Subtype.ext hw
          · rintro rfl; refine ⟨by simp [hv, v2], ?_⟩
            change x.toHeight v < x.toHeight v2; rw [hht v, hht v2, hv]; dsimp [v2]; norm_num
        rw [ReebGraph.downDeg_eq_ncard, hdn, Set.ncard_empty,
          ReebGraph.upDeg_eq_ncard, hup, Set.ncard_singleton]
        omega
      · have hdn : R.downNeighbors v = ∅ := by
          ext w; simp only [ReebGraph.mem_downNeighbors_iff, Set.mem_empty_iff_false, iff_false,
            hadj_iff]
          rintro ⟨h, hlt⟩; rw [hv] at h
          change x.toHeight w < x.toHeight v at hlt; rw [hht w, hht v, hv] at hlt
          rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hw⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
          rw [hw] at hlt; norm_num at hlt
        have hup : R.upNeighbors v = {v2} := by
          ext w; simp only [ReebGraph.mem_upNeighbors_iff, Set.mem_singleton_iff, hadj_iff]
          constructor
          · rintro ⟨h, _⟩; rw [hv] at h
            rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hw⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
            exact Subtype.ext hw
          · rintro rfl; refine ⟨by simp [hv, v2], ?_⟩
            change x.toHeight v < x.toHeight v2; rw [hht v, hht v2, hv]; dsimp [v2]; norm_num
        rw [ReebGraph.downDeg_eq_ncard, hdn, Set.ncard_empty,
          ReebGraph.upDeg_eq_ncard, hup, Set.ncard_singleton]
        omega
      · rw [show v = v2 from Subtype.ext hv]; omega
      · have hup : R.upNeighbors v = ∅ := by
          ext w; simp only [ReebGraph.mem_upNeighbors_iff, Set.mem_empty_iff_false, iff_false,
            hadj_iff]
          rintro ⟨h, hlt⟩; rw [hv] at h
          change x.toHeight v < x.toHeight w at hlt; rw [hht w, hht v, hv] at hlt
          rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hw⟩ <;> try omega
          rw [hw] at hlt; norm_num at hlt
        have hdn : R.downNeighbors v = {v2} := by
          ext w; simp only [ReebGraph.mem_downNeighbors_iff, Set.mem_singleton_iff, hadj_iff]
          constructor
          · rintro ⟨h, _⟩; rw [hv] at h
            rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hw⟩ <;> try omega
            exact Subtype.ext hw
          · rintro rfl; refine ⟨by simp [hv, v2], ?_⟩
            change x.toHeight v2 < x.toHeight v; rw [hht v, hht v2, hv]; dsimp [v2]; norm_num
        rw [ReebGraph.downDeg_eq_ncard, hdn, Set.ncard_singleton,
          ReebGraph.upDeg_eq_ncard, hup, Set.ncard_empty]
        omega
  -- Draw `0` at `x = -1`, `1` at `x = 1`, `2` at `x = 0`, `3` at `x = 0`: zero crossings!
  let xPos : {w // w ∈ x.graph.vertices} → ℝ := fun v ↦
    if v.val = 0 then -1 else if v.val = 1 then 1 else 0
  have hinj : Function.Injective (fun v ↦ (xPos v, R.height v)) := fun a b h ↦ by
    have hy := congrArg Prod.snd h
    change x.toHeight a = x.toHeight b at hy; rw [hht a, hht b] at hy
    exact Subtype.ext (by exact_mod_cast hy)
  have havoid : ∀ ⦃u v⦄, R.graph.Adj u v → ∀ w, R.lo u v < R.height w → R.height w < R.hi u v →
      linearInterp (xPos u) (R.height u) (xPos v) (R.height v) (R.height w) ≠ xPos w := by
    intro u v hadj w hlo hhi
    rw [hadj_iff] at hadj
    have hw := w.2; simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, R] at hlo hhi
    change min (x.toHeight u) (x.toHeight v) < x.toHeight w at hlo
    change x.toHeight w < max (x.toHeight u) (x.toHeight v) at hhi
    rw [hht u, hht v, hht w] at hlo hhi
    change linearInterp (xPos u) (x.toHeight u) (xPos v) (x.toHeight v) (x.toHeight w) ≠ xPos w
    rw [hht u, hht v, hht w]
    have hlo' : min u.val v.val < w.val := by exact_mod_cast hlo
    have hhi' : w.val < max u.val v.val := by exact_mod_cast hhi
    rcases hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      rcases hw with hw | hw | hw | hw <;>
      (try omega) <;>
      (simp [xPos, linearInterp_eq, hu, hv, hw]; norm_num)
  let D := ReebDrawing.ofStraightLine R xPos hinj havoid
  have hzero : D.crossingCount = 0 := by
    rw [ReebDrawing.crossingCount_eq_encard]
    suffices h : D.crossingSet = ∅ by rw [h, Set.encard_empty]
    ext ⟨p, y⟩
    simp only [ReebDrawing.mem_crossingSet_iff, Set.mem_empty_iff_false, iff_false]
    rw [ReebDrawing.edgeCrossesAt_iff]
    rintro ⟨u₁, v₁, u₂, v₂, h₁, h₂, _, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩
    have h1x := ReebDrawing.ofStraightLine_xEdge R xPos hinj havoid h₁ y
    have h2x := ReebDrawing.ofStraightLine_xEdge R xPos hinj havoid h₂ y
    rw [h1x, h2x] at hx
    rw [hadj_iff] at h₁ h₂
    simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, R] at hlo₁ hhi₁ hlo₂ hhi₂ hx
    change min (x.toHeight u₁) (x.toHeight v₁) < y at hlo₁
    change y < max (x.toHeight u₁) (x.toHeight v₁) at hhi₁
    change min (x.toHeight u₂) (x.toHeight v₂) < y at hlo₂
    change y < max (x.toHeight u₂) (x.toHeight v₂) at hhi₂
    change linearInterp (xPos u₁) (x.toHeight u₁) (xPos v₁) (x.toHeight v₁) y =
      linearInterp (xPos u₂) (x.toHeight u₂) (xPos v₂) (x.toHeight v₂) y at hx
    simp only [hht] at hlo₁ hhi₁ hlo₂ hhi₂ hx
    rcases h₁ with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ <;>
      rcases h₂ with ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩
    all_goals try exact hne <|
        Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (by omega), Subtype.ext (by omega)⟩)
    all_goals try exact hne <|
        Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (by omega), Subtype.ext (by omega)⟩)
    all_goals
      simp only [hu₁, hv₁, hu₂, hv₂] at hlo₁ hhi₁ hlo₂ hhi₂
      norm_num at hlo₁ hhi₁ hlo₂ hhi₂
      simp only [xPos, linearInterp_eq, hu₁, hv₁, hu₂, hv₂] at hx
      norm_num at hx
      linarith
  have hlt : R.crossingNumber < ((1 : ℕ) : ℕ∞) := by
    calc R.crossingNumber ≤ D.crossingCount := ReebGraph.crossingNumber_le R D
      _ = 0 := hzero
      _ < ((1 : ℕ) : ℕ∞) := by norm_num
  exact ⟨x, ⟨hvalid, hgen, hlt⟩, rfl, hvalid, v2, hdeg_v2.2.2⟩

/-! ### Brick-Wall Gadget Parameters and Vertex/Edge Constructors -/

/-- Pure-column half-width `W(n) = n^4 + 1` per vertex bundle. -/
@[expose] def rgcnW (n : ℕ) : ℕ := n * n * n * n + 1

/-- Total number of columns `C(n) = 2 * W(n) + n` per vertex bundle. -/
@[expose] def rgcnC (n : ℕ) : ℕ := 2 * rgcnW n + n

/-- Number of shared bottom (and top) wall layers `R(n) = 2 * W(n) * n^3 + n^4 + 1`. -/
@[expose] def rgcnR (n : ℕ) : ℕ := 2 * rgcnW n * (n * n * n) + n * n * n * n + 1

/-- Start ID of the bottom wall band. -/
@[expose] def rgcnBotWallBase (n : ℕ) : ℕ := n * rgcnC n

/-- Start ID of the port band. -/
@[expose] def rgcnPortBase (n : ℕ) : ℕ := n * rgcnC n + 2 * rgcnR n * n * rgcnC n

/-- Start ID of the top wall band. -/
@[expose] def rgcnTopWallBase (n : ℕ) : ℕ := rgcnPortBase n + 2 * n * n

/-- Start ID of the top leaf band. -/
@[expose] def rgcnTopLeafBase (n : ℕ) : ℕ := rgcnTopWallBase n + 2 * rgcnR n * n * rgcnC n

/-- Vertex ID (and height) of bottom leaf `(u, c)`. -/
@[expose] def idBotLeaf (n u c : ℕ) : ℕ := u * rgcnC n + c

/-- Vertex ID (and height) of bottom-wall vertex `(r, s, u, c)` (`s = 0` lower `zL`, `s = 1` upper
`zR`). -/
@[expose] def idBotWall (n r s u c : ℕ) : ℕ :=
  rgcnBotWallBase n + ((r * 2 + s) * n + u) * rgcnC n + c

/-- Lowest vertex ID of column `(u, c)` inside bottom-wall layer `r`. -/
@[expose] def idBotWallBot (n r u c : ℕ) : ℕ :=
  if c = 0 then idBotWall n r 1 u 0 else idBotWall n r 0 u c

/-- Highest vertex ID of column `(u, c)` inside bottom-wall layer `r`. -/
@[expose] def idBotWallTop (n r u c : ℕ) : ℕ :=
  if c + 1 < rgcnC n then idBotWall n r 1 u c else idBotWall n r 0 u c

/-- Vertex ID (and height) of port vertex `port(u, v)` (`u ≠ v`): consecutive heights
`P0 + 2*(a*n + b)` and `P0 + 2*(a*n + b) + 1` for `{a, b}` with `a < b`. -/
@[expose] def idPort (n u v : ℕ) : ℕ :=
  rgcnPortBase n + if u < v then 2 * (u * n + v) else 2 * (v * n + u) + 1

/-- Vertex ID (and height) of top-wall vertex `(r, s, u, c)`. -/
@[expose] def idTopWall (n r s u c : ℕ) : ℕ :=
  rgcnTopWallBase n + ((r * 2 + s) * n + u) * rgcnC n + c

/-- Lowest vertex ID of column `(u, c)` inside top-wall layer `r`. -/
@[expose] def idTopWallBot (n r u c : ℕ) : ℕ :=
  if c = 0 then idTopWall n r 1 u 0 else idTopWall n r 0 u c

/-- Highest vertex ID of column `(u, c)` inside top-wall layer `r`. -/
@[expose] def idTopWallTop (n r u c : ℕ) : ℕ :=
  if c + 1 < rgcnC n then idTopWall n r 1 u c else idTopWall n r 0 u c

/-- Vertex ID (and height) of top leaf `(u, c)`. -/
@[expose] def idTopLeaf (n u c : ℕ) : ℕ := rgcnTopLeafBase n + u * rgcnC n + c

/-- Boolean adjacency test on distinct-vertex indices `u, v < G.distinctVertices.length`. -/
@[expose] def graphAdjIdx (G : Cslib.Complexity.Graph) (u v : ℕ) : Bool :=
  decide (u ≠ v) && G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0)

/-- Boolean test whether `G.induced` contains at least one edge. -/
@[expose] def graphHasEdge (G : Cslib.Complexity.Graph) : Bool :=
  let n := G.distinctVertices.length
  (((List.range n).flatMap fun u ↦
    (List.range n).filter fun v ↦ decide (u < v) && graphAdjIdx G u v).length != 0)

/-- Strictly increasing list of vertex IDs of the brick-wall gadget `H(G)`. -/
@[expose] def rgcnVertices (G : Cslib.Complexity.Graph) : List ℕ :=
  let n := G.distinctVertices.length
  let C := rgcnC n
  let R := rgcnR n
  let wallFilter : ℕ → Bool := fun idx ↦
    let s := (idx / (n * C)) % 2
    let c := idx % C
    (decide (s = 0) && decide (0 < c)) || (decide (s = 1) && decide (c + 1 < C))
  let botLeaves := List.range (n * C)
  let botWall := ((List.range (2 * R * n * C)).filter wallFilter).map (fun idx ↦
    rgcnBotWallBase n + idx)
  let ports := (List.range n).flatMap fun a ↦
    (List.range n).flatMap fun b ↦
      if decide (a < b) && graphAdjIdx G a b then
        [rgcnPortBase n + 2 * (a * n + b), rgcnPortBase n + 2 * (a * n + b) + 1]
      else []
  let topWall := ((List.range (2 * R * n * C)).filter wallFilter).map (fun idx ↦
    rgcnTopWallBase n + idx)
  let topLeaves := (List.range (n * C)).map (fun idx ↦ rgcnTopLeafBase n + idx)
  botLeaves ++ botWall ++ ports ++ topWall ++ topLeaves

/-- Bottom-leaf-to-bottom-wall edges of `H(G)`. -/
@[expose] def rgcnBotLeafEdges (n : ℕ) : List (ℕ × ℕ) :=
  let C := rgcnC n
  (List.range n).flatMap fun u ↦
    (List.range C).map fun c ↦ (idBotLeaf n u c, idBotWallBot n 0 u c)

/-- Intra-layer vertical and rung edges inside the bottom wall of `H(G)`. -/
@[expose] def rgcnBotWallInnerEdges (n : ℕ) : List (ℕ × ℕ) :=
  let C := rgcnC n
  let R := rgcnR n
  (List.range R).flatMap fun r ↦
    (List.range n).flatMap fun u ↦
      (List.range C).flatMap fun c ↦
        (if decide (0 < c) && decide (c + 1 < C) then
          [(idBotWall n r 0 u c, idBotWall n r 1 u c)] else []) ++
        (if decide (c + 1 < C) then
          [(idBotWall n r 0 u (c + 1), idBotWall n r 1 u c)] else [])

/-- Inter-layer vertical edges between consecutive bottom-wall layers of `H(G)`. -/
@[expose] def rgcnBotWallStepEdges (n : ℕ) : List (ℕ × ℕ) :=
  let C := rgcnC n
  let R := rgcnR n
  (List.range (R - 1)).flatMap fun r ↦
    (List.range n).flatMap fun u ↦
      (List.range C).map fun c ↦ (idBotWallTop n r u c, idBotWallBot n (r + 1) u c)

/-- Column edges crossing the middle port band of `H(G)` (either splitting through `port(u, v)`
when `c = W + v` and `u ~ v`, or passing straight through from bottom wall to top wall). -/
@[expose] def rgcnMidColEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let n := G.distinctVertices.length
  let W := rgcnW n
  let C := rgcnC n
  let R := rgcnR n
  (List.range n).flatMap fun u ↦
    (List.range C).flatMap fun c ↦
      if decide (W ≤ c) && decide (c < W + n) && graphAdjIdx G u (c - W) then
        [(idBotWallTop n (R - 1) u c, idPort n u (c - W)),
         (idPort n u (c - W), idTopWallBot n 0 u c)]
      else
        [(idBotWallTop n (R - 1) u c, idTopWallBot n 0 u c)]

/-- Horizontal bridge edges `(port(a, b), port(b, a))` encoding the undirected edges `{a, b}` of
`G`. -/
@[expose] def rgcnBridgeEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let n := G.distinctVertices.length
  (List.range n).flatMap fun a ↦
    (List.range n).flatMap fun b ↦
      if decide (a < b) && graphAdjIdx G a b then [(idPort n a b, idPort n b a)] else []

/-- Intra-layer vertical and rung edges inside the top wall of `H(G)`. -/
@[expose] def rgcnTopWallInnerEdges (n : ℕ) : List (ℕ × ℕ) :=
  let C := rgcnC n
  let R := rgcnR n
  (List.range R).flatMap fun r ↦
    (List.range n).flatMap fun u ↦
      (List.range C).flatMap fun c ↦
        (if decide (0 < c) && decide (c + 1 < C) then
          [(idTopWall n r 0 u c, idTopWall n r 1 u c)] else []) ++
        (if decide (c + 1 < C) then
          [(idTopWall n r 0 u (c + 1), idTopWall n r 1 u c)] else [])

/-- Inter-layer vertical edges between consecutive top-wall layers of `H(G)`. -/
@[expose] def rgcnTopWallStepEdges (n : ℕ) : List (ℕ × ℕ) :=
  let C := rgcnC n
  let R := rgcnR n
  (List.range (R - 1)).flatMap fun r ↦
    (List.range n).flatMap fun u ↦
      (List.range C).map fun c ↦ (idTopWallTop n r u c, idTopWallBot n (r + 1) u c)

/-- Top-wall-to-top-leaf edges of `H(G)`. -/
@[expose] def rgcnTopLeafEdges (n : ℕ) : List (ℕ × ℕ) :=
  let C := rgcnC n
  let R := rgcnR n
  (List.range n).flatMap fun u ↦
    (List.range C).map fun c ↦ (idTopWallTop n (R - 1) u c, idTopLeaf n u c)

/-- Complete edge list of the brick-wall gadget `H(G)`. -/
@[expose] def rgcnEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let n := G.distinctVertices.length
  rgcnBotLeafEdges n ++ rgcnBotWallInnerEdges n ++ rgcnBotWallStepEdges n ++
    rgcnMidColEdges G ++ rgcnBridgeEdges G ++
    rgcnTopWallInnerEdges n ++ rgcnTopWallStepEdges n ++ rgcnTopLeafEdges n

/-- The underlying `Cslib.Complexity.Graph` of the brick-wall gadget `H(G)`. -/
@[expose] def rgcnMainGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  ⟨rgcnVertices G, rgcnEdges G⟩

/-- The main-case `RGCNInstance` for `(G, k)`. -/
@[expose] def rgcnMainInstance (G : Cslib.Complexity.Graph) (k : ℕ) : RGCNInstance :=
  let n := G.distinctVertices.length
  let verts := rgcnVertices G
  ⟨⟨verts, rgcnEdges G⟩, verts.map (fun v ↦ (v : ℤ)), 2 * rgcnW n * k + n * n * n * n + 1⟩

/-- **Polynomial-time many-one reduction `OLA ≤_p RGCN`** (`main.tex:604-639`). -/
@[expose] def olaToRGCN (x : OLAInstance) : RGCNInstance :=
  let G := x.graph
  let n := G.distinctVertices.length
  if n ≤ 1 then rgcnYesInstance
  else if n * n * n ≤ x.bound then rgcnYesInstance
  else if x.bound == 0 then
    if graphHasEdge G then rgcnNoInstance else rgcnYesInstance
  else
    rgcnMainInstance G x.bound

/-! ### Basic Structural Properties of `graphAdjIdx`, `graphHasEdge`, and `rgcnVertices` -/

/-- For `u, v < G.distinctVertices.length`, `graphAdjIdx G u v = true` iff `G.induced` has an edge
between `G.vertexEquiv u` and `G.vertexEquiv v`. -/
theorem graphAdjIdx_eq_true_iff (G : Cslib.Complexity.Graph)
    {u v : ℕ} (hu : u < G.distinctVertices.length) (hv : v < G.distinctVertices.length) :
    graphAdjIdx G u v = true ↔
      G.induced.Adj (G.vertexEquiv ⟨u, hu⟩) (G.vertexEquiv ⟨v, hv⟩) := by
  simp only [graphAdjIdx, Bool.and_eq_true, decide_eq_true_eq]
  have hgu : G.distinctVertices.getD u 0 = (G.vertexEquiv ⟨u, hu⟩).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; rfl
  have hgv : G.distinctVertices.getD v 0 = (G.vertexEquiv ⟨v, hv⟩).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; rfl
  rw [hgu, hgv, Graph.adjBool_eq_true_iff, Graph.induced_adj]
  constructor
  · exact And.right
  · intro hadj
    exact ⟨fun heq ↦ hadj.ne (by subst heq; rfl), hadj⟩

/-- Symmetry of `graphAdjIdx`. -/
theorem graphAdjIdx_symm (G : Cslib.Complexity.Graph)
    {u v : ℕ} (hu : u < G.distinctVertices.length) (hv : v < G.distinctVertices.length) :
    graphAdjIdx G u v = graphAdjIdx G v u := by
  cases h1 : graphAdjIdx G u v <;> cases h2 : graphAdjIdx G v u
  · rfl
  · exfalso
    have hadj := (graphAdjIdx_eq_true_iff G hv hu).mp h2
    have h3 := (graphAdjIdx_eq_true_iff G hu hv).mpr hadj.symm
    rw [h1] at h3; cases h3
  · exfalso
    have hadj := (graphAdjIdx_eq_true_iff G hu hv).mp h1
    have h3 := (graphAdjIdx_eq_true_iff G hv hu).mpr hadj.symm
    rw [h2] at h3; cases h3
  · rfl

/-- `graphHasEdge G = true` iff `G.induced` has at least one edge. -/
theorem graphHasEdge_eq_true_iff (G : Cslib.Complexity.Graph) :
    graphHasEdge G = true ↔ ∃ u v, G.induced.Adj u v := by
  simp only [graphHasEdge, bne_iff_ne, ne_eq, List.length_eq_zero_iff,
    List.eq_nil_iff_forall_not_mem, not_forall, not_not, List.mem_flatMap, List.mem_range,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, u, hu, hv, _, hadj⟩
    exact ⟨G.vertexEquiv ⟨u, hu⟩, G.vertexEquiv ⟨v, hv⟩, (graphAdjIdx_eq_true_iff G hu hv).mp hadj⟩
  · rintro ⟨a, b, hadj⟩
    set i := G.vertexEquiv.symm a
    set j := G.vertexEquiv.symm b
    have hne : i.val ≠ j.val := fun heq ↦ hadj.ne (G.vertexEquiv.symm.injective (Fin.ext heq))
    have hadj_ij : G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) := by
      simpa [i, j] using hadj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j.val, i.val, i.isLt, j.isLt, hlt,
        (graphAdjIdx_eq_true_iff G i.isLt j.isLt).mpr hadj_ij⟩
    · exact ⟨i.val, j.val, j.isLt, i.isLt, hgt,
        (graphAdjIdx_eq_true_iff G j.isLt i.isLt).mpr hadj_ij.symm⟩

/-- Every vertex list `rgcnVertices G` is strictly increasing. -/
theorem rgcnVertices_pairwise_lt (G : Cslib.Complexity.Graph) :
    (rgcnVertices G).Pairwise (· < ·) := by
  unfold rgcnVertices
  set n := G.distinctVertices.length
  set C := rgcnC n
  set R := rgcnR n
  have hbotL : (List.range (n * C)).Pairwise (· < ·) := List.pairwise_lt_range
  have hbotW : (((List.range (2 * R * n * C)).filter fun idx ↦
      let s := (idx / (n * C)) % 2; let c := idx % C
      (decide (s = 0) && decide (0 < c)) || (decide (s = 1) && decide (c + 1 < C))).map
      fun idx ↦ rgcnBotWallBase n + idx).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range.filter _).imp (fun h ↦ by omega)
  have hports : ((List.range n).flatMap fun a ↦ (List.range n).flatMap fun b ↦
      if decide (a < b) && graphAdjIdx G a b then
        [rgcnPortBase n + 2 * (a * n + b), rgcnPortBase n + 2 * (a * n + b) + 1]
      else []).Pairwise (· < ·) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun b _ ↦ ?_, ?_⟩
      · split_ifs
        · simp
        · exact List.Pairwise.nil
      · refine List.pairwise_lt_range.imp fun {b₁ b₂} hlt x hx y hy ↦ ?_
        split_ifs at hx <;> [skip; simp at hx]
        split_ifs at hy <;> [skip; simp at hy]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
    · refine List.pairwise_lt_range.imp fun {a₁ a₂} hlt x hx y hy ↦ ?_
      simp only [List.mem_flatMap, List.mem_range] at hx hy
      rcases hx with ⟨b₁, hb₁, hx⟩
      rcases hy with ⟨b₂, hb₂, hy⟩
      split_ifs at hx <;> [skip; simp at hx]
      split_ifs at hy <;> [skip; simp at hy]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      have hmul : a₁ * n + b₁ < a₂ * n + b₂ := by nlinarith
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have htopW : (((List.range (2 * R * n * C)).filter fun idx ↦
      let s := (idx / (n * C)) % 2; let c := idx % C
      (decide (s = 0) && decide (0 < c)) || (decide (s = 1) && decide (c + 1 < C))).map
      fun idx ↦ rgcnTopWallBase n + idx).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range.filter _).imp (fun h ↦ by omega)
  have htopL : ((List.range (n * C)).map fun idx ↦ rgcnTopLeafBase n + idx).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h ↦ by omega)
  -- Band bounds for the 5 sections.
  have hmem_botL : ∀ x ∈ List.range (n * C), x < rgcnBotWallBase n := fun x hx ↦ by
    rw [List.mem_range] at hx; exact hx
  have hmem_botW : ∀ x ∈ ((List.range (2 * R * n * C)).filter fun idx ↦
      let s := (idx / (n * C)) % 2; let c := idx % C
      (decide (s = 0) && decide (0 < c)) || (decide (s = 1) && decide (c + 1 < C))).map
      fun idx ↦ rgcnBotWallBase n + idx,
      rgcnBotWallBase n ≤ x ∧ x < rgcnPortBase n := by
    intro x hx
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hx
    rcases hx with ⟨idx, ⟨hidx, _⟩, rfl⟩
    simp only [rgcnBotWallBase, rgcnPortBase]; dsimp only [C, R] at hidx; omega
  have hmem_ports : ∀ x ∈ (List.range n).flatMap fun a ↦ (List.range n).flatMap fun b ↦
      if decide (a < b) && graphAdjIdx G a b then
        [rgcnPortBase n + 2 * (a * n + b), rgcnPortBase n + 2 * (a * n + b) + 1]
      else [],
      rgcnPortBase n ≤ x ∧ x < rgcnTopWallBase n := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨a, ha, b, hb, hx⟩
    split_ifs at hx <;> [skip; simp at hx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have hlt : a * n + b < n * n := by nlinarith
    have h2 : 2 * (a * n + b) + 1 < 2 * n * n := by nlinarith
    simp only [rgcnTopWallBase]
    rcases hx with rfl | rfl <;> omega
  have hmem_topW : ∀ x ∈ ((List.range (2 * R * n * C)).filter fun idx ↦
      let s := (idx / (n * C)) % 2; let c := idx % C
      (decide (s = 0) && decide (0 < c)) || (decide (s = 1) && decide (c + 1 < C))).map
      fun idx ↦ rgcnTopWallBase n + idx,
      rgcnTopWallBase n ≤ x ∧ x < rgcnTopLeafBase n := by
    intro x hx
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hx
    rcases hx with ⟨idx, ⟨hidx, _⟩, rfl⟩
    simp only [rgcnTopLeafBase]; dsimp only [C, R] at hidx; omega
  have hmem_topL : ∀ x ∈ (List.range (n * C)).map fun idx ↦ rgcnTopLeafBase n + idx,
      rgcnTopLeafBase n ≤ x := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨idx, _, rfl⟩; omega
  have h12 : (List.range (n * C) ++ (((List.range (2 * R * n * C)).filter fun idx ↦
      let s := (idx / (n * C)) % 2; let c := idx % C
      (decide (s = 0) && decide (0 < c)) || (decide (s = 1) && decide (c + 1 < C))).map
      fun idx ↦ rgcnBotWallBase n + idx)).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨hbotL, hbotW, fun x hx y hy ↦
      lt_of_lt_of_le (hmem_botL x hx) (hmem_botW y hy).1⟩
  have h123 := List.pairwise_append.mpr ⟨h12, hports, fun x hx y hy ↦ by
    rw [List.mem_append] at hx
    have hpy := (hmem_ports y hy).1
    rcases hx with hx | hx
    · have h1 := hmem_botL x hx
      have h2 : rgcnBotWallBase n ≤ rgcnPortBase n := by
        simp only [rgcnBotWallBase, rgcnPortBase]; omega
      omega
    · exact lt_of_lt_of_le (hmem_botW x hx).2 hpy⟩
  have h1234 := List.pairwise_append.mpr ⟨h123, htopW, fun x hx y hy ↦ by
    simp only [List.mem_append] at hx
    have hty := (hmem_topW y hy).1
    rcases hx with (hx | hx) | hx
    · have h1 := hmem_botL x hx
      simp only [rgcnBotWallBase, rgcnPortBase, rgcnTopWallBase] at h1 hty; omega
    · have h1 := (hmem_botW x hx).2
      simp only [rgcnPortBase, rgcnTopWallBase] at h1 hty; omega
    · exact lt_of_lt_of_le (hmem_ports x hx).2 hty⟩
  exact List.pairwise_append.mpr ⟨h1234, htopL, fun x hx y hy ↦ by
    simp only [List.mem_append] at hx
    have hly := hmem_topL y hy
    rcases hx with ((hx | hx) | hx) | hx
    · have h1 := hmem_botL x hx
      simp only [rgcnBotWallBase, rgcnPortBase, rgcnTopWallBase, rgcnTopLeafBase] at h1 hly; omega
    · have h1 := (hmem_botW x hx).2
      simp only [rgcnPortBase, rgcnTopWallBase, rgcnTopLeafBase] at h1 hly; omega
    · have h1 := (hmem_ports x hx).2
      simp only [rgcnTopWallBase, rgcnTopLeafBase] at h1 hly; omega
    · exact lt_of_lt_of_le (hmem_topW x hx).2 hly⟩

/-- `rgcnVertices G` has no duplicate vertex IDs. -/
theorem rgcnVertices_nodup (G : Cslib.Complexity.Graph) : (rgcnVertices G).Nodup :=
  (rgcnVertices_pairwise_lt G).imp fun h ↦ ne_of_lt h

/-- Every vertex `v` of `rgcnMainInstance G k` has height equal to its vertex ID `(v.val : ℝ)`. -/
theorem rgcnMain_toHeight (G : Cslib.Complexity.Graph) (k : ℕ)
    (v : {w // w ∈ (rgcnMainInstance G k).graph.vertices}) :
    (rgcnMainInstance G k).toHeight v = (v.val : ℝ) :=
  toHeight_eq_natCast_of_nodup (rgcnVertices_nodup G) v

/-- Membership of `idBotLeaf n u c` in `rgcnVertices G`. -/
theorem idBotLeaf_mem_rgcnVertices (G : Cslib.Complexity.Graph) {u c : ℕ}
    (hu : u < G.distinctVertices.length) (hc : c < rgcnC G.distinctVertices.length) :
    idBotLeaf G.distinctVertices.length u c ∈ rgcnVertices G := by
  unfold rgcnVertices idBotLeaf
  simp only [List.mem_append, List.mem_range]
  left; left; left; left
  nlinarith

/-- Membership of `idBotWall n r s u c` in `rgcnVertices G`. -/
theorem idBotWall_mem_rgcnVertices (G : Cslib.Complexity.Graph) {r s u c : ℕ}
    (hr : r < rgcnR G.distinctVertices.length) (hs : s < 2)
    (hu : u < G.distinctVertices.length) (hc : c < rgcnC G.distinctVertices.length)
    (hact : (s = 0 ∧ 0 < c) ∨ (s = 1 ∧ c + 1 < rgcnC G.distinctVertices.length)) :
    idBotWall G.distinctVertices.length r s u c ∈ rgcnVertices G := by
  unfold rgcnVertices idBotWall
  set n := G.distinctVertices.length
  set C := rgcnC n
  set R := rgcnR n
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
  left; left; left; right
  refine ⟨((r * 2 + s) * n + u) * C + c, ⟨?_, ?_⟩, by ring⟩
  · have h1 : (r * 2 + s) * n + u < (2 * R) * n := by
      have : r * 2 + s + 1 ≤ 2 * R := by omega
      nlinarith
    have h2 : (((r * 2 + s) * n + u) + 1) * C ≤ 2 * R * n * C := by
      have := Nat.mul_le_mul_right C (show (r * 2 + s) * n + u + 1 ≤ 2 * R * n by omega)
      simpa [Nat.mul_assoc] using this
    nlinarith
  · have hmodC : (((r * 2 + s) * n + u) * C + c) % C = c := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
    have hdivNC : (((r * 2 + s) * n + u) * C + c) / (n * C) = r * 2 + s := by
      have hre : ((r * 2 + s) * n + u) * C + c = (u * C + c) + (n * C) * (r * 2 + s) := by ring
      have hlt : u * C + c < n * C := by nlinarith
      rw [hre, Nat.add_mul_div_left _ _ (by nlinarith), Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hmods : (r * 2 + s) % 2 = s := by omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    change (((((r * 2 + s) * n + u) * C + c) / (n * C)) % 2 = 0 ∧
        0 < (((r * 2 + s) * n + u) * C + c) % C) ∨
      (((((r * 2 + s) * n + u) * C + c) / (n * C)) % 2 = 1 ∧
        (((r * 2 + s) * n + u) * C + c) % C + 1 < C)
    rw [hdivNC, hmods, hmodC]
    exact hact

/-- Membership of `idPort n u v` in `rgcnVertices G` whenever `graphAdjIdx G u v = true`. -/
theorem idPort_mem_rgcnVertices (G : Cslib.Complexity.Graph) {u v : ℕ}
    (hu : u < G.distinctVertices.length) (hv : v < G.distinctVertices.length)
    (hadj : graphAdjIdx G u v = true) :
    idPort G.distinctVertices.length u v ∈ rgcnVertices G := by
  set n := G.distinctVertices.length
  have hne : u ≠ v := by
    simp only [graphAdjIdx, Bool.and_eq_true, decide_eq_true_eq] at hadj; exact hadj.1
  unfold rgcnVertices idPort
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  left; left; right
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨u, hu, v, hv, ?_⟩
    simp only [hlt, hadj, decide_true, Bool.and_self, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false]
    left; rfl
  · have hadj' : graphAdjIdx G v u = true := by rw [graphAdjIdx_symm G hv hu]; exact hadj
    refine ⟨v, hv, u, hu, ?_⟩
    simp only [hgt, not_lt.mpr hgt.le, hadj', decide_true, Bool.and_self, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false]
    right; rfl

/-- Membership of `idTopWall n r s u c` in `rgcnVertices G`. -/
theorem idTopWall_mem_rgcnVertices (G : Cslib.Complexity.Graph) {r s u c : ℕ}
    (hr : r < rgcnR G.distinctVertices.length) (hs : s < 2)
    (hu : u < G.distinctVertices.length) (hc : c < rgcnC G.distinctVertices.length)
    (hact : (s = 0 ∧ 0 < c) ∨ (s = 1 ∧ c + 1 < rgcnC G.distinctVertices.length)) :
    idTopWall G.distinctVertices.length r s u c ∈ rgcnVertices G := by
  unfold rgcnVertices idTopWall
  set n := G.distinctVertices.length
  set C := rgcnC n
  set R := rgcnR n
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
  left; right
  refine ⟨((r * 2 + s) * n + u) * C + c, ⟨?_, ?_⟩, by ring⟩
  · have h1 : (r * 2 + s) * n + u < (2 * R) * n := by
      have : r * 2 + s + 1 ≤ 2 * R := by omega
      nlinarith
    have h2 : (((r * 2 + s) * n + u) + 1) * C ≤ 2 * R * n * C := by
      have := Nat.mul_le_mul_right C (show (r * 2 + s) * n + u + 1 ≤ 2 * R * n by omega)
      simpa [Nat.mul_assoc] using this
    nlinarith
  · have hmodC : (((r * 2 + s) * n + u) * C + c) % C = c := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
    have hdivNC : (((r * 2 + s) * n + u) * C + c) / (n * C) = r * 2 + s := by
      have hre : ((r * 2 + s) * n + u) * C + c = (u * C + c) + (n * C) * (r * 2 + s) := by ring
      have hlt : u * C + c < n * C := by nlinarith
      rw [hre, Nat.add_mul_div_left _ _ (by nlinarith), Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hmods : (r * 2 + s) % 2 = s := by omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    change (((((r * 2 + s) * n + u) * C + c) / (n * C)) % 2 = 0 ∧
        0 < (((r * 2 + s) * n + u) * C + c) % C) ∨
      (((((r * 2 + s) * n + u) * C + c) / (n * C)) % 2 = 1 ∧
        (((r * 2 + s) * n + u) * C + c) % C + 1 < C)
    rw [hdivNC, hmods, hmodC]
    exact hact

/-- Membership of `idTopLeaf n u c` in `rgcnVertices G`. -/
theorem idTopLeaf_mem_rgcnVertices (G : Cslib.Complexity.Graph) {u c : ℕ}
    (hu : u < G.distinctVertices.length) (hc : c < rgcnC G.distinctVertices.length) :
    idTopLeaf G.distinctVertices.length u c ∈ rgcnVertices G := by
  unfold rgcnVertices idTopLeaf
  simp only [List.mem_append, List.mem_map, List.mem_range]
  right
  exact ⟨u * rgcnC G.distinctVertices.length + c, by nlinarith, by ring⟩

/-! ### Public Formula Lemmas for Gadget Parameters and Constructors -/

theorem rgcnW_eq (n : ℕ) : rgcnW n = n * n * n * n + 1 := rfl

theorem rgcnC_eq (n : ℕ) : rgcnC n = 2 * rgcnW n + n := rfl

theorem rgcnR_eq (n : ℕ) : rgcnR n = 2 * rgcnW n * (n * n * n) + n * n * n * n + 1 := rfl

theorem rgcnBotWallBase_eq (n : ℕ) : rgcnBotWallBase n = n * rgcnC n := rfl

theorem rgcnPortBase_eq (n : ℕ) :
    rgcnPortBase n = n * rgcnC n + 2 * rgcnR n * n * rgcnC n := rfl

theorem rgcnTopWallBase_eq (n : ℕ) : rgcnTopWallBase n = rgcnPortBase n + 2 * n * n := rfl

theorem rgcnTopLeafBase_eq (n : ℕ) :
    rgcnTopLeafBase n = rgcnTopWallBase n + 2 * rgcnR n * n * rgcnC n := rfl

theorem idBotLeaf_eq (n u c : ℕ) : idBotLeaf n u c = u * rgcnC n + c := rfl

theorem idBotWall_eq (n r s u c : ℕ) :
    idBotWall n r s u c = rgcnBotWallBase n + ((r * 2 + s) * n + u) * rgcnC n + c := rfl

theorem idBotWallBot_eq (n r u c : ℕ) :
    idBotWallBot n r u c = if c = 0 then idBotWall n r 1 u 0 else idBotWall n r 0 u c := rfl

theorem idBotWallTop_eq (n r u c : ℕ) :
    idBotWallTop n r u c =
      if c + 1 < rgcnC n then idBotWall n r 1 u c else idBotWall n r 0 u c := rfl

theorem idPort_eq (n u v : ℕ) :
    idPort n u v =
      rgcnPortBase n + if u < v then 2 * (u * n + v) else 2 * (v * n + u) + 1 := rfl

theorem idTopWall_eq (n r s u c : ℕ) :
    idTopWall n r s u c = rgcnTopWallBase n + ((r * 2 + s) * n + u) * rgcnC n + c := rfl

theorem idTopWallBot_eq (n r u c : ℕ) :
    idTopWallBot n r u c = if c = 0 then idTopWall n r 1 u 0 else idTopWall n r 0 u c := rfl

theorem idTopWallTop_eq (n r u c : ℕ) :
    idTopWallTop n r u c =
      if c + 1 < rgcnC n then idTopWall n r 1 u c else idTopWall n r 0 u c := rfl

theorem idTopLeaf_eq (n u c : ℕ) :
    idTopLeaf n u c = rgcnTopLeafBase n + u * rgcnC n + c := rfl

theorem graphAdjIdx_eq (G : Cslib.Complexity.Graph) (u v : ℕ) :
    graphAdjIdx G u v =
      (decide (u ≠ v) && G.adjBool (G.distinctVertices.getD u 0)
        (G.distinctVertices.getD v 0)) := rfl

theorem graphAdjIdx_ne_of_eq_true {G : Cslib.Complexity.Graph} {u v : ℕ}
    (h : graphAdjIdx G u v = true) : u ≠ v := by
  simp only [graphAdjIdx, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

theorem graphHasEdge_eq (G : Cslib.Complexity.Graph) :
    graphHasEdge G =
      (((List.range G.distinctVertices.length).flatMap fun u ↦
        (List.range G.distinctVertices.length).filter fun v ↦
          decide (u < v) && graphAdjIdx G u v).length != 0) := rfl

theorem rgcnVertices_eq (G : Cslib.Complexity.Graph) :
    rgcnVertices G =
      let n := G.distinctVertices.length
      let C := rgcnC n
      let R := rgcnR n
      let wallFilter : ℕ → Bool := fun idx ↦
        let s := (idx / (n * C)) % 2
        let c := idx % C
        (decide (s = 0) && decide (0 < c)) || (decide (s = 1) && decide (c + 1 < C))
      List.range (n * C) ++
        (((List.range (2 * R * n * C)).filter wallFilter).map fun idx ↦ rgcnBotWallBase n + idx) ++
        ((List.range n).flatMap fun a ↦ (List.range n).flatMap fun b ↦
          if decide (a < b) && graphAdjIdx G a b then
            [rgcnPortBase n + 2 * (a * n + b), rgcnPortBase n + 2 * (a * n + b) + 1]
          else []) ++
        (((List.range (2 * R * n * C)).filter wallFilter).map fun idx ↦ rgcnTopWallBase n + idx) ++
        ((List.range (n * C)).map fun idx ↦ rgcnTopLeafBase n + idx) := rfl

theorem rgcnBotLeafEdges_eq (n : ℕ) :
    rgcnBotLeafEdges n =
      (List.range n).flatMap fun u ↦
        (List.range (rgcnC n)).map fun c ↦ (idBotLeaf n u c, idBotWallBot n 0 u c) := rfl

theorem rgcnBotWallInnerEdges_eq (n : ℕ) :
    rgcnBotWallInnerEdges n =
      (List.range (rgcnR n)).flatMap fun r ↦
        (List.range n).flatMap fun u ↦
          (List.range (rgcnC n)).flatMap fun c ↦
            (if decide (0 < c) && decide (c + 1 < rgcnC n) then
              [(idBotWall n r 0 u c, idBotWall n r 1 u c)] else []) ++
            (if decide (c + 1 < rgcnC n) then
              [(idBotWall n r 0 u (c + 1), idBotWall n r 1 u c)] else []) := rfl

theorem rgcnBotWallStepEdges_eq (n : ℕ) :
    rgcnBotWallStepEdges n =
      (List.range (rgcnR n - 1)).flatMap fun r ↦
        (List.range n).flatMap fun u ↦
          (List.range (rgcnC n)).map fun c ↦
            (idBotWallTop n r u c, idBotWallBot n (r + 1) u c) := rfl

theorem rgcnMidColEdges_eq (G : Cslib.Complexity.Graph) :
    rgcnMidColEdges G =
      let n := G.distinctVertices.length
      (List.range n).flatMap fun u ↦
        (List.range (rgcnC n)).flatMap fun c ↦
          if decide (rgcnW n ≤ c) && decide (c < rgcnW n + n) &&
              graphAdjIdx G u (c - rgcnW n) then
            [(idBotWallTop n (rgcnR n - 1) u c, idPort n u (c - rgcnW n)),
             (idPort n u (c - rgcnW n), idTopWallBot n 0 u c)]
          else
            [(idBotWallTop n (rgcnR n - 1) u c, idTopWallBot n 0 u c)] := rfl

theorem rgcnBridgeEdges_eq (G : Cslib.Complexity.Graph) :
    rgcnBridgeEdges G =
      let n := G.distinctVertices.length
      (List.range n).flatMap fun a ↦
        (List.range n).flatMap fun b ↦
          if decide (a < b) && graphAdjIdx G a b then [(idPort n a b, idPort n b a)] else [] :=
  rfl

theorem rgcnTopWallInnerEdges_eq (n : ℕ) :
    rgcnTopWallInnerEdges n =
      (List.range (rgcnR n)).flatMap fun r ↦
        (List.range n).flatMap fun u ↦
          (List.range (rgcnC n)).flatMap fun c ↦
            (if decide (0 < c) && decide (c + 1 < rgcnC n) then
              [(idTopWall n r 0 u c, idTopWall n r 1 u c)] else []) ++
            (if decide (c + 1 < rgcnC n) then
              [(idTopWall n r 0 u (c + 1), idTopWall n r 1 u c)] else []) := rfl

theorem rgcnTopWallStepEdges_eq (n : ℕ) :
    rgcnTopWallStepEdges n =
      (List.range (rgcnR n - 1)).flatMap fun r ↦
        (List.range n).flatMap fun u ↦
          (List.range (rgcnC n)).map fun c ↦
            (idTopWallTop n r u c, idTopWallBot n (r + 1) u c) := rfl

theorem rgcnTopLeafEdges_eq (n : ℕ) :
    rgcnTopLeafEdges n =
      (List.range n).flatMap fun u ↦
        (List.range (rgcnC n)).map fun c ↦
          (idTopWallTop n (rgcnR n - 1) u c, idTopLeaf n u c) := rfl

theorem rgcnEdges_eq (G : Cslib.Complexity.Graph) :
    rgcnEdges G =
      let n := G.distinctVertices.length
      rgcnBotLeafEdges n ++ rgcnBotWallInnerEdges n ++ rgcnBotWallStepEdges n ++
        rgcnMidColEdges G ++ rgcnBridgeEdges G ++
        rgcnTopWallInnerEdges n ++ rgcnTopWallStepEdges n ++ rgcnTopLeafEdges n := rfl

theorem rgcnMainInstance_eq (G : Cslib.Complexity.Graph) (k : ℕ) :
    rgcnMainInstance G k =
      let n := G.distinctVertices.length
      let verts := rgcnVertices G
      ⟨⟨verts, rgcnEdges G⟩, verts.map (fun v ↦ (v : ℤ)),
        2 * rgcnW n * k + n * n * n * n + 1⟩ := rfl

theorem olaToRGCN_eq (x : OLAInstance) :
    olaToRGCN x =
      let G := x.graph
      let n := G.distinctVertices.length
      if n ≤ 1 then rgcnYesInstance
      else if n * n * n ≤ x.bound then rgcnYesInstance
      else if x.bound == 0 then
        if graphHasEdge G then rgcnNoInstance else rgcnYesInstance
      else
        rgcnMainInstance G x.bound := rfl

end

end Papers.arxiv_2504_21329
