module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Mukherjee, Suvra Kanti
   Chakraborty, Arpita Das, "Spectra of T-vertex and T-edge neighbourhood corona of Two Graphs",
   arXiv:2509.12342, https://arxiv.org/abs/2509.12342. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.TotalColoring
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.Ring

/-!
# Total-Graph Degrees and T-Vertex Neighbourhood Corona

This module formalizes total-graph and line-graph degree identities together with the *T-vertex
neighbourhood corona* `tVertexNbrCorona G₁ G₂` ($G_1 \boxdot_T G_2$) from Mukherjee,
Chakraborty, and Das (`arXiv:2509.12342v1`).

## Main declarations

- **Total and line-graph degrees**: `instDecidableRelLineGraphAdj`,
  `instDecidableRelTotalGraphAdj` (scoped), `incidence_pair_ncard`,
  `reachable_totalGraph_of_connected`, `degree_totalGraph_inl`, `degree_totalGraph_inr`,
  `lineGraph_degree_add_two`, `degree_totalGraph_inr_of_regular`.
- **T-vertex neighbourhood corona**: `tVertexNbrCorona`, `tVertexNbrCorona_def`,
  `tVertexNbrCorona_adj_*`, `instDecidableRelTVertexNbrCoronaAdj`, `card_tVertexNbrCorona`,
  `tVertexNbrCoronaTotalEmb`, `tVertexNbrCoronaFiberEmb`, `isoTVertexNbrCorona`,
  `connected_tVertexNbrCorona`, `degree_tVertexNbrCorona_inl_inl`,
  `degree_tVertexNbrCorona_inl_inl_of_regular`, `degree_tVertexNbrCorona_inl_inr`,
  `degree_tVertexNbrCorona_inl_inr_of_regular`, `degree_tVertexNbrCorona_inr`,
  `degree_tVertexNbrCorona_inr_of_regular`, `card_edgeFinset_tVertexNbrCorona`.

## Source correspondence

- `main__2_.tex` (`arXiv:2509.12342v1`): Section 1 (lines
  40–47: $T$-graph and Def 1.1(i)) and Section 2 (lines 103–104, 113–122, 189–198: partition and
  block degree structure of $G_1 \boxdot_T G_2$).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_12342

open Finset SimpleGraph

/-! ### Total graph and line graph degree helpers -/

section TotalGraphDegree

variable {V : Type*} (G : SimpleGraph V)

/-- Scoped decidability of adjacency in `G.lineGraph` from decidable vertex equality. -/
scoped instance instDecidableRelLineGraphAdj [DecidableEq V] {G : SimpleGraph V} :
    DecidableRel G.lineGraph.Adj := fun e₁ e₂ ↦
  let d : Decidable (e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) :=
    Quot.recOnSubsingleton
      (motive := fun s ↦ Decidable (e₁ ≠ e₂ ∧ ∃ v, v ∈ s ∧ v ∈ (e₂ : Sym2 V)))
      (e₁ : Sym2 V)
      fun ⟨a, b⟩ ↦ decidable_of_iff (e₁ ≠ e₂ ∧ (a ∈ (e₂ : Sym2 V) ∨ b ∈ (e₂ : Sym2 V)))
        (and_congr_right' ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Sym2.mem_mk_left a b, ha⟩)
            (fun hb ↦ ⟨b, Sym2.mem_mk_right a b, hb⟩),
          fun ⟨_, hv₁, hv₂⟩ ↦ (Sym2.mem_iff.mp hv₁).elim (fun h ↦ h ▸ Or.inl hv₂)
            (fun h ↦ h ▸ Or.inr hv₂)⟩)
  @decidable_of_iff _ _ lineGraph_adj_iff_exists.symm d

/-- Scoped decidability of adjacency on `G.totalGraph`. -/
scoped instance instDecidableRelTotalGraphAdj [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel G.totalGraph.Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs <| Decidable (G.Adj u v)
  | Sum.inl u, Sum.inr e => inferInstanceAs <| Decidable (u ∈ (e : Sym2 V))
  | Sum.inr e₁, Sum.inl v => inferInstanceAs <| Decidable (v ∈ (e₁ : Sym2 V))
  | Sum.inr e₁, Sum.inr e₂ => inferInstanceAs <| Decidable (G.lineGraph.Adj e₁ e₂)

/-- Every edge of `G` has exactly `2` incident vertices. -/
theorem incidence_pair_ncard (e : G.edgeSet) :
    Nat.card {v : V // v ∈ (e : Sym2 V)} = 2 := by
  classical
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hne : a ≠ b := G.ne_of_adj hs
  let f : Bool ≃ {v : V // v ∈ (s(a, b) : Sym2 V)} :=
    { toFun := fun | true => ⟨a, Sym2.mem_mk_left a b⟩ | false => ⟨b, Sym2.mem_mk_right a b⟩
      invFun := fun v ↦ decide (v.1 = a)
      left_inv := fun b' ↦ by cases b' <;> simp [hne.symm]
      right_inv := fun v ↦ by
        rcases Sym2.mem_iff.1 v.2 with hv | hv <;> apply Subtype.ext <;> simp [hv, hne.symm] }
  rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- If `G₁` is connected, then `G₁.totalGraph` is reachable between any two vertices. -/
theorem reachable_totalGraph_of_connected {G₁ : SimpleGraph V} (hG₁ : G₁.Connected)
    (x y : V ⊕ G₁.edgeSet) : G₁.totalGraph.Reachable x y := by
  have reach_inl_inl : ∀ u v : V, G₁.totalGraph.Reachable (Sum.inl u) (Sum.inl v) :=
    fun u v ↦ (hG₁ u v).map G₁.totalGraphInlEmb.toHom
  have reach_to_inl : ∀ z : V ⊕ G₁.edgeSet, ∃ u : V, G₁.totalGraph.Reachable z (Sum.inl u) := by
    rintro (u | ⟨e, he⟩)
    · exact ⟨u, Reachable.rfl⟩
    · induction e using Sym2.ind with | _ a b =>
      exact ⟨a, Adj.reachable (Sym2.mem_mk_left a b)⟩
  obtain ⟨ux, hx⟩ := reach_to_inl x
  obtain ⟨uy, hy⟩ := reach_to_inl y
  exact hx.trans ((reach_inl_inl ux uy).trans hy.symm)

/-- The degree of an original vertex `Sum.inl v` in `G.totalGraph` is `2 * G.degree v`. -/
theorem degree_totalGraph_inl [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    G.totalGraph.degree (Sum.inl v) = 2 * G.degree v := by
  classical
  rw [← card_neighborSet_eq_degree]
  let eEquiv : G.totalGraph.neighborSet (Sum.inl v) ≃ G.neighborSet v ⊕ G.incidenceSet v :=
    { toFun := fun
        | ⟨Sum.inl w, h⟩ => Sum.inl ⟨w, (totalGraph_adj_inl_inl).1 ((mem_neighborSet _ _ _).1 h)⟩
        | ⟨Sum.inr e, h⟩ => Sum.inr ⟨e.1, G.edge_mem_incidenceSet_iff.2
            ((totalGraph_adj_inl_inr).1 ((mem_neighborSet _ _ _).1 h))⟩
      invFun := fun
        | Sum.inl w => ⟨Sum.inl w.1, w.2⟩
        | Sum.inr e => ⟨Sum.inr ⟨e.1, G.incidenceSet_subset v e.2⟩, e.2.2⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_sum, card_neighborSet_eq_degree,
    card_incidenceSet_eq_degree, two_mul]

/-- The degree of an edge-vertex `Sum.inr e` in `G.totalGraph` is `G.lineGraph.degree e + 2`. -/
theorem degree_totalGraph_inr [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (e : G.edgeSet) :
    G.totalGraph.degree (Sum.inr e) = G.lineGraph.degree e + 2 := by
  classical
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  let eEquiv : G.totalGraph.neighborSet (Sum.inr e) ≃
      G.lineGraph.neighborSet e ⊕ {v : V // v ∈ (e : Sym2 V)} :=
    { toFun := fun
        | ⟨Sum.inl v, h⟩ => Sum.inr ⟨v, (totalGraph_adj_inr_inl).1 ((mem_neighborSet _ _ _).1 h)⟩
        | ⟨Sum.inr e', h⟩ =>
          Sum.inl ⟨e', totalGraph_adj_inr_inr_iff_lineGraph.1 ((mem_neighborSet _ _ _).1 h)⟩
      invFun := fun
        | Sum.inl e' => ⟨Sum.inr e'.1, totalGraph_adj_inr_inr_iff_lineGraph.2 e'.2⟩
        | Sum.inr v => ⟨Sum.inl v.1, v.2⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl }
  rw [Nat.card_congr eEquiv, Nat.card_sum, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
    incidence_pair_ncard G e]

private lemma card_adj_ne_add_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x y : V} (hxy : G.Adj x y) :
    Fintype.card {w : V // G.Adj x w ∧ w ≠ y} + 1 = G.degree x := by
  classical
  rw [← card_neighborSet_eq_degree]
  let g : G.neighborSet x ≃ Option {w : V // G.Adj x w ∧ w ≠ y} :=
    { toFun := fun ⟨w, hw⟩ ↦ if hwy : w = y then none else some ⟨w, hw, hwy⟩
      invFun := fun | none => ⟨y, hxy⟩ | some ⟨w, hw, _⟩ => ⟨w, hw⟩
      left_inv := fun ⟨w, hw⟩ ↦ by dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun | none => by simp | some ⟨w, hw, hwy⟩ => by simp [hwy] }
  rw [Fintype.card_congr g, Fintype.card_option]

private lemma lineGraph_adj_mk_left {x y w : V} (hxy : G.Adj x y) (hxw : G.Adj x w)
    (hwy : w ≠ y) :
    G.lineGraph.Adj ⟨s(x, y), hxy⟩ ⟨s(x, w), hxw⟩ := by
  refine lineGraph_adj_iff_exists.2 ⟨fun heq ↦ ?_, x, Sym2.mem_mk_left x y, Sym2.mem_mk_left x w⟩
  rcases Sym2.eq_iff.1 (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨_, h⟩
  · exact hwy h.symm
  · exact hxy.ne h.symm

private lemma other_eq_of_ne [DecidableEq V] {x w : V} (hxw : x ≠ w)
    (hx : x ∈ (s(x, w) : Sym2 V)) : Sym2.Mem.other' hx = w := by
  rcases Sym2.eq_iff.1 (Sym2.other_spec' hx) with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd h hxw

private lemma card_lineGraph_neighborFinset_eq [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (e : G.edgeSet) :
    G.lineGraph.degree e + 2 = ∑ v ∈ (e : Sym2 V).toFinset, G.degree v := by
  classical
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hne : a ≠ b := G.ne_of_adj hs
  have hto : (s(a, b) : Sym2 V).toFinset = {a, b} := by simp [Sym2.toFinset_mk_eq]
  rw [hto, Finset.sum_pair hne]
  let e₀ : G.edgeSet := ⟨s(a, b), hs⟩
  let f : G.lineGraph.neighborSet e₀ ≃
      ({w : V // G.Adj a w ∧ w ≠ b} ⊕ {w : V // G.Adj b w ∧ w ≠ a}) :=
    { toFun := fun ⟨e', he'⟩ ↦
        let hadj := lineGraph_adj_iff_exists.1 he'
        have hmem : a ∈ (e' : Sym2 V) ∨ b ∈ (e' : Sym2 V) := by
          obtain ⟨v, hv1, hv2⟩ := hadj.2
          rcases Sym2.mem_iff.1 hv1 with rfl | rfl <;> [exact Or.inl hv2; exact Or.inr hv2]
        if ha : a ∈ (e' : Sym2 V) then
          let w := Sym2.Mem.other' ha
          have hspec : s(a, w) = (e' : Sym2 V) := Sym2.other_spec' ha
          Sum.inl ⟨w, by rw [← mem_edgeSet, hspec]; exact e'.2, fun hwb ↦
            hadj.1 (Subtype.ext (by rw [← hspec, hwb]))⟩
        else
          have hb : b ∈ (e' : Sym2 V) := hmem.resolve_left ha
          let w := Sym2.Mem.other' hb
          have hspec : s(b, w) = (e' : Sym2 V) := Sym2.other_spec' hb
          Sum.inr ⟨w, by rw [← mem_edgeSet, hspec]; exact e'.2, fun hwa ↦
            ha (by rw [← hspec, hwa]; exact Sym2.mem_mk_right b a)⟩
      invFun := fun
        | Sum.inl ⟨w, haw, hwb⟩ => ⟨⟨s(a, w), haw⟩, lineGraph_adj_mk_left G hs haw hwb⟩
        | Sum.inr ⟨w, hbw, hwa⟩ =>
          ⟨⟨s(b, w), hbw⟩, by
            have hswap : (⟨s(b, a), hs.symm⟩ : G.edgeSet) = e₀ := Subtype.ext Sym2.eq_swap
            rw [← hswap]; exact lineGraph_adj_mk_left G hs.symm hbw hwa⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by
        dsimp only; split_ifs <;> exact Subtype.ext (Subtype.ext (Sym2.other_spec' _))
      right_inv := fun
        | Sum.inl ⟨w, haw, _⟩ => by
          have ha : a ∈ (s(a, w) : Sym2 V) := Sym2.mem_mk_left a w
          simp only [ha, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq]
          exact other_eq_of_ne haw.ne ha
        | Sum.inr ⟨w, hbw, hwa⟩ => by
          have ha : a ∉ (s(b, w) : Sym2 V) := by simp [Sym2.mem_iff, hne, hwa.symm]
          simp only [ha, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq]
          exact other_eq_of_ne hbw.ne (Sym2.mem_mk_left b w) }
  have hab : G.Adj a b := hs
  have h1 := card_adj_ne_add_one G hab
  have h2 := card_adj_ne_add_one G hab.symm
  rw [← card_neighborSet_eq_degree, Fintype.card_congr f, Fintype.card_sum]
  omega

/-- For an `r`-regular graph `G`, every edge `e` satisfies `G.lineGraph.degree e + 2 = 2 * r`. -/
theorem lineGraph_degree_add_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (e : G.edgeSet) :
    G.lineGraph.degree e + 2 = 2 * r := by
  have hsum := card_lineGraph_neighborFinset_eq G e
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  rw [Sym2.toFinset_mk_eq, Finset.sum_pair (G.ne_of_adj hs), hG a, hG b] at hsum
  omega

/-- For an `r`-regular graph `G`, every edge-vertex `Sum.inr e` in `G.totalGraph` has degree
`2 * r`. -/
theorem degree_totalGraph_inr_of_regular [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (e : G.edgeSet) :
    G.totalGraph.degree (Sum.inr e) = 2 * r := by
  rw [degree_totalGraph_inr G e, lineGraph_degree_add_two G hG e]

end TotalGraphDegree

/-! ### T-vertex neighbourhood corona -/

section TVertexNbrCorona

variable {V₁ V₂ V₁' V₂' : Type*}

/-- The *T-vertex neighbourhood corona* `tVertexNbrCorona G₁ G₂` ($G_1 \boxdot_T G_2$) on
`(V₁ ⊕ G₁.edgeSet) ⊕ (V₁ × V₂)`: take `G₁.totalGraph` together with `V₁`-indexed disjoint copies
of `G₂`, joining every vertex in the `i`-th copy of `G₂` to every neighbor of `Sum.inl i` in
`G₁.totalGraph`. -/
def tVertexNbrCorona (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph ((V₁ ⊕ G₁.edgeSet) ⊕ (V₁ × V₂)) where
  Adj
    | Sum.inl x, Sum.inl y => G₁.totalGraph.Adj x y
    | Sum.inl x, Sum.inr p => G₁.totalGraph.Adj x (Sum.inl p.1)
    | Sum.inr p, Sum.inl y => G₁.totalGraph.Adj (Sum.inl p.1) y
    | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ G₂.Adj p.2 q.2
  symm := ⟨fun a b h ↦ by
    rcases a with x | p <;> rcases b with y | q <;>
      first | exact h.symm | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun z h ↦ by
    cases z with
    | inl x => exact G₁.totalGraph.loopless.irrefl x h
    | inr p => exact G₂.loopless.irrefl p.2 h.2⟩

/-- Definitional expansion of adjacency in `tVertexNbrCorona`. -/
theorem tVertexNbrCorona_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a b : (V₁ ⊕ G₁.edgeSet) ⊕ (V₁ × V₂)) :
    (tVertexNbrCorona G₁ G₂).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => G₁.totalGraph.Adj x y
      | Sum.inl x, Sum.inr p => G₁.totalGraph.Adj x (Sum.inl p.1)
      | Sum.inr p, Sum.inl y => G₁.totalGraph.Adj (Sum.inl p.1) y
      | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ G₂.Adj p.2 q.2 := Iff.rfl

@[simp, grind =]
theorem tVertexNbrCorona_adj_inl_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ ⊕ G₁.edgeSet} :
    (tVertexNbrCorona G₁ G₂).Adj (Sum.inl x) (Sum.inl y) ↔ G₁.totalGraph.Adj x y := Iff.rfl

@[simp, grind =]
theorem tVertexNbrCorona_adj_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ ⊕ G₁.edgeSet} {p : V₁ × V₂} :
    (tVertexNbrCorona G₁ G₂).Adj (Sum.inl x) (Sum.inr p) ↔
      G₁.totalGraph.Adj x (Sum.inl p.1) := Iff.rfl

@[simp, grind =]
theorem tVertexNbrCorona_adj_inr_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p : V₁ × V₂} {y : V₁ ⊕ G₁.edgeSet} :
    (tVertexNbrCorona G₁ G₂).Adj (Sum.inr p) (Sum.inl y) ↔
      G₁.totalGraph.Adj (Sum.inl p.1) y := Iff.rfl

@[simp, grind =]
theorem tVertexNbrCorona_adj_inr_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p q : V₁ × V₂} :
    (tVertexNbrCorona G₁ G₂).Adj (Sum.inr p) (Sum.inr q) ↔
      p.1 = q.1 ∧ G₂.Adj p.2 q.2 := Iff.rfl

/-- Adjacency between an original vertex `Sum.inl (Sum.inl u)` and fiber vertex `Sum.inr p`. -/
@[grind =]
theorem tVertexNbrCorona_adj_inl_inl_inr_pair {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u : V₁} {p : V₁ × V₂} :
    (tVertexNbrCorona G₁ G₂).Adj (Sum.inl (Sum.inl u)) (Sum.inr p) ↔ G₁.Adj u p.1 := Iff.rfl

/-- Adjacency between an edge vertex `Sum.inl (Sum.inr e)` and fiber vertex `Sum.inr p`. -/
@[grind =]
theorem tVertexNbrCorona_adj_inl_inr_inr_pair {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {e : G₁.edgeSet} {p : V₁ × V₂} :
    (tVertexNbrCorona G₁ G₂).Adj (Sum.inl (Sum.inr e)) (Sum.inr p) ↔
      p.1 ∈ (e : Sym2 V₁) := Iff.rfl

/-- Adjacency between a fiber vertex `Sum.inr p` and original vertex `Sum.inl (Sum.inl u)`. -/
@[grind =]
theorem tVertexNbrCorona_adj_inr_inl_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p : V₁ × V₂} {u : V₁} :
    (tVertexNbrCorona G₁ G₂).Adj (Sum.inr p) (Sum.inl (Sum.inl u)) ↔ G₁.Adj p.1 u := Iff.rfl

/-- Adjacency between a fiber vertex `Sum.inr p` and edge vertex `Sum.inl (Sum.inr e)`. -/
@[grind =]
theorem tVertexNbrCorona_adj_inr_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p : V₁ × V₂} {e : G₁.edgeSet} :
    (tVertexNbrCorona G₁ G₂).Adj (Sum.inr p) (Sum.inl (Sum.inr e)) ↔
      p.1 ∈ (e : Sym2 V₁) := Iff.rfl

/-- Decidable adjacency on `tVertexNbrCorona G₁ G₂`. -/
instance instDecidableRelTVertexNbrCoronaAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (tVertexNbrCorona G₁ G₂).Adj
  | Sum.inl x, Sum.inl y =>
    decidable_of_iff (G₁.totalGraph.Adj x y) tVertexNbrCorona_adj_inl_inl.symm
  | Sum.inl x, Sum.inr p =>
    decidable_of_iff (G₁.totalGraph.Adj x (Sum.inl p.1)) tVertexNbrCorona_adj_inl_inr.symm
  | Sum.inr p, Sum.inl y =>
    decidable_of_iff (G₁.totalGraph.Adj (Sum.inl p.1) y) tVertexNbrCorona_adj_inr_inl.symm
  | Sum.inr p, Sum.inr q =>
    decidable_of_iff (p.1 = q.1 ∧ G₂.Adj p.2 q.2) tVertexNbrCorona_adj_inr_inr.symm

/-- The vertex count of `tVertexNbrCorona G₁ G₂` is `n₁ * (1 + n₂) + m₁`. -/
theorem card_tVertexNbrCorona {V₁ : Type*} (G₁ : SimpleGraph V₁) (V₂ : Type*)
    [Fintype V₁] [Fintype V₂] [Fintype G₁.edgeSet] :
    Fintype.card ((V₁ ⊕ G₁.edgeSet) ⊕ (V₁ × V₂)) =
      Fintype.card V₁ * (1 + Fintype.card V₂) + Fintype.card G₁.edgeSet := by
  simp only [Fintype.card_sum, Fintype.card_prod]
  ring

/-- The canonical induced embedding of `G₁.totalGraph` into `tVertexNbrCorona G₁ G₂`. -/
def tVertexNbrCoronaTotalEmb (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.totalGraph ↪g tVertexNbrCorona G₁ G₂ where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem tVertexNbrCoronaTotalEmb_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x : V₁ ⊕ G₁.edgeSet) :
    tVertexNbrCoronaTotalEmb G₁ G₂ x = Sum.inl x := by exact (rfl : Sum.inl x = Sum.inl x)

/-- The canonical induced embedding of the `i`-th copy of `G₂` into `tVertexNbrCorona G₁ G₂`. -/
def tVertexNbrCoronaFiberEmb (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (i : V₁) :
    G₂ ↪g tVertexNbrCorona G₁ G₂ where
  toFun u := Sum.inr (i, u)
  inj' _ _ h := (Prod.ext_iff.1 (Sum.inr.inj h)).2
  map_rel_iff' := by intro _ _; exact and_iff_right rfl

@[simp, grind =]
theorem tVertexNbrCoronaFiberEmb_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (i : V₁)
    (u : V₂) :
    tVertexNbrCoronaFiberEmb G₁ G₂ i u = Sum.inr (i, u) := by
  exact (rfl : Sum.inr (i, u) = Sum.inr (i, u))

/-- Graph isomorphism congruence for `tVertexNbrCorona`. -/
def isoTVertexNbrCorona {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') :
    tVertexNbrCorona G₁ G₂ ≃g tVertexNbrCorona G₁' G₂' where
  toEquiv := Equiv.sumCongr e₁.totalGraph.toEquiv (Equiv.prodCongr e₁.toEquiv e₂.toEquiv)
  map_rel_iff' := by
    rintro (x | p) (y | q)
    · exact e₁.totalGraph.map_rel_iff
    · simpa [tVertexNbrCorona_adj_inl_inr] using
        e₁.totalGraph.map_rel_iff (a := x) (b := Sum.inl q.1)
    · simpa [tVertexNbrCorona_adj_inr_inl] using
        e₁.totalGraph.map_rel_iff (a := Sum.inl p.1) (b := y)
    · simp [e₁.injective.eq_iff, e₂.map_rel_iff]

@[simp, grind =]
theorem isoTVertexNbrCorona_apply_inl {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (x : V₁ ⊕ G₁.edgeSet) :
    isoTVertexNbrCorona e₁ e₂ (Sum.inl x) = Sum.inl (e₁.totalGraph x) := by
  exact (rfl : Sum.inl (e₁.totalGraph x) = Sum.inl (e₁.totalGraph x))

@[simp, grind =]
theorem isoTVertexNbrCorona_apply_inr {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (p : V₁ × V₂) :
    isoTVertexNbrCorona e₁ e₂ (Sum.inr p) = Sum.inr (e₁ p.1, e₂ p.2) := by
  exact (rfl : Sum.inr (e₁ p.1, e₂ p.2) = Sum.inr (e₁ p.1, e₂ p.2))

@[simp, grind =]
theorem isoTVertexNbrCorona_symm_apply_inl {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (x : V₁' ⊕ G₁'.edgeSet) :
    (isoTVertexNbrCorona e₁ e₂).symm (Sum.inl x) = Sum.inl (e₁.totalGraph.symm x) := by
  exact (rfl : Sum.inl (e₁.totalGraph.symm x) = Sum.inl (e₁.totalGraph.symm x))

@[simp, grind =]
theorem isoTVertexNbrCorona_symm_apply_inr {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (p : V₁' × V₂') :
    (isoTVertexNbrCorona e₁ e₂).symm (Sum.inr p) = Sum.inr (e₁.symm p.1, e₂.symm p.2) := by
  exact (rfl : Sum.inr (e₁.symm p.1, e₂.symm p.2) = Sum.inr (e₁.symm p.1, e₂.symm p.2))

/-- If `G₁` is connected on a nontrivial vertex type `V₁`, then `tVertexNbrCorona G₁ G₂` is
connected (for any `G₂`). -/
theorem connected_tVertexNbrCorona {G₁ : SimpleGraph V₁} (hG₁ : G₁.Connected) [Nontrivial V₁]
    (G₂ : SimpleGraph V₂) : (tVertexNbrCorona G₁ G₂).Connected := by
  have hne : Nonempty ((V₁ ⊕ G₁.edgeSet) ⊕ (V₁ × V₂)) := ⟨Sum.inl (Sum.inl hG₁.nonempty.some)⟩
  refine ⟨fun a b ↦ ?_⟩
  have reach_inl : ∀ x y : V₁ ⊕ G₁.edgeSet,
      (tVertexNbrCorona G₁ G₂).Reachable (Sum.inl x) (Sum.inl y) := fun x y ↦
    (reachable_totalGraph_of_connected hG₁ x y).map (tVertexNbrCoronaTotalEmb G₁ G₂).toHom
  have reach_to_inl : ∀ z : (V₁ ⊕ G₁.edgeSet) ⊕ (V₁ × V₂),
      ∃ x : V₁ ⊕ G₁.edgeSet, (tVertexNbrCorona G₁ G₂).Reachable z (Sum.inl x) := by
    rintro (x | ⟨i, u⟩)
    · exact ⟨x, Reachable.rfl⟩
    · obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨p⟩ := hG₁ i j
      cases p with
      | nil => exact (hj rfl).elim
      | @cons _ w _ hadj _ => exact ⟨Sum.inl w, Adj.reachable hadj⟩
  obtain ⟨xa, ha⟩ := reach_to_inl a
  obtain ⟨xb, hb⟩ := reach_to_inl b
  exact ha.trans ((reach_inl xa xb).trans hb.symm)

/-- Degree of an original vertex `Sum.inl (Sum.inl v)` in `tVertexNbrCorona G₁ G₂`. -/
theorem degree_tVertexNbrCorona_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v : V₁) :
    (tVertexNbrCorona G₁ G₂).degree (Sum.inl (Sum.inl v)) =
      2 * G₁.degree v + G₁.degree v * Fintype.card V₂ := by
  classical
  rw [← card_neighborSet_eq_degree]
  let eEquiv :
      (tVertexNbrCorona G₁ G₂).neighborSet (Sum.inl (Sum.inl v)) ≃
        G₁.totalGraph.neighborSet (Sum.inl v) ⊕ (G₁.neighborSet v × V₂) :=
    { toFun := fun
        | ⟨Sum.inl y, h⟩ =>
          Sum.inl ⟨y, tVertexNbrCorona_adj_inl_inl.1 ((mem_neighborSet _ _ _).1 h)⟩
        | ⟨Sum.inr p, h⟩ =>
          Sum.inr (⟨p.1,
            tVertexNbrCorona_adj_inl_inl_inr_pair.1 ((mem_neighborSet _ _ _).1 h)⟩, p.2)
      invFun := fun
        | Sum.inl y => ⟨Sum.inl y.1, y.2⟩
        | Sum.inr (w, u) => ⟨Sum.inr (w.1, u), w.2⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_sum, Fintype.card_prod,
    card_neighborSet_eq_degree, degree_totalGraph_inl G₁ v, card_neighborSet_eq_degree]

/-- Degree of `Sum.inl (Sum.inl v)` in `tVertexNbrCorona G₁ G₂` when `G₁` is `r₁`-regular. -/
theorem degree_tVertexNbrCorona_inl_inl_of_regular {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁)
    (v : V₁) :
    (tVertexNbrCorona G₁ G₂).degree (Sum.inl (Sum.inl v)) =
      G₁.degree v + r₁ * (1 + Fintype.card V₂) := by
  rw [degree_tVertexNbrCorona_inl_inl G₁ G₂ v, hG₁ v, mul_add, mul_one, two_mul, add_assoc]

/-- Degree of an edge vertex `Sum.inl (Sum.inr e)` in `tVertexNbrCorona G₁ G₂`. -/
theorem degree_tVertexNbrCorona_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁.edgeSet) :
    (tVertexNbrCorona G₁ G₂).degree (Sum.inl (Sum.inr e)) =
      G₁.lineGraph.degree e + 2 + 2 * Fintype.card V₂ := by
  classical
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  let eEquiv :
      (tVertexNbrCorona G₁ G₂).neighborSet (Sum.inl (Sum.inr e)) ≃
        G₁.totalGraph.neighborSet (Sum.inr e) ⊕ ({v : V₁ // v ∈ (e : Sym2 V₁)} × V₂) :=
    { toFun := fun
        | ⟨Sum.inl y, h⟩ =>
          Sum.inl ⟨y, tVertexNbrCorona_adj_inl_inl.1 ((mem_neighborSet _ _ _).1 h)⟩
        | ⟨Sum.inr p, h⟩ =>
          Sum.inr (⟨p.1,
            tVertexNbrCorona_adj_inl_inr_inr_pair.1 ((mem_neighborSet _ _ _).1 h)⟩, p.2)
      invFun := fun
        | Sum.inl y => ⟨Sum.inl y.1, y.2⟩
        | Sum.inr (v, u) => ⟨Sum.inr (v.1, u), v.2⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl }
  rw [Nat.card_congr eEquiv, Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card,
    card_neighborSet_eq_degree, degree_totalGraph_inr G₁ e, incidence_pair_ncard G₁ e,
    Nat.card_eq_fintype_card]

/-- Degree of `Sum.inl (Sum.inr e)` in `tVertexNbrCorona G₁ G₂` when `G₁` is `r₁`-regular. -/
theorem degree_tVertexNbrCorona_inl_inr_of_regular {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁)
    (e : G₁.edgeSet) :
    (tVertexNbrCorona G₁ G₂).degree (Sum.inl (Sum.inr e)) = 2 * Fintype.card V₂ + 2 * r₁ := by
  rw [degree_tVertexNbrCorona_inl_inr G₁ G₂ e, lineGraph_degree_add_two G₁ hG₁ e, add_comm]

/-- Degree of a copy vertex `Sum.inr p` in `tVertexNbrCorona G₁ G₂`. -/
theorem degree_tVertexNbrCorona_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p : V₁ × V₂) :
    (tVertexNbrCorona G₁ G₂).degree (Sum.inr p) = G₂.degree p.2 + 2 * G₁.degree p.1 := by
  classical
  rw [← card_neighborSet_eq_degree]
  let eEquiv :
      (tVertexNbrCorona G₁ G₂).neighborSet (Sum.inr p) ≃
        G₂.neighborSet p.2 ⊕ G₁.totalGraph.neighborSet (Sum.inl p.1) :=
    { toFun := fun
        | ⟨Sum.inl y, h⟩ =>
          Sum.inr ⟨y, tVertexNbrCorona_adj_inr_inl.1 ((mem_neighborSet _ _ _).1 h)⟩
        | ⟨Sum.inr q, h⟩ =>
          Sum.inl ⟨q.2, (tVertexNbrCorona_adj_inr_inr.1 ((mem_neighborSet _ _ _).1 h)).2⟩
      invFun := fun
        | Sum.inl u => ⟨Sum.inr (p.1, u.1), ⟨rfl, u.2⟩⟩
        | Sum.inr y => ⟨Sum.inl y.1, y.2⟩
      left_inv := fun
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr ⟨q1, q2⟩, h⟩ => by
          obtain rfl : q1 = p.1 :=
            (tVertexNbrCorona_adj_inr_inr.1 ((mem_neighborSet _ _ _).1 h)).1.symm
          rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_sum, card_neighborSet_eq_degree,
    card_neighborSet_eq_degree, degree_totalGraph_inl G₁ p.1]

/-- Degree of `Sum.inr p` in `tVertexNbrCorona G₁ G₂` when `G₁` is `r₁`-regular. -/
theorem degree_tVertexNbrCorona_inr_of_regular {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁)
    (p : V₁ × V₂) :
    (tVertexNbrCorona G₁ G₂).degree (Sum.inr p) = G₂.degree p.2 + 2 * r₁ := by
  rw [degree_tVertexNbrCorona_inr G₁ G₂ p, hG₁ p.1]

/-- Exact edge count of `tVertexNbrCorona G₁ G₂`:
`2 * m(tVertexNbrCorona G₁ G₂)` equals
`(∑ v, 2 * deg(v)) + (∑ e, (deg_L(e) + 2)) + 8 * m₁ * n₂ + 2 * n₁ * m₂`. -/
theorem card_edgeFinset_tVertexNbrCorona (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    2 * #(tVertexNbrCorona G₁ G₂).edgeFinset =
      (∑ v : V₁, 2 * G₁.degree v) + (∑ e : G₁.edgeSet, (G₁.lineGraph.degree e + 2)) +
        8 * Fintype.card G₁.edgeSet * Fintype.card V₂ +
        2 * Fintype.card V₁ * #G₂.edgeFinset := by
  classical
  rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hL :
      ∑ a₁ : V₁, (tVertexNbrCorona G₁ G₂).degree (Sum.inl (Sum.inl a₁)) +
          ∑ a₂ : G₁.edgeSet, (tVertexNbrCorona G₁ G₂).degree (Sum.inl (Sum.inr a₂)) =
        (∑ v : V₁, (2 * G₁.degree v + G₁.degree v * Fintype.card V₂)) +
          ∑ e : G₁.edgeSet, (G₁.lineGraph.degree e + 2 + 2 * Fintype.card V₂) := by
    congr 1
    · exact Finset.sum_congr rfl fun v _ ↦ degree_tVertexNbrCorona_inl_inl G₁ G₂ v
    · exact Finset.sum_congr rfl fun e _ ↦ degree_tVertexNbrCorona_inl_inr G₁ G₂ e
  have hR :
      ∑ p : V₁ × V₂, (tVertexNbrCorona G₁ G₂).degree (Sum.inr p) =
        ∑ v : V₁, ∑ u : V₂, (G₂.degree u + 2 * G₁.degree v) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦
      degree_tVertexNbrCorona_inr G₁ G₂ (v, u)
  have hdegV₁ : ∑ v : V₁, G₁.degree v = 2 * Fintype.card G₁.edgeSet := by
    rw [sum_degrees_eq_twice_card_edges, edgeFinset_card]
  have hdegV₂ : ∑ u : V₂, G₂.degree u = 2 * #G₂.edgeFinset := G₂.sum_degrees_eq_twice_card_edges
  rw [hL, hR]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.sum_mul, hdegV₁, hdegV₂]
  have h2 : ∑ x : V₁, Fintype.card V₂ * (2 * G₁.degree x) =
      4 * Fintype.card G₁.edgeSet * Fintype.card V₂ := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hdegV₁]; ring
  rw [h2]
  ring

end TVertexNbrCorona

end Papers.arxiv_2509_12342
