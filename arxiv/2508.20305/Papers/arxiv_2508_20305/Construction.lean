module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Fischer, Yonggang Jiang, Sagnik
   Mukhopadhyay, Sorrachai Yingchareonthawornchai, "Directed and Undirected Vertex Connectivity
   Problems are Equivalent for Dense Graphs", arXiv:2508.20305,
   https://arxiv.org/abs/2508.20305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sum
public import Papers.arxiv_2508_20305.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Ring

/-!
# Section 3 Construction: The Dense Undirected Reduction Graph `G'`

This module defines the `2n`-vertex undirected reduction graph `G' = (V_out ∪ V_in, E', w')`
and Steiner terminal set `T' = T_out ∪ T_in` from Section 3 of `arXiv:2508.20305`, together with
copy/projection maps, the four-part edge decomposition
`E' = E_out ∪ E_in ∪ E_matching ∪ E_{out → in}`, and exact and quadratic vertex, edge, and
terminal size bounds.

## Main definitions

* `Papers.arxiv_2508_20305.reductionGraph`, `Papers.arxiv_2508_20305.reductionWeight`,
  `Papers.arxiv_2508_20305.reductionTerminals`: the reduction graph `G'`, vertex weights `w'`,
  and doubled Steiner terminal set `T'`.
* `Papers.arxiv_2508_20305.outCopyFinset`, `Papers.arxiv_2508_20305.inCopyFinset`,
  `Papers.arxiv_2508_20305.projectOut`, `Papers.arxiv_2508_20305.projectIn`:
  embeddings into `V_out`/`V_in` and projections back to `V`.
* `Papers.arxiv_2508_20305.outCliqueEdges`, `Papers.arxiv_2508_20305.inCliqueEdges`,
  `Papers.arxiv_2508_20305.matchingEdges`, `Papers.arxiv_2508_20305.directedEdges`:
  the four edge classes partitioning `E'`.

## Main results

* `Papers.arxiv_2508_20305.edgeSet_reductionGraph_eq_union`:
  exact four-part edge decomposition of `G'`.
* `Papers.arxiv_2508_20305.card_reductionVertices`,
  `Papers.arxiv_2508_20305.card_edgeFinset_reductionGraph_eq`,
  `Papers.arxiv_2508_20305.card_edgeFinset_reductionGraph_le`,
  `Papers.arxiv_2508_20305.sq_le_card_edgeFinset_reductionGraph`,
  `Papers.arxiv_2508_20305.card_reductionTerminals`:
  exact and quadratic size bounds for `G'` and `T'`.
-/

public section

namespace Papers.arxiv_2508_20305

universe u

/-! ### The Dense Directed-to-Undirected Reduction Graph `G'` -/

/-- The undirected reduction graph `G' = (V_out ∪ V_in, E')` constructed from a directed graph
`G = (V, E)` in Section 3 of `arXiv:2508.20305`, where `Sum.inl v` represents `v_out` and
`Sum.inr v` represents `v_in`:
* `V_out` and `V_in` are cliques (`E_out`, `E_in`),
* each `v_out` is adjacent to `v_in` (`E_matching`), and
* `u_out` is adjacent to `v_in` whenever `(u, v) ∈ E` (`E_{out → in}`). -/
def reductionGraph {V : Type u} (G : Digraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | Sum.inl u, Sum.inl v => u ≠ v
    | Sum.inr u, Sum.inr v => u ≠ v
    | Sum.inl u, Sum.inr v => u = v ∨ G.Adj u v
    | Sum.inr v, Sum.inl u => u = v ∨ G.Adj u v
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h rfl⟩

instance instDecidableRelReductionGraphAdj {V : Type u} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] : DecidableRel (reductionGraph G).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (u ≠ v))
  | Sum.inr u, Sum.inr v => inferInstanceAs (Decidable (u ≠ v))
  | Sum.inl u, Sum.inr v => inferInstanceAs (Decidable (u = v ∨ G.Adj u v))
  | Sum.inr v, Sum.inl u => inferInstanceAs (Decidable (u = v ∨ G.Adj u v))

@[simp]
theorem reductionGraph_adj_inl_inl {V : Type u} (G : Digraph V) (u v : V) :
    (reductionGraph G).Adj (Sum.inl u) (Sum.inl v) ↔ u ≠ v := by
  simp [reductionGraph]

@[simp]
theorem reductionGraph_adj_inr_inr {V : Type u} (G : Digraph V) (u v : V) :
    (reductionGraph G).Adj (Sum.inr u) (Sum.inr v) ↔ u ≠ v := by
  simp [reductionGraph]

@[simp]
theorem reductionGraph_adj_inl_inr {V : Type u} (G : Digraph V) (u v : V) :
    (reductionGraph G).Adj (Sum.inl u) (Sum.inr v) ↔ u = v ∨ G.Adj u v := by
  simp [reductionGraph]

@[simp]
theorem reductionGraph_adj_inr_inl {V : Type u} (G : Digraph V) (v u : V) :
    (reductionGraph G).Adj (Sum.inr v) (Sum.inl u) ↔ u = v ∨ G.Adj u v := by
  simp [reductionGraph]

/-- The vertex weight function `w'(v_out) = w'(v_in) = w(v)` on `G'`. -/
def reductionWeight {V : Type u} (w : V → ℕ) : V ⊕ V → ℕ :=
  Sum.elim w w

@[simp]
theorem reductionWeight_inl {V : Type u} (w : V → ℕ) (x : V) :
    reductionWeight w (Sum.inl x) = w x := by
  simp [reductionWeight]

@[simp]
theorem reductionWeight_inr {V : Type u} (w : V → ℕ) (x : V) :
    reductionWeight w (Sum.inr x) = w x := by
  simp [reductionWeight]

theorem reductionWeight_pos {V : Type u} {w : V → ℕ} (hw : ∀ x, 0 < w x) :
    ∀ x : V ⊕ V, 0 < reductionWeight w x
  | Sum.inl u => hw u
  | Sum.inr u => hw u

@[simp]
theorem reductionWeight_one {V : Type u} :
    reductionWeight (fun _ : V ↦ 1) = (fun _ : V ⊕ V ↦ 1) := by
  funext x
  cases x <;> simp [reductionWeight]

/-- The doubled Steiner terminal set `T' = T_out ∪ T_in` in `G'`. -/
def reductionTerminals {V : Type u} (T : Finset V) : Finset (V ⊕ V) :=
  T.disjSum T

@[simp]
theorem mem_reductionTerminals_inl {V : Type u} {T : Finset V} {x : V} :
    Sum.inl x ∈ reductionTerminals T ↔ x ∈ T := by
  simp [reductionTerminals]

@[simp]
theorem mem_reductionTerminals_inr {V : Type u} {T : Finset V} {x : V} :
    Sum.inr x ∈ reductionTerminals T ↔ x ∈ T := by
  simp [reductionTerminals]

theorem card_reductionTerminals {V : Type u} (T : Finset V) :
    (reductionTerminals T).card = 2 * T.card := by
  simp [reductionTerminals, two_mul]

/-- The `V_out` copy `S_out = {v_out : v ∈ S}` of a vertex subset `S ⊆ V`. -/
def outCopyFinset {V : Type u} (S : Finset V) : Finset (V ⊕ V) :=
  S.map Function.Embedding.inl

/-- The `V_in` copy `S_in = {v_in : v ∈ S}` of a vertex subset `S ⊆ V`. -/
def inCopyFinset {V : Type u} (S : Finset V) : Finset (V ⊕ V) :=
  S.map Function.Embedding.inr

/-- Project a subset `S' ⊆ V'` onto its `V_out`-vertices `{v ∈ V : v_out ∈ S'}`. -/
def projectOut {V : Type u} (S' : Finset (V ⊕ V)) : Finset V :=
  S'.filterMap (Sum.elim some fun _ ↦ none) fun a b c ha hb ↦ by
    cases a <;> cases b <;> simp_all

/-- Project a subset `S' ⊆ V'` onto its `V_in`-vertices `{v ∈ V : v_in ∈ S'}`. -/
def projectIn {V : Type u} (S' : Finset (V ⊕ V)) : Finset V :=
  S'.filterMap (Sum.elim (fun _ ↦ none) some) fun a b c ha hb ↦ by
    cases a <;> cases b <;> simp_all

theorem mem_outCopyFinset {V : Type u} {S : Finset V} {x : V ⊕ V} :
    x ∈ outCopyFinset S ↔ ∃ u ∈ S, Sum.inl u = x := by
  simp [outCopyFinset]

theorem mem_inCopyFinset {V : Type u} {S : Finset V} {x : V ⊕ V} :
    x ∈ inCopyFinset S ↔ ∃ u ∈ S, Sum.inr u = x := by
  simp [inCopyFinset]

@[simp]
theorem inl_mem_outCopyFinset {V : Type u} {S : Finset V} {u : V} :
    Sum.inl u ∈ outCopyFinset S ↔ u ∈ S := by
  simp [outCopyFinset]

@[simp]
theorem inr_mem_inCopyFinset {V : Type u} {S : Finset V} {u : V} :
    Sum.inr u ∈ inCopyFinset S ↔ u ∈ S := by
  simp [inCopyFinset]

@[simp]
theorem inr_notMem_outCopyFinset {V : Type u} {S : Finset V} {u : V} :
    Sum.inr u ∉ outCopyFinset S := by
  simp [outCopyFinset]

@[simp]
theorem inl_notMem_inCopyFinset {V : Type u} {S : Finset V} {u : V} :
    Sum.inl u ∉ inCopyFinset S := by
  simp [inCopyFinset]

@[simp]
theorem mem_projectOut {V : Type u} {S' : Finset (V ⊕ V)} {u : V} :
    u ∈ projectOut S' ↔ Sum.inl u ∈ S' := by
  simp only [projectOut, Finset.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hfx⟩
    cases x with
    | inl v =>
      simp only [Sum.elim_inl, Option.some.injEq] at hfx
      subst hfx
      exact hx
    | inr _ => simp at hfx
  · intro hu
    exact ⟨Sum.inl u, hu, rfl⟩

@[simp]
theorem mem_projectIn {V : Type u} {S' : Finset (V ⊕ V)} {u : V} :
    u ∈ projectIn S' ↔ Sum.inr u ∈ S' := by
  simp only [projectIn, Finset.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hfx⟩
    cases x with
    | inl _ => simp at hfx
    | inr v =>
      simp only [Sum.elim_inr, Option.some.injEq] at hfx
      subst hfx
      exact hx
  · intro hu
    exact ⟨Sum.inr u, hu, rfl⟩

@[simp]
theorem projectOut_outCopyFinset {V : Type u} (S : Finset V) :
    projectOut (outCopyFinset S) = S := by
  ext u
  simp

@[simp]
theorem projectIn_inCopyFinset {V : Type u} (S : Finset V) :
    projectIn (inCopyFinset S) = S := by
  ext u
  simp

theorem outCopyFinset_projectOut_eq {V : Type u} {S' : Finset (V ⊕ V)}
    (h : ∀ x ∈ S', x.isLeft) : outCopyFinset (projectOut S') = S' := by
  ext x
  cases x with
  | inl u => simp
  | inr u =>
    simp only [inr_notMem_outCopyFinset, false_iff]
    intro hx
    have := h _ hx
    simp at this

theorem inCopyFinset_projectIn_eq {V : Type u} {S' : Finset (V ⊕ V)}
    (h : ∀ x ∈ S', x.isRight) : inCopyFinset (projectIn S') = S' := by
  ext x
  cases x with
  | inl u =>
    simp only [inl_notMem_inCopyFinset, false_iff]
    intro hx
    have := h _ hx
    simp at this
  | inr u => simp

@[simp]
theorem vertexWeight_outCopyFinset {V : Type u} (w : V → ℕ) (S : Finset V) :
    vertexWeight (reductionWeight w) (outCopyFinset S) = vertexWeight w S := by
  rw [outCopyFinset, vertexWeight_map]
  exact vertexWeight_congr fun x _ ↦ reductionWeight_inl w x

@[simp]
theorem vertexWeight_inCopyFinset {V : Type u} (w : V → ℕ) (S : Finset V) :
    vertexWeight (reductionWeight w) (inCopyFinset S) = vertexWeight w S := by
  rw [inCopyFinset, vertexWeight_map]
  exact vertexWeight_congr fun x _ ↦ reductionWeight_inr w x

theorem vertexWeight_reductionWeight_eq_add {V : Type u} (w : V → ℕ) (S' : Finset (V ⊕ V)) :
    vertexWeight (reductionWeight w) S' =
      vertexWeight w (projectOut S') + vertexWeight w (projectIn S') := by
  classical
  have hsplit : S' = outCopyFinset (projectOut S') ∪ inCopyFinset (projectIn S') := by
    ext x
    cases x <;> simp
  have hdisj : Disjoint (outCopyFinset (projectOut S')) (inCopyFinset (projectIn S')) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_outCopyFinset.1 hx1 with ⟨u, -, rfl⟩
    exact inl_notMem_inCopyFinset hx2
  conv_lhs => rw [hsplit]
  rw [vertexWeight_union_of_disjoint hdisj, vertexWeight_outCopyFinset, vertexWeight_inCopyFinset]

/-! ### Four-Part Edge Decomposition and Size Bounds for `G'` -/

/-- The clique edges `E_out` on `V_out`. -/
def outCliqueEdges (V : Type u) : Set (Sym2 (V ⊕ V)) :=
  {e | ∃ u v : V, u ≠ v ∧ e = s(Sum.inl u, Sum.inl v)}

/-- The clique edges `E_in` on `V_in`. -/
def inCliqueEdges (V : Type u) : Set (Sym2 (V ⊕ V)) :=
  {e | ∃ u v : V, u ≠ v ∧ e = s(Sum.inr u, Sum.inr v)}

/-- The perfect matching edges `E_matching = {{v_out, v_in} : v ∈ V}`. -/
def matchingEdges (V : Type u) : Set (Sym2 (V ⊕ V)) :=
  {e | ∃ u : V, e = s(Sum.inl u, Sum.inr u)}

/-- The embedded directed edges `E_{out → in} = {{u_out, v_in} : (u, v) ∈ E}`. -/
def directedEdges {V : Type u} (G : Digraph V) : Set (Sym2 (V ⊕ V)) :=
  {e | ∃ u v : V, G.Adj u v ∧ e = s(Sum.inl u, Sum.inr v)}

/-- Exact four-part edge decomposition `E' = E_out ∪ E_in ∪ E_matching ∪ E_{out → in}`
(Section 3 of `arXiv:2508.20305`). -/
theorem edgeSet_reductionGraph_eq_union {V : Type u} (G : Digraph V) :
    (reductionGraph G).edgeSet =
      outCliqueEdges V ∪ inCliqueEdges V ∪ matchingEdges V ∪ directedEdges G := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_union, outCliqueEdges, inCliqueEdges,
      matchingEdges, directedEdges, Set.mem_ofPred_eq]
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        simp only [reductionGraph_adj_inl_inl]
        constructor
        · intro huv
          exact Or.inl (Or.inl (Or.inl ⟨u, v, huv, rfl⟩))
        · rintro (((⟨a, b, hab, h⟩ | ⟨a, b, -, h⟩) | ⟨a, h⟩) | ⟨a, b, -, h⟩)
          · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · cases h1; cases h2; exact hab
            · cases h1; cases h2; exact hab.symm
          · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, _⟩
            · cases h2
            · cases h1
          · rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, _⟩
            · cases h2
            · cases h1
      | inr v =>
        simp only [reductionGraph_adj_inl_inr]
        constructor
        · rintro (rfl | huv)
          · exact Or.inl (Or.inr ⟨u, rfl⟩)
          · exact Or.inr ⟨u, v, huv, rfl⟩
        · rintro (((⟨a, b, -, h⟩ | ⟨a, b, -, h⟩) | ⟨a, h⟩) | ⟨a, b, hab, h⟩)
          · rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
          · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases h1; cases h2; exact Or.inl rfl
            · cases h1
          · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
            · cases h1; cases h2; exact Or.inr hab
            · cases h1
    | inr u =>
      cases y with
      | inl v =>
        simp only [reductionGraph_adj_inr_inl]
        constructor
        · rintro (hvu | hvu)
          · subst hvu; exact Or.inl (Or.inr ⟨v, Sym2.eq_swap⟩)
          · exact Or.inr ⟨v, u, hvu, Sym2.eq_swap⟩
        · rintro (((⟨a, b, -, h⟩ | ⟨a, b, -, h⟩) | ⟨a, h⟩) | ⟨a, b, hab, h⟩)
          · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
          · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
            · cases h1
            · cases h1; cases h2; exact Or.inl rfl
          · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
            · cases h1
            · cases h1; cases h2; exact Or.inr hab
      | inr v =>
        simp only [reductionGraph_adj_inr_inr]
        constructor
        · intro huv
          exact Or.inl (Or.inl (Or.inr ⟨u, v, huv, rfl⟩))
        · rintro (((⟨a, b, -, h⟩ | ⟨a, b, hab, h⟩) | ⟨a, h⟩) | ⟨a, b, -, h⟩)
          · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · cases h1; cases h2; exact hab
            · cases h1; cases h2; exact hab.symm
          · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2
          · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2

/-- The reduction graph `G'` has exactly `2n` vertices. -/
theorem card_reductionVertices {V : Type u} [Fintype V] :
    Fintype.card (V ⊕ V) = 2 * Fintype.card V := by
  rw [Fintype.card_sum, two_mul]

/-- The non-diagonal directed edges of `G` as a `Finset (V × V)`. -/
def irreflArcFinset {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ G.Adj p.1 p.2

/-- All directed edges of `G` as a `Finset (V × V)`. -/
def arcFinset {V : Type u} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2

theorem arcFinset_eq_filter {V : Type u} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    arcFinset G = Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 := by
  simp [arcFinset]

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h1 := Nat.choose_two_right n
  have h2 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  omega

/-- Exact edge count of `G'`: `|E'| = 2 * C(n, 2) + n + m_irrefl`, where `m_irrefl` is the number
of non-loop directed edges of `G`. -/
theorem card_edgeFinset_reductionGraph_eq_irrefl {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    (reductionGraph G).edgeFinset.card =
      2 * (Fintype.card V).choose 2 + Fintype.card V + (irreflArcFinset G).card := by
  classical
  have hdouble :
      2 * (reductionGraph G).edgeFinset.card =
        ∑ x : V ⊕ V, ((reductionGraph G).neighborFinset x).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using
      (reductionGraph G).sum_degrees_eq_twice_card_edges.symm
  have hdeg_inl : ∀ u : V,
      ((reductionGraph G).neighborFinset (Sum.inl u)).card =
        (Fintype.card V - 1) + 1 +
          (Finset.univ.filter fun v : V ↦ u ≠ v ∧ G.Adj u v).card := by
    intro u
    let s1 : Finset (V ⊕ V) := (Finset.univ.erase u).map Function.Embedding.inl
    let s2 : Finset (V ⊕ V) := {Sum.inr u}
    let s3 : Finset (V ⊕ V) :=
      (Finset.univ.filter fun v : V ↦ u ≠ v ∧ G.Adj u v).map Function.Embedding.inr
    have heq : (reductionGraph G).neighborFinset (Sum.inl u) = s1 ∪ s2 ∪ s3 := by
      ext x
      cases x with
      | inl v =>
        simp only [SimpleGraph.mem_neighborFinset, reductionGraph_adj_inl_inl, Finset.mem_union,
          s1, s2, s3, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
          Function.Embedding.inl_apply, Finset.mem_singleton, Function.Embedding.inr_apply,
          reduceCtorEq, Sum.inl.injEq]
        constructor
        · intro huv
          exact Or.inl (Or.inl ⟨v, huv.symm, rfl⟩)
        · rintro ((⟨a, ha, rfl⟩ | h) | ⟨_, _, h⟩)
          · exact ha.symm
          · exact h.elim
          · exact h.elim
      | inr v =>
        simp only [SimpleGraph.mem_neighborFinset, reductionGraph_adj_inl_inr, Finset.mem_union,
          s1, s2, s3, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
          Function.Embedding.inl_apply, Finset.mem_singleton, Function.Embedding.inr_apply,
          reduceCtorEq, Sum.inr.injEq, Finset.mem_filter, true_and]
        constructor
        · rintro (huv | huv)
          · subst huv
            exact Or.inl (Or.inr rfl)
          · by_cases hEq : u = v
            · subst hEq
              exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨v, ⟨hEq, huv⟩, rfl⟩
        · rintro ((⟨_, _, h⟩ | huv) | ⟨a, ⟨_, ha⟩, rfl⟩)
          · exact h.elim
          · exact Or.inl huv.symm
          · exact Or.inr ha
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [s1, Finset.mem_map, Function.Embedding.inl_apply] at hx1
      simp only [s2, Finset.mem_singleton] at hx2
      rcases hx1 with ⟨_, _, rfl⟩
      cases hx2
    have hd123 : Disjoint (s1 ∪ s2) s3 := by
      refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hx1 hx3
        simp only [s1, Finset.mem_map, Function.Embedding.inl_apply] at hx1
        simp only [s3, Finset.mem_map, Function.Embedding.inr_apply] at hx3
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx3 with ⟨_, _, h⟩
        cases h
      · rw [Finset.disjoint_left]
        intro x hx2 hx3
        simp only [s2, Finset.mem_singleton] at hx2
        simp only [s3, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.inr_apply] at hx3
        subst hx2
        rcases hx3 with ⟨a, ⟨hau, _⟩, h⟩
        cases h
        exact hau rfl
    rw [heq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    simp [s1, s2, s3, Finset.card_erase_of_mem]
  have hdeg_inr : ∀ v : V,
      ((reductionGraph G).neighborFinset (Sum.inr v)).card =
        (Fintype.card V - 1) + 1 +
          (Finset.univ.filter fun u : V ↦ u ≠ v ∧ G.Adj u v).card := by
    intro v
    let s1 : Finset (V ⊕ V) := (Finset.univ.erase v).map Function.Embedding.inr
    let s2 : Finset (V ⊕ V) := {Sum.inl v}
    let s3 : Finset (V ⊕ V) :=
      (Finset.univ.filter fun u : V ↦ u ≠ v ∧ G.Adj u v).map Function.Embedding.inl
    have heq : (reductionGraph G).neighborFinset (Sum.inr v) = s1 ∪ s2 ∪ s3 := by
      ext x
      cases x with
      | inr u =>
        simp only [SimpleGraph.mem_neighborFinset, reductionGraph_adj_inr_inr, Finset.mem_union,
          s1, s2, s3, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
          Function.Embedding.inr_apply, Finset.mem_singleton, Function.Embedding.inl_apply,
          reduceCtorEq, Sum.inr.injEq]
        constructor
        · intro hvu
          exact Or.inl (Or.inl ⟨u, hvu.symm, rfl⟩)
        · rintro ((⟨a, ha, rfl⟩ | h) | ⟨_, _, h⟩)
          · exact ha.symm
          · exact h.elim
          · exact h.elim
      | inl u =>
        simp only [SimpleGraph.mem_neighborFinset, reductionGraph_adj_inr_inl, Finset.mem_union,
          s1, s2, s3, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
          Function.Embedding.inr_apply, Finset.mem_singleton, Function.Embedding.inl_apply,
          reduceCtorEq, Sum.inl.injEq, Finset.mem_filter, true_and]
        constructor
        · rintro (huv | huv)
          · subst huv
            exact Or.inl (Or.inr rfl)
          · by_cases hEq : u = v
            · subst hEq
              exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨u, ⟨hEq, huv⟩, rfl⟩
        · rintro ((⟨_, _, h⟩ | huv) | ⟨a, ⟨_, ha⟩, rfl⟩)
          · exact h.elim
          · exact Or.inl huv
          · exact Or.inr ha
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [s1, Finset.mem_map, Function.Embedding.inr_apply] at hx1
      simp only [s2, Finset.mem_singleton] at hx2
      rcases hx1 with ⟨_, _, rfl⟩
      cases hx2
    have hd123 : Disjoint (s1 ∪ s2) s3 := by
      refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hx1 hx3
        simp only [s1, Finset.mem_map, Function.Embedding.inr_apply] at hx1
        simp only [s3, Finset.mem_map, Function.Embedding.inl_apply] at hx3
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx3 with ⟨_, _, h⟩
        cases h
      · rw [Finset.disjoint_left]
        intro x hx2 hx3
        simp only [s2, Finset.mem_singleton] at hx2
        simp only [s3, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.inl_apply] at hx3
        subst hx2
        rcases hx3 with ⟨a, ⟨hav, _⟩, h⟩
        cases h
        exact hav rfl
    rw [heq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    simp [s1, s2, s3, Finset.card_erase_of_mem]
  have hsum_out :
      ∑ u : V, (Finset.univ.filter fun v : V ↦ u ≠ v ∧ G.Adj u v).card =
        (irreflArcFinset G).card := by
    rw [irreflArcFinset, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  have hsum_in :
      ∑ v : V, (Finset.univ.filter fun u : V ↦ u ≠ v ∧ G.Adj u v).card =
        (irreflArcFinset G).card := by
    rw [irreflArcFinset, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter]
  have hchoose := two_mul_choose_two (Fintype.card V)
  rw [Fintype.sum_sum_type] at hdouble
  simp only [hdeg_inl, hdeg_inr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, hsum_out, hsum_in] at hdouble
  omega

/-- For a loopless directed graph `G` with `n` vertices and `m` directed edges, `G'` has exactly
`2 * C(n, 2) + n + m` edges (Proof of Theorem 3.1 of `arXiv:2508.20305`). -/
theorem card_edgeFinset_reductionGraph_eq {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ u : V, ¬G.Adj u u) :
    (reductionGraph G).edgeFinset.card =
      2 * (Fintype.card V).choose 2 + Fintype.card V + (arcFinset G).card := by
  rw [card_edgeFinset_reductionGraph_eq_irrefl]
  congr 1
  congr 1
  ext ⟨u, v⟩
  simp only [irreflArcFinset, arcFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro huv heq
  subst heq
  exact hloop u huv

/-- Upper bound `|E'| ≤ 2 * C(n, 2) + n + m` holding for any directed graph `G`
(even with self-loops). -/
theorem card_edgeFinset_reductionGraph_le_formula {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    (reductionGraph G).edgeFinset.card ≤
      2 * (Fintype.card V).choose 2 + Fintype.card V + (arcFinset G).card := by
  rw [card_edgeFinset_reductionGraph_eq_irrefl]
  have hsub : irreflArcFinset G ⊆ arcFinset G := by
    intro p hp
    simp only [irreflArcFinset, arcFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.2
  exact Nat.add_le_add_left (Finset.card_le_card hsub) _

/-- Lower bound `n^2 ≤ |E'|` for any `n`-vertex directed graph `G`. -/
theorem sq_le_card_edgeFinset_reductionGraph {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    (Fintype.card V) ^ 2 ≤ (reductionGraph G).edgeFinset.card := by
  rw [card_edgeFinset_reductionGraph_eq_irrefl, two_mul_choose_two]
  cases hn : Fintype.card V with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    have hsq : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
    omega

/-- Quadratic upper bound `|E'| ≤ 2n^2` for any `n`-vertex directed graph `G`. -/
theorem card_edgeFinset_reductionGraph_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    (reductionGraph G).edgeFinset.card ≤ 2 * (Fintype.card V) ^ 2 := by
  rw [card_edgeFinset_reductionGraph_eq_irrefl, two_mul_choose_two]
  have harc : (irreflArcFinset G).card ≤ (Fintype.card V) ^ 2 := by
    calc
      (irreflArcFinset G).card ≤ (Finset.univ : Finset (V × V)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V * Fintype.card V := by simp [Fintype.card_prod]
      _ = (Fintype.card V) ^ 2 := (sq _).symm
  cases hn : Fintype.card V with
  | zero =>
    rw [hn] at harc
    simp at harc ⊢
    omega
  | succ k =>
    rw [hn] at harc
    rw [Nat.add_sub_cancel]
    have hsq : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
    omega

end Papers.arxiv_2508_20305
