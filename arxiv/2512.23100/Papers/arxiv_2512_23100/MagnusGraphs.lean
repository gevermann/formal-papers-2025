module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hwi Kim, "Phase Space Formulation of
   S-matrix", arXiv:2512.23100 (v1), https://arxiv.org/abs/2512.23100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2512_23100.LaurentIntertwiners

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort

/-!
# Magnus Graphs, Linear-Extension Freeing, and Classical Magnus Coefficients

Formalizes `\Secs{CEMAGNUS, QMU.MOYAL, QMU.WICK}` and Figs. `\ref{breakdown}`, `\ref{breakdownG}`
of Joon-Hwi Kim, *Phase Space Formulation of S-matrix* (`arXiv:2512.23100v1`), under standard Lean
axioms: Magnus graphs of the 0th, 1st, and 2nd kind (`Mag(n, ℓ)`, `Mag²(n, ℓ)`), primaries,
descendants, bicolorings, symmetry factors `σ(G)`, the linear-extension freeing theorem, Footnote 3
counterexample and sharp repair, and classical reduced Magnus coefficients `ω(G)` up to `n = 4`.

## Formalization Notes

Footnote 3 (`QEMAGNUS.tex:629-636`, `arXiv:2512.23100v1`) prints
`Θ(t₁, t₂) Θ(t₂, t₃) = Θ(t₁, t₂) Θ(t₂, t₃) + Θ(t₁, t₂) Θ(t₃, t₂)`, which fails at `(2, 0, 1)`
(`footnote3_heaviside_counterexample`). The sharp repair
`Θ(t₁, t₂) Θ(t₁, t₃) = Θ(t₁, t₂) Θ(t₂, t₃) + Θ(t₁, t₃) Θ(t₃, t₂)` for `t₂ ≠ t₃` is proved in
`heaviside_freeing_three_eq`, together with its symmetrized `1/2` average.
-/

public section

open scoped Nat

namespace Papers.arxiv_2512_23100

/-! ### Section 1: Magnus Graphs of the 0th, 1st, and 2nd Kind -/

section MagnusGraphDefs

/-- Magnus graph of the first kind (`Mag(n, ℓ)`): a connected acyclic digraph with positive edge
multiplicities supported exactly on its directed arcs. -/
structure MagnusGraph₁ (V : Type*) where
  /-- Time-ordering acyclic digraph (`→_T`). -/
  timeDir : Digraph V
  /-- Multiplicity of each directed edge (positive iff present in `timeDir`). -/
  mult : V → V → ℕ
  /-- The underlying undirected simple graph is connected (hence `V` is nonempty). -/
  connected : timeDir.toSimpleGraphInclusive.Connected
  /-- The time-ordering digraph is acyclic. -/
  acyclic : timeDir.IsAcyclic
  /-- Positive multiplicity characterizes adjacency in `timeDir`. -/
  mult_pos_iff : ∀ u v : V, 0 < mult u v ↔ timeDir.Adj u v

namespace MagnusGraph₁
variable {V : Type*}

@[ext] theorem ext {G₁ G₂ : MagnusGraph₁ V} (h : ∀ u v : V, G₁.mult u v = G₂.mult u v) : G₁ =
  G₂ := by
  have hm : G₁.mult = G₂.mult := funext fun u ↦ funext fun v ↦ h u v
  have hd : G₁.timeDir = G₂.timeDir := by ext u v; rw [← G₁.mult_pos_iff, ← G₂.mult_pos_iff, h]
  cases G₁; cases G₂; simp only [mk.injEq]; exact ⟨hd, hm⟩

private lemma mult_eq_zero_of_not_adj (G : MagnusGraph₁ V) {u v : V} (h : ¬ G.timeDir.Adj u v) :
    G.mult u v = 0 := Nat.eq_zero_of_not_pos fun hp ↦ h ((G.mult_pos_iff u v).mp hp)

/-- Transpose `Gᵀ` reversing all directed edges. -/
def transpose (G : MagnusGraph₁ V) : MagnusGraph₁ V :=
  ⟨G.timeDir.reverse, fun u v ↦ G.mult v u,
    by rw [Digraph.toSimpleGraphInclusive_reverse]; exact G.connected,
    G.acyclic.reverse, fun u v ↦ G.mult_pos_iff v u⟩

@[simp, grind =] theorem transpose_timeDir (G : MagnusGraph₁ V) :
    G.transpose.timeDir = G.timeDir.reverse := by rfl
@[simp, grind =] theorem transpose_mult (G : MagnusGraph₁ V) (u v : V) :
    G.transpose.mult u v = G.mult v u := by rfl
@[simp, grind =] theorem transpose_transpose (G : MagnusGraph₁ V) :
    G.transpose.transpose = G := by ext u v; rfl

/-- Total number of edges counted with multiplicity. -/
def totalEdges [Fintype V] (G : MagnusGraph₁ V) : ℕ := ∑ u : V, ∑ v : V, G.mult u v
/-- Loop order `ℓ(G) = E(G) + 1 - |V(G)|`. -/
def loopOrder [Fintype V] (G : MagnusGraph₁ V) : ℕ := G.totalEdges + 1 - Fintype.card V
/-- Primary (`Prim(n, ℓ)`): every present edge has multiplicity `1`. -/
def IsPrimary (G : MagnusGraph₁ V) : Prop := ∀ u v : V, G.timeDir.Adj u v → G.mult u v = 1
/-- Classical (`Mag(n, 0)`): zero loops and simple. -/
def IsClassical [Fintype V] (G : MagnusGraph₁ V) : Prop := G.loopOrder = 0 ∧ G.IsPrimary

/-- Collapse all positive edge multiplicities to `1`. -/
noncomputable def collapse (G : MagnusGraph₁ V) : MagnusGraph₁ V where
  timeDir := G.timeDir
  mult u v := by classical exact if G.timeDir.Adj u v then 1 else 0
  connected := G.connected
  acyclic := G.acyclic
  mult_pos_iff u v := by
    classical split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ Nat.one_pos⟩
    · exact ⟨fun h0 ↦ (Nat.lt_irrefl 0 h0).elim, fun ha ↦ (h ha).elim⟩

@[simp, grind =] theorem collapse_timeDir (G : MagnusGraph₁ V) :
    G.collapse.timeDir = G.timeDir := by rfl
theorem collapse_isPrimary (G : MagnusGraph₁ V) : G.collapse.IsPrimary := by
  intro u v huv; classical
  change (if G.timeDir.Adj u v then 1 else 0) = 1
  rw [collapse_timeDir] at huv; simp only [huv, ↓reduceIte]
@[simp, grind =] theorem collapse_collapse (G : MagnusGraph₁ V) :
    G.collapse.collapse = G.collapse := by ext u v; classical rfl

theorem collapse_eq_self_iff_isPrimary (G : MagnusGraph₁ V) : G.collapse = G ↔ G.IsPrimary := by
  refine ⟨fun h u v huv ↦ h ▸ G.collapse_isPrimary u v (h.symm ▸ huv), fun h ↦ ?_⟩
  ext u v; classical
  change (if G.timeDir.Adj u v then 1 else 0) = G.mult u v
  split_ifs with hadj
  · exact (h u v hadj).symm
  · exact (G.mult_eq_zero_of_not_adj hadj).symm

/-- `G ∈ Desc(G₀)`: `G₀` is primary with the same underlying directed edges as `G`. -/
def IsDescendantOf (G G₀ : MagnusGraph₁ V) : Prop := G₀.IsPrimary ∧ G.timeDir = G₀.timeDir

theorem isDescendantOf_iff_collapse (G G₀ : MagnusGraph₁ V) :
    G.IsDescendantOf G₀ ↔ G₀.IsPrimary ∧ G.collapse = G₀ := by
  refine ⟨fun ⟨hp, hd⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hc⟩ ↦ ⟨hp, by rw [← hc]; rfl⟩⟩
  ext u v; classical
  change (if G.timeDir.Adj u v then 1 else 0) = G₀.mult u v; rw [hd]
  split_ifs with hadj
  · exact (hp u v hadj).symm
  · exact (G₀.mult_eq_zero_of_not_adj hadj).symm

theorem isDescendantOf_collapse (G : MagnusGraph₁ V) : G.IsDescendantOf G.collapse :=
  ⟨G.collapse_isPrimary, rfl⟩
/-- Moyal-descendant: descendant whose present edge multiplicities are all odd. -/
def IsMoyalDescendantOf (G G₀ : MagnusGraph₁ V) : Prop :=
  G.IsDescendantOf G₀ ∧ ∀ u v : V, G.timeDir.Adj u v → Odd (G.mult u v)
/-- Trivial: descendant of a classical Magnus graph `G₀ ∈ Mag(n, 0)`. -/
def IsTrivial [Fintype V] (G : MagnusGraph₁ V) : Prop :=
  ∃ G₀ : MagnusGraph₁ V, G₀.IsClassical ∧ G.IsDescendantOf G₀

theorem isTrivial_iff_collapse_isClassical [Fintype V] (G : MagnusGraph₁ V) :
    G.IsTrivial ↔ G.collapse.IsClassical :=
  ⟨fun ⟨G₀, hcl, hd⟩ ↦ (((isDescendantOf_iff_collapse G G₀).mp hd).2 ▸ hcl),
    fun hcl ↦ ⟨G.collapse, hcl, G.isDescendantOf_collapse⟩⟩

/-- Automorphisms of `G ∈ Mag(n, ℓ)` preserving edge multiplicities. -/
def Aut (G : MagnusGraph₁ V) : Type _ :=
  {f : Equiv.Perm V // ∀ u v : V, G.mult (f u) (f v) = G.mult u v}
/-- Number of vertex automorphisms `|Aut(G)|`. -/
noncomputable def automorphismCount (G : MagnusGraph₁ V) : ℕ := Nat.card G.Aut
/-- Symmetry factor `σ(G) = |Aut(G)| · ∏_{u, v} (mult u v)!`. -/
noncomputable def symmetryFactor [Fintype V] (G : MagnusGraph₁ V) : ℕ :=
  G.automorphismCount * ∏ p : V × V, (G.mult p.1 p.2)!

theorem automorphismCount_pos [Finite V] (G : MagnusGraph₁ V) : 0 < G.automorphismCount := by
  have : Nonempty G.Aut := ⟨⟨Equiv.refl V, fun _ _ ↦ rfl⟩⟩
  have : Finite G.Aut := Subtype.finite
  exact Nat.card_pos
theorem symmetryFactor_pos [Fintype V] (G : MagnusGraph₁ V) : 0 < G.symmetryFactor :=
  Nat.mul_pos G.automorphismCount_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
theorem automorphismCount_transpose (G : MagnusGraph₁ V) :
    G.transpose.automorphismCount = G.automorphismCount :=
  Nat.card_congr ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun u v ↦ hf v u⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, fun u v ↦ hf v u⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem symmetryFactor_transpose [Fintype V] (G : MagnusGraph₁ V) :
    G.transpose.symmetryFactor = G.symmetryFactor := by
  unfold symmetryFactor; rw [automorphismCount_transpose]
  exact congrArg (G.automorphismCount * ·) (Fintype.prod_equiv (Equiv.prodComm V V) _ _ fun _ ↦ rfl)
end MagnusGraph₁

/-- Bichrome edge color: `red` when `→_T = +→_O`, `blue` when `→_T = -→_O`. -/
inductive EdgeColor where | red | blue deriving DecidableEq, Repr

instance : Fintype EdgeColor := ⟨{.red, .blue}, fun x ↦ by cases x <;> simp⟩

/-- Magnus graph of the second kind (`Mag²(n, ℓ)`): extends `MagnusGraph₁ V` with a second acyclic
orientation `opDir` (`→_O`) on the same underlying undirected edges. -/
structure MagnusGraph₂ (V : Type*) extends MagnusGraph₁ V where
  /-- Operator-ordering acyclic digraph (`→_O`). -/
  opDir : Digraph V
  /-- The operator-ordering digraph is acyclic. -/
  opDir_acyclic : opDir.IsAcyclic
  /-- Both orientations share the same underlying undirected simple graph. -/
  same_undirected : opDir.toSimpleGraphInclusive = timeDir.toSimpleGraphInclusive

namespace MagnusGraph₂
variable {V : Type*}

theorem same_undirected_iff (G : MagnusGraph₂ V) {u v : V} (hne : u ≠ v) :
    (G.timeDir.Adj u v ∨ G.timeDir.Adj v u) ↔ (G.opDir.Adj u v ∨ G.opDir.Adj v u) := by
  have h := congrArg (fun S : SimpleGraph V ↦ S.Adj u v) G.same_undirected
  simpa [Digraph.toSimpleGraphInclusive, hne] using h.symm

/-- Red edge (`→_T` and `→_O` agree). -/
def isRedEdge (G : MagnusGraph₂ V) (u v : V) : Prop := G.timeDir.Adj u v ∧ G.opDir.Adj u v
/-- Blue edge (`→_T` and `→_O` are opposite). -/
def isBlueEdge (G : MagnusGraph₂ V) (u v : V) : Prop := G.timeDir.Adj u v ∧ G.opDir.Adj v u

theorem adj_iff_isRedEdge_or_isBlueEdge (G : MagnusGraph₂ V) {u v : V} :
    G.timeDir.Adj u v ↔ G.isRedEdge u v ∨ G.isBlueEdge u v := by
  refine ⟨fun huv ↦ ?_, fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  rcases (G.same_undirected_iff (G.acyclic.isLoopless.ne_of_adj huv)).mp (Or.inl huv) with h | h
  · exact Or.inl ⟨huv, h⟩
  · exact Or.inr ⟨huv, h⟩

theorem not_isRedEdge_and_isBlueEdge (G : MagnusGraph₂ V) (u v : V) :
    ¬ (G.isRedEdge u v ∧ G.isBlueEdge u v) :=
  fun ⟨⟨_, huv⟩, ⟨_, hvu⟩⟩ ↦ G.opDir_acyclic.isOriented.not_adj_symm huv hvu

/-- Impossibility of mixed-color parallel edges (`\eqref{mcx1}`, `\eqref{mcx2}`). -/
theorem not_isAcyclic_of_mixed_parallel {opDir : Digraph V} {u v : V}
    (hred : opDir.Adj u v) (hblue : opDir.Adj v u) : ¬ opDir.IsAcyclic :=
  fun hacyc ↦ hacyc.isOriented.not_adj_symm hred hblue

/-- Bicoloring assigning `some .red`, `some .blue`, or `none` to each pair `(u, v)`. -/
noncomputable def bicoloring (G : MagnusGraph₂ V) (u v : V) : Option EdgeColor := by
  classical
  exact if G.isRedEdge u v then some .red
    else if G.isBlueEdge u v then some .blue else none
/-- Red number `n₊(G)`: count of simple edges where `→_T = +→_O`. -/
noncomputable def redCount [Fintype V] (G : MagnusGraph₂ V) : ℕ := by
  classical exact (Finset.univ.filter fun p : V × V ↦ G.isRedEdge p.1 p.2).card
/-- Blue number `n₋(G)`: count of simple edges where `→_T = -→_O`. -/
noncomputable def blueCount [Fintype V] (G : MagnusGraph₂ V) : ℕ := by
  classical exact (Finset.univ.filter fun p : V × V ↦ G.isBlueEdge p.1 p.2).card

theorem blueCount_def [Fintype V] (G : MagnusGraph₂ V) :
    G.blueCount =
      by classical exact (Finset.univ.filter fun p : V × V ↦ G.isBlueEdge p.1 p.2).card := by rfl

theorem redCount_add_blueCount [Fintype V] (G : MagnusGraph₂ V) :
    G.redCount + G.blueCount = G.timeDir.arcCount := by
  classical
  unfold redCount blueCount
  rw [← Finset.card_union_of_disjoint, Digraph.arcCount_def, Digraph.arcSet_def]
  · rw [Set.ncard_eq_toFinset_card']; congr 1; ext ⟨u, v⟩; simp [G.adj_iff_isRedEdge_or_isBlueEdge]
  · rw [Finset.disjoint_filter]
    exact fun ⟨u, v⟩ _ hr hb ↦ G.not_isRedEdge_and_isBlueEdge u v ⟨hr, hb⟩

/-- Monochrome red iff `→_O = →_T`. -/
def IsMonochromeRed (G : MagnusGraph₂ V) : Prop := G.opDir = G.timeDir
/-- Monochrome blue iff `→_O = (→_T)ᵀ`. -/
def IsMonochromeBlue (G : MagnusGraph₂ V) : Prop := G.opDir = G.timeDir.reverse
/-- Monochrome iff `→_O = ± →_T`. -/
def IsMonochrome (G : MagnusGraph₂ V) : Prop := G.IsMonochromeRed ∨ G.IsMonochromeBlue

theorem isMonochromeRed_iff_blueCount_eq_zero [Fintype V] (G : MagnusGraph₂ V) :
    G.IsMonochromeRed ↔ G.blueCount = 0 := by
  classical
  unfold IsMonochromeRed blueCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun heq ⟨u, v⟩ _ ⟨huv, hvu⟩ ↦ by
      rw [heq] at hvu; exact G.acyclic.isOriented.not_adj_symm huv hvu, fun hno ↦ ?_⟩
  ext u v; refine ⟨fun hop ↦ ?_, fun ht ↦ ?_⟩
  · rcases (G.same_undirected_iff (G.opDir_acyclic.isLoopless.ne_of_adj hop)).mpr (Or.inl hop)
      with h | h
    · exact h
    · exact (hno (Finset.mem_univ (v, u)) ⟨h, hop⟩).elim
  · rcases G.adj_iff_isRedEdge_or_isBlueEdge.mp ht with ⟨_, hop⟩ | hb
    · exact hop
    · exact (hno (Finset.mem_univ (u, v)) hb).elim

theorem isMonochromeBlue_iff_redCount_eq_zero [Fintype V] (G : MagnusGraph₂ V) :
    G.IsMonochromeBlue ↔ G.redCount = 0 := by
  classical
  unfold IsMonochromeBlue redCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun heq ⟨u, v⟩ _ ⟨huv, hop⟩ ↦ by
      rw [heq] at hop; exact G.acyclic.isOriented.not_adj_symm huv hop, fun hno ↦ ?_⟩
  ext u v; refine ⟨fun hop ↦ ?_, fun ht ↦ ?_⟩
  · rcases (G.same_undirected_iff (G.opDir_acyclic.isLoopless.ne_of_adj hop)).mpr (Or.inl hop)
      with h | h
    · exact (hno (Finset.mem_univ (u, v)) ⟨h, hop⟩).elim
    · exact h
  · rcases G.adj_iff_isRedEdge_or_isBlueEdge.mp ht with hr | ⟨_, hop⟩
    · exact (hno (Finset.mem_univ (v, u)) hr).elim
    · exact hop

/-- Primary of the second kind (`Prim²(n, ℓ)`). -/
def IsPrimary₂ (G : MagnusGraph₂ V) : Prop := G.toMagnusGraph₁.IsPrimary
/-- Descendant of `G₀ ∈ Prim²`. -/
def IsDescendantOf₂ (G G₀ : MagnusGraph₂ V) : Prop :=
  G₀.IsPrimary₂ ∧ G.timeDir = G₀.timeDir ∧ G.opDir = G₀.opDir
/-- Trivial in `Mag²`: descendant of a bicoloring of a classical Magnus graph. -/
def IsTrivial₂ [Fintype V] (G : MagnusGraph₂ V) : Prop :=
  ∃ G₀ : MagnusGraph₂ V, G₀.toMagnusGraph₁.IsClassical ∧ G.IsDescendantOf₂ G₀

theorem isTrivial₂_of_isClassical_of_isDescendantOf [Fintype V] {G₀ : MagnusGraph₁ V}
    {G : MagnusGraph₂ V} (h0 : G₀.IsClassical) (hdesc : G.toMagnusGraph₁.IsDescendantOf G₀) :
    G.IsTrivial₂ := by
  have htd : G.timeDir = G₀.timeDir := hdesc.2
  refine ⟨⟨G₀, G.opDir, G.opDir_acyclic, htd ▸ G.same_undirected⟩, h0, hdesc.1, htd, rfl⟩
/-- Automorphisms of `G ∈ Mag²(n, ℓ)` preserving both `mult` and `opDir`. -/
def Aut₂ (G : MagnusGraph₂ V) : Type _ :=
  {f : Equiv.Perm V // (∀ u v : V, G.mult (f u) (f v) = G.mult u v) ∧
    ∀ u v : V, G.opDir.Adj (f u) (f v) ↔ G.opDir.Adj u v}
/-- Symmetry factor `σ(G)` of a Magnus graph of the second kind. -/
noncomputable def symmetryFactor₂ [Fintype V] (G : MagnusGraph₂ V) : ℕ :=
  Nat.card G.Aut₂ * ∏ p : V × V, (G.mult p.1 p.2)!
end MagnusGraph₂
end MagnusGraphDefs

/-! ### Section 2: Concrete Magnus Graphs, Triangle Bicolorings, and Symmetry Factors -/

section ConcreteGraphs

private lemma isAcyclic_of_lt_nat {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ u v : V, D.Adj u v → f u < f v) : D.IsAcyclic := by
  have ht : ∀ {u v : V}, Relation.TransGen D.Adj u v → f u < f v := fun h ↦ by
    induction h with
    | single hadj => exact hf _ _ hadj
    | tail _ hadj ih => exact lt_trans ih (hf _ _ hadj)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (ht hv)

private lemma connected_of_dist3 {n : ℕ} [NeZero n] (m : Fin n → Fin n → ℕ)
    (h : ∀ v : Fin n, v = 0 ∨ (v ≠ 0 ∧ (0 < m v 0 ∨ 0 < m 0 v)) ∨
      (∃ w : Fin n, (v ≠ w ∧ (0 < m v w ∨ 0 < m w v)) ∧ (w ≠ 0 ∧ (0 < m w 0 ∨ 0 < m 0 w))) ∨
      (∃ w₁ w₂ : Fin n, (v ≠ w₁ ∧ (0 < m v w₁ ∨ 0 < m w₁ v)) ∧
        (w₁ ≠ w₂ ∧ (0 < m w₁ w₂ ∨ 0 < m w₂ w₁)) ∧ (w₂ ≠ 0 ∧ (0 < m w₂ 0 ∨ 0 < m 0 w₂)))) :
    (⟨fun a b ↦ 0 < m a b⟩ : Digraph (Fin n)).toSimpleGraphInclusive.Connected := by
  let S := (⟨fun a b ↦ 0 < m a b⟩ : Digraph (Fin n)).toSimpleGraphInclusive
  have h0 : ∀ v : Fin n, S.Reachable v 0 := fun v ↦ by
    rcases h v with rfl | h1 | ⟨w, h1, h2⟩ | ⟨w₁, w₂, h1, h2, h3⟩
    · exact .refl _
    · exact SimpleGraph.Adj.reachable h1
    · exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
    · exact (SimpleGraph.Adj.reachable h1).trans
        ((SimpleGraph.Adj.reachable h2).trans (SimpleGraph.Adj.reachable h3))
  exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).trans (h0 v).symm

private def mkFinMagnus {n : ℕ} (m : Fin n → Fin n → ℕ)
    (hc : (⟨fun a b ↦ 0 < m a b⟩ : Digraph (Fin n)).toSimpleGraphInclusive.Connected)
    (ha : (⟨fun a b ↦ 0 < m a b⟩ : Digraph (Fin n)).IsAcyclic) : MagnusGraph₁ (Fin n) :=
  ⟨⟨fun a b ↦ 0 < m a b⟩, m, hc, ha, fun _ _ ↦ Iff.rfl⟩

private def perms3 : Finset (Fin 3 × Fin 3 × Fin 3) :=
  {(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)}
private def perms4 : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  {(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
   (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
   (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
   (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)}
private def eval3 {α : Type*} (t : α × α × α) : Fin 3 → α
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
private def eval4 {α : Type*} (t : α × α × α × α) : Fin 4 → α
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2
private def fun3Equiv (α : Type*) : (Fin 3 → α) ≃ α × α × α :=
  ⟨fun f ↦ (f 0, f 1, f 2), eval3, fun _ ↦ funext fun x ↦ by fin_cases x <;> rfl, fun _ ↦ rfl⟩
private def fun4Equiv (α : Type*) : (Fin 4 → α) ≃ α × α × α × α :=
  ⟨fun f ↦ (f 0, f 1, f 2, f 3), eval4, fun _ ↦ funext fun x ↦ by fin_cases x <;> rfl, fun _ ↦ rfl⟩

private lemma card_subtype_coe_finset {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] : Nat.card {t : S // P t.1} = (S.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)

private noncomputable def perm3Equiv : Equiv.Perm (Fin 3) ≃ perms3 :=
  Equiv.ofBijective (fun f ↦ ⟨(f 0, f 1, f 2),
      (show ∀ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c → (a, b, c) ∈ perms3 by decide) _ _ _
        ⟨f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide)⟩⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun f g h ↦ ?_, by rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_coe]; decide⟩
    have hv := Prod.mk.inj (congrArg Subtype.val h); have hv2 := Prod.mk.inj hv.2
    exact Equiv.ext fun | 0 => hv.1 | 1 => hv2.1 | 2 => hv2.2

private noncomputable def perm4Equiv : Equiv.Perm (Fin 4) ≃ perms4 :=
  Equiv.ofBijective (fun f ↦ ⟨(f 0, f 1, f 2, f 3),
      (show ∀ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d →
          (a, b, c, d) ∈ perms4 by decide) _ _ _ _
        ⟨f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
         f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide)⟩⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun f g h ↦ ?_, by rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_coe]; decide⟩
    have hv := Prod.mk.inj (congrArg Subtype.val h)
    have hv2 := Prod.mk.inj hv.2; have hv3 := Prod.mk.inj hv2.2
    exact Equiv.ext fun | 0 => hv.1 | 1 => hv2.1 | 2 => hv3.1 | 3 => hv3.2

private lemma card_perm3_subtype (P : Fin 3 × Fin 3 × Fin 3 → Prop) [DecidablePred P] :
    Nat.card {f : Equiv.Perm (Fin 3) // P (f 0, f 1, f 2)} = (perms3.filter P).card :=
  (Nat.card_congr (@Equiv.subtypeEquiv _ _ _ (fun t : perms3 ↦ P t.1) perm3Equiv
    fun _ ↦ Iff.rfl)).trans (card_subtype_coe_finset perms3 P)

private lemma card_perm4_subtype (P : Fin 4 × Fin 4 × Fin 4 × Fin 4 → Prop) [DecidablePred P] :
    Nat.card {f : Equiv.Perm (Fin 4) // P (f 0, f 1, f 2, f 3)} = (perms4.filter P).card :=
  (Nat.card_congr (@Equiv.subtypeEquiv _ _ _ (fun t : perms4 ↦ P t.1) perm4Equiv
    fun _ ↦ Iff.rfl)).trans (card_subtype_coe_finset perms4 P)

private lemma autCount_fin3_eq (G : MagnusGraph₁ (Fin 3)) (m : Fin 3 → Fin 3 → ℕ)
    (hm : ∀ u v, G.mult u v = m u v) : G.automorphismCount =
      (perms3.filter fun t ↦ ∀ u v : Fin 3, m (eval3 t u) (eval3 t v) = m u v).card := by
  rw [← card_perm3_subtype]; unfold MagnusGraph₁.automorphismCount MagnusGraph₁.Aut
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ by
    have he : ∀ x : Fin 3, eval3 (f 0, f 1, f 2) x = f x := fun x ↦ by fin_cases x <;> rfl
    simp [hm, he])

private lemma autCount_fin4_eq (G : MagnusGraph₁ (Fin 4)) (m : Fin 4 → Fin 4 → ℕ)
    (hm : ∀ u v, G.mult u v = m u v) : G.automorphismCount =
      (perms4.filter fun t ↦ ∀ u v : Fin 4, m (eval4 t u) (eval4 t v) = m u v).card := by
  rw [← card_perm4_subtype]; unfold MagnusGraph₁.automorphismCount MagnusGraph₁.Aut
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ by
    have he : ∀ x : Fin 4, eval4 (f 0, f 1, f 2, f 3) x = f x := fun x ↦ by fin_cases x <;> rfl
    simp [hm, he])

/-- Classical 1-vertex Magnus graph `F₁`. -/
def graphF1 : MagnusGraph₁ (Fin 1) :=
  mkFinMagnus (fun _ _ ↦ 0) (connected_of_dist3 _ (by decide))
    (isAcyclic_of_lt_nat Fin.val (by decide))
/-- Classical 2-vertex Magnus graph `F₂` (`0 → 1`). -/
def graphF2 : MagnusGraph₁ (Fin 2) :=
  mkFinMagnus (fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0) (connected_of_dist3 _ (by decide))
    (isAcyclic_of_lt_nat Fin.val (by decide))
/-- Classical 3-vertex chain `F₃L` (`0 → 1 → 2`). -/
def graphF3L : MagnusGraph₁ (Fin 3) :=
  mkFinMagnus (fun u v ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 1 else 0)
    (connected_of_dist3 _ (by decide)) (isAcyclic_of_lt_nat Fin.val (by decide))
/-- Classical 3-vertex V-graph `F₃V` (`1 → 0`, `2 → 0`). -/
def graphF3V : MagnusGraph₁ (Fin 3) :=
  mkFinMagnus (fun u v ↦ if (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) then 1 else 0)
    (connected_of_dist3 _ (by decide)) (isAcyclic_of_lt_nat (fun x : Fin 3 ↦ 3 - x.val) (by decide))
/-- Classical 3-vertex reversed V-graph `F₃Vr` (`0 → 1`, `0 → 2`), transpose of `F₃V`. -/
def graphF3Vr : MagnusGraph₁ (Fin 3) := graphF3V.transpose

/-- 3-vertex triangle `MTabc`: `0 → 1` (`b`), `1 → 2` (`a`), `0 → 2` (`c`). -/
def graphMTabc (a b c : ℕ) (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : MagnusGraph₁ (Fin 3) :=
  mkFinMagnus (fun u v ↦ if u = 0 ∧ v = 1 then b else if u = 1 ∧ v = 2 then a
      else if u = 0 ∧ v = 2 then c else 0)
    (connected_of_dist3 _ fun v ↦ by
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨by decide, Or.inr (by simpa using hb)⟩)
      · exact Or.inr (Or.inl ⟨by decide, Or.inr (by simpa using hc)⟩))
    (isAcyclic_of_lt_nat Fin.val fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all)

/-- 2-loop triangle `MO = MTabc(1, 1, 2)`. -/
def graphMO : MagnusGraph₁ (Fin 3) := graphMTabc 1 1 2 Nat.one_pos Nat.one_pos (by decide)
/-- 2-loop triangle `MR12 = MTabc(1, 2, 1)`. -/
def graphMR12 : MagnusGraph₁ (Fin 3) := graphMTabc 1 2 1 Nat.one_pos (by decide) Nat.one_pos
/-- 2-loop triangle `MR21 = MTabc(2, 1, 1)`. -/
def graphMR21 : MagnusGraph₁ (Fin 3) := graphMTabc 2 1 1 (by decide) Nat.one_pos Nat.one_pos

/-- Classical 4-vertex chain `F₄L` (`0 → 1 → 2 → 3`). -/
def graphF4L : MagnusGraph₁ (Fin 4) :=
  mkFinMagnus (fun u v ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then 1 else 0)
    (connected_of_dist3 _ (by decide)) (isAcyclic_of_lt_nat Fin.val (by decide))
/-- Classical 4-vertex star `F₄Bt` (`1 → 0`, `2 → 0`, `3 → 0`). -/
def graphF4Bt : MagnusGraph₁ (Fin 4) :=
  mkFinMagnus (fun u v ↦ if (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) then 1 else 0)
    (connected_of_dist3 _ (by decide)) (isAcyclic_of_lt_nat (fun x : Fin 4 ↦ 4 - x.val) (by decide))
/-- Classical 4-vertex bent chain `F₄Lb` (`3 → 2 → 0 ← 1`). -/
def graphF4Lb : MagnusGraph₁ (Fin 4) :=
  mkFinMagnus (fun u v ↦ if (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 0) then 1 else 0)
    (connected_of_dist3 _ (by decide)) (isAcyclic_of_lt_nat (fun x : Fin 4 ↦ 4 - x.val) (by decide))
/-- Classical 4-vertex alternating zigzag `F₄Lz` (`0 ← 1 → 2 ← 3`). -/
def graphF4Lz : MagnusGraph₁ (Fin 4) :=
  mkFinMagnus (fun u v ↦ if (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2) then 1 else 0)
    (connected_of_dist3 _ (by decide))
    (isAcyclic_of_lt_nat (fun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1) (by decide))
/-- Classical 4-vertex Y-branch `F₄B` (`1 → 0`, `2 → 0`, `0 → 3`). -/
def graphF4B : MagnusGraph₁ (Fin 4) :=
  mkFinMagnus (fun u v ↦ if (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) then 1 else 0)
    (connected_of_dist3 _ (by decide))
    (isAcyclic_of_lt_nat (fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3) (by decide))

theorem symmetryFactor_graphF1 : graphF1.symmetryFactor = 1 := by
  unfold MagnusGraph₁.symmetryFactor MagnusGraph₁.automorphismCount MagnusGraph₁.Aut
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
theorem symmetryFactor_graphF2 : graphF2.symmetryFactor = 1 := by
  unfold MagnusGraph₁.symmetryFactor MagnusGraph₁.automorphismCount MagnusGraph₁.Aut
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
theorem symmetryFactor_graphF3L : graphF3L.symmetryFactor = 1 := by
  unfold MagnusGraph₁.symmetryFactor; rw [autCount_fin3_eq graphF3L _ (fun _ _ ↦ rfl)]; decide
theorem symmetryFactor_graphF3V : graphF3V.symmetryFactor = 2 := by
  unfold MagnusGraph₁.symmetryFactor; rw [autCount_fin3_eq graphF3V _ (fun _ _ ↦ rfl)]; decide
theorem symmetryFactor_graphF3Vr : graphF3Vr.symmetryFactor = 2 := by
  rw [graphF3Vr, MagnusGraph₁.symmetryFactor_transpose, symmetryFactor_graphF3V]

/-- General symmetry factor of the 3-vertex triangle `MTabc`: `σ(MTabc) = a! · b! · c!`. -/
theorem symmetryFactor_graphMTabc (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (graphMTabc a b c ha hb hc).symmetryFactor = a ! * b ! * c ! := by
  have haut : (graphMTabc a b c ha hb hc).automorphismCount = 1 := by
    unfold MagnusGraph₁.automorphismCount MagnusGraph₁.Aut
    have : Unique {f : Equiv.Perm (Fin 3) //
        ∀ u v, (graphMTabc a b c ha hb hc).mult (f u) (f v) =
          (graphMTabc a b c ha hb hc).mult u v} :=
      ⟨⟨Equiv.refl _, fun _ _ ↦ rfl⟩, fun ⟨f, hf⟩ ↦ by
        have h01 : 0 < (graphMTabc a b c ha hb hc).mult (f 0) (f 1) := by
          rw [hf 0 1]; simpa [graphMTabc, mkFinMagnus] using hb
        have h12 : 0 < (graphMTabc a b c ha hb hc).mult (f 1) (f 2) := by
          rw [hf 1 2]; simpa [graphMTabc, mkFinMagnus] using ha
        have hlt01 : (f 0).val < (f 1).val := by
          generalize f 0 = x at h01; generalize f 1 = y at h01
          fin_cases x <;> fin_cases y <;> simp_all [graphMTabc, mkFinMagnus]
        have hlt12 : (f 1).val < (f 2).val := by
          generalize f 1 = x at h12; generalize f 2 = y at h12
          fin_cases x <;> fin_cases y <;> simp_all [graphMTabc, mkFinMagnus]
        exact Subtype.ext (Equiv.ext fun
          | 0 => Fin.ext (by simp only [Equiv.refl_apply]; omega)
          | 1 => Fin.ext (by simp only [Equiv.refl_apply]; omega)
          | 2 => Fin.ext (by simp only [Equiv.refl_apply]; omega))⟩
    exact Nat.card_unique
  unfold MagnusGraph₁.symmetryFactor; rw [haut, one_mul, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, graphMTabc, mkFinMagnus, Nat.factorial_zero, mul_one, one_mul,
    ↓reduceIte, Fin.reduceEq, and_false, false_and, and_self]; ring

theorem symmetryFactor_graphMO : graphMO.symmetryFactor = 2 := by
  simpa [graphMO] using symmetryFactor_graphMTabc 1 1 2 Nat.one_pos Nat.one_pos (by decide)
theorem symmetryFactor_graphMR12 : graphMR12.symmetryFactor = 2 := by
  simpa [graphMR12] using symmetryFactor_graphMTabc 1 2 1 Nat.one_pos (by decide) Nat.one_pos
theorem symmetryFactor_graphMR21 : graphMR21.symmetryFactor = 2 := by
  simpa [graphMR21] using symmetryFactor_graphMTabc 2 1 1 (by decide) Nat.one_pos Nat.one_pos
theorem symmetryFactor_graphF4L : graphF4L.symmetryFactor = 1 := by
  unfold MagnusGraph₁.symmetryFactor; rw [autCount_fin4_eq graphF4L _ (fun _ _ ↦ rfl)]; decide
theorem symmetryFactor_graphF4Bt : graphF4Bt.symmetryFactor = 6 := by
  unfold MagnusGraph₁.symmetryFactor; rw [autCount_fin4_eq graphF4Bt _ (fun _ _ ↦ rfl)]; decide
theorem symmetryFactor_graphF4Lb : graphF4Lb.symmetryFactor = 1 := by
  unfold MagnusGraph₁.symmetryFactor; rw [autCount_fin4_eq graphF4Lb _ (fun _ _ ↦ rfl)]; decide
theorem symmetryFactor_graphF4Lz : graphF4Lz.symmetryFactor = 1 := by
  unfold MagnusGraph₁.symmetryFactor; rw [autCount_fin4_eq graphF4Lz _ (fun _ _ ↦ rfl)]; decide
theorem symmetryFactor_graphF4B : graphF4B.symmetryFactor = 2 := by
  unfold MagnusGraph₁.symmetryFactor; rw [autCount_fin4_eq graphF4B _ (fun _ _ ↦ rfl)]; decide

/-- Operator-ordering digraph `→_O` on the 3-vertex triangle (`b`: `0 → 1`, `a`: `1 → 2`,
`c`: `0 → 2`) induced by edge colors `(c_a, c_b, c_c)`. -/
def triangleOpDir (c_a c_b c_c : EdgeColor) : Digraph (Fin 3) where
  Adj u v :=
    (u = 1 ∧ v = 2 ∧ c_a = .red) ∨ (u = 2 ∧ v = 1 ∧ c_a = .blue) ∨
    (u = 0 ∧ v = 1 ∧ c_b = .red) ∨ (u = 1 ∧ v = 0 ∧ c_b = .blue) ∨
    (u = 0 ∧ v = 2 ∧ c_c = .red) ∨ (u = 2 ∧ v = 0 ∧ c_c = .blue)

private lemma triangleOpDir_acyc (a b c : EdgeColor) (f : Fin 3 → ℕ)
    (hf : ∀ u v : Fin 3, ((u = 1 ∧ v = 2 ∧ a = .red) ∨ (u = 2 ∧ v = 1 ∧ a = .blue) ∨
      (u = 0 ∧ v = 1 ∧ b = .red) ∨ (u = 1 ∧ v = 0 ∧ b = .blue) ∨
      (u = 0 ∧ v = 2 ∧ c = .red) ∨ (u = 2 ∧ v = 0 ∧ c = .blue)) → f u < f v) :
    (triangleOpDir a b c).IsAcyclic := isAcyclic_of_lt_nat f hf

theorem not_isAcyclic_triangleOpDir_tabcX : ¬ (triangleOpDir .red .red .blue).IsAcyclic := by
  intro h
  have h01 : (triangleOpDir .red .red .blue).Adj 0 1 := by simp [triangleOpDir]
  have h12 : (triangleOpDir .red .red .blue).Adj 1 2 := by simp [triangleOpDir]
  have h20 : (triangleOpDir .red .red .blue).Adj 2 0 := by simp [triangleOpDir]
  exact h 0 (((Relation.TransGen.single h01).tail h12).tail h20)

theorem not_isAcyclic_triangleOpDir_tabcXm : ¬ (triangleOpDir .blue .blue .red).IsAcyclic := by
  intro h
  have h02 : (triangleOpDir .blue .blue .red).Adj 0 2 := by simp [triangleOpDir]
  have h21 : (triangleOpDir .blue .blue .red).Adj 2 1 := by simp [triangleOpDir]
  have h10 : (triangleOpDir .blue .blue .red).Adj 1 0 := by simp [triangleOpDir]
  exact h 0 (((Relation.TransGen.single h02).tail h21).tail h10)

theorem triangleOpDir_isAcyclic_iff (c_a c_b c_c : EdgeColor) :
    (triangleOpDir c_a c_b c_c).IsAcyclic ↔
      (c_a, c_b, c_c) ≠ (.red, .red, .blue) ∧ (c_a, c_b, c_c) ≠ (.blue, .blue, .red) := by
  cases c_a <;> cases c_b <;> cases c_c
  · exact ⟨fun _ ↦ by decide, fun _ ↦ triangleOpDir_acyc _ _ _ Fin.val (by decide)⟩
  · exact ⟨fun h ↦ (not_isAcyclic_triangleOpDir_tabcX h).elim, fun h ↦ (h.1 rfl).elim⟩
  · exact ⟨fun _ ↦ by decide,
      fun _ ↦ triangleOpDir_acyc _ _ _ (fun | 0 => 1 | 1 => 0 | 2 => 2) (by decide)⟩
  · exact ⟨fun _ ↦ by decide,
      fun _ ↦ triangleOpDir_acyc _ _ _ (fun | 0 => 2 | 1 => 0 | 2 => 1) (by decide)⟩
  · exact ⟨fun _ ↦ by decide,
      fun _ ↦ triangleOpDir_acyc _ _ _ (fun | 0 => 0 | 1 => 2 | 2 => 1) (by decide)⟩
  · exact ⟨fun _ ↦ by decide,
      fun _ ↦ triangleOpDir_acyc _ _ _ (fun | 0 => 1 | 1 => 2 | 2 => 0) (by decide)⟩
  · exact ⟨fun h ↦ (not_isAcyclic_triangleOpDir_tabcXm h).elim, fun h ↦ (h.2 rfl).elim⟩
  · exact ⟨fun _ ↦ by decide,
      fun _ ↦ triangleOpDir_acyc _ _ _ (fun x : Fin 3 ↦ 3 - x.val) (by decide)⟩

/-- Exactly `6` of the `8` bicolorings of the 3-vertex triangle give an acyclic `→_O`. -/
theorem card_valid_triangle_colorings :
    Nat.card {c : EdgeColor × EdgeColor × EdgeColor //
      (triangleOpDir c.1 c.2.1 c.2.2).IsAcyclic} = 6 := by
  have hiff : ∀ c : EdgeColor × EdgeColor × EdgeColor,
      (triangleOpDir c.1 c.2.1 c.2.2).IsAcyclic ↔
        (c.1, c.2.1, c.2.2) ≠ (.red, .red, .blue) ∧ (c.1, c.2.1, c.2.2) ≠ (.blue, .blue, .red) :=
    fun c ↦ triangleOpDir_isAcyclic_iff c.1 c.2.1 c.2.2
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

end ConcreteGraphs

/-! ### Section 3: Linear-Extension Freeing Theorem and Footnote 3 Repair -/

section FreeingTheorem
variable {P : Type*}

/-- Strict poset cone `{t : P → ℝ | ∀ x < y, t x < t y}`. -/
def posetCone [PartialOrder P] : Set (P → ℝ) := {t : P → ℝ | ∀ x y : P, x < y → t x < t y}
/-- Strict ordered simplex `{t : P → ℝ | ∀ i < j, t (e i) < t (e j)}`. -/
def orderedSimplex {n : ℕ} (e : Fin n ≃ P) : Set (P → ℝ) :=
  {t : P → ℝ | ∀ i j : Fin n, i < j → t (e i) < t (e j)}
/-- Null set of time ties `{t : P → ℝ | ∃ x ≠ y, t x = t y}`. -/
def tieSet (P : Type*) : Set (P → ℝ) := {t : P → ℝ | ∃ x y : P, x ≠ y ∧ t x = t y}

theorem orderedSimplex_subset_posetCone [PartialOrder P] {n : ℕ} {e : Fin n ≃ P}
    (he : e.IsLinearExtension) : orderedSimplex e ⊆ posetCone (P := P) :=
  fun _ ht _ _ hxy ↦ by simpa using ht _ _ (he.symm_lt_of_lt hxy)

theorem orderedSimplex_pairwiseDisjoint {n : ℕ} :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n ≃ P)) (fun e ↦ orderedSimplex e) := by
  intro e₁ _ e₂ _ hne; change Disjoint (orderedSimplex e₁) (orderedSimplex e₂)
  rw [Set.disjoint_left]; intro t ht₁ ht₂; apply hne
  have hsm : StrictMono (e₁.symm ∘ e₂) := fun i j hij ↦
    (show StrictMono (t ∘ e₁) from fun _ _ h ↦ ht₁ _ _ h).lt_iff_lt.mp (by simpa using ht₂ i j hij)
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    have hge : ∀ i : Fin (m + 1), i.val ≤ ((e₁.symm ∘ e₂) i).val := fun i ↦ by
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hsm Fin.castSucc_lt_succ))
    have hsum : ∑ i : Fin (m + 1), ((e₁.symm ∘ e₂) i).val = ∑ i : Fin (m + 1), i.val := by
      simpa [Function.comp_apply] using Fintype.sum_equiv (e₂.trans e₁.symm)
        (fun i : Fin (m + 1) ↦ ((e₁.symm ∘ e₂) i).val) (fun i : Fin (m + 1) ↦ i.val) (fun _ ↦ rfl)
    ext i
    have heq : (e₁.symm ∘ e₂) i = i := Fin.ext <| by
      by_contra hne'
      exact (ne_of_lt (Finset.sum_lt_sum (fun j _ ↦ hge j)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hge i) (Ne.symm hne')⟩)) hsum.symm
    simpa using congrArg e₁ heq.symm

/-- Linear-extension freeing theorem (`\Sec{FREEING}`): away from ties, the strict poset cone is
the disjoint union of the `Order.linearExtensionCount P` ordered simplices. -/
theorem posetCone_sdiff_tieSet_eq_iUnion [PartialOrder P] [Fintype P] :
    posetCone (P := P) \ tieSet P =
      ⋃ e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}, orderedSimplex e.1 := by
  classical ext t; simp only [Set.mem_sdiff, Set.mem_iUnion]; constructor
  · rintro ⟨htcone, hntie⟩
    have hinj : Function.Injective t := fun x y hxy ↦ by
      by_contra hne; exact hntie ⟨x, y, hne, hxy⟩
    let S : Finset ℝ := Finset.univ.image t
    let emb : Fin (Fintype.card P) ≃o S :=
      S.orderIsoOfFin (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ])
    let toS : P ≃ S := Equiv.ofBijective
      (fun x ↦ ⟨t x, Finset.mem_image_of_mem t (Finset.mem_univ x)⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, hr⟩ ↦ by
        rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩⟩
    let e : Fin (Fintype.card P) ≃ P := emb.toEquiv.trans toS.symm
    have hte : ∀ i, t (e i) = (emb i).1 := fun i ↦ congrArg Subtype.val (toS.apply_symm_apply _)
    refine ⟨⟨e, (Equiv.isLinearExtension_iff_lt).mpr fun i j hij ↦
      emb.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by rw [← hte i, ← hte j]; exact htcone _ _ hij))⟩,
      fun i j hij ↦ by rw [hte i, hte j]; exact emb.strictMono hij⟩
  · rintro ⟨⟨e, he⟩, ht⟩
    refine ⟨orderedSimplex_subset_posetCone he ht, fun ⟨x, y, hne, hxy⟩ ↦ ?_⟩
    rcases lt_or_gt_of_ne (fun h ↦ hne (e.symm.injective h)) with hlt | hgt
    · have := ht _ _ hlt; simp [hxy] at this
    · have := ht _ _ hgt; simp [hxy] at this

/-- Partial order on `V` induced by reachability in an acyclic digraph `D`. -/
@[instance_reducible]
def reachPartialOrder {V : Type*} (D : Digraph V) (hD : D.IsAcyclic) : PartialOrder V where
  le := Relation.ReflTransGen D.Adj
  le_refl _ := .refl
  le_trans _ _ _ := .trans
  le_antisymm _ _ huv hvu := hD.eq_of_reflTransGen huv hvu

/-- Freeing factor of a finite acyclic digraph `D`: `Order.linearExtensionCount` of its poset. -/
noncomputable def freeingFactor {V : Type*} [Fintype V] (D : Digraph V) (hD : D.IsAcyclic) : ℕ :=
  @Order.linearExtensionCount V (reachPartialOrder D hD).toPreorder _

private lemma isLinearExtension_reach_iff {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) (e : Fin (Fintype.card V) ≃ V) :
    @Equiv.IsLinearExtension _ _ _ (reachPartialOrder D hD).toLE e ↔
      ∀ u v : V, D.Adj u v → e.symm u < e.symm v := by
  let _ : PartialOrder V := reachPartialOrder D hD
  rw [Equiv.isLinearExtension_iff_monotone_symm]
  refine ⟨fun hm u v huv ↦ lt_of_le_of_ne (hm (Relation.ReflTransGen.single huv))
    (fun h ↦ hD.isLoopless.ne_of_adj huv (e.symm.injective h)), fun hadj x y hxy ↦ ?_⟩
  induction hxy with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans ih (le_of_lt (hadj _ _ hs))

private lemma freeingFactor_fin_perm_eq {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsAcyclic)
    (p : Fin n → Fin n → Bool) (hp : ∀ u v, D.Adj u v ↔ p u v = true) :
    freeingFactor D hD =
      Nat.card {f : Equiv.Perm (Fin n) // ∀ u v : Fin n, p u v = true → f u < f v} := by
  unfold freeingFactor
  rw [@Order.linearExtensionCount_eq_natCard (Fin n) (reachPartialOrder D hD).toPreorder _]
  let c : (Fin (Fintype.card (Fin n)) ≃ Fin n) ≃ Equiv.Perm (Fin n) :=
    ⟨fun e ↦ ((finCongr (Fintype.card_fin n)).symm.trans e).symm,
     fun f ↦ (finCongr (Fintype.card_fin n)).trans f.symm,
     fun _ ↦ Equiv.ext fun _ ↦ by simp, fun _ ↦ Equiv.ext fun _ ↦ by simp⟩
  refine Nat.card_congr (Equiv.subtypeEquiv c fun e ↦ ?_)
  rw [isLinearExtension_reach_iff hD e]
  simp only [c, hp]
  exact ⟨fun h u v huv ↦ by simpa using h u v huv, fun h u v huv ↦ by simpa using h u v huv⟩

private lemma freeingFactor_fin3_eq {D : Digraph (Fin 3)} (hD : D.IsAcyclic)
    (p : Fin 3 → Fin 3 → Bool) (hp : ∀ u v, D.Adj u v ↔ p u v = true) :
    freeingFactor D hD =
      (perms3.filter fun t ↦ ∀ u v : Fin 3, p u v = true → eval3 t u < eval3 t v).card := by
  rw [freeingFactor_fin_perm_eq hD p hp, ← card_perm3_subtype]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ by
    have he : ∀ x : Fin 3, eval3 (f 0, f 1, f 2) x = f x := fun x ↦ by fin_cases x <;> rfl
    simp only [he])

private lemma freeingFactor_fin4_eq {D : Digraph (Fin 4)} (hD : D.IsAcyclic)
    (p : Fin 4 → Fin 4 → Bool) (hp : ∀ u v, D.Adj u v ↔ p u v = true) :
    freeingFactor D hD =
      (perms4.filter fun t ↦ ∀ u v : Fin 4, p u v = true → eval4 t u < eval4 t v).card := by
  rw [freeingFactor_fin_perm_eq hD p hp, ← card_perm4_subtype]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ by
    have he : ∀ x : Fin 4, eval4 (f 0, f 1, f 2, f 3) x = f x := fun x ↦ by fin_cases x <;> rfl
    simp only [he])

/-- V-graph freeing factor (`\eqref{graphical.freeing.3V}`): `F₃V` has `2` linear extensions. -/
theorem freeingFactor_graphF3V : freeingFactor graphF3V.timeDir graphF3V.acyclic = 2 := by
  rw [freeingFactor_fin3_eq graphF3V.acyclic
    (fun u v ↦ decide ((u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0)))
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [graphF3V, mkFinMagnus])]; decide

/-- Heaviside step function `Θ(x, y)` (`\eqref{heaviside}`). -/
noncomputable def heaviside (x y : ℝ) : ℝ := if x > y then 1 else 0

theorem heaviside_def (x y : ℝ) : heaviside x y = if x > y then 1 else 0 := by rfl

/-- Counterexample refuting Footnote 3 (`QEMAGNUS.tex:629-636`) at `(2, 0, 1)`. -/
theorem footnote3_heaviside_counterexample :
    ¬ ∀ t₁ t₂ t₃ : ℝ,
      heaviside t₁ t₂ * heaviside t₂ t₃ =
        heaviside t₁ t₂ * heaviside t₂ t₃ + heaviside t₁ t₂ * heaviside t₃ t₂ := by
  intro h; have hb := h 2 0 1; unfold heaviside at hb; norm_num at hb

/-- Sharp repair of Footnote 3 for `t₂ ≠ t₃`. -/
theorem heaviside_freeing_three_eq {t₁ t₂ t₃ : ℝ} (hne : t₂ ≠ t₃) :
    heaviside t₁ t₂ * heaviside t₁ t₃ =
      heaviside t₁ t₂ * heaviside t₂ t₃ + heaviside t₁ t₃ * heaviside t₃ t₂ := by
  unfold heaviside
  rcases lt_or_gt_of_ne hne with h23 | h32
  · have hnot : ¬ (t₂ > t₃) := not_lt_of_gt h23
    by_cases h13 : t₁ > t₃
    · simp [lt_trans h23 h13, h13, hnot, h23]
    · simp [h13, hnot]
  · have hnot : ¬ (t₃ > t₂) := not_lt_of_gt h32
    by_cases h12 : t₁ > t₂
    · simp [h12, lt_trans h32 h12, hnot, h32]
    · simp [h12, hnot]

/-- Symmetrized `1/2` freeing average for a symmetric integrand away from `t₂ = t₃`. -/
theorem heaviside_freeing_three_symm_avg (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ t₁ t₂ t₃ : ℝ, F t₁ t₂ t₃ = F t₁ t₃ t₂) {t₁ t₂ t₃ : ℝ} (hne : t₂ ≠ t₃) :
    (1 / 2 : ℝ) * (heaviside t₁ t₂ * heaviside t₂ t₃ * F t₁ t₂ t₃ +
        heaviside t₁ t₃ * heaviside t₃ t₂ * F t₁ t₃ t₂) =
      (1 / 2 : ℝ) * (heaviside t₁ t₂ * heaviside t₁ t₃ * F t₁ t₂ t₃) := by
  rw [← hF t₁ t₂ t₃, ← add_mul, ← heaviside_freeing_three_eq hne]

end FreeingTheorem

/-! ### Section 4: Classical Magnus Coefficients `ω(G)` and `μ(G)` -/

section ClassicalMagnusCoefficients

/-- Number of weakly order-preserving surjections `f : V ↠ Fin k` respecting `D`. -/
noncomputable def weakSurjCount {V : Type*} (D : Digraph V) (k : ℕ) : ℕ :=
  Nat.card {f : V → Fin k // Function.Surjective f ∧ ∀ u v : V, D.Adj u v → f u ≤ f v}

/-- Reduced classical Magnus coefficient `ω(G)` (`\eqref{omega}`, Murua / Kim–Lee formula). -/
noncomputable def magnusReducedCoeff {V : Type*} [Fintype V] (G : MagnusGraph₁ V) : ℚ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card V),
    ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (weakSurjCount G.timeDir k : ℚ)

/-- Classical Magnus coefficient `μ(G) = ω(G) / σ(G)` (`\eqref{omega}`). -/
noncomputable def magnusCoeff {V : Type*} [Fintype V] (G : MagnusGraph₁ V) : ℚ :=
  magnusReducedCoeff G / (G.symmetryFactor : ℚ)

theorem magnusReducedCoeff_eq_mul_symmetryFactor {V : Type*} [Fintype V] (G : MagnusGraph₁ V) :
    magnusReducedCoeff G = magnusCoeff G * (G.symmetryFactor : ℚ) := by
  unfold magnusCoeff
  exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (ne_of_gt G.symmetryFactor_pos))).symm

theorem weakSurjCount_iso {V W : Type*} {D : Digraph V} {E : Digraph W}
    (e : D.Iso E) (k : ℕ) : weakSurjCount D k = weakSurjCount E k :=
  Nat.card_congr
    ⟨fun ⟨f, hs, hm⟩ ↦ ⟨f ∘ e.symm, hs.comp e.symm.surjective, fun _ _ h ↦
        hm _ _ (e.symm.map_rel_iff.mpr h)⟩,
     fun ⟨g, hs, hm⟩ ↦ ⟨g ∘ e, hs.comp e.surjective, fun _ _ h ↦ hm _ _ (e.map_rel_iff.mpr h)⟩,
     fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ by simp),
     fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ by simp)⟩

theorem weakSurjCount_reverse {V : Type*} (D : Digraph V) (k : ℕ) :
    weakSurjCount D.reverse k = weakSurjCount D k :=
  Nat.card_congr
    ⟨fun ⟨f, hs, hm⟩ ↦ ⟨fun v ↦ (f v).rev, Fin.rev_surjective.comp hs,
        fun u v h ↦ Fin.rev_le_rev.mpr (hm v u h)⟩,
     fun ⟨f, hs, hm⟩ ↦ ⟨fun v ↦ (f v).rev, Fin.rev_surjective.comp hs,
        fun u v h ↦ Fin.rev_le_rev.mpr (hm v u h)⟩,
     fun ⟨f, _, _⟩ ↦ Subtype.ext (funext fun x ↦ Fin.rev_rev (f x)),
     fun ⟨f, _, _⟩ ↦ Subtype.ext (funext fun x ↦ Fin.rev_rev (f x))⟩

/-- `ℤ₂` transpose invariance: `ω(Gᵀ) = ω(G)` (`\Sec{CMU}`). -/
theorem magnusReducedCoeff_reverse {V : Type*} [Fintype V] (G : MagnusGraph₁ V) :
    magnusReducedCoeff G.transpose = magnusReducedCoeff G := by
  unfold magnusReducedCoeff; simp only [MagnusGraph₁.transpose_timeDir, weakSurjCount_reverse]

/-- `ℤ₂` transpose invariance: `μ(Gᵀ) = μ(G)` (`\Sec{CMU}`). -/
theorem magnusCoeff_reverse {V : Type*} [Fintype V] (G : MagnusGraph₁ V) :
    magnusCoeff G.transpose = magnusCoeff G := by
  unfold magnusCoeff; rw [magnusReducedCoeff_reverse, MagnusGraph₁.symmetryFactor_transpose]

/-- At `k = |V|`, `weakSurjCount D |V|` coincides with `freeingFactor D`. -/
theorem weakSurjCount_card_eq_freeingFactor {V : Type*} [Fintype V] (D : Digraph V)
    (hD : D.IsAcyclic) : weakSurjCount D (Fintype.card V) = freeingFactor D hD := by
  unfold weakSurjCount freeingFactor
  rw [@Order.linearExtensionCount_eq_natCard V (reachPartialOrder D hD).toPreorder _]
  have hbij : ∀ f : V → Fin (Fintype.card V), Function.Surjective f → Function.Bijective f :=
    fun f hs ↦ (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs, by rw [Fintype.card_fin]⟩
  refine Nat.card_congr
    ⟨fun ⟨f, hs, hm⟩ ↦ ⟨(Equiv.ofBijective f (hbij f hs)).symm,
        (isLinearExtension_reach_iff hD _).mpr fun u v huv ↦
          lt_of_le_of_ne (hm u v huv) ((hbij f hs).1.ne (hD.isLoopless.ne_of_adj huv))⟩,
     fun ⟨e, he⟩ ↦ ⟨e.symm, e.symm.surjective, fun u v huv ↦
        le_of_lt ((isLinearExtension_reach_iff hD e).mp he u v huv)⟩,
     fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl),
     fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ by simp)⟩

private lemma weakSurjCount_one {V : Type*} [Nonempty V] (D : Digraph V) :
    weakSurjCount D 1 = 1 := by
  unfold weakSurjCount
  have : Unique {f : V → Fin 1 // Function.Surjective f ∧ ∀ u v : V, D.Adj u v → f u ≤ f v} :=
    ⟨⟨fun _ ↦ 0, fun _ ↦ ⟨Classical.arbitrary V, Subsingleton.elim _ _⟩, fun _ _ _ ↦ le_rfl⟩,
     fun ⟨_, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩
  exact Nat.card_unique

private lemma weakSurjCount_fin3_eq {D : Digraph (Fin 3)} {k : ℕ}
    (p : Fin 3 → Fin 3 → Bool) (hp : ∀ u v, D.Adj u v ↔ p u v = true) :
    weakSurjCount D k = (Finset.univ.filter fun t : Fin k × Fin k × Fin k ↦
      (∀ y : Fin k, y = t.1 ∨ y = t.2.1 ∨ y = t.2.2) ∧
      (∀ u v : Fin 3, p u v = true → eval3 t u ≤ eval3 t v)).card := by
  unfold weakSurjCount
  let q : Fin k × Fin k × Fin k → Prop := fun t ↦
    (∀ y : Fin k, y = t.1 ∨ y = t.2.1 ∨ y = t.2.2) ∧
    (∀ u v : Fin 3, p u v = true → eval3 t u ≤ eval3 t v)
  refine (Nat.card_congr (@Equiv.subtypeEquiv _ _ _ q (fun3Equiv (Fin k)) fun f ↦ ?_)).trans
    (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype])
  have he : ∀ x : Fin 3, eval3 (f 0, f 1, f 2) x = f x := fun x ↦ by fin_cases x <;> rfl
  change (Function.Surjective f ∧ ∀ u v : Fin 3, D.Adj u v → f u ≤ f v) ↔
    (∀ y : Fin k, y = f 0 ∨ y = f 1 ∨ y = f 2) ∧
    ∀ u v : Fin 3, p u v = true → eval3 (f 0, f 1, f 2) u ≤ eval3 (f 0, f 1, f 2) v
  refine and_congr ?_ (by simp only [he, hp])
  exact ⟨fun h y ↦ let ⟨x, hx⟩ := h y; by fin_cases x <;> simp [← hx],
    fun h y ↦ by rcases h y with rfl | rfl | rfl
                 · exact ⟨0, rfl⟩
                 · exact ⟨1, rfl⟩
                 · exact ⟨2, rfl⟩⟩

private lemma weakSurjCount_fin4_eq {D : Digraph (Fin 4)} {k : ℕ}
    (p : Fin 4 → Fin 4 → Bool) (hp : ∀ u v, D.Adj u v ↔ p u v = true) :
    weakSurjCount D k = (Finset.univ.filter fun t : Fin k × Fin k × Fin k × Fin k ↦
      (∀ y : Fin k, y = t.1 ∨ y = t.2.1 ∨ y = t.2.2.1 ∨ y = t.2.2.2) ∧
      (∀ u v : Fin 4, p u v = true → eval4 t u ≤ eval4 t v)).card := by
  unfold weakSurjCount
  let q : Fin k × Fin k × Fin k × Fin k → Prop := fun t ↦
    (∀ y : Fin k, y = t.1 ∨ y = t.2.1 ∨ y = t.2.2.1 ∨ y = t.2.2.2) ∧
    (∀ u v : Fin 4, p u v = true → eval4 t u ≤ eval4 t v)
  refine (Nat.card_congr (@Equiv.subtypeEquiv _ _ _ q (fun4Equiv (Fin k)) fun f ↦ ?_)).trans
    (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype])
  have he : ∀ x : Fin 4, eval4 (f 0, f 1, f 2, f 3) x = f x := fun x ↦ by fin_cases x <;> rfl
  change (Function.Surjective f ∧ ∀ u v : Fin 4, D.Adj u v → f u ≤ f v) ↔
    (∀ y : Fin k, y = f 0 ∨ y = f 1 ∨ y = f 2 ∨ y = f 3) ∧
    ∀ u v : Fin 4, p u v = true → eval4 (f 0, f 1, f 2, f 3) u ≤ eval4 (f 0, f 1, f 2, f 3) v
  refine and_congr ?_ (by simp only [he, hp])
  exact ⟨fun h y ↦ let ⟨x, hx⟩ := h y; by fin_cases x <;> simp [← hx],
    fun h y ↦ by rcases h y with rfl | rfl | rfl | rfl
                 · exact ⟨0, rfl⟩
                 · exact ⟨1, rfl⟩
                 · exact ⟨2, rfl⟩
                 · exact ⟨3, rfl⟩⟩

private lemma magnusReducedCoeff_fin3_eval (G : MagnusGraph₁ (Fin 3))
    (p : Fin 3 → Fin 3 → Bool) (hp : ∀ u v, G.timeDir.Adj u v ↔ p u v = true) (w2 w3 : ℕ)
    (hw2 : (Finset.univ.filter fun t : Fin 2 × Fin 2 × Fin 2 ↦
      (∀ y : Fin 2, y = t.1 ∨ y = t.2.1 ∨ y = t.2.2) ∧
      (∀ u v : Fin 3, p u v = true → eval3 t u ≤ eval3 t v)).card = w2)
    (hw3 : (perms3.filter fun t ↦
      ∀ u v : Fin 3, p u v = true → eval3 t u < eval3 t v).card = w3) :
    magnusReducedCoeff G = 1 - (w2 : ℚ) / 2 + (w3 : ℚ) / 3 := by
  unfold magnusReducedCoeff
  rw [Fintype.card_fin, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have h3 : weakSurjCount G.timeDir 3 = freeingFactor G.timeDir G.acyclic := by
    simpa only [Fintype.card_fin] using weakSurjCount_card_eq_freeingFactor G.timeDir G.acyclic
  rw [weakSurjCount_one, weakSurjCount_fin3_eq p hp, hw2, h3,
    freeingFactor_fin3_eq G.acyclic p hp, hw3]; norm_num; ring

private lemma magnusReducedCoeff_fin4_eval (G : MagnusGraph₁ (Fin 4))
    (p : Fin 4 → Fin 4 → Bool) (hp : ∀ u v, G.timeDir.Adj u v ↔ p u v = true) (w2 w3 w4 : ℕ)
    (hw2 : (Finset.univ.filter fun t : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦
      (∀ y : Fin 2, y = t.1 ∨ y = t.2.1 ∨ y = t.2.2.1 ∨ y = t.2.2.2) ∧
      (∀ u v : Fin 4, p u v = true → eval4 t u ≤ eval4 t v)).card = w2)
    (hw3 : (Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 × Fin 3 ↦
      (∀ y : Fin 3, y = t.1 ∨ y = t.2.1 ∨ y = t.2.2.1 ∨ y = t.2.2.2) ∧
      (∀ u v : Fin 4, p u v = true → eval4 t u ≤ eval4 t v)).card = w3)
    (hw4 : (perms4.filter fun t ↦
      ∀ u v : Fin 4, p u v = true → eval4 t u < eval4 t v).card = w4) :
    magnusReducedCoeff G = 1 - (w2 : ℚ) / 2 + (w3 : ℚ) / 3 - (w4 : ℚ) / 4 := by
  unfold magnusReducedCoeff
  rw [Fintype.card_fin, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  have h4 : weakSurjCount G.timeDir 4 = freeingFactor G.timeDir G.acyclic := by
    simpa only [Fintype.card_fin] using weakSurjCount_card_eq_freeingFactor G.timeDir G.acyclic
  rw [weakSurjCount_one, weakSurjCount_fin4_eq p hp, hw2, weakSurjCount_fin4_eq p hp, hw3, h4,
    freeingFactor_fin4_eq G.acyclic p hp, hw4]; norm_num; ring

theorem magnusReducedCoeff_graphF1 : magnusReducedCoeff graphF1 = 1 := by
  unfold magnusReducedCoeff
  rw [Fintype.card_fin, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton,
    weakSurjCount_one]; norm_num

theorem magnusReducedCoeff_graphF2 : magnusReducedCoeff graphF2 = 1 / 2 := by
  unfold magnusReducedCoeff
  rw [Fintype.card_fin, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    weakSurjCount_one]
  have hw2 : weakSurjCount graphF2.timeDir 2 = 1 := by
    unfold weakSurjCount
    have : Unique {f : Fin 2 → Fin 2 //
        Function.Surjective f ∧ ∀ u v : Fin 2, graphF2.timeDir.Adj u v → f u ≤ f v} :=
      ⟨⟨id, Function.surjective_id, fun u v h ↦ by
          fin_cases u <;> fin_cases v <;> simp_all [graphF2, mkFinMagnus]⟩,
       fun ⟨f, hs, hm⟩ ↦ by
          have h01 : f 0 ≤ f 1 := hm 0 1 (by simp [graphF2, mkFinMagnus])
          have hne : f 0 ≠ f 1 := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs, rfl⟩).1.ne
            (by decide)
          have h0 : f 0 = 0 := Fin.ext (by omega)
          have h1 : f 1 = 1 := Fin.ext (by omega)
          exact Subtype.ext (funext fun | 0 => h0 | 1 => h1)⟩
    exact Nat.card_unique
  rw [hw2]; norm_num

theorem magnusReducedCoeff_graphF3L : magnusReducedCoeff graphF3L = 1 / 3 := by
  rw [magnusReducedCoeff_fin3_eval graphF3L (fun u v ↦ decide ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)))
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [graphF3L, mkFinMagnus])
    2 1 (by decide) (by decide)]; norm_num

theorem magnusReducedCoeff_graphF3V : magnusReducedCoeff graphF3V = 1 / 6 := by
  rw [magnusReducedCoeff_fin3_eval graphF3V (fun u v ↦ decide ((u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0)))
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [graphF3V, mkFinMagnus])
    3 2 (by decide) (by decide)]; norm_num

theorem magnusReducedCoeff_graphF3Vr : magnusReducedCoeff graphF3Vr = 1 / 6 := by
  rw [graphF3Vr, magnusReducedCoeff_reverse, magnusReducedCoeff_graphF3V]

theorem magnusReducedCoeff_graphF4L : magnusReducedCoeff graphF4L = 1 / 4 := by
  rw [magnusReducedCoeff_fin4_eval graphF4L
    (fun u v ↦ decide ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)))
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [graphF4L, mkFinMagnus])
    3 3 1 (by decide) (by decide) (by decide)]; norm_num

theorem magnusReducedCoeff_graphF4Bt : magnusReducedCoeff graphF4Bt = 0 := by
  rw [magnusReducedCoeff_fin4_eval graphF4Bt
    (fun u v ↦ decide ((u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0)))
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [graphF4Bt, mkFinMagnus])
    7 12 6 (by decide) (by decide) (by decide)]; norm_num

theorem magnusReducedCoeff_graphF4Lb : magnusReducedCoeff graphF4Lb = 1 / 12 := by
  rw [magnusReducedCoeff_fin4_eval graphF4Lb
    (fun u v ↦ decide ((u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 0)))
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [graphF4Lb, mkFinMagnus])
    5 7 3 (by decide) (by decide) (by decide)]; norm_num

theorem magnusReducedCoeff_graphF4Lz : magnusReducedCoeff graphF4Lz = 1 / 12 := by
  rw [magnusReducedCoeff_fin4_eval graphF4Lz
    (fun u v ↦ decide ((u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2)))
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [graphF4Lz, mkFinMagnus])
    6 10 5 (by decide) (by decide) (by decide)]; norm_num

theorem magnusReducedCoeff_graphF4B : magnusReducedCoeff graphF4B = 1 / 6 := by
  rw [magnusReducedCoeff_fin4_eval graphF4B
    (fun u v ↦ decide ((u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3)))
    (fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [graphF4B, mkFinMagnus])
    4 5 2 (by decide) (by decide) (by decide)]; norm_num

theorem magnusCoeff_graphF1 : magnusCoeff graphF1 = 1 := by
  rw [magnusCoeff, magnusReducedCoeff_graphF1, symmetryFactor_graphF1]; norm_num
theorem magnusCoeff_graphF2 : magnusCoeff graphF2 = 1 / 2 := by
  rw [magnusCoeff, magnusReducedCoeff_graphF2, symmetryFactor_graphF2]; norm_num
theorem magnusCoeff_graphF3L : magnusCoeff graphF3L = 1 / 3 := by
  rw [magnusCoeff, magnusReducedCoeff_graphF3L, symmetryFactor_graphF3L]; norm_num
theorem magnusCoeff_graphF3V : magnusCoeff graphF3V = 1 / 12 := by
  rw [magnusCoeff, magnusReducedCoeff_graphF3V, symmetryFactor_graphF3V]; norm_num
theorem magnusCoeff_graphF3Vr : magnusCoeff graphF3Vr = 1 / 12 := by
  rw [magnusCoeff, magnusReducedCoeff_graphF3Vr, symmetryFactor_graphF3Vr]; norm_num

end ClassicalMagnusCoefficients

end Papers.arxiv_2512_23100
