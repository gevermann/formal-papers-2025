module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi

/-!
# Downward Closed Graphs, Rightmost Neighbors, and Connectedness

This module formalizes downward closed directed graphs (`DCGraph N`) on `Fin N` (`arXiv:2504.00301`)
under standard Lean axioms, together with their nesting poset of directed edges, Stanley bounded
lattice structure, rightmost-neighbor order isomorphism, vertex truncation, and underlying
simple-graph connectedness:

1. **Directed edge poset (`DirectedEdge N`)**: pairs `(i, j)` on `Fin N` with `i < j`, ordered by
   nesting `e' ≤ e ↔ e.src ≤ e'.src ∧ e'.dst ≤ e.dst`.
2. **Downward closed graphs (`DCGraph N`)**: finite downward closed edge sets forming the Stanley
   bounded lattice (`⊥ = DCGraph.empty N`, `⊤ = DCGraph.complete N`, and `DCGraph.line N`).
3. **Rightmost-neighbor encoding**: `DCGraph.rightEnd` ($b_G(i)$), `DCGraph.ofRightEnd`,
   `dcGraphOrderIsoRightEnd`, `DCGraph.prevRightEnd` ($b_G(i - 1)$ with $b_G(0) = 1$), and vertex
   truncation `DCGraph.restrictInit`.
4. **Simple-graph connectedness**: `DCGraph.toSimpleGraph`, `DCGraph.IsConnected`,
   `DCGraph.firstFixedRightEnd`, and `DCGraph.zeroComponent`.

## Main declarations

- `Papers.arxiv_2504_00301.DirectedEdge`, `Papers.arxiv_2504_00301.DCGraph`
- `Papers.arxiv_2504_00301.DCGraph.empty`, `Papers.arxiv_2504_00301.DCGraph.complete`,
  `Papers.arxiv_2504_00301.DCGraph.line`
- `Papers.arxiv_2504_00301.DCGraph.rightEnd`, `Papers.arxiv_2504_00301.DCGraph.ofRightEnd`,
  `Papers.arxiv_2504_00301.dcGraphOrderIsoRightEnd`,
  `Papers.arxiv_2504_00301.DCGraph.prevRightEnd`,
  `Papers.arxiv_2504_00301.DCGraph.restrictInit`
- `Papers.arxiv_2504_00301.DCGraph.toSimpleGraph`,
  `Papers.arxiv_2504_00301.DCGraph.IsConnected`,
  `Papers.arxiv_2504_00301.DCGraph.firstFixedRightEnd`,
  `Papers.arxiv_2504_00301.DCGraph.zeroComponent`

## Source correspondence

- `main.tex`:
  - `\label{subsec:LBMproperties}` (lines 197–210, 230, 253): `DirectedEdge`, `DCGraph`,
    `DCGraph.rightEnd`, `DCGraph.prevRightEnd`, `dcGraphOrderIsoRightEnd`,
    `DCGraph.toSimpleGraph`, `DCGraph.IsConnected`, `DCGraph.zeroComponent`.
  - `\label{ex:completespeed}`, `\label{theorem:nonemptiness}` (lines
    998–1016, 1100): `DCGraph.complete`, `DCGraph.line`, `DCGraph.restrictInit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

/-! ### 1. Directed edge poset -/

/-- A directed edge `(i, j)` on `Fin N` with `i < j`, representing an element of $E_N$. -/
@[ext]
structure DirectedEdge (N : ℕ) where
  /-- Source vertex `i` of `(i, j)`. -/
  src : Fin N
  /-- Destination vertex `j` of `(i, j)`. -/
  dst : Fin N
  /-- Strict vertex order `src < dst`. -/
  src_lt_dst : src < dst

namespace DirectedEdge

section Basic

variable {N : ℕ}

/-- Construct a directed edge `(i, j)` on `Fin N` from `h : i < j`. -/
def mk' (i j : Fin N) (h : i < j) : DirectedEdge N := ⟨i, j, h⟩

/-- Definitional unfolding of `DirectedEdge.mk'`. -/
theorem mk'_def (i j : Fin N) (h : i < j) : mk' i j h = ⟨i, j, h⟩ := by rfl

/-- Source and destination of a directed edge are distinct. -/
theorem src_ne_dst (e : DirectedEdge N) : e.src ≠ e.dst := e.src_lt_dst.ne

@[simp, grind =]
theorem src_mk' (i j : Fin N) (h : i < j) : (mk' i j h).src = i := by rfl

@[simp, grind =]
theorem dst_mk' (i j : Fin N) (h : i < j) : (mk' i j h).dst = j := by rfl

@[simp, grind =]
theorem mk'_src_dst (e : DirectedEdge N) : mk' e.src e.dst e.src_lt_dst = e := by
  cases e; rfl

@[simp, grind =]
theorem mk'_inj {i₁ j₁ i₂ j₂ : Fin N} {h₁ : i₁ < j₁} {h₂ : i₂ < j₂} :
    mk' i₁ j₁ h₁ = mk' i₂ j₂ h₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ ⟨congrArg src h, congrArg dst h⟩, fun ⟨hi, hj⟩ ↦ DirectedEdge.ext hi hj⟩

/-- Decidable equality on `DirectedEdge N`. -/
instance instDecidableEq : DecidableEq (DirectedEdge N) :=
  fun e₁ e₂ ↦
    decidable_of_iff (e₁.src = e₂.src ∧ e₁.dst = e₂.dst)
      ⟨fun ⟨h₁, h₂⟩ ↦ DirectedEdge.ext h₁ h₂, fun h ↦ ⟨congrArg src h, congrArg dst h⟩⟩

/-- Finite enumeration of `DirectedEdge N` via `{ p : Fin N × Fin N // p.1 < p.2 }`. -/
instance instFintype : Fintype (DirectedEdge N) :=
  Fintype.ofEquiv { p : Fin N × Fin N // p.1 < p.2 }
    { toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i, j, h⟩
      invFun := fun e ↦ ⟨(e.src, e.dst), e.src_lt_dst⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Embed a directed edge on `Fin N` into `DirectedEdge (N + 1)` via `Fin.castSucc`. -/
def castSucc (e : DirectedEdge N) : DirectedEdge (N + 1) :=
  mk' e.src.castSucc e.dst.castSucc (Fin.castSucc_lt_castSucc_iff.mpr e.src_lt_dst)

/-- Definitional unfolding of `DirectedEdge.castSucc`. -/
theorem castSucc_def (e : DirectedEdge N) :
    e.castSucc =
      mk' e.src.castSucc e.dst.castSucc (Fin.castSucc_lt_castSucc_iff.mpr e.src_lt_dst) := by rfl

@[simp, grind =]
theorem src_castSucc (e : DirectedEdge N) : e.castSucc.src = e.src.castSucc := by rfl

@[simp, grind =]
theorem dst_castSucc (e : DirectedEdge N) : e.castSucc.dst = e.dst.castSucc := by rfl

@[simp, grind =]
theorem castSucc_inj {e₁ e₂ : DirectedEdge N} : e₁.castSucc = e₂.castSucc ↔ e₁ = e₂ :=
  ⟨fun h ↦ DirectedEdge.ext (Fin.castSucc_inj.mp (congrArg src h))
      (Fin.castSucc_inj.mp (congrArg dst h)),
    congrArg castSucc⟩

end Basic

/-- Nesting partial order on `DirectedEdge N`: `e' ≤ e` iff `e.src ≤ e'.src ∧ e'.dst ≤ e.dst`,
so `(i', j')` is nested inside `(i, j)` (`i ≤ i' < j' ≤ j`). -/
instance instPartialOrder (N : ℕ) : PartialOrder (DirectedEdge N) where
  le e' e := e.src ≤ e'.src ∧ e'.dst ≤ e.dst
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ :=
    DirectedEdge.ext (le_antisymm h₂.1 h₁.1) (le_antisymm h₁.2 h₂.2)

@[simp, grind =]
theorem le_iff {N : ℕ} {e' e : DirectedEdge N} :
    e' ≤ e ↔ e.src ≤ e'.src ∧ e'.dst ≤ e.dst := by rfl

@[simp, grind =]
theorem lt_iff {N : ℕ} {e' e : DirectedEdge N} :
    e' < e ↔ (e.src ≤ e'.src ∧ e'.dst ≤ e.dst) ∧ (e.src < e'.src ∨ e'.dst < e.dst) := by
  rw [lt_iff_le_not_ge, le_iff, le_iff, not_and_or, not_le, not_le]

/-- Decidable nesting relation `≤` on `DirectedEdge N`. -/
instance instDecidableLE (N : ℕ) : DecidableLE (DirectedEdge N) :=
  fun e' e ↦ decidable_of_iff (e.src ≤ e'.src ∧ e'.dst ≤ e.dst) le_iff.symm

/-- Decidable strict nesting relation `<` on `DirectedEdge N`. -/
instance instDecidableLT (N : ℕ) : DecidableLT (DirectedEdge N) :=
  fun e' e ↦
    decidable_of_iff
      ((e.src ≤ e'.src ∧ e'.dst ≤ e.dst) ∧ (e.src < e'.src ∨ e'.dst < e.dst)) lt_iff.symm

end DirectedEdge

/-! ### 2. Downward closed graphs and the Stanley lattice -/

/-- A downward closed graph (`DCGraph N`) on vertex set `Fin N` is a finite set of directed edges
closed downward under the nesting order on `DirectedEdge N`. -/
@[ext]
structure DCGraph (N : ℕ) where
  /-- The finite set of directed edges of the graph. -/
  edges : Finset (DirectedEdge N)
  /-- Downward closure under the nesting order: if `e' ≤ e` and `e ∈ edges`, then `e' ∈ edges`. -/
  lower' : ∀ ⦃e e' : DirectedEdge N⦄, e' ≤ e → e ∈ edges → e' ∈ edges

namespace DCGraph

section Basic

variable {N : ℕ}

/-- Decidable equality on `DCGraph N` induced by equality of edge sets. -/
instance instDecidableEq : DecidableEq (DCGraph N) :=
  fun G₁ G₂ ↦ decidable_of_iff (G₁.edges = G₂.edges) DCGraph.ext_iff.symm

/-- Finite enumeration of `DCGraph N` as downward closed subsets of `DirectedEdge N`. -/
instance instFintype : Fintype (DCGraph N) :=
  Fintype.ofEquiv
    { s : Finset (DirectedEdge N) // ∀ e ∈ s, ∀ e' : DirectedEdge N, e' ≤ e → e' ∈ s }
    { toFun := fun ⟨s, hs⟩ ↦ ⟨s, fun e e' hle he ↦ hs e he e' hle⟩
      invFun := fun G ↦ ⟨G.edges, fun _ he _ hle ↦ G.lower' hle he⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

@[simp, grind =]
theorem edges_inj {G₁ G₂ : DCGraph N} : G₁.edges = G₂.edges ↔ G₁ = G₂ := DCGraph.ext_iff.symm

/-- Directed adjacency relation of `G`: `G.adj i j` holds iff `i < j` and `(i, j) ∈ G.edges`. -/
def adj (G : DCGraph N) (i j : Fin N) : Prop :=
  ∃ h : i < j, DirectedEdge.mk' i j h ∈ G.edges

/-- Definitional unfolding of `DCGraph.adj`. -/
theorem adj_def (G : DCGraph N) (i j : Fin N) :
    G.adj i j = ∃ h : i < j, DirectedEdge.mk' i j h ∈ G.edges := by rfl

/-- Characterization of directed adjacency `G.adj i j` via membership in `G.edges`. -/
theorem adj_iff {G : DCGraph N} {i j : Fin N} :
    G.adj i j ↔ ∃ h : i < j, DirectedEdge.mk' i j h ∈ G.edges := by rfl

/-- Decidability of directed adjacency `G.adj`. -/
instance instDecidableRelAdj (G : DCGraph N) : DecidableRel G.adj :=
  fun i j ↦
    if h : i < j then
      decidable_of_iff (DirectedEdge.mk' i j h ∈ G.edges)
        ⟨fun hm ↦ adj_iff.mpr ⟨h, hm⟩, fun hadj ↦ (adj_iff.mp hadj).2⟩
    else isFalse fun hadj ↦ h (adj_iff.mp hadj).1

/-- Membership of `DirectedEdge.mk' i j h` in `G.edges` is equivalent to `G.adj i j`. -/
theorem mk'_mem_edges_iff {G : DCGraph N} {i j : Fin N} (h : i < j) :
    DirectedEdge.mk' i j h ∈ G.edges ↔ G.adj i j :=
  ⟨fun hm ↦ ⟨h, hm⟩, fun ⟨_, hm⟩ ↦ hm⟩

/-- Membership of `e` in `G.edges` is equivalent to `G.adj e.src e.dst`. -/
theorem mem_edges_iff_adj {G : DCGraph N} {e : DirectedEdge N} :
    e ∈ G.edges ↔ G.adj e.src e.dst := by
  rw [← mk'_mem_edges_iff e.src_lt_dst, DirectedEdge.mk'_src_dst]

/-- Directed adjacency implies `i < j`. -/
theorem adj_lt {G : DCGraph N} {i j : Fin N} (h : G.adj i j) : i < j := h.1

@[simp]
theorem not_adj_of_ge {G : DCGraph N} {i j : Fin N} (h : j ≤ i) : ¬ G.adj i j :=
  fun hadj ↦ (not_lt_of_ge h) hadj.1

/-- A downward closed graph has no self-loops (`¬ G.adj i i`). -/
theorem not_adj_self (G : DCGraph N) (i : Fin N) : ¬ G.adj i i := not_adj_of_ge le_rfl

/-- Nesting monotonicity of adjacency: if `i ≤ i' < j' ≤ j` and `G.adj i j`, then `G.adj i' j'`. -/
theorem adj_mono_nested {G : DCGraph N} {i i' j' j : Fin N}
    (hi : i ≤ i') (hij' : i' < j') (hj : j' ≤ j) (hadj : G.adj i j) : G.adj i' j' := by
  rcases hadj with ⟨hij, he⟩
  exact ⟨hij', G.lower' (e := DirectedEdge.mk' i j hij) (e' := DirectedEdge.mk' i' j' hij')
    (DirectedEdge.le_iff.mpr ⟨hi, hj⟩) he⟩

end Basic

/-! #### Stanley partial order, lattice, and special graphs -/

/-- Stanley partial order on `DCGraph N` given by inclusion of edge sets. -/
instance instPartialOrder (N : ℕ) : PartialOrder (DCGraph N) where
  le G₁ G₂ := G₁.edges ⊆ G₂.edges
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁ h₂ := DCGraph.ext (Finset.Subset.antisymm h₁ h₂)

/-- `G₁ ≤ G₂` in the Stanley order iff `G₁.edges ⊆ G₂.edges`. -/
theorem le_iff_edges_subset {N : ℕ} {G₁ G₂ : DCGraph N} :
    G₁ ≤ G₂ ↔ G₁.edges ⊆ G₂.edges := by rfl

/-- `G₁ < G₂` in the Stanley order iff `G₁.edges ⊂ G₂.edges`. -/
theorem lt_iff_edges_ssubset {N : ℕ} {G₁ G₂ : DCGraph N} :
    G₁ < G₂ ↔ G₁.edges ⊂ G₂.edges := by
  rw [lt_iff_le_and_ne, le_iff_edges_subset, ne_eq, ← edges_inj, Finset.ssubset_iff_subset_ne]

@[simp, grind =]
theorem edges_subset_edges {N : ℕ} {G₁ G₂ : DCGraph N} :
    G₁.edges ⊆ G₂.edges ↔ G₁ ≤ G₂ := by rfl

@[simp, grind =]
theorem edges_ssubset_edges {N : ℕ} {G₁ G₂ : DCGraph N} :
    G₁.edges ⊂ G₂.edges ↔ G₁ < G₂ := lt_iff_edges_ssubset.symm

/-- Decidable Stanley partial order on `DCGraph N`. -/
instance instDecidableLE (N : ℕ) : DecidableLE (DCGraph N) :=
  fun G₁ G₂ ↦ decidable_of_iff (G₁.edges ⊆ G₂.edges) edges_subset_edges

/-- Decidable strict Stanley order on `DCGraph N`. -/
instance instDecidableLT (N : ℕ) : DecidableLT (DCGraph N) :=
  fun G₁ G₂ ↦ decidable_of_iff (G₁.edges ⊂ G₂.edges) edges_ssubset_edges

/-- Stanley lattice structure on `DCGraph N`, with union as join and intersection as meet. -/
instance instLattice (N : ℕ) : Lattice (DCGraph N) where
  sup G₁ G₂ :=
    { edges := G₁.edges ∪ G₂.edges
      lower' := fun _ _ hle he ↦ by
        rcases Finset.mem_union.mp he with h₁ | h₂
        · exact Finset.mem_union_left _ (G₁.lower' hle h₁)
        · exact Finset.mem_union_right _ (G₂.lower' hle h₂) }
  le_sup_left _ _ := le_iff_edges_subset.mpr Finset.subset_union_left
  le_sup_right _ _ := le_iff_edges_subset.mpr Finset.subset_union_right
  sup_le _ _ _ h₁ h₂ := le_iff_edges_subset.mpr (Finset.union_subset h₁ h₂)
  inf G₁ G₂ :=
    { edges := G₁.edges ∩ G₂.edges
      lower' := fun _ _ hle he ↦ by
        rcases Finset.mem_inter.mp he with ⟨h₁, h₂⟩
        exact Finset.mem_inter.mpr ⟨G₁.lower' hle h₁, G₂.lower' hle h₂⟩ }
  inf_le_left _ _ := le_iff_edges_subset.mpr Finset.inter_subset_left
  inf_le_right _ _ := le_iff_edges_subset.mpr Finset.inter_subset_right
  le_inf _ _ _ h₁ h₂ := le_iff_edges_subset.mpr (Finset.subset_inter h₁ h₂)

@[simp, grind =]
theorem edges_sup {N : ℕ} (G₁ G₂ : DCGraph N) : (G₁ ⊔ G₂).edges = G₁.edges ∪ G₂.edges := by rfl

@[simp, grind =]
theorem edges_inf {N : ℕ} (G₁ G₂ : DCGraph N) : (G₁ ⊓ G₂).edges = G₁.edges ∩ G₂.edges := by rfl

@[simp, grind =]
theorem adj_sup {N : ℕ} (G₁ G₂ : DCGraph N) (i j : Fin N) :
    (G₁ ⊔ G₂).adj i j ↔ G₁.adj i j ∨ G₂.adj i j := by
  by_cases h : i < j
  · simp only [← mk'_mem_edges_iff h, edges_sup, Finset.mem_union]
  · simp only [not_adj_of_ge (not_lt.mp h), or_self]

@[simp, grind =]
theorem adj_inf {N : ℕ} (G₁ G₂ : DCGraph N) (i j : Fin N) :
    (G₁ ⊓ G₂).adj i j ↔ G₁.adj i j ∧ G₂.adj i j := by
  by_cases h : i < j
  · simp only [← mk'_mem_edges_iff h, edges_inf, Finset.mem_inter]
  · simp only [not_adj_of_ge (not_lt.mp h), and_self]

/-- The empty downward closed graph on `Fin N`, having no edges. -/
def empty (N : ℕ) : DCGraph N where
  edges := ∅
  lower' _ _ _ he := absurd he (Finset.notMem_empty _)

/-- Definitional unfolding of `DCGraph.empty`. -/
theorem empty_def (N : ℕ) : (empty N).edges = ∅ := by rfl

@[simp, grind =]
theorem edges_empty (N : ℕ) : (empty N).edges = ∅ := by rfl

@[simp]
theorem adj_empty {N : ℕ} (i j : Fin N) : ¬ (empty N).adj i j := by
  rintro ⟨_, hm⟩; rw [edges_empty] at hm; exact Finset.notMem_empty _ hm

/-- The complete downward closed graph `K_N` on `Fin N`, containing all directed edges `i < j`. -/
def complete (N : ℕ) : DCGraph N where
  edges := Finset.univ
  lower' _ _ _ _ := Finset.mem_univ _

/-- Definitional unfolding of `DCGraph.complete`. -/
theorem complete_def (N : ℕ) : (complete N).edges = Finset.univ := by rfl

@[simp, grind =]
theorem edges_complete (N : ℕ) : (complete N).edges = Finset.univ := by rfl

@[simp, grind =]
theorem adj_complete {N : ℕ} (i j : Fin N) : (complete N).adj i j ↔ i < j :=
  ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by rw [edges_complete]; exact Finset.mem_univ _⟩⟩

/-- Bounded order structure on `DCGraph N` (`⊥ = empty N`, `⊤ = complete N`). -/
instance instBoundedOrder (N : ℕ) : BoundedOrder (DCGraph N) where
  bot := empty N
  bot_le _ := le_iff_edges_subset.mpr (by rw [edges_empty]; exact Finset.empty_subset _)
  top := complete N
  le_top _ := le_iff_edges_subset.mpr (by rw [edges_complete]; exact Finset.subset_univ _)

/-- The bottom element of `DCGraph N` is `DCGraph.empty N`. -/
theorem bot_eq_empty (N : ℕ) : (⊥ : DCGraph N) = empty N := by rfl

/-- The top element of `DCGraph N` is `DCGraph.complete N`. -/
theorem top_eq_complete (N : ℕ) : (⊤ : DCGraph N) = complete N := by rfl

@[simp, grind =]
theorem edges_bot (N : ℕ) : (⊥ : DCGraph N).edges = ∅ := by rfl

@[simp, grind =]
theorem edges_top (N : ℕ) : (⊤ : DCGraph N).edges = Finset.univ := by rfl

@[simp]
theorem adj_bot {N : ℕ} (i j : Fin N) : ¬ (⊥ : DCGraph N).adj i j := by
  rw [bot_eq_empty]; exact adj_empty i j

@[simp, grind =]
theorem adj_top {N : ℕ} (i j : Fin N) : (⊤ : DCGraph N).adj i j ↔ i < j := by
  rw [top_eq_complete]; exact adj_complete i j

/-- The line graph `L_N` on `Fin N`, whose edges are the consecutive pairs `(i, i + 1)`. -/
def line (N : ℕ) : DCGraph N where
  edges := Finset.univ.filter fun e : DirectedEdge N ↦ e.dst.val = e.src.val + 1
  lower' e e' hle he := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [DirectedEdge.le_iff, Fin.le_def, Fin.le_def] at hle
    have hlt := Fin.lt_def.mp e'.src_lt_dst
    omega

/-- Definitional unfolding of `DCGraph.line`. -/
theorem line_def (N : ℕ) :
    (line N).edges = Finset.univ.filter fun e : DirectedEdge N ↦ e.dst.val = e.src.val + 1 := by
  rfl

@[simp, grind =]
theorem mem_edges_line {N : ℕ} {e : DirectedEdge N} :
    e ∈ (line N).edges ↔ e.dst.val = e.src.val + 1 := by
  simp only [line, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem adj_line {N : ℕ} (i j : Fin N) : (line N).adj i j ↔ j.val = i.val + 1 :=
  ⟨fun ⟨_, hm⟩ ↦ mem_edges_line.mp hm, fun hj ↦ ⟨Fin.lt_def.mpr (by omega), mem_edges_line.mpr hj⟩⟩

/-! ### 3. Rightmost neighbor map `b_G`, order isomorphism, and truncation -/

/-- The rightmost neighbor `b_G(i)` of vertex `i` in `G` (`i` itself when `i` has no outgoing
edges in `G`, and the greatest `j` with `G.adj i j` otherwise). -/
def rightEnd {N : ℕ} (G : DCGraph N) (i : Fin N) : Fin N :=
  (Finset.univ.filter fun j : Fin N ↦ j = i ∨ G.adj i j).max'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩⟩

/-- Definitional unfolding of `DCGraph.rightEnd`. -/
theorem rightEnd_def {N : ℕ} (G : DCGraph N) (i : Fin N) :
    G.rightEnd i =
      (Finset.univ.filter fun j : Fin N ↦ j = i ∨ G.adj i j).max'
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩⟩ := by rfl

/-- Every vertex `i` satisfies `i ≤ G.rightEnd i`. -/
theorem le_rightEnd {N : ℕ} (G : DCGraph N) (i : Fin N) : i ≤ G.rightEnd i :=
  Finset.le_max' (Finset.univ.filter fun j : Fin N ↦ j = i ∨ G.adj i j) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩)

/-- For every vertex `i`, either `G.rightEnd i = i` or `G.adj i (G.rightEnd i)`. -/
theorem rightEnd_eq_or_adj {N : ℕ} (G : DCGraph N) (i : Fin N) :
    G.rightEnd i = i ∨ G.adj i (G.rightEnd i) := by
  have hm := Finset.max'_mem (Finset.univ.filter fun j : Fin N ↦ j = i ∨ G.adj i j)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩⟩
  exact (Finset.mem_filter.mp hm).2

/-- Adjacency `G.adj i j` holds if and only if `i < j` and `j ≤ G.rightEnd i`. -/
theorem adj_iff_lt_and_le_rightEnd {N : ℕ} {G : DCGraph N} {i j : Fin N} :
    G.adj i j ↔ i < j ∧ j ≤ G.rightEnd i := by
  refine ⟨fun hadj ↦ ⟨hadj.1,
    Finset.le_max' (Finset.univ.filter fun k : Fin N ↦ k = i ∨ G.adj i k) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hadj⟩)⟩, fun ⟨hlt, hle⟩ ↦ ?_⟩
  rcases G.rightEnd_eq_or_adj i with heq | hadj
  · exact absurd (hlt.trans_le (hle.trans heq.le)) (lt_irrefl i)
  · exact G.adj_mono_nested le_rfl hlt hle hadj

/-- A directed edge `e` belongs to `G.edges` if and only if `e.dst ≤ G.rightEnd e.src`. -/
theorem mem_edges_iff_le_rightEnd {N : ℕ} {G : DCGraph N} {e : DirectedEdge N} :
    e ∈ G.edges ↔ e.dst ≤ G.rightEnd e.src := by
  rw [mem_edges_iff_adj, adj_iff_lt_and_le_rightEnd]
  exact ⟨And.right, fun h ↦ ⟨e.src_lt_dst, h⟩⟩

/-- Strict inequality `i < G.rightEnd i` holds iff `G.adj i (G.rightEnd i)`. -/
theorem lt_rightEnd_iff_adj {N : ℕ} {G : DCGraph N} {i : Fin N} :
    i < G.rightEnd i ↔ G.adj i (G.rightEnd i) :=
  ⟨fun hlt ↦ adj_iff_lt_and_le_rightEnd.mpr ⟨hlt, le_rfl⟩, adj_lt⟩

/-- The rightmost neighbor map `G.rightEnd` is monotone on `Fin N`. -/
theorem rightEnd_mono {N : ℕ} (G : DCGraph N) : Monotone G.rightEnd := by
  intro i₁ i₂ hi
  rcases le_or_gt (G.rightEnd i₁) i₂ with hle | hgt
  · exact hle.trans (G.le_rightEnd i₂)
  · have hadj₁ := lt_rightEnd_iff_adj.mp (lt_of_le_of_lt hi hgt)
    exact (adj_iff_lt_and_le_rightEnd.mp (G.adj_mono_nested hi hgt le_rfl hadj₁)).2

/-- At the last vertex `Fin.last N`, `G.rightEnd` is fixed. -/
@[simp, grind =]
theorem rightEnd_last {N : ℕ} (G : DCGraph (N + 1)) :
    G.rightEnd (Fin.last N) = Fin.last N :=
  le_antisymm (Fin.le_last _) (G.le_rightEnd _)

/-- The Stanley order `G₁ ≤ G₂` is equivalent to pointwise inequality `G₁.rightEnd ≤ G₂.rightEnd`.
-/
theorem le_iff_rightEnd_le {N : ℕ} {G₁ G₂ : DCGraph N} :
    G₁ ≤ G₂ ↔ G₁.rightEnd ≤ G₂.rightEnd := by
  rw [le_iff_edges_subset]
  refine ⟨fun h i ↦ ?_, fun h e he ↦ ?_⟩
  · rcases G₁.rightEnd_eq_or_adj i with heq | ⟨hlt, hm⟩
    · rw [heq]; exact G₂.le_rightEnd i
    · exact (adj_iff_lt_and_le_rightEnd.mp ⟨hlt, h hm⟩).2
  · exact mem_edges_iff_le_rightEnd.mpr ((mem_edges_iff_le_rightEnd.mp he).trans (h e.src))

/-- Construct a downward closed graph from a monotone inflationary function `b : Fin N → Fin N`. -/
def ofRightEnd {N : ℕ} (b : Fin N → Fin N) (hmono : Monotone b) (_hle : ∀ i, i ≤ b i) :
    DCGraph N where
  edges := Finset.univ.filter fun e : DirectedEdge N ↦ e.dst ≤ b e.src
  lower' _ _ hle_e he := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [DirectedEdge.le_iff] at hle_e
    exact hle_e.2.trans (he.trans (hmono hle_e.1))

/-- Definitional unfolding of `DCGraph.ofRightEnd`. -/
theorem ofRightEnd_def {N : ℕ} (b : Fin N → Fin N) (hmono : Monotone b) (hle : ∀ i, i ≤ b i) :
    (ofRightEnd b hmono hle).edges =
      Finset.univ.filter fun e : DirectedEdge N ↦ e.dst ≤ b e.src := by rfl

@[simp, grind =]
theorem mem_edges_ofRightEnd {N : ℕ} {b : Fin N → Fin N} {hmono : Monotone b}
    {hle : ∀ i, i ≤ b i} {e : DirectedEdge N} :
    e ∈ (ofRightEnd b hmono hle).edges ↔ e.dst ≤ b e.src := by
  simp only [ofRightEnd, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem adj_ofRightEnd {N : ℕ} (b : Fin N → Fin N) (hmono : Monotone b) (hle : ∀ i, i ≤ b i)
    (i j : Fin N) :
    (ofRightEnd b hmono hle).adj i j ↔ i < j ∧ j ≤ b i := by
  by_cases h : i < j
  · simp only [← mk'_mem_edges_iff h, mem_edges_ofRightEnd, DirectedEdge.dst_mk',
      DirectedEdge.src_mk', h, true_and]
  · simp only [not_adj_of_ge (not_lt.mp h), h, false_and]

@[simp, grind =]
theorem rightEnd_ofRightEnd {N : ℕ} (b : Fin N → Fin N) (hmono : Monotone b)
    (hle : ∀ i, i ≤ b i) :
    (ofRightEnd b hmono hle).rightEnd = b := by
  ext i
  refine Fin.val_eq_of_eq (le_antisymm ?_ ?_)
  · rcases (ofRightEnd b hmono hle).rightEnd_eq_or_adj i with heq | hadj
    · rw [heq]; exact hle i
    · exact ((adj_ofRightEnd b hmono hle i _).mp hadj).2
  · rcases eq_or_lt_of_le (hle i) with heq | hlt
    · rw [← heq]; exact (ofRightEnd b hmono hle).le_rightEnd i
    · exact (adj_iff_lt_and_le_rightEnd.mp
        ((adj_ofRightEnd b hmono hle i (b i)).mpr ⟨hlt, le_rfl⟩)).2

@[simp, grind =]
theorem ofRightEnd_rightEnd {N : ℕ} (G : DCGraph N) :
    ofRightEnd G.rightEnd G.rightEnd_mono G.le_rightEnd = G := by
  apply DCGraph.ext; ext e; rw [mem_edges_ofRightEnd, mem_edges_iff_le_rightEnd]

@[simp, grind =]
theorem rightEnd_empty {N : ℕ} (i : Fin N) : (empty N).rightEnd i = i := by
  rcases (empty N).rightEnd_eq_or_adj i with heq | hadj
  · exact heq
  · exact absurd hadj (adj_empty i _)

@[simp, grind =]
theorem rightEnd_bot {N : ℕ} (i : Fin N) : (⊥ : DCGraph N).rightEnd i = i := by
  rw [bot_eq_empty]; exact rightEnd_empty i

@[simp, grind =]
theorem rightEnd_complete {N : ℕ} (i : Fin N) :
    (complete N).rightEnd i = ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩
  have hilast : i ≤ last := Fin.le_def.mpr (by have hi := i.isLt; dsimp [last]; omega)
  have hrelast : (complete N).rightEnd i ≤ last :=
    Fin.le_def.mpr (by have h := ((complete N).rightEnd i).isLt; dsimp [last]; omega)
  refine le_antisymm hrelast ?_
  rcases eq_or_lt_of_le hilast with h | hlt
  · exact h ▸ (complete N).le_rightEnd i
  · exact (adj_iff_lt_and_le_rightEnd.mp ((adj_complete i last).mpr hlt)).2

@[simp, grind =]
theorem rightEnd_top {N : ℕ} (i : Fin N) :
    (⊤ : DCGraph N).rightEnd i = ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ := by
  rw [top_eq_complete]; exact rightEnd_complete i

@[simp, grind =]
theorem rightEnd_line {N : ℕ} (i : Fin N) :
    (line N).rightEnd i = if h : i.val + 1 < N then ⟨i.val + 1, h⟩ else i := by
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · rcases (line N).rightEnd_eq_or_adj i with heq | hadj
      · rw [heq]; exact Fin.le_def.mpr (Nat.le_succ _)
      · have hj := (adj_line i _).mp hadj
        exact Fin.le_def.mpr (by dsimp; omega)
    · exact (adj_iff_lt_and_le_rightEnd.mp ((adj_line i ⟨i.val + 1, h⟩).mpr rfl)).2
  · rcases (line N).rightEnd_eq_or_adj i with heq | hadj
    · exact heq
    · have hj := (adj_line i ((line N).rightEnd i)).mp hadj
      have hlt := ((line N).rightEnd i).isLt
      omega

/-- Shifted rightmost neighbor map representing `b_G(i - 1)` with `prevRightEnd 0 = 0`. -/
def prevRightEnd {N : ℕ} (G : DCGraph N) (i : Fin N) : Fin N :=
  if h : i.val = 0 then ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  else G.rightEnd ⟨i.val - 1, by omega⟩

/-- Definitional unfolding of `DCGraph.prevRightEnd`. -/
theorem prevRightEnd_def {N : ℕ} (G : DCGraph N) (i : Fin N) :
    G.prevRightEnd i =
      if _ : i.val = 0 then ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      else G.rightEnd ⟨i.val - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem prevRightEnd_zero {N : ℕ} (G : DCGraph (N + 1)) : G.prevRightEnd 0 = 0 := by
  simp only [prevRightEnd, Fin.val_zero, ↓reduceDIte]; rfl

@[simp, grind =]
theorem prevRightEnd_succ {N : ℕ} (G : DCGraph (N + 1)) (i : Fin N) :
    G.prevRightEnd i.succ = G.rightEnd i.castSucc := by
  simp only [prevRightEnd, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
  congr 1

/-- For every vertex `i`, `G.prevRightEnd i ≤ G.rightEnd i`. -/
theorem prevRightEnd_le_rightEnd {N : ℕ} (G : DCGraph N) (i : Fin N) :
    G.prevRightEnd i ≤ G.rightEnd i := by
  rw [prevRightEnd]
  split_ifs with h
  · have hi : (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin N) = i := Fin.ext h.symm
    rw [hi]; exact G.le_rightEnd i
  · exact G.rightEnd_mono (Fin.le_def.mpr (by dsimp; omega))

/-- Vertex truncation of `G : DCGraph (N + 1)` to the first `N` vertices (`Fin.castSucc '' univ`).
-/
def restrictInit {N : ℕ} (G : DCGraph (N + 1)) : DCGraph N where
  edges := Finset.univ.filter fun e : DirectedEdge N ↦ e.castSucc ∈ G.edges
  lower' e e' hle he := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [DirectedEdge.le_iff] at hle
    exact G.lower' (e := e.castSucc) (e' := e'.castSucc) (DirectedEdge.le_iff.mpr
      ⟨Fin.castSucc_le_castSucc_iff.mpr hle.1, Fin.castSucc_le_castSucc_iff.mpr hle.2⟩) he

/-- Definitional unfolding of `DCGraph.restrictInit`. -/
theorem restrictInit_def {N : ℕ} (G : DCGraph (N + 1)) :
    G.restrictInit.edges = Finset.univ.filter fun e : DirectedEdge N ↦ e.castSucc ∈ G.edges := by
  rfl

@[simp, grind =]
theorem mem_edges_restrictInit {N : ℕ} {G : DCGraph (N + 1)} {e : DirectedEdge N} :
    e ∈ G.restrictInit.edges ↔ e.castSucc ∈ G.edges := by
  simp only [restrictInit, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem adj_restrictInit {N : ℕ} (G : DCGraph (N + 1)) (i j : Fin N) :
    G.restrictInit.adj i j ↔ G.adj i.castSucc j.castSucc := by
  by_cases h : i < j
  · have hc : i.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
    rw [← mk'_mem_edges_iff h, ← mk'_mem_edges_iff hc, mem_edges_restrictInit]; rfl
  · have hge : j ≤ i := not_lt.mp h
    simp only [not_adj_of_ge hge, not_adj_of_ge (Fin.castSucc_le_castSucc_iff.mpr hge)]

/-- Truncation `DCGraph.restrictInit` is monotone with respect to the Stanley order. -/
theorem restrictInit_mono {N : ℕ} : Monotone (@restrictInit N) := fun _ _ h ↦
  le_iff_edges_subset.mpr fun _ he ↦
    mem_edges_restrictInit.mpr (le_iff_edges_subset.mp h (mem_edges_restrictInit.mp he))

/-! ### 4. Underlying simple graph and connected DC graphs -/

/-- Underlying undirected simple graph of a downward closed graph `G` on `Fin N`. -/
def toSimpleGraph {N : ℕ} (G : DCGraph N) : SimpleGraph (Fin N) where
  Adj i j := G.adj i j ∨ G.adj j i
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> exact (G.adj_lt h).false⟩

/-- Definitional unfolding of `DCGraph.toSimpleGraph` adjacency. -/
theorem toSimpleGraph_def {N : ℕ} (G : DCGraph N) (i j : Fin N) :
    G.toSimpleGraph.Adj i j = (G.adj i j ∨ G.adj j i) := by rfl

@[simp, grind =]
theorem toSimpleGraph_adj {N : ℕ} (G : DCGraph N) (i j : Fin N) :
    G.toSimpleGraph.Adj i j ↔ G.adj i j ∨ G.adj j i := by rfl

/-- Decidable adjacency on `G.toSimpleGraph`. -/
instance instDecidableRelToSimpleGraphAdj {N : ℕ} (G : DCGraph N) :
    DecidableRel G.toSimpleGraph.Adj :=
  fun i j ↦ decidable_of_iff (G.adj i j ∨ G.adj j i) (toSimpleGraph_adj G i j).symm

/-- A downward closed graph `G` is connected if `G.toSimpleGraph` is connected. -/
def IsConnected {N : ℕ} (G : DCGraph N) : Prop := G.toSimpleGraph.Connected

/-- Definitional unfolding of `DCGraph.IsConnected`. -/
theorem isConnected_def {N : ℕ} (G : DCGraph N) : G.IsConnected = G.toSimpleGraph.Connected := by
  rfl

private theorem walk_le_of_rightEnd_le {N : ℕ} {G : DCGraph N} {k u v : Fin N}
    (hk : ∀ i : Fin N, i ≤ k → G.rightEnd i ≤ k) (p : G.toSimpleGraph.Walk u v) (hu : u ≤ k) :
    v ≤ k := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih =>
    apply ih
    rcases (toSimpleGraph_adj G _ _).mp hadj with h | h
    · exact (adj_iff_lt_and_le_rightEnd.mp h).2.trans (hk _ hu)
    · exact h.1.le.trans hu

/-- For `0 < N`, `G : DCGraph N` is connected iff `i < G.rightEnd i` whenever `i + 1 < N`. -/
theorem isConnected_iff_lt_rightEnd {N : ℕ} (hN : 0 < N) {G : DCGraph N} :
    G.IsConnected ↔ ∀ i : Fin N, i.val + 1 < N → i < G.rightEnd i := by
  rw [isConnected_def, SimpleGraph.connected_iff_exists_forall_reachable]
  constructor
  · rintro ⟨v₀, hv₀⟩ i hi
    by_contra! hle
    have heq : G.rightEnd i = i := le_antisymm hle (G.le_rightEnd i)
    have hcut : ∀ u : Fin N, u ≤ i → G.rightEnd u ≤ i := fun u hu ↦
      (G.rightEnd_mono hu).trans_eq heq
    rcases (hv₀ i).symm.trans (hv₀ ⟨i.val + 1, hi⟩) with ⟨p⟩
    have habs := Fin.le_def.mp (walk_le_of_rightEnd_le hcut p le_rfl)
    dsimp at habs; omega
  · intro hall
    refine ⟨⟨0, hN⟩, fun j ↦ ?_⟩
    suffices ∀ m (hm : m < N), G.toSimpleGraph.Reachable ⟨0, hN⟩ ⟨m, hm⟩ from this j.val j.isLt
    intro m; induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hm' : m < N := Nat.lt_of_succ_lt hm
      have hlt := Fin.lt_def.mp (hall ⟨m, hm'⟩ hm)
      have hadj : G.adj ⟨m, hm'⟩ ⟨m + 1, hm⟩ :=
        adj_iff_lt_and_le_rightEnd.mpr ⟨Fin.lt_def.mpr (Nat.lt_succ_self m), Fin.le_def.mpr hlt⟩
      exact (ih hm').trans (SimpleGraph.Adj.reachable ((toSimpleGraph_adj G _ _).mpr (Or.inl hadj)))

/-- For `0 < N`, `G : DCGraph N` is connected iff it contains every consecutive edge `(i, i + 1)`.
-/
theorem isConnected_iff_forall_adj_succ {N : ℕ} (hN : 0 < N) {G : DCGraph N} :
    G.IsConnected ↔ ∀ (i : Fin N) (hi : i.val + 1 < N), G.adj i ⟨i.val + 1, hi⟩ := by
  rw [isConnected_iff_lt_rightEnd hN]
  refine ⟨fun h i hi ↦ adj_iff_lt_and_le_rightEnd.mpr
    ⟨Fin.lt_def.mpr (Nat.lt_succ_self _), Fin.le_def.mpr (Fin.lt_def.mp (h i hi))⟩,
    fun h i hi ↦ Fin.lt_def.mpr (Fin.le_def.mp (adj_iff_lt_and_le_rightEnd.mp (h i hi)).2)⟩

/-- Decidability of `DCGraph.IsConnected` on `DCGraph N`. -/
instance instDecidableIsConnected {N : ℕ} (G : DCGraph N) : Decidable G.IsConnected :=
  match N, G with
  | 0, G => isFalse fun h ↦ Fin.elim0 ((isConnected_def G).mp h).nonempty.some
  | N' + 1, G =>
    decidable_of_iff (∀ i : Fin (N' + 1), i.val + 1 < N' + 1 → i < G.rightEnd i)
      (isConnected_iff_lt_rightEnd (Nat.succ_pos N')).symm

private theorem fixedRightEnd_nonempty {N : ℕ} (hN : 0 < N) (G : DCGraph N) :
    (Finset.univ.filter fun i : Fin N ↦ G.rightEnd i = i).Nonempty := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hlast : G.rightEnd last = last :=
    le_antisymm (Fin.le_def.mpr (by have h := (G.rightEnd last).isLt; dsimp [last]; omega))
      (G.le_rightEnd last)
  exact ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ last, hlast⟩⟩

/-- The smallest vertex `k : Fin N` (`0 < N`) fixed by `G.rightEnd`, equal to the maximum vertex
in the connected component of vertex `0`. -/
def firstFixedRightEnd {N : ℕ} (hN : 0 < N) (G : DCGraph N) : Fin N :=
  (Finset.univ.filter fun i : Fin N ↦ G.rightEnd i = i).min' (fixedRightEnd_nonempty hN G)

/-- `G.rightEnd` fixes `G.firstFixedRightEnd hN`. -/
theorem rightEnd_firstFixedRightEnd {N : ℕ} (hN : 0 < N) (G : DCGraph N) :
    G.rightEnd (G.firstFixedRightEnd hN) = G.firstFixedRightEnd hN := by
  let S := Finset.univ.filter fun i : Fin N ↦ G.rightEnd i = i
  exact (Finset.mem_filter.mp (Finset.min'_mem S (fixedRightEnd_nonempty hN G))).2

/-- Every fixed point of `G.rightEnd` is at least `G.firstFixedRightEnd hN`. -/
theorem firstFixedRightEnd_le {N : ℕ} (hN : 0 < N) (G : DCGraph N) {i : Fin N}
    (hi : G.rightEnd i = i) : G.firstFixedRightEnd hN ≤ i := by
  let S := Finset.univ.filter fun j : Fin N ↦ G.rightEnd j = j
  exact Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Every vertex strictly below `G.firstFixedRightEnd hN` satisfies `i < G.rightEnd i`. -/
theorem lt_rightEnd_of_lt_firstFixedRightEnd {N : ℕ} (hN : 0 < N) (G : DCGraph N)
    {i : Fin N} (hi : i < G.firstFixedRightEnd hN) : i < G.rightEnd i := by
  rcases eq_or_lt_of_le (G.le_rightEnd i) with heq | hlt
  · exact absurd (G.firstFixedRightEnd_le hN heq.symm) (not_le_of_gt hi)
  · exact hlt

/-- In `G : DCGraph N` (`0 < N`), vertex `j` is reachable from `0` iff
`j ≤ G.firstFixedRightEnd hN`. -/
theorem reachable_zero_iff_le_firstFixedRightEnd {N : ℕ} (hN : 0 < N) (G : DCGraph N)
    (j : Fin N) :
    G.toSimpleGraph.Reachable ⟨0, hN⟩ j ↔ j ≤ G.firstFixedRightEnd hN := by
  set k := G.firstFixedRightEnd hN
  constructor
  · rintro ⟨p⟩
    have hcut : ∀ u : Fin N, u ≤ k → G.rightEnd u ≤ k := fun u hu ↦
      (G.rightEnd_mono hu).trans_eq (G.rightEnd_firstFixedRightEnd hN)
    exact walk_le_of_rightEnd_le hcut p (Fin.le_def.mpr (Nat.zero_le _))
  · intro hj
    suffices ∀ m (hm : m ≤ k.val),
        G.toSimpleGraph.Reachable ⟨0, hN⟩ ⟨m, Nat.lt_of_le_of_lt hm k.isLt⟩ from
      this j.val (Fin.le_def.mp hj)
    intro m; induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hm_lt_k : m < k.val := Nat.lt_of_succ_le hm
      have hm_lt_N : m < N := Nat.lt_trans hm_lt_k k.isLt
      have hfin_lt : (⟨m, hm_lt_N⟩ : Fin N) < G.firstFixedRightEnd hN := Fin.lt_def.mpr hm_lt_k
      have hlt := Fin.lt_def.mp (G.lt_rightEnd_of_lt_firstFixedRightEnd hN hfin_lt)
      have hadj : G.adj ⟨m, hm_lt_N⟩ ⟨m + 1, Nat.lt_of_le_of_lt hm k.isLt⟩ :=
        adj_iff_lt_and_le_rightEnd.mpr ⟨Fin.lt_def.mpr (Nat.lt_succ_self m), Fin.le_def.mpr hlt⟩
      exact (ih (Nat.le_of_lt hm_lt_k)).trans
        (SimpleGraph.Adj.reachable ((toSimpleGraph_adj G _ _).mpr (Or.inl hadj)))

/-- The connected component of vertex `0` in `G : DCGraph N` (`0 < N`), represented as the pair
of its reachable vertex set and its induced directed edge set. -/
def zeroComponent {N : ℕ} (hN : 0 < N) (G : DCGraph N) :
    Finset (Fin N) × Finset (DirectedEdge N) :=
  let decReach : DecidablePred (G.toSimpleGraph.Reachable ⟨0, hN⟩) := fun j ↦
    decidable_of_iff (j ≤ G.firstFixedRightEnd hN)
      (G.reachable_zero_iff_le_firstFixedRightEnd hN j).symm
  (@Finset.filter (Fin N) (G.toSimpleGraph.Reachable ⟨0, hN⟩) decReach Finset.univ,
    @Finset.filter (DirectedEdge N) (fun e ↦ G.toSimpleGraph.Reachable ⟨0, hN⟩ e.src)
      (fun e ↦ decReach e.src) G.edges)

@[simp, grind =]
theorem mem_zeroComponent_fst {N : ℕ} (hN : 0 < N) (G : DCGraph N) (j : Fin N) :
    j ∈ (G.zeroComponent hN).1 ↔ G.toSimpleGraph.Reachable ⟨0, hN⟩ j := by
  simp only [zeroComponent, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, grind =]
theorem mem_zeroComponent_snd {N : ℕ} (hN : 0 < N) (G : DCGraph N) (e : DirectedEdge N) :
    e ∈ (G.zeroComponent hN).2 ↔ e ∈ G.edges ∧ G.toSimpleGraph.Reachable ⟨0, hN⟩ e.src := by
  simp only [zeroComponent, Finset.mem_filter]

end DCGraph

/-- Order isomorphism between `DCGraph N` (under the Stanley order) and monotone inflationary maps
`b : Fin N → Fin N` (`i ≤ b i`). -/
def dcGraphOrderIsoRightEnd (N : ℕ) :
    DCGraph N ≃o { b : Fin N → Fin N // Monotone b ∧ ∀ i, i ≤ b i } where
  toFun G := ⟨G.rightEnd, G.rightEnd_mono, G.le_rightEnd⟩
  invFun b := DCGraph.ofRightEnd b.val b.property.1 b.property.2
  left_inv G := G.ofRightEnd_rightEnd
  right_inv b := Subtype.ext (DCGraph.rightEnd_ofRightEnd b.val b.property.1 b.property.2)
  map_rel_iff' := DCGraph.le_iff_rightEnd_le.symm

/-- Definitional unfolding of `dcGraphOrderIsoRightEnd`. -/
theorem dcGraphOrderIsoRightEnd_def (N : ℕ) (G : DCGraph N) :
    (dcGraphOrderIsoRightEnd N G).val = G.rightEnd := by rfl

@[simp, grind =]
theorem coe_dcGraphOrderIsoRightEnd_apply (N : ℕ) (G : DCGraph N) :
    (dcGraphOrderIsoRightEnd N G).val = G.rightEnd := by rfl

@[simp, grind =]
theorem dcGraphOrderIsoRightEnd_symm_apply (N : ℕ)
    (b : { b : Fin N → Fin N // Monotone b ∧ ∀ i, i ≤ b i }) :
    (dcGraphOrderIsoRightEnd N).symm b = DCGraph.ofRightEnd b.val b.property.1 b.property.2 := by
  rfl

end Papers.arxiv_2504_00301

end
