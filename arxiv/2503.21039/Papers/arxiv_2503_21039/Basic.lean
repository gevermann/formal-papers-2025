module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.EReal.Operations
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.List
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Congestion Models on Digraphs: Basic Infrastructure

Foundational definitions and structural lemmas for discrete congestion, Wardrop equilibria,
and Beckmann potentials on directed graphs `G : Digraph V` (allowing self-loops).

## Main declarations

* Edges & undirectedness: `Papers.arxiv_2503_21039.Edge`, `Edge.src`, `Edge.dst`, `Edge.mk'`,
  `IsUndirected`, `Edge.rev`, `Edge.revEquiv`.
* Walks, paths, loops & loop erasure: `Walk`, `Walk.src`, `Walk.dst`, `Walk.walk`, `Walk.length`,
  `Walk.nil`, `Walk.single`, `Walk.cons`, `Walk.comp`, `Walk.IsSimple`, `Walk.IsLoop`,
  `SimpleWalk`, `Walk.edgeList`, `Walk.edgeCount`, `Walk.memEdge`, `Walk.edgesSubset`,
  `Walk.eraseLoops`.
* Weighted path lengths, distances & geodesics: `walkLength`, `walkLengthENN`, `toENNReal`,
  `edistWeight`, `IsGeodesic`, `signedDist`, `exists_simple_geodesic_of_nonempty_walk`.
* Probability distributions, transport plans, flows, divergence & discrete gradient:
  `ProbDistSet`, `margSrc`, `margDst`, `PiCouplings`, `transportPlan`, `FeasibleProfiles`,
  `edgeFlow`, `HasFiniteFlow`, `edgeFlowSimple`, `divFlow`, `gradNode`, `walkLength_gradNode`,
  `divFlow_edgeCount`, `sum_mul_divFlow_eq_neg_sum_mul_gradNode`.
* Nonnegative orthant & `C^1` gradient on the orthant: `orthant`, `basisVec`,
  `partialDerivWithin`, `gradWithin`, `fderivWithin_orthant_apply`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.21039v1`):

* Section 2.1: directed graph edges, walks, simple paths, loops, weighted
  length `L_\xi`, distance `d_\xi`, geodesics, probability distributions `\mathcal{P}`, transport
  plan `\gamma[q]`, marginals `\pi^\pm`, couplings `\Pi(\mu,\nu)`, feasible set
  `\mathcal{Q}(\Gamma)`.
* Section 2.2: edge flow `i[q]` (multiplicity-weighted `edgeFlow`, plus `edgeFlowSimple`).
* Section 2.4, Section 2.5, Appendix:
  divergence `divFlow`, discrete gradient `gradNode`, and integration by parts
  `sum_mul_divFlow_eq_neg_sum_mul_gradNode`.
* Section 3.5: unsigned edge metrics and `signedDist`.

## Standing conventions

In Section 2.2, `edgeFlow` counts edge multiplicities (`w.edgeCount e`) along walks (matching the
multiplicity convention of `L_ξ`, `main.tex` line 139, alongside `edgeFlowSimple`), and
`HasFiniteFlow` guards `tsum` against Lean's `0`-default on non-summable series.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti
open scoped ENNReal Topology

section Edges
variable {V : Type*}

/-- Directed edges of `G : Digraph V`, allowing self-loops. -/
abbrev Edge (G : Digraph V) := {e : V × V // G.Adj e.1 e.2}

variable {G : Digraph V}

/-- Source (tail) node `e⁻` of a directed edge `e`. -/
def Edge.src (e : Edge G) : V := e.1.1
/-- Destination (head) node `e⁺` of a directed edge `e`. -/
def Edge.dst (e : Edge G) : V := e.1.2
/-- Construct an edge from endpoints `x y : V` and an adjacency witness `G.Adj x y`. -/
def Edge.mk' {x y : V} (h : G.Adj x y) : Edge G := ⟨(x, y), h⟩
theorem Edge.src_def (e : Edge G) : e.src = e.1.1 := rfl
theorem Edge.dst_def (e : Edge G) : e.dst = e.1.2 := rfl
theorem Edge.mk'_def {x y : V} (h : G.Adj x y) : Edge.mk' h = ⟨(x, y), h⟩ := rfl
@[simp, grind =] theorem Edge.src_mk' {x y : V} (h : G.Adj x y) : (Edge.mk' h).src = x := rfl
@[simp, grind =] theorem Edge.dst_mk' {x y : V} (h : G.Adj x y) : (Edge.mk' h).dst = y := rfl
@[simp] theorem Edge.mk'_src_dst (e : Edge G) : Edge.mk' e.2 = e := by
  cases e with | mk p _ => cases p; rfl
/-- Underlying adjacency witness of an edge. -/
theorem Edge.adj (e : Edge G) : G.Adj e.src e.dst := e.2
/-- Extensionality for directed edges via endpoints. -/
theorem Edge.ext {e₁ e₂ : Edge G} (hs : e₁.src = e₂.src) (hd : e₁.dst = e₂.dst) :
    e₁ = e₂ := Subtype.ext (Prod.ext hs hd)
@[simp] theorem Edge.coe_eq_pair (e : Edge G) : (e : V × V) = (e.src, e.dst) := Prod.ext rfl rfl
/-- Finiteness of `Edge G` when `V` is finite. -/
scoped instance instFiniteEdge [Finite V] : Finite (Edge G) := Subtype.finite
/-- `Fintype` instance for `Edge G` when `V` is finite. -/
noncomputable scoped instance instFintypeEdge [Fintype V] : Fintype (Edge G) := by
  classical exact Fintype.ofFinite (Edge G)

/-- A digraph is *undirected* (symmetric) when every edge has a reverse edge. -/
def IsUndirected (G : Digraph V) : Prop := ∀ x y, G.Adj x y → G.Adj y x
theorem isUndirected_def (G : Digraph V) : IsUndirected G = ∀ x y, G.Adj x y → G.Adj y x := rfl
@[simp, grind =] theorem isUndirected_iff (G : Digraph V) :
    IsUndirected G ↔ ∀ x y, G.Adj x y → G.Adj y x := Iff.rfl
/-- Symmetry of adjacency in an undirected digraph. -/
theorem IsUndirected.symm (hG : IsUndirected G) {x y : V} (h : G.Adj x y) : G.Adj y x := hG x y h

/-- Reverse `-e = (e⁺, e⁻)` of an edge in an undirected digraph. -/
def Edge.rev (hG : IsUndirected G) (e : Edge G) : Edge G := ⟨(e.dst, e.src), hG e.src e.dst e.2⟩
theorem Edge.rev_def (hG : IsUndirected G) (e : Edge G) :
    e.rev hG = ⟨(e.dst, e.src), hG e.src e.dst e.2⟩ := rfl
@[simp, grind =] theorem Edge.src_rev (hG : IsUndirected G) (e : Edge G) :
    (e.rev hG).src = e.dst := rfl
@[simp, grind =] theorem Edge.dst_rev (hG : IsUndirected G) (e : Edge G) :
    (e.rev hG).dst = e.src := rfl
@[simp, grind =] theorem Edge.rev_rev (hG : IsUndirected G) (e : Edge G) :
    (e.rev hG).rev hG = e := Edge.ext rfl rfl
@[simp] theorem Edge.rev_mk' (hG : IsUndirected G) {x y : V} (h : G.Adj x y) :
    (Edge.mk' h).rev hG = Edge.mk' (hG x y h) := rfl
theorem Edge.rev_injective (hG : IsUndirected G) : Function.Injective (Edge.rev hG) :=
  fun _ _ h ↦ by simpa using congrArg (Edge.rev hG) h
@[simp] theorem Edge.rev_inj (hG : IsUndirected G) {e₁ e₂ : Edge G} :
    e₁.rev hG = e₂.rev hG ↔ e₁ = e₂ := (Edge.rev_injective hG).eq_iff
/-- Edge reversal as an involution equivalence on `Edge G`. -/
def Edge.revEquiv (hG : IsUndirected G) : Edge G ≃ Edge G :=
  ⟨Edge.rev hG, Edge.rev hG, Edge.rev_rev hG, Edge.rev_rev hG⟩
@[simp] theorem Edge.revEquiv_apply (hG : IsUndirected G) (e : Edge G) :
    Edge.revEquiv hG e = e.rev hG := rfl
@[simp] theorem Edge.revEquiv_symm (hG : IsUndirected G) :
    (Edge.revEquiv hG).symm = Edge.revEquiv hG := rfl
end Edges

section Walks
variable {V : Type*}

/-- Directed walks in `G : Digraph V`, bundled with their source and target vertices. -/
abbrev Walk (G : Digraph V) := Σ x y : V, TauCeti.ArrowWalk G.AdjHom x y

variable {G : Digraph V}

/-- Starting node `w⁻` of a walk `w`. -/
def Walk.src (w : Walk G) : V := w.1
/-- Ending node `w⁺` of a walk `w`. -/
def Walk.dst (w : Walk G) : V := w.2.1
/-- Underlying `ArrowWalk` of a bundled walk `w`. -/
def Walk.walk (w : Walk G) : TauCeti.ArrowWalk G.AdjHom w.src w.dst := w.2.2
/-- Number of edges (length) of a walk `w`. -/
def Walk.length (w : Walk G) : ℕ := w.2.2.length
theorem Walk.src_def (w : Walk G) : w.src = w.1 := rfl
theorem Walk.dst_def (w : Walk G) : w.dst = w.2.1 := rfl
theorem Walk.walk_def (w : Walk G) : w.walk = w.2.2 := rfl
theorem Walk.length_def (w : Walk G) : w.length = w.2.2.length := rfl
/-- Trivial length-zero walk `(x)` at vertex `x`. -/
def Walk.nil (x : V) : Walk G := ⟨x, x, TauCeti.ArrowWalk.nil x⟩
/-- Single-edge walk `(e)` for `e : Edge G`. -/
def Walk.single (e : Edge G) : Walk G := ⟨e.src, e.dst, (TauCeti.ArrowWalk.nil e.src).cons ⟨e.adj⟩⟩
/-- Extend a walk `w` by a single edge `e` starting at `w.dst`. -/
def Walk.cons (w : Walk G) (e : Edge G) (h : w.dst = e.src) : Walk G :=
  ⟨w.src, e.dst, w.walk.cons ⟨h ▸ e.adj⟩⟩
/-- Concatenate two walks `w₁` and `w₂` when `w₁.dst = w₂.src`. -/
def Walk.comp (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src) : Walk G :=
  ⟨w₁.src, w₂.dst, w₁.walk.comp (h ▸ w₂.walk)⟩
theorem Walk.nil_def (x : V) : (Walk.nil x : Walk G) = ⟨x, x, TauCeti.ArrowWalk.nil x⟩ := rfl
theorem Walk.single_def (e : Edge G) :
    Walk.single e = ⟨e.src, e.dst, (TauCeti.ArrowWalk.nil e.src).cons ⟨e.adj⟩⟩ := rfl
theorem Walk.cons_def (w : Walk G) (e : Edge G) (h : w.dst = e.src) :
    w.cons e h = ⟨w.src, e.dst, w.walk.cons ⟨h ▸ e.adj⟩⟩ := rfl
theorem Walk.comp_def (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src) :
    w₁.comp w₂ h = ⟨w₁.src, w₂.dst, w₁.walk.comp (h ▸ w₂.walk)⟩ := rfl
@[simp, grind =] theorem Walk.src_nil (x : V) : (Walk.nil x : Walk G).src = x := rfl
@[simp, grind =] theorem Walk.dst_nil (x : V) : (Walk.nil x : Walk G).dst = x := rfl
@[simp, grind =] theorem Walk.length_nil (x : V) : (Walk.nil x : Walk G).length = 0 := rfl
@[simp, grind =] theorem Walk.src_single (e : Edge G) : (Walk.single e).src = e.src := rfl
@[simp, grind =] theorem Walk.dst_single (e : Edge G) : (Walk.single e).dst = e.dst := rfl
@[simp, grind =] theorem Walk.length_single (e : Edge G) : (Walk.single e).length = 1 := rfl
@[simp, grind =] theorem Walk.src_cons (w : Walk G) (e : Edge G) (h : w.dst = e.src) :
    (w.cons e h).src = w.src := rfl
@[simp, grind =] theorem Walk.dst_cons (w : Walk G) (e : Edge G) (h : w.dst = e.src) :
    (w.cons e h).dst = e.dst := rfl
@[simp, grind =] theorem Walk.length_cons (w : Walk G) (e : Edge G) (h : w.dst = e.src) :
    (w.cons e h).length = w.length + 1 := rfl
@[simp, grind =] theorem Walk.src_comp (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src) :
    (w₁.comp w₂ h).src = w₁.src := rfl
@[simp, grind =] theorem Walk.dst_comp (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src) :
    (w₁.comp w₂ h).dst = w₂.dst := rfl
@[simp, grind =] theorem Walk.length_comp (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src) :
    (w₁.comp w₂ h).length = w₁.length + w₂.length := by
  rcases w₁ with ⟨x₁, y₁, p₁⟩; rcases w₂ with ⟨x₂, y₂, p₂⟩; change y₁ = x₂ at h; subst h
  change @Quiver.Path.length V ⟨G.AdjHom⟩ _ _ (p₁.comp p₂) =
    @Quiver.Path.length V ⟨G.AdjHom⟩ _ _ p₁ + @Quiver.Path.length V ⟨G.AdjHom⟩ _ _ p₂
  induction p₂ with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
/-- Induction principle for bundled walks `w : Walk G`. -/
@[elab_as_elim] theorem Walk.induction {motive : Walk G → Prop} (nil : ∀ x : V, motive (Walk.nil x))
    (cons : ∀ (w : Walk G) (e : Edge G) (h : w.dst = e.src), motive w → motive (w.cons e h)) :
    ∀ w : Walk G, motive w := by
  rintro ⟨x, y, p⟩
  induction p with
  | nil => exact nil x
  | @cons y z p a ih => exact cons ⟨x, y, p⟩ (Edge.mk' a.down) rfl ih
/-- A walk of length zero is the trivial walk at its source. -/
theorem Walk.eq_nil_of_length_zero {w : Walk G} (h : w.length = 0) : w = Walk.nil w.src := by
  rcases w with ⟨x, y, p⟩; cases p with | nil => rfl | cons _ _ => simp [Walk.length_def] at h

/-- A walk is *simple* (`IsSimple`) if it repeats no vertex. -/
def Walk.IsSimple (w : Walk G) : Prop := w.2.2.IsPath
/-- A walk is a *loop* (`IsLoop`) if it has length at least 1 and equal endpoints. -/
def Walk.IsLoop (w : Walk G) : Prop := w.src = w.dst ∧ 1 ≤ w.length
theorem Walk.isSimple_def (w : Walk G) : w.IsSimple ↔ w.2.2.IsPath := Iff.rfl
theorem Walk.isLoop_def (w : Walk G) : w.IsLoop ↔ w.src = w.dst ∧ 1 ≤ w.length := Iff.rfl
@[simp] theorem Walk.isSimple_nil (x : V) : (Walk.nil x : Walk G).IsSimple :=
  TauCeti.ArrowWalk.isPath_nil x
@[simp] theorem Walk.not_isLoop_nil (x : V) : ¬(Walk.nil x : Walk G).IsLoop := by
  simp [Walk.isLoop_def]
/-- A simple walk with equal endpoints has length zero. -/
theorem Walk.length_eq_zero_of_isSimple_of_src_eq_dst {w : Walk G}
    (hw : w.IsSimple) (hsd : w.src = w.dst) : w.length = 0 := by
  rcases w with ⟨x, y, p⟩; change x = y at hsd; subst hsd; rw [Walk.isSimple_def] at hw
  cases p with
  | nil => rfl
  | cons q _ =>
    exact absurd (@Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ q)
      hw.target_notMem_vertices_of_cons
/-- A simple walk is never a loop. -/
theorem Walk.not_isLoop_of_isSimple {w : Walk G} (hw : w.IsSimple) : ¬w.IsLoop := by
  intro ⟨hsd, hlen⟩; have := Walk.length_eq_zero_of_isSimple_of_src_eq_dst hw hsd; omega

/-- Subtype of simple walks in `G`. -/
abbrev SimpleWalk (G : Digraph V) := {w : Walk G // w.IsSimple}
private theorem walk_vertices_injective : Function.Injective (fun w : Walk G ↦ w.2.2.vertices) := by
  rintro ⟨x₁, y₁, p₁⟩ ⟨x₂, y₂, p₂⟩ h
  have hs : x₁ = x₂ := Option.some.inj <| by
    simpa [@Quiver.Path.vertices_head? V ⟨G.AdjHom⟩ x₁ y₁ p₁,
      @Quiver.Path.vertices_head? V ⟨G.AdjHom⟩ x₂ y₂ p₂] using congrArg List.head? h
  have ht : y₁ = y₂ := Option.some.inj <| by
    simpa [TauCeti.ArrowWalk.vertices_getLast?] using congrArg List.getLast? h
  subst hs ht; exact Sigma.ext rfl
    (heq_of_eq (Sigma.ext rfl (heq_of_eq (TauCeti.ArrowWalk.vertices_injective h))))
/-- Countability of `Walk G` when `V` is countable. -/
scoped instance instCountableWalk [Countable V] : Countable (Walk G) :=
  walk_vertices_injective.countable
/-- Finiteness of `SimpleWalk G` when `V` is finite. -/
scoped instance instFiniteSimpleWalk [Finite V] : Finite (SimpleWalk G) := by
  have := Fintype.ofFinite V
  exact Finite.of_injective (fun w : SimpleWalk G ↦ (⟨w.1.2.2.vertices,
    (TauCeti.ArrowWalk.isPath_def _).1 w.2⟩ : {l : List V // l.Nodup}))
    fun _ _ h ↦ Subtype.ext (walk_vertices_injective (congrArg Subtype.val h))
/-- `Fintype` instance for `SimpleWalk G` when `V` is finite. -/
noncomputable scoped instance instFintypeSimpleWalk [Fintype V] : Fintype (SimpleWalk G) :=
  Fintype.ofFinite (SimpleWalk G)

/-- Sequence of directed edges traversed by a walk `w`, in order with multiplicities. -/
def Walk.edgeList (w : Walk G) : List (Edge G) := w.2.2.arrows.map (G.sigmaAdjHomEquiv)
theorem Walk.edgeList_def (w : Walk G) : w.edgeList = w.2.2.arrows.map (G.sigmaAdjHomEquiv) := rfl
@[simp, grind =] theorem Walk.edgeList_nil (x : V) : (Walk.nil x : Walk G).edgeList = [] := by
  rw [Walk.edgeList_def, Walk.nil_def]; simp only [TauCeti.ArrowWalk.arrows_nil, List.map_nil]
@[simp, grind =] theorem Walk.edgeList_single (e : Edge G) : (Walk.single e).edgeList = [e] := by
  rw [Walk.edgeList_def, Walk.single_def]
  simp only [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
    List.map_singleton]
  exact congrArg (fun x ↦ [x]) (Subtype.ext (G.sigmaAdjHomEquiv_apply_coe _))
@[simp, grind =] theorem Walk.edgeList_cons (w : Walk G) (e : Edge G) (h : w.dst = e.src) :
    (w.cons e h).edgeList = w.edgeList ++ [e] := by
  rcases w with ⟨x, y, p⟩; change y = e.src at h; subst h
  change (p.cons ⟨e.adj⟩).arrows.map G.sigmaAdjHomEquiv = p.arrows.map G.sigmaAdjHomEquiv ++ [e]
  rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton]
  exact congrArg (p.arrows.map G.sigmaAdjHomEquiv ++ [·])
    (Subtype.ext (G.sigmaAdjHomEquiv_apply_coe _))
@[simp, grind =] theorem Walk.edgeList_comp (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src) :
    (w₁.comp w₂ h).edgeList = w₁.edgeList ++ w₂.edgeList := by
  rcases w₁ with ⟨x₁, y₁, p₁⟩; rcases w₂ with ⟨x₂, y₂, p₂⟩; change y₁ = x₂ at h; subst h
  change (p₁.comp p₂).arrows.map G.sigmaAdjHomEquiv =
    p₁.arrows.map G.sigmaAdjHomEquiv ++ p₂.arrows.map G.sigmaAdjHomEquiv
  rw [TauCeti.ArrowWalk.arrows_comp, List.map_append]
@[simp, grind =] theorem Walk.length_edgeList (w : Walk G) : w.edgeList.length = w.length := by
  simp [Walk.edgeList_def, Walk.length_def]
theorem Walk.edgeList_nodup_of_isSimple {w : Walk G} (hw : w.IsSimple) : w.edgeList.Nodup :=
  hw.nodup_arrows.map G.sigmaAdjHomEquiv.injective

/-- Multiplicity of edge `e` in walk `w`. -/
noncomputable def Walk.edgeCount (e : Edge G) (w : Walk G) : ℕ := by
  classical exact w.edgeList.count e
private lemma list_count_congr_beq {α : Type*} (b₁ b₂ : BEq α) (hb₁ : @LawfulBEq α b₁)
    (hb₂ : @LawfulBEq α b₂) (a : α) (l : List α) : @List.count α b₁ a l = @List.count α b₂ a l := by
  rw [@List.count_eq_countP α b₁, @List.count_eq_countP α b₂]
  exact List.countP_congr fun x _ ↦ (@beq_iff_eq α b₁ hb₁ x a).trans (@beq_iff_eq α b₂ hb₂ x a).symm
theorem Walk.edgeCount_eq_count [DecidableEq V] (e : Edge G) (w : Walk G) :
    w.edgeCount e = w.edgeList.count e := by
  classical exact list_count_congr_beq _ _ inferInstance inferInstance e w.edgeList
private lemma walk_edgeCount_eq_count_edge [DecidableEq (Edge G)] (e : Edge G) (w : Walk G) :
    w.edgeCount e = w.edgeList.count e := by
  classical exact list_count_congr_beq _ _ inferInstance inferInstance e w.edgeList
@[simp, grind =] theorem Walk.edgeCount_nil (e : Edge G) (x : V) :
    (Walk.nil x : Walk G).edgeCount e = 0 := by
  classical rw [Walk.edgeCount_eq_count, Walk.edgeList_nil, List.count_nil]
@[simp, grind =] theorem Walk.edgeCount_single (e e' : Edge G) :
    (Walk.single e').edgeCount e = by classical exact if e' = e then 1 else 0 := by
  classical
  rw [Walk.edgeCount_eq_count, Walk.edgeList_single, List.count_singleton]
  simp only [beq_iff_eq]
theorem Walk.edgeCount_single_self (e : Edge G) : (Walk.single e).edgeCount e = 1 := by simp
theorem Walk.edgeCount_single_of_ne {e e' : Edge G} (h : e' ≠ e) :
    (Walk.single e').edgeCount e = 0 := by simp [h]
@[simp, grind =] theorem Walk.edgeCount_cons (w : Walk G) (e e' : Edge G) (h : w.dst = e'.src) :
    (w.cons e' h).edgeCount e = w.edgeCount e + by classical exact if e' = e then 1 else 0 := by
  classical
  rw [Walk.edgeCount_eq_count, Walk.edgeCount_eq_count, Walk.edgeList_cons,
    List.count_append, List.count_singleton]
  simp only [beq_iff_eq]
@[simp, grind =] theorem Walk.edgeCount_comp (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src) (e : Edge G) :
    (w₁.comp w₂ h).edgeCount e = w₁.edgeCount e + w₂.edgeCount e := by
  classical
  rw [Walk.edgeCount_eq_count, Walk.edgeCount_eq_count, Walk.edgeCount_eq_count,
    Walk.edgeList_comp, List.count_append]
theorem Walk.edgeCount_le_one_of_isSimple {w : Walk G} (hw : w.IsSimple) (e : Edge G) :
    w.edgeCount e ≤ 1 := by
  classical
  rw [walk_edgeCount_eq_count_edge]
  exact (@List.nodup_iff_count_le_one (Edge G) instBEqOfDecidableEq _).1
    (Walk.edgeList_nodup_of_isSimple hw) e
@[simp, grind =] theorem Walk.edgeCount_pos_iff_mem_edgeList (e : Edge G) (w : Walk G) :
    0 < w.edgeCount e ↔ e ∈ w.edgeList := by
  classical
  rw [walk_edgeCount_eq_count_edge, @List.count_pos_iff (Edge G) instBEqOfDecidableEq _]
theorem Walk.sum_edgeCount_eq_length [Fintype V] (w : Walk G) :
    ∑ e : Edge G, w.edgeCount e = w.length := by
  classical
  simp_rw [walk_edgeCount_eq_count_edge]; rw [← Walk.length_edgeList w]
  induction w.edgeList with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, beq_iff_eq, List.length_cons]
    rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq]; simp

/-- Predicate expressing that edge `e` appears in walk `w` (`e ∈ w`). -/
def Walk.memEdge (e : Edge G) (w : Walk G) : Prop := e ∈ w.edgeList
theorem Walk.memEdge_def (e : Edge G) (w : Walk G) : w.memEdge e ↔ e ∈ w.edgeList := Iff.rfl
@[simp] theorem Walk.not_memEdge_nil (e : Edge G) (x : V) :
    ¬(Walk.nil x : Walk G).memEdge e := by simp [Walk.memEdge_def]
@[simp, grind =] theorem Walk.memEdge_single (e e' : Edge G) :
    (Walk.single e').memEdge e ↔ e = e' := by simp [Walk.memEdge_def]
@[simp, grind =] theorem Walk.memEdge_cons (w : Walk G) (e e' : Edge G) (h : w.dst = e'.src) :
    (w.cons e' h).memEdge e ↔ w.memEdge e ∨ e = e' := by simp [Walk.memEdge_def]
@[simp, grind =] theorem Walk.memEdge_comp (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src) (e : Edge G) :
    (w₁.comp w₂ h).memEdge e ↔ w₁.memEdge e ∨ w₂.memEdge e := by simp [Walk.memEdge_def]
theorem Walk.edgeCount_pos_iff_memEdge (e : Edge G) (w : Walk G) :
    0 < w.edgeCount e ↔ w.memEdge e := Walk.edgeCount_pos_iff_mem_edgeList e w

/-- Predicate expressing that every edge traversed by `w` lies in `A` (`w ⊆ A`). -/
def Walk.edgesSubset (A : Set (Edge G)) (w : Walk G) : Prop := ∀ e ∈ w.edgeList, e ∈ A
theorem Walk.edgesSubset_def (A : Set (Edge G)) (w : Walk G) :
    w.edgesSubset A ↔ ∀ e ∈ w.edgeList, e ∈ A := Iff.rfl
theorem Walk.edgesSubset_iff_memEdge (A : Set (Edge G)) (w : Walk G) :
    w.edgesSubset A ↔ ∀ e, w.memEdge e → e ∈ A := Iff.rfl
@[simp] theorem Walk.edgesSubset_nil (A : Set (Edge G)) (x : V) :
    (Walk.nil x : Walk G).edgesSubset A := by simp [Walk.edgesSubset_def]
@[simp] theorem Walk.edgesSubset_single (A : Set (Edge G)) (e : Edge G) :
    (Walk.single e).edgesSubset A ↔ e ∈ A := by simp [Walk.edgesSubset_def]
@[simp] theorem Walk.edgesSubset_cons (A : Set (Edge G)) (w : Walk G) (e : Edge G)
    (h : w.dst = e.src) : (w.cons e h).edgesSubset A ↔ w.edgesSubset A ∧ e ∈ A := by
  simp [Walk.edgesSubset_def, or_imp, forall_and]
@[simp] theorem Walk.edgesSubset_comp (A : Set (Edge G)) (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src) :
    (w₁.comp w₂ h).edgesSubset A ↔ w₁.edgesSubset A ∧ w₂.edgesSubset A := by
  simp [Walk.edgesSubset_def, or_imp, forall_and]

/-- Extract a simple walk with the same endpoints and subset of edges by erasing loops. -/
noncomputable def Walk.eraseLoops (w : Walk G) : SimpleWalk G :=
  let h := w.2.2.exists_isPath_arrows_subset; ⟨⟨w.src, w.dst, h.choose⟩, h.choose_spec.1⟩
@[simp, grind =] theorem Walk.eraseLoops_src (w : Walk G) :
    (w.eraseLoops : Walk G).src = w.src := rfl
@[simp, grind =] theorem Walk.eraseLoops_dst (w : Walk G) :
    (w.eraseLoops : Walk G).dst = w.dst := rfl
theorem Walk.eraseLoops_memEdge {w : Walk G} {e : Edge G}
    (he : (w.eraseLoops : Walk G).memEdge e) : w.memEdge e := by
  dsimp only [Walk.eraseLoops, Walk.memEdge, Walk.edgeList] at he ⊢
  rw [List.mem_map] at he ⊢; obtain ⟨a, ha, rfl⟩ := he
  exact ⟨a, w.2.2.exists_isPath_arrows_subset.choose_spec.2 ha, rfl⟩
theorem Walk.eraseLoops_edgesSubset {w : Walk G} {A : Set (Edge G)} (hA : w.edgesSubset A) :
    (w.eraseLoops : Walk G).edgesSubset A := fun _ he ↦ hA _ (Walk.eraseLoops_memEdge he)
theorem Walk.eraseLoops_edgeCount_le (w : Walk G) (e : Edge G) :
    (w.eraseLoops : Walk G).edgeCount e ≤ w.edgeCount e := by
  have h1 := Walk.edgeCount_le_one_of_isSimple w.eraseLoops.2 e
  by_cases he : (w.eraseLoops : Walk G).memEdge e
  · have hw := (Walk.edgeCount_pos_iff_memEdge e w).2 (Walk.eraseLoops_memEdge he); omega
  · have h0 : (w.eraseLoops : Walk G).edgeCount e = 0 := by
      by_contra hne; exact he ((Walk.edgeCount_pos_iff_memEdge e _).1 (Nat.pos_of_ne_zero hne))
    omega
theorem Walk.eraseLoops_length_le (w : Walk G) : (w.eraseLoops : Walk G).length ≤ w.length := by
  classical
  rw [← Walk.length_edgeList, ← Walk.length_edgeList]
  have hsub : (w.eraseLoops : Walk G).edgeList.toFinset ⊆ w.edgeList.toFinset :=
    fun e he ↦ List.mem_toFinset.2 (Walk.eraseLoops_memEdge (List.mem_toFinset.1 he))
  calc (w.eraseLoops : Walk G).edgeList.length
      = (w.eraseLoops : Walk G).edgeList.toFinset.card :=
          (List.toFinset_card_of_nodup (Walk.edgeList_nodup_of_isSimple w.eraseLoops.2)).symm
    _ ≤ w.edgeList.toFinset.card := Finset.card_le_card hsub
    _ ≤ w.edgeList.length := List.toFinset_card_le w.edgeList
end Walks

section WeightedDistances
variable {V : Type*} {G : Digraph V}

/-- Weighted length `L_ξ(w) = ∑_{e ∈ w} ξ(e)` of a walk for a real-valued edge metric `ξ`. -/
noncomputable def walkLength (ξ : Edge G → ℝ) (w : Walk G) : ℝ := (w.edgeList.map ξ).sum
theorem walkLength_def (ξ : Edge G → ℝ) (w : Walk G) :
    walkLength ξ w = (w.edgeList.map ξ).sum := rfl
@[simp, grind =] theorem walkLength_nil (ξ : Edge G → ℝ) (x : V) :
    walkLength ξ (Walk.nil x) = 0 := by simp [walkLength_def]
@[simp, grind =] theorem walkLength_single (ξ : Edge G → ℝ) (e : Edge G) :
    walkLength ξ (Walk.single e) = ξ e := by simp [walkLength_def]
@[simp, grind =] theorem walkLength_cons (ξ : Edge G → ℝ) (w : Walk G) (e : Edge G)
    (h : w.dst = e.src) : walkLength ξ (w.cons e h) = walkLength ξ w + ξ e := by
  simp [walkLength_def]
@[simp, grind =] theorem walkLength_comp (ξ : Edge G → ℝ) (w₁ w₂ : Walk G) (h : w₁.dst = w₂.src) :
    walkLength ξ (w₁.comp w₂ h) = walkLength ξ w₁ + walkLength ξ w₂ := by simp [walkLength_def]
theorem walkLength_nonneg {ξ : Edge G → ℝ} (hξ : ∀ e, 0 ≤ ξ e) (w : Walk G) : 0 ≤ walkLength ξ w :=
  List.sum_nonneg fun _ hr ↦ by obtain ⟨e, _, rfl⟩ := List.mem_map.1 hr; exact hξ e
theorem walkLength_mono {ξ₁ ξ₂ : Edge G → ℝ} (hξ : ∀ e, ξ₁ e ≤ ξ₂ e) (w : Walk G) :
    walkLength ξ₁ w ≤ walkLength ξ₂ w := List.sum_le_sum fun e _ ↦ hξ e

private lemma list_sum_map_eq_sum_count {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (l : List α) (f : α → M) : (l.map f).sum = ∑ a : α, l.count a • f a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
    have hsplit : (∑ a : α, (xs.count a + (if x = a then 1 else 0)) • f a) =
        (∑ a : α, xs.count a • f a) + ∑ a : α, (if x = a then 1 else 0) • f a := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ add_nsmul (f a) _ _
    have hx : ∑ a : α, (if x = a then 1 else 0) • f a = f x := by
      rw [Finset.sum_eq_single x (fun b _ hb ↦ by simp [hb.symm])
        (fun h ↦ absurd (Finset.mem_univ x) h)]; simp
    rw [hsplit, hx, add_comm]

theorem walkLength_eq_sum_edgeCount [Fintype V] (ξ : Edge G → ℝ) (w : Walk G) :
    walkLength ξ w = ∑ e : Edge G, (w.edgeCount e : ℝ) * ξ e := by
  classical
  simp_rw [walkLength_def, walk_edgeCount_eq_count_edge]
  rw [list_sum_map_eq_sum_count]; exact Finset.sum_congr rfl fun e _ ↦ nsmul_eq_mul _ _

/-- Extended-nonnegative weighted length `L_ξ(w)` for `ξ : Edge G → ℝ≥0∞`. -/
noncomputable def walkLengthENN (ξ : Edge G → ℝ≥0∞) (w : Walk G) : ℝ≥0∞ := (w.edgeList.map ξ).sum
theorem walkLengthENN_def (ξ : Edge G → ℝ≥0∞) (w : Walk G) :
    walkLengthENN ξ w = (w.edgeList.map ξ).sum := rfl
@[simp, grind =] theorem walkLengthENN_nil (ξ : Edge G → ℝ≥0∞) (x : V) :
    walkLengthENN ξ (Walk.nil x) = 0 := by simp [walkLengthENN_def]
@[simp, grind =] theorem walkLengthENN_single (ξ : Edge G → ℝ≥0∞) (e : Edge G) :
    walkLengthENN ξ (Walk.single e) = ξ e := by simp [walkLengthENN_def]
@[simp, grind =] theorem walkLengthENN_cons (ξ : Edge G → ℝ≥0∞) (w : Walk G) (e : Edge G)
    (h : w.dst = e.src) : walkLengthENN ξ (w.cons e h) = walkLengthENN ξ w + ξ e := by
  simp [walkLengthENN_def]
@[simp, grind =] theorem walkLengthENN_comp (ξ : Edge G → ℝ≥0∞) (w₁ w₂ : Walk G)
    (h : w₁.dst = w₂.src) :
    walkLengthENN ξ (w₁.comp w₂ h) = walkLengthENN ξ w₁ + walkLengthENN ξ w₂ := by
  simp [walkLengthENN_def]
theorem walkLengthENN_mono {ξ₁ ξ₂ : Edge G → ℝ≥0∞} (hξ : ∀ e, ξ₁ e ≤ ξ₂ e) (w : Walk G) :
    walkLengthENN ξ₁ w ≤ walkLengthENN ξ₂ w := List.sum_le_sum fun e _ ↦ hξ e
theorem walkLengthENN_eq_sum_edgeCount [Fintype V] (ξ : Edge G → ℝ≥0∞) (w : Walk G) :
    walkLengthENN ξ w = ∑ e : Edge G, (w.edgeCount e : ℝ≥0∞) * ξ e := by
  classical
  simp_rw [walkLengthENN_def, walk_edgeCount_eq_count_edge]
  rw [list_sum_map_eq_sum_count]; exact Finset.sum_congr rfl fun e _ ↦ nsmul_eq_mul _ _

/-- Embed a real edge weight function `ξ : Edge G → ℝ` into `Edge G → ℝ≥0∞`. -/
noncomputable def toENNReal (ξ : Edge G → ℝ) : Edge G → ℝ≥0∞ := fun e ↦ ENNReal.ofReal (ξ e)
theorem toENNReal_def (ξ : Edge G → ℝ) : toENNReal ξ = fun e ↦ ENNReal.ofReal (ξ e) := rfl
@[simp, grind =] theorem toENNReal_apply (ξ : Edge G → ℝ) (e : Edge G) :
    toENNReal ξ e = ENNReal.ofReal (ξ e) := rfl
theorem toENNReal_ne_top (ξ : Edge G → ℝ) (e : Edge G) :
    toENNReal ξ e ≠ ⊤ := ENNReal.ofReal_ne_top
theorem walkLengthENN_toENNReal {ξ : Edge G → ℝ} (hξ : ∀ e, 0 ≤ ξ e) (w : Walk G) :
    walkLengthENN (toENNReal ξ) w = ENNReal.ofReal (walkLength ξ w) := by
  induction w using Walk.induction with
  | nil x => simp
  | cons w e h ih => rw [walkLengthENN_cons, ih, walkLength_cons, toENNReal_apply,
      ENNReal.ofReal_add (walkLength_nonneg hξ w) (hξ e)]

private lemma list_sum_map_nodup_subset_le {α : Type*} (f : α → ℝ≥0∞) :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁ ⊆ l₂ → (l₁.map f).sum ≤ (l₂.map f).sum
  | [], _, _, _ => by simp
  | a :: as, l₂, hnd, hsub => by
    obtain ⟨m₁, m₂, hm⟩ := List.mem_iff_append.1 (hsub List.mem_cons_self)
    have hp : List.Perm l₂ (a :: (m₁ ++ m₂)) := by rw [hm]; exact List.perm_middle
    have hnd' := List.nodup_cons.1 hnd
    have hsub' : as ⊆ m₁ ++ m₂ := fun b hb ↦
      (List.mem_cons.1 (hp.subset (hsub (List.mem_cons_of_mem a hb)))).resolve_left
        (fun hba ↦ hnd'.1 (hba ▸ hb))
    calc ((a :: as).map f).sum = f a + (as.map f).sum := by simp
      _ ≤ f a + ((m₁ ++ m₂).map f).sum := by
          gcongr; exact list_sum_map_nodup_subset_le f hnd'.2 hsub'
      _ = (l₂.map f).sum := (hp.map f).sum_eq.symm
theorem walkLengthENN_eraseLoops_le (ξ : Edge G → ℝ≥0∞) (w : Walk G) :
    walkLengthENN ξ (w.eraseLoops : Walk G) ≤ walkLengthENN ξ w :=
  list_sum_map_nodup_subset_le ξ (Walk.edgeList_nodup_of_isSimple w.eraseLoops.2)
    (fun _ he ↦ Walk.eraseLoops_memEdge he)
theorem walkLength_eraseLoops_le {ξ : Edge G → ℝ} (hξ : ∀ e, 0 ≤ ξ e) (w : Walk G) :
    walkLength ξ (w.eraseLoops : Walk G) ≤ walkLength ξ w := by
  have h := walkLengthENN_eraseLoops_le (toENNReal ξ) w
  rwa [walkLengthENN_toENNReal hξ, walkLengthENN_toENNReal hξ,
    ENNReal.ofReal_le_ofReal_iff (walkLength_nonneg hξ w)] at h

/-- Directed extended-real distance `d_ξ(x, y)` induced by edge weights `ξ : Edge G → ℝ≥0∞`. -/
noncomputable def edistWeight (ξ : Edge G → ℝ≥0∞) (x y : V) : ℝ≥0∞ :=
  ⨅ w : {w : Walk G // w.src = x ∧ w.dst = y}, walkLengthENN ξ w.1
theorem edistWeight_def (ξ : Edge G → ℝ≥0∞) (x y : V) :
    edistWeight ξ x y = ⨅ w : {w : Walk G // w.src = x ∧ w.dst = y}, walkLengthENN ξ w.1 := rfl
theorem edistWeight_le_walkLengthENN (ξ : Edge G → ℝ≥0∞) {w : Walk G} {x y : V}
    (hs : w.src = x) (hd : w.dst = y) : edistWeight ξ x y ≤ walkLengthENN ξ w :=
  iInf_le (fun u : {u : Walk G // u.src = x ∧ u.dst = y} ↦ walkLengthENN ξ u.1) ⟨w, hs, hd⟩
@[simp] theorem edistWeight_self (ξ : Edge G → ℝ≥0∞) (x : V) : edistWeight ξ x x = 0 :=
  nonpos_iff_eq_zero.1 <| (edistWeight_le_walkLengthENN ξ (Walk.src_nil x)
    (Walk.dst_nil x)).trans_eq (walkLengthENN_nil ξ x)
theorem edistWeight_le_of_edge (ξ : Edge G → ℝ≥0∞) (e : Edge G) : edistWeight ξ e.src e.dst ≤ ξ e :=
  (edistWeight_le_walkLengthENN ξ (Walk.src_single e) (Walk.dst_single e)).trans_eq
    (walkLengthENN_single ξ e)
theorem edistWeight_triangle (ξ : Edge G → ℝ≥0∞) (x y z : V) :
    edistWeight ξ x z ≤ edistWeight ξ x y + edistWeight ξ y z := by
  rw [edistWeight_def, edistWeight_def, edistWeight_def]
  refine ENNReal.le_iInf_add_iInf fun w₁ w₂ ↦ ?_
  have hcomp := edistWeight_le_walkLengthENN ξ (w := w₁.1.comp w₂.1 (w₁.2.2.trans w₂.2.1.symm))
    w₁.2.1 w₂.2.2
  rwa [walkLengthENN_comp] at hcomp
theorem edistWeight_ne_top_iff_nonempty_walk {ξ : Edge G → ℝ≥0∞} (hξ : ∀ e, ξ e ≠ ⊤)
    (x y : V) : edistWeight ξ x y ≠ ⊤ ↔ ∃ w : Walk G, w.src = x ∧ w.dst = y := by
  constructor
  · intro hne; by_contra hnone; push Not at hnone
    have : IsEmpty {w : Walk G // w.src = x ∧ w.dst = y} := ⟨fun w ↦ hnone w.1 w.2.1 w.2.2⟩
    simp [edistWeight_def] at hne
  · rintro ⟨w, hs, hd⟩
    have hfin : walkLengthENN ξ w ≠ ⊤ := by
      clear hs hd; induction w using Walk.induction with
      | nil u => simp
      | cons w e h ih => rw [walkLengthENN_cons]; exact ENNReal.add_ne_top.2 ⟨ih, hξ e⟩
    exact ne_top_of_le_ne_top hfin (edistWeight_le_walkLengthENN ξ hs hd)
/-- When `V` is finite and a walk exists from `x` to `y`, some simple walk attains `edistWeight`. -/
theorem exists_simple_geodesic_of_nonempty_walk [Finite V] (ξ : Edge G → ℝ≥0∞) {x y : V}
    (hw : ∃ w : Walk G, w.src = x ∧ w.dst = y) :
    ∃ w : SimpleWalk G, w.1.src = x ∧ w.1.dst = y ∧ walkLengthENN ξ w.1 = edistWeight ξ x y := by
  let S : Set ℝ≥0∞ :=
    Set.range fun w : {w : SimpleWalk G // w.1.src = x ∧ w.1.dst = y} ↦ walkLengthENN ξ w.1.1
  obtain ⟨w₀, hs₀, hd₀⟩ := hw
  obtain ⟨_, ⟨w, rfl⟩, hr_min⟩ := (Set.finite_range _).exists_minimalFor id S
    ⟨_, ⟨⟨w₀.eraseLoops, hs₀, hd₀⟩, rfl⟩⟩
  refine ⟨w.1, w.2.1, w.2.2, le_antisymm ?_ (edistWeight_le_walkLengthENN ξ w.2.1 w.2.2)⟩
  refine le_iInf fun u ↦ ?_
  have hmem : walkLengthENN ξ (u.1.eraseLoops : Walk G) ∈ S :=
    ⟨⟨u.1.eraseLoops, u.2.1, u.2.2⟩, rfl⟩
  have hle : walkLengthENN ξ w.1.1 ≤ walkLengthENN ξ (u.1.eraseLoops : Walk G) := by
    by_contra hlt; exact hlt (hr_min hmem (lt_of_not_ge hlt).le)
  exact hle.trans (walkLengthENN_eraseLoops_le ξ u.1)

/-- Predicate expressing that `w` is a geodesic for `ξ : Edge G → ℝ≥0∞`. -/
def IsGeodesic (ξ : Edge G → ℝ≥0∞) (w : Walk G) : Prop :=
  walkLengthENN ξ w = edistWeight ξ w.src w.dst
theorem isGeodesic_def (ξ : Edge G → ℝ≥0∞) (w : Walk G) :
    IsGeodesic ξ w ↔ walkLengthENN ξ w = edistWeight ξ w.src w.dst := Iff.rfl
@[simp, grind =] theorem isGeodesic_iff (ξ : Edge G → ℝ≥0∞) (w : Walk G) :
    IsGeodesic ξ w ↔ walkLengthENN ξ w = edistWeight ξ w.src w.dst := Iff.rfl
theorem isGeodesic_nil (ξ : Edge G → ℝ≥0∞) (x : V) : IsGeodesic ξ (Walk.nil x) := by simp
theorem IsGeodesic.le_walkLengthENN {ξ : Edge G → ℝ≥0∞} {w u : Walk G}
    (hw : IsGeodesic ξ w) (hs : u.src = w.src) (hd : u.dst = w.dst) :
    walkLengthENN ξ w ≤ walkLengthENN ξ u := by
  rw [isGeodesic_iff] at hw; rw [hw]; exact edistWeight_le_walkLengthENN ξ hs hd

/-- Directed signed distance `d_ξ(x, y)` in `EReal` for an unsigned edge weight `ξ : Edge G → ℝ`. -/
noncomputable def signedDist (ξ : Edge G → ℝ) (x y : V) : EReal :=
  sInf {r : EReal | ∃ w : Walk G, w.src = x ∧ w.dst = y ∧ r = (walkLength ξ w : EReal)}
theorem signedDist_def (ξ : Edge G → ℝ) (x y : V) :
    signedDist ξ x y =
      sInf {r : EReal | ∃ w : Walk G, w.src = x ∧ w.dst = y ∧ r = (walkLength ξ w : EReal)} := rfl
theorem signedDist_le_walkLength (ξ : Edge G → ℝ) {w : Walk G} {x y : V}
    (hs : w.src = x) (hd : w.dst = y) : signedDist ξ x y ≤ (walkLength ξ w : EReal) :=
  sInf_le ⟨w, hs, hd, rfl⟩
theorem signedDist_self_le_zero (ξ : Edge G → ℝ) (x : V) : signedDist ξ x x ≤ 0 :=
  (signedDist_le_walkLength ξ (Walk.src_nil x) (Walk.dst_nil x)).trans_eq (by simp)
private lemma walk_of_signedDist_ne_top {ξ : Edge G → ℝ} {a b : V}
    (hab : signedDist ξ a b ≠ ⊤) : ∃ w : Walk G, w.src = a ∧ w.dst = b := by
  by_contra hnone; push Not at hnone
  have hempty : {r : EReal | ∃ w : Walk G, w.src = a ∧ w.dst = b ∧
      r = (walkLength ξ w : EReal)} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨w, hs, hd, -⟩; exact hnone w hs hd
  rw [signedDist_def, hempty, sInf_empty] at hab; exact hab rfl
theorem signedDist_triangle (ξ : Edge G → ℝ) {x y z : V}
    (hxy : signedDist ξ x y ≠ ⊤) (hyz : signedDist ξ y z ≠ ⊤) :
    signedDist ξ x z ≤ signedDist ξ x y + signedDist ξ y z := by
  have le_bot : ∀ {d : EReal}, (∀ r : ℝ, d ≤ (r : EReal)) → d = ⊥ := fun {d} hd ↦ by
    cases d using EReal.rec with
    | bot => rfl
    | coe c => exact absurd (hd (c - 1)) (by norm_cast; linarith)
    | top => exact absurd (hd 0) (by simp)
  have bot_case : ∀ {a b c : V}, signedDist ξ a b = ⊥ →
      (∃ w : Walk G, w.src = b ∧ w.dst = c) → signedDist ξ a c = ⊥ := by
    intro a b c hab ⟨w₂, hs₂, hd₂⟩; refine le_bot fun r ↦ ?_
    obtain ⟨_, ⟨w₁, hs₁, hd₁, rfl⟩, hr₁⟩ := sInf_lt_iff.1 (show signedDist ξ a b <
      ((r - walkLength ξ w₂ : ℝ) : EReal) by rw [hab]; exact EReal.bot_lt_coe _)
    have hcomp := signedDist_le_walkLength ξ (w := w₁.comp w₂ (hd₁.trans hs₂.symm)) hs₁ hd₂
    rw [walkLength_comp] at hcomp
    exact hcomp.trans (EReal.coe_le_coe_iff.2 (by have := EReal.coe_lt_coe_iff.1 hr₁; linarith))
  by_cases hbot1 : signedDist ξ x y = ⊥
  · rw [hbot1, EReal.bot_add]
    exact le_of_eq (bot_case hbot1 (walk_of_signedDist_ne_top hyz))
  by_cases hbot2 : signedDist ξ y z = ⊥
  · obtain ⟨w₁, hs₁, hd₁⟩ := walk_of_signedDist_ne_top hxy
    rw [hbot2, EReal.add_bot]; refine le_of_eq (le_bot fun r ↦ ?_)
    obtain ⟨_, ⟨w₂, hs₂, hd₂, rfl⟩, hr₂⟩ := sInf_lt_iff.1 (show signedDist ξ y z <
      ((r - walkLength ξ w₁ : ℝ) : EReal) by rw [hbot2]; exact EReal.bot_lt_coe _)
    have hcomp := signedDist_le_walkLength ξ (w := w₁.comp w₂ (hd₁.trans hs₂.symm)) hs₁ hd₂
    rw [walkLength_comp] at hcomp
    exact hcomp.trans (EReal.coe_le_coe_iff.2 (by have := EReal.coe_lt_coe_iff.1 hr₂; linarith))
  rw [add_comm (signedDist ξ x y), ← EReal.sub_le_iff_le_add (.inl hbot1) (.inl hxy),
    signedDist_def]
  refine le_sInf fun r ⟨w₂, hs₂, hd₂, hr⟩ ↦ ?_; subst hr
  rw [EReal.sub_le_iff_le_add (by simp) (by simp), add_comm,
    ← EReal.sub_le_iff_le_add (by simp) (by simp), signedDist_def]
  refine le_sInf fun r₁ ⟨w₁, hs₁, hd₁, hr₁⟩ ↦ ?_; subst hr₁
  rw [EReal.sub_le_iff_le_add (by simp) (by simp)]
  have hcomp := signedDist_le_walkLength ξ (w := w₁.comp w₂ (hd₁.trans hs₂.symm)) hs₁ hd₂
  rwa [walkLength_comp, EReal.coe_add] at hcomp
end WeightedDistances

section FlowsAndTransport
variable {α : Type*}

/-- Probability distributions `𝒫(α)` on `α`: nonnegative functions with total sum `1`. -/
def ProbDistSet (α : Type*) : Set (α → ℝ) := {p | (∀ a, 0 ≤ p a) ∧ HasSum p 1}
theorem probDistSet_def (α : Type*) : ProbDistSet α = {p | (∀ a, 0 ≤ p a) ∧ HasSum p 1} := rfl
@[simp, grind =] theorem mem_probDistSet_iff {p : α → ℝ} :
    p ∈ ProbDistSet α ↔ (∀ a, 0 ≤ p a) ∧ HasSum p 1 := Iff.rfl
theorem mem_probDistSet_iff_sum [Fintype α] {p : α → ℝ} :
    p ∈ ProbDistSet α ↔ (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 :=
  ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, (h1.unique (hasSum_fintype p)).symm⟩,
    fun ⟨h0, h1⟩ ↦ ⟨h0, h1 ▸ hasSum_fintype p⟩⟩
theorem ProbDistSet.nonneg {p : α → ℝ} (hp : p ∈ ProbDistSet α) (a : α) : 0 ≤ p a := hp.1 a
theorem ProbDistSet.hasSum {p : α → ℝ} (hp : p ∈ ProbDistSet α) : HasSum p 1 := hp.2
theorem ProbDistSet.summable {p : α → ℝ} (hp : p ∈ ProbDistSet α) : Summable p := hp.2.summable
theorem ProbDistSet.tsum_eq_one {p : α → ℝ} (hp : p ∈ ProbDistSet α) : ∑' a, p a = 1 :=
  hp.2.tsum_eq
theorem ProbDistSet.le_one {p : α → ℝ} (hp : p ∈ ProbDistSet α) (a : α) : p a ≤ 1 :=
  (hp.2.summable.le_tsum a fun b _ ↦ hp.1 b).trans_eq hp.2.tsum_eq
theorem convex_probDistSet (α : Type*) : Convex ℝ (ProbDistSet α) := by
  rintro p hp q hq a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x)), ?_⟩
  have h := (hp.2.mul_left a).add (hq.2.mul_left b); rwa [mul_one, mul_one, hab] at h
theorem isCompact_probDistSet [Finite α] : IsCompact (ProbDistSet α) := by
  have := Fintype.ofFinite α
  have hsub : ProbDistSet α ⊆ Set.pi Set.univ fun _ : α ↦ Set.Icc (0 : ℝ) 1 :=
    fun p hp x _ ↦ ⟨hp.1 x, ProbDistSet.le_one hp x⟩
  have hclosed : IsClosed (ProbDistSet α) := by
    have heq : ProbDistSet α =
        (⋂ a : α, {p : α → ℝ | 0 ≤ p a}) ∩ {p : α → ℝ | ∑ a, p a = 1} := by
      ext p; rw [mem_probDistSet_iff_sum]; simp
    rw [heq]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

variable {V : Type*}

/-- Source marginal `π⁻[γ](x) = ∑ y, γ (x, y)` of a joint function `γ : V × V → ℝ`. -/
noncomputable def margSrc [Fintype V] (γ : V × V → ℝ) (x : V) : ℝ := ∑ y : V, γ (x, y)
/-- Target marginal `π⁺[γ](y) = ∑ x, γ (x, y)` of a joint function `γ : V × V → ℝ`. -/
noncomputable def margDst [Fintype V] (γ : V × V → ℝ) (y : V) : ℝ := ∑ x : V, γ (x, y)
theorem margSrc_def [Fintype V] (γ : V × V → ℝ) (x : V) : margSrc γ x = ∑ y : V, γ (x, y) := rfl
theorem margDst_def [Fintype V] (γ : V × V → ℝ) (y : V) : margDst γ y = ∑ x : V, γ (x, y) := rfl
@[simp, grind =] theorem margSrc_add [Fintype V] (γ₁ γ₂ : V × V → ℝ) :
    margSrc (γ₁ + γ₂) = margSrc γ₁ + margSrc γ₂ := by
  ext x; simp [margSrc_def, Finset.sum_add_distrib]
@[simp, grind =] theorem margDst_add [Fintype V] (γ₁ γ₂ : V × V → ℝ) :
    margDst (γ₁ + γ₂) = margDst γ₁ + margDst γ₂ := by
  ext y; simp [margDst_def, Finset.sum_add_distrib]
@[simp, grind =] theorem margSrc_smul [Fintype V] (c : ℝ) (γ : V × V → ℝ) :
    margSrc (c • γ) = c • margSrc γ := by ext x; simp [margSrc_def, Finset.mul_sum]
@[simp, grind =] theorem margDst_smul [Fintype V] (c : ℝ) (γ : V × V → ℝ) :
    margDst (c • γ) = c • margDst γ := by ext y; simp [margDst_def, Finset.mul_sum]
@[simp, grind =] theorem margSrc_sub [Fintype V] (γ₁ γ₂ : V × V → ℝ) :
    margSrc (γ₁ - γ₂) = margSrc γ₁ - margSrc γ₂ := by
  ext x; simp [margSrc_def, Finset.sum_sub_distrib]
@[simp, grind =] theorem margDst_sub [Fintype V] (γ₁ γ₂ : V × V → ℝ) :
    margDst (γ₁ - γ₂) = margDst γ₁ - margDst γ₂ := by
  ext y; simp [margDst_def, Finset.sum_sub_distrib]
theorem margSrc_mem_probDistSet [Fintype V] {γ : V × V → ℝ} (hγ : γ ∈ ProbDistSet (V × V)) :
    margSrc γ ∈ ProbDistSet V := by
  rw [mem_probDistSet_iff_sum] at hγ ⊢
  refine ⟨fun x ↦ Finset.sum_nonneg fun y _ ↦ hγ.1 (x, y), ?_⟩
  simp_rw [margSrc_def]; rw [← Fintype.sum_prod_type]; exact hγ.2
theorem margDst_mem_probDistSet [Fintype V] {γ : V × V → ℝ} (hγ : γ ∈ ProbDistSet (V × V)) :
    margDst γ ∈ ProbDistSet V := by
  rw [mem_probDistSet_iff_sum] at hγ ⊢
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ hγ.1 (x, y), ?_⟩
  simp_rw [margDst_def]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hγ.2
theorem continuous_margSrc [Fintype V] : Continuous (margSrc (V := V)) :=
  continuous_pi fun x ↦ by simp only [margSrc_def]; fun_prop
theorem continuous_margDst [Fintype V] : Continuous (margDst (V := V)) :=
  continuous_pi fun y ↦ by simp only [margDst_def]; fun_prop

/-- Set `Π(μ, ν)` of transport couplings between `μ` and `ν`. -/
def PiCouplings [Fintype V] (μ ν : V → ℝ) : Set (V × V → ℝ) :=
  {γ ∈ ProbDistSet (V × V) | margSrc γ = μ ∧ margDst γ = ν}
theorem piCouplings_def [Fintype V] (μ ν : V → ℝ) :
    PiCouplings μ ν = {γ ∈ ProbDistSet (V × V) | margSrc γ = μ ∧ margDst γ = ν} := rfl
@[simp, grind =] theorem mem_piCouplings_iff [Fintype V] {μ ν : V → ℝ} {γ : V × V → ℝ} :
    γ ∈ PiCouplings μ ν ↔ γ ∈ ProbDistSet (V × V) ∧ margSrc γ = μ ∧ margDst γ = ν := Iff.rfl
theorem convex_piCouplings [Fintype V] (μ ν : V → ℝ) : Convex ℝ (PiCouplings μ ν) := by
  rintro γ₁ h₁ γ₂ h₂ a b ha hb hab
  refine ⟨convex_probDistSet (V × V) h₁.1 h₂.1 ha hb hab, ?_, ?_⟩
  · rw [margSrc_add, margSrc_smul, margSrc_smul, h₁.2.1, h₂.2.1, ← add_smul, hab, one_smul]
  · rw [margDst_add, margDst_smul, margDst_smul, h₁.2.2, h₂.2.2, ← add_smul, hab, one_smul]
theorem isClosed_piCouplings [Fintype V] (μ ν : V → ℝ) : IsClosed (PiCouplings μ ν) := by
  have heq : PiCouplings μ ν =
      ProbDistSet (V × V) ∩ {γ | margSrc γ = μ} ∩ {γ | margDst γ = ν} := by ext γ; simp [and_assoc]
  rw [heq]; exact (isCompact_probDistSet.isClosed.inter
    (isClosed_eq continuous_margSrc continuous_const)).inter
    (isClosed_eq continuous_margDst continuous_const)
theorem isCompact_piCouplings [Fintype V] (μ ν : V → ℝ) : IsCompact (PiCouplings μ ν) :=
  isCompact_probDistSet.of_isClosed_subset (isClosed_piCouplings μ ν) (fun _ h ↦ h.1)

variable {G : Digraph V}

/-- Transport plan `γ[q](x, y) = ∑_{w ∈ Path_{xy}(G)} q(w)` induced by a path profile `q`. -/
noncomputable def transportPlan (q : Walk G → ℝ) (p : V × V) : ℝ :=
  ∑' w : {w : Walk G // w.src = p.1 ∧ w.dst = p.2}, q w.1
theorem transportPlan_def (q : Walk G → ℝ) (p : V × V) :
    transportPlan q p = ∑' w : {w : Walk G // w.src = p.1 ∧ w.dst = p.2}, q w.1 := rfl
private def walkPairFiberEquiv (G : Digraph V) :
    (Σ p : V × V, {w : Walk G // w.src = p.1 ∧ w.dst = p.2}) ≃ Walk G where
  toFun s := s.2.1
  invFun w := ⟨(w.src, w.dst), ⟨w, rfl, rfl⟩⟩
  left_inv s := by rcases s with ⟨⟨x, y⟩, ⟨w, hx, hy⟩⟩; dsimp only at hx hy; subst hx hy; rfl
  right_inv _ := rfl
theorem transportPlan_nonneg {q : Walk G → ℝ} (hq : ∀ w, 0 ≤ q w) (p : V × V) :
    0 ≤ transportPlan q p := tsum_nonneg fun w ↦ hq w.1
theorem transportPlan_mem_probDistSet {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G)) :
    transportPlan q ∈ ProbDistSet (V × V) := by
  refine ⟨transportPlan_nonneg hq.1, ?_⟩
  have hsum : HasSum (fun s : Σ p : V × V, {w : Walk G // w.src = p.1 ∧ w.dst = p.2} ↦ q s.2.1)
      1 := (walkPairFiberEquiv G).hasSum_iff.2 hq.2
  exact HasSum.sigma hsum fun p ↦ (hsum.summable.comp_injective sigma_mk_injective).hasSum
theorem transportPlan_add {q₁ q₂ : Walk G → ℝ} (h₁ : Summable q₁) (h₂ : Summable q₂) :
    transportPlan (q₁ + q₂) = transportPlan q₁ + transportPlan q₂ := by
  ext p
  have s1 := h₁.comp_injective
    (Subtype.coe_injective (p := fun w : Walk G ↦ w.src = p.1 ∧ w.dst = p.2))
  have s2 := h₂.comp_injective
    (Subtype.coe_injective (p := fun w : Walk G ↦ w.src = p.1 ∧ w.dst = p.2))
  simp only [transportPlan_def, Pi.add_apply]; exact s1.tsum_add s2
theorem transportPlan_smul (c : ℝ) (q : Walk G → ℝ) :
    transportPlan (c • q) = c • transportPlan q := by ext p; simp [transportPlan_def, tsum_mul_left]

/-- Indicator vector `e_a` (Dirac mass at `a`) in `α → ℝ`. -/
noncomputable def basisVec (a : α) : α → ℝ := by classical exact Pi.single a 1
theorem basisVec_def (a : α) : basisVec a = by classical exact Pi.single a 1 := rfl
@[simp, grind =] theorem basisVec_apply_self (a : α) : basisVec a a = 1 := by
  classical change (Pi.single a (1 : ℝ) : α → ℝ) a = 1; simp
@[simp] theorem basisVec_apply_of_ne {a b : α} (h : b ≠ a) : basisVec a b = 0 := by
  classical change (Pi.single a (1 : ℝ) : α → ℝ) b = 0; simp [h]
theorem basisVec_nonneg (a b : α) : 0 ≤ basisVec a b := by by_cases h : b = a <;> simp [h]
theorem basisVec_mem_probDistSet (a : α) : basisVec a ∈ ProbDistSet α := by
  refine ⟨basisVec_nonneg a, ?_⟩
  rw [← basisVec_apply_self a]; exact hasSum_single a fun b hb ↦ basisVec_apply_of_ne hb
theorem transportPlan_single_walk (w₀ : Walk G) :
    transportPlan (basisVec w₀) = basisVec (w₀.src, w₀.dst) := by
  ext p; rw [transportPlan_def]
  by_cases hp : p = (w₀.src, w₀.dst)
  · subst hp; rw [basisVec_apply_self, tsum_eq_single ⟨w₀, rfl, rfl⟩]
    · exact basisVec_apply_self w₀
    · exact fun w hw ↦ basisVec_apply_of_ne fun h ↦ hw (Subtype.ext h)
  · rw [basisVec_apply_of_ne hp, tsum_congr (fun w ↦ basisVec_apply_of_ne fun hw ↦ hp <| by
      ext <;> [exact w.2.1.symm.trans (congrArg Walk.src hw);
        exact w.2.2.symm.trans (congrArg Walk.dst hw)]), tsum_zero]

/-- Feasible path profiles `𝒬(Γ) = {q ∈ 𝒫(Walk G) | γ[q] ∈ Γ}` for a coupling set `Γ`. -/
def FeasibleProfiles (G : Digraph V) (Γ : Set (V × V → ℝ)) : Set (Walk G → ℝ) :=
  {q ∈ ProbDistSet (Walk G) | transportPlan q ∈ Γ}
theorem feasibleProfiles_def (G : Digraph V) (Γ : Set (V × V → ℝ)) :
    FeasibleProfiles G Γ = {q ∈ ProbDistSet (Walk G) | transportPlan q ∈ Γ} := rfl
@[simp, grind =] theorem mem_feasibleProfiles_iff {Γ : Set (V × V → ℝ)} {q : Walk G → ℝ} :
    q ∈ FeasibleProfiles G Γ ↔ q ∈ ProbDistSet (Walk G) ∧ transportPlan q ∈ Γ := Iff.rfl
theorem convex_feasibleProfiles {Γ : Set (V × V → ℝ)} (hΓ : Convex ℝ Γ) :
    Convex ℝ (FeasibleProfiles G Γ) := by
  rintro q₁ h₁ q₂ h₂ a b ha hb hab
  refine ⟨convex_probDistSet (Walk G) h₁.1 h₂.1 ha hb hab, ?_⟩
  have hs₁ : Summable (a • q₁) := ⟨a * 1, h₁.1.2.mul_left a⟩
  have hs₂ : Summable (b • q₂) := ⟨b * 1, h₂.1.2.mul_left b⟩
  rw [transportPlan_add hs₁ hs₂, transportPlan_smul, transportPlan_smul]
  exact hΓ h₁.2 h₂.2 ha hb hab

/-- Multiplicity-weighted edge flow `i[q](e) = ∑' w, w.edgeCount e * q w`. -/
noncomputable def edgeFlow (q : Walk G → ℝ) (e : Edge G) : ℝ :=
  ∑' w : Walk G, (w.edgeCount e : ℝ) * q w
/-- Literal multiplicity-free edge flow `∑' w : {w // w.memEdge e}, q w` (for errata analysis). -/
noncomputable def edgeFlowSimple (q : Walk G → ℝ) (e : Edge G) : ℝ :=
  ∑' w : {w : Walk G // w.memEdge e}, q w.1
/-- Predicate stating that every edge-flow series `∑' w, w.edgeCount e * q w` is summable. -/
def HasFiniteFlow (q : Walk G → ℝ) : Prop :=
  ∀ e : Edge G, Summable fun w : Walk G ↦ (w.edgeCount e : ℝ) * q w
theorem edgeFlow_def (q : Walk G → ℝ) (e : Edge G) :
    edgeFlow q e = ∑' w : Walk G, (w.edgeCount e : ℝ) * q w := rfl
theorem edgeFlowSimple_def (q : Walk G → ℝ) (e : Edge G) :
    edgeFlowSimple q e = ∑' w : {w : Walk G // w.memEdge e}, q w.1 := rfl
theorem hasFiniteFlow_def (q : Walk G → ℝ) :
    HasFiniteFlow q ↔ ∀ e : Edge G, Summable fun w : Walk G ↦ (w.edgeCount e : ℝ) * q w := Iff.rfl
@[simp] theorem edgeFlow_zero (e : Edge G) : edgeFlow (0 : Walk G → ℝ) e = 0 := by
  simp [edgeFlow_def]
theorem edgeFlow_nonneg {q : Walk G → ℝ} (hq : ∀ w, 0 ≤ q w) (e : Edge G) : 0 ≤ edgeFlow q e :=
  tsum_nonneg fun w ↦ mul_nonneg (Nat.cast_nonneg _) (hq w)
theorem hasFiniteFlow_add {q₁ q₂ : Walk G → ℝ} (h₁ : HasFiniteFlow q₁) (h₂ : HasFiniteFlow q₂) :
    HasFiniteFlow (q₁ + q₂) := fun e ↦ by simpa [mul_add] using (h₁ e).add (h₂ e)
theorem hasFiniteFlow_smul (c : ℝ) {q : Walk G → ℝ} (h : HasFiniteFlow q) :
    HasFiniteFlow (c • q) := fun e ↦ by simpa [mul_left_comm] using (h e).mul_left c
theorem edgeFlow_add {q₁ q₂ : Walk G → ℝ} (h₁ : HasFiniteFlow q₁) (h₂ : HasFiniteFlow q₂) :
    edgeFlow (q₁ + q₂) = edgeFlow q₁ + edgeFlow q₂ := by
  ext e; simp_rw [edgeFlow_def, Pi.add_apply, mul_add]; exact (h₁ e).tsum_add (h₂ e)
theorem edgeFlow_smul (c : ℝ) (q : Walk G → ℝ) : edgeFlow (c • q) = c • edgeFlow q := by
  ext e; simp only [edgeFlow_def, Pi.smul_apply, smul_eq_mul, mul_left_comm]; exact tsum_mul_left
theorem edgeFlow_sub {q₁ q₂ : Walk G → ℝ} (h₁ : HasFiniteFlow q₁) (h₂ : HasFiniteFlow q₂) :
    edgeFlow (q₁ - q₂) = edgeFlow q₁ - edgeFlow q₂ := by
  ext e; simp_rw [edgeFlow_def, Pi.sub_apply, mul_sub]; exact (h₁ e).tsum_sub (h₂ e)
theorem edgeFlow_single_walk (w₀ : Walk G) (e : Edge G) :
    edgeFlow (basisVec w₀) e = (w₀.edgeCount e : ℝ) := by
  rw [edgeFlow_def, tsum_eq_single w₀]
  · simp [basisVec_apply_self]
  · exact fun w hw ↦ by simp [basisVec_apply_of_ne hw]
theorem hasFiniteFlow_of_finite_support {q : Walk G → ℝ} (hfin : (Function.support q).Finite) :
    HasFiniteFlow q := fun e ↦ summable_of_ne_finset_zero (s := hfin.toFinset) fun w hw ↦ by
  have hnw : q w = 0 := by simpa [Set.Finite.mem_toFinset] using hw
  simp [hnw]
theorem hasFiniteFlow_of_simple_support [Finite V] {q : Walk G → ℝ}
    (hsupp : ∀ w, q w ≠ 0 → w.IsSimple) : HasFiniteFlow q :=
  hasFiniteFlow_of_finite_support <| (Set.finite_range (Subtype.val : SimpleWalk G → Walk G)).subset
    fun w hw ↦ ⟨⟨w, hsupp w hw⟩, rfl⟩
/-- Pairing identity `∑ e, ξ e * edgeFlow q e = ∑' w, walkLength ξ w * q w`. -/
theorem sum_mul_edgeFlow_eq_tsum_walkLength [Fintype V] (ξ : Edge G → ℝ)
    {q : Walk G → ℝ} (hq : HasFiniteFlow q) :
    Summable (fun w ↦ walkLength ξ w * q w) ∧
      ∑ e : Edge G, ξ e * edgeFlow q e = ∑' w : Walk G, walkLength ξ w * q w := by
  have hs : ∀ e : Edge G, Summable fun w ↦ ξ e * ((w.edgeCount e : ℝ) * q w) :=
    fun e ↦ (hq e).mul_left (ξ e)
  have hsum : Summable fun w : Walk G ↦ ∑ e : Edge G, ξ e * ((w.edgeCount e : ℝ) * q w) :=
    summable_sum fun e _ ↦ hs e
  have hlen : ∀ w : Walk G,
      ∑ e : Edge G, ξ e * ((w.edgeCount e : ℝ) * q w) = walkLength ξ w * q w := fun w ↦ by
    rw [walkLength_eq_sum_edgeCount, Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ ↦ by ring
  refine ⟨hsum.congr hlen, ?_⟩
  calc ∑ e : Edge G, ξ e * edgeFlow q e
      = ∑ e : Edge G, ∑' w : Walk G, ξ e * ((w.edgeCount e : ℝ) * q w) :=
          Finset.sum_congr rfl fun e _ ↦ by rw [edgeFlow_def, ← tsum_mul_left]
    _ = ∑' w : Walk G, ∑ e : Edge G, ξ e * ((w.edgeCount e : ℝ) * q w) :=
          (Summable.tsum_finsetSum fun e _ ↦ hs e).symm
    _ = ∑' w : Walk G, walkLength ξ w * q w := tsum_congr hlen

/-- Discrete divergence `div i (x) = ∑_{e⁻ = x} i(e) - ∑_{e⁺ = x} i(e)`. -/
noncomputable def divFlow [Fintype V] (i : Edge G → ℝ) (x : V) : ℝ := by
  classical exact (∑ e : Edge G, if e.src = x then i e else 0) -
    (∑ e : Edge G, if e.dst = x then i e else 0)
/-- Discrete gradient `Du(e) = u(e⁺) - u(e⁻)`. -/
def gradNode (u : V → ℝ) (e : Edge G) : ℝ := u e.dst - u e.src
theorem divFlow_def [Fintype V] (i : Edge G → ℝ) (x : V) :
    divFlow i x = by classical exact (∑ e : Edge G, if e.src = x then i e else 0) -
      (∑ e : Edge G, if e.dst = x then i e else 0) := rfl
theorem gradNode_def (u : V → ℝ) (e : Edge G) : gradNode u e = u e.dst - u e.src := rfl
@[simp, grind =] theorem divFlow_zero [Fintype V] : divFlow (G := G) 0 = 0 := by
  ext x; simp [divFlow_def]
@[simp, grind =] theorem divFlow_add [Fintype V] (i₁ i₂ : Edge G → ℝ) :
    divFlow (i₁ + i₂) = divFlow i₁ + divFlow i₂ := by
  classical ext x; simp only [divFlow_def, Pi.add_apply]
  have h : ∀ p : Prop, ∀ [Decidable p], ∀ a b : ℝ,
      (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) :=
    fun p _ a b ↦ by split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib]; ring
@[simp, grind =] theorem divFlow_smul [Fintype V] (c : ℝ) (i : Edge G → ℝ) :
    divFlow (c • i) = c • divFlow i := by
  classical ext x; simp only [divFlow_def, Pi.smul_apply, smul_eq_mul]
  have h : ∀ p : Prop, ∀ [Decidable p], ∀ a : ℝ,
      (if p then c * a else 0) = c * (if p then a else 0) := fun p _ a ↦ by split_ifs <;> ring
  simp_rw [h, ← Finset.mul_sum]; ring
@[simp, grind =] theorem divFlow_sub [Fintype V] (i₁ i₂ : Edge G → ℝ) :
    divFlow (i₁ - i₂) = divFlow i₁ - divFlow i₂ := by
  classical ext x; simp only [divFlow_def, Pi.sub_apply]
  have h : ∀ p : Prop, ∀ [Decidable p], ∀ a b : ℝ,
      (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) :=
    fun p _ a b ↦ by split_ifs <;> ring
  simp_rw [h, Finset.sum_sub_distrib]; ring
@[simp, grind =] theorem gradNode_zero : gradNode (G := G) 0 = 0 := by ext e; simp [gradNode_def]
@[simp, grind =] theorem gradNode_add (u₁ u₂ : V → ℝ) :
    gradNode (G := G) (u₁ + u₂) = gradNode u₁ + gradNode u₂ := by ext e; simp [gradNode_def]; ring
@[simp, grind =] theorem gradNode_smul (c : ℝ) (u : V → ℝ) :
    gradNode (G := G) (c • u) = c • gradNode u := by ext e; simp [gradNode_def]; ring
@[simp, grind =] theorem gradNode_sub (u₁ u₂ : V → ℝ) :
    gradNode (G := G) (u₁ - u₂) = gradNode u₁ - gradNode u₂ := by ext e; simp [gradNode_def]; ring
/-- Telescoping identity: `walkLength (gradNode u) w = u w.dst - u w.src`. -/
theorem walkLength_gradNode (u : V → ℝ) (w : Walk G) :
    walkLength (gradNode u) w = u w.dst - u w.src := by
  induction w using Walk.induction with
  | nil x => simp
  | cons w e h ih => rw [walkLength_cons, ih, gradNode_def, Walk.dst_cons, Walk.src_cons, h]; ring
/-- Vertex balance of a single walk: `divFlow (fun e ↦ (w.edgeCount e : ℝ)) x`. -/
theorem divFlow_edgeCount [Fintype V] (w : Walk G) (x : V) :
    divFlow (fun e ↦ (w.edgeCount e : ℝ)) x =
      by classical exact (if w.src = x then 1 else 0) - (if w.dst = x then 1 else 0) := by
  classical induction w using Walk.induction with
  | nil y =>
    simp only [Walk.edgeCount_nil, CharP.cast_eq_zero, Walk.src_nil, Walk.dst_nil, divFlow_def,
      ite_self, Finset.sum_const_zero, sub_self]; exact (sub_self _).symm
  | cons w e h ih =>
    simp only [Walk.edgeCount_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hfun : (fun e' : Edge G ↦ (w.edgeCount e' : ℝ) + if e = e' then 1 else 0) = (fun e' :
      Edge G ↦ (w.edgeCount e' : ℝ)) + (fun e' : Edge G ↦ if e = e' then 1 else 0) := rfl
    rw [hfun, divFlow_add, Pi.add_apply, ih, divFlow_def]
    have h1 : ∀ e' : Edge G, (if e'.src = x then (if e = e' then (1 : ℝ) else 0) else 0) =
        if e = e' then (if e.src = x then 1 else 0) else 0 :=
      fun e' ↦ by by_cases he : e = e' <;> simp [he]
    have h2 : ∀ e' : Edge G, (if e'.dst = x then (if e = e' then (1 : ℝ) else 0) else 0) =
        if e = e' then (if e.dst = x then 1 else 0) else 0 :=
      fun e' ↦ by by_cases he : e = e' <;> simp [he]
    simp_rw [h1, h2]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hs : (if (w.cons e h).src = x then (1 : ℝ) else 0) = if w.src = x then 1 else 0 := rfl
    have hd : (if (w.cons e h).dst = x then (1 : ℝ) else 0) = if e.dst = x then 1 else 0 := rfl
    have hw : (if w.dst = x then (1 : ℝ) else 0) = if e.src = x then 1 else 0 := by
      by_cases hx : w.dst = x <;> simp [hx, h ▸ hx]
    rw [hs, hd, hw]; ring
/-- Integration by parts (Appendix `lem:5`):
`∑ x, u x * divFlow i x = - ∑ e, i e * gradNode u e`. -/
theorem sum_mul_divFlow_eq_neg_sum_mul_gradNode [Fintype V] (u : V → ℝ) (i : Edge G → ℝ) :
    ∑ x : V, u x * divFlow i x = - ∑ e : Edge G, i e * gradNode u e := by
  classical
  simp only [divFlow_def, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  conv_lhs => arg 2; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, gradNode_def]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring
theorem sum_divFlow_eq_zero [Fintype V] (i : Edge G → ℝ) : ∑ x : V, divFlow i x = 0 := by
  simpa [gradNode_def] using sum_mul_divFlow_eq_neg_sum_mul_gradNode (fun _ ↦ (1 : ℝ)) i
end FlowsAndTransport

section OrthantCalculus
variable {α : Type*}

/-- Nonnegative orthant `ℝ^α_{\ge 0} = {i | ∀ a, 0 ≤ i a}`. -/
def orthant (α : Type*) : Set (α → ℝ) := {i | ∀ a, 0 ≤ i a}
theorem orthant_def (α : Type*) : orthant α = {i | ∀ a, 0 ≤ i a} := rfl
@[simp, grind =] theorem mem_orthant_iff {i : α → ℝ} : i ∈ orthant α ↔ ∀ a, 0 ≤ i a := Iff.rfl
theorem orthant_eq_univ_pi (α : Type*) :
    orthant α = Set.pi Set.univ fun _ : α ↦ Set.Ici (0 : ℝ) := by
  ext i; simp only [mem_orthant_iff, Set.mem_univ_pi, Set.mem_Ici]
theorem convex_orthant (α : Type*) : Convex ℝ (orthant α) :=
  fun _ hi _ hj _ _ ha hb _ x ↦ add_nonneg (mul_nonneg ha (hi x)) (mul_nonneg hb (hj x))
theorem isClosed_orthant (α : Type*) : IsClosed (orthant α) := by
  have heq : orthant α = ⋂ a : α, {i : α → ℝ | 0 ≤ i a} := by ext i; simp
  rw [heq]; exact isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)
theorem basisVec_mem_orthant (a : α) : basisVec a ∈ orthant α := basisVec_nonneg a
theorem uniqueDiffOn_orthant (α : Type*) : UniqueDiffOn ℝ (orthant α) := by
  rw [orthant_eq_univ_pi]; exact UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Ici 0

/-- Directional partial derivative of `H` along `basisVec a` within the nonnegative orthant. -/
noncomputable def partialDerivWithin (H : (α → ℝ) → ℝ) (i : α → ℝ) (a : α) : ℝ :=
  fderivWithin ℝ H (orthant α) i (basisVec a)
/-- Gradient vector `∇H(i)` within the nonnegative orthant. -/
noncomputable def gradWithin (H : (α → ℝ) → ℝ) (i : α → ℝ) : α → ℝ :=
  fun a ↦ partialDerivWithin H i a
theorem partialDerivWithin_def (H : (α → ℝ) → ℝ) (i : α → ℝ) (a : α) :
    partialDerivWithin H i a = fderivWithin ℝ H (orthant α) i (basisVec a) := rfl
theorem gradWithin_def (H : (α → ℝ) → ℝ) (i : α → ℝ) :
    gradWithin H i = fun a ↦ partialDerivWithin H i a := rfl
@[simp, grind =] theorem gradWithin_apply (H : (α → ℝ) → ℝ) (i : α → ℝ) (a : α) :
    gradWithin H i a = partialDerivWithin H i a := rfl

/-- Coordinate expansion of the Fréchet derivative within `orthant α`. -/
theorem fderivWithin_orthant_apply [Fintype α] (H : (α → ℝ) → ℝ) (i v : α → ℝ) :
    fderivWithin ℝ H (orthant α) i v = ∑ a : α, gradWithin H i a * v a := by
  classical
  have hv : v = ∑ a : α, v a • basisVec a := by
    rw [pi_eq_sum_univ v]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    ext b; by_cases hba : a = b <;> simp [hba, basisVec_def]
  conv_lhs => rw [hv]; rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm, gradWithin_apply, partialDerivWithin_def]
end OrthantCalculus

end Papers.arxiv_2503_21039
