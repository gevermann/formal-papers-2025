module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunny Atalig, Marek Chrobak, "A Refutation
   of Elmasry's $\tilde{O}(m \sqrt{n})$-Time Algorithm for Single-Source Shortest Paths",
   arXiv:2508.04872, https://arxiv.org/abs/2508.04872. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import TauCeti.Combinatorics.Digraph.ArrowWalk
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Digraphs, Potentials, Elmasry's Algorithm, and Snakes

Core definitions and Section 1 foundational results for Atalig and Chrobak's
*"A Refutation of Elmasry's $\tilde{O}(m\sqrt{n})$-Time Algorithm for Single-Source Shortest Paths"*
(`arXiv:2508.04872`, `main.tex`, Section 1, lines 425--531).

## Main definitions

* `Papers.arxiv_2508_04872.WeightedDigraph`: a `Digraph V` equipped with integer edge weights
  `ℓ : V → V → ℤ`.
* `Papers.arxiv_2508_04872.WeightedDigraph.Walk`: directed walks via `TauCeti.ArrowWalk`.
* `Papers.arxiv_2508_04872.WeightedDigraph.reweight` and `reweightReal`: potential-adjusted
  (reduced) edge weights `ℓ_φ(u, v) = ℓ(u, v) + φ(u) - φ(v)`.
* `Papers.arxiv_2508_04872.WeightedDigraph.IsValidPotential` and `IsNeutralizingPotential`:
  validity and neutralization of edge weights by a potential function.
* `Papers.arxiv_2508_04872.WeightedDigraph.IsNbp`: negative-before-positive walks (all negative
  edges precede all positive edges).
* `Papers.arxiv_2508_04872.WeightedDigraph.elmasryPotential`, `negPotential`,
  `johnsonPotential`, `setPotential`: Elmasry's potential `η`, the non-positive-subgraph potential
  `η⁻`, Johnson's potential, and set-distance potential `δ(X, ·)`.
* `Papers.arxiv_2508_04872.WeightedDigraph.elmasryStep`, `elmasryIter`: one iteration and
  iterated execution of Elmasry's algorithm.
* `Papers.arxiv_2508_04872.WeightedDigraph.IsSnake`: inclusion-maximal paths of zero-weight
  edges followed by a single negative edge.

## Main results

* `walkWeight_reweight` and `walkWeight_reweight_sub` (and real-valued counterparts): reweighting
  preserves path-length differences and absence of negative cycles (`main.tex:444-447`).
* `isNeutralizingPotential_setPotential` and `isNeutralizingPotential_johnsonPotential`: set
  distances and Johnson's potential neutralize all edges (`main.tex:462-466`).
* `isValidPotential_elmasryPotential`: Elmasry's potential is valid (`main.tex:483-488`).
* `isNbp_iff_exists_comp` and `elmasryPotential_eq_sInf_negPotential_add_nonneg`: exact two-phase
  characterization of nbp-walks and Elmasry's potential via `G⁻` and `G⁺` (`main.tex:494-500`).
* `no_new_snake_heads`: applying Elmasry's potential creates no new negative edges
  (`main.tex:527-529`).
-/

public section

namespace Papers.arxiv_2508_04872

open TauCeti

/-- A directed graph on vertex type `V` equipped with integer edge weights `weight u v`. -/
@[ext]
structure WeightedDigraph (V : Type*) extends Digraph V where
  /-- The integer weight `ℓ(u, v)` of a directed edge `u → v`. -/
  weight : V → V → ℤ

namespace WeightedDigraph

variable {V W : Type*}

/-- Directed walks in `G` from `u` to `v`, modeled on `TauCeti.ArrowWalk` over `G.AdjHom`. -/
abbrev Walk (G : WeightedDigraph V) (u v : V) : Type _ :=
  ArrowWalk G.toDigraph.AdjHom u v

/-- Structural induction on walks in a weighted digraph `G`. -/
theorem Walk.induction {G : WeightedDigraph V} {u : V}
    {motive : ∀ v : V, G.Walk u v → Prop}
    (nil : motive u (ArrowWalk.nil u))
    (cons : ∀ {a b : V} (p : G.Walk u a) (e : G.toDigraph.AdjHom a b),
      motive a p → motive b (p.cons e))
    {v : V} (p : G.Walk u v) : motive v p := by
  induction p with
  | nil => exact nil
  | cons p e ih => exact cons p e ih

/-- Push a walk forward along a vertex map preserving directed adjacency. -/
def Walk.map {G : WeightedDigraph V} {H : WeightedDigraph W} (f : V → W)
    (hf : ∀ ⦃a b : V⦄, G.Adj a b → H.Adj (f a) (f b)) {u : V} :
    ∀ {v : V}, G.Walk u v → H.Walk (f u) (f v)
  | _, @Quiver.Path.nil _ ⟨G.toDigraph.AdjHom⟩ _ => ArrowWalk.nil (f u)
  | _, @Quiver.Path.cons _ ⟨G.toDigraph.AdjHom⟩ _ _ _ p e =>
      (Walk.map f hf p).cons (PLift.up (hf e.down))

@[simp]
theorem Walk.map_nil {G : WeightedDigraph V} {H : WeightedDigraph W} (f : V → W)
    (hf : ∀ ⦃a b : V⦄, G.Adj a b → H.Adj (f a) (f b)) (u : V) :
    Walk.map f hf (ArrowWalk.nil u) = ArrowWalk.nil (f u) := by
  rw [Walk.map]

@[simp]
theorem Walk.map_cons {G : WeightedDigraph V} {H : WeightedDigraph W} (f : V → W)
    (hf : ∀ ⦃a b : V⦄, G.Adj a b → H.Adj (f a) (f b)) {u a b : V} (p : G.Walk u a)
    (e : G.toDigraph.AdjHom a b) :
    Walk.map f hf (p.cons e) = (Walk.map f hf p).cons (PLift.up (hf e.down)) := by
  rw [Walk.map]

/-- A single-edge walk in `G` from `u` to `v` witnessing `h : G.Adj u v`. -/
def edgeWalk (G : WeightedDigraph V) {u v : V} (h : G.Adj u v) : G.Walk u v :=
  (ArrowWalk.nil u).cons (PLift.up h)

theorem edgeWalk_eq (G : WeightedDigraph V) {u v : V} (h : G.Adj u v) :
    G.edgeWalk h = (ArrowWalk.nil u).cons (PLift.up h) := by
  rw [edgeWalk]

/-- The list of integer weights along the edges traversed by a walk `p`. -/
def walkWeights (G : WeightedDigraph V) {u v : V} (p : G.Walk u v) : List ℤ :=
  p.arrows.map fun a ↦ G.weight a.1 a.2.1

/-- The additive weight (length) of a walk `p`, summing edge weights along `p`. -/
def walkWeight (G : WeightedDigraph V) {u v : V} (p : G.Walk u v) : ℤ :=
  @Quiver.Path.addWeight V ⟨G.toDigraph.AdjHom⟩ ℤ _ (fun {i j} _ ↦ G.weight i j) u v p

@[simp]
theorem walkWeights_nil (G : WeightedDigraph V) (u : V) :
    G.walkWeights (ArrowWalk.nil u) = [] := by
  simp [walkWeights]

@[simp]
theorem walkWeights_cons (G : WeightedDigraph V) {u v w : V} (p : G.Walk u v)
    (e : G.toDigraph.AdjHom v w) :
    G.walkWeights (p.cons e) = G.walkWeights p ++ [G.weight v w] := by
  simp [walkWeights]

@[simp]
theorem walkWeights_comp (G : WeightedDigraph V) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    G.walkWeights (p.comp q) = G.walkWeights p ++ G.walkWeights q := by
  simp [walkWeights]

@[simp]
theorem walkWeights_edgeWalk (G : WeightedDigraph V) {u v : V} (h : G.Adj u v) :
    G.walkWeights (G.edgeWalk h) = [G.weight u v] := by
  simp [edgeWalk]

@[simp]
theorem length_walkWeights (G : WeightedDigraph V) {u v : V} (p : G.Walk u v) :
    (G.walkWeights p).length = p.length := by
  simp [walkWeights]

@[simp]
theorem walkWeight_nil (G : WeightedDigraph V) (u : V) :
    G.walkWeight (ArrowWalk.nil u) = 0 := by
  simp [walkWeight, ArrowWalk.nil]

@[simp]
theorem walkWeight_cons (G : WeightedDigraph V) {u v w : V} (p : G.Walk u v)
    (e : G.toDigraph.AdjHom v w) :
    G.walkWeight (p.cons e) = G.walkWeight p + G.weight v w := by
  simp [walkWeight, ArrowWalk.cons]

@[simp]
theorem walkWeight_comp (G : WeightedDigraph V) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    G.walkWeight (p.comp q) = G.walkWeight p + G.walkWeight q := by
  simp [walkWeight, ArrowWalk.comp]

@[simp]
theorem walkWeight_edgeWalk (G : WeightedDigraph V) {u v : V} (h : G.Adj u v) :
    G.walkWeight (G.edgeWalk h) = G.weight u v := by
  simp [edgeWalk]

theorem walkWeight_eq_sum_walkWeights (G : WeightedDigraph V) {u v : V} (p : G.Walk u v) :
    G.walkWeight p = (G.walkWeights p).sum := by
  induction p using Walk.induction with
  | nil => simp
  | cons p e ih =>
    rw [walkWeight_cons, walkWeights_cons, List.sum_append, List.sum_singleton, ih]

/-- `G` is acyclic if every closed walk has length zero. -/
def IsAcyclic (G : WeightedDigraph V) : Prop :=
  ∀ ⦃v : V⦄ (c : G.Walk v v), c.length = 0

/-- `G` has no negative cycles if every closed walk has non-negative total weight. -/
def NoNegCycle (G : WeightedDigraph V) : Prop :=
  ∀ ⦃v : V⦄ (c : G.Walk v v), 0 ≤ G.walkWeight c

/-- An acyclic weighted digraph has no negative cycles. -/
theorem NoNegCycle.of_isAcyclic {G : WeightedDigraph V} (hG : G.IsAcyclic) : G.NoNegCycle := by
  intro v c
  have hlen : c.length = 0 := hG c
  have hnil : c = ArrowWalk.nil v :=
    @Quiver.Path.eq_nil_of_length_zero V ⟨G.toDigraph.AdjHom⟩ _ c hlen
  rw [hnil, walkWeight_nil]

/-- A digraph admitting a strictly increasing vertex ranking into `ℕ` is acyclic. -/
theorem IsAcyclic.of_rank {G : WeightedDigraph V} (r : V → ℕ)
    (hr : ∀ ⦃u v : V⦄, G.Adj u v → r u < r v) : G.IsAcyclic := by
  have hle : ∀ ⦃u v : V⦄ (p : G.Walk u v), r u + p.length ≤ r v := by
    intro u v p
    induction p using Walk.induction with
    | nil => simp [ArrowWalk.length, ArrowWalk.nil]
    | @cons a b p e ih =>
      have hab : r a < r b := hr e.down
      have hlen : (p.cons e).length = p.length + 1 :=
        @Quiver.Path.length_cons V ⟨G.toDigraph.AdjHom⟩ _ _ _ p e
      omega
  intro v c
  have h := hle c
  omega

/-- Every edge weight of `G` is non-negative (all negative edges are neutralized). -/
def IsNeutralized (G : WeightedDigraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ G.weight u v

theorem isNeutralized_iff {G : WeightedDigraph V} :
    G.IsNeutralized ↔ ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ G.weight u v := Iff.rfl

/-- The potential-adjusted (reduced) weighted digraph `G_φ` with edge weights
`ℓ_φ(u, v) = ℓ(u, v) + φ(u) - φ(v)`. Exposed so `(G.reweight φ).toDigraph = G.toDigraph` and
`(G.reweight φ).Walk = G.Walk` hold definitionally. -/
@[expose, simps toDigraph weight]
def reweight (G : WeightedDigraph V) (φ : V → ℤ) : WeightedDigraph V where
  toDigraph := G.toDigraph
  weight u v := G.weight u v + φ u - φ v

/-- A real-valued potential-adjusted edge weight `ℓ_φ(u, v) = ℓ(u, v) + φ(u) - φ(v)`
(`main.tex:437-441`). -/
def reweightReal (G : WeightedDigraph V) (φ : V → ℝ) (u v : V) : ℝ :=
  (G.weight u v : ℝ) + φ u - φ v

/-- Additive walk weight under a real-valued potential `φ : V → ℝ`. -/
def walkWeightReal (G : WeightedDigraph V) (φ : V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  @Quiver.Path.addWeight V ⟨G.toDigraph.AdjHom⟩ ℝ _ (fun {i j} _ ↦ G.reweightReal φ i j) u v p

/-- An integer potential `φ` is valid for `G` if non-negative edges stay non-negative after
reweighting (`main.tex:442-443`). -/
def IsValidPotential (G : WeightedDigraph V) (φ : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ G.weight u v → 0 ≤ (G.reweight φ).weight u v

/-- A real potential `φ : V → ℝ` is valid for `G` if non-negative edges stay non-negative after
reweighting (`main.tex:437-443`). -/
def IsValidRealPotential (G : WeightedDigraph V) (φ : V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ G.weight u v → 0 ≤ G.reweightReal φ u v

/-- An integer potential `φ` is neutralizing for `G` if every edge has non-negative reduced
weight (`main.tex:454-455`). -/
def IsNeutralizingPotential (G : WeightedDigraph V) (φ : V → ℤ) : Prop :=
  (G.reweight φ).IsNeutralized

/-- A real potential `φ : V → ℝ` is neutralizing for `G` if every edge has non-negative reduced
weight (`main.tex:454-455`). -/
def IsNeutralizingRealPotential (G : WeightedDigraph V) (φ : V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ G.reweightReal φ u v

/-- Telescoping of walk weights under integer potential reweighting (`main.tex:444-447`). -/
theorem walkWeight_reweight (G : WeightedDigraph V) (φ : V → ℤ) {u v : V} (p : G.Walk u v) :
    (G.reweight φ).walkWeight p = G.walkWeight p + φ u - φ v := by
  induction p using Walk.induction with
  | nil =>
    change (G.reweight φ).walkWeight (ArrowWalk.nil (Q := (G.reweight φ).toDigraph.AdjHom) u) = _
    rw [walkWeight_nil, walkWeight_nil]
    ring
  | @cons a b p e ih =>
    have h1 : (G.reweight φ).walkWeight (p.cons e) =
        (G.reweight φ).walkWeight p + (G.reweight φ).weight a b :=
      walkWeight_cons (G.reweight φ) p e
    rw [h1, walkWeight_cons, ih, reweight_weight]
    ring

/-- Reweighting preserves length differences between walks with the same endpoints
(`main.tex:445-447`). -/
theorem walkWeight_reweight_sub (G : WeightedDigraph V) (φ : V → ℤ) {u v : V}
    (p q : G.Walk u v) :
    (G.reweight φ).walkWeight q - (G.reweight φ).walkWeight p =
      G.walkWeight q - G.walkWeight p := by
  rw [walkWeight_reweight, walkWeight_reweight]
  ring

/-- Telescoping of walk weights under real-valued potential reweighting (`main.tex:437-447`). -/
theorem walkWeightReal_eq (G : WeightedDigraph V) (φ : V → ℝ) {u v : V} (p : G.Walk u v) :
    G.walkWeightReal φ p = (G.walkWeight p : ℝ) + φ u - φ v := by
  induction p using Walk.induction with
  | nil => simp [walkWeightReal, ArrowWalk.nil]
  | @cons a b p e ih =>
    have hcons : G.walkWeightReal φ (p.cons e) = G.walkWeightReal φ p + G.reweightReal φ a b :=
      @Quiver.Path.addWeight_cons V ⟨G.toDigraph.AdjHom⟩ ℝ _
        (fun {i j} _ ↦ G.reweightReal φ i j) _ _ _ p e
    rw [hcons, ih, walkWeight_cons, Int.cast_add, reweightReal]
    ring

/-- Real-valued potential reweighting preserves length differences between walks with the same
endpoints (`main.tex:437-447`). -/
theorem walkWeightReal_sub (G : WeightedDigraph V) (φ : V → ℝ) {u v : V} (p q : G.Walk u v) :
    G.walkWeightReal φ q - G.walkWeightReal φ p =
      (G.walkWeight q : ℝ) - (G.walkWeight p : ℝ) := by
  rw [walkWeightReal_eq, walkWeightReal_eq]
  ring

/-- Potential reweighting preserves the absence of negative cycles. -/
theorem NoNegCycle.reweight {G : WeightedDigraph V} (hG : G.NoNegCycle) (φ : V → ℤ) :
    (G.reweight φ).NoNegCycle := by
  intro v c
  have h : (G.reweight φ).walkWeight c = G.walkWeight c := by
    have h1 := walkWeight_reweight G φ (c : G.Walk v v)
    linarith
  rw [h]
  exact hG c

/-- Potential reweighting preserves acyclicity. -/
theorem IsAcyclic.reweight {G : WeightedDigraph V} (hG : G.IsAcyclic) (φ : V → ℤ) :
    (G.reweight φ).IsAcyclic := hG

/-- Every walk in `G` has a simple sub-path (with sublist of arrows) of weight at most that of the
original walk when `G` has no negative cycles. -/
theorem exists_isPath_sublist_weight_le {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.arrows.Sublist p.arrows ∧ G.walkWeight q ≤ G.walkWeight p := by
  induction p using Walk.induction with
  | nil =>
    exact ⟨ArrowWalk.nil u, ArrowWalk.isPath_nil u, List.Sublist.refl _, le_rfl⟩
  | @cons a b p e ih =>
    obtain ⟨q, hq, hsub, hwt⟩ := ih
    by_cases hb : b ∈ q.vertices
    · obtain ⟨q₁, q₂, hqeq⟩ : ∃ (q₁ : G.Walk u b) (q₂ : G.Walk b a), q = q₁.comp q₂ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.toDigraph.AdjHom⟩ _ _ q _ hb
      subst hqeq
      have hcyc : 0 ≤ G.walkWeight (q₂.cons e) := hG (q₂.cons e)
      rw [walkWeight_cons] at hcyc
      refine ⟨q₁, hq.of_comp_left, ?_, ?_⟩
      · rw [ArrowWalk.arrows_cons]
        have h1 : q₁.arrows.Sublist (q₁.comp q₂).arrows := by
          rw [ArrowWalk.arrows_comp]
          exact List.sublist_append_left _ _
        exact h1.trans (hsub.trans (List.sublist_append_left _ _))
      · rw [walkWeight_cons]
        rw [walkWeight_comp] at hwt
        linarith
    · refine ⟨q.cons e, ?_, ?_, ?_⟩
      · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons]
        exact ((ArrowWalk.isPath_def q).1 hq).concat hb
      · rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons]
        exact hsub.append (List.Sublist.refl _)
      · rw [walkWeight_cons, walkWeight_cons]
        linarith

/-- On a finite graph with no negative cycles, the set of all walk weights is bounded below. -/
theorem bddBelow_all_walkWeights [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle) :
    ∃ B : ℤ, ∀ ⦃u v : V⦄ (p : G.Walk u v), B ≤ G.walkWeight p := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let M : ℕ := (Finset.univ : Finset (V × V)).sup fun e ↦ (G.weight e.1 e.2).natAbs
  have hM : ∀ a b : V, -(M : ℤ) ≤ G.weight a b := by
    intro a b
    have hle : (G.weight a b).natAbs ≤ M :=
      Finset.le_sup (f := fun e : V × V ↦ (G.weight e.1 e.2).natAbs) (Finset.mem_univ (a, b))
    rcases Int.natAbs_eq (G.weight a b) with h | h <;> omega
  have hlen_wt : ∀ ⦃u v : V⦄ (q : G.Walk u v), -(q.length : ℤ) * (M : ℤ) ≤ G.walkWeight q := by
    intro u v q
    induction q using Walk.induction with
    | nil => simp [ArrowWalk.length, ArrowWalk.nil]
    | @cons a b q e ih =>
      have hl : (q.cons e).length = q.length + 1 :=
        @Quiver.Path.length_cons V ⟨G.toDigraph.AdjHom⟩ _ _ _ q e
      rw [hl, walkWeight_cons]
      have := hM a b
      push_cast
      nlinarith
  refine ⟨-(Fintype.card V : ℤ) * (M : ℤ), fun u v p ↦ ?_⟩
  obtain ⟨q, hq, _, hwt⟩ := exists_isPath_sublist_weight_le hG p
  have hcard : q.vertices.length ≤ Fintype.card V := by
    rw [ArrowWalk.isPath_def] at hq
    exact hq.length_le_card
  have hvlen : q.vertices.length = q.length + 1 :=
    @Quiver.Path.vertices_length V ⟨G.toDigraph.AdjHom⟩ _ _ q
  have hqle : q.length ≤ Fintype.card V := by omega
  have h1 := hlen_wt q
  have h2 : -(Fintype.card V : ℤ) * (M : ℤ) ≤ -(q.length : ℤ) * (M : ℤ) := by
    nlinarith [Int.ofNat_le.mpr hqle, Int.natCast_nonneg M]
  linarith

/-- A walk uses only non-positive edges (`G⁻`, `main.tex:495`). -/
def IsNonPosWalk (G : WeightedDigraph V) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ w ∈ G.walkWeights p, w ≤ 0

/-- A walk uses only non-negative edges (`G⁺`, `main.tex:499`). -/
def IsNonNegWalk (G : WeightedDigraph V) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ w ∈ G.walkWeights p, 0 ≤ w

/-- A walk uses only zero-weight edges (`main.tex:524-525`). -/
def IsZeroWalk (G : WeightedDigraph V) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ w ∈ G.walkWeights p, w = 0

/-- A walk is negative-before-positive (`nbp`) if all negative edges precede all positive edges,
equivalently no strictly positive edge precedes a strictly negative edge (`main.tex:476-478`). -/
def IsNbp (G : WeightedDigraph V) {u v : V} (p : G.Walk u v) : Prop :=
  (G.walkWeights p).Pairwise fun a b ↦ 0 < a → 0 ≤ b

theorem isNonPosWalk_iff {G : WeightedDigraph V} {u v : V} {p : G.Walk u v} :
    G.IsNonPosWalk p ↔ ∀ w ∈ G.walkWeights p, w ≤ 0 := Iff.rfl

theorem isNonNegWalk_iff {G : WeightedDigraph V} {u v : V} {p : G.Walk u v} :
    G.IsNonNegWalk p ↔ ∀ w ∈ G.walkWeights p, 0 ≤ w := Iff.rfl

theorem isZeroWalk_iff {G : WeightedDigraph V} {u v : V} {p : G.Walk u v} :
    G.IsZeroWalk p ↔ ∀ w ∈ G.walkWeights p, w = 0 := Iff.rfl

theorem isNbp_iff {G : WeightedDigraph V} {u v : V} {p : G.Walk u v} :
    G.IsNbp p ↔ (G.walkWeights p).Pairwise fun a b ↦ 0 < a → 0 ≤ b := Iff.rfl

theorem isNbp_edgeWalk (G : WeightedDigraph V) {u v : V} (h : G.Adj u v) :
    G.IsNbp (G.edgeWalk h) := by
  rw [isNbp_iff, walkWeights_edgeWalk]
  exact List.pairwise_singleton _ _

theorem isNbp_comp_iff {G : WeightedDigraph V} {u v w : V} {p : G.Walk u v} {q : G.Walk v w} :
    G.IsNbp (p.comp q) ↔
      G.IsNbp p ∧ G.IsNbp q ∧
        ∀ a ∈ G.walkWeights p, ∀ b ∈ G.walkWeights q, 0 < a → 0 ≤ b := by
  rw [isNbp_iff, isNbp_iff, isNbp_iff, walkWeights_comp, List.pairwise_append]

theorem isNonPosWalk_nil (G : WeightedDigraph V) (u : V) :
    G.IsNonPosWalk (ArrowWalk.nil u) := by
  simp [IsNonPosWalk]

theorem isNonNegWalk_nil (G : WeightedDigraph V) (u : V) :
    G.IsNonNegWalk (ArrowWalk.nil u) := by
  simp [IsNonNegWalk]

theorem isZeroWalk_nil (G : WeightedDigraph V) (u : V) :
    G.IsZeroWalk (ArrowWalk.nil u) := by
  simp [IsZeroWalk]

theorem isNbp_nil (G : WeightedDigraph V) (u : V) :
    G.IsNbp (ArrowWalk.nil u) := by
  simp [IsNbp]

theorem isNonPosWalk_cons_iff {G : WeightedDigraph V} {u v w : V} (p : G.Walk u v)
    (e : G.toDigraph.AdjHom v w) :
    G.IsNonPosWalk (p.cons e) ↔ G.IsNonPosWalk p ∧ G.weight v w ≤ 0 := by
  simp [IsNonPosWalk, or_imp, forall_and]

theorem isNonNegWalk_cons_iff {G : WeightedDigraph V} {u v w : V} (p : G.Walk u v)
    (e : G.toDigraph.AdjHom v w) :
    G.IsNonNegWalk (p.cons e) ↔ G.IsNonNegWalk p ∧ 0 ≤ G.weight v w := by
  simp [IsNonNegWalk, or_imp, forall_and]

theorem isZeroWalk_cons_iff {G : WeightedDigraph V} {u v w : V} (p : G.Walk u v)
    (e : G.toDigraph.AdjHom v w) :
    G.IsZeroWalk (p.cons e) ↔ G.IsZeroWalk p ∧ G.weight v w = 0 := by
  simp [IsZeroWalk, or_imp, forall_and]

theorem isNonPosWalk_comp_iff {G : WeightedDigraph V} {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) :
    G.IsNonPosWalk (p.comp q) ↔ G.IsNonPosWalk p ∧ G.IsNonPosWalk q := by
  simp [IsNonPosWalk, or_imp, forall_and]

theorem isNonNegWalk_comp_iff {G : WeightedDigraph V} {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) :
    G.IsNonNegWalk (p.comp q) ↔ G.IsNonNegWalk p ∧ G.IsNonNegWalk q := by
  simp [IsNonNegWalk, or_imp, forall_and]

theorem isZeroWalk_comp_iff {G : WeightedDigraph V} {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) :
    G.IsZeroWalk (p.comp q) ↔ G.IsZeroWalk p ∧ G.IsZeroWalk q := by
  simp [IsZeroWalk, or_imp, forall_and]

theorem IsZeroWalk.isNonPos {G : WeightedDigraph V} {u v : V} {p : G.Walk u v}
    (hp : G.IsZeroWalk p) : G.IsNonPosWalk p :=
  fun w hw ↦ le_of_eq (hp w hw)

theorem IsZeroWalk.isNonNeg {G : WeightedDigraph V} {u v : V} {p : G.Walk u v}
    (hp : G.IsZeroWalk p) : G.IsNonNegWalk p :=
  fun w hw ↦ ge_of_eq (hp w hw)

theorem IsZeroWalk.walkWeight_eq_zero {G : WeightedDigraph V} {u v : V} {p : G.Walk u v}
    (hp : G.IsZeroWalk p) : G.walkWeight p = 0 := by
  rw [walkWeight_eq_sum_walkWeights]
  exact List.sum_eq_zero hp

theorem IsNonPosWalk.walkWeight_nonpos {G : WeightedDigraph V} {u v : V} {p : G.Walk u v}
    (hp : G.IsNonPosWalk p) : G.walkWeight p ≤ 0 := by
  induction p using Walk.induction with
  | nil => simp
  | @cons a b p e ih =>
    have ⟨hp', he⟩ := (isNonPosWalk_cons_iff p e).1 hp
    rw [walkWeight_cons]
    linarith [ih hp']

theorem IsNonNegWalk.walkWeight_nonneg {G : WeightedDigraph V} {u v : V} {p : G.Walk u v}
    (hp : G.IsNonNegWalk p) : 0 ≤ G.walkWeight p := by
  induction p using Walk.induction with
  | nil => simp
  | @cons a b p e ih =>
    have ⟨hp', he⟩ := (isNonNegWalk_cons_iff p e).1 hp
    rw [walkWeight_cons]
    linarith [ih hp']

theorem IsNbp.of_isNonPos {G : WeightedDigraph V} {u v : V} {p : G.Walk u v}
    (hp : G.IsNonPosWalk p) : G.IsNbp p := by
  rw [IsNbp, List.pairwise_iff_getElem]
  intro i j hi _ _ hpos
  have := hp _ (List.getElem_mem hi)
  omega

theorem IsNbp.of_isNonNeg {G : WeightedDigraph V} {u v : V} {p : G.Walk u v}
    (hp : G.IsNonNegWalk p) : G.IsNbp p := by
  rw [IsNbp, List.pairwise_iff_getElem]
  intro i j _ hj _ _
  exact hp _ (List.getElem_mem hj)

theorem IsNbp.of_sublist {G : WeightedDigraph V} {u v u' v' : V} {p : G.Walk u v}
    {q : G.Walk u' v'} (hsub : q.arrows.Sublist p.arrows) (hp : G.IsNbp p) : G.IsNbp q :=
  hp.sublist (hsub.map _)

theorem IsNonPosWalk.of_sublist {G : WeightedDigraph V} {u v u' v' : V} {p : G.Walk u v}
    {q : G.Walk u' v'} (hsub : q.arrows.Sublist p.arrows) (hp : G.IsNonPosWalk p) :
    G.IsNonPosWalk q :=
  fun w hw ↦ hp w ((hsub.map _).subset hw)

theorem IsNbp.cons_of_nonneg {G : WeightedDigraph V} {u v w : V} {p : G.Walk u v}
    (hp : G.IsNbp p) (e : G.toDigraph.AdjHom v w) (he : 0 ≤ G.weight v w) :
    G.IsNbp (p.cons e) := by
  rw [IsNbp, walkWeights_cons, List.pairwise_append]
  refine ⟨hp, List.pairwise_singleton _ _, fun a _ b hb _ ↦ ?_⟩
  simp only [List.mem_singleton] at hb
  rwa [hb]

theorem IsNbp.comp_of_nonneg {G : WeightedDigraph V} {u v w : V} {p : G.Walk u v}
    {q : G.Walk v w} (hp : G.IsNbp p) (hq : G.IsNonNegWalk q) : G.IsNbp (p.comp q) := by
  rw [IsNbp, walkWeights_comp, List.pairwise_append]
  exact ⟨hp, IsNbp.of_isNonNeg hq, fun _ _ b hb _ ↦ hq b hb⟩

theorem isNbp_cons_of_neg_iff {G : WeightedDigraph V} {u v w : V} (p : G.Walk u v)
    (e : G.toDigraph.AdjHom v w) (he : G.weight v w < 0) :
    G.IsNbp (p.cons e) ↔ G.IsNonPosWalk p := by
  constructor
  · intro hp x hx
    rw [IsNbp, walkWeights_cons, List.pairwise_append] at hp
    have := hp.2.2 x hx (G.weight v w) (List.mem_singleton_self _)
    omega
  · intro hp
    exact IsNbp.of_isNonPos ((isNonPosWalk_cons_iff p e).2 ⟨hp, le_of_lt he⟩)

theorem IsNbp.of_comp_left {G : WeightedDigraph V} {u v w : V} {p : G.Walk u v}
    {q : G.Walk v w} (h : G.IsNbp (p.comp q)) : G.IsNbp p := by
  rw [IsNbp, walkWeights_comp, List.pairwise_append] at h
  exact h.1

theorem IsNbp.of_comp_right {G : WeightedDigraph V} {u v w : V} {p : G.Walk u v}
    {q : G.Walk v w} (h : G.IsNbp (p.comp q)) : G.IsNbp q := by
  rw [IsNbp, walkWeights_comp, List.pairwise_append] at h
  exact h.2.1

/-- **Two-phase decomposition of nbp-walks**: a walk is negative-before-positive if and only if it
splits as a non-positive walk (in `G⁻`) followed by a non-negative walk (in `G⁺`)
(`main.tex:476-478, 495-500`). -/
theorem isNbp_iff_exists_comp {G : WeightedDigraph V} {u v : V} (p : G.Walk u v) :
    G.IsNbp p ↔
      ∃ (w : V) (p₁ : G.Walk u w) (p₂ : G.Walk w v),
        p = p₁.comp p₂ ∧ G.IsNonPosWalk p₁ ∧ G.IsNonNegWalk p₂ := by
  constructor
  · intro hp
    induction p using Walk.induction with
    | nil =>
      exact ⟨u, ArrowWalk.nil u, ArrowWalk.nil u, rfl, isNonPosWalk_nil G u, isNonNegWalk_nil G u⟩
    | @cons a b p e ih =>
      by_cases hneg : G.weight a b < 0
      · have hp' : G.IsNonPosWalk p := (isNbp_cons_of_neg_iff p e hneg).1 hp
        refine ⟨b, p.cons e, ArrowWalk.nil b, ?_,
          (isNonPosWalk_cons_iff p e).2 ⟨hp', le_of_lt hneg⟩, isNonNegWalk_nil G b⟩
        exact (@Quiver.Path.comp_nil V ⟨G.toDigraph.AdjHom⟩ _ _ (p.cons e)).symm
      · have hnn : 0 ≤ G.weight a b := by omega
        have hp' : G.IsNbp p := by
          have hsub : p.arrows.Sublist (p.cons e).arrows := by
            rw [ArrowWalk.arrows_cons]
            exact List.sublist_append_left _ _
          exact hp.of_sublist hsub
        obtain ⟨w, p₁, p₂, rfl, h1, h2⟩ := ih hp'
        refine ⟨w, p₁, p₂.cons e, ?_, h1, (isNonNegWalk_cons_iff p₂ e).2 ⟨h2, hnn⟩⟩
        exact (@Quiver.Path.comp_cons V ⟨G.toDigraph.AdjHom⟩ _ _ _ _ p₁ p₂ e).symm
  · rintro ⟨w, p₁, p₂, rfl, h1, h2⟩
    exact (IsNbp.of_isNonPos h1).comp_of_nonneg h2

/-- Set-distance potential `δ(X, v)`: minimum weight of a walk starting in `X` and ending at `v`
(`main.tex:434, 462-466`). Well-defined under `[Finite V]`, `G.NoNegCycle`, and reachability from
`X`. -/
noncomputable def setPotential (G : WeightedDigraph V) (X : Set V) (v : V) : ℤ :=
  sInf {w : ℤ | ∃ u ∈ X, ∃ p : G.Walk u v, G.walkWeight p = w}

/-- Johnson's potential `δ(V, v)`: minimum weight of any walk ending at `v` (`main.tex:465-466`). -/
noncomputable def johnsonPotential (G : WeightedDigraph V) (v : V) : ℤ :=
  G.setPotential Set.univ v

/-- First-phase potential `η⁻(v)`: Johnson's potential on the non-positive subgraph `G⁻`
(`main.tex:495-499, 702-704`). -/
noncomputable def negPotential (G : WeightedDigraph V) (v : V) : ℤ :=
  sInf {w : ℤ | ∃ (u : V) (p : G.Walk u v), G.IsNonPosWalk p ∧ G.walkWeight p = w}

/-- Elmasry's potential `η(v)`: minimum weight of an nbp-walk ending at `v`
(`main.tex:474-481`). -/
noncomputable def elmasryPotential (G : WeightedDigraph V) (v : V) : ℤ :=
  sInf {w : ℤ | ∃ (u : V) (p : G.Walk u v), G.IsNbp p ∧ G.walkWeight p = w}

/-- One iteration of Elmasry's algorithm: replace edge weights by reduced weights under `η`
(`main.tex:490-492`). Exposed so `G.elmasryStep.Walk = G.Walk` holds definitionally. -/
@[expose]
noncomputable def elmasryStep (G : WeightedDigraph V) : WeightedDigraph V :=
  G.reweight G.elmasryPotential

/-- `k` iterations of Elmasry's algorithm (`main.tex:490-492`). -/
noncomputable def elmasryIter (G : WeightedDigraph V) (k : ℕ) : WeightedDigraph V :=
  elmasryStep^[k] G

@[simp]
theorem elmasryStep_toDigraph (G : WeightedDigraph V) :
    G.elmasryStep.toDigraph = G.toDigraph := by
  rw [elmasryStep, reweight_toDigraph]

@[simp]
theorem elmasryStep_weight (G : WeightedDigraph V) (u v : V) :
    G.elmasryStep.weight u v = G.weight u v + G.elmasryPotential u - G.elmasryPotential v := by
  rw [elmasryStep, reweight_weight]

theorem IsAcyclic.elmasryStep {G : WeightedDigraph V} (hG : G.IsAcyclic) :
    G.elmasryStep.IsAcyclic :=
  hG.reweight G.elmasryPotential

@[simp]
theorem elmasryIter_zero (G : WeightedDigraph V) : G.elmasryIter 0 = G := by
  rw [elmasryIter, Function.iterate_zero, id_eq]

theorem elmasryIter_succ (G : WeightedDigraph V) (k : ℕ) :
    G.elmasryIter (k + 1) = (G.elmasryIter k).elmasryStep :=
  Function.iterate_succ_apply' elmasryStep k G

theorem elmasryIter_succ_left (G : WeightedDigraph V) (k : ℕ) :
    G.elmasryIter (k + 1) = G.elmasryStep.elmasryIter k :=
  Function.iterate_succ_apply elmasryStep k G

@[simp]
theorem elmasryIter_toDigraph (G : WeightedDigraph V) (k : ℕ) :
    (G.elmasryIter k).toDigraph = G.toDigraph := by
  induction k with
  | zero => rw [elmasryIter_zero]
  | succ k ih => rw [elmasryIter_succ, elmasryStep_toDigraph, ih]

theorem NoNegCycle.elmasryStep {G : WeightedDigraph V} (hG : G.NoNegCycle) :
    G.elmasryStep.NoNegCycle :=
  hG.reweight G.elmasryPotential

theorem NoNegCycle.elmasryIter {G : WeightedDigraph V} (hG : G.NoNegCycle) (k : ℕ) :
    (G.elmasryIter k).NoNegCycle := by
  induction k with
  | zero => simpa using hG
  | succ k ih => rw [elmasryIter_succ]; exact ih.elmasryStep

/-- `setPotential G X v` is at most the weight of any walk from `u ∈ X` to `v`. -/
theorem setPotential_le [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle) {X : Set V}
    {u v : V} (hu : u ∈ X) (p : G.Walk u v) :
    G.setPotential X v ≤ G.walkWeight p := by
  obtain ⟨B, hB⟩ := bddBelow_all_walkWeights hG
  exact csInf_le ⟨B, by rintro _ ⟨u', _, q, rfl⟩; exact hB q⟩ ⟨u, hu, p, rfl⟩

/-- When `v` is reachable from `X`, `setPotential G X v` is realized by some simple path from `X`
to `v`. -/
theorem exists_walk_eq_setPotential [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {X : Set V} {v : V} (hreach : ∃ u ∈ X, Nonempty (G.Walk u v)) :
    ∃ u ∈ X, ∃ p : G.Walk u v, p.IsPath ∧ G.walkWeight p = G.setPotential X v := by
  obtain ⟨u₀, hu₀, ⟨p₀⟩⟩ := hreach
  obtain ⟨B, hB⟩ := bddBelow_all_walkWeights hG
  have hmem : G.setPotential X v ∈ {w : ℤ | ∃ u ∈ X, ∃ p : G.Walk u v, G.walkWeight p = w} :=
    Int.csInf_mem ⟨G.walkWeight p₀, u₀, hu₀, p₀, rfl⟩
      ⟨B, by rintro _ ⟨u', _, q, rfl⟩; exact hB q⟩
  obtain ⟨u, hu, p, hp⟩ := hmem
  obtain ⟨q, hq, _, hwt⟩ := exists_isPath_sublist_weight_le hG p
  have hle : G.setPotential X v ≤ G.walkWeight q := setPotential_le hG hu q
  exact ⟨u, hu, q, hq, le_antisymm (hwt.trans_eq hp) hle⟩

/-- For any set `X` from which every vertex is reachable, `v ↦ δ(X, v)` is a neutralizing
potential (`main.tex:462-465`). -/
theorem isNeutralizingPotential_setPotential [Finite V] {G : WeightedDigraph V}
    (hG : G.NoNegCycle) {X : Set V}
    (hreach : ∀ v : V, ∃ u ∈ X, Nonempty (G.Walk u v)) :
    G.IsNeutralizingPotential (G.setPotential X) := by
  intro u v huv
  obtain ⟨x, hx, p, _, hp⟩ := exists_walk_eq_setPotential hG (hreach u)
  have hle : G.setPotential X v ≤ G.walkWeight (p.cons (PLift.up huv)) :=
    setPotential_le hG hx (p.cons (PLift.up huv))
  rw [walkWeight_cons, hp] at hle
  rw [reweight_weight]
  linarith

/-- Johnson's potential `δ(V, ·)` is a neutralizing potential (`main.tex:465-466`). -/
theorem isNeutralizingPotential_johnsonPotential [Finite V] {G : WeightedDigraph V}
    (hG : G.NoNegCycle) :
    G.IsNeutralizingPotential G.johnsonPotential :=
  isNeutralizingPotential_setPotential hG (fun v ↦ ⟨v, trivial, ⟨ArrowWalk.nil v⟩⟩)

/-- `negPotential G v` is at most the weight of any non-positive walk ending at `v`. -/
theorem negPotential_le [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {u v : V} (p : G.Walk u v) (hp : G.IsNonPosWalk p) :
    G.negPotential v ≤ G.walkWeight p := by
  obtain ⟨B, hB⟩ := bddBelow_all_walkWeights hG
  exact csInf_le ⟨B, by rintro _ ⟨_, q, _, rfl⟩; exact hB q⟩ ⟨u, p, hp, rfl⟩

/-- `negPotential G v ≤ 0` (witnessed by the empty walk at `v`). -/
theorem negPotential_nonpos [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle) (v : V) :
    G.negPotential v ≤ 0 := by
  simpa using negPotential_le hG (ArrowWalk.nil v) (isNonPosWalk_nil G v)

/-- `negPotential G v` is realized by a simple non-positive path ending at `v`. -/
theorem exists_nonPos_walk_eq_negPotential [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    (v : V) :
    ∃ (u : V) (p : G.Walk u v), p.IsPath ∧ G.IsNonPosWalk p ∧
      G.walkWeight p = G.negPotential v := by
  obtain ⟨B, hB⟩ := bddBelow_all_walkWeights hG
  have hmem : G.negPotential v ∈
      {w : ℤ | ∃ (u : V) (p : G.Walk u v), G.IsNonPosWalk p ∧ G.walkWeight p = w} :=
    Int.csInf_mem ⟨0, v, ArrowWalk.nil v, isNonPosWalk_nil G v, walkWeight_nil G v⟩
      ⟨B, by rintro _ ⟨_, q, _, rfl⟩; exact hB q⟩
  obtain ⟨u, p, hp, hwt⟩ := hmem
  obtain ⟨q, hq, hsub, hqle⟩ := exists_isPath_sublist_weight_le hG p
  have hqnp : G.IsNonPosWalk q := hp.of_sublist hsub
  have hle : G.negPotential v ≤ G.walkWeight q := negPotential_le hG q hqnp
  exact ⟨u, q, hq, hqnp, le_antisymm (hqle.trans_eq hwt) hle⟩

/-- Characterize `negPotential G v` by exhibiting a realizing non-positive walk and a lower bound
over all non-positive walks ending at `v`. -/
theorem negPotential_eq_of_le_of_exists [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {v : V} {d : ℤ}
    (hle : ∀ ⦃u : V⦄ (p : G.Walk u v), G.IsNonPosWalk p → d ≤ G.walkWeight p)
    (hex : ∃ (u : V) (p : G.Walk u v), G.IsNonPosWalk p ∧ G.walkWeight p = d) :
    G.negPotential v = d := by
  obtain ⟨u, p, hp, hwt⟩ := hex
  apply le_antisymm
  · rw [← hwt]; exact negPotential_le hG p hp
  · obtain ⟨u', p', _, hp', hwt'⟩ := exists_nonPos_walk_eq_negPotential hG v
    rw [← hwt']; exact hle p' hp'

/-- `elmasryPotential G v` is at most the weight of any nbp-walk ending at `v`. -/
theorem elmasryPotential_le [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {u v : V} (p : G.Walk u v) (hp : G.IsNbp p) :
    G.elmasryPotential v ≤ G.walkWeight p := by
  obtain ⟨B, hB⟩ := bddBelow_all_walkWeights hG
  exact csInf_le ⟨B, by rintro _ ⟨_, q, _, rfl⟩; exact hB q⟩ ⟨u, p, hp, rfl⟩

/-- `elmasryPotential G v ≤ 0` (witnessed by the empty walk at `v`). -/
theorem elmasryPotential_nonpos [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle) (v : V) :
    G.elmasryPotential v ≤ 0 := by
  simpa using elmasryPotential_le hG (ArrowWalk.nil v) (isNbp_nil G v)

/-- `elmasryPotential G v ≤ negPotential G v`. -/
theorem elmasryPotential_le_negPotential [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    (v : V) :
    G.elmasryPotential v ≤ G.negPotential v := by
  obtain ⟨u, p, _, hp, hwt⟩ := exists_nonPos_walk_eq_negPotential hG v
  rw [← hwt]
  exact elmasryPotential_le hG p (IsNbp.of_isNonPos hp)

/-- `elmasryPotential G v` is realized by a simple nbp-path ending at `v`. -/
theorem exists_nbp_walk_eq_elmasryPotential [Finite V] {G : WeightedDigraph V}
    (hG : G.NoNegCycle) (v : V) :
    ∃ (u : V) (p : G.Walk u v), p.IsPath ∧ G.IsNbp p ∧
      G.walkWeight p = G.elmasryPotential v := by
  obtain ⟨B, hB⟩ := bddBelow_all_walkWeights hG
  have hmem : G.elmasryPotential v ∈
      {w : ℤ | ∃ (u : V) (p : G.Walk u v), G.IsNbp p ∧ G.walkWeight p = w} :=
    Int.csInf_mem ⟨0, v, ArrowWalk.nil v, isNbp_nil G v, walkWeight_nil G v⟩
      ⟨B, by rintro _ ⟨_, q, _, rfl⟩; exact hB q⟩
  obtain ⟨u, p, hp, hwt⟩ := hmem
  obtain ⟨q, hq, hsub, hqle⟩ := exists_isPath_sublist_weight_le hG p
  have hqnbp : G.IsNbp q := hp.of_sublist hsub
  have hle : G.elmasryPotential v ≤ G.walkWeight q := elmasryPotential_le hG q hqnbp
  exact ⟨u, q, hq, hqnbp, le_antisymm (hqle.trans_eq hwt) hle⟩

/-- Characterize `elmasryPotential G v` by exhibiting a realizing nbp-walk and a lower bound over
all nbp-walks ending at `v`. -/
theorem elmasryPotential_eq_of_le_of_exists [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {v : V} {d : ℤ}
    (hle : ∀ ⦃u : V⦄ (p : G.Walk u v), G.IsNbp p → d ≤ G.walkWeight p)
    (hex : ∃ (u : V) (p : G.Walk u v), G.IsNbp p ∧ G.walkWeight p = d) :
    G.elmasryPotential v = d := by
  obtain ⟨u, p, hp, hwt⟩ := hex
  apply le_antisymm
  · rw [← hwt]; exact elmasryPotential_le hG p hp
  · obtain ⟨u', p', _, hp', hwt'⟩ := exists_nbp_walk_eq_elmasryPotential hG v
    rw [← hwt']; exact hle p' hp'

/-- **Validity of Elmasry's potential** (`main.tex:483-488`): non-negative edges remain
non-negative after reweighting by `η`. -/
theorem isValidPotential_elmasryPotential [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle) :
    G.IsValidPotential G.elmasryPotential := by
  intro u v huv hnn
  obtain ⟨x, p, _, hp, hwt⟩ := exists_nbp_walk_eq_elmasryPotential hG u
  have hle : G.elmasryPotential v ≤ G.walkWeight (p.cons (PLift.up huv)) :=
    elmasryPotential_le hG (p.cons (PLift.up huv)) (hp.cons_of_nonneg _ hnn)
  rw [walkWeight_cons, hwt] at hle
  rw [reweight_weight]
  linarith

/-- **No new negative edges (snake heads)** (`main.tex:527-529`): every edge that is negative
after `elmasryStep` was already negative before. -/
theorem no_new_snake_heads [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {u v : V} (huv : G.Adj u v) (hneg : G.elmasryStep.weight u v < 0) :
    G.weight u v < 0 := by
  by_contra h
  push Not at h
  have := isValidPotential_elmasryPotential hG huv h
  rw [elmasryStep_weight] at hneg
  rw [reweight_weight] at this
  omega

/-- **Two-phase characterization of Elmasry's potential** (`main.tex:494-500, 702-704`):
`η(v)` is the minimum of `η⁻(u) + ℓ(P)` over all non-negative walks `P : u ⇝ v` in `G⁺`. -/
theorem elmasryPotential_eq_sInf_negPotential_add_nonneg [Finite V] {G : WeightedDigraph V}
    (hG : G.NoNegCycle) (v : V) :
    G.elmasryPotential v =
      sInf {w : ℤ | ∃ (u : V) (p : G.Walk u v), G.IsNonNegWalk p ∧
        G.negPotential u + G.walkWeight p = w} := by
  obtain ⟨B, hB⟩ := bddBelow_all_walkWeights hG
  have hbdd : BddBelow {w : ℤ | ∃ (u : V) (p : G.Walk u v), G.IsNonNegWalk p ∧
      G.negPotential u + G.walkWeight p = w} := by
    refine ⟨B, ?_⟩
    rintro _ ⟨u, p, hp, rfl⟩
    obtain ⟨x, q, _, hq, hqwt⟩ := exists_nonPos_walk_eq_negPotential hG u
    rw [← hqwt, ← walkWeight_comp]
    exact hB (q.comp p)
  apply le_antisymm
  · refine le_csInf ⟨G.negPotential v, v, ArrowWalk.nil v, isNonNegWalk_nil G v, by simp⟩ ?_
    rintro _ ⟨u, p, hp, rfl⟩
    obtain ⟨x, q, _, hq, hqwt⟩ := exists_nonPos_walk_eq_negPotential hG u
    rw [← hqwt, ← walkWeight_comp]
    exact elmasryPotential_le hG (q.comp p) ((IsNbp.of_isNonPos hq).comp_of_nonneg hp)
  · obtain ⟨x, p, _, hp, hwt⟩ := exists_nbp_walk_eq_elmasryPotential hG v
    obtain ⟨w, p₁, p₂, rfl, h1, h2⟩ := (isNbp_iff_exists_comp p).1 hp
    rw [← hwt, walkWeight_comp]
    have hle1 : G.negPotential w ≤ G.walkWeight p₁ := negPotential_le hG p₁ h1
    have hle2 : sInf {val : ℤ | ∃ (u : V) (q : G.Walk u v), G.IsNonNegWalk q ∧
        G.negPotential u + G.walkWeight q = val} ≤ G.negPotential w + G.walkWeight p₂ :=
      csInf_le hbdd ⟨w, p₂, h2, rfl⟩
    linarith

/-- One-step relaxation bound along any non-negative edge: `η(v) ≤ η(u) + ℓ(u, v)`. -/
theorem elmasryPotential_le_add_of_nonneg [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {u v : V} (huv : G.Adj u v) (hnn : 0 ≤ G.weight u v) :
    G.elmasryPotential v ≤ G.elmasryPotential u + G.weight u v := by
  have h := isValidPotential_elmasryPotential hG huv hnn
  rw [reweight_weight] at h
  linarith

/-- Relaxation bound along any non-positive edge for `η⁻`: `η⁻(v) ≤ η⁻(u) + ℓ(u, v)`. -/
theorem negPotential_le_add_of_nonpos [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    {u v : V} (huv : G.Adj u v) (hnp : G.weight u v ≤ 0) :
    G.negPotential v ≤ G.negPotential u + G.weight u v := by
  obtain ⟨x, p, _, hp, hwt⟩ := exists_nonPos_walk_eq_negPotential hG u
  have hle := negPotential_le hG (p.cons (PLift.up huv))
    ((isNonPosWalk_cons_iff p (PLift.up huv)).2 ⟨hp, hnp⟩)
  rw [walkWeight_cons, hwt] at hle
  exact hle

/-- Inductive lower bound for `η⁻`: any function `f ≤ 0` satisfying `f v ≤ f u + ℓ(u, v)` on all
non-positive edges satisfies `f v ≤ η⁻(v)` for all `v`. -/
theorem le_negPotential_of_edges [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    (f : V → ℤ) (hf0 : ∀ v, f v ≤ 0)
    (hstep : ∀ ⦃u v : V⦄, G.Adj u v → G.weight u v ≤ 0 → f v ≤ f u + G.weight u v) (v : V) :
    f v ≤ G.negPotential v := by
  have hwalk : ∀ ⦃u w : V⦄ (p : G.Walk u w), G.IsNonPosWalk p → f w ≤ G.walkWeight p := by
    intro u w p hp
    induction p using Walk.induction with
    | nil => simpa using hf0 u
    | @cons a b p e ih =>
      have ⟨hp', he⟩ := (isNonPosWalk_cons_iff p e).1 hp
      rw [walkWeight_cons]
      linarith [ih hp', hstep e.down he]
  obtain ⟨u, p, _, hp, hwt⟩ := exists_nonPos_walk_eq_negPotential hG v
  rw [← hwt]
  exact hwalk p hp

/-- Inductive lower bound for `η`: any function `g ≤ η⁻` satisfying `g v ≤ g u + ℓ(u, v)` on all
non-negative edges satisfies `g v ≤ η(v)` for all `v`. -/
theorem le_elmasryPotential_of_edges [Finite V] {G : WeightedDigraph V} (hG : G.NoNegCycle)
    (g : V → ℤ) (hg : ∀ v, g v ≤ G.negPotential v)
    (hstep : ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ G.weight u v → g v ≤ g u + G.weight u v) (v : V) :
    g v ≤ G.elmasryPotential v := by
  have hwalk : ∀ ⦃w t : V⦄ (q : G.Walk w t), G.IsNonNegWalk q → g t ≤ g w + G.walkWeight q := by
    intro w t q hq
    induction q using Walk.induction with
    | nil => simp
    | @cons a b q e ih =>
      have ⟨hq', he⟩ := (isNonNegWalk_cons_iff q e).1 hq
      rw [walkWeight_cons]
      linarith [ih hq', hstep e.down he]
  obtain ⟨u, p, _, hp, hwt⟩ := exists_nbp_walk_eq_elmasryPotential hG v
  obtain ⟨w, p₁, p₂, rfl, h1, h2⟩ := (isNbp_iff_exists_comp p).1 hp
  rw [← hwt, walkWeight_comp]
  have hle1 : G.negPotential w ≤ G.walkWeight p₁ := negPotential_le hG p₁ h1
  linarith [hg w, hwalk p₂ h2]

/-- If `G` is already neutralized, then `η ≡ 0`. -/
theorem elmasryPotential_eq_zero_of_isNeutralized [Finite V] {G : WeightedDigraph V}
    (hneut : G.IsNeutralized) (v : V) :
    G.elmasryPotential v = 0 := by
  have hnn : ∀ ⦃a b : V⦄ (p : G.Walk a b), 0 ≤ G.walkWeight p := by
    intro a b p
    exact IsNonNegWalk.walkWeight_nonneg (fun w hw ↦ by
      rw [walkWeights, List.mem_map] at hw
      obtain ⟨e, _, rfl⟩ := hw
      exact hneut e.2.2.down)
  have hG : G.NoNegCycle := fun _ c ↦ hnn c
  exact elmasryPotential_eq_of_le_of_exists hG (fun _ p _ ↦ hnn p)
    ⟨v, ArrowWalk.nil v, isNbp_nil G v, walkWeight_nil G v⟩

/-- Once all edges are neutralized, `elmasryStep` is a fixed point. -/
theorem elmasryStep_eq_self_of_isNeutralized [Finite V] {G : WeightedDigraph V}
    (hneut : G.IsNeutralized) :
    G.elmasryStep = G := by
  ext u v
  · rfl
  · simp [elmasryPotential_eq_zero_of_isNeutralized hneut]

/-- Once neutralized, `G` remains neutralized under all subsequent iterations of Elmasry's
algorithm. -/
theorem isNeutralized_elmasryIter_of_le [Finite V] {G : WeightedDigraph V} {k m : ℕ}
    (hk : (G.elmasryIter k).IsNeutralized) (hkm : k ≤ m) :
    (G.elmasryIter m).IsNeutralized := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [← Nat.add_assoc, elmasryIter_succ, elmasryStep_eq_self_of_isNeutralized ih]
    exact ih

/-- A snake candidate in `G`: a simple path consisting of zero-weight edges followed by exactly
one negative edge (the head) (`main.tex:520-525`). -/
def IsSnakeCandidate (G : WeightedDigraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∃ (w : V) (tail : G.Walk u w) (e : G.toDigraph.AdjHom w v),
    p = tail.cons e ∧ G.IsZeroWalk tail ∧ G.weight w v < 0

theorem isSnakeCandidate_iff {G : WeightedDigraph V} {u v : V} {p : G.Walk u v} :
    G.IsSnakeCandidate p ↔
      p.IsPath ∧ ∃ (w : V) (tail : G.Walk u w) (e : G.toDigraph.AdjHom w v),
        p = tail.cons e ∧ G.IsZeroWalk tail ∧ G.weight w v < 0 := Iff.rfl

/-- A snake in `G`: an inclusion-maximal simple path consisting of zero-weight edges (its tail)
followed by a single negative edge (its head) (`main.tex:520-525`). Maximality means `p` cannot be
strictly extended to a longer snake candidate containing `p` as a suffix. -/
def IsSnake (G : WeightedDigraph V) {u v : V} (p : G.Walk u v) : Prop :=
  G.IsSnakeCandidate p ∧
    ∀ ⦃u' : V⦄ (q : G.Walk u' v), G.IsSnakeCandidate q →
      (∃ r : G.Walk u' u, q = r.comp p) →
        u' = u ∧ ∀ r : G.Walk u' u, q = r.comp p → r.length = 0

/-- Characterization of inclusion-maximal snakes: a snake candidate `p : u ⇝ v` is a snake if and
only if no vertex outside `p.vertices` has a zero-weight edge into `u`. -/
theorem isSnake_iff_no_incoming_zero_outside {G : WeightedDigraph V} {u v : V} (p : G.Walk u v) :
    G.IsSnake p ↔
      G.IsSnakeCandidate p ∧
        ∀ u' : V, G.Adj u' u → G.weight u' u = 0 → u' ∈ p.vertices := by
  constructor
  · rintro ⟨hp, hmax⟩
    refine ⟨hp, fun u' huv hwt ↦ ?_⟩
    by_contra hnot
    obtain ⟨hpath, w, tail, e, rfl, htail, hneg⟩ := hp
    let step : G.Walk u' u := (ArrowWalk.nil u').cons (PLift.up huv)
    let q : G.Walk u' v := step.comp (tail.cons e)
    have hq_cand : G.IsSnakeCandidate q := by
      refine ⟨?_, w, step.comp tail, e, ?_, ?_, hneg⟩
      · rw [ArrowWalk.isPath_def]
        change (((ArrowWalk.nil u').cons (PLift.up huv)).comp (tail.cons e)).vertices.Nodup
        rw [ArrowWalk.vertices_nil_cons_comp]
        exact List.nodup_cons.2 ⟨hnot, (ArrowWalk.isPath_def _).1 hpath⟩
      · exact @Quiver.Path.comp_cons V ⟨G.toDigraph.AdjHom⟩ _ _ _ _ step tail e
      · rw [isZeroWalk_comp_iff]
        exact ⟨fun x hx ↦ by simpa [step, hwt] using hx, htail⟩
    have h0 := (hmax q hq_cand ⟨step, rfl⟩).2 step rfl
    have h1 : step.length = 1 := by
      simp [step, ArrowWalk.length, ArrowWalk.nil, ArrowWalk.cons]
    omega
  · rintro ⟨hp, hno⟩
    refine ⟨hp, fun u' q hq ⟨r, hr⟩ ↦ ?_⟩
    have hrlen : r.length = 0 := by
      by_contra hne
      obtain ⟨c, r', e', hr'⟩ :=
        (@Quiver.Path.length_ne_zero_iff_eq_cons V ⟨G.toDigraph.AdjHom⟩ _ _ r).1 hne
      have hr'' : r = ArrowWalk.cons (Q := G.toDigraph.AdjHom) r' e' := hr'
      have hq' : q = (ArrowWalk.cons (Q := G.toDigraph.AdjHom) r' e').comp p := hr'' ▸ hr
      obtain ⟨hqpath, w, tail, e, hqeq, htail, _⟩ := hq
      have hsub : (ArrowWalk.cons (Q := G.toDigraph.AdjHom) r' e').arrows.Sublist q.arrows := by
        rw [hq', ArrowWalk.arrows_comp]
        exact List.sublist_append_left _ _
      have he'_mem : ⟨c, u, e'⟩ ∈ q.arrows :=
        hsub.subset (by rw [ArrowWalk.arrows_cons]; exact List.mem_append_right _ (by simp))
      have hce'_wt : G.weight c u = 0 := by
        rw [hqeq, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he'_mem
        rcases he'_mem with hmem | hlast
        · exact htail (G.weight c u) (List.mem_map.2 ⟨⟨c, u, e'⟩, hmem, rfl⟩)
        · obtain ⟨_, wp, tailp, ep, hpeq, _, _⟩ := hp
          have hpne : p.arrows ≠ [] := by simp [hpeq]
          have hq1 : q.arrows = (ArrowWalk.cons (Q := G.toDigraph.AdjHom) r' e').arrows ++
              p.arrows := by
            rw [hq', ArrowWalk.arrows_comp]
          have hlen_p : 0 < p.arrows.length := List.length_pos_of_ne_nil hpne
          have hlen_r : 0 < (ArrowWalk.cons (Q := G.toDigraph.AdjHom) r' e').arrows.length := by
            rw [ArrowWalk.arrows_cons, List.length_append]
            simp
          have hdrop : (ArrowWalk.cons (Q := G.toDigraph.AdjHom) r' e').arrows.length <
              q.arrows.length := by
            rw [hq1, List.length_append]
            omega
          have hnodup : q.arrows.Nodup := hqpath.nodup_arrows
          let k1 := (ArrowWalk.cons (Q := G.toDigraph.AdjHom) r' e').arrows.length - 1
          let k2 := q.arrows.length - 1
          have hk1 : k1 < q.arrows.length := by omega
          have hk2 : k2 < q.arrows.length := by omega
          have hidx1 : q.arrows[k1]'hk1 = ⟨c, u, e'⟩ := by
            simp only [k1, hq1]
            rw [List.getElem_append_left (by omega)]
            simp [ArrowWalk.arrows_cons]
          have hidx2 : q.arrows[k2]'hk2 = ⟨w, v, e⟩ := by
            simp [k2, hqeq, ArrowWalk.arrows_cons]
          have hne_idx : k1 ≠ k2 := by omega
          have hne_elem : q.arrows[k1]'hk1 ≠ q.arrows[k2]'hk2 :=
            fun heq ↦ hne_idx ((List.Nodup.getElem_inj_iff hnodup).1 heq)
          rw [hidx1, hidx2] at hne_elem
          exact absurd hlast hne_elem
      have hc_in : c ∈ p.vertices := hno c e'.down hce'_wt
      let r1 : G.Walk u' c := r'
      have hdecomp : q = r1.comp (((ArrowWalk.nil c).cons e').comp p) := by
        rw [hq']
        have h1 : ArrowWalk.cons (Q := G.toDigraph.AdjHom) r1 e' =
            r1.comp ((ArrowWalk.nil c).cons e') := by
          simp [ArrowWalk.comp, ArrowWalk.nil, ArrowWalk.cons]
        rw [h1]
        exact @Quiver.Path.comp_assoc V ⟨G.toDigraph.AdjHom⟩ _ _ _ _ r1 _ p
      have hright : (((ArrowWalk.nil c).cons e').comp p).IsPath :=
        (hdecomp ▸ hqpath).of_comp_right
      rw [ArrowWalk.isPath_def, ArrowWalk.vertices_nil_cons_comp, List.nodup_cons] at hright
      exact hright.1 hc_in
    refine ⟨@Quiver.Path.eq_of_length_zero V ⟨G.toDigraph.AdjHom⟩ _ _ r hrlen, ?_⟩
    intro r₁ hr₁
    have hlen1 : q.length = r₁.length + p.length := by
      rw [hr₁]
      exact @Quiver.Path.length_comp V ⟨G.toDigraph.AdjHom⟩ _ _ r₁ _ p
    have hlen2 : q.length = r.length + p.length := by
      rw [hr]
      exact @Quiver.Path.length_comp V ⟨G.toDigraph.AdjHom⟩ _ _ r _ p
    omega

/-- On an acyclic graph, a snake candidate `p : u ⇝ v` is a snake if and only if `u` has no
incoming zero-weight edge. -/
theorem isSnake_iff_no_incoming_zero_of_isAcyclic {G : WeightedDigraph V} (hG : G.IsAcyclic)
    {u v : V} (p : G.Walk u v) :
    G.IsSnake p ↔ G.IsSnakeCandidate p ∧ ∀ u' : V, G.Adj u' u → G.weight u' u ≠ 0 := by
  rw [isSnake_iff_no_incoming_zero_outside]
  refine and_congr_right fun _ ↦ ⟨fun h u' huv hwt ↦ ?_, fun h u' huv hwt ↦ absurd hwt (h u' huv)⟩
  have hmem := h u' huv hwt
  obtain ⟨p₁, _, _⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨G.toDigraph.AdjHom⟩
    _ _ p _ hmem
  let p1 : G.Walk u u' := p₁
  have hcyc := hG (p1.cons (PLift.up huv))
  have hlen : (p1.cons (PLift.up huv)).length = p1.length + 1 :=
    @Quiver.Path.length_cons V ⟨G.toDigraph.AdjHom⟩ _ _ _ p1 (PLift.up huv)
  omega

/-- Induced weighted subgraph on a subset `S : Set V`. -/
@[expose]
def induce (G : WeightedDigraph V) (S : Set V) : WeightedDigraph S where
  toDigraph := G.toDigraph.induce S
  weight a b := G.weight a.1 b.1

@[simp]
theorem induce_adj (G : WeightedDigraph V) (S : Set V) (a b : S) :
    (G.induce S).Adj a b ↔ G.Adj a.1 b.1 :=
  Digraph.induce_adj

@[simp]
theorem induce_weight (G : WeightedDigraph V) (S : Set V) (a b : S) :
    (G.induce S).weight a b = G.weight a.1 b.1 := rfl

/-- Graph isomorphism between weighted digraphs preserving adjacency and edge weights. -/
structure Iso (G : WeightedDigraph V) (H : WeightedDigraph W) where
  /-- Bijection on vertex sets. -/
  toEquiv : V ≃ W
  /-- Preservation and reflection of directed edges. -/
  map_adj_iff' : ∀ {u v : V}, H.Adj (toEquiv u) (toEquiv v) ↔ G.Adj u v
  /-- Preservation of edge weights on edges. -/
  map_weight' : ∀ {u v : V}, G.Adj u v → H.weight (toEquiv u) (toEquiv v) = G.weight u v

/-- Push a walk forward along a weighted digraph isomorphism. -/
def Iso.mapWalk {G : WeightedDigraph V} {H : WeightedDigraph W} (e : G.Iso H)
    {u v : V} (p : G.Walk u v) : H.Walk (e.toEquiv u) (e.toEquiv v) :=
  Walk.map e.toEquiv (fun _ _ h ↦ (e.map_adj_iff').2 h) p

/-- Inverse of a weighted digraph isomorphism. -/
def Iso.symm {G : WeightedDigraph V} {H : WeightedDigraph W} (e : G.Iso H) : H.Iso G where
  toEquiv := e.toEquiv.symm
  map_adj_iff' {u v} := by
    have h := e.map_adj_iff' (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)
    simpa using h.symm
  map_weight' {u v} huv := by
    have h1 : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) := by
      have h := e.map_adj_iff' (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)
      simp only [Equiv.apply_symm_apply] at h
      exact h.1 huv
    have h2 := e.map_weight' h1
    simpa using h2.symm

theorem Iso.walkWeights_mapWalk {G : WeightedDigraph V} {H : WeightedDigraph W} (e : G.Iso H)
    {u v : V} (p : G.Walk u v) :
    H.walkWeights (e.mapWalk p) = G.walkWeights p := by
  induction p using Walk.induction with
  | nil => simp [Iso.mapWalk]
  | @cons a b p h ih =>
    simp only [Iso.mapWalk, Walk.map_cons, walkWeights_cons] at ih ⊢
    rw [ih, e.map_weight' h.down]

theorem Iso.walkWeight_mapWalk {G : WeightedDigraph V} {H : WeightedDigraph W} (e : G.Iso H)
    {u v : V} (p : G.Walk u v) :
    H.walkWeight (e.mapWalk p) = G.walkWeight p := by
  rw [walkWeight_eq_sum_walkWeights, walkWeight_eq_sum_walkWeights, e.walkWeights_mapWalk]

theorem Iso.isNbp_mapWalk {G : WeightedDigraph V} {H : WeightedDigraph W} (e : G.Iso H)
    {u v : V} (p : G.Walk u v) :
    H.IsNbp (e.mapWalk p) ↔ G.IsNbp p := by
  simp only [IsNbp, e.walkWeights_mapWalk]

theorem Iso.noNegCycle {G : WeightedDigraph V} {H : WeightedDigraph W} (e : G.Iso H)
    (hG : G.NoNegCycle) : H.NoNegCycle := by
  intro v c
  have := hG (e.symm.mapWalk c)
  rwa [e.symm.walkWeight_mapWalk] at this

theorem Iso.isNeutralized_iff {G : WeightedDigraph V} {H : WeightedDigraph W} (e : G.Iso H) :
    H.IsNeutralized ↔ G.IsNeutralized := by
  constructor
  · intro hH u v huv
    rw [← e.map_weight' huv]
    exact hH ((e.map_adj_iff').2 huv)
  · intro hG u v huv
    have h1 : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) := (e.symm.map_adj_iff').2 huv
    have h2 := e.map_weight' h1
    simp only [Equiv.apply_symm_apply] at h2
    rw [h2]
    exact hG h1

/-- Weighted digraph isomorphisms preserve Elmasry's potential. -/
theorem Iso.elmasryPotential_map [Finite V] {G : WeightedDigraph V} {H : WeightedDigraph W}
    (e : G.Iso H) (hG : G.NoNegCycle) (v : V) :
    H.elmasryPotential (e.toEquiv v) = G.elmasryPotential v := by
  have : Finite W := Finite.of_equiv V e.toEquiv
  have hH : H.NoNegCycle := e.noNegCycle hG
  apply le_antisymm
  · obtain ⟨u, p, _, hp, hwt⟩ := exists_nbp_walk_eq_elmasryPotential hG v
    rw [← hwt, ← e.walkWeight_mapWalk p]
    exact elmasryPotential_le hH (e.mapWalk p) ((e.isNbp_mapWalk p).2 hp)
  · obtain ⟨u, p, _, hp, hwt⟩ := exists_nbp_walk_eq_elmasryPotential hH (e.toEquiv v)
    have hwt' : G.walkWeight (e.symm.mapWalk p) = H.elmasryPotential (e.toEquiv v) := by
      rw [e.symm.walkWeight_mapWalk, hwt]
    have hp' : G.IsNbp (e.symm.mapWalk p) := (e.symm.isNbp_mapWalk p).2 hp
    have hle := elmasryPotential_le hG (e.symm.mapWalk p) hp'
    rw [hwt'] at hle
    have hsym : e.symm.toEquiv (e.toEquiv v) = v := e.toEquiv.symm_apply_apply v
    rwa [hsym] at hle

/-- Weighted digraph isomorphisms commute with `elmasryStep`. -/
noncomputable def Iso.elmasryStep [Finite V] {G : WeightedDigraph V} {H : WeightedDigraph W}
    (e : G.Iso H) (hG : G.NoNegCycle) :
    G.elmasryStep.Iso H.elmasryStep where
  toEquiv := e.toEquiv
  map_adj_iff' := e.map_adj_iff'
  map_weight' {u v} huv := by
    simp only [elmasryStep_weight]
    rw [e.map_weight' huv, e.elmasryPotential_map hG u, e.elmasryPotential_map hG v]

/-- Weighted digraph isomorphisms commute with `elmasryIter`. -/
noncomputable def Iso.elmasryIter [Finite V] {G : WeightedDigraph V} {H : WeightedDigraph W}
    (e : G.Iso H) (hG : G.NoNegCycle) (k : ℕ) :
    (G.elmasryIter k).Iso (H.elmasryIter k) := by
  induction k with
  | zero => simpa only [elmasryIter_zero] using e
  | succ k ih =>
    rw [elmasryIter_succ, elmasryIter_succ]
    exact ih.elmasryStep (hG.elmasryIter k)

/-- **Non-negative prefix decoupling lemma** (`main.tex:764-768`):
If `S : Set V` is closed under outgoing edges (`∀ u ∈ S, G.Adj u v → v ∈ S`) and every edge
starting outside `S` has non-negative weight, then for all `v ∈ S`, `G.elmasryPotential v` equals
`(G.induce S).elmasryPotential ⟨v, hv⟩`. -/
theorem elmasryPotential_induce_of_nonneg_prefix [Finite V] {G : WeightedDigraph V}
    (hG : G.NoNegCycle) {S : Set V}
    (hclosed : ∀ ⦃u v : V⦄, u ∈ S → G.Adj u v → v ∈ S)
    (hpref : ∀ ⦃u v : V⦄, u ∉ S → G.Adj u v → 0 ≤ G.weight u v)
    (v : S) :
    G.elmasryPotential v.1 = (G.induce S).elmasryPotential v := by
  let lift : ∀ {a b : S}, (G.induce S).Walk a b → G.Walk a.1 b.1 :=
    Walk.map Subtype.val (fun _ _ h ↦ (induce_adj G S _ _).1 h)
  have hlift_wts : ∀ {a b : S} (p : (G.induce S).Walk a b),
      G.walkWeights (lift p) = (G.induce S).walkWeights p := by
    intro a b p
    induction p using Walk.induction with
    | nil => simp [lift]
    | @cons x y p e ih =>
      simp only [lift, Walk.map_cons, walkWeights_cons] at ih ⊢
      rw [ih, induce_weight]
  have hlift_wt : ∀ {a b : S} (p : (G.induce S).Walk a b),
      G.walkWeight (lift p) = (G.induce S).walkWeight p := by
    intro a b p
    rw [walkWeight_eq_sum_walkWeights, walkWeight_eq_sum_walkWeights, hlift_wts]
  have hS : (G.induce S).NoNegCycle := by
    intro a c
    rw [← hlift_wt c]
    exact hG (lift c)
  have hrestrict : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ S),
      ∃ (hb : b ∈ S) (q : (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩),
        (G.induce S).walkWeights q = G.walkWeights p := by
    intro a b p ha
    induction p using Walk.induction with
    | nil =>
      exact ⟨ha, ArrowWalk.nil (Q := (G.induce S).toDigraph.AdjHom) ⟨a, ha⟩, by simp⟩
    | @cons x y p e ih =>
      obtain ⟨hx, q, hq⟩ := ih
      have hy : y ∈ S := hclosed hx e.down
      refine ⟨hy, q.cons (PLift.up ((induce_adj G S ⟨x, hx⟩ ⟨y, hy⟩).2 e.down)), ?_⟩
      rw [walkWeights_cons, walkWeights_cons, hq, induce_weight]
  have hnotS : ∀ {s t : V} (r : G.Walk s t), t ∉ S → 0 ≤ G.walkWeight r := by
    intro s t r ht
    induction r using Walk.induction with
    | nil => simp
    | @cons u₁ u₂ r e₁ ih₁ =>
      have hu₁ : u₁ ∉ S := fun h ↦ ht (hclosed h e₁.down)
      rw [walkWeight_cons]
      linarith [ih₁ hu₁, hpref hu₁ e₁.down]
  have hsplit : ∀ {a b : V} (p : G.Walk a b), b ∈ S →
      ∃ (c : S) (p₁ : G.Walk a c.1) (p₂ : G.Walk c.1 b),
        p = p₁.comp p₂ ∧ 0 ≤ G.walkWeight p₁ := by
    intro a b p hb
    induction p using Walk.induction with
    | nil => exact ⟨⟨a, hb⟩, ArrowWalk.nil a, ArrowWalk.nil a, rfl, by simp⟩
    | @cons x y p e ih =>
      by_cases hx : x ∈ S
      · obtain ⟨c, p₁, p₂, hp, hwt1⟩ := ih hx
        refine ⟨c, p₁, p₂.cons e, ?_, hwt1⟩
        rw [hp]
        exact (@Quiver.Path.comp_cons V ⟨G.toDigraph.AdjHom⟩ _ _ _ _ p₁ p₂ e).symm
      · refine ⟨⟨y, hb⟩, p.cons e, ArrowWalk.nil y,
          (@Quiver.Path.comp_nil V ⟨G.toDigraph.AdjHom⟩ _ _ (p.cons e)).symm, ?_⟩
        rw [walkWeight_cons]
        linarith [hnotS p hx, hpref hx e.down]
  apply le_antisymm
  · obtain ⟨u, p, _, hp, hwt⟩ := exists_nbp_walk_eq_elmasryPotential hS v
    rw [← hwt, ← hlift_wt p]
    exact elmasryPotential_le hG (lift p) (by simpa [IsNbp, hlift_wts p] using hp)
  · obtain ⟨u, p, _, hp, hwt⟩ := exists_nbp_walk_eq_elmasryPotential hG v.1
    obtain ⟨c, p₁, p₂, rfl, hwt1⟩ := hsplit p v.2
    obtain ⟨hv', q, hq⟩ := hrestrict p₂ c.2
    have hq_nbp : (G.induce S).IsNbp q := by
      have hp2 : G.IsNbp p₂ := hp.of_comp_right
      simpa [IsNbp, hq] using hp2
    have hq_wt : (G.induce S).walkWeight q = G.walkWeight p₂ := by
      rw [walkWeight_eq_sum_walkWeights, walkWeight_eq_sum_walkWeights, hq]
    have hle : (G.induce S).elmasryPotential ⟨v.1, hv'⟩ ≤ (G.induce S).walkWeight q :=
      elmasryPotential_le hS q hq_nbp
    rw [hq_wt] at hle
    have hv_eq : (⟨v.1, hv'⟩ : S) = v := rfl
    rw [hv_eq] at hle
    rw [← hwt, walkWeight_comp]
    linarith

/-- **Iterated prefix decoupling**: if `S` is closed under outgoing edges and all edges starting
outside `S` have non-negative weight, then for every `k : ℕ`:
1. every edge starting outside `S` remains non-negative in `G.elmasryIter k`, and
2. `(G.elmasryIter k).induce S = (G.induce S).elmasryIter k`. -/
theorem induce_elmasryIter_of_nonneg_prefix [Finite V] {G : WeightedDigraph V}
    (hG : G.NoNegCycle) {S : Set V}
    (hclosed : ∀ ⦃u v : V⦄, u ∈ S → G.Adj u v → v ∈ S)
    (hpref : ∀ ⦃u v : V⦄, u ∉ S → G.Adj u v → 0 ≤ G.weight u v) (k : ℕ) :
    (∀ ⦃u v : V⦄, u ∉ S → G.Adj u v → 0 ≤ (G.elmasryIter k).weight u v) ∧
      (G.elmasryIter k).induce S = (G.induce S).elmasryIter k := by
  induction k with
  | zero => exact ⟨hpref, by simp⟩
  | succ k ih =>
    obtain ⟨hpref_k, hind_k⟩ := ih
    have hGk : (G.elmasryIter k).NoNegCycle := hG.elmasryIter k
    have hclosed_k : ∀ ⦃u v : V⦄, u ∈ S → (G.elmasryIter k).Adj u v → v ∈ S := by
      intro u v hu huv
      have : G.Adj u v := by simpa [elmasryIter_toDigraph] using huv
      exact hclosed hu this
    have hpref_k' : ∀ ⦃u v : V⦄, u ∉ S → (G.elmasryIter k).Adj u v →
        0 ≤ (G.elmasryIter k).weight u v := by
      intro u v hu huv
      have : G.Adj u v := by simpa [elmasryIter_toDigraph] using huv
      exact hpref_k hu this
    constructor
    · intro u v hu huv
      rw [elmasryIter_succ]
      have huv' : (G.elmasryIter k).Adj u v := by simpa [elmasryIter_toDigraph] using huv
      exact isValidPotential_elmasryPotential hGk huv' (hpref_k hu huv)
    · rw [elmasryIter_succ, elmasryIter_succ, ← hind_k]
      ext a b
      · simp
      · simp only [induce_weight, elmasryStep_weight]
        rw [elmasryPotential_induce_of_nonneg_prefix hGk hclosed_k hpref_k' a,
          elmasryPotential_induce_of_nonneg_prefix hGk hclosed_k hpref_k' b]

end WeightedDigraph

end Papers.arxiv_2508_04872
