module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chang Yeh, "Binary Weight Allocation
   for Multi-Objective Path Optimization: Efficient Earliest and Latest Path Discovery in
   Network Systems", arXiv:2504.04499, https://arxiv.org/abs/2504.04499. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_04499/README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2504_04499.Defs
import Papers.arxiv_2504_04499.BatOrder
import Papers.arxiv_2504_04499.PathOptimality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Theorem 4 and Corollary 1 (Latest Part), Non-Vacuity, and Section 6.1 Examples

This module provides:

1. **Joint standing-hypothesis non-vacuity witnesses**: three finite, connected, simple
   undirected binary-state networks (`triangleNetwork`, `cycle4Network`, `benchmarkNetwork`)
   satisfying all standing assumptions of Section 2.4 (`main.tex:126-130`: no self-loops, no
   parallel arcs, connected graph, distinct source and sink, binary arc states).
2. **Formal disproofs of the refuted latest-path claims**:
   * `not_theorem4_latest_path_is_bat_latest`: refutes **Theorem 4** (`main.tex:367`), showing
     that minimizing complementary weights `W(aᵢ) = 2^(m - i)` does *not* in general produce the
     BAT-latest simple path (witnessed on the 3-vertex triangle `triangleNetwork`, on the
     4-vertex equal-length cycle `cycle4Network`, and on the paper's own 6-vertex, 8-arc
     benchmark network `benchmarkNetwork`).
   * `not_corollary1_latest_equal_length`, `not_corollary1_latest_equal_distance`, and
     `not_latestVecWeight_antitone_batLt`: refute the latest-path half of **Corollary 1** and
     its reversed-inequality claim (`main.tex:370-378`), even when comparing two simple paths
     with the exact same number of arcs (`2`) and the exact same traditional distance (`2`).
   * `not_all_vecs_after_latest_path_connected`: refutes the three-region connectivity claim
     (`main.tex:34, 45, 499`) that every state vector strictly following the latest path in BAT
     order is connected in `G(X)`, even when using the *true* BAT-latest simple path.
3. **Worked examples from Section 6.1 (`main.tex:388-487`)**:
   * Full verification of Section 6.1.1 on `benchmarkNetwork` (`0 → 1 → 3 → 5` is the unique
     earliest path and `X_FC` with weight `69`, compared against `0 → 1 → 4 → 5` of weight `137`
     and `0 → 2 → 4 → 5` of weight `146`).
   * Full analysis of Section 6.1.2 on `benchmarkNetwork`: confirming that latest-weight Dijkstra
     outputs `0 → 2 → 4 → 5` (weight `73`, BAT value `146`), proving that `0 → 1 → 3 → 4 → 5`
     (BAT value `165 > 146`) is the unique *true* BAT-latest simple path, and exhibiting a
     disconnected vector `(0, 0, 0, 0, 0, 1, 1, 1)` (BAT value `224 > 165`) strictly after it.

## Main results

* `Papers.arxiv_2504_04499.not_theorem4_latest_path_is_bat_latest`
* `Papers.arxiv_2504_04499.not_corollary1_latest_equal_length`
* `Papers.arxiv_2504_04499.not_corollary1_latest_equal_distance`
* `Papers.arxiv_2504_04499.not_latestVecWeight_antitone_batLt`
* `Papers.arxiv_2504_04499.not_all_vecs_after_latest_path_connected`
* `Papers.arxiv_2504_04499.benchmark_section6_1_earliest`
* `Papers.arxiv_2504_04499.benchmark_section6_1_latest_discrepancy`
-/

public section

namespace Papers.arxiv_2504_04499

/-! ### Potential Lower-Bound Certificate, Path-Degree Lemmas, and Concrete Network Builder -/

/-- Dual potential (Dijkstra triangle-inequality) lower bound: if `φ v ≤ φ u + w(u, v)` along
every edge of `N`, then `φ v ≤ φ u + N.walkWeight w q` for every walk `q` from `u` to `v`. -/
theorem BinaryStateNetwork.walkWeight_ge_of_potential {V : Type*} {m : ℕ}
    (N : BinaryStateNetwork V m) (w : Fin m → ℕ) (φ : V → ℕ)
    (hφ : ∀ {u v : V} (h : N.graph.Adj u v), φ v ≤ φ u + w (N.arcIndex h))
    {u v : V} (q : N.graph.Walk u v) :
    φ v ≤ φ u + N.walkWeight w q := by
  induction q with
  | nil => simp
  | cons h q' ih =>
    have hstep : φ _ ≤ φ _ + w (N.arcIndex h) := hφ h
    rw [BinaryStateNetwork.walkWeight_cons]
    omega

/-- In any simple path `p` from `u` to `v`, the number of edges incident to an endpoint `v` is at
most `1`, so two distinct edges both containing `v` cannot both lie in `p.edges`. -/
private theorem not_two_edges_at_end {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂)
    (h₁ : e₁ ∈ p.edges) (h₂ : e₂ ∈ p.edges) (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : False := by
  have hrev_path : p.reverse.IsPath := hp.reverse
  have h₁' : e₁ ∈ p.reverse.edges := by simpa [SimpleGraph.Walk.edges_reverse] using h₁
  have h₂' : e₂ ∈ p.reverse.edges := by simpa [SimpleGraph.Walk.edges_reverse] using h₂
  cases hr : p.reverse with
  | nil => simp [hr] at h₁'
  | cons h q =>
    rename_i w
    rw [hr] at hrev_path h₁' h₂'
    have hv_not_q : v ∉ q.support := by
      have hnd := hrev_path.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hmem_not_q : ∀ e ∈ q.edges, v ∉ e := by
      intro e he hv
      exact hv_not_q (SimpleGraph.Walk.mem_support_of_mem_edges he hv)
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h₁' h₂'
    rcases h₁' with rfl | hq₁
    · rcases h₂' with rfl | hq₂
      · exact hne rfl
      · exact hmem_not_q e₂ hq₂ hv₂
    · exact hmem_not_q e₁ hq₁ hv₁

/-- In any simple path `p` from `u` to `v`, if an internal vertex `x` (`x ≠ u`, `x ≠ v`) lies in
an edge `e ∈ p.edges`, then `x` also lies in another distinct edge `e' ∈ p.edges`. -/
private theorem exists_other_edge_at_internal {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath → ∀ {x : V}, x ≠ u → x ≠ v →
      ∀ {e : Sym2 V}, e ∈ p.edges → x ∈ e → ∃ e' ∈ p.edges, e' ≠ e ∧ x ∈ e'
  | _, _, .nil, _, _, _, _, _, he, _ => by simp at he
  | u, v, .cons (v := w) h q, hp, x, hxu, hxv, e, he, hxe => by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · have hxw : x = w := by
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact absurd rfl hxu
        · rfl
      subst hxw
      cases q with
      | nil => exact absurd rfl hxv
      | cons h' q' =>
        rename_i w'
        have hu_not : u ∉ (SimpleGraph.Walk.cons h' q').support := by
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hne_uw' : u ≠ w' := by
          intro heq
          subst heq
          exact hu_not (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support q'))
        have hne_e : s(x, w') ≠ s(u, x) := by
          intro heq
          have hw'_mem : w' ∈ s(u, x) := by
            rw [← heq]
            exact Sym2.mem_mk_right x w'
          rcases Sym2.mem_iff.mp hw'_mem with hw'u | hw'x
          · exact hne_uw' hw'u.symm
          · exact h'.ne hw'x.symm
        exact ⟨s(x, w'), List.mem_cons_of_mem _ List.mem_cons_self, hne_e,
          Sym2.mem_mk_left x w'⟩
    · by_cases hxw : x = w
      · subst hxw
        have hu_not : u ∉ q.support := by
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hne_e : s(u, x) ≠ e := by
          intro heq
          exact hu_not (SimpleGraph.Walk.mem_support_of_mem_edges hq
            (heq ▸ Sym2.mem_mk_left u x))
        exact ⟨s(u, x), List.mem_cons_self, hne_e, Sym2.mem_mk_right u x⟩
      · obtain ⟨e', he', hne, hxe'⟩ :=
          exists_other_edge_at_internal q hp.of_cons hxw hxv hq hxe
        exact ⟨e', List.mem_cons_of_mem _ he', hne, hxe'⟩

/-- In any simple path `p`, no vertex `x` is incident to three pairwise distinct edges of `p`. -/
private theorem not_three_edges_at_vertex {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath → ∀ {x : V} {e₁ e₂ e₃ : Sym2 V},
      e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      e₁ ∈ p.edges → e₂ ∈ p.edges → e₃ ∈ p.edges →
      x ∈ e₁ → x ∈ e₂ → x ∈ e₃ → False
  | _, _, .nil, _, _, _, _, _, _, _, _, h₁, _, _, _, _, _ => by simp at h₁
  | u, v, .cons (v := w) h q, hp, x, e₁, e₂, e₃, h12, h13, h23, he₁, he₂, he₃, hx₁, hx₂, hx₃ => by
    have hu_not_q : u ∉ q.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he₁ he₂ he₃
    by_cases hxu : x = u
    · subst hxu
      have hnotq : ∀ e ∈ q.edges, x ∉ e := fun e he hx ↦
        hu_not_q (SimpleGraph.Walk.mem_support_of_mem_edges he hx)
      rcases he₁ with rfl | hq₁
      · rcases he₂ with rfl | hq₂
        · exact h12 rfl
        · exact hnotq e₂ hq₂ hx₂
      · exact hnotq e₁ hq₁ hx₁
    · by_cases hxw : x = w
      · subst hxw
        have hstart_unique :
            ∀ {a b : Sym2 V}, a ≠ b → a ∈ q.edges → b ∈ q.edges → x ∈ a → x ∈ b → False := by
          intro a b hab ha hb hxa hxb
          cases q with
          | nil => simp at ha
          | cons h' q' =>
            have hx_not_q' : x ∉ q'.support := by
              have hnd := hp.of_cons.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1
            have hnotq' : ∀ e ∈ q'.edges, x ∉ e := fun e he hx ↦
              hx_not_q' (SimpleGraph.Walk.mem_support_of_mem_edges he hx)
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at ha hb
            rcases ha with rfl | ha'
            · rcases hb with rfl | hb'
              · exact hab rfl
              · exact hnotq' b hb' hxb
            · exact hnotq' a ha' hxa
        rcases he₁ with rfl | hq₁
        · rcases he₂ with rfl | hq₂
          · exact h12 rfl
          · rcases he₃ with rfl | hq₃
            · exact h13 rfl
            · exact hstart_unique h23 hq₂ hq₃ hx₂ hx₃
        · rcases he₂ with rfl | hq₂
          · rcases he₃ with rfl | hq₃
            · exact h23 rfl
            · exact hstart_unique h13 hq₁ hq₃ hx₁ hx₃
          · exact hstart_unique h12 hq₁ hq₂ hx₁ hx₂
      · have hnot_head : x ∉ s(u, w) := by
          intro hmem
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact hxu rfl
          · exact hxw rfl
        rcases he₁ with rfl | hq₁
        · exact hnot_head hx₁
        · rcases he₂ with rfl | hq₂
          · exact hnot_head hx₂
          · rcases he₃ with rfl | hq₃
            · exact hnot_head hx₃
            · exact not_three_edges_at_vertex q hp.of_cons h12 h13 h23 hq₁ hq₂ hq₃ hx₁ hx₂ hx₃

/-- Construct a `BinaryStateNetwork (Fin n) m` from a finite indexed arc list
`arcs : Fin m → Fin n × Fin n` with no self-loops and no parallel undirected edges. -/
noncomputable def mkNetwork {n m : ℕ} (arcs : Fin m → Fin n × Fin n)
    (hnoLoop : ∀ i : Fin m, (arcs i).1 ≠ (arcs i).2)
    (hinj : Function.Injective fun i : Fin m ↦ s((arcs i).1, (arcs i).2))
    (source sink : Fin n) : BinaryStateNetwork (Fin n) m :=
  let G : SimpleGraph (Fin n) :=
    SimpleGraph.fromEdgeSet (Set.range fun i : Fin m ↦ s((arcs i).1, (arcs i).2))
  have hmem : ∀ i : Fin m, s((arcs i).1, (arcs i).2) ∈ G.edgeSet := by
    intro i
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨i, rfl⟩, hnoLoop i⟩
  let f : Fin m → G.edgeSet := fun i ↦ ⟨s((arcs i).1, (arcs i).2), hmem i⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j h ↦ hinj (congrArg Subtype.val h), fun ⟨e, he⟩ ↦ ?_⟩
    rcases e with ⟨u, v⟩
    have huv : G.Adj u v := he
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    rcases huv.1 with ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  { graph := G
    arc := Equiv.ofBijective f hf_bij
    source := source
    sink := sink }

/-- Adjacency characterization for `mkNetwork`. -/
theorem mkNetwork_adj_iff {n m : ℕ} {arcs : Fin m → Fin n × Fin n}
    {hnoLoop : ∀ i : Fin m, (arcs i).1 ≠ (arcs i).2}
    {hinj : Function.Injective fun i : Fin m ↦ s((arcs i).1, (arcs i).2)}
    {source sink u v : Fin n} :
    (mkNetwork arcs hnoLoop hinj source sink).graph.Adj u v ↔
      ∃ i : Fin m, s((arcs i).1, (arcs i).2) = s(u, v) := by
  change (SimpleGraph.fromEdgeSet _).Adj u v ↔ _
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨i, hi⟩, _⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨i, hi⟩, fun heq ↦ ?_⟩
    subst heq
    have hdiag : (s((arcs i).1, (arcs i).2)).IsDiag := by
      rw [hi]
      exact Sym2.mk_isDiag_iff.mpr rfl
    exact hnoLoop i (Sym2.mk_isDiag_iff.mp hdiag)

/-- Arc `i` of `mkNetwork` is `s((arcs i).1, (arcs i).2)`. -/
theorem mkNetwork_arc_val {n m : ℕ} {arcs : Fin m → Fin n × Fin n}
    {hnoLoop : ∀ i : Fin m, (arcs i).1 ≠ (arcs i).2}
    {hinj : Function.Injective fun i : Fin m ↦ s((arcs i).1, (arcs i).2)}
    {source sink : Fin n} (i : Fin m) :
    ((mkNetwork arcs hnoLoop hinj source sink).arc i : Sym2 (Fin n)) =
      s((arcs i).1, (arcs i).2) := by
  rfl

/-- Source of `mkNetwork`. -/
@[simp] theorem mkNetwork_source {n m : ℕ} {arcs : Fin m → Fin n × Fin n}
    {hnoLoop : ∀ i : Fin m, (arcs i).1 ≠ (arcs i).2}
    {hinj : Function.Injective fun i : Fin m ↦ s((arcs i).1, (arcs i).2)}
    {source sink : Fin n} :
    (mkNetwork arcs hnoLoop hinj source sink).source = source := by
  rfl

/-- Sink of `mkNetwork`. -/
@[simp] theorem mkNetwork_sink {n m : ℕ} {arcs : Fin m → Fin n × Fin n}
    {hnoLoop : ∀ i : Fin m, (arcs i).1 ≠ (arcs i).2}
    {hinj : Function.Injective fun i : Fin m ↦ s((arcs i).1, (arcs i).2)}
    {source sink : Fin n} :
    (mkNetwork arcs hnoLoop hinj source sink).sink = sink := by
  rfl

private theorem mkNetwork_adj {n m : ℕ} {arcs : Fin m → Fin n × Fin n}
    {hnoLoop : ∀ i : Fin m, (arcs i).1 ≠ (arcs i).2}
    {hinj : Function.Injective fun i : Fin m ↦ s((arcs i).1, (arcs i).2)}
    {source sink u v : Fin n} (i : Fin m) (h : s((arcs i).1, (arcs i).2) = s(u, v)) :
    (mkNetwork arcs hnoLoop hinj source sink).graph.Adj u v :=
  mkNetwork_adj_iff.mpr ⟨i, h⟩

private theorem mkNetwork_arcIndex {n m : ℕ} {arcs : Fin m → Fin n × Fin n}
    {hnoLoop : ∀ i : Fin m, (arcs i).1 ≠ (arcs i).2}
    {hinj : Function.Injective fun i : Fin m ↦ s((arcs i).1, (arcs i).2)}
    {source sink u v : Fin n}
    (h : (mkNetwork arcs hnoLoop hinj source sink).graph.Adj u v) (i : Fin m)
    (hi : s((arcs i).1, (arcs i).2) = s(u, v)) :
    (mkNetwork arcs hnoLoop hinj source sink).arcIndex h = i :=
  ((mkNetwork arcs hnoLoop hinj source sink).arcIndex_eq_iff h i).mpr hi

/-! ### Witness 1: Minimal 3-Vertex Triangle (Refuting Theorem 4) -/

/-- Arc list of the 3-vertex triangle `K₃`: `a₁ = {0, 1}`, `a₂ = {0, 2}`, `a₃ = {1, 2}`. -/
@[expose] def triangleArcs : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 2)]

private theorem triangleArcs_noLoop : ∀ i : Fin 3, (triangleArcs i).1 ≠ (triangleArcs i).2 := by
  decide

private theorem triangleArcs_inj :
    Function.Injective fun i : Fin 3 ↦ s((triangleArcs i).1, (triangleArcs i).2) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [triangleArcs] at h)

/-- Minimal 3-vertex connected simple network (`K₃`, source `0`, sink `2`, arcs
`a₁ = {0, 1}, a₂ = {0, 2}, a₃ = {1, 2}`) refuting Theorem 4 (`main.tex:367`). -/
noncomputable def triangleNetwork : BinaryStateNetwork (Fin 3) 3 :=
  mkNetwork triangleArcs triangleArcs_noLoop triangleArcs_inj 0 2

private theorem triangle_adj_01 : triangleNetwork.graph.Adj triangleNetwork.source 1 :=
  mkNetwork_adj 0 rfl
private theorem triangle_adj_02 :
    triangleNetwork.graph.Adj triangleNetwork.source triangleNetwork.sink :=
  mkNetwork_adj 1 rfl
private theorem triangle_adj_12 : triangleNetwork.graph.Adj 1 triangleNetwork.sink :=
  mkNetwork_adj 2 rfl

/-- Standing Assumption 2 (`main.tex:128`): `triangleNetwork` is connected. -/
theorem triangleNetwork_connected : triangleNetwork.graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Fin 3, triangleNetwork.graph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact triangle_adj_01.reachable
    · exact triangle_adj_02.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

/-- `triangleNetwork` has distinct source and sink (`0 ≠ 2`). -/
theorem triangleNetwork_source_ne_sink : triangleNetwork.source ≠ triangleNetwork.sink := by
  simp [triangleNetwork]

/-- Direct simple path `0 → 2` (arc `a₂`, indicator `(0, 1, 0)`) in `triangleNetwork`. -/
noncomputable def triangleDirectPath :
    triangleNetwork.graph.Path triangleNetwork.source triangleNetwork.sink :=
  ⟨SimpleGraph.Walk.cons triangle_adj_02 SimpleGraph.Walk.nil, by
    rw [SimpleGraph.Walk.isPath_def]
    change ([0, 2] : List (Fin 3)).Nodup
    decide⟩

/-- Detour simple path `0 → 1 → 2` (arcs `a₁, a₃`, indicator `(1, 0, 1)`) in `triangleNetwork`. -/
noncomputable def triangleDetourPath :
    triangleNetwork.graph.Path triangleNetwork.source triangleNetwork.sink :=
  ⟨SimpleGraph.Walk.cons triangle_adj_01
    (SimpleGraph.Walk.cons triangle_adj_12 SimpleGraph.Walk.nil), by
    rw [SimpleGraph.Walk.isPath_def]
    change ([0, 1, 2] : List (Fin 3)).Nodup
    decide⟩

/-- Under `latestArcWeight`, `triangleDirectPath` (`0 → 2`) has weight `2` and is the unique
minimum-weight simple path in `triangleNetwork`. -/
theorem triangleDirectPath_isMinWeightPath_latest :
    triangleNetwork.IsMinWeightPath latestArcWeight triangleDirectPath ∧
    triangleNetwork.walkWeight latestArcWeight triangleDirectPath.1 = 2 := by
  have hidx1 : triangleNetwork.arcIndex triangle_adj_02 = 1 := mkNetwork_arcIndex _ 1 rfl
  have hwt : triangleNetwork.walkWeight latestArcWeight triangleDirectPath.1 = 2 := by
    dsimp only [triangleDirectPath]
    rw [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_nil, Nat.add_zero, hidx1]
    decide
  refine ⟨(triangleNetwork.isMinWeightPath_iff latestArcWeight triangleDirectPath).mpr fun q ↦ ?_,
    hwt⟩
  have hpot := triangleNetwork.walkWeight_ge_of_potential latestArcWeight ![0, 3, 2]
    (by
      intro u v huv
      rcases mkNetwork_adj_iff.mp huv with ⟨i, hi⟩
      have hidx : triangleNetwork.arcIndex huv = i := mkNetwork_arcIndex huv i hi
      rw [hidx]
      fin_cases i <;> fin_cases u <;> fin_cases v <;>
        simp [triangleArcs, latestArcWeight_eq_two_pow] at hi ⊢)
    q
  have h0 : (![0, 3, 2] : Fin 3 → ℕ) triangleNetwork.source = 0 := rfl
  have h2 : (![0, 3, 2] : Fin 3 → ℕ) triangleNetwork.sink = 2 := rfl
  rw [h0, h2] at hpot
  omega

/-- `triangleDirectPath` (`(0, 1, 0)`, BAT rank `2`) strictly precedes `triangleDetourPath`
(`(1, 0, 1)`, BAT rank `5`) in BAT ordering `≪`, yet has strictly smaller latest weight
(`2 < 5`). -/
theorem triangle_batLt_and_latestWeight :
    batLt (triangleNetwork.walkVec triangleDirectPath.1)
      (triangleNetwork.walkVec triangleDetourPath.1) ∧
    triangleNetwork.walkWeight latestArcWeight triangleDirectPath.1 = 2 ∧
    triangleNetwork.walkWeight latestArcWeight triangleDetourPath.1 = 5 := by
  have hidx0 : triangleNetwork.arcIndex triangle_adj_01 = 0 := mkNetwork_arcIndex _ 0 rfl
  have hidx1 : triangleNetwork.arcIndex triangle_adj_02 = 1 := mkNetwork_arcIndex _ 1 rfl
  have hidx2 : triangleNetwork.arcIndex triangle_adj_12 = 2 := mkNetwork_arcIndex _ 2 rfl
  have hwt₁ : triangleNetwork.walkWeight latestArcWeight triangleDirectPath.1 = 2 :=
    triangleDirectPath_isMinWeightPath_latest.2
  have hwt₂ : triangleNetwork.walkWeight latestArcWeight triangleDetourPath.1 = 5 := by
    dsimp only [triangleDetourPath]
    rw [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_nil, Nat.add_zero, hidx0, hidx2]
    decide
  have hbat :
      batLt (triangleNetwork.walkVec triangleDirectPath.1)
        (triangleNetwork.walkVec triangleDetourPath.1) := by
    rw [batLt_iff]
    refine ⟨2, ?_, ?_, fun j hj ↦ ?_⟩
    · dsimp only [triangleDirectPath]
      rw [BinaryStateNetwork.walkVec_cons, BinaryStateNetwork.walkVec_nil, hidx1]
      decide
    · dsimp only [triangleDetourPath]
      rw [BinaryStateNetwork.walkVec_cons, BinaryStateNetwork.walkVec_cons,
        BinaryStateNetwork.walkVec_nil, hidx0, hidx2]
      decide
    · fin_cases j <;> simp at hj
  exact ⟨hbat, hwt₁, hwt₂⟩

/-- **Refutation of Theorem 4** (`main.tex:367`): under all standing assumptions of Section 2.4
(finite connected simple undirected binary-state network with no parallel arcs or self-loops and
distinct source and sink), a minimum-weight path under `W(aᵢ) = 2^(m - i)` is *not* in general the
BAT-latest simple path. -/
theorem not_theorem4_latest_path_is_bat_latest :
    ¬ (∀ (n m : ℕ) (N : BinaryStateNetwork (Fin n) m),
        N.graph.Connected → N.source ≠ N.sink →
        ∀ p : N.graph.Path N.source N.sink,
          N.IsMinWeightPath latestArcWeight p → N.IsLatestPath p) := by
  intro hthm4
  have hlat : triangleNetwork.IsLatestPath triangleDirectPath :=
    hthm4 3 3 triangleNetwork triangleNetwork_connected triangleNetwork_source_ne_sink
      triangleDirectPath triangleDirectPath_isMinWeightPath_latest.1
  have hne : triangleDetourPath ≠ triangleDirectPath := by
    intro heq
    have hwt := congrArg (fun p ↦ triangleNetwork.walkWeight latestArcWeight p.1) heq
    have h1 := triangle_batLt_and_latestWeight.2.1
    have h2 := triangle_batLt_and_latestWeight.2.2
    omega
  have hlt_rev := (triangleNetwork.isLatestPath_iff triangleDirectPath).mp hlat
    triangleDetourPath hne
  exact batLt_asymm triangle_batLt_and_latestWeight.1 hlt_rev

/-! ### Witness 2: Equal-Length 4-Cycle (Refuting Corollary 1 Latest Part & Three-Region Claim) -/

/-- Arc list of the 4-cycle `C₄`: `a₁ = {0, 1}`, `a₂ = {0, 2}`, `a₃ = {2, 3}`, `a₄ = {1, 3}`. -/
@[expose] def cycle4Arcs : Fin 4 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (2, 3), (1, 3)]

private theorem cycle4Arcs_noLoop : ∀ i : Fin 4, (cycle4Arcs i).1 ≠ (cycle4Arcs i).2 := by
  decide

private theorem cycle4Arcs_inj :
    Function.Injective fun i : Fin 4 ↦ s((cycle4Arcs i).1, (cycle4Arcs i).2) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [cycle4Arcs] at h)

/-- 4-vertex connected simple cycle (`C₄`, source `0`, sink `3`, arcs
`a₁ = {0, 1}, a₂ = {0, 2}, a₃ = {2, 3}, a₄ = {1, 3}`) whose two simple `0`-`3` paths both have
exact length `2`, refuting Corollary 1 (latest part) and the three-region connectivity claim. -/
noncomputable def cycle4Network : BinaryStateNetwork (Fin 4) 4 :=
  mkNetwork cycle4Arcs cycle4Arcs_noLoop cycle4Arcs_inj 0 3

private theorem cycle4_adj_01 : cycle4Network.graph.Adj cycle4Network.source 1 :=
  mkNetwork_adj 0 rfl
private theorem cycle4_adj_02 : cycle4Network.graph.Adj cycle4Network.source 2 :=
  mkNetwork_adj 1 rfl
private theorem cycle4_adj_23 : cycle4Network.graph.Adj 2 cycle4Network.sink :=
  mkNetwork_adj 2 rfl
private theorem cycle4_adj_13 : cycle4Network.graph.Adj 1 cycle4Network.sink :=
  mkNetwork_adj 3 rfl

/-- Standing Assumption 2 (`main.tex:128`): `cycle4Network` is connected. -/
theorem cycle4Network_connected : cycle4Network.graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Fin 4, cycle4Network.graph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact cycle4_adj_01.reachable
    · exact cycle4_adj_02.reachable
    · exact cycle4_adj_02.reachable.trans cycle4_adj_23.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

/-- `cycle4Network` has distinct source and sink (`0 ≠ 3`). -/
theorem cycle4Network_source_ne_sink : cycle4Network.source ≠ cycle4Network.sink := by
  simp [cycle4Network]

/-- Simple path `0 → 2 → 3` (arcs `a₂, a₃`, indicator `(0, 1, 1, 0)`, length `2`, BAT value `6`,
latest weight `6`). -/
noncomputable def cycle4LowerPath :
    cycle4Network.graph.Path cycle4Network.source cycle4Network.sink :=
  ⟨SimpleGraph.Walk.cons cycle4_adj_02
    (SimpleGraph.Walk.cons cycle4_adj_23 SimpleGraph.Walk.nil), by
    rw [SimpleGraph.Walk.isPath_def]
    change ([0, 2, 3] : List (Fin 4)).Nodup
    decide⟩

/-- Simple path `0 → 1 → 3` (arcs `a₁, a₄`, indicator `(1, 0, 0, 1)`, length `2`, BAT value `9`,
latest weight `9`). -/
noncomputable def cycle4UpperPath :
    cycle4Network.graph.Path cycle4Network.source cycle4Network.sink :=
  ⟨SimpleGraph.Walk.cons cycle4_adj_01
    (SimpleGraph.Walk.cons cycle4_adj_13 SimpleGraph.Walk.nil), by
    rw [SimpleGraph.Walk.isPath_def]
    change ([0, 1, 3] : List (Fin 4)).Nodup
    decide⟩

/-- Exact length, BAT order, and latest-weight comparison of the two equal-length simple paths in
`cycle4Network`: both have length `2`, `cycle4LowerPath ≪ cycle4UpperPath` (`6 < 9`), yet
`W_latest(cycle4LowerPath) = 6 < 9 = W_latest(cycle4UpperPath)`. -/
theorem cycle4_paths_comparison :
    cycle4LowerPath.1.length = 2 ∧
    cycle4UpperPath.1.length = 2 ∧
    batLt (cycle4Network.walkVec cycle4LowerPath.1) (cycle4Network.walkVec cycle4UpperPath.1) ∧
    cycle4Network.walkWeight latestArcWeight cycle4LowerPath.1 = 6 ∧
    cycle4Network.walkWeight latestArcWeight cycle4UpperPath.1 = 9 := by
  have hidx0 : cycle4Network.arcIndex cycle4_adj_01 = 0 := mkNetwork_arcIndex _ 0 rfl
  have hidx1 : cycle4Network.arcIndex cycle4_adj_02 = 1 := mkNetwork_arcIndex _ 1 rfl
  have hidx2 : cycle4Network.arcIndex cycle4_adj_23 = 2 := mkNetwork_arcIndex _ 2 rfl
  have hidx3 : cycle4Network.arcIndex cycle4_adj_13 = 3 := mkNetwork_arcIndex _ 3 rfl
  have hwt₁ : cycle4Network.walkWeight latestArcWeight cycle4LowerPath.1 = 6 := by
    dsimp only [cycle4LowerPath]
    rw [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_nil, Nat.add_zero, hidx1, hidx2]
    decide
  have hwt₂ : cycle4Network.walkWeight latestArcWeight cycle4UpperPath.1 = 9 := by
    dsimp only [cycle4UpperPath]
    rw [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_nil, Nat.add_zero, hidx0, hidx3]
    decide
  have hbat :
      batLt (cycle4Network.walkVec cycle4LowerPath.1)
        (cycle4Network.walkVec cycle4UpperPath.1) := by
    rw [batLt_iff]
    refine ⟨3, ?_, ?_, fun j hj ↦ ?_⟩
    · dsimp only [cycle4LowerPath]
      rw [BinaryStateNetwork.walkVec_cons, BinaryStateNetwork.walkVec_cons,
        BinaryStateNetwork.walkVec_nil, hidx1, hidx2]
      decide
    · dsimp only [cycle4UpperPath]
      rw [BinaryStateNetwork.walkVec_cons, BinaryStateNetwork.walkVec_cons,
        BinaryStateNetwork.walkVec_nil, hidx0, hidx3]
      decide
    · fin_cases j <;> simp at hj
  exact ⟨rfl, rfl, hbat, hwt₁, hwt₂⟩

/-- **Refutation of Corollary 1 (latest-path part, equal arc count)** (`main.tex:370-378`):
even for two simple `source`-`sink` paths with the exact same number of arcs (`2`), `P ≪ Q` does
*not* imply `W_latest(Q) < W_latest(P)`. -/
theorem not_corollary1_latest_equal_length :
    ¬ (∀ (n m : ℕ) (N : BinaryStateNetwork (Fin n) m),
        N.graph.Connected → N.source ≠ N.sink →
        ∀ (p q : N.graph.Path N.source N.sink),
          p.1.length = q.1.length →
          batLt (N.walkVec p.1) (N.walkVec q.1) →
          N.walkWeight latestArcWeight q.1 < N.walkWeight latestArcWeight p.1) := by
  intro hcor
  have hlt := hcor 4 4 cycle4Network cycle4Network_connected cycle4Network_source_ne_sink
    cycle4LowerPath cycle4UpperPath
    (cycle4_paths_comparison.1.trans cycle4_paths_comparison.2.1.symm)
    cycle4_paths_comparison.2.2.1
  have h1 := cycle4_paths_comparison.2.2.2.1
  have h2 := cycle4_paths_comparison.2.2.2.2
  omega

/-- **Refutation of Corollary 1 (latest-path part, equal traditional distance)**
(`main.tex:370-378`): even for two simple paths with identical traditional distance under a
strictly positive edge weight function `d`, `P ≪ Q` does *not* imply `W_latest(Q) < W_latest(P)`. -/
theorem not_corollary1_latest_equal_distance :
    ¬ (∀ (n m : ℕ) (N : BinaryStateNetwork (Fin n) m) (d : Fin m → ℕ),
        N.graph.Connected → N.source ≠ N.sink → (∀ i, 0 < d i) →
        ∀ (p q : N.graph.Path N.source N.sink),
          N.walkWeight d p.1 = N.walkWeight d q.1 →
          batLt (N.walkVec p.1) (N.walkVec q.1) →
          N.walkWeight latestArcWeight q.1 < N.walkWeight latestArcWeight p.1) := by
  intro hcor
  have hd_eq :
      cycle4Network.walkWeight (fun _ ↦ 1) cycle4LowerPath.1 =
        cycle4Network.walkWeight (fun _ ↦ 1) cycle4UpperPath.1 := by
    dsimp only [cycle4LowerPath, cycle4UpperPath]
    simp only [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_nil]
  have hlt := hcor 4 4 cycle4Network (fun _ ↦ 1) cycle4Network_connected
    cycle4Network_source_ne_sink (fun _ ↦ Nat.one_pos)
    cycle4LowerPath cycle4UpperPath hd_eq cycle4_paths_comparison.2.2.1
  have h1 := cycle4_paths_comparison.2.2.2.1
  have h2 := cycle4_paths_comparison.2.2.2.2
  omega

/-- **Refutation of the Eq. (3) reversed-inequality claim in Corollary 1's proof**
(`main.tex:378`): `X ≪ Y` does *not* imply `latestVecWeight Y < latestVecWeight X`. -/
theorem not_latestVecWeight_antitone_batLt :
    ¬ (∀ (m : ℕ) (X Y : StateVec m), batLt X Y → latestVecWeight Y < latestVecWeight X) := by
  intro hrev
  have hlt := hrev 4 (cycle4Network.walkVec cycle4LowerPath.1)
    (cycle4Network.walkVec cycle4UpperPath.1) cycle4_paths_comparison.2.2.1
  rw [← cycle4Network.walkWeight_latest_eq_latestVecWeight cycle4LowerPath,
    ← cycle4Network.walkWeight_latest_eq_latestVecWeight cycle4UpperPath] at hlt
  have h1 := cycle4_paths_comparison.2.2.2.1
  have h2 := cycle4_paths_comparison.2.2.2.2
  omega

/-- Every simple `0`-`3` path in `cycle4Network` is either `cycle4LowerPath` or `cycle4UpperPath`,
so `cycle4UpperPath` is the true BAT-latest simple path of `cycle4Network`. -/
theorem cycle4UpperPath_isLatestPath : cycle4Network.IsLatestPath cycle4UpperPath := by
  rw [cycle4Network.isLatestPath_iff]
  intro q hne
  have hq_eq : q = cycle4LowerPath := by
    rcases q with ⟨w, hw⟩
    cases w with
    | cons h₁ w₁ =>
      rename_i u₁
      have hu₁ : u₁ = 1 ∨ u₁ = 2 := by
        rcases mkNetwork_adj_iff.mp h₁ with ⟨i, hi⟩
        fin_cases i <;> fin_cases u₁ <;> simp [cycle4Network, cycle4Arcs] at hi ⊢
      have h0_not_w₁ : (0 : Fin 4) ∉ w₁.support := by
        have hnd := hw.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      rcases hu₁ with rfl | rfl
      · cases w₁ with
        | cons h₂ w₂ =>
          rename_i u₂
          have hu₂ : u₂ = 0 ∨ u₂ = 3 := by
            rcases mkNetwork_adj_iff.mp h₂ with ⟨i, hi⟩
            fin_cases i <;> fin_cases u₂ <;> simp [cycle4Arcs] at hi ⊢
          rcases hu₂ with rfl | rfl
          · exact absurd (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w₂)) h0_not_w₁
          · have hw₂_nil : w₂ = SimpleGraph.Walk.nil := by
              have hw₂_path : w₂.IsPath := hw.of_cons.of_cons
              cases w₂ with
              | nil => rfl
              | cons _ w₃ =>
                have h3_not_w₃ : (3 : Fin 4) ∉ w₃.support := by
                  have hnd := hw₂_path.support_nodup
                  rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1
                exact absurd (SimpleGraph.Walk.end_mem_support w₃) h3_not_w₃
            subst hw₂_nil
            exact absurd (Subtype.ext rfl) hne
      · cases w₁ with
        | cons h₂ w₂ =>
          rename_i u₂
          have hu₂ : u₂ = 0 ∨ u₂ = 3 := by
            rcases mkNetwork_adj_iff.mp h₂ with ⟨i, hi⟩
            fin_cases i <;> fin_cases u₂ <;> simp [cycle4Arcs] at hi ⊢
          rcases hu₂ with rfl | rfl
          · exact absurd (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w₂)) h0_not_w₁
          · have hw₂_nil : w₂ = SimpleGraph.Walk.nil := by
              have hw₂_path : w₂.IsPath := hw.of_cons.of_cons
              cases w₂ with
              | nil => rfl
              | cons _ w₃ =>
                have h3_not_w₃ : (3 : Fin 4) ∉ w₃.support := by
                  have hnd := hw₂_path.support_nodup
                  rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1
                exact absurd (SimpleGraph.Walk.end_mem_support w₃) h3_not_w₃
            subst hw₂_nil
            exact Subtype.ext rfl
  rw [hq_eq]
  exact cycle4_paths_comparison.2.2.1

/-- **Refutation of the three-region "after latest path is always connected" claim**
(`main.tex:34, 45, 499`): even for the *true* BAT-latest simple path `P_lat` of a connected simple
network, there exist binary state vectors `X` with `X_{P_lat} ≪ X` such that `G(X)` is
disconnected between `source` and `sink`. -/
theorem not_all_vecs_after_latest_path_connected :
    ¬ (∀ (n m : ℕ) (N : BinaryStateNetwork (Fin n) m),
        N.graph.Connected → N.source ≠ N.sink →
        ∀ p : N.graph.Path N.source N.sink, N.IsLatestPath p →
        ∀ X : StateVec m, batLt (N.walkVec p.1) X → N.IsConnectedVec X) := by
  intro hall
  let X : StateVec 4 := ![false, true, false, true]
  have hbat : batLt (cycle4Network.walkVec cycle4UpperPath.1) X := by
    have hidx0 : cycle4Network.arcIndex cycle4_adj_01 = 0 := mkNetwork_arcIndex _ 0 rfl
    have hidx3 : cycle4Network.arcIndex cycle4_adj_13 = 3 := mkNetwork_arcIndex _ 3 rfl
    rw [batLt_iff]
    refine ⟨1, ?_, rfl, fun j hj ↦ ?_⟩
    · dsimp only [cycle4UpperPath]
      rw [BinaryStateNetwork.walkVec_cons, BinaryStateNetwork.walkVec_cons,
        BinaryStateNetwork.walkVec_nil, hidx0, hidx3]
      decide
    · fin_cases j <;> simp at hj
      · dsimp only [cycle4UpperPath]
        rw [BinaryStateNetwork.walkVec_cons, BinaryStateNetwork.walkVec_cons,
          BinaryStateNetwork.walkVec_nil, hidx0, hidx3]
        decide
      · dsimp only [cycle4UpperPath]
        rw [BinaryStateNetwork.walkVec_cons, BinaryStateNetwork.walkVec_cons,
          BinaryStateNetwork.walkVec_nil, hidx0, hidx3]
        decide
  have hconn : cycle4Network.IsConnectedVec X :=
    hall 4 4 cycle4Network cycle4Network_connected cycle4Network_source_ne_sink
      cycle4UpperPath cycle4UpperPath_isLatestPath X hbat
  rcases (cycle4Network.isConnectedVec_iff X).mp hconn with ⟨w⟩
  have hinv : ∀ {u v : Fin 4}, (cycle4Network.subgraph X).Walk u v →
      (u = 0 ∨ u = 2) → (v = 0 ∨ v = 2) := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | cons h p' ih =>
      rename_i a b c
      rcases (cycle4Network.subgraph_adj_iff X).mp h with ⟨hadj, hX⟩
      rcases mkNetwork_adj_iff.mp hadj with ⟨i, hi⟩
      have hidx : cycle4Network.arcIndex hadj = i := mkNetwork_arcIndex hadj i hi
      rw [hidx] at hX
      have hb : b = 0 ∨ b = 2 := by
        fin_cases i <;> fin_cases a <;> fin_cases b <;>
          simp [X, cycle4Arcs] at hX hi hu ⊢
      exact ih hb
  have h3 := hinv w (Or.inl rfl)
  simp [cycle4Network] at h3

/-! ### Witness 3: Section 6.1 Benchmark Network (6 Nodes, 8 Arcs, `main.tex:390-487`) -/

/-- Arc list of the Section 6.1 benchmark network (`main.tex:391`, 0-based nodes `0..5`):
`a₁ = {0,1}`, `a₂ = {0,2}`, `a₃ = {1,3}`, `a₄ = {1,4}`, `a₅ = {2,4}`, `a₆ = {3,4}`,
`a₇ = {3,5}`, `a₈ = {4,5}`. -/
@[expose] def benchmarkArcs : Fin 8 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (3, 4), (3, 5), (4, 5)]

private theorem benchmarkArcs_noLoop :
    ∀ i : Fin 8, (benchmarkArcs i).1 ≠ (benchmarkArcs i).2 := by
  decide

private theorem benchmarkArcs_inj :
    Function.Injective fun i : Fin 8 ↦ s((benchmarkArcs i).1, (benchmarkArcs i).2) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [benchmarkArcs] at h)

/-- The 6-node, 8-arc benchmark network from Section 6.1 (`main.tex:390-391`, source `0`, sink `5`,
corresponding to 1-based nodes `1` and `6`). -/
noncomputable def benchmarkNetwork : BinaryStateNetwork (Fin 6) 8 :=
  mkNetwork benchmarkArcs benchmarkArcs_noLoop benchmarkArcs_inj 0 5

private theorem bench_adj_01 : benchmarkNetwork.graph.Adj benchmarkNetwork.source 1 :=
  mkNetwork_adj 0 rfl
private theorem bench_adj_02 : benchmarkNetwork.graph.Adj benchmarkNetwork.source 2 :=
  mkNetwork_adj 1 rfl
private theorem bench_adj_13 : benchmarkNetwork.graph.Adj 1 3 := mkNetwork_adj 2 rfl
private theorem bench_adj_14 : benchmarkNetwork.graph.Adj 1 4 := mkNetwork_adj 3 rfl
private theorem bench_adj_24 : benchmarkNetwork.graph.Adj 2 4 := mkNetwork_adj 4 rfl
private theorem bench_adj_34 : benchmarkNetwork.graph.Adj 3 4 := mkNetwork_adj 5 rfl
private theorem bench_adj_35 : benchmarkNetwork.graph.Adj 3 benchmarkNetwork.sink :=
  mkNetwork_adj 6 rfl
private theorem bench_adj_45 : benchmarkNetwork.graph.Adj 4 benchmarkNetwork.sink :=
  mkNetwork_adj 7 rfl

/-- Standing Assumption 2 (`main.tex:128`): `benchmarkNetwork` is connected. -/
theorem benchmarkNetwork_connected : benchmarkNetwork.graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Fin 6, benchmarkNetwork.graph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact bench_adj_01.reachable
    · exact bench_adj_02.reachable
    · exact bench_adj_01.reachable.trans bench_adj_13.reachable
    · exact bench_adj_01.reachable.trans bench_adj_14.reachable
    · exact (bench_adj_01.reachable.trans bench_adj_13.reachable).trans bench_adj_35.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

/-- `benchmarkNetwork` has distinct source and sink (`0 ≠ 5`). -/
theorem benchmarkNetwork_source_ne_sink : benchmarkNetwork.source ≠ benchmarkNetwork.sink := by
  simp [benchmarkNetwork]

/-- Section 6.1.1 earliest path `0 → 1 → 3 → 5` (arcs `a₁, a₃, a₇`, earliest weight `69`,
`X_FC = (1, 0, 1, 0, 0, 0, 1, 0)`). -/
noncomputable def benchmarkEarliestPath :
    benchmarkNetwork.graph.Path benchmarkNetwork.source benchmarkNetwork.sink :=
  ⟨SimpleGraph.Walk.cons bench_adj_01
    (SimpleGraph.Walk.cons bench_adj_13
      (SimpleGraph.Walk.cons bench_adj_35 SimpleGraph.Walk.nil)), by
    rw [SimpleGraph.Walk.isPath_def]
    change ([0, 1, 3, 5] : List (Fin 6)).Nodup
    decide⟩

/-- Section 6.1.1 alternative path `0 → 1 → 4 → 5` (arcs `a₁, a₄, a₈`, earliest weight `137`). -/
noncomputable def benchmarkAltPath137 :
    benchmarkNetwork.graph.Path benchmarkNetwork.source benchmarkNetwork.sink :=
  ⟨SimpleGraph.Walk.cons bench_adj_01
    (SimpleGraph.Walk.cons bench_adj_14
      (SimpleGraph.Walk.cons bench_adj_45 SimpleGraph.Walk.nil)), by
    rw [SimpleGraph.Walk.isPath_def]
    change ([0, 1, 4, 5] : List (Fin 6)).Nodup
    decide⟩

/-- Section 6.1.2 output of the latest-path Dijkstra algorithm `0 → 2 → 4 → 5` (arcs `a₂, a₅, a₈`,
latest weight `73`, earliest/BAT value `146`). -/
noncomputable def benchmarkLatestAlgPath :
    benchmarkNetwork.graph.Path benchmarkNetwork.source benchmarkNetwork.sink :=
  ⟨SimpleGraph.Walk.cons bench_adj_02
    (SimpleGraph.Walk.cons bench_adj_24
      (SimpleGraph.Walk.cons bench_adj_45 SimpleGraph.Walk.nil)), by
    rw [SimpleGraph.Walk.isPath_def]
    change ([0, 2, 4, 5] : List (Fin 6)).Nodup
    decide⟩

/-- The true BAT-latest simple path of `benchmarkNetwork`: `0 → 1 → 3 → 4 → 5` (arcs
`a₁, a₃, a₆, a₈`, indicator `(1, 0, 1, 0, 0, 1, 0, 1)`, BAT value `165 > 146`, latest weight
`165`). -/
noncomputable def benchmarkTrueLatestPath :
    benchmarkNetwork.graph.Path benchmarkNetwork.source benchmarkNetwork.sink :=
  ⟨SimpleGraph.Walk.cons bench_adj_01
    (SimpleGraph.Walk.cons bench_adj_13
      (SimpleGraph.Walk.cons bench_adj_34
        (SimpleGraph.Walk.cons bench_adj_45 SimpleGraph.Walk.nil))), by
    rw [SimpleGraph.Walk.isPath_def]
    change ([0, 1, 3, 4, 5] : List (Fin 6)).Nodup
    decide⟩

/-- **Section 6.1.1 Earliest Path Example Verification** (`main.tex:393-456`):
on the 6-node, 8-arc benchmark network, `0 → 1 → 3 → 5` is the unique earliest simple path and
first connected vector `X_FC` with earliest weight `69`, strictly beating `0 → 1 → 4 → 5` (`137`)
and `0 → 2 → 4 → 5` (`146`). -/
theorem benchmark_section6_1_earliest :
    benchmarkNetwork.IsEarliestPath benchmarkEarliestPath ∧
    benchmarkNetwork.IsFirstConnectedVec (benchmarkNetwork.walkVec benchmarkEarliestPath.1) ∧
    benchmarkNetwork.walkWeight earliestArcWeight benchmarkEarliestPath.1 = 69 ∧
    benchmarkNetwork.walkWeight earliestArcWeight benchmarkAltPath137.1 = 137 ∧
    benchmarkNetwork.walkWeight earliestArcWeight benchmarkLatestAlgPath.1 = 146 := by
  have h0 : benchmarkNetwork.arcIndex bench_adj_01 = 0 := mkNetwork_arcIndex _ 0 rfl
  have h1 : benchmarkNetwork.arcIndex bench_adj_02 = 1 := mkNetwork_arcIndex _ 1 rfl
  have h2 : benchmarkNetwork.arcIndex bench_adj_13 = 2 := mkNetwork_arcIndex _ 2 rfl
  have h3 : benchmarkNetwork.arcIndex bench_adj_14 = 3 := mkNetwork_arcIndex _ 3 rfl
  have h4 : benchmarkNetwork.arcIndex bench_adj_24 = 4 := mkNetwork_arcIndex _ 4 rfl
  have h6 : benchmarkNetwork.arcIndex bench_adj_35 = 6 := mkNetwork_arcIndex _ 6 rfl
  have h7 : benchmarkNetwork.arcIndex bench_adj_45 = 7 := mkNetwork_arcIndex _ 7 rfl
  have hwt69 : benchmarkNetwork.walkWeight earliestArcWeight benchmarkEarliestPath.1 = 69 := by
    dsimp only [benchmarkEarliestPath]
    rw [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_nil, Nat.add_zero,
      h0, h2, h6]
    decide
  have hwt137 : benchmarkNetwork.walkWeight earliestArcWeight benchmarkAltPath137.1 = 137 := by
    dsimp only [benchmarkAltPath137]
    rw [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_nil, Nat.add_zero,
      h0, h3, h7]
    decide
  have hwt146 : benchmarkNetwork.walkWeight earliestArcWeight benchmarkLatestAlgPath.1 = 146 := by
    dsimp only [benchmarkLatestAlgPath]
    rw [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_nil, Nat.add_zero,
      h1, h4, h7]
    decide
  have hmin : benchmarkNetwork.IsMinWeightPath earliestArcWeight benchmarkEarliestPath := by
    rw [benchmarkNetwork.isMinWeightPath_iff]
    intro q
    have hpot := benchmarkNetwork.walkWeight_ge_of_potential earliestArcWeight
      ![0, 1, 2, 5, 9, 69]
      (by
        intro u v huv
        rcases mkNetwork_adj_iff.mp huv with ⟨i, hi⟩
        have hidx : benchmarkNetwork.arcIndex huv = i := mkNetwork_arcIndex huv i hi
        rw [hidx]
        fin_cases i <;> fin_cases u <;> fin_cases v <;>
          simp [benchmarkArcs, earliestArcWeight_eq_two_pow] at hi ⊢)
      q
    have hs : (![0, 1, 2, 5, 9, 69] : Fin 6 → ℕ) benchmarkNetwork.source = 0 := rfl
    have ht : (![0, 1, 2, 5, 9, 69] : Fin 6 → ℕ) benchmarkNetwork.sink = 69 := rfl
    rw [hs, ht] at hpot
    omega
  have hearl : benchmarkNetwork.IsEarliestPath benchmarkEarliestPath :=
    benchmarkNetwork.theorem2_earliest_path_is_bat_earliest hmin
  exact ⟨hearl, benchmarkNetwork.isFirstConnectedVec_walkVec_of_isEarliestPath hearl,
    hwt69, hwt137, hwt146⟩

/-- `benchmarkTrueLatestPath` (`0 → 1 → 3 → 4 → 5`, BAT value `165`) is the unique *true*
BAT-latest simple path of `benchmarkNetwork`. -/
theorem benchmarkTrueLatestPath_isLatestPath :
    benchmarkNetwork.IsLatestPath benchmarkTrueLatestPath := by
  have h0 : benchmarkNetwork.arcIndex bench_adj_01 = 0 := mkNetwork_arcIndex _ 0 rfl
  have h2 : benchmarkNetwork.arcIndex bench_adj_13 = 2 := mkNetwork_arcIndex _ 2 rfl
  have h5 : benchmarkNetwork.arcIndex bench_adj_34 = 5 := mkNetwork_arcIndex _ 5 rfl
  have h7 : benchmarkNetwork.arcIndex bench_adj_45 = 7 := mkNetwork_arcIndex _ 7 rfl
  have hbat165 : earliestVecWeight (benchmarkNetwork.walkVec benchmarkTrueLatestPath.1) = 165 := by
    rw [← benchmarkNetwork.walkWeight_earliest_eq_earliestVecWeight benchmarkTrueLatestPath]
    dsimp only [benchmarkTrueLatestPath]
    rw [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_nil, Nat.add_zero, h0, h2, h5, h7]
    decide
  rw [benchmarkNetwork.isLatestPath_iff]
  intro q hne
  rw [batLt_iff_earliestVecWeight_lt, hbat165]
  have hneW : earliestVecWeight (benchmarkNetwork.walkVec q.1) ≠ 165 := by
    intro heq
    rw [← hbat165] at heq
    exact hne (benchmarkNetwork.walkVec_path_injective _ _ (earliestVecWeight_injective heq))
  suffices hle : earliestVecWeight (benchmarkNetwork.walkVec q.1) ≤ 165 by omega
  let X := benchmarkNetwork.walkVec q.1
  have hbit : ∀ (b : Bool) (c : ℕ), (if b = true then c else 0) ≤ c := by
    intro b c
    cases b <;> simp
  have hsum : earliestVecWeight X =
      (if X 0 = true then 1 else 0) + (if X 1 = true then 2 else 0) +
      (if X 2 = true then 4 else 0) + (if X 3 = true then 8 else 0) +
      (if X 4 = true then 16 else 0) + (if X 5 = true then 32 else 0) +
      (if X 6 = true then 64 else 0) + (if X 7 = true then 128 else 0) := by
    rw [earliestVecWeight_eq_sum, Fin.sum_univ_eight]
    rfl
  have hmem : ∀ i : Fin 8, X i = true ↔
      s((benchmarkArcs i).1, (benchmarkArcs i).2) ∈ q.1.edges := by
    intro i
    have harc : (benchmarkNetwork.arc i : Sym2 (Fin 6)) =
        s((benchmarkArcs i).1, (benchmarkArcs i).2) := rfl
    rw [← harc]
    exact benchmarkNetwork.walkVec_eq_true_iff q.1 i
  change earliestVecWeight X ≤ 165
  -- Branch 1: `X 7 = false` (`a₈` unused) ⇒ weight ≤ 127 < 165.
  cases hX7 : X 7
  · rw [hsum, hX7]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hb0 := hbit (X 0) 1
    have hb1 := hbit (X 1) 2
    have hb2 := hbit (X 2) 4
    have hb3 := hbit (X 3) 8
    have hb4 := hbit (X 4) 16
    have hb5 := hbit (X 5) 32
    have hb6 := hbit (X 6) 64
    omega
  -- Branch 2: `X 7 = true` (`a₈ = {4, 5}` used) ⇒ `X 6 = false` (`a₇ = {3, 5}` unused,
  -- degree ≤ 1 at sink `5`).
  · have hX6 : X 6 = false := by
      cases h6' : X 6
      · rfl
      · exfalso
        exact not_two_edges_at_end q.1 q.2 (by decide : s((3 : Fin 6), 5) ≠ s(4, 5))
          ((hmem 6).mp h6') ((hmem 7).mp hX7) (Sym2.mem_mk_right 3 5) (Sym2.mem_mk_right 4 5)
    -- Subbranch 2a: `X 5 = false` (`a₆` unused) ⇒ weight ≤ 1 + 2 + 4 + 8 + 16 + 128 = 159 < 165.
    cases hX5 : X 5
    · rw [hsum, hX7, hX6, hX5]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hb0 := hbit (X 0) 1
      have hb1 := hbit (X 1) 2
      have hb2 := hbit (X 2) 4
      have hb3 := hbit (X 3) 8
      have hb4 := hbit (X 4) 16
      omega
    -- Subbranch 2b: `X 5 = true` and `X 7 = true` (`a₆ = {3, 4}` and `a₈ = {4, 5}` both touch `4`).
    · have hX3 : X 3 = false := by
        cases h3' : X 3
        · rfl
        · exfalso
          exact not_three_edges_at_vertex q.1 q.2
            (by decide : s((1 : Fin 6), 4) ≠ s(3, 4))
            (by decide : s((1 : Fin 6), 4) ≠ s(4, 5))
            (by decide : s((3 : Fin 6), 4) ≠ s(4, 5))
            ((hmem 3).mp h3') ((hmem 5).mp hX5) ((hmem 7).mp hX7)
            (Sym2.mem_mk_right 1 4) (Sym2.mem_mk_right 3 4) (Sym2.mem_mk_left 4 5)
      have hX4 : X 4 = false := by
        cases h4' : X 4
        · rfl
        · exfalso
          exact not_three_edges_at_vertex q.1 q.2
            (by decide : s((2 : Fin 6), 4) ≠ s(3, 4))
            (by decide : s((2 : Fin 6), 4) ≠ s(4, 5))
            (by decide : s((3 : Fin 6), 4) ≠ s(4, 5))
            ((hmem 4).mp h4') ((hmem 5).mp hX5) ((hmem 7).mp hX7)
            (Sym2.mem_mk_right 2 4) (Sym2.mem_mk_right 3 4) (Sym2.mem_mk_left 4 5)
      -- Since `a₅ = {2, 4}` is unused and `2` is an internal vertex whose only graph edges are
      -- `a₂ = {0, 2}` and `a₅ = {2, 4}`, `a₂` must also be unused (`X 1 = false`).
      have hX1 : X 1 = false := by
        cases h1' : X 1
        · rfl
        · exfalso
          obtain ⟨e', he', hne_e, h2e'⟩ := exists_other_edge_at_internal q.1 q.2
            (by decide : (2 : Fin 6) ≠ 0) (by decide : (2 : Fin 6) ≠ 5)
            ((hmem 1).mp h1') (Sym2.mem_mk_right 0 2)
          have hmem_G : e' ∈ benchmarkNetwork.graph.edgeSet := q.1.edges_subset_edgeSet he'
          obtain ⟨i, hi⟩ : ∃ i : Fin 8, s((benchmarkArcs i).1, (benchmarkArcs i).2) = e' := by
            refine ⟨benchmarkNetwork.arc.symm ⟨e', hmem_G⟩, ?_⟩
            have hval : (benchmarkNetwork.arc (benchmarkNetwork.arc.symm ⟨e', hmem_G⟩) :
                Sym2 (Fin 6)) = e' := by
              simp
            exact hval
          have hi_in : X i = true := (hmem i).mpr (hi.symm ▸ he')
          have h2_arc : (2 : Fin 6) ∈ s((benchmarkArcs i).1, (benchmarkArcs i).2) := by
            rwa [hi]
          fin_cases i
          · simp [benchmarkArcs] at h2_arc
          · exact hne_e hi.symm
          · simp [benchmarkArcs] at h2_arc
          · simp [benchmarkArcs] at h2_arc
          · change X 4 = true at hi_in; rw [hX4] at hi_in; cases hi_in
          · simp [benchmarkArcs] at h2_arc
          · simp [benchmarkArcs] at h2_arc
          · simp [benchmarkArcs] at h2_arc
      rw [hsum, hX7, hX6, hX5, hX4, hX3, hX1]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hb0 := hbit (X 0) 1
      have hb2 := hbit (X 2) 4
      omega

/-- **Section 6.1.2 Latest Path Discrepancy on the Paper's Own Benchmark Network**
(`main.tex:458-487`):
1. `0 → 2 → 4 → 5` (`benchmarkLatestAlgPath`) IS the unique minimum-weight path under
   `latestArcWeight` with weight `73` (confirming the Dijkstra trace in Section 6.1.2).
2. However, `0 → 1 → 3 → 4 → 5` (`benchmarkTrueLatestPath`, BAT value `165`) is the unique *true*
   BAT-latest simple `0`-`5` path, strictly later in BAT order than `0 → 2 → 4 → 5` (BAT value
   `146`), refuting Section 6.1.2 (`main.tex:477-478`).
3. Moreover, the state vector `(0, 0, 0, 0, 0, 1, 1, 1)` (BAT value `224 > 165`) strictly follows
   the true BAT-latest path in BAT order yet is disconnected in `benchmarkNetwork`. -/
theorem benchmark_section6_1_latest_discrepancy :
    benchmarkNetwork.IsMinWeightPath latestArcWeight benchmarkLatestAlgPath ∧
    benchmarkNetwork.walkWeight latestArcWeight benchmarkLatestAlgPath.1 = 73 ∧
    benchmarkNetwork.IsLatestPath benchmarkTrueLatestPath ∧
    batLt (benchmarkNetwork.walkVec benchmarkLatestAlgPath.1)
      (benchmarkNetwork.walkVec benchmarkTrueLatestPath.1) ∧
    earliestVecWeight (benchmarkNetwork.walkVec benchmarkLatestAlgPath.1) = 146 ∧
    earliestVecWeight (benchmarkNetwork.walkVec benchmarkTrueLatestPath.1) = 165 ∧
    ¬ benchmarkNetwork.IsLatestPath benchmarkLatestAlgPath ∧
    ∃ X : StateVec 8,
      batLt (benchmarkNetwork.walkVec benchmarkTrueLatestPath.1) X ∧
      ¬ benchmarkNetwork.IsConnectedVec X := by
  have h0 : benchmarkNetwork.arcIndex bench_adj_01 = 0 := mkNetwork_arcIndex _ 0 rfl
  have h1 : benchmarkNetwork.arcIndex bench_adj_02 = 1 := mkNetwork_arcIndex _ 1 rfl
  have h2 : benchmarkNetwork.arcIndex bench_adj_13 = 2 := mkNetwork_arcIndex _ 2 rfl
  have h4 : benchmarkNetwork.arcIndex bench_adj_24 = 4 := mkNetwork_arcIndex _ 4 rfl
  have h5 : benchmarkNetwork.arcIndex bench_adj_34 = 5 := mkNetwork_arcIndex _ 5 rfl
  have h7 : benchmarkNetwork.arcIndex bench_adj_45 = 7 := mkNetwork_arcIndex _ 7 rfl
  have hwt73 : benchmarkNetwork.walkWeight latestArcWeight benchmarkLatestAlgPath.1 = 73 := by
    dsimp only [benchmarkLatestAlgPath]
    rw [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_nil, Nat.add_zero,
      h1, h4, h7]
    decide
  have hmin73 : benchmarkNetwork.IsMinWeightPath latestArcWeight benchmarkLatestAlgPath := by
    rw [benchmarkNetwork.isMinWeightPath_iff]
    intro q
    have hpot := benchmarkNetwork.walkWeight_ge_of_potential latestArcWeight
      ![0, 88, 64, 75, 72, 73]
      (by
        intro u v huv
        rcases mkNetwork_adj_iff.mp huv with ⟨i, hi⟩
        have hidx : benchmarkNetwork.arcIndex huv = i := mkNetwork_arcIndex huv i hi
        rw [hidx]
        fin_cases i <;> fin_cases u <;> fin_cases v <;>
          simp [benchmarkArcs, latestArcWeight_eq_two_pow] at hi ⊢)
      q
    have hs : (![0, 88, 64, 75, 72, 73] : Fin 6 → ℕ) benchmarkNetwork.source = 0 := rfl
    have ht : (![0, 88, 64, 75, 72, 73] : Fin 6 → ℕ) benchmarkNetwork.sink = 73 := rfl
    rw [hs, ht] at hpot
    omega
  have hbat146 : earliestVecWeight (benchmarkNetwork.walkVec benchmarkLatestAlgPath.1) = 146 := by
    rw [← benchmarkNetwork.walkWeight_earliest_eq_earliestVecWeight benchmarkLatestAlgPath]
    exact benchmark_section6_1_earliest.2.2.2.2
  have hbat165 : earliestVecWeight (benchmarkNetwork.walkVec benchmarkTrueLatestPath.1) = 165 := by
    rw [← benchmarkNetwork.walkWeight_earliest_eq_earliestVecWeight benchmarkTrueLatestPath]
    dsimp only [benchmarkTrueLatestPath]
    rw [BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_cons, BinaryStateNetwork.walkWeight_cons,
      BinaryStateNetwork.walkWeight_nil, Nat.add_zero, h0, h2, h5, h7]
    decide
  have hbat_lt :
      batLt (benchmarkNetwork.walkVec benchmarkLatestAlgPath.1)
        (benchmarkNetwork.walkVec benchmarkTrueLatestPath.1) := by
    rw [batLt_iff_earliestVecWeight_lt, hbat146, hbat165]
    omega
  have hnot_lat : ¬ benchmarkNetwork.IsLatestPath benchmarkLatestAlgPath := by
    intro hlat
    have hne : benchmarkTrueLatestPath ≠ benchmarkLatestAlgPath := by
      intro heq
      have := congrArg (fun p ↦ earliestVecWeight (benchmarkNetwork.walkVec p.1)) heq
      omega
    exact batLt_asymm hbat_lt
      ((benchmarkNetwork.isLatestPath_iff benchmarkLatestAlgPath).mp hlat
        benchmarkTrueLatestPath hne)
  let X : StateVec 8 := ![false, false, false, false, false, true, true, true]
  have hbatX : batLt (benchmarkNetwork.walkVec benchmarkTrueLatestPath.1) X := by
    rw [batLt_iff_earliestVecWeight_lt, hbat165, earliestVecWeight_eq_sum]
    have hWX : ∑ i : Fin 8, (if X i = true then earliestArcWeight i else 0) = 224 := by
      decide
    omega
  have hdiscX : ¬ benchmarkNetwork.IsConnectedVec X := by
    intro hconn
    rcases (benchmarkNetwork.isConnectedVec_iff X).mp hconn with ⟨w⟩
    cases w with
    | cons h w' =>
      rename_i u
      clear w'
      rcases (benchmarkNetwork.subgraph_adj_iff X).mp h with ⟨hadj, hXi⟩
      rcases mkNetwork_adj_iff.mp hadj with ⟨i, hi⟩
      have hidx : benchmarkNetwork.arcIndex hadj = i := mkNetwork_arcIndex hadj i hi
      rw [hidx] at hXi
      fin_cases i <;> fin_cases u <;> simp [benchmarkNetwork, X, benchmarkArcs] at hXi hi
  exact ⟨hmin73, hwt73, benchmarkTrueLatestPath_isLatestPath, hbat_lt, hbat146, hbat165,
    hnot_lat, X, hbatX, hdiscX⟩

end Papers.arxiv_2504_04499
