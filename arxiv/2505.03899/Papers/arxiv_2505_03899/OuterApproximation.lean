module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Davarnia, Mohammadreza Kiaghadi, "A
   Graphical Global Optimization Framework for Parameter Estimation of Statistical Models with
   Nonconvex Regularization Functions", arXiv:2505.03899, https://arxiv.org/abs/2505.03899v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_03899.DecisionDiagram

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Outer Approximation, Network Flow Polytopes, and Subgradient Cut Generation

This module formalizes the outer approximation convex-hull representation, projection-cone
separation linear program, and derivative-free subgradient separation algorithm for layered
decision diagrams from Danial Davarnia and Mohammadreza Kiaghadi, *A Graphical Global Optimization
Framework for Parameter Estimation of Statistical Models with Nonconvex Regularization Functions*
(`arXiv:2505.03899v1`), under standard Lean axioms.

For any finite layered decision diagram $\mathcal{D}$ of positive dimension $n$, routing one
unit of flow from the root node $r$ to the terminal node $t$ and projecting the arc-flow polytope
onto the label-weighted coordinate vector recovers the exact convex hull
$\mathrm{conv}(\mathrm{Sol}(\mathcal{D})) \subseteq \mathbb{R}^n$. Dualizing the resulting
feasibility system via Fourier–Motzkin elimination yields the projection-cone separation oracle
and valid separating hyperplanes whenever $\bar{x} \notin \mathrm{conv}(\mathrm{Sol}(\mathcal{D}))$.
To avoid solving full-scale LPs repeatedly inside branch-and-bound, the subgradient separation
algorithm maintains dual directions on the Euclidean unit ball, evaluates supergradients via longest
root-to-terminal paths, and generates valid separating inequalities.

## Main declarations

* `Papers.arxiv_2505_03899.DecisionDiagram.flowSupply`,
  `Papers.arxiv_2505_03899.DecisionDiagram.flowBalance`,
  `Papers.arxiv_2505_03899.DecisionDiagram.IsFlowFeasible`,
  `Papers.arxiv_2505_03899.DecisionDiagram.flowPolytope`,
  `Papers.arxiv_2505_03899.DecisionDiagram.flowPolytopeProj`: network flow supply vector, node
  flow conservation, lifted network-flow polytope $\mathcal{G}(\mathcal{D})$, and its coordinate
  projection $\mathrm{proj}_x \mathcal{G}(\mathcal{D})$.
* `Papers.arxiv_2505_03899.prop_behle`: exact convex-hull equivalence
  $\mathrm{proj}_x \mathcal{G}(\mathcal{D}) = \mathrm{conv}(\mathrm{Sol}(\mathcal{D}))$ for
  every decision diagram of dimension $n > 0$.
* `Papers.arxiv_2505_03899.DecisionDiagram.IsProjConeRay`,
  `Papers.arxiv_2505_03899.sepObj`, `Papers.arxiv_2505_03899.prop_separation_iff`,
  `Papers.arxiv_2505_03899.prop_separation_ray`: projection-cone feasibility, separation LP
  objective, zero-optimum characterization of membership in
  $\mathrm{conv}(\mathrm{Sol}(\mathcal{D}))$, and separating recession ray existence when
  $\bar{x} \notin \mathrm{conv}(\mathrm{Sol}(\mathcal{D}))$.
* `Papers.arxiv_2505_03899.pathWeight`, `Papers.arxiv_2505_03899.IsLongestRTPath`,
  `Papers.arxiv_2505_03899.exists_isLongestRTPath`, `Papers.arxiv_2505_03899.unitBallProj`:
  arc-weighted longest root-to-terminal path characterization and Euclidean unit-ball projection.
* `Papers.arxiv_2505_03899.SubgradientState`, `Papers.arxiv_2505_03899.subgradientStep`,
  `Papers.arxiv_2505_03899.subgradientRun`,
  `Papers.arxiv_2505_03899.subgradient_subgradient_ineq`,
  `Papers.arxiv_2505_03899.subgradientRun_valid_separating_cut`: state machine and invariants
  for the subgradient separation procedure, supergradient inequality for the dual objective, and
  validity and strict separation of the returned cut whenever $\Delta^* > 0$.
* `Papers.arxiv_2505_03899.twoLayerExampleDD_flowPolytopeProj`,
  `Papers.arxiv_2505_03899.twoLayer_explicit_separation`,
  `Papers.arxiv_2505_03899.twoLayer_subgradient_separation`: concrete instantiations on
  `twoLayerExampleDD` separating $(2, 2)$ from the pentagonal convex hull via $x_0 + x_1 \le 3$.

## Source correspondence

Corresponds to `sample_paper.tex` (`arXiv:2505.03899v1`), Section
4.2:
* Proposition 4: `flowSupply`, `flowBalance`, `IsFlowFeasible`,
  `flowPolytope`, `flowPolytopeProj`, `prop_behle`.
* Proposition 5: `IsProjConeRay`, `sepObj`, `prop_separation_iff`,
  `prop_separation_ray`.
* Algorithm 2: `pathWeight`, `IsLongestRTPath`,
  `exists_isLongestRTPath`, `unitBallProj`, `SubgradientState`, `subgradientStep`,
  `subgradientRun`, `subgradient_subgradient_ineq`, `subgradientRun_valid_separating_cut`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_03899

/-! ### 1. Network flow polytope and convex hull characterization -/

namespace DecisionDiagram

section FlowPolytope

variable {n : ℕ} (dd : DecisionDiagram n)

/-- Unit root-to-terminal network flow supply vector $f_u$ on nodes $u \in \mathcal{U}$: `1` at
the root node, `-1` at the terminal node (when distinct from the root), and `0` at all
intermediate nodes. -/
def flowSupply (u : dd.Node) : ℝ :=
  if u = dd.root then 1 else if u = dd.terminal then -1 else 0

lemma flowSupply_def (u : dd.Node) :
    dd.flowSupply u = if u = dd.root then 1 else if u = dd.terminal then -1 else 0 :=
  rfl

@[simp, grind =]
lemma flowSupply_root : dd.flowSupply dd.root = 1 := by
  simp [flowSupply]

@[simp, grind =]
lemma flowSupply_terminal (hn : 0 < n) : dd.flowSupply dd.terminal = -1 := by
  have hne : dd.terminal ≠ dd.root := (dd.root_ne_terminal hn).symm
  simp [flowSupply, hne]

lemma flowSupply_of_ne {u : dd.Node} (hur : u ≠ dd.root) (hut : u ≠ dd.terminal) :
    dd.flowSupply u = 0 := by
  simp [flowSupply, hur, hut]

/-- When `0 < n`, the root and terminal supplies cancel so the total supply across all nodes is
zero. -/
theorem sum_flowSupply (hn : 0 < n) : ∑ u : dd.Node, dd.flowSupply u = 0 := by
  have hne := dd.root_ne_terminal hn
  have hsplit : ∀ u : dd.Node, dd.flowSupply u =
      (if u = dd.root then (1 : ℝ) else 0) + (if u = dd.terminal then (-1 : ℝ) else 0) := by
    intro u
    by_cases hur : u = dd.root
    · subst hur; simp [hne]
    · by_cases hut : u = dd.terminal
      · subst hut; simp [flowSupply, hne.symm]
      · simp [flowSupply, hur, hut]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp

/-- Weighting `flowSupply` by any node potential `θ : dd.Node → ℝ` evaluates to
`θ dd.root - θ dd.terminal` when `0 < n`. -/
theorem sum_mul_flowSupply (hn : 0 < n) (θ : dd.Node → ℝ) :
    ∑ u : dd.Node, θ u * dd.flowSupply u = θ dd.root - θ dd.terminal := by
  have hne := dd.root_ne_terminal hn
  have hsplit : ∀ u : dd.Node, θ u * dd.flowSupply u =
      (if u = dd.root then θ u else 0) - (if u = dd.terminal then θ u else 0) := by
    intro u
    by_cases hur : u = dd.root
    · subst hur; simp [hne]
    · by_cases hut : u = dd.terminal
      · subst hut; simp [flowSupply, hne.symm]
      · simp [flowSupply, hur, hut]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  simp

/-- Flow conservation constraint at node `u` for an arc-flow vector `y : dd.Arc → ℝ`. -/
def flowBalance (y : dd.Arc → ℝ) (u : dd.Node) : Prop :=
  (∑ a ∈ dd.outArcs u, y a) - (∑ a ∈ dd.inArcs u, y a) = dd.flowSupply u

lemma flowBalance_def (y : dd.Arc → ℝ) (u : dd.Node) :
    dd.flowBalance y u ↔
      (∑ a ∈ dd.outArcs u, y a) - (∑ a ∈ dd.inArcs u, y a) = dd.flowSupply u :=
  Iff.rfl

/-- Nonnegative unit root-to-terminal arc-flow feasibility predicate on `dd`. -/
def IsFlowFeasible (y : dd.Arc → ℝ) : Prop :=
  (∀ u, dd.flowBalance y u) ∧ (∀ a, 0 ≤ y a)

lemma isFlowFeasible_def (y : dd.Arc → ℝ) :
    dd.IsFlowFeasible y ↔ (∀ u, dd.flowBalance y u) ∧ (∀ a, 0 ≤ y a) :=
  Iff.rfl

@[grind =]
lemma isFlowFeasible_iff (y : dd.Arc → ℝ) :
    dd.IsFlowFeasible y ↔
      (∀ u, (∑ a ∈ dd.outArcs u, y a) - (∑ a ∈ dd.inArcs u, y a) = dd.flowSupply u) ∧
        (∀ a, 0 ≤ y a) :=
  Iff.rfl

/-- The lifted network-flow polytope $\mathcal{G}(\mathcal{D}) \subseteq \mathbb{R}^n \times
\mathbb{R}^{|\mathcal{A}|}$ coupling nonnegative unit $r$-$t$ arc flows $y$ with encoded
coordinates $x_k = \sum_{a \in \mathcal{A}_k} l(a) y_a$. -/
def flowPolytope : Set ((Fin n → ℝ) × (dd.Arc → ℝ)) :=
  { p | dd.IsFlowFeasible p.2 ∧
    ∀ k : Fin n, ∑ a ∈ dd.arcLayerSet k, dd.label a * p.2 a = p.1 k }

lemma flowPolytope_def :
    dd.flowPolytope =
      { p | dd.IsFlowFeasible p.2 ∧
        ∀ k : Fin n, ∑ a ∈ dd.arcLayerSet k, dd.label a * p.2 a = p.1 k } :=
  rfl

@[simp, grind =]
lemma mem_flowPolytope_iff {p : (Fin n → ℝ) × (dd.Arc → ℝ)} :
    p ∈ dd.flowPolytope ↔
      dd.IsFlowFeasible p.2 ∧
        ∀ k : Fin n, ∑ a ∈ dd.arcLayerSet k, dd.label a * p.2 a = p.1 k :=
  Iff.rfl

/-- The lifted network-flow polytope `dd.flowPolytope` is convex over `ℝ`. -/
theorem convex_flowPolytope : Convex ℝ dd.flowPolytope := by
  rintro ⟨x₁, y₁⟩ ⟨hy₁, hx₁⟩ ⟨x₂, y₂⟩ ⟨hy₂, hx₂⟩ a b ha hb hab
  refine ⟨⟨fun u ↦ ?_, fun e ↦ add_nonneg (mul_nonneg ha (hy₁.2 e))
      (mul_nonneg hb (hy₂.2 e))⟩, fun k ↦ ?_⟩
  · have h1 := hy₁.1 u
    have h2 := hy₂.1 u
    simp only [flowBalance, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      (a * ∑ e ∈ dd.outArcs u, y₁ e + b * ∑ e ∈ dd.outArcs u, y₂ e) -
          (a * ∑ e ∈ dd.inArcs u, y₁ e + b * ∑ e ∈ dd.inArcs u, y₂ e)
          = a * ((∑ e ∈ dd.outArcs u, y₁ e) - (∑ e ∈ dd.inArcs u, y₁ e)) +
              b * ((∑ e ∈ dd.outArcs u, y₂ e) - (∑ e ∈ dd.inArcs u, y₂ e)) := by ring
      _ = (a + b) * dd.flowSupply u := by rw [h1, h2]; ring
      _ = dd.flowSupply u := by rw [hab, one_mul]
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsum :
        ∑ e ∈ dd.arcLayerSet k, dd.label e * (a * y₁ e + b * y₂ e) =
          a * (∑ e ∈ dd.arcLayerSet k, dd.label e * y₁ e) +
            b * (∑ e ∈ dd.arcLayerSet k, dd.label e * y₂ e) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hsum, hx₁ k, hx₂ k]

/-- The projection $\mathrm{proj}_x \mathcal{G}(\mathcal{D}) \subseteq \mathbb{R}^n$ of the
lifted network-flow polytope onto the original decision variables $x$. -/
def flowPolytopeProj : Set (Fin n → ℝ) :=
  Prod.fst '' dd.flowPolytope

lemma flowPolytopeProj_def : dd.flowPolytopeProj = Prod.fst '' dd.flowPolytope :=
  rfl

@[simp, grind =]
lemma mem_flowPolytopeProj_iff {x : Fin n → ℝ} :
    x ∈ dd.flowPolytopeProj ↔
      ∃ y : dd.Arc → ℝ, dd.IsFlowFeasible y ∧
        ∀ k : Fin n, ∑ a ∈ dd.arcLayerSet k, dd.label a * y a = x k := by
  constructor
  · rintro ⟨⟨_, y⟩, hmem, rfl⟩; exact ⟨y, hmem⟩
  · rintro ⟨y, hy⟩; exact ⟨(x, y), hy, rfl⟩

/-- The projected network-flow polytope `dd.flowPolytopeProj` is convex over `ℝ`. -/
theorem convex_flowPolytopeProj : Convex ℝ dd.flowPolytopeProj := by
  simpa [flowPolytopeProj] using
    dd.convex_flowPolytope.linear_image (LinearMap.fst ℝ (Fin n → ℝ) (dd.Arc → ℝ))

end FlowPolytope

end DecisionDiagram

export DecisionDiagram (flowSupply flowSupply_def flowSupply_root flowSupply_terminal
  flowSupply_of_ne sum_flowSupply sum_mul_flowSupply flowBalance flowBalance_def IsFlowFeasible
  isFlowFeasible_def isFlowFeasible_iff flowPolytope flowPolytope_def mem_flowPolytope_iff
  convex_flowPolytope flowPolytopeProj flowPolytopeProj_def mem_flowPolytopeProj_iff
  convex_flowPolytopeProj)

section Behle

/-- Unit indicator flow `pathFlow p : dd.Arc → ℝ` along a root-to-terminal path `p`, assigning
`1` to each arc `p.arc k` used by the path and `0` to all other arcs. -/
def pathFlow {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n} (p : RTPath dd hn) :
    dd.Arc → ℝ :=
  fun a ↦ if p.arc (dd.arcLayer a) = a then 1 else 0

lemma pathFlow_def {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n} (p : RTPath dd hn) :
    pathFlow p = fun a ↦ if p.arc (dd.arcLayer a) = a then 1 else 0 :=
  rfl

lemma pathFlow_nonneg {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n} (p : RTPath dd hn)
    (a : dd.Arc) : 0 ≤ pathFlow p a := by
  dsimp [pathFlow]
  split_ifs <;> norm_num

@[simp, grind =]
lemma pathFlow_arc {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n} (p : RTPath dd hn)
    (k : Fin n) : pathFlow p (p.arc k) = 1 := by
  simp [pathFlow]

/-- The indicator flow `pathFlow p` of any root-to-terminal path `p` is flow-feasible. -/
theorem pathFlow_isFlowFeasible {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (p : RTPath dd hn) : dd.IsFlowFeasible (pathFlow p) :=
  ⟨fun u ↦ dd.path_indicator_outArcs_sub_inArcs p u, pathFlow_nonneg p⟩

/-- Pairing `p.point` with `pathFlow p` produces a vertex in `dd.flowPolytope`. -/
theorem pathFlow_mem_flowPolytope {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (p : RTPath dd hn) : (p.point, pathFlow p) ∈ dd.flowPolytope :=
  ⟨pathFlow_isFlowFeasible p, fun k ↦ dd.path_indicator_sum_arcLayerSet_label p k⟩

/-- Every encoded path point `p.point` lies in `dd.flowPolytopeProj`. -/
theorem point_mem_flowPolytopeProj {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (p : RTPath dd hn) : p.point ∈ dd.flowPolytopeProj :=
  ⟨(p.point, pathFlow p), pathFlow_mem_flowPolytope p, rfl⟩

/-- Any flow satisfying `c * flowSupply` conservation has total flow `c` across every arc layer
`k : Fin n`. -/
private lemma sum_arcLayerSet_eq_of_flowBalance_mul {n : ℕ} {dd : DecisionDiagram n}
    {y : dd.Arc → ℝ} {c : ℝ}
    (hy : ∀ u, (∑ a ∈ dd.outArcs u, y a) - (∑ a ∈ dd.inArcs u, y a) = c * dd.flowSupply u)
    (k : Fin n) :
    ∑ a ∈ dd.arcLayerSet k, y a = c := by
  rw [← dd.sum_nodeLayer_le_outArcs_sub_inArcs y k]
  have hsum :
      ∑ u ∈ Finset.univ.filter (fun u ↦ dd.nodeLayer u ≤ k.castSucc),
          ((∑ a ∈ dd.outArcs u, y a) - (∑ a ∈ dd.inArcs u, y a)) =
        ∑ u ∈ Finset.univ.filter (fun u ↦ dd.nodeLayer u ≤ k.castSucc),
          c * dd.flowSupply u :=
    Finset.sum_congr rfl fun u _ ↦ hy u
  rw [hsum, Finset.sum_eq_single dd.root]
  · simp
  · intro u hu hur
    rw [Finset.mem_filter] at hu
    have hut : u ≠ dd.terminal := fun hEq ↦ by
      have hle := hu.2
      rw [hEq, dd.terminal_layer] at hle
      exact (Fin.castSucc_lt_last k).not_ge hle
    rw [dd.flowSupply_of_ne hur hut, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩))

/-- Peeling a positive-flow root-to-terminal path from any nonzero nonnegative scaled flow `y`
satisfying `c * flowSupply` conservation with `0 < c`. -/
private lemma exists_pos_rtPath_of_flowBalance_mul {n : ℕ} {dd : DecisionDiagram n} (hn : 0 < n)
    {y : dd.Arc → ℝ} {c : ℝ} (hc : 0 < c) (hy_nn : ∀ a, 0 ≤ y a)
    (hy_bal : ∀ u, (∑ a ∈ dd.outArcs u, y a) - (∑ a ∈ dd.inArcs u, y a) = c * dd.flowSupply u) :
    ∃ p : RTPath dd hn, ∀ k : Fin n, 0 < y (p.arc k) := by
  have hwalk : ∀ m : ℕ, m ≤ n →
      ∃ (u : Fin (m + 1) → dd.Node) (a : Fin m → dd.Arc),
        u 0 = dd.root ∧
        (∀ i : Fin (m + 1), (dd.nodeLayer (u i)).1 = i.1) ∧
        (∀ j : Fin m, (dd.arcLayer (a j)).1 = j.1) ∧
        (∀ j : Fin m, dd.tail (a j) = u j.castSucc) ∧
        (∀ j : Fin m, dd.head (a j) = u j.succ) ∧
        (∀ j : Fin m, 0 < y (a j)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ ↦ dd.root, Fin.elim0, rfl, fun i ↦ by fin_cases i; simp,
        fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    | succ m ih =>
      obtain ⟨u, a, hu0, hulay, halay, htail, hhead, hpos⟩ := ih (Nat.le_of_succ_le hm)
      let v : dd.Node := u (Fin.last m)
      have hv_lay : (dd.nodeLayer v).1 = m := hulay (Fin.last m)
      have hout_pos : 0 < ∑ e ∈ dd.outArcs v, y e := by
        by_cases hm0 : m = 0
        · have hv_root : v = dd.root := by
            have h0 : (Fin.last m : Fin (m + 1)) = 0 := by ext; simp [hm0]
            dsimp [v]; rw [h0, hu0]
          have hbal := hy_bal dd.root
          rw [dd.inArcs_root_eq_empty, Finset.sum_empty, sub_zero, dd.flowSupply_root,
            mul_one] at hbal
          rw [hv_root]
          linarith
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          let j₀ : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
          have hj₀_succ : j₀.succ = Fin.last m := by
            ext; simp only [Fin.val_succ, Fin.val_last, j₀]; omega
          have ha_in : a j₀ ∈ dd.inArcs v := by
            rw [dd.mem_inArcs_iff, hhead j₀, hj₀_succ]
          have hin_pos : 0 < ∑ e ∈ dd.inArcs v, y e :=
            lt_of_lt_of_le (hpos j₀) (Finset.single_le_sum (fun e _ ↦ hy_nn e) ha_in)
          have hvr : v ≠ dd.root := fun hEq ↦ by
            have h0 := congrArg (fun z ↦ (dd.nodeLayer z).1) hEq
            rw [hv_lay, dd.root_layer] at h0; exact hm0 h0
          have hvt : v ≠ dd.terminal := fun hEq ↦ by
            have hn_eq := congrArg (fun z ↦ (dd.nodeLayer z).1) hEq
            rw [hv_lay, dd.terminal_layer, Fin.val_last] at hn_eq; omega
          have hbal := hy_bal v
          rw [dd.flowSupply_of_ne hvr hvt, mul_zero] at hbal
          linarith
      have hex_arc : ∃ e ∈ dd.outArcs v, 0 < y e := by
        by_contra hnone
        have hzero : ∀ e ∈ dd.outArcs v, y e = 0 := fun e he ↦
          le_antisymm (not_lt.mp fun hlt ↦ hnone ⟨e, he, hlt⟩) (hy_nn e)
        rw [Finset.sum_eq_zero hzero] at hout_pos
        exact lt_irrefl _ hout_pos
      obtain ⟨e, he_out, he_pos⟩ := hex_arc
      have he_tail : dd.tail e = v := (dd.mem_outArcs_iff).mp he_out
      have he_lay : (dd.arcLayer e).1 = m := by
        have ht := congrArg Fin.val (dd.tail_layer e)
        rw [he_tail, hv_lay] at ht; simpa using ht.symm
      have he_head_lay : (dd.nodeLayer (dd.head e)).1 = m + 1 := by
        have hh := congrArg Fin.val (dd.head_layer e)
        rw [Fin.val_succ, he_lay] at hh; exact hh
      refine ⟨Fin.snoc u (dd.head e), Fin.snoc a e, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hu0
      · intro i
        refine Fin.lastCases ?_ (fun i₀ ↦ by simpa using hulay i₀) i
        simp only [Fin.snoc_last, Fin.val_last]
        exact he_head_lay
      · intro j
        refine Fin.lastCases ?_ (fun j₀ ↦ by simpa using halay j₀) j
        simp only [Fin.snoc_last, Fin.val_last]
        exact he_lay
      · intro j
        refine Fin.lastCases ?_ (fun j₀ ↦ by simpa using htail j₀) j
        simp only [Fin.snoc_last]
        rw [Fin.snoc_castSucc]
        exact he_tail
      · intro j
        refine Fin.lastCases (by simp) (fun j₀ ↦ ?_) j
        have hcs : j₀.castSucc.succ = j₀.succ.castSucc := by ext; simp
        simp only [Fin.snoc_castSucc]
        rw [hcs, Fin.snoc_castSucc]
        exact hhead j₀
      · intro j
        exact Fin.lastCases (by simpa using he_pos) (fun j₀ ↦ by simpa using hpos j₀) j
  obtain ⟨u, a, hu0, hulay, halay, htail, hhead, hpos⟩ := hwalk n le_rfl
  have hun : u (Fin.last n) = dd.terminal := by
    by_contra hne
    let w := u (Fin.last n)
    have hw_lay : (dd.nodeLayer w).1 = n := hulay (Fin.last n)
    have hwr : w ≠ dd.root := fun hEq ↦ by
      have h0 := congrArg (fun z ↦ (dd.nodeLayer z).1) hEq
      rw [hw_lay, dd.root_layer] at h0; exact hn.ne' h0
    have hout_empty : dd.outArcs w = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rw [dd.mem_outArcs_iff] at hb
      have hlay := congrArg Fin.val (dd.tail_layer b)
      have hblt := (dd.arcLayer b).isLt
      rw [hb, hw_lay, Fin.val_castSucc] at hlay; omega
    have hbal := hy_bal w
    rw [hout_empty, Finset.sum_empty, zero_sub, dd.flowSupply_of_ne hwr hne, mul_zero] at hbal
    have hin_zero : ∑ b ∈ dd.inArcs w, y b = 0 := by linarith
    let jlast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hj_succ : jlast.succ = Fin.last n := by
      ext; simp only [Fin.val_succ, Fin.val_last, jlast]; omega
    have ha_in : a jlast ∈ dd.inArcs w := by rw [dd.mem_inArcs_iff, hhead jlast, hj_succ]
    have hin_pos : 0 < ∑ b ∈ dd.inArcs w, y b :=
      lt_of_lt_of_le (hpos jlast) (Finset.single_le_sum (fun b _ ↦ hy_nn b) ha_in)
    linarith
  exact ⟨RTPath.ofNodeSeq hu0 hun (fun k ↦ Fin.ext (halay k)) htail hhead,
    fun k ↦ by simpa using hpos k⟩

/-- Path-flow decomposition for any nonnegative arc flow `y` satisfying scaled root-to-terminal
conservation `c * flowSupply` with `0 ≤ c`: `y` is a nonnegative linear combination of
`pathFlow p` over `p : RTPath dd hn` whose weights sum to `c`. -/
private lemma flow_decomposition {n : ℕ} {dd : DecisionDiagram n} (hn : 0 < n) :
    ∀ (m : ℕ) (y : dd.Arc → ℝ) (c : ℝ),
      0 ≤ c →
      (∀ a, 0 ≤ y a) →
      (∀ u, (∑ a ∈ dd.outArcs u, y a) - (∑ a ∈ dd.inArcs u, y a) = c * dd.flowSupply u) →
      (Finset.univ.filter fun a : dd.Arc ↦ 0 < y a).card ≤ m →
      ∃ w : RTPath dd hn → ℝ,
        (∀ p, 0 ≤ w p) ∧
        (∑ p : RTPath dd hn, w p = c) ∧
        (∀ a, y a = ∑ p : RTPath dd hn, w p * pathFlow p a) := by
  intro m
  induction m with
  | zero =>
    intro y c _ hy_nn hy_bal hcard
    have hempty : (Finset.univ.filter fun a : dd.Arc ↦ 0 < y a) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hy0 : ∀ a, y a = 0 := fun a ↦ by
      have hnot : a ∉ Finset.univ.filter fun b : dd.Arc ↦ 0 < y b := by simp [hempty]
      rw [Finset.mem_filter] at hnot
      exact le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨Finset.mem_univ a, hlt⟩) (hy_nn a)
    have hc0 : c = 0 := by
      have hlay := sum_arcLayerSet_eq_of_flowBalance_mul hy_bal ⟨0, hn⟩
      rw [Finset.sum_eq_zero fun a _ ↦ hy0 a] at hlay; exact hlay.symm
    exact ⟨0, fun _ ↦ le_rfl, by simp [hc0], fun a ↦ by simp [hy0 a]⟩
  | succ m ih =>
    intro y c hc hy_nn hy_bal hcard
    rcases hc.eq_or_lt with rfl | hc_pos
    · have hy0 : ∀ a, y a = 0 := fun a ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hy_nn b).mp
          (sum_arcLayerSet_eq_of_flowBalance_mul hy_bal (dd.arcLayer a)) a (by simp)
      exact ⟨0, fun _ ↦ le_rfl, by simp, fun a ↦ by simp [hy0 a]⟩
    · obtain ⟨p, hp_pos⟩ := exists_pos_rtPath_of_flowBalance_mul hn hc_pos hy_nn hy_bal
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let δ : ℝ := (Finset.univ : Finset (Fin n)).inf' hne_fin fun k ↦ y (p.arc k)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_fin).mpr fun k _ ↦ hp_pos k
      obtain ⟨k₀, _, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hne_fin fun k ↦ y (p.arc k)
      have hδ_eq : δ = y (p.arc k₀) := hk₀_eq
      have hδ_le_arc : ∀ k : Fin n, δ ≤ y (p.arc k) :=
        fun k ↦ Finset.inf'_le (fun j ↦ y (p.arc j)) (Finset.mem_univ k)
      have hδ_le_c : δ ≤ c := by
        have hlay := sum_arcLayerSet_eq_of_flowBalance_mul hy_bal k₀
        have hle : y (p.arc k₀) ≤ ∑ a ∈ dd.arcLayerSet k₀, y a :=
          Finset.single_le_sum (fun a _ ↦ hy_nn a) (by simp)
        linarith
      let y' : dd.Arc → ℝ := fun a ↦ y a - δ * pathFlow p a
      have hy'_nn : ∀ a, 0 ≤ y' a := fun a ↦ by
        dsimp [y', pathFlow]
        split_ifs with hpa
        · have hle := hδ_le_arc (dd.arcLayer a); rw [hpa] at hle; linarith
        · linarith [hy_nn a]
      have hy'_bal : ∀ u, (∑ a ∈ dd.outArcs u, y' a) - (∑ a ∈ dd.inArcs u, y' a) =
          (c - δ) * dd.flowSupply u := fun u ↦ by
        have hpath := dd.path_indicator_outArcs_sub_inArcs p u
        rw [← dd.flowSupply_def] at hpath
        have h1 := hy_bal u
        simp only [y', pathFlow_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
        calc
          (∑ a ∈ dd.outArcs u, y a -
              δ * ∑ a ∈ dd.outArcs u, if p.arc (dd.arcLayer a) = a then 1 else 0) -
            (∑ a ∈ dd.inArcs u, y a -
              δ * ∑ a ∈ dd.inArcs u, if p.arc (dd.arcLayer a) = a then 1 else 0)
              = ((∑ a ∈ dd.outArcs u, y a) - (∑ a ∈ dd.inArcs u, y a)) -
                  δ * ((∑ a ∈ dd.outArcs u, if p.arc (dd.arcLayer a) = a then 1 else 0) -
                    (∑ a ∈ dd.inArcs u, if p.arc (dd.arcLayer a) = a then 1 else 0)) := by
                  ring
          _ = c * dd.flowSupply u - δ * dd.flowSupply u := by rw [h1, hpath]
          _ = (c - δ) * dd.flowSupply u := by ring
      let S : Finset dd.Arc := Finset.univ.filter fun a ↦ 0 < y a
      let S' : Finset dd.Arc := Finset.univ.filter fun a ↦ 0 < y' a
      have hsub : S' ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p.arc k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ_eq ▸ hδ_pos⟩,
            by simp [S', y', pathFlow_arc, ← hδ_eq]⟩
        · intro a ha
          rw [Finset.mem_filter] at ha ⊢
          have hnonneg : 0 ≤ δ * pathFlow p a := mul_nonneg hδ_pos.le (pathFlow_nonneg p a)
          dsimp [y'] at ha
          exact ⟨Finset.mem_univ _, by linarith [ha.2]⟩
      have hcard' : S'.card ≤ m := by
        change S.card ≤ m + 1 at hcard
        have hlt : S'.card < S.card := Finset.card_lt_card hsub
        omega
      obtain ⟨w', hw'_nn, hw'_sum, hw'_eq⟩ :=
        ih y' (c - δ) (sub_nonneg.mpr hδ_le_c) hy'_nn hy'_bal hcard'
      let w : RTPath dd hn → ℝ := fun q ↦ w' q + if q = p then δ else 0
      refine ⟨w, fun q ↦ ?_, ?_, fun a ↦ ?_⟩
      · dsimp [w]; split_ifs <;> linarith [hw'_nn q]
      · simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith
      · simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [← hw'_eq a]; dsimp [y']; ring

/-- **Extended network-flow convex-hull theorem**: for any finite layered decision diagram `dd`
of dimension `n > 0`, the coordinate projection `dd.flowPolytopeProj` of the lifted unit-flow
polytope equals `convexHull ℝ (dd.solSet hn)`. -/
theorem prop_behle {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) :
    dd.flowPolytopeProj = convexHull ℝ (dd.solSet hn) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_flowPolytopeProj_iff] at hx
    obtain ⟨y, ⟨hy_bal, hy_nn⟩, hy_x⟩ := hx
    have hbal' :
        ∀ u, (∑ a ∈ dd.outArcs u, y a) - (∑ a ∈ dd.inArcs u, y a) = 1 * dd.flowSupply u :=
      fun u ↦ by rw [one_mul]; exact hy_bal u
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ :=
      flow_decomposition hn (Fintype.card dd.Arc) y 1 zero_le_one hy_nn hbal'
        (Finset.card_filter_le _ _)
    have hx_comb : x = ∑ p : RTPath dd hn, w p • p.point := by
      ext k
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, ← hy_x k]
      calc
        ∑ a ∈ dd.arcLayerSet k, dd.label a * y a
            = ∑ a ∈ dd.arcLayerSet k, ∑ p : RTPath dd hn, w p * (dd.label a * pathFlow p a) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [hw_eq a, Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p : RTPath dd hn, ∑ a ∈ dd.arcLayerSet k, w p * (dd.label a * pathFlow p a) :=
              Finset.sum_comm
        _ = ∑ p : RTPath dd hn, w p * p.point k := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.mul_sum]
              simp_rw [pathFlow_def]
              rw [dd.path_indicator_sum_arcLayerSet_label p k]
    rw [hx_comb]
    exact (convex_convexHull ℝ (dd.solSet hn)).sum_mem (fun p _ ↦ hw_nn p) hw_sum
      fun p _ ↦ subset_convexHull ℝ (dd.solSet hn) (dd.point_mem_solSet p)
  · exact convexHull_min
      (fun x hx ↦ by
        rcases (dd.mem_solSet_iff).mp hx with ⟨p, rfl⟩
        exact point_mem_flowPolytopeProj p)
      dd.convex_flowPolytopeProj

end Behle

/-! ### 2. Projection-cone separation linear program -/

namespace DecisionDiagram

/-- Feasible recession ray predicate for the projection-cone separation LP: dual node potentials
`θ : dd.Node → ℝ` and separating normal `γ : Fin n → ℝ` satisfy
`θ (tail a) - θ (head a) + label a * γ (arcLayer a) ≤ 0` on every arc `a` together with the
normalization `θ dd.root = 0`. -/
def IsProjConeRay {n : ℕ} (dd : DecisionDiagram n) (θ : dd.Node → ℝ) (γ : Fin n → ℝ) : Prop :=
  (∀ a : dd.Arc, θ (dd.tail a) - θ (dd.head a) + dd.label a * γ (dd.arcLayer a) ≤ 0) ∧
    θ dd.root = 0

lemma isProjConeRay_def {n : ℕ} (dd : DecisionDiagram n) (θ : dd.Node → ℝ) (γ : Fin n → ℝ) :
    dd.IsProjConeRay θ γ ↔
      (∀ a : dd.Arc, θ (dd.tail a) - θ (dd.head a) + dd.label a * γ (dd.arcLayer a) ≤ 0) ∧
        θ dd.root = 0 :=
  Iff.rfl

/-- The origin `(0, 0)` always lies in the projection cone. -/
@[simp]
lemma isProjConeRay_zero {n : ℕ} (dd : DecisionDiagram n) : dd.IsProjConeRay 0 0 :=
  ⟨fun _ ↦ by simp, rfl⟩

/-- The projection cone is closed under nonnegative scalar multiplication. -/
lemma isProjConeRay_smul {n : ℕ} {dd : DecisionDiagram n} {θ : dd.Node → ℝ} {γ : Fin n → ℝ}
    (h : dd.IsProjConeRay θ γ) {c : ℝ} (hc : 0 ≤ c) :
    dd.IsProjConeRay (c • θ) (c • γ) := by
  refine ⟨fun a ↦ ?_, by simp [h.2]⟩
  have hmul : c * (θ (dd.tail a) - θ (dd.head a) + dd.label a * γ (dd.arcLayer a)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc (h.1 a)
  calc
    (c • θ) (dd.tail a) - (c • θ) (dd.head a) + dd.label a * (c • γ) (dd.arcLayer a)
        = c * (θ (dd.tail a) - θ (dd.head a) + dd.label a * γ (dd.arcLayer a)) := by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
    _ ≤ 0 := hmul

end DecisionDiagram

export DecisionDiagram (IsProjConeRay isProjConeRay_def isProjConeRay_zero isProjConeRay_smul)

section SeparationLP

open scoped Matrix

/-- Objective value $\sum_{k=1}^n \bar{x}_k \gamma_k - \theta_t$ of the projection-cone
separation LP evaluated at point `xbar`, node potential `θ`, and normal vector `γ`. -/
def sepObj {n : ℕ} (xbar : Fin n → ℝ) (dd : DecisionDiagram n) (θ : dd.Node → ℝ)
    (γ : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, xbar k * γ k) - θ dd.terminal

lemma sepObj_def {n : ℕ} (xbar : Fin n → ℝ) (dd : DecisionDiagram n) (θ : dd.Node → ℝ)
    (γ : Fin n → ℝ) :
    sepObj xbar dd θ γ = (∑ k : Fin n, xbar k * γ k) - θ dd.terminal :=
  rfl

@[simp, grind =]
lemma sepObj_zero {n : ℕ} (xbar : Fin n → ℝ) (dd : DecisionDiagram n) :
    sepObj xbar dd 0 0 = 0 := by
  simp [sepObj]

lemma sepObj_smul {n : ℕ} (xbar : Fin n → ℝ) (dd : DecisionDiagram n) (θ : dd.Node → ℝ)
    (γ : Fin n → ℝ) (c : ℝ) :
    sepObj xbar dd (c • θ) (c • γ) = c * sepObj xbar dd θ γ := by
  simp only [sepObj, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ k : Fin n, xbar k * (c * γ k)) = c * ∑ k : Fin n, xbar k * γ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

/-- Every projection-cone ray `(θ, γ)` induces a valid linear inequality
`∑ k, p.point k * γ k ≤ θ dd.terminal` on all encoded path points `p.point`. -/
theorem sum_mul_le_terminal_of_isProjConeRay_path {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    {θ : dd.Node → ℝ} {γ : Fin n → ℝ} (hray : dd.IsProjConeRay θ γ) (p : RTPath dd hn) :
    (∑ k : Fin n, p.point k * γ k) ≤ θ dd.terminal := by
  have hsum :
      ∑ k : Fin n, (θ (dd.tail (p.arc k)) - θ (dd.head (p.arc k)) + p.point k * γ k) ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ by have h := hray.1 (p.arc k); rwa [p.arcLayer_eq k] at h
  rw [Finset.sum_add_distrib, p.sum_tail_sub_head θ, hray.2, zero_sub] at hsum
  linarith

/-- Every projection-cone ray `(θ, γ)` induces a valid linear inequality
`∑ k, x k * γ k ≤ θ dd.terminal` across all `x ∈ convexHull ℝ (dd.solSet hn)`. -/
theorem sum_mul_le_terminal_of_isProjConeRay {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    {θ : dd.Node → ℝ} {γ : Fin n → ℝ} (hray : dd.IsProjConeRay θ γ)
    {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (dd.solSet hn)) :
    (∑ k : Fin n, x k * γ k) ≤ θ dd.terminal := by
  let H : Set (Fin n → ℝ) := { z | (∑ k : Fin n, z k * γ k) ≤ θ dd.terminal }
  have hH_conv : Convex ℝ H := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
    calc
      ∑ k : Fin n, (a * y₁ k + b * y₂ k) * γ k
          = a * (∑ k : Fin n, y₁ k * γ k) + b * (∑ k : Fin n, y₂ k * γ k) := by
            simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (a + b) * θ dd.terminal := by nlinarith
      _ = θ dd.terminal := by rw [hab, one_mul]
  exact convexHull_min (fun z hz ↦ by
    rcases (dd.mem_solSet_iff).mp hz with ⟨p, rfl⟩
    exact sum_mul_le_terminal_of_isProjConeRay_path hray p) hH_conv hx

/-- Equivalently, `sepObj x dd θ γ ≤ 0` for every projection-cone ray `(θ, γ)` and every
`x ∈ convexHull ℝ (dd.solSet hn)`. -/
theorem sepObj_le_zero_of_isProjConeRay {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    {θ : dd.Node → ℝ} {γ : Fin n → ℝ} (hray : dd.IsProjConeRay θ γ)
    {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (dd.solSet hn)) :
    sepObj x dd θ γ ≤ 0 :=
  sub_nonpos.mpr (sum_mul_le_terminal_of_isProjConeRay hray hx)

/-- Dual separation ray construction via Fourier–Motzkin feasibility on the network-flow
characterization of `dd.flowPolytopeProj`. -/
private lemma exists_isProjConeRay_of_notMem_flowPolytopeProj {n : ℕ} (dd : DecisionDiagram n)
    (hn : 0 < n) {xbar : Fin n → ℝ} (hxbar : xbar ∉ dd.flowPolytopeProj) :
    ∃ (θ : dd.Node → ℝ) (γ : Fin n → ℝ),
      dd.IsProjConeRay θ γ ∧ 0 < sepObj xbar dd θ γ := by
  let E := dd.Node ⊕ Fin n
  let Aeq : Matrix E dd.Arc ℝ := Matrix.of fun e a ↦
    match e with
    | Sum.inl u => (if dd.tail a = u then 1 else 0) - (if dd.head a = u then 1 else 0)
    | Sum.inr k => if dd.arcLayer a = k then dd.label a else 0
  let beq : E → ℝ := Sum.elim dd.flowSupply xbar
  let M := dd.Arc ⊕ E ⊕ E
  let D : Matrix M dd.Arc ℝ := Matrix.of fun i a ↦
    match i with
    | Sum.inl b => if b = a then -1 else 0
    | Sum.inr (Sum.inl e) => Aeq e a
    | Sum.inr (Sum.inr e) => -Aeq e a
  let d : M → ℝ := fun i ↦
    match i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl e) => beq e
    | Sum.inr (Sum.inr e) => -beq e
  have hAeq_node : ∀ (y : dd.Arc → ℝ) (u : dd.Node),
      (Aeq *ᵥ y) (Sum.inl u) = (∑ a ∈ dd.outArcs u, y a) - (∑ a ∈ dd.inArcs u, y a) := by
    intro y u
    simp only [Aeq, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [dd.outArcs_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    · rw [dd.inArcs_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  have hAeq_layer : ∀ (y : dd.Arc → ℝ) (k : Fin n),
      (Aeq *ᵥ y) (Sum.inr k) = ∑ a ∈ dd.arcLayerSet k, dd.label a * y a := by
    intro y k
    simp only [Aeq, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [dd.arcLayerSet_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  have hno_primal : ¬ ∃ y : dd.Arc → ℝ, D *ᵥ y ≤ d := by
    rintro ⟨y, hy⟩
    apply hxbar
    rw [mem_flowPolytopeProj_iff]
    refine ⟨y, ⟨fun u ↦ ?_, fun a ↦ ?_⟩, fun k ↦ ?_⟩
    · have h1 : (Aeq *ᵥ y) (Sum.inl u) ≤ dd.flowSupply u := by
        simpa [D, d, beq, Matrix.mulVec, dotProduct] using hy (Sum.inr (Sum.inl (Sum.inl u)))
      have h2 : -(Aeq *ᵥ y) (Sum.inl u) ≤ -dd.flowSupply u := by
        simpa [D, d, beq, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] using
          hy (Sum.inr (Sum.inr (Sum.inl u)))
      rw [dd.flowBalance_def, ← hAeq_node y u]
      exact le_antisymm h1 (neg_le_neg_iff.mp h2)
    · have hle : (D *ᵥ y) (Sum.inl a) ≤ d (Sum.inl a) := hy (Sum.inl a)
      have hsingle : (D *ᵥ y) (Sum.inl a) = -y a := by
        simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba.symm]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      rw [hsingle] at hle
      exact neg_nonpos.mp hle
    · have h1 : (Aeq *ᵥ y) (Sum.inr k) ≤ xbar k := by
        simpa [D, d, beq, Matrix.mulVec, dotProduct] using hy (Sum.inr (Sum.inl (Sum.inr k)))
      have h2 : -(Aeq *ᵥ y) (Sum.inr k) ≤ -xbar k := by
        simpa [D, d, beq, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] using
          hy (Sum.inr (Sum.inr (Sum.inr k)))
      rw [← hAeq_layer y k]
      exact le_antisymm h1 (neg_le_neg_iff.mp h2)
  have hdual := (D.exists_mulVec_le_iff_not_exists_dual d).not.mp hno_primal
  rw [not_not] at hdual
  obtain ⟨w, hw_nn, hDw, hwd⟩ := hdual
  let μ : E → ℝ := fun e ↦ w (Sum.inr (Sum.inl e)) - w (Sum.inr (Sum.inr e))
  let θ_raw : dd.Node → ℝ := fun u ↦ μ (Sum.inl u)
  let γ_raw : Fin n → ℝ := fun k ↦ μ (Sum.inr k)
  let θ : dd.Node → ℝ := fun u ↦ θ_raw dd.root - θ_raw u
  let γ : Fin n → ℝ := fun k ↦ -γ_raw k
  have harc_nonneg : ∀ a : dd.Arc,
      0 ≤ θ_raw (dd.tail a) - θ_raw (dd.head a) + dd.label a * γ_raw (dd.arcLayer a) := by
    intro a
    have h0 := congrFun hDw a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0
    have hsum :
        (∑ i : M, D i a * w i) = -w (Sum.inl a) + ∑ e : E, Aeq e a * μ e := by
      simp only [M, Fintype.sum_sum_type, D, Matrix.of_apply]
      have h1 : (∑ b : dd.Arc, (if b = a then (-1 : ℝ) else 0) * w (Sum.inl b)) =
          -w (Sum.inl a) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      have h2 :
          (∑ e : E, Aeq e a * w (Sum.inr (Sum.inl e))) +
              ∑ e : E, -Aeq e a * w (Sum.inr (Sum.inr e)) =
            ∑ e : E, Aeq e a * μ e := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by dsimp [μ]; ring
      rw [h1, h2]
    have hE :
        (∑ e : E, Aeq e a * μ e) =
          θ_raw (dd.tail a) - θ_raw (dd.head a) + dd.label a * γ_raw (dd.arcLayer a) := by
      simp only [E, Fintype.sum_sum_type, Aeq, Matrix.of_apply]
      have hnode :
          (∑ u : dd.Node,
              ((if dd.tail a = u then (1 : ℝ) else 0) -
                (if dd.head a = u then (1 : ℝ) else 0)) * θ_raw u) =
            θ_raw (dd.tail a) - θ_raw (dd.head a) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single (dd.tail a)]
          · simp
          · intro b _ hba; simp [hba.symm]
          · intro hb; exact False.elim (hb (Finset.mem_univ _))
        · rw [Finset.sum_eq_single (dd.head a)]
          · simp
          · intro b _ hba; simp [hba.symm]
          · intro hb; exact False.elim (hb (Finset.mem_univ _))
      have hlay :
          (∑ k : Fin n, (if dd.arcLayer a = k then dd.label a else 0) * γ_raw k) =
            dd.label a * γ_raw (dd.arcLayer a) := by
        rw [Finset.sum_eq_single (dd.arcLayer a)]
        · simp
        · intro k _ hka; simp [hka.symm]
        · intro hk; exact False.elim (hk (Finset.mem_univ _))
      rw [hnode, hlay]
    rw [hsum, hE] at h0
    have hwa : 0 ≤ w (Sum.inl a) := hw_nn (Sum.inl a)
    linarith
  have hwd_eq :
      w ⬝ᵥ d = (θ_raw dd.root - θ_raw dd.terminal) + ∑ k : Fin n, xbar k * γ_raw k := by
    simp only [dotProduct, M, Fintype.sum_sum_type, d, mul_zero, Finset.sum_const_zero, zero_add]
    have hsumE :
        (∑ e : E, w (Sum.inr (Sum.inl e)) * beq e) +
            ∑ e : E, w (Sum.inr (Sum.inr e)) * -beq e =
          ∑ e : E, μ e * beq e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by dsimp [μ]; ring
    rw [hsumE]
    simp only [E, Fintype.sum_sum_type, beq, Sum.elim_inl, Sum.elim_inr]
    rw [dd.sum_mul_flowSupply hn θ_raw]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [γ_raw]; ring
  refine ⟨θ, γ, ⟨fun a ↦ ?_, by simp [θ]⟩, ?_⟩
  · have hge := harc_nonneg a; dsimp [θ, γ]; linarith
  · simp only [sepObj, θ, γ, mul_neg, Finset.sum_neg_distrib]
    rw [hwd_eq] at hwd; linarith

/-- **Separation LP characterization** (equivalence form): for any finite layered decision diagram
`dd` of dimension `n > 0` and any point `xbar : Fin n → ℝ`,
`xbar ∈ convexHull ℝ (dd.solSet hn)` if and only if the projection-cone separation objective
satisfies `sepObj xbar dd θ γ ≤ 0` for every ray `(θ, γ)` (so the optimal separation objective
$\omega^*$ equals `0`). -/
theorem prop_separation_iff {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) (xbar : Fin n → ℝ) :
    xbar ∈ convexHull ℝ (dd.solSet hn) ↔
      ∀ θ γ, dd.IsProjConeRay θ γ → sepObj xbar dd θ γ ≤ 0 := by
  constructor
  · exact fun hx θ γ hray ↦ sepObj_le_zero_of_isProjConeRay hray hx
  · intro hle
    by_contra hnot
    rw [← prop_behle dd hn] at hnot
    obtain ⟨θ, γ, hray, hpos⟩ := exists_isProjConeRay_of_notMem_flowPolytopeProj dd hn hnot
    exact not_le.mpr hpos (hle θ γ hray)

/-- When `xbar ∈ convexHull ℝ (dd.solSet hn)`, the supremum of `sepObj xbar dd θ γ` over all
projection-cone rays equals `0` (attained at `(0, 0)`). -/
theorem sSup_sepObj_eq_zero_of_mem_convexHull {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n)
    {xbar : Fin n → ℝ} (hx : xbar ∈ convexHull ℝ (dd.solSet hn)) :
    sSup { v : ℝ | ∃ θ γ, dd.IsProjConeRay θ γ ∧ v = sepObj xbar dd θ γ } = 0 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, 0, dd.isProjConeRay_zero, (sepObj_zero xbar dd).symm⟩ ?_
    rintro v ⟨θ, γ, hray, rfl⟩
    exact sepObj_le_zero_of_isProjConeRay hray hx
  · refine le_csSup ?_ ⟨0, 0, dd.isProjConeRay_zero, (sepObj_zero xbar dd).symm⟩
    refine ⟨0, ?_⟩
    rintro v ⟨θ, γ, hray, rfl⟩
    exact sepObj_le_zero_of_isProjConeRay hray hx

/-- **Separating ray theorem** (separating-cut form): whenever `xbar ∉ convexHull ℝ (dd.solSet hn)`,
there exists a projection-cone ray `(θ, γ)` strictly separating `xbar` from
`convexHull ℝ (dd.solSet hn)` via the valid inequality `∑ k, x k * γ k ≤ θ dd.terminal` with
`0 < sepObj xbar dd θ γ`. -/
theorem prop_separation_ray {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) (xbar : Fin n → ℝ)
    (hxbar : xbar ∉ convexHull ℝ (dd.solSet hn)) :
    ∃ (θ : dd.Node → ℝ) (γ : Fin n → ℝ),
      dd.IsProjConeRay θ γ ∧
      0 < sepObj xbar dd θ γ ∧
      ∀ x ∈ convexHull ℝ (dd.solSet hn), (∑ k : Fin n, x k * γ k) ≤ θ dd.terminal := by
  have hxbar' : xbar ∉ dd.flowPolytopeProj := by rwa [prop_behle dd hn]
  obtain ⟨θ, γ, hray, hpos⟩ := exists_isProjConeRay_of_notMem_flowPolytopeProj dd hn hxbar'
  exact ⟨θ, γ, hray, hpos, fun x hx ↦ sum_mul_le_terminal_of_isProjConeRay hray hx⟩

/-- Whenever `xbar ∉ convexHull ℝ (dd.solSet hn)`, the projection-cone separation LP is unbounded
above along the separating recession ray. -/
theorem not_bddAbove_sepObj_of_notMem_convexHull {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n)
    {xbar : Fin n → ℝ} (hxbar : xbar ∉ convexHull ℝ (dd.solSet hn)) :
    ¬ BddAbove { v : ℝ | ∃ θ γ, dd.IsProjConeRay θ γ ∧ v = sepObj xbar dd θ γ } := by
  rintro ⟨M, hM⟩
  obtain ⟨θ, γ, hray, hpos, _⟩ := prop_separation_ray dd hn xbar hxbar
  let c : ℝ := (max 0 M + 1) / sepObj xbar dd θ γ
  have hc : 0 ≤ c := div_nonneg (add_nonneg (le_max_left 0 M) zero_le_one) hpos.le
  have hmem : sepObj xbar dd (c • θ) (c • γ) ∈
      { v : ℝ | ∃ θ' γ', dd.IsProjConeRay θ' γ' ∧ v = sepObj xbar dd θ' γ' } :=
    ⟨c • θ, c • γ, dd.isProjConeRay_smul hray hc, rfl⟩
  have hle := hM hmem
  rw [sepObj_smul, div_mul_cancel₀ _ hpos.ne'] at hle
  linarith [le_max_right (0 : ℝ) M]

end SeparationLP

/-! ### 3. Subgradient separation algorithm -/

section Subgradient

/-- Total arc weight $\sum_{k=1}^n l(p_k) \gamma_k$ of a root-to-terminal path `p` with arc
weights $w_a = l(a) \gamma_k$ for $a \in \mathcal{A}_k$. -/
def pathWeight {n : ℕ} (dd : DecisionDiagram n) {hn : 0 < n} (γ : Fin n → ℝ)
    (p : RTPath dd hn) : ℝ :=
  ∑ k : Fin n, dd.label (p.arc k) * γ k

lemma pathWeight_def {n : ℕ} (dd : DecisionDiagram n) {hn : 0 < n} (γ : Fin n → ℝ)
    (p : RTPath dd hn) :
    pathWeight dd γ p = ∑ k : Fin n, dd.label (p.arc k) * γ k :=
  rfl

/-- Expressing `pathWeight` in terms of the encoded path point `p.point`. -/
theorem pathWeight_eq_sum_point {n : ℕ} (dd : DecisionDiagram n) {hn : 0 < n} (γ : Fin n → ℝ)
    (p : RTPath dd hn) :
    pathWeight dd γ p = ∑ k : Fin n, p.point k * γ k :=
  rfl

/-- Predicate stating that `p` achieves the maximum path weight among all root-to-terminal paths
of `dd` under arc-weight direction `γ`. -/
def IsLongestRTPath {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) (γ : Fin n → ℝ)
    (p : RTPath dd hn) : Prop :=
  ∀ q : RTPath dd hn, pathWeight dd γ q ≤ pathWeight dd γ p

lemma isLongestRTPath_def {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n) (γ : Fin n → ℝ)
    (p : RTPath dd hn) :
    IsLongestRTPath dd hn γ p ↔ ∀ q : RTPath dd hn, pathWeight dd γ q ≤ pathWeight dd γ p :=
  Iff.rfl

/-- Every nonempty layered decision diagram admits a longest root-to-terminal path for any dual
weight vector `γ : Fin n → ℝ`. -/
theorem exists_isLongestRTPath {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n)
    (hsol : Nonempty (RTPath dd hn)) (γ : Fin n → ℝ) :
    ∃ p : RTPath dd hn, IsLongestRTPath dd hn γ p := by
  obtain ⟨p, _, hp⟩ :=
    Finset.exists_max_image Finset.univ (pathWeight dd γ) (Finset.univ_nonempty_iff.mpr hsol)
  exact ⟨p, fun q ↦ hp q (Finset.mem_univ q)⟩

/-- Chosen longest root-to-terminal path in `dd` for direction `γ`. -/
noncomputable def longestRTPath {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n)
    (hsol : Nonempty (RTPath dd hn)) (γ : Fin n → ℝ) : RTPath dd hn :=
  Classical.choose (exists_isLongestRTPath dd hn hsol γ)

theorem isLongestRTPath_longestRTPath {n : ℕ} (dd : DecisionDiagram n) (hn : 0 < n)
    (hsol : Nonempty (RTPath dd hn)) (γ : Fin n → ℝ) :
    IsLongestRTPath dd hn γ (longestRTPath dd hn hsol γ) :=
  Classical.choose_spec (exists_isLongestRTPath dd hn hsol γ)

/-- Concave dual separation objective
$g(\gamma) = \sum_{k=1}^n \gamma_k \bar{x}_k - \max_{q} \sum_{k=1}^n q_k \gamma_k$ evaluated
over all root-to-terminal paths $q$ of a nonempty decision diagram. -/
noncomputable def sepDualObj {n : ℕ} (dd : DecisionDiagram n) {hn : 0 < n}
    (hsol : Nonempty (RTPath dd hn)) (xbar : Fin n → ℝ) (γ : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, γ k * xbar k) -
    (Finset.univ : Finset (RTPath dd hn)).sup' (Finset.univ_nonempty_iff.mpr hsol)
      (fun q ↦ pathWeight dd γ q)

lemma sepDualObj_def {n : ℕ} (dd : DecisionDiagram n) {hn : 0 < n}
    (hsol : Nonempty (RTPath dd hn)) (xbar : Fin n → ℝ) (γ : Fin n → ℝ) :
    sepDualObj dd hsol xbar γ =
      (∑ k : Fin n, γ k * xbar k) -
        (Finset.univ : Finset (RTPath dd hn)).sup' (Finset.univ_nonempty_iff.mpr hsol)
          (fun q ↦ pathWeight dd γ q) :=
  rfl

/-- At a longest root-to-terminal path `p` for `γ`, `sepDualObj` simplifies to
`∑ k, γ k * (xbar k - p.point k)`. -/
theorem sepDualObj_eq_of_isLongestRTPath {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    {γ : Fin n → ℝ} {p : RTPath dd hn} (hp : IsLongestRTPath dd hn γ p)
    (xbar : Fin n → ℝ) :
    sepDualObj dd ⟨p⟩ xbar γ = ∑ k : Fin n, γ k * (xbar k - p.point k) := by
  have hsup :
      (Finset.univ : Finset (RTPath dd hn)).sup'
          (Finset.univ_nonempty_iff.mpr ⟨p⟩) (fun q ↦ pathWeight dd γ q) =
        pathWeight dd γ p :=
    le_antisymm (Finset.sup'_le _ _ fun q _ ↦ hp q)
      (Finset.le_sup' (fun q ↦ pathWeight dd γ q) (Finset.mem_univ p))
  rw [sepDualObj_def, hsup, pathWeight_eq_sum_point, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Supergradient inequality** for the concave separation objective `sepDualObj`: if `p` is a
longest root-to-terminal path for `γ`, then `xbar - p.point` is a supergradient of
`sepDualObj dd ⟨p⟩ xbar` at `γ`. -/
theorem subgradient_subgradient_ineq {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    {γ : Fin n → ℝ} {p : RTPath dd hn} (hp : IsLongestRTPath dd hn γ p)
    (xbar γ' : Fin n → ℝ) :
    sepDualObj dd ⟨p⟩ xbar γ' ≤
      sepDualObj dd ⟨p⟩ xbar γ + ∑ k : Fin n, (xbar k - p.point k) * (γ' k - γ k) := by
  rw [sepDualObj_eq_of_isLongestRTPath hp xbar, sepDualObj_def]
  have hle :
      pathWeight dd γ' p ≤
        (Finset.univ : Finset (RTPath dd hn)).sup'
          (Finset.univ_nonempty_iff.mpr ⟨p⟩) (fun q ↦ pathWeight dd γ' q) :=
    Finset.le_sup' (fun q ↦ pathWeight dd γ' q) (Finset.mem_univ p)
  have hdiff :
      (∑ k : Fin n, γ' k * xbar k) - pathWeight dd γ' p =
        (∑ k : Fin n, γ k * (xbar k - p.point k)) +
          ∑ k : Fin n, (xbar k - p.point k) * (γ' k - γ k) := by
    rw [pathWeight_eq_sum_point, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Euclidean projection onto the closed $\ell_2$ unit ball $\{\gamma \in \mathbb{R}^n \mid
\|\gamma\|_2 \le 1\}$. -/
noncomputable def unitBallProj {n : ℕ} (φ : Fin n → ℝ) : Fin n → ℝ :=
  let r := ‖WithLp.toLp 2 φ‖
  if r ≤ 1 then φ else r⁻¹ • φ

lemma unitBallProj_def {n : ℕ} (φ : Fin n → ℝ) :
    unitBallProj φ =
      let r := ‖WithLp.toLp 2 φ‖
      if r ≤ 1 then φ else r⁻¹ • φ :=
  rfl

/-- The Euclidean unit-ball projection `unitBallProj φ` always has $\ell_2$ norm at most `1`. -/
theorem unitBallProj_mem_unitBall {n : ℕ} (φ : Fin n → ℝ) :
    ‖WithLp.toLp 2 (unitBallProj φ)‖ ≤ 1 := by
  dsimp [unitBallProj]
  split_ifs with hr
  · exact hr
  · have hr_pos : 0 < ‖WithLp.toLp 2 φ‖ := lt_trans zero_lt_one (not_le.mp hr)
    have hsmul : WithLp.toLp 2 (‖WithLp.toLp 2 φ‖⁻¹ • φ) =
        ‖WithLp.toLp 2 φ‖⁻¹ • WithLp.toLp 2 φ := rfl
    rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      inv_mul_cancel₀ hr_pos.ne']

/-- Points already in the closed Euclidean unit ball are fixed by `unitBallProj`. -/
theorem unitBallProj_eq_self_of_norm_le {n : ℕ} {φ : Fin n → ℝ}
    (h : ‖WithLp.toLp 2 φ‖ ≤ 1) : unitBallProj φ = φ := by
  rw [unitBallProj_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)

/-- Metric projection optimality: `unitBallProj φ` minimizes the Euclidean distance to `φ` over all
vectors `v` in the closed $\ell_2$ unit ball. -/
theorem unitBallProj_nearest {n : ℕ} (φ v : Fin n → ℝ) (hv : ‖WithLp.toLp 2 v‖ ≤ 1) :
    ‖WithLp.toLp 2 (φ - unitBallProj φ)‖ ≤ ‖WithLp.toLp 2 (φ - v)‖ := by
  by_cases hr : ‖WithLp.toLp 2 φ‖ ≤ 1
  · rw [unitBallProj_eq_self_of_norm_le hr]
    have hzero : WithLp.toLp 2 (φ - φ) = 0 := by ext k; simp
    rw [hzero, norm_zero]
    exact norm_nonneg _
  · set r : ℝ := ‖WithLp.toLp 2 φ‖
    have hr_gt : 1 < r := not_le.mp hr
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt
    have hproj : unitBallProj φ = r⁻¹ • φ := by
      rw [unitBallProj_def]
      exact ite_eq_right_iff.mpr fun hle ↦ False.elim (hr hle)
    rw [hproj]
    have hdiff : WithLp.toLp 2 (φ - r⁻¹ • φ) = (1 - r⁻¹) • WithLp.toLp 2 φ := by
      ext k; simp [sub_mul]
    have hcoef_pos : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt)
    have hlhs : ‖WithLp.toLp 2 (φ - r⁻¹ • φ)‖ = r - 1 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hcoef_pos.le, sub_mul, one_mul,
        inv_mul_cancel₀ hr_pos.ne']
    have htri : r ≤ ‖WithLp.toLp 2 (φ - v)‖ + ‖WithLp.toLp 2 v‖ := by
      have hadd : WithLp.toLp 2 φ = WithLp.toLp 2 (φ - v) + WithLp.toLp 2 v := by
        ext k; simp
      calc
        r = ‖WithLp.toLp 2 (φ - v) + WithLp.toLp 2 v‖ := by rw [← hadd]
        _ ≤ ‖WithLp.toLp 2 (φ - v)‖ + ‖WithLp.toLp 2 v‖ := norm_add_le _ _
    linarith

/-- State maintained across iterations of the subgradient separation algorithm. -/
structure SubgradientState (n : ℕ) (dd : DecisionDiagram n) (hn : 0 < n) where
  /-- Current iteration index $\tau$. -/
  iter : ℕ
  /-- Current unit-ball dual multiplier $\gamma^{(\tau)} \in \mathbb{R}^n$. -/
  γ : Fin n → ℝ
  /-- Best dual multiplier $\gamma^{(\tau^*)}$ recorded so far. -/
  bestγ : Fin n → ℝ
  /-- Longest $r$-$t$ path $P^{(\tau^*)}$ corresponding to `bestγ`. -/
  bestPath : RTPath dd hn
  /-- Best separation gap $\Delta^*$ recorded so far. -/
  deltaStar : ℝ

/-- Loop invariant for `SubgradientState` relative to the target separation point `xbar`:
`bestPath` is a longest $r$-$t$ path under `bestγ`, `deltaStar ≥ 0`, and whenever `deltaStar > 0`,
it equals the cut violation `∑ k, bestγ k * (xbar k - bestPath.point k)`. -/
def SubgradientState.Inv {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (st : SubgradientState n dd hn) (xbar : Fin n → ℝ) : Prop :=
  IsLongestRTPath dd hn st.bestγ st.bestPath ∧
    0 ≤ st.deltaStar ∧
    (0 < st.deltaStar →
      ∑ k : Fin n, st.bestγ k * (xbar k - st.bestPath.point k) = st.deltaStar)

lemma SubgradientState.inv_def {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (st : SubgradientState n dd hn) (xbar : Fin n → ℝ) :
    st.Inv xbar ↔
      IsLongestRTPath dd hn st.bestγ st.bestPath ∧
        0 ≤ st.deltaStar ∧
        (0 < st.deltaStar →
          ∑ k : Fin n, st.bestγ k * (xbar k - st.bestPath.point k) = st.deltaStar) :=
  Iff.rfl

/-- Initial state of the subgradient separation algorithm at $\tau = 0$ with $\Delta^* = 0$. -/
noncomputable def subgradientInit {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (γ₀ : Fin n → ℝ) (hsol : Nonempty (RTPath dd hn)) : SubgradientState n dd hn where
  iter := 0
  γ := γ₀
  bestγ := γ₀
  bestPath := longestRTPath dd hn hsol γ₀
  deltaStar := 0

lemma subgradientInit_inv {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar γ₀ : Fin n → ℝ) (hsol : Nonempty (RTPath dd hn)) :
    (subgradientInit γ₀ hsol).Inv xbar :=
  ⟨isLongestRTPath_longestRTPath dd hn hsol γ₀, le_rfl, fun h ↦ False.elim (lt_irrefl 0 h)⟩

/-- One iteration of the subgradient separation algorithm: solve the longest $r$-$t$ path subproblem
for `st.γ`, update `(bestγ, bestPath, deltaStar)` if the cut violation strictly improves over
`max 0 st.deltaStar`, take a supergradient step of size `ρ`, and project onto the $\ell_2$ unit
ball. -/
noncomputable def subgradientStep {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar : Fin n → ℝ) (ρ : ℝ) (st : SubgradientState n dd hn) : SubgradientState n dd hn :=
  let p := longestRTPath dd hn ⟨st.bestPath⟩ st.γ
  let gap := ∑ k : Fin n, st.γ k * (xbar k - p.point k)
  let γNext := unitBallProj fun k : Fin n ↦ st.γ k + ρ * (xbar k - p.point k)
  { iter := st.iter + 1
    γ := γNext
    bestγ := if max 0 st.deltaStar < gap then st.γ else st.bestγ
    bestPath := if max 0 st.deltaStar < gap then p else st.bestPath
    deltaStar := if max 0 st.deltaStar < gap then gap else st.deltaStar }

lemma subgradientStep_iter {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar : Fin n → ℝ) (ρ : ℝ) (st : SubgradientState n dd hn) :
    (subgradientStep xbar ρ st).iter = st.iter + 1 :=
  rfl

lemma subgradientStep_eq_of_lt {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    {xbar : Fin n → ℝ} (ρ : ℝ) {st : SubgradientState n dd hn}
    (hlt : max 0 st.deltaStar <
      ∑ k : Fin n, st.γ k * (xbar k - (longestRTPath dd hn ⟨st.bestPath⟩ st.γ).point k)) :
    let p := longestRTPath dd hn ⟨st.bestPath⟩ st.γ
    subgradientStep xbar ρ st =
      { iter := st.iter + 1
        γ := unitBallProj fun k : Fin n ↦ st.γ k + ρ * (xbar k - p.point k)
        bestγ := st.γ
        bestPath := p
        deltaStar := ∑ k : Fin n, st.γ k * (xbar k - p.point k) } := by
  dsimp only [subgradientStep]
  split_ifs with hgt
  · rfl
  · exact False.elim (hgt hlt)

/-- `subgradientStep` preserves `SubgradientState.Inv`. -/
theorem subgradientStep_inv {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    {xbar : Fin n → ℝ} {ρ : ℝ} {st : SubgradientState n dd hn} (hst : st.Inv xbar) :
    (subgradientStep xbar ρ st).Inv xbar := by
  rw [SubgradientState.inv_def]
  dsimp only [subgradientStep]
  by_cases hgt :
      max 0 st.deltaStar <
        ∑ k : Fin n, st.γ k * (xbar k - (longestRTPath dd hn ⟨st.bestPath⟩ st.γ).point k)
  · simp only [hgt, ↓reduceIte]
    exact ⟨isLongestRTPath_longestRTPath dd hn ⟨st.bestPath⟩ st.γ,
      le_trans (le_max_left 0 st.deltaStar) hgt.le, fun _ ↦ by simp⟩
  · simp only [hgt, ↓reduceIte]
    exact hst

/-- After any `subgradientStep`, the next dual vector `γ` lies in the closed $\ell_2$ unit ball. -/
theorem subgradientStep_norm_le {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar : Fin n → ℝ) (ρ : ℝ) (st : SubgradientState n dd hn) :
    ‖WithLp.toLp 2 (subgradientStep xbar ρ st).γ‖ ≤ 1 :=
  unitBallProj_mem_unitBall _

/-- Running `steps` iterations of the subgradient separation algorithm from initial multiplier `γ₀`
with step-size schedule `ρ : ℕ → ℝ`. -/
noncomputable def subgradientRun {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar : Fin n → ℝ) (ρ : ℕ → ℝ) (γ₀ : Fin n → ℝ) (steps : ℕ)
    (hsol : Nonempty (RTPath dd hn)) : SubgradientState n dd hn :=
  Nat.rec (subgradientInit γ₀ hsol) (fun k st ↦ subgradientStep xbar (ρ k) st) steps

@[simp, grind =]
lemma subgradientRun_zero {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar : Fin n → ℝ) (ρ : ℕ → ℝ) (γ₀ : Fin n → ℝ) (hsol : Nonempty (RTPath dd hn)) :
    subgradientRun xbar ρ γ₀ 0 hsol = subgradientInit γ₀ hsol :=
  rfl

lemma subgradientRun_succ {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar : Fin n → ℝ) (ρ : ℕ → ℝ) (γ₀ : Fin n → ℝ) (steps : ℕ)
    (hsol : Nonempty (RTPath dd hn)) :
    subgradientRun xbar ρ γ₀ (steps + 1) hsol =
      subgradientStep xbar (ρ steps) (subgradientRun xbar ρ γ₀ steps hsol) :=
  rfl

/-- `subgradientRun` maintains `SubgradientState.Inv` across arbitrarily many steps. -/
theorem subgradientRun_inv {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar : Fin n → ℝ) (ρ : ℕ → ℝ) (γ₀ : Fin n → ℝ) (steps : ℕ)
    (hsol : Nonempty (RTPath dd hn)) :
    (subgradientRun xbar ρ γ₀ steps hsol).Inv xbar := by
  induction steps with
  | zero => exact subgradientInit_inv xbar γ₀ hsol
  | succ k ih => exact subgradientStep_inv ih

/-- The iteration counter of `subgradientRun` equals `steps`. -/
theorem subgradientRun_iter {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar : Fin n → ℝ) (ρ : ℕ → ℝ) (γ₀ : Fin n → ℝ) (steps : ℕ)
    (hsol : Nonempty (RTPath dd hn)) :
    (subgradientRun xbar ρ γ₀ steps hsol).iter = steps := by
  induction steps with
  | zero => rfl
  | succ k ih => rw [subgradientRun_succ, subgradientStep_iter, ih]

/-- **Valid separating cut guarantee** for the subgradient separation algorithm: whenever
`0 < st.deltaStar` at termination, the returned half-space inequality
`∑ k, st.bestγ k * (x k - st.bestPath.point k) ≤ 0` holds for every
`x ∈ convexHull ℝ (dd.solSet hn)` and is strictly violated at `xbar`. -/
theorem subgradientRun_valid_separating_cut {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar : Fin n → ℝ) (ρ : ℕ → ℝ) (γ₀ : Fin n → ℝ) (steps : ℕ)
    (hsol : Nonempty (RTPath dd hn))
    (hpos : 0 < (subgradientRun xbar ρ γ₀ steps hsol).deltaStar) :
    let st := subgradientRun xbar ρ γ₀ steps hsol
    (∀ x ∈ convexHull ℝ (dd.solSet hn),
      ∑ k : Fin n, st.bestγ k * (x k - st.bestPath.point k) ≤ 0) ∧
      0 < ∑ k : Fin n, st.bestγ k * (xbar k - st.bestPath.point k) := by
  dsimp only
  set st := subgradientRun xbar ρ γ₀ steps hsol
  have hinv := subgradientRun_inv xbar ρ γ₀ steps hsol
  refine ⟨?_, by rw [hinv.2.2 hpos]; exact hpos⟩
  intro x hx
  let H : Set (Fin n → ℝ) :=
    { z | ∑ k : Fin n, st.bestγ k * (z k - st.bestPath.point k) ≤ 0 }
  have hH_conv : Convex ℝ H := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
    have hcomb : ∀ k : Fin n,
        st.bestγ k * (a * y₁ k + b * y₂ k - st.bestPath.point k) =
          a * (st.bestγ k * (y₁ k - st.bestPath.point k)) +
            b * (st.bestγ k * (y₂ k - st.bestPath.point k)) := by
      intro k
      calc
        st.bestγ k * (a * y₁ k + b * y₂ k - st.bestPath.point k)
            = st.bestγ k * (a * y₁ k + b * y₂ k - (a + b) * st.bestPath.point k) := by
              rw [hab, one_mul]
        _ = a * (st.bestγ k * (y₁ k - st.bestPath.point k)) +
              b * (st.bestγ k * (y₂ k - st.bestPath.point k)) := by ring
    simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith
  have hsub : dd.solSet hn ⊆ H := by
    intro z hz
    rcases (dd.mem_solSet_iff).mp hz with ⟨q, rfl⟩
    have hlong : pathWeight dd st.bestγ q ≤ pathWeight dd st.bestγ st.bestPath := hinv.1 q
    simp only [H, Set.mem_ofPred_eq, pathWeight_eq_sum_point] at hlong ⊢
    have hdiff :
        (∑ k : Fin n, st.bestγ k * (q.point k - st.bestPath.point k)) =
          (∑ k : Fin n, q.point k * st.bestγ k) -
            (∑ k : Fin n, st.bestPath.point k * st.bestγ k) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff]; linarith
  exact convexHull_min hsub hH_conv hx

/-- Whenever `subgradientRun` produces `0 < deltaStar`, the point `xbar` is certified to lie
outside `convexHull ℝ (dd.solSet hn)`. -/
theorem subgradientRun_notMem_convexHull {n : ℕ} {dd : DecisionDiagram n} {hn : 0 < n}
    (xbar : Fin n → ℝ) (ρ : ℕ → ℝ) (γ₀ : Fin n → ℝ) (steps : ℕ)
    (hsol : Nonempty (RTPath dd hn))
    (hpos : 0 < (subgradientRun xbar ρ γ₀ steps hsol).deltaStar) :
    xbar ∉ convexHull ℝ (dd.solSet hn) := by
  intro hx
  have hcut := subgradientRun_valid_separating_cut xbar ρ γ₀ steps hsol hpos
  exact not_le.mpr hcut.2 (hcut.1 xbar hx)

end Subgradient

/-! ### 4. Concrete witness instantiation on `twoLayerExampleDD` -/

section ConcreteWitness

/-- Applying `prop_behle` to `twoLayerExampleDD` equates its projected network-flow polytope with
the pentagonal polytope $\{x \in [0, 2]^2 \mid x_0 + x_1 \le 3\}$. -/
theorem twoLayerExampleDD_flowPolytopeProj :
    twoLayerExampleDD.flowPolytopeProj =
      { x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ x 0 + x 1 ≤ 3 } := by
  rw [prop_behle twoLayerExampleDD Nat.zero_lt_two, convexHull_twoLayerExampleDD_solSet]

/-- The point `(2, 2)` lies outside `convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two)`. -/
theorem twoLayer_xbar_notMem_convexHull :
    (![2, 2] : Fin 2 → ℝ) ∉ convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two) := by
  rw [convexHull_twoLayerExampleDD_solSet]
  intro h
  have hsum := h.2.2.2.2
  simp at hsum
  linarith

/-- Explicit separating node potential `θ` on `twoLayerExampleDD` for the cut `x 0 + x 1 ≤ 3`. -/
def twoLayerSepθ : TwoLayerNode → ℝ
  | .r => 0
  | .v₀ => 1
  | .v₁ => 2
  | .t => 3

/-- Explicit separating normal vector `![1, 1]` on `twoLayerExampleDD` for `x 0 + x 1 ≤ 3`. -/
def twoLayerSepγ : Fin 2 → ℝ :=
  ![1, 1]

/-- `(twoLayerSepθ, twoLayerSepγ)` is a valid projection-cone ray on `twoLayerExampleDD`. -/
theorem twoLayerSep_isProjConeRay :
    twoLayerExampleDD.IsProjConeRay twoLayerSepθ twoLayerSepγ := by
  refine ⟨fun a ↦ ?_, rfl⟩
  cases a
  · change (0 : ℝ) - 1 + 0 * 1 ≤ 0; norm_num
  · change (0 : ℝ) - 1 + 1 * 1 ≤ 0; norm_num
  · change (0 : ℝ) - 2 + 1 * 1 ≤ 0; norm_num
  · change (0 : ℝ) - 2 + 2 * 1 ≤ 0; norm_num
  · change (1 : ℝ) - 3 + 0 * 1 ≤ 0; norm_num
  · change (1 : ℝ) - 3 + 1 * 1 ≤ 0; norm_num
  · change (1 : ℝ) - 3 + 1 * 1 ≤ 0; norm_num
  · change (1 : ℝ) - 3 + 2 * 1 ≤ 0; norm_num
  · change (2 : ℝ) - 3 + 0 * 1 ≤ 0; norm_num
  · change (2 : ℝ) - 3 + 1 * 1 ≤ 0; norm_num

/-- Explicit separation of `(2, 2)` from `convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two)`
via the projection-cone ray `(twoLayerSepθ, twoLayerSepγ)`, yielding `x 0 + x 1 ≤ 3`. -/
theorem twoLayer_explicit_separation :
    twoLayerExampleDD.IsProjConeRay twoLayerSepθ twoLayerSepγ ∧
      sepObj (![2, 2] : Fin 2 → ℝ) twoLayerExampleDD twoLayerSepθ twoLayerSepγ = 1 ∧
      (∀ x ∈ convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two), x 0 + x 1 ≤ 3) ∧
      ∃ (θ : TwoLayerNode → ℝ) (γ : Fin 2 → ℝ),
        twoLayerExampleDD.IsProjConeRay θ γ ∧
          0 < sepObj (![2, 2] : Fin 2 → ℝ) twoLayerExampleDD θ γ ∧
          ∀ x ∈ convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two),
            (∑ k : Fin 2, x k * γ k) ≤ θ twoLayerExampleDD.terminal := by
  have hγ0 : twoLayerSepγ 0 = 1 := rfl
  have hγ1 : twoLayerSepγ 1 = 1 := rfl
  refine ⟨twoLayerSep_isProjConeRay, ?_, ?_, ?_⟩
  · have hx0 : (![2, 2] : Fin 2 → ℝ) 0 = 2 := rfl
    have hx1 : (![2, 2] : Fin 2 → ℝ) 1 = 2 := rfl
    change (∑ k : Fin 2, (![2, 2] : Fin 2 → ℝ) k * twoLayerSepγ k) - (3 : ℝ) = 1
    rw [Fin.sum_univ_two, hx0, hx1, hγ0, hγ1]
    norm_num
  · intro x hx
    have hle := sum_mul_le_terminal_of_isProjConeRay twoLayerSep_isProjConeRay hx
    change (∑ k : Fin 2, x k * twoLayerSepγ k) ≤ (3 : ℝ) at hle
    rw [Fin.sum_univ_two, hγ0, hγ1] at hle
    linarith
  · exact prop_separation_ray twoLayerExampleDD Nat.zero_lt_two (![2, 2] : Fin 2 → ℝ)
      twoLayer_xbar_notMem_convexHull

/-- Canonical witness path `(0, 0)` in `twoLayerExampleDD` showing `Nonempty (RTPath ...)`. -/
def twoLayerZeroPath : RTPath twoLayerExampleDD Nat.zero_lt_two where
  arc := ![TwoLayerArc.a₀L, TwoLayerArc.b₀₀L]
  arcLayer_eq k := by fin_cases k <;> rfl
  tail_zero := rfl
  head_eq_tail k := by fin_cases k; rfl
  head_last := rfl

/-- Witness path `(1, 2)` in `twoLayerExampleDD` attaining the maximum of `x 0 + x 1`. -/
def twoLayerMaxPath : RTPath twoLayerExampleDD Nat.zero_lt_two where
  arc := ![TwoLayerArc.a₀U, TwoLayerArc.b₀₁U]
  arcLayer_eq k := by fin_cases k <;> rfl
  tail_zero := rfl
  head_eq_tail k := by fin_cases k; rfl
  head_last := rfl

/-- Instantiation of `subgradientRun_valid_separating_cut` on `twoLayerExampleDD` at
`xbar = ![2, 2]` with unit-ball initial multiplier `γ₀ = ![1 / 2, 1 / 2]` and `1` step: the
algorithm detects `deltaStar = 1 / 2 > 0` and outputs the valid separating hyperplane
`x 0 + x 1 ≤ 3`. -/
theorem twoLayer_subgradient_separation :
    let γ₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let xbar : Fin 2 → ℝ := ![2, 2]
    let st := subgradientRun xbar (fun _ ↦ 1) γ₀ 1 ⟨twoLayerZeroPath⟩
    ‖WithLp.toLp 2 γ₀‖ ≤ 1 ∧
      st.deltaStar = 1 / 2 ∧
      (∀ x ∈ convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two),
        ∑ k : Fin 2, st.bestγ k * (x k - st.bestPath.point k) ≤ 0) ∧
      (∀ x ∈ convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two), x 0 + x 1 ≤ 3) ∧
      0 < ∑ k : Fin 2, st.bestγ k * (xbar k - st.bestPath.point k) := by
  dsimp only
  let γ₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let xbar : Fin 2 → ℝ := ![2, 2]
  let hsol : Nonempty (RTPath twoLayerExampleDD Nat.zero_lt_two) := ⟨twoLayerZeroPath⟩
  let st0 := subgradientInit γ₀ hsol
  let p := longestRTPath twoLayerExampleDD Nat.zero_lt_two ⟨st0.bestPath⟩ γ₀
  have hnorm_sq : ‖WithLp.toLp 2 γ₀‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [γ₀, Fin.sum_univ_two]
    norm_num
  have hnorm_le : ‖WithLp.toLp 2 γ₀‖ ≤ 1 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 γ₀), hnorm_sq]
  have hp_long : IsLongestRTPath twoLayerExampleDD Nat.zero_lt_two γ₀ p :=
    isLongestRTPath_longestRTPath twoLayerExampleDD Nat.zero_lt_two ⟨st0.bestPath⟩ γ₀
  have hp_mem : p.point ∈ convexHull ℝ (twoLayerExampleDD.solSet Nat.zero_lt_two) :=
    subset_convexHull ℝ _ (twoLayerExampleDD.point_mem_solSet p)
  have hp_le3 : p.point 0 + p.point 1 ≤ 3 := by
    rw [convexHull_twoLayerExampleDD_solSet] at hp_mem
    exact hp_mem.2.2.2.2
  have hγ0 : γ₀ 0 = 1 / 2 := rfl
  have hγ1 : γ₀ 1 = 1 / 2 := rfl
  have hx0 : xbar 0 = 2 := rfl
  have hx1 : xbar 1 = 2 := rfl
  have hp_ge3 : 3 ≤ p.point 0 + p.point 1 := by
    have hq := hp_long twoLayerMaxPath
    have hq_val : pathWeight twoLayerExampleDD γ₀ twoLayerMaxPath = 3 / 2 := by
      rw [pathWeight_def, Fin.sum_univ_two]
      change (1 : ℝ) * (1 / 2) + 2 * (1 / 2) = 3 / 2
      norm_num
    rw [hq_val, pathWeight_eq_sum_point, Fin.sum_univ_two, hγ0, hγ1] at hq
    linarith
  have hp_sum : p.point 0 + p.point 1 = 3 := le_antisymm hp_le3 hp_ge3
  have hgap : (∑ k : Fin 2, γ₀ k * (xbar k - p.point k)) = 1 / 2 := by
    rw [Fin.sum_univ_two, hγ0, hγ1, hx0, hx1]
    linarith
  have hcmp : max 0 st0.deltaStar < ∑ k : Fin 2, st0.γ k * (xbar k - p.point k) := by
    change max (0 : ℝ) 0 < ∑ k : Fin 2, γ₀ k * (xbar k - p.point k)
    rw [hgap]; norm_num
  have hstep := subgradientStep_eq_of_lt 1 hcmp
  have hst_delta : (subgradientRun xbar (fun _ ↦ 1) γ₀ 1 hsol).deltaStar = 1 / 2 := by
    rw [subgradientRun_succ, subgradientRun_zero]
    change (subgradientStep xbar 1 st0).deltaStar = 1 / 2
    rw [hstep]
    exact hgap
  have hst_bestγ : (subgradientRun xbar (fun _ ↦ 1) γ₀ 1 hsol).bestγ = γ₀ := by
    rw [subgradientRun_succ, subgradientRun_zero]
    change (subgradientStep xbar 1 st0).bestγ = γ₀
    rw [hstep]; rfl
  have hst_bestPath : (subgradientRun xbar (fun _ ↦ 1) γ₀ 1 hsol).bestPath = p := by
    rw [subgradientRun_succ, subgradientRun_zero]
    change (subgradientStep xbar 1 st0).bestPath = p
    rw [hstep]; rfl
  have hdelta_pos : 0 < (subgradientRun xbar (fun _ ↦ 1) γ₀ 1 hsol).deltaStar := by
    rw [hst_delta]; norm_num
  have hcut := subgradientRun_valid_separating_cut xbar (fun _ ↦ 1) γ₀ 1 hsol hdelta_pos
  refine ⟨hnorm_le, hst_delta, hcut.1, ?_, hcut.2⟩
  intro x hx
  have hcutx := hcut.1 x hx
  rw [hst_bestγ, hst_bestPath] at hcutx
  rw [Fin.sum_univ_two, hγ0, hγ1] at hcutx
  linarith

end ConcreteWitness

end Papers.arxiv_2505_03899
