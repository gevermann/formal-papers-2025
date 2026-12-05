module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "A Study of Kirk's
   Asymptotic Contractions via Leader Contractions", arXiv:2507.05276,
   https://arxiv.org/abs/2507.05276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2507_05276.LeaderContractions

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-!
# Right-Upper Semicontinuity Counterexamples for Uniform Convergence and Ball Invariance

This module constructs under standard Lean axioms two explicit complete bounded metric spaces and
continuous self-mappings with right-continuous (hence right-upper semicontinuous) control functions
from the formalization of Hassan Khandani, *A Study of Kirk's Asymptotic Contractions via Leader
Contractions* (`arXiv:2507.05276`), demonstrating that weakening upper semicontinuity of the
control function $\varphi$ to right-upper semicontinuity invalidates uniform orbit retraction,
uniform convergence of Picard iterates on bounded sets, and asymptotic ball invariance:

1. **Boyd–Wong counterexample to uniform retraction and uniform convergence (`GadgetSpace`,
   `gadgetShiftMap`, `rightUSCPhi`)**: a nonempty complete bounded metric space whose open unit
   ball centered at the unique contractive fixed point `GadgetSpace.base` equals the entire space,
   together with a continuous shift `gadgetShiftMap` having a closed graph and a right-continuous
   control function `rightUSCPhi` satisfying $\varphi(0) = 0$, $0 < \varphi(t) < t$ for all
   $t > 0$, and $d(T^{[n]} p, T^{[n]} q) \le \varphi(d(p, q))$ for all $n \ge 1$ (in particular,
   `IsBoydWongContraction rightUSCPhi gadgetShiftMap` and `IsLeaderContraction dist
   gadgetShiftMap`), yet failing both uniform finite-step entry into $B(\mathrm{base}, 1/2)$ and
   uniform convergence $T^{[n]} x \to \mathrm{base}$ on $B(\mathrm{base}, 1)$.
2. **Asymptotic counterexample to ball invariance and Leader contraction under right-USC control
   (`InvariantGadgetSpace`, `invariantGadgetShiftMap`, `invariantRightUSCPhi`,
   `invariantRightUSCPhiSeq`)**: a nonempty complete bounded metric space, a continuous shift with
   a unique contractive fixed point `InvariantGadgetSpace.base`, a right-continuous limit control
   `invariantRightUSCPhi` with $\varphi(0) = 0$ and $0 < \varphi(t) < t$ for $t > 0$, and a
   sequence `invariantRightUSCPhiSeq` converging uniformly to `invariantRightUSCPhi` on $\mathbb{R}$
   such that $d(T^{[n]} p, T^{[n]} q) \le \varphi_n(d(p, q))$ for all $n \in \mathbb{N}$, yet
   failing $T^{[n]}(B(\mathrm{base}, 1)) \subseteq B(\mathrm{base}, 1)$ for arbitrarily large $n$
   and failing `IsLeaderContraction`.

## Main declarations

- **Finite-chain gadget carrier and shift dynamics**:
  `Papers.arxiv_2507_05276.GadgetSpace`,
  `Papers.arxiv_2507_05276.gadgetShiftMap`,
  `Papers.arxiv_2507_05276.gadgetWeight`,
  `Papers.arxiv_2507_05276.gadgetDist`,
  `Papers.arxiv_2507_05276.instMetricSpaceGadgetSpace`,
  `Papers.arxiv_2507_05276.instCompleteSpaceGadgetSpace`,
  `Papers.arxiv_2507_05276.instBoundedSpaceGadgetSpace`,
  `Papers.arxiv_2507_05276.continuous_gadgetShiftMap`,
  `Papers.arxiv_2507_05276.hasClosedGraph_gadgetShiftMap`,
  `Papers.arxiv_2507_05276.hasCompleteGraph_gadgetShiftMap`,
  `Papers.arxiv_2507_05276.isContractiveFixedPt_gadgetShiftMap_base`.
- **Right-continuous Boyd–Wong control and failure of uniform convergence**:
  `Papers.arxiv_2507_05276.rightUSCPhi`,
  `Papers.arxiv_2507_05276.rightUSCPhiSeq`,
  `Papers.arxiv_2507_05276.continuousWithinAt_rightUSCPhi_Ici`,
  `Papers.arxiv_2507_05276.isRightUSCOn_rightUSCPhi`,
  `Papers.arxiv_2507_05276.not_upperSemicontinuousOn_rightUSCPhi_Ioi`,
  `Papers.arxiv_2507_05276.isBoydWongContraction_gadgetShiftMap`,
  `Papers.arxiv_2507_05276.dist_iterate_gadgetShiftMap_le_rightUSCPhi`,
  `Papers.arxiv_2507_05276.not_exists_retract_bound_gadgetShiftMap`,
  `Papers.arxiv_2507_05276.not_tendstoUniformlyOn_ball_gadgetShiftMap`,
  `Papers.arxiv_2507_05276.not_tendstoUniformly_gadgetShiftMap`.
- **Failure of eventual ball invariance and Leader property under right-USC asymptotic control**:
  `Papers.arxiv_2507_05276.InvariantGadgetSpace`,
  `Papers.arxiv_2507_05276.invariantGadgetShiftMap`,
  `Papers.arxiv_2507_05276.hasClosedGraph_invariantGadgetShiftMap`,
  `Papers.arxiv_2507_05276.hasCompleteGraph_invariantGadgetShiftMap`,
  `Papers.arxiv_2507_05276.invariantRightUSCPhi`,
  `Papers.arxiv_2507_05276.invariantRightUSCPhiSeq`,
  `Papers.arxiv_2507_05276.tendstoUniformly_invariantRightUSCPhiSeq`,
  `Papers.arxiv_2507_05276.dist_iterate_invariantGadgetShiftMap_le`,
  `Papers.arxiv_2507_05276.not_exists_eventually_mapsTo_ball_invariantGadgetShiftMap`,
  `Papers.arxiv_2507_05276.not_isLeaderContraction_invariantGadgetShiftMap`.

## Source correspondence

- `manuscript.tex` (`arXiv:2507.05276`):
  - `\label{kirk_leader}` (lines 247–262) and `\label{sub_converge}` (lines 299–305):
    `InvariantGadgetSpace` and `not_isLeaderContraction_invariantGadgetShiftMap`.
  - `\label{invariant}` (lines 308–314):
    `not_exists_eventually_mapsTo_ball_invariantGadgetShiftMap`.
  - `\label{uniform_convergence}` (lines 468–474), unnumbered Reich–Zaslavski corollary (lines
    478–484), and unnumbered main theorem (lines 488–504):
    `isBoydWongContraction_gadgetShiftMap`, `not_exists_retract_bound_gadgetShiftMap`, and
    `not_tendstoUniformlyOn_ball_gadgetShiftMap`.

## Formalization Notes

- In `\label{uniform_convergence}` (`manuscript.tex:468–474`), the unnumbered Reich–Zaslavski
  corollary (`manuscript.tex:478–484`), and the uniform-convergence conclusion of the main theorem
  (`manuscript.tex:488–504`, line 522), the proof relies on `\label{lem:rusc}` to replace upper
  semicontinuity of $\varphi$ with right-upper semicontinuity. On the nonempty complete bounded
  metric space `GadgetSpace`, `gadgetShiftMap` is a continuous Boyd–Wong contraction with respect
  to the right-continuous control `rightUSCPhi` (hence satisfies every hypothesis of those results
  with constant sequence $\varphi_n = \varphi$), yet neither uniform finite-step entry into
  $B(\mathrm{base}, 1/2)$ (`not_exists_retract_bound_gadgetShiftMap`) nor uniform convergence on
  $B(\mathrm{base}, 1)$ (`not_tendstoUniformlyOn_ball_gadgetShiftMap`) holds.
- In `\label{invariant}` (`manuscript.tex:308–314`), line 335 passes from
  $\Delta(x_{n_k}, z) \to t \in [0, \varepsilon]$ and uniform convergence $\varphi_n \to \varphi$
  to $\varphi_{n_k}(\Delta(x_{n_k}, z)) \to \varphi(t)$, which does not follow when
  $\Delta(x_{n_k}, z) \uparrow \varepsilon$ and $\varphi$ is only right-upper semicontinuous. On
  the complete bounded metric space `InvariantGadgetSpace`, all hypotheses of `\label{kirk_leader}`
  and `\label{invariant}` hold with $z = \mathrm{base}$ and $\varepsilon = 1$, yet for every $m$
  there exists $x \in B(\mathrm{base}, 1)$ with $T^{[m+1]} x \notin B(\mathrm{base}, 1)$
  (`not_exists_eventually_mapsTo_ball_invariantGadgetShiftMap`), and $T$ is also not a Leader
  contraction (`not_isLeaderContraction_invariantGadgetShiftMap`). Full upper semicontinuity of
  $\varphi$ on $(0, \infty)$ restores `\label{invariant}`, and
  `\label{thm:uniformly}`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_05276

/-! ### Private Metric, Completeness, and Right-Continuity Helpers -/

section AuxHelpers

private lemma star_dist_comm {α : Type*} [DecidableEq α] (w : α → ℝ) (x y : α) :
    (if x = y then 0 else w x + w y) = if y = x then 0 else w y + w x := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx, add_comm]

private lemma star_dist_nonneg {α : Type*} [DecidableEq α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (x y : α) : 0 ≤ (if x = y then 0 else w x + w y) := by
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hw x) (hw y)

private lemma star_dist_triangle {α : Type*} [DecidableEq α] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (x y z : α) :
    (if x = z then 0 else w x + w z) ≤
      (if x = y then 0 else w x + w y) + (if y = z then 0 else w y + w z) := by
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte]
    exact add_nonneg (star_dist_nonneg hw x y) (star_dist_nonneg hw y x)
  · simp only [hxz, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy
      simp [hxz]
    · by_cases hyz : y = z
      · subst hyz
        simp [hxz]
      · simp only [hxy, hyz, ↓reduceIte]
        linarith [hw y]

private lemma star_dist_isOpen_iff {α : Type*} [DecidableEq α] [TopologicalSpace α]
    [DiscreteTopology α] {w : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_sep : ∀ x y, x ≠ y → c ≤ w x + w y) (s : Set α) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, (if x = y then 0 else w x + w y) < ε → y ∈ s := by
  refine ⟨fun _ x hx ↦ ⟨c, hc, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
  have hyx : y = x := by
    by_contra hne
    have hxy : x ≠ y := Ne.symm hne
    simp only [hxy, ↓reduceIte] at hy
    linarith [hw_sep x y hxy]
  exact hyx ▸ hx

private lemma star_dist_eq_zero {α : Type*} [DecidableEq α] {w : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hw_sep : ∀ x y, x ≠ y → c ≤ w x + w y) (x y : α)
    (h0 : (if x = y then 0 else w x + w y) = 0) : x = y := by
  by_contra hxy
  simp only [hxy, ↓reduceIte] at h0
  linarith [hw_sep x y hxy]

private theorem completeSpace_of_uniform_sep {α : Type*} [MetricSpace α] {c : ℝ} (hc : 0 < c)
    (hsep : ∀ x y : α, x ≠ y → c ≤ dist x y) : CompleteSpace α := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu c hc
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge (hsep (u n) (u N) hne) (hN n hn N le_rfl)

private lemma continuousWithinAt_Ici_of_Ico {f g : ℝ → ℝ} {t a b : ℝ} (ha : a ≤ t) (hb : t < b)
    (hg : Continuous g) (heq : ∀ s, a ≤ s → s < b → f s = g s) :
    ContinuousWithinAt f (Set.Ici t) t := by
  refine hg.continuousWithinAt.congr_of_eventuallyEq ?_ (heq t ha hb)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with
    s hts hsb
  exact heq s (ha.trans hts) hsb

private lemma inv_sixteen_succ_le_quarter {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m + 1) :
    1 / (16 * ((m : ℝ) + 1)) ≤ (1 / (4 * (n : ℝ))) / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_div, show (4 * (n : ℝ)) * 4 = 16 * (n : ℝ) by ring]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hcast : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hnm
  linarith

end AuxHelpers

/-! ### Finite-Chain Gadget Carrier and Shift Dynamics -/

/-- Disjoint union of a base point `base` and finite chains of nodes `node m j`
($m \in \mathbb{N}$, $0 \le j \le m + 1$) of unbounded length $m + 2$. -/
inductive GadgetSpace : Type
  | base
  | node (m : ℕ) (j : Fin (m + 2))
  deriving DecidableEq

instance instInhabitedGadgetSpace : Inhabited GadgetSpace := ⟨.base⟩

instance instNontrivialGadgetSpace : Nontrivial GadgetSpace :=
  ⟨.base, .node 0 ⟨0, by omega⟩, by decide⟩

/-- The finite-chain shift mapping `gadgetShiftMap` fixing `base`, advancing `node m j` to
`node m (j + 1)` while $j + 1 \le m + 1$, and sending the terminal node `node m (m + 1)` to
`base`. -/
def gadgetShiftMap : GadgetSpace → GadgetSpace
  | .base => .base
  | .node m j =>
    if h : (j : ℕ) + 1 ≤ m + 1 then .node m ⟨(j : ℕ) + 1, by omega⟩ else .base

/-- Definitional action of `gadgetShiftMap` on `base`. -/
@[simp, grind =]
lemma gadgetShiftMap_base : gadgetShiftMap .base = .base := rfl

/-- Action of `gadgetShiftMap` on a non-terminal node ($j + 1 \le m + 1$). -/
lemma gadgetShiftMap_node_of_le {m : ℕ} {j : Fin (m + 2)} (h : (j : ℕ) + 1 ≤ m + 1) :
    gadgetShiftMap (.node m j) = .node m ⟨(j : ℕ) + 1, by omega⟩ := by
  simp [gadgetShiftMap, h]

/-- Action of `gadgetShiftMap` on a terminal node ($j = m + 1$). -/
lemma gadgetShiftMap_node_of_gt {m : ℕ} {j : Fin (m + 2)} (h : m + 1 < (j : ℕ) + 1) :
    gadgetShiftMap (.node m j) = .base := by
  have hnot : ¬ ((j : ℕ) + 1 ≤ m + 1) := by omega
  simp [gadgetShiftMap, hnot]

/-- `GadgetSpace.base` is a fixed point of `gadgetShiftMap`. -/
theorem isFixedPt_gadgetShiftMap_base : IsFixedPt gadgetShiftMap .base := rfl

/-- Every iterate of `gadgetShiftMap` fixes `GadgetSpace.base`. -/
@[simp, grind =]
lemma iterate_gadgetShiftMap_base (n : ℕ) : gadgetShiftMap^[n] .base = .base :=
  isFixedPt_gadgetShiftMap_base.iterate n

/-- Iterates of `gadgetShiftMap` along a chain before reaching the terminal index. -/
lemma iterate_gadgetShiftMap_node_of_le {m : ℕ} {j : Fin (m + 2)} {i : ℕ}
    (h : (j : ℕ) + i ≤ m + 1) :
    gadgetShiftMap^[i] (.node m j) = .node m ⟨(j : ℕ) + i, by omega⟩ := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have hstep : (j : ℕ) + 1 ≤ m + 1 := by omega
    rw [iterate_succ_apply, gadgetShiftMap_node_of_le hstep,
      ih (j := ⟨(j : ℕ) + 1, by omega⟩) (by dsimp; omega)]
    congr 1
    ext
    dsimp
    omega

/-- Iterates of `gadgetShiftMap` past the end of a chain land at `GadgetSpace.base`. -/
lemma iterate_gadgetShiftMap_node_of_gt {m : ℕ} {j : Fin (m + 2)} {i : ℕ}
    (h : m + 1 < (j : ℕ) + i) :
    gadgetShiftMap^[i] (.node m j) = .base := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    rw [iterate_succ_apply]
    by_cases hstep : (j : ℕ) + 1 ≤ m + 1
    · rw [gadgetShiftMap_node_of_le hstep]
      exact ih (by dsimp; omega)
    · rw [gadgetShiftMap_node_of_gt (by omega), iterate_gadgetShiftMap_base]

/-- Every Picard orbit of `gadgetShiftMap` is eventually constant at `GadgetSpace.base`. -/
lemma exists_eventually_iterate_gadgetShiftMap_eq_base (p : GadgetSpace) :
    ∃ N : ℕ, ∀ n ≥ N, gadgetShiftMap^[n] p = .base := by
  cases p with
  | base => exact ⟨0, fun n _ ↦ iterate_gadgetShiftMap_base n⟩
  | node m j => exact ⟨m + 2, fun n _ ↦ iterate_gadgetShiftMap_node_of_gt (by omega)⟩

/-- `GadgetSpace.base` is the unique fixed point of `gadgetShiftMap`. -/
theorem eq_base_of_isFixedPt_gadgetShiftMap {p : GadgetSpace}
    (hp : IsFixedPt gadgetShiftMap p) : p = .base := by
  obtain ⟨N, hN⟩ := exists_eventually_iterate_gadgetShiftMap_eq_base p
  exact ((hp.iterate N).eq.symm).trans (hN N le_rfl)

/-! ### Boyd–Wong Gadget Metric and Right-Continuous Control Refuting Uniform Convergence -/

/-- Radial weight on `GadgetSpace` assigning `0` to `base` and $1 - 2^{-(m + 3 - j)} \in [3/4, 1)$
to `node m j`. -/
noncomputable def gadgetWeight : GadgetSpace → ℝ
  | .base => 0
  | .node m j => 1 - (1 / 2 : ℝ) ^ (m + 3 - (j : ℕ))

/-- Definitional unfolding of `gadgetWeight` at `base`. -/
@[simp, grind =]
lemma gadgetWeight_base : gadgetWeight .base = 0 := rfl

/-- Definitional unfolding of `gadgetWeight` on `node m j`. -/
@[simp, grind =]
lemma gadgetWeight_node (m : ℕ) (j : Fin (m + 2)) :
    gadgetWeight (.node m j) = 1 - (1 / 2 : ℝ) ^ (m + 3 - (j : ℕ)) := rfl

/-- Every node in `GadgetSpace` has radial weight at least $3/4$. -/
theorem three_fourths_le_gadgetWeight_node (m : ℕ) (j : Fin (m + 2)) :
    3 / 4 ≤ gadgetWeight (.node m j) := by
  rw [gadgetWeight_node]
  have hexp : m + 3 - (j : ℕ) = (m + 1 - (j : ℕ)) + 2 := by omega
  rw [hexp, pow_add]
  have hpow : (1 / 2 : ℝ) ^ (m + 1 - (j : ℕ)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- Every node in `GadgetSpace` has radial weight strictly less than $1$. -/
theorem gadgetWeight_node_lt_one (m : ℕ) (j : Fin (m + 2)) :
    gadgetWeight (.node m j) < 1 := by
  rw [gadgetWeight_node]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 3 - (j : ℕ)) := by positivity
  linarith

/-- The terminal node `node m (m + 1)` of the $m$-th chain has radial weight $3/4$. -/
theorem gadgetWeight_node_last (m : ℕ) :
    gadgetWeight (.node m ⟨m + 1, by omega⟩) = 3 / 4 := by
  rw [gadgetWeight_node]
  have hexp : m + 3 - (m + 1 : ℕ) = 2 := by omega
  rw [hexp]
  norm_num

/-- `gadgetWeight` is nonnegative everywhere on `GadgetSpace`. -/
theorem gadgetWeight_nonneg (p : GadgetSpace) : 0 ≤ gadgetWeight p := by
  cases p with
  | base => simp
  | node m j => linarith [three_fourths_le_gadgetWeight_node m j]

/-- `gadgetWeight` is strictly bounded above by $1$ everywhere on `GadgetSpace`. -/
theorem gadgetWeight_lt_one (p : GadgetSpace) : gadgetWeight p < 1 := by
  cases p with
  | base => norm_num
  | node m j => exact gadgetWeight_node_lt_one m j

/-- Doubling of $1 - w(p)$ along each chain gives $w(Tp) \le 2 w(p) - 1$ for every node $p$. -/
lemma gadgetWeight_gadgetShiftMap_node_le (m : ℕ) (j : Fin (m + 2)) :
    gadgetWeight (gadgetShiftMap (.node m j)) ≤ 2 * gadgetWeight (.node m j) - 1 := by
  by_cases h : (j : ℕ) + 1 ≤ m + 1
  · rw [gadgetShiftMap_node_of_le h, gadgetWeight_node, gadgetWeight_node]
    have hexp : m + 3 - (j : ℕ) = (m + 3 - ((j : ℕ) + 1)) + 1 := by omega
    change 1 - (1 / 2 : ℝ) ^ (m + 3 - ((j : ℕ) + 1)) ≤
      2 * (1 - (1 / 2 : ℝ) ^ (m + 3 - (j : ℕ))) - 1
    rw [hexp, pow_succ]
    ring_nf
    exact le_rfl
  · rw [gadgetShiftMap_node_of_gt (by omega), gadgetWeight_base]
    linarith [three_fourths_le_gadgetWeight_node m j]

/-- Hub-spoke metric on `GadgetSpace`: $0$ on the diagonal and $w(p) + w(q)$ for distinct points. -/
noncomputable def gadgetDist (p q : GadgetSpace) : ℝ :=
  if p = q then 0 else gadgetWeight p + gadgetWeight q

/-- Definitional unfolding of `gadgetDist`. -/
lemma gadgetDist_def (p q : GadgetSpace) :
    gadgetDist p q = if p = q then 0 else gadgetWeight p + gadgetWeight q := rfl

private lemma three_fourths_le_add_gadgetWeight {p q : GadgetSpace} (hpq : p ≠ q) :
    3 / 4 ≤ gadgetWeight p + gadgetWeight q := by
  cases p with
  | base =>
    cases q with
    | base => exact absurd rfl hpq
    | node m j => linarith [three_fourths_le_gadgetWeight_node m j, gadgetWeight_base]
  | node m j =>
    linarith [three_fourths_le_gadgetWeight_node m j, gadgetWeight_nonneg q]

instance instTopologicalSpaceGadgetSpace : TopologicalSpace GadgetSpace := ⊥

instance instDiscreteTopologyGadgetSpace : DiscreteTopology GadgetSpace := ⟨rfl⟩

/-- Metric space structure on `GadgetSpace` induced by `gadgetDist`. -/
noncomputable instance instMetricSpaceGadgetSpace : MetricSpace GadgetSpace :=
  MetricSpace.ofDistTopology gadgetDist
    (by intro x; simp [gadgetDist])
    (by intro x y; exact star_dist_comm gadgetWeight x y)
    (by intro x y z; exact star_dist_triangle gadgetWeight_nonneg x y z)
    (by intro s; exact star_dist_isOpen_iff (by norm_num : (0 : ℝ) < 3 / 4)
          (fun _ _ h ↦ three_fourths_le_add_gadgetWeight h) s)
    (by intro x y h0; exact star_dist_eq_zero (by norm_num : (0 : ℝ) < 3 / 4)
          (fun _ _ h ↦ three_fourths_le_add_gadgetWeight h) x y h0)

/-- `dist` on `GadgetSpace` coincides definitionally with `gadgetDist`. -/
lemma dist_eq_gadgetDist (p q : GadgetSpace) : dist p q = gadgetDist p q := rfl

private lemma dist_gadgetSpace_of_ne {p q : GadgetSpace} (hpq : p ≠ q) :
    dist p q = gadgetWeight p + gadgetWeight q := by
  simp [dist_eq_gadgetDist, gadgetDist, hpq]

/-- Distance from any point $p \in \mathrm{GadgetSpace}$ to `base` equals `gadgetWeight p`. -/
@[simp, grind =]
lemma dist_gadgetSpace_base_right (p : GadgetSpace) :
    dist p GadgetSpace.base = gadgetWeight p := by
  by_cases hp : p = .base
  · subst hp
    simp
  · simp [dist_eq_gadgetDist, gadgetDist, hp]

/-- Distance from `base` to any point $p \in \mathrm{GadgetSpace}$ equals `gadgetWeight p`. -/
@[simp, grind =]
lemma dist_gadgetSpace_base_left (p : GadgetSpace) :
    dist GadgetSpace.base p = gadgetWeight p := by
  rw [dist_comm, dist_gadgetSpace_base_right]

/-- Distinct points of `GadgetSpace` are separated by distance at least $3/4$. -/
theorem three_fourths_le_dist_gadgetSpace_of_ne {p q : GadgetSpace} (hpq : p ≠ q) :
    3 / 4 ≤ dist p q := by
  rw [dist_gadgetSpace_of_ne hpq]
  exact three_fourths_le_add_gadgetWeight hpq

/-- `GadgetSpace` is a complete metric space. -/
instance instCompleteSpaceGadgetSpace : CompleteSpace GadgetSpace :=
  completeSpace_of_uniform_sep (by norm_num) fun _ _ hpq ↦
    three_fourths_le_dist_gadgetSpace_of_ne hpq

/-- Every point of `GadgetSpace` belongs to the open unit ball `Metric.ball GadgetSpace.base 1`. -/
theorem mem_ball_gadgetSpace_base_one (p : GadgetSpace) :
    p ∈ Metric.ball GadgetSpace.base 1 := by
  rw [Metric.mem_ball, dist_gadgetSpace_base_right]
  exact gadgetWeight_lt_one p

/-- The open unit ball `Metric.ball GadgetSpace.base 1` is all of `GadgetSpace`. -/
theorem ball_gadgetSpace_base_one_eq_univ :
    Metric.ball GadgetSpace.base 1 = Set.univ :=
  Set.eq_univ_of_forall mem_ball_gadgetSpace_base_one

/-- `GadgetSpace` is a bounded metric space. -/
instance instBoundedSpaceGadgetSpace : BoundedSpace GadgetSpace :=
  ⟨by rw [← ball_gadgetSpace_base_one_eq_univ]; exact Metric.isBounded_ball⟩

/-- `gadgetShiftMap` is continuous on `GadgetSpace`. -/
theorem continuous_gadgetShiftMap : Continuous gadgetShiftMap :=
  continuous_of_discreteTopology

/-- `gadgetShiftMap` has a sequentially closed graph on `GadgetSpace`. -/
theorem hasClosedGraph_gadgetShiftMap :
    HasClosedGraph (dist : GadgetSpace → GadgetSpace → ℝ) gadgetShiftMap :=
  hasClosedGraph_of_continuous continuous_gadgetShiftMap

/-- `gadgetShiftMap` has a complete graph on `GadgetSpace`. -/
theorem hasCompleteGraph_gadgetShiftMap :
    HasCompleteGraph (dist : GadgetSpace → GadgetSpace → ℝ) gadgetShiftMap :=
  hasCompleteGraph_of_continuous continuous_gadgetShiftMap

/-- Every Picard sequence of `gadgetShiftMap` converges to `GadgetSpace.base`. -/
theorem tendsto_iterate_gadgetShiftMap (p : GadgetSpace) :
    Tendsto (fun n ↦ gadgetShiftMap^[n] p) atTop (nhds GadgetSpace.base) := by
  obtain ⟨N, hN⟩ := exists_eventually_iterate_gadgetShiftMap_eq_base p
  exact tendsto_atTop_of_eventually_const hN

/-- `GadgetSpace.base` is the contractive fixed point of `gadgetShiftMap`. -/
theorem isContractiveFixedPt_gadgetShiftMap_base :
    IsContractiveFixedPt (dist : GadgetSpace → GadgetSpace → ℝ) gadgetShiftMap .base :=
  isContractiveFixedPt_dist_iff.mpr ⟨isFixedPt_gadgetShiftMap_base, tendsto_iterate_gadgetShiftMap⟩

/-- Piecewise polynomial right-continuous Boyd–Wong control function:
$\varphi(t) = 0$ for $t \le 0$, $t^2$ on $(0, 1)$, $t/2$ on $[1, 3/2)$, $t^2/2$ on $[3/2, 2)$,
and $t/2$ on $[2, \infty)$. -/
noncomputable def rightUSCPhi (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t < 1 then t ^ 2
  else if t < 3 / 2 then t / 2
  else if t < 2 then t ^ 2 / 2
  else t / 2

/-- Definitional unfolding of `rightUSCPhi`. -/
lemma rightUSCPhi_def (t : ℝ) :
    rightUSCPhi t =
      if t ≤ 0 then 0
      else if t < 1 then t ^ 2
      else if t < 3 / 2 then t / 2
      else if t < 2 then t ^ 2 / 2
      else t / 2 := rfl

/-- `rightUSCPhi` vanishes at $0$. -/
@[simp, grind =]
lemma rightUSCPhi_zero : rightUSCPhi 0 = 0 := by
  simp [rightUSCPhi]

private lemma rightUSCPhi_of_Ico_zero_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    rightUSCPhi t = t ^ 2 := by
  rw [rightUSCPhi_def]
  split_ifs with h0
  · have hzero : t = 0 := le_antisymm h0 ht0
    subst hzero
    norm_num
  · rfl

private lemma rightUSCPhi_of_Ico_one_three_halves {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t < 3 / 2) :
    rightUSCPhi t = t / 2 := by
  rw [rightUSCPhi_def]
  split_ifs <;> linarith

private lemma rightUSCPhi_of_Ico_three_halves_two {t : ℝ} (ht1 : 3 / 2 ≤ t) (ht2 : t < 2) :
    rightUSCPhi t = t ^ 2 / 2 := by
  rw [rightUSCPhi_def]
  split_ifs <;> linarith

private lemma rightUSCPhi_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    rightUSCPhi t = t / 2 := by
  rw [rightUSCPhi_def]
  split_ifs <;> linarith

/-- `rightUSCPhi` is globally nonnegative on $\mathbb{R}$. -/
theorem rightUSCPhi_nonneg (t : ℝ) : 0 ≤ rightUSCPhi t := by
  rw [rightUSCPhi_def]
  split_ifs <;> nlinarith

/-- `rightUSCPhi` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_rightUSCPhi_Ici : Set.MapsTo rightUSCPhi (Set.Ici 0) (Set.Ici 0) :=
  fun t _ ↦ rightUSCPhi_nonneg t

/-- For every $t > 0$, `0 < rightUSCPhi t` and `rightUSCPhi t < t`. -/
theorem rightUSCPhi_pos_and_lt {t : ℝ} (ht : 0 < t) :
    0 < rightUSCPhi t ∧ rightUSCPhi t < t := by
  rw [rightUSCPhi_def]
  split_ifs <;> constructor <;> nlinarith

/-- Strict positivity of `rightUSCPhi` on $(0, \infty)$. -/
theorem rightUSCPhi_pos {t : ℝ} (ht : 0 < t) : 0 < rightUSCPhi t :=
  (rightUSCPhi_pos_and_lt ht).1

/-- Strict contraction inequality `rightUSCPhi t < t` on $(0, \infty)$. -/
theorem rightUSCPhi_lt_self {t : ℝ} (ht : 0 < t) : rightUSCPhi t < t :=
  (rightUSCPhi_pos_and_lt ht).2

/-- `rightUSCPhi` is right-continuous at every real number $t \in \mathbb{R}$. -/
theorem continuousWithinAt_rightUSCPhi_Ici (t : ℝ) :
    ContinuousWithinAt rightUSCPhi (Set.Ici t) t := by
  rcases lt_or_ge t 0 with ht0 | ht0
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (by simp [rightUSCPhi_def, ht0.le])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht0)] with s (hs : s < 0)
    simp [rightUSCPhi_def, hs.le]
  · rcases lt_or_ge t 1 with ht1 | ht1
    · exact continuousWithinAt_Ici_of_Ico ht0 ht1 (continuous_pow 2)
        fun _ hs0 hs1 ↦ rightUSCPhi_of_Ico_zero_one hs0 hs1
    · rcases lt_or_ge t (3 / 2) with ht32 | ht32
      · exact continuousWithinAt_Ici_of_Ico ht1 ht32 (continuous_id.div_const 2)
          fun _ hs1 hs32 ↦ rightUSCPhi_of_Ico_one_three_halves hs1 hs32
      · rcases lt_or_ge t 2 with ht2 | ht2
        · exact continuousWithinAt_Ici_of_Ico ht32 ht2 ((continuous_pow 2).div_const 2)
            fun _ hs32 hs2 ↦ rightUSCPhi_of_Ico_three_halves_two hs32 hs2
        · refine ((continuous_id.div_const 2).continuousWithinAt).congr_of_eventuallyEq ?_
            (rightUSCPhi_of_two_le ht2)
          filter_upwards [self_mem_nhdsWithin] with s hts
          exact rightUSCPhi_of_two_le (ht2.trans hts)

/-- `rightUSCPhi` is upper semicontinuous from the right on any subset $S \subseteq \mathbb{R}$. -/
theorem isRightUSCOn_rightUSCPhi (S : Set ℝ) : IsRightUSCOn rightUSCPhi S :=
  fun t _ _ ha ↦ (continuousWithinAt_rightUSCPhi_Ici t) (Iio_mem_nhds ha)

/-- `rightUSCPhi` is upper semicontinuous from the right on $(0, \infty)$. -/
theorem isRightUSCOn_rightUSCPhi_Ioi : IsRightUSCOn rightUSCPhi (Set.Ioi 0) :=
  isRightUSCOn_rightUSCPhi (Set.Ioi 0)

/-- `rightUSCPhi` is upper semicontinuous from the right on $[0, \infty)$. -/
theorem isRightUSCOn_rightUSCPhi_Ici : IsRightUSCOn rightUSCPhi (Set.Ici 0) :=
  isRightUSCOn_rightUSCPhi (Set.Ici 0)

/-- `rightUSCPhi` fails full upper semicontinuity on $(0, \infty)$ at $t = 1$, since
$\lim_{s \to 1^-} \varphi(s) = 1 > 1/2 = \varphi(1)$. -/
theorem not_upperSemicontinuousOn_rightUSCPhi_Ioi :
    ¬ UpperSemicontinuousOn rightUSCPhi (Set.Ioi 0) := by
  intro husc
  have h1 : rightUSCPhi 1 = 1 / 2 := rightUSCPhi_of_Ico_one_three_halves le_rfl (by norm_num)
  have hev : {s : ℝ | rightUSCPhi s < 3 / 4} ∈ nhdsWithin (1 : ℝ) (Set.Ioi 0) :=
    husc 1 zero_lt_one (3 / 4) (by linarith)
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let s : ℝ := max (7 / 8) (1 - δ / 2)
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs78 : 7 / 8 ≤ s := le_max_left _ _
  have hs1 : s < 1 := max_lt (by norm_num) (by linarith)
  have hdist : dist s 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have hge : 1 - δ / 2 ≤ s := le_max_right _ _
    linarith
  have hlt : rightUSCPhi s < 3 / 4 := hball ⟨hdist, hs0⟩
  rw [rightUSCPhi_of_Ico_zero_one hs0.le hs1] at hlt
  nlinarith

/-- One-step Boyd–Wong contraction bound $d(Tp, Tq) \le \varphi(d(p, q))$ on `GadgetSpace`. -/
theorem dist_gadgetShiftMap_le_rightUSCPhi (p q : GadgetSpace) :
    dist (gadgetShiftMap p) (gadgetShiftMap q) ≤ rightUSCPhi (dist p q) := by
  by_cases hpq : p = q
  · subst hpq
    simp
  · by_cases hTpTq : gadgetShiftMap p = gadgetShiftMap q
    · rw [hTpTq, dist_self]
      exact rightUSCPhi_nonneg (dist p q)
    · cases p with
      | base =>
        cases q with
        | base => exact absurd rfl hpq
        | node m j =>
          rw [gadgetShiftMap_base, dist_gadgetSpace_base_left, dist_gadgetSpace_base_left,
            rightUSCPhi_of_Ico_zero_one (gadgetWeight_nonneg _) (gadgetWeight_node_lt_one m j)]
          linarith [gadgetWeight_gadgetShiftMap_node_le m j,
            sq_nonneg (gadgetWeight (.node m j) - 1)]
      | node m₁ j₁ =>
        cases q with
        | base =>
          rw [gadgetShiftMap_base, dist_gadgetSpace_base_right, dist_gadgetSpace_base_right,
            rightUSCPhi_of_Ico_zero_one (gadgetWeight_nonneg _) (gadgetWeight_node_lt_one m₁ j₁)]
          linarith [gadgetWeight_gadgetShiftMap_node_le m₁ j₁,
            sq_nonneg (gadgetWeight (.node m₁ j₁) - 1)]
        | node m₂ j₂ =>
          have hw1_ge := three_fourths_le_gadgetWeight_node m₁ j₁
          have hw2_ge := three_fourths_le_gadgetWeight_node m₂ j₂
          have hw1_lt := gadgetWeight_node_lt_one m₁ j₁
          have hw2_lt := gadgetWeight_node_lt_one m₂ j₂
          rw [dist_gadgetSpace_of_ne hpq, dist_gadgetSpace_of_ne hTpTq,
            rightUSCPhi_of_Ico_three_halves_two (by linarith) (by linarith)]
          linarith [gadgetWeight_gadgetShiftMap_node_le m₁ j₁,
            gadgetWeight_gadgetShiftMap_node_le m₂ j₂,
            sq_nonneg (gadgetWeight (.node m₁ j₁) + gadgetWeight (.node m₂ j₂) - 2)]

/-- `gadgetShiftMap` is a Boyd–Wong $\varphi$-contraction on `GadgetSpace` with control
`rightUSCPhi`. -/
theorem isBoydWongContraction_gadgetShiftMap :
    IsBoydWongContraction rightUSCPhi gadgetShiftMap :=
  ⟨mapsTo_rightUSCPhi_Ici, fun _ ht ↦ rightUSCPhi_lt_self ht,
    isRightUSCOn_rightUSCPhi_Ioi, dist_gadgetShiftMap_le_rightUSCPhi⟩

/-- `gadgetShiftMap` is non-expansive on `GadgetSpace`. -/
theorem isNonExpansive_gadgetShiftMap :
    IsNonExpansive (dist : GadgetSpace → GadgetSpace → ℝ) gadgetShiftMap :=
  isBoydWongContraction_gadgetShiftMap.isNonExpansive

/-- `gadgetShiftMap` is a Leader contraction on `GadgetSpace`. -/
theorem isLeaderContraction_gadgetShiftMap :
    IsLeaderContraction (dist : GadgetSpace → GadgetSpace → ℝ) gadgetShiftMap :=
  isBoydWongContraction_gadgetShiftMap.isLeaderContraction

/-- `gadgetShiftMap` has a bounded Picard orbit on `GadgetSpace`. -/
theorem hasBoundedOrbit_gadgetShiftMap :
    HasBoundedOrbit (dist : GadgetSpace → GadgetSpace → ℝ) gadgetShiftMap :=
  isLeaderContraction_gadgetShiftMap.hasBoundedOrbit

/-- Every positive iterate $T^{[n]}$ ($n \ge 1$) of `gadgetShiftMap` satisfies the contraction
bound $d(T^{[n]} p, T^{[n]} q) \le \mathrm{rightUSCPhi}(d(p, q))$. -/
theorem dist_iterate_gadgetShiftMap_le_rightUSCPhi {n : ℕ} (hn : 1 ≤ n) (p q : GadgetSpace) :
    dist (gadgetShiftMap^[n] p) (gadgetShiftMap^[n] q) ≤ rightUSCPhi (dist p q) := by
  have hn_eq : n = (n - 1) + 1 := by omega
  rw [hn_eq, iterate_add_apply, iterate_add_apply, iterate_one]
  exact (isNonExpansive_gadgetShiftMap.iterate (n - 1) _ _).trans
    (dist_gadgetShiftMap_le_rightUSCPhi p q)

/-- Sequence of control functions indexed over all $n \in \mathbb{N}$ (including $n = 0$ via
$\max(t, 0)$ and constant `rightUSCPhi` for $n \ge 1$). -/
noncomputable def rightUSCPhiSeq (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then max t 0 else rightUSCPhi t

/-- Definitional unfolding of `rightUSCPhiSeq`. -/
lemma rightUSCPhiSeq_def (n : ℕ) (t : ℝ) :
    rightUSCPhiSeq n t = if n = 0 then max t 0 else rightUSCPhi t := rfl

/-- `rightUSCPhiSeq` converges uniformly to `rightUSCPhi` on all of $\mathbb{R}$. -/
theorem tendstoUniformly_rightUSCPhiSeq :
    TendstoUniformly rightUSCPhiSeq rightUSCPhi atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn t
  have hne : n ≠ 0 := by omega
  simp [rightUSCPhiSeq, hne, hε]

/-- `rightUSCPhiSeq` converges uniformly to `rightUSCPhi` on every interval $[0, b]$. -/
theorem tendstoUniformlyOn_rightUSCPhiSeq_Icc (b : ℝ) :
    TendstoUniformlyOn rightUSCPhiSeq rightUSCPhi atTop (Set.Icc 0 b) :=
  tendstoUniformly_rightUSCPhiSeq.tendstoUniformlyOn

/-- Every iterate $T^{[n]}$ ($n \in \mathbb{N}$, including $n = 0$) satisfies
$d(T^{[n]} p, T^{[n]} q) \le \mathrm{rightUSCPhiSeq}\, n\, (d(p, q))$. -/
theorem dist_iterate_gadgetShiftMap_le_rightUSCPhiSeq (n : ℕ) (p q : GadgetSpace) :
    dist (gadgetShiftMap^[n] p) (gadgetShiftMap^[n] q) ≤ rightUSCPhiSeq n (dist p q) := by
  cases n with
  | zero => simp [rightUSCPhiSeq, dist_nonneg]
  | succ k =>
    simpa [rightUSCPhiSeq] using
      dist_iterate_gadgetShiftMap_le_rightUSCPhi (Nat.succ_le_succ (Nat.zero_le k)) p q

/-- Along the $m$-th chain starting at `node m 0`, the first $m + 2$ iterates ($0 \le i \le m + 1$)
remain at distance at least $3/4$ from `base`. -/
theorem three_fourths_le_dist_iterate_gadgetShiftMap_node_zero (m : ℕ) {i : ℕ}
    (hi : i ≤ m + 1) :
    3 / 4 ≤ dist (gadgetShiftMap^[i] (.node m ⟨0, by omega⟩)) GadgetSpace.base := by
  rw [iterate_gadgetShiftMap_node_of_le (by dsimp; omega), dist_gadgetSpace_base_right]
  exact three_fourths_le_gadgetWeight_node m ⟨0 + i, by omega⟩

/-- At step $i = m + 1$, the iterate of `node m 0` under `gadgetShiftMap` is at exact distance
$3/4$ from `base`. -/
theorem dist_iterate_succ_gadgetShiftMap_node_zero (m : ℕ) :
    dist (gadgetShiftMap^[m + 1] (.node m ⟨0, by omega⟩)) GadgetSpace.base = 3 / 4 := by
  rw [iterate_gadgetShiftMap_node_of_le (by dsimp; omega), dist_gadgetSpace_base_right]
  simpa using gadgetWeight_node_last m

/-- **Refutation of Uniform Finite-Step Retraction Under Right-USC Control**: on the complete
bounded metric space `GadgetSpace`, there is no uniform step bound $m \in \mathbb{N}$ sending every
$x \in B(\mathrm{base}, 1)$ into $B(\mathrm{base}, 1/2)$ at some iterate $i \le m$. -/
theorem not_exists_retract_bound_gadgetShiftMap :
    ¬ ∃ m : ℕ, ∀ x ∈ Metric.ball GadgetSpace.base 1,
      ∃ i ≤ m, dist (gadgetShiftMap^[i] x) GadgetSpace.base < 1 / 2 := by
  rintro ⟨m, hm⟩
  let x : GadgetSpace := .node m ⟨0, by omega⟩
  obtain ⟨i, hi, hlt⟩ := hm x (mem_ball_gadgetSpace_base_one x)
  linarith [three_fourths_le_dist_iterate_gadgetShiftMap_node_zero m (by omega : i ≤ m + 1)]

/-- **Refutation of Uniform Convergence on Bounded Subsets Under Right-USC Control**: although
`gadgetShiftMap` is a continuous Boyd–Wong contraction on the complete bounded metric space
`GadgetSpace` with right-continuous control `rightUSCPhi` and unique contractive fixed point `base`,
the Picard iterates $T^{[n]} x$ do *not* converge uniformly to `base` on the bounded ball
`Metric.ball GadgetSpace.base 1`. -/
theorem not_tendstoUniformlyOn_ball_gadgetShiftMap :
    ¬ TendstoUniformlyOn (fun n x ↦ gadgetShiftMap^[n] x)
      (fun _ ↦ GadgetSpace.base) atTop (Metric.ball GadgetSpace.base 1) := by
  intro hunif
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (1 / 2) (by norm_num))
  let x : GadgetSpace := .node N ⟨0, by omega⟩
  have hlt : dist GadgetSpace.base (gadgetShiftMap^[N + 1] x) < 1 / 2 :=
    hN (N + 1) (by omega) x (mem_ball_gadgetSpace_base_one x)
  rw [dist_comm, dist_iterate_succ_gadgetShiftMap_node_zero N] at hlt
  linarith

/-- The Picard iterates of `gadgetShiftMap` fail global uniform convergence to `base` on the
bounded metric space `GadgetSpace`. -/
theorem not_tendstoUniformly_gadgetShiftMap :
    ¬ TendstoUniformly (fun n x ↦ gadgetShiftMap^[n] x) (fun _ ↦ GadgetSpace.base) atTop := by
  rw [← tendstoUniformlyOn_univ, ← ball_gadgetSpace_base_one_eq_univ]
  exact not_tendstoUniformlyOn_ball_gadgetShiftMap

/-! ### Counterexample to Eventual Ball Invariance and Leader Property Under Right-USC Control -/

/-- Wrapper copy of `GadgetSpace` endowed with a modified radial weight whose terminal chain nodes
lie on the unit sphere $d(x, \mathrm{base}) = 1$, refuting eventual invariance of
$B(\mathrm{base}, 1)$ under merely right-upper semicontinuous asymptotic control. -/
@[ext]
structure InvariantGadgetSpace : Type where
  /-- Construct an element of `InvariantGadgetSpace` from `GadgetSpace`. -/
  ofGadget ::
  /-- Underlying `GadgetSpace` element. -/
  toGadget : GadgetSpace
  deriving DecidableEq

/-- Base point of `InvariantGadgetSpace`. -/
def InvariantGadgetSpace.base : InvariantGadgetSpace := ⟨.base⟩

/-- Chain node `(m, j)` of `InvariantGadgetSpace`. -/
def InvariantGadgetSpace.node (m : ℕ) (j : Fin (m + 2)) : InvariantGadgetSpace :=
  ⟨.node m j⟩

instance instInhabitedInvariantGadgetSpace : Inhabited InvariantGadgetSpace := ⟨.base⟩

instance instNontrivialInvariantGadgetSpace : Nontrivial InvariantGadgetSpace :=
  ⟨.base, .node 0 ⟨0, by omega⟩, by decide⟩

/-- Shift mapping on `InvariantGadgetSpace` induced by `gadgetShiftMap`. -/
def invariantGadgetShiftMap (p : InvariantGadgetSpace) : InvariantGadgetSpace :=
  ⟨gadgetShiftMap p.toGadget⟩

/-- Iterates of `invariantGadgetShiftMap` commute with projection to `GadgetSpace`. -/
@[simp, grind =]
lemma toGadget_iterate_invariantGadgetShiftMap (n : ℕ) (p : InvariantGadgetSpace) :
    (invariantGadgetShiftMap^[n] p).toGadget = gadgetShiftMap^[n] p.toGadget := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply]
    exact ih (invariantGadgetShiftMap p)

/-- `InvariantGadgetSpace.base` is a fixed point of `invariantGadgetShiftMap`. -/
theorem isFixedPt_invariantGadgetShiftMap_base :
    IsFixedPt invariantGadgetShiftMap .base := rfl

/-- Every iterate of `invariantGadgetShiftMap` fixes `InvariantGadgetSpace.base`. -/
@[simp, grind =]
lemma iterate_invariantGadgetShiftMap_base (n : ℕ) :
    invariantGadgetShiftMap^[n] .base = .base :=
  isFixedPt_invariantGadgetShiftMap_base.iterate n

/-- Radial weight on `InvariantGadgetSpace`: `0` at `base`, $1 - \frac{1}{16(m+1)}$ on non-terminal
nodes ($j \le m$), and $1$ on terminal nodes ($j = m + 1$). -/
noncomputable def invariantGadgetWeight (p : InvariantGadgetSpace) : ℝ :=
  match p.toGadget with
  | .base => 0
  | .node m j => if (j : ℕ) ≤ m then 1 - 1 / (16 * ((m : ℝ) + 1)) else 1

/-- `invariantGadgetWeight` vanishes at `InvariantGadgetSpace.base`. -/
@[simp, grind =]
lemma invariantGadgetWeight_base : invariantGadgetWeight .base = 0 := rfl

private lemma invariantGadgetWeight_node_of_le {m : ℕ} {j : Fin (m + 2)} (hj : (j : ℕ) ≤ m) :
    invariantGadgetWeight (.node m j) = 1 - 1 / (16 * ((m : ℝ) + 1)) := by
  simp [InvariantGadgetSpace.node, invariantGadgetWeight, hj]

private lemma invariantGadgetWeight_node_of_gt {m : ℕ} {j : Fin (m + 2)} (hj : m < (j : ℕ)) :
    invariantGadgetWeight (.node m j) = 1 := by
  have hnot : ¬ ((j : ℕ) ≤ m) := by omega
  simp [InvariantGadgetSpace.node, invariantGadgetWeight, hnot]

private lemma fifteen_sixteenths_le_invariantGadgetWeight_node (m : ℕ) (j : Fin (m + 2)) :
    15 / 16 ≤ invariantGadgetWeight (.node m j) := by
  by_cases hj : (j : ℕ) ≤ m
  · rw [invariantGadgetWeight_node_of_le hj]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hdiv : 1 / (16 * ((m : ℝ) + 1)) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · rw [invariantGadgetWeight_node_of_gt (by omega)]
    norm_num

private lemma invariantGadgetWeight_le_one (p : InvariantGadgetSpace) :
    invariantGadgetWeight p ≤ 1 := by
  rcases p with ⟨_ | ⟨m, j⟩⟩
  · norm_num [invariantGadgetWeight]
  · change invariantGadgetWeight (.node m j) ≤ 1
    by_cases hj : (j : ℕ) ≤ m
    · rw [invariantGadgetWeight_node_of_le hj]
      have hpos : 0 < 1 / (16 * ((m : ℝ) + 1)) := by positivity
      linarith
    · rw [invariantGadgetWeight_node_of_gt (by omega)]

private lemma invariantGadgetWeight_nonneg (p : InvariantGadgetSpace) :
    0 ≤ invariantGadgetWeight p := by
  rcases p with ⟨_ | ⟨m, j⟩⟩
  · norm_num [invariantGadgetWeight]
  · change 0 ≤ invariantGadgetWeight (.node m j)
    linarith [fifteen_sixteenths_le_invariantGadgetWeight_node m j]

private lemma fifteen_sixteenths_le_add_invariantGadgetWeight {p q : InvariantGadgetSpace}
    (hpq : p ≠ q) :
    15 / 16 ≤ invariantGadgetWeight p + invariantGadgetWeight q := by
  rcases p with ⟨_ | ⟨m, j⟩⟩
  · rcases q with ⟨_ | ⟨m₂, j₂⟩⟩
    · exact absurd rfl hpq
    · change 15 / 16 ≤ invariantGadgetWeight .base + invariantGadgetWeight (.node m₂ j₂)
      linarith [fifteen_sixteenths_le_invariantGadgetWeight_node m₂ j₂,
        invariantGadgetWeight_base]
  · change 15 / 16 ≤ invariantGadgetWeight (.node m j) + invariantGadgetWeight q
    linarith [fifteen_sixteenths_le_invariantGadgetWeight_node m j,
      invariantGadgetWeight_nonneg q]

/-- Hub-spoke metric on `InvariantGadgetSpace`. -/
noncomputable def invariantGadgetDist (p q : InvariantGadgetSpace) : ℝ :=
  if p = q then 0 else invariantGadgetWeight p + invariantGadgetWeight q

instance instTopologicalSpaceInvariantGadgetSpace : TopologicalSpace InvariantGadgetSpace := ⊥

instance instDiscreteTopologyInvariantGadgetSpace : DiscreteTopology InvariantGadgetSpace := ⟨rfl⟩

/-- Metric space structure on `InvariantGadgetSpace` induced by `invariantGadgetDist`. -/
noncomputable instance instMetricSpaceInvariantGadgetSpace : MetricSpace InvariantGadgetSpace :=
  MetricSpace.ofDistTopology invariantGadgetDist
    (by intro x; simp [invariantGadgetDist])
    (by intro x y; exact star_dist_comm invariantGadgetWeight x y)
    (by intro x y z; exact star_dist_triangle invariantGadgetWeight_nonneg x y z)
    (by intro s; exact star_dist_isOpen_iff (by norm_num : (0 : ℝ) < 15 / 16)
          (fun _ _ h ↦ fifteen_sixteenths_le_add_invariantGadgetWeight h) s)
    (by intro x y h0; exact star_dist_eq_zero (by norm_num : (0 : ℝ) < 15 / 16)
          (fun _ _ h ↦ fifteen_sixteenths_le_add_invariantGadgetWeight h) x y h0)

/-- `dist` on `InvariantGadgetSpace` coincides definitionally with `invariantGadgetDist`. -/
lemma dist_eq_invariantGadgetDist (p q : InvariantGadgetSpace) :
    dist p q = invariantGadgetDist p q := rfl

private lemma dist_invariantGadgetSpace_of_ne {p q : InvariantGadgetSpace} (hpq : p ≠ q) :
    dist p q = invariantGadgetWeight p + invariantGadgetWeight q := by
  simp [dist_eq_invariantGadgetDist, invariantGadgetDist, hpq]

/-- Distance from any point $p \in \mathrm{InvariantGadgetSpace}$ to `base` equals
`invariantGadgetWeight p`. -/
@[simp, grind =]
lemma dist_invariantGadgetSpace_base_right (p : InvariantGadgetSpace) :
    dist p InvariantGadgetSpace.base = invariantGadgetWeight p := by
  by_cases hp : p = .base
  · subst hp
    simp
  · simp [dist_eq_invariantGadgetDist, invariantGadgetDist, hp]

/-- Distance from `base` to any point $p \in \mathrm{InvariantGadgetSpace}$ equals
`invariantGadgetWeight p`. -/
@[simp, grind =]
lemma dist_invariantGadgetSpace_base_left (p : InvariantGadgetSpace) :
    dist InvariantGadgetSpace.base p = invariantGadgetWeight p := by
  rw [dist_comm, dist_invariantGadgetSpace_base_right]

/-- Distinct points of `InvariantGadgetSpace` are separated by distance at least $15/16$. -/
theorem fifteen_sixteenths_le_dist_invariantGadgetSpace_of_ne {p q : InvariantGadgetSpace}
    (hpq : p ≠ q) :
    15 / 16 ≤ dist p q := by
  rw [dist_invariantGadgetSpace_of_ne hpq]
  exact fifteen_sixteenths_le_add_invariantGadgetWeight hpq

/-- `InvariantGadgetSpace` is a complete metric space. -/
instance instCompleteSpaceInvariantGadgetSpace : CompleteSpace InvariantGadgetSpace :=
  completeSpace_of_uniform_sep (by norm_num) fun _ _ hpq ↦
    fifteen_sixteenths_le_dist_invariantGadgetSpace_of_ne hpq

/-- `InvariantGadgetSpace` is a bounded metric space (contained in the closed ball of radius $1$
around `base`). -/
instance instBoundedSpaceInvariantGadgetSpace : BoundedSpace InvariantGadgetSpace := by
  refine ⟨(Metric.isBounded_closedBall (x := InvariantGadgetSpace.base) (r := 1)).subset
    fun p _ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_invariantGadgetSpace_base_right]
  exact invariantGadgetWeight_le_one p

/-- `invariantGadgetShiftMap` is continuous on `InvariantGadgetSpace`. -/
theorem continuous_invariantGadgetShiftMap : Continuous invariantGadgetShiftMap :=
  continuous_of_discreteTopology

/-- `invariantGadgetShiftMap` has a sequentially closed graph on `InvariantGadgetSpace`. -/
theorem hasClosedGraph_invariantGadgetShiftMap :
    HasClosedGraph (dist : InvariantGadgetSpace → InvariantGadgetSpace → ℝ)
      invariantGadgetShiftMap :=
  hasClosedGraph_of_continuous continuous_invariantGadgetShiftMap

/-- `invariantGadgetShiftMap` has a complete graph on `InvariantGadgetSpace`. -/
theorem hasCompleteGraph_invariantGadgetShiftMap :
    HasCompleteGraph (dist : InvariantGadgetSpace → InvariantGadgetSpace → ℝ)
      invariantGadgetShiftMap :=
  hasCompleteGraph_of_continuous continuous_invariantGadgetShiftMap

/-- Every Picard orbit of `invariantGadgetShiftMap` converges to `InvariantGadgetSpace.base`. -/
theorem tendsto_iterate_invariantGadgetShiftMap (p : InvariantGadgetSpace) :
    Tendsto (fun n ↦ invariantGadgetShiftMap^[n] p) atTop (nhds InvariantGadgetSpace.base) := by
  obtain ⟨N, hN⟩ := exists_eventually_iterate_gadgetShiftMap_eq_base p.toGadget
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  ext
  simpa [InvariantGadgetSpace.base] using hN n hn

/-- `InvariantGadgetSpace.base` is the contractive fixed point of `invariantGadgetShiftMap`. -/
theorem isContractiveFixedPt_invariantGadgetShiftMap_base :
    IsContractiveFixedPt (dist : InvariantGadgetSpace → InvariantGadgetSpace → ℝ)
      invariantGadgetShiftMap .base :=
  isContractiveFixedPt_dist_iff.mpr
    ⟨isFixedPt_invariantGadgetShiftMap_base, tendsto_iterate_invariantGadgetShiftMap⟩

/-- Right-continuous limit control function with quadratic contact to the identity from the left at
$t = 1$ and $t = 2$:
$\varphi(t) = 0$ for $t \le 0$, $t/2$ on $(0, 1/2)$, $t - (1 - t)^2 / 2$ on $[1/2, 1)$,
$t/2$ on $[1, 3/2)$, $t - (2 - t)^2 / 2$ on $[3/2, 2)$, and $t/2$ on $[2, \infty)$. -/
noncomputable def invariantRightUSCPhi (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t < 1 / 2 then t / 2
  else if t < 1 then t - (1 - t) ^ 2 / 2
  else if t < 3 / 2 then t / 2
  else if t < 2 then t - (2 - t) ^ 2 / 2
  else t / 2

/-- Definitional unfolding of `invariantRightUSCPhi`. -/
lemma invariantRightUSCPhi_def (t : ℝ) :
    invariantRightUSCPhi t =
      if t ≤ 0 then 0
      else if t < 1 / 2 then t / 2
      else if t < 1 then t - (1 - t) ^ 2 / 2
      else if t < 3 / 2 then t / 2
      else if t < 2 then t - (2 - t) ^ 2 / 2
      else t / 2 := rfl

/-- `invariantRightUSCPhi` vanishes at $0$. -/
@[simp, grind =]
lemma invariantRightUSCPhi_zero : invariantRightUSCPhi 0 = 0 := by
  simp [invariantRightUSCPhi]

private lemma invariantRightUSCPhi_of_Ico_zero_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    invariantRightUSCPhi t = t / 2 := by
  rw [invariantRightUSCPhi_def]
  split_ifs with h0
  · have hzero : t = 0 := le_antisymm h0 ht0
    subst hzero
    norm_num
  · rfl

private lemma invariantRightUSCPhi_of_Ico_half_one {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t < 1) :
    invariantRightUSCPhi t = t - (1 - t) ^ 2 / 2 := by
  rw [invariantRightUSCPhi_def]
  split_ifs <;> linarith

private lemma invariantRightUSCPhi_of_Ico_one_three_halves {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t < 3 / 2) :
    invariantRightUSCPhi t = t / 2 := by
  rw [invariantRightUSCPhi_def]
  split_ifs <;> linarith

private lemma invariantRightUSCPhi_of_Ico_three_halves_two {t : ℝ} (ht1 : 3 / 2 ≤ t) (ht2 : t < 2) :
    invariantRightUSCPhi t = t - (2 - t) ^ 2 / 2 := by
  rw [invariantRightUSCPhi_def]
  split_ifs <;> linarith

private lemma invariantRightUSCPhi_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    invariantRightUSCPhi t = t / 2 := by
  rw [invariantRightUSCPhi_def]
  split_ifs <;> linarith

/-- `invariantRightUSCPhi` is globally nonnegative on $\mathbb{R}$. -/
theorem invariantRightUSCPhi_nonneg (t : ℝ) : 0 ≤ invariantRightUSCPhi t := by
  rw [invariantRightUSCPhi_def]
  split_ifs <;> nlinarith

/-- `invariantRightUSCPhi` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_invariantRightUSCPhi_Ici :
    Set.MapsTo invariantRightUSCPhi (Set.Ici 0) (Set.Ici 0) :=
  fun t _ ↦ invariantRightUSCPhi_nonneg t

/-- For every $t > 0$, `0 < invariantRightUSCPhi t` and `invariantRightUSCPhi t < t`. -/
theorem invariantRightUSCPhi_pos_and_lt {t : ℝ} (ht : 0 < t) :
    0 < invariantRightUSCPhi t ∧ invariantRightUSCPhi t < t := by
  rw [invariantRightUSCPhi_def]
  split_ifs <;> constructor <;> nlinarith

/-- `invariantRightUSCPhi` is right-continuous at every real number $t \in \mathbb{R}$. -/
theorem continuousWithinAt_invariantRightUSCPhi_Ici (t : ℝ) :
    ContinuousWithinAt invariantRightUSCPhi (Set.Ici t) t := by
  rcases lt_or_ge t 0 with ht0 | ht0
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (by simp [invariantRightUSCPhi_def, ht0.le])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht0)] with s (hs : s < 0)
    simp [invariantRightUSCPhi_def, hs.le]
  · rcases lt_or_ge t (1 / 2) with hth | hth
    · exact continuousWithinAt_Ici_of_Ico ht0 hth (continuous_id.div_const 2)
        fun _ hs0 hsh ↦ invariantRightUSCPhi_of_Ico_zero_half hs0 hsh
    · rcases lt_or_ge t 1 with ht1 | ht1
      · exact continuousWithinAt_Ici_of_Ico hth ht1
          (continuous_id.sub (((continuous_const.sub continuous_id).pow 2).div_const 2))
          fun _ hsh hs1 ↦ invariantRightUSCPhi_of_Ico_half_one hsh hs1
      · rcases lt_or_ge t (3 / 2) with ht32 | ht32
        · exact continuousWithinAt_Ici_of_Ico ht1 ht32 (continuous_id.div_const 2)
            fun _ hs1 hs32 ↦ invariantRightUSCPhi_of_Ico_one_three_halves hs1 hs32
        · rcases lt_or_ge t 2 with ht2 | ht2
          · exact continuousWithinAt_Ici_of_Ico ht32 ht2
              (continuous_id.sub (((continuous_const.sub continuous_id).pow 2).div_const 2))
              fun _ hs32 hs2 ↦ invariantRightUSCPhi_of_Ico_three_halves_two hs32 hs2
          · refine ((continuous_id.div_const 2).continuousWithinAt).congr_of_eventuallyEq ?_
              (invariantRightUSCPhi_of_two_le ht2)
            filter_upwards [self_mem_nhdsWithin] with s hts
            exact invariantRightUSCPhi_of_two_le (ht2.trans hts)

/-- `invariantRightUSCPhi` is upper semicontinuous from the right on $(0, \infty)$. -/
theorem isRightUSCOn_invariantRightUSCPhi_Ioi :
    IsRightUSCOn invariantRightUSCPhi (Set.Ioi 0) :=
  fun t _ _ ha ↦ (continuousWithinAt_invariantRightUSCPhi_Ici t) (Iio_mem_nhds ha)

/-- Asymptotic control sequence converging uniformly to `invariantRightUSCPhi`:
$\varphi_0(t) = \max(t, 0)$ and $\varphi_n(t) = \varphi(t) + \frac{1}{4n} \min(1, \max(t, 0))$ for
$n \ge 1$. -/
noncomputable def invariantRightUSCPhiSeq (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then max t 0
  else invariantRightUSCPhi t + (1 / (4 * (n : ℝ))) * min 1 (max t 0)

/-- Definitional unfolding of `invariantRightUSCPhiSeq`. -/
lemma invariantRightUSCPhiSeq_def (n : ℕ) (t : ℝ) :
    invariantRightUSCPhiSeq n t =
      if n = 0 then max t 0
      else invariantRightUSCPhi t + (1 / (4 * (n : ℝ))) * min 1 (max t 0) := rfl

private lemma invariantRightUSCPhiSeq_of_ne_zero {n : ℕ} (hne : n ≠ 0) (t : ℝ) :
    invariantRightUSCPhiSeq n t =
      invariantRightUSCPhi t + (1 / (4 * (n : ℝ))) * min 1 (max t 0) := by
  simp [invariantRightUSCPhiSeq_def, hne]

/-- Every `invariantRightUSCPhiSeq n` vanishes at $0$. -/
@[simp, grind =]
lemma invariantRightUSCPhiSeq_zero_right (n : ℕ) :
    invariantRightUSCPhiSeq n 0 = 0 := by
  simp [invariantRightUSCPhiSeq]

/-- Every `invariantRightUSCPhiSeq n` is nonnegative on $\mathbb{R}$. -/
theorem invariantRightUSCPhiSeq_nonneg (n : ℕ) (t : ℝ) :
    0 ≤ invariantRightUSCPhiSeq n t := by
  rw [invariantRightUSCPhiSeq_def]
  split_ifs with hn
  · exact le_max_right t 0
  · have h1 : 0 ≤ invariantRightUSCPhi t := invariantRightUSCPhi_nonneg t
    have h2 : 0 ≤ min (1 : ℝ) (max t 0) := le_min zero_le_one (le_max_right t 0)
    positivity

/-- Every `invariantRightUSCPhiSeq n` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_invariantRightUSCPhiSeq_Ici (n : ℕ) :
    Set.MapsTo (invariantRightUSCPhiSeq n) (Set.Ici 0) (Set.Ici 0) :=
  fun t _ ↦ invariantRightUSCPhiSeq_nonneg n t

/-- `invariantRightUSCPhiSeq` converges uniformly to `invariantRightUSCPhi` on all of
$\mathbb{R}$. -/
theorem tendstoUniformly_invariantRightUSCPhiSeq :
    TendstoUniformly invariantRightUSCPhiSeq invariantRightUSCPhi atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * ε))
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn t
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hmin_nn : 0 ≤ min (1 : ℝ) (max t 0) := le_min zero_le_one (le_max_right t 0)
  have hmin_le : min (1 : ℝ) (max t 0) ≤ 1 := min_le_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hquarter_lt : 1 / (4 * (n : ℝ)) < ε := by
    have hgt : 1 / (4 * ε) < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hnN)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε)] at hgt
    linarith
  rw [invariantRightUSCPhiSeq_of_ne_zero (by omega), Real.dist_eq,
    show invariantRightUSCPhi t -
        (invariantRightUSCPhi t + 1 / (4 * (n : ℝ)) * min 1 (max t 0)) =
        -(1 / (4 * (n : ℝ)) * min 1 (max t 0)) by ring,
    abs_neg, abs_of_nonneg (by positivity)]
  have hmul : 1 / (4 * (n : ℝ)) * min 1 (max t 0) ≤ 1 / (4 * (n : ℝ)) * 1 :=
    mul_le_mul_of_nonneg_left hmin_le (by positivity)
  linarith

/-- `invariantRightUSCPhiSeq` converges uniformly to `invariantRightUSCPhi` on every bounded
interval $[0, b]$. -/
theorem tendstoUniformlyOn_invariantRightUSCPhiSeq_Icc (b : ℝ) :
    TendstoUniformlyOn invariantRightUSCPhiSeq invariantRightUSCPhi atTop (Set.Icc 0 b) :=
  tendstoUniformly_invariantRightUSCPhiSeq.tendstoUniformlyOn

private lemma dist_iterate_invariantGadgetShiftMap_node_base_le {n m : ℕ} (hn : 1 ≤ n)
    (j : Fin (m + 2)) :
    dist (invariantGadgetShiftMap^[n] (.node m j)) .base ≤
      invariantRightUSCPhiSeq n (dist (InvariantGadgetSpace.node m j) .base) := by
  by_cases hgt : m + 1 < (j : ℕ) + n
  · have hbase : invariantGadgetShiftMap^[n] (.node m j) = .base := by
      ext
      simpa [InvariantGadgetSpace.node, InvariantGadgetSpace.base] using
        iterate_gadgetShiftMap_node_of_gt hgt
    rw [hbase, dist_self]
    exact invariantRightUSCPhiSeq_nonneg n _
  · have hj_le : (j : ℕ) ≤ m := by omega
    let δ : ℝ := 1 / (16 * ((m : ℝ) + 1))
    let η : ℝ := 1 / (4 * (n : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_16 : δ ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hη_le_4 : η ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.one_le_cast (α := ℝ).mpr hn])
    have hδ_le_η4 : δ ≤ η / 4 := inv_sixteen_succ_le_quarter hn (by omega)
    have hw_in : dist (InvariantGadgetSpace.node m j) .base = 1 - δ := by
      rw [dist_invariantGadgetSpace_base_right, invariantGadgetWeight_node_of_le hj_le]
    have hmin_eq : min (1 : ℝ) (max (1 - δ) 0) = 1 - δ := by
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    have hrhs : invariantRightUSCPhiSeq n (1 - δ) = (1 - δ - δ ^ 2 / 2) + η * (1 - δ) := by
      rw [invariantRightUSCPhiSeq_of_ne_zero (by omega),
        invariantRightUSCPhi_of_Ico_half_one (by linarith) (by linarith), hmin_eq]
      ring
    rw [hw_in, hrhs, dist_invariantGadgetSpace_base_right]
    have hlhs := invariantGadgetWeight_le_one (invariantGadgetShiftMap^[n] (.node m j))
    nlinarith

/-- Global asymptotic contraction inequality on `InvariantGadgetSpace`: for every $n \in \mathbb{N}$
and all $p, q \in \mathrm{InvariantGadgetSpace}$,
$d(T^{[n]} p, T^{[n]} q) \le \varphi_n(d(p, q))$. -/
theorem dist_iterate_invariantGadgetShiftMap_le (n : ℕ) (p q : InvariantGadgetSpace) :
    dist (invariantGadgetShiftMap^[n] p) (invariantGadgetShiftMap^[n] q) ≤
      invariantRightUSCPhiSeq n (dist p q) := by
  cases n with
  | zero => simp [invariantRightUSCPhiSeq, dist_nonneg]
  | succ k =>
    let n : ℕ := k + 1
    have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le k)
    change dist (invariantGadgetShiftMap^[n] p) (invariantGadgetShiftMap^[n] q) ≤
      invariantRightUSCPhiSeq n (dist p q)
    by_cases hpq : p = q
    · subst hpq
      simp
    · by_cases hTn : invariantGadgetShiftMap^[n] p = invariantGadgetShiftMap^[n] q
      · rw [hTn, dist_self]
        exact invariantRightUSCPhiSeq_nonneg n (dist p q)
      · rcases p with ⟨_ | ⟨m₁, j₁⟩⟩
        · rcases q with ⟨_ | ⟨m₂, j₂⟩⟩
          · exact absurd rfl hpq
          · change dist (invariantGadgetShiftMap^[n] InvariantGadgetSpace.base)
                (invariantGadgetShiftMap^[n] (InvariantGadgetSpace.node m₂ j₂)) ≤
              invariantRightUSCPhiSeq n
                (dist InvariantGadgetSpace.base (InvariantGadgetSpace.node m₂ j₂))
            rw [iterate_invariantGadgetShiftMap_base, dist_comm,
              dist_comm InvariantGadgetSpace.base]
            exact dist_iterate_invariantGadgetShiftMap_node_base_le hn j₂
        · rcases q with ⟨_ | ⟨m₂, j₂⟩⟩
          · change dist (invariantGadgetShiftMap^[n] (InvariantGadgetSpace.node m₁ j₁))
                (invariantGadgetShiftMap^[n] InvariantGadgetSpace.base) ≤
              invariantRightUSCPhiSeq n
                (dist (InvariantGadgetSpace.node m₁ j₁) InvariantGadgetSpace.base)
            rw [iterate_invariantGadgetShiftMap_base]
            exact dist_iterate_invariantGadgetShiftMap_node_base_le hn j₁
          · change dist (invariantGadgetShiftMap^[n] (InvariantGadgetSpace.node m₁ j₁))
                (invariantGadgetShiftMap^[n] (InvariantGadgetSpace.node m₂ j₂)) ≤
              invariantRightUSCPhiSeq n
                (dist (InvariantGadgetSpace.node m₁ j₁) (InvariantGadgetSpace.node m₂ j₂))
            have hdist_in :
                dist (InvariantGadgetSpace.node m₁ j₁) (InvariantGadgetSpace.node m₂ j₂) =
                  invariantGadgetWeight (.node m₁ j₁) +
                    invariantGadgetWeight (.node m₂ j₂) :=
              dist_invariantGadgetSpace_of_ne hpq
            by_cases hbase_or :
                invariantGadgetShiftMap^[n] (.node m₁ j₁) = .base ∨
                  invariantGadgetShiftMap^[n] (.node m₂ j₂) = .base
            · have hlhs_le :
                  dist (invariantGadgetShiftMap^[n] (.node m₁ j₁))
                    (invariantGadgetShiftMap^[n] (.node m₂ j₂)) ≤ 1 := by
                rcases hbase_or with hb1 | hb2
                · rw [hb1, dist_invariantGadgetSpace_base_left]
                  exact invariantGadgetWeight_le_one _
                · rw [hb2, dist_invariantGadgetSpace_base_right]
                  exact invariantGadgetWeight_le_one _
              let s : ℝ := invariantGadgetWeight (.node m₁ j₁) +
                invariantGadgetWeight (.node m₂ j₂)
              have hs_ge : 15 / 8 ≤ s := by
                linarith [fifteen_sixteenths_le_invariantGadgetWeight_node m₁ j₁,
                  fifteen_sixteenths_le_invariantGadgetWeight_node m₂ j₂]
              have hs_le : s ≤ 2 := by
                linarith [invariantGadgetWeight_le_one (.node m₁ j₁),
                  invariantGadgetWeight_le_one (.node m₂ j₂)]
              have hphi_ge : 1 ≤ invariantRightUSCPhi s := by
                rcases lt_or_eq_of_le hs_le with hslt | hseq
                · rw [invariantRightUSCPhi_of_Ico_three_halves_two (by linarith) hslt]
                  nlinarith
                · rw [hseq, invariantRightUSCPhi_of_two_le le_rfl]
                  norm_num
              have hseq_ge : invariantRightUSCPhi s ≤ invariantRightUSCPhiSeq n s := by
                rw [invariantRightUSCPhiSeq_of_ne_zero (by omega)]
                have hmin_nn : 0 ≤ min (1 : ℝ) (max s 0) :=
                  le_min zero_le_one (le_max_right s 0)
                have hterm : 0 ≤ 1 / (4 * (n : ℝ)) * min 1 (max s 0) := by positivity
                linarith
              rw [hdist_in]
              exact hlhs_le.trans (hphi_ge.trans hseq_ge)
            · push Not at hbase_or
              have hle1 : (j₁ : ℕ) + n ≤ m₁ + 1 := by
                by_contra hgt
                refine hbase_or.1 ?_
                ext
                simpa [InvariantGadgetSpace.node, InvariantGadgetSpace.base] using
                  iterate_gadgetShiftMap_node_of_gt (by omega : m₁ + 1 < (j₁ : ℕ) + n)
              have hle2 : (j₂ : ℕ) + n ≤ m₂ + 1 := by
                by_contra hgt
                refine hbase_or.2 ?_
                ext
                simpa [InvariantGadgetSpace.node, InvariantGadgetSpace.base] using
                  iterate_gadgetShiftMap_node_of_gt (by omega : m₂ + 1 < (j₂ : ℕ) + n)
              let δ₁ : ℝ := 1 / (16 * ((m₁ : ℝ) + 1))
              let δ₂ : ℝ := 1 / (16 * ((m₂ : ℝ) + 1))
              let η : ℝ := 1 / (4 * (n : ℝ))
              have hδ1_pos : 0 < δ₁ := by positivity
              have hδ2_pos : 0 < δ₂ := by positivity
              have hη_le_4 : η ≤ 1 / 4 :=
                one_div_le_one_div_of_le (by norm_num)
                  (by linarith [Nat.one_le_cast (α := ℝ).mpr hn])
              have hδ1_le : δ₁ ≤ η / 4 := inv_sixteen_succ_le_quarter hn (by omega)
              have hδ2_le : δ₂ ≤ η / 4 := inv_sixteen_succ_le_quarter hn (by omega)
              let σ : ℝ := δ₁ + δ₂
              have hσ_pos : 0 < σ := by positivity
              have hσ_le_η2 : σ ≤ η / 2 := by linarith
              have hσ_le_8 : σ ≤ 1 / 8 := by linarith
              have hs_eq : invariantGadgetWeight (.node m₁ j₁) +
                  invariantGadgetWeight (.node m₂ j₂) = 2 - σ := by
                rw [invariantGadgetWeight_node_of_le (by omega),
                  invariantGadgetWeight_node_of_le (by omega)]
                dsimp [σ, δ₁, δ₂]
                ring
              have hlhs_le2 :
                  dist (invariantGadgetShiftMap^[n] (.node m₁ j₁))
                    (invariantGadgetShiftMap^[n] (.node m₂ j₂)) ≤ 2 := by
                have hTn' : invariantGadgetShiftMap^[n] (.node m₁ j₁) ≠
                    invariantGadgetShiftMap^[n] (.node m₂ j₂) := hTn
                rw [dist_invariantGadgetSpace_of_ne hTn']
                linarith [invariantGadgetWeight_le_one
                    (invariantGadgetShiftMap^[n] (.node m₁ j₁)),
                  invariantGadgetWeight_le_one
                    (invariantGadgetShiftMap^[n] (.node m₂ j₂))]
              have hmin_eq : min (1 : ℝ) (max (2 - σ) 0) = 1 := by
                rw [max_eq_left (by linarith), min_eq_left (by linarith)]
              have hrhs_eq : invariantRightUSCPhiSeq n (2 - σ) = 2 - σ - σ ^ 2 / 2 + η := by
                rw [invariantRightUSCPhiSeq_of_ne_zero (by omega),
                  invariantRightUSCPhi_of_Ico_three_halves_two (by linarith) (by linarith),
                  hmin_eq]
                ring
              rw [hdist_in, hs_eq, hrhs_eq]
              nlinarith

/-- For every $m \in \mathbb{N}$, the initial chain node `InvariantGadgetSpace.node m 0` belongs
to the open unit ball $B(\mathrm{base}, 1)$, whereas its $(m + 1)$-st iterate lies on the sphere
$d(T^{[m+1]} x, \mathrm{base}) = 1$ outside $B(\mathrm{base}, 1)$. -/
theorem mem_ball_and_iterate_notMem_ball_invariantGadgetShiftMap (m : ℕ) :
    InvariantGadgetSpace.node m ⟨0, Nat.zero_lt_succ (m + 1)⟩ ∈
        Metric.ball InvariantGadgetSpace.base 1 ∧
      invariantGadgetShiftMap^[m + 1]
          (InvariantGadgetSpace.node m ⟨0, Nat.zero_lt_succ (m + 1)⟩) ∉
        Metric.ball InvariantGadgetSpace.base 1 := by
  constructor
  · rw [Metric.mem_ball, dist_invariantGadgetSpace_base_right,
      invariantGadgetWeight_node_of_le (Nat.zero_le m)]
    have hpos : 0 < 1 / (16 * ((m : ℝ) + 1)) := by positivity
    linarith
  · rw [Metric.mem_ball, not_lt]
    have hiter : invariantGadgetShiftMap^[m + 1] (.node m ⟨0, Nat.zero_lt_succ (m + 1)⟩) =
        .node m ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
      ext
      rw [toGadget_iterate_invariantGadgetShiftMap]
      change gadgetShiftMap^[m + 1] (.node m ⟨0, Nat.zero_lt_succ (m + 1)⟩) =
        .node m ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      rw [iterate_gadgetShiftMap_node_of_le (by dsimp; omega)]
      congr 1
      ext
      dsimp
      omega
    rw [hiter, dist_invariantGadgetSpace_base_right,
      invariantGadgetWeight_node_of_gt (by dsimp; omega)]

/-- **Refutation of Eventual Ball Invariance Under Merely Right-USC Control**: on the complete
bounded metric space `InvariantGadgetSpace`, there is no $m \in \mathbb{N}$ such that
$T^{[n]}(B(\mathrm{base}, 1)) \subseteq B(\mathrm{base}, 1)$ for all $n \ge m$. -/
theorem not_exists_eventually_mapsTo_ball_invariantGadgetShiftMap :
    ¬ ∃ m : ℕ, ∀ n ≥ m,
      Set.MapsTo (invariantGadgetShiftMap^[n])
        (Metric.ball InvariantGadgetSpace.base 1)
        (Metric.ball InvariantGadgetSpace.base 1) := by
  rintro ⟨m, hm⟩
  obtain ⟨hx_in, hx_out⟩ := mem_ball_and_iterate_notMem_ball_invariantGadgetShiftMap m
  exact hx_out (hm (m + 1) (by omega) hx_in)

/-- Image-inclusion formulation of `not_exists_eventually_mapsTo_ball_invariantGadgetShiftMap`. -/
theorem not_exists_eventually_image_ball_subset_invariantGadgetShiftMap :
    ¬ ∃ m : ℕ, ∀ n ≥ m,
      invariantGadgetShiftMap^[n] '' Metric.ball InvariantGadgetSpace.base 1 ⊆
        Metric.ball InvariantGadgetSpace.base 1 := by
  rintro ⟨m, hm⟩
  exact not_exists_eventually_mapsTo_ball_invariantGadgetShiftMap
    ⟨m, fun n hn ↦ Set.mapsTo_iff_image_subset.mpr (hm n hn)⟩

/-- **Refutation of the Leader Contraction Conclusion Under Right-USC Asymptotic Control**: despite
satisfying all hypotheses of an asymptotic Kirk contraction with right-continuous limit control on
the complete bounded metric space `InvariantGadgetSpace`, `invariantGadgetShiftMap` is *not* a
Leader contraction. -/
theorem not_isLeaderContraction_invariantGadgetShiftMap :
    ¬ IsLeaderContraction
        (dist : InvariantGadgetSpace → InvariantGadgetSpace → ℝ)
        invariantGadgetShiftMap := by
  intro hL
  obtain ⟨δ, hδ, r, hr1, hr⟩ := hL 1 zero_lt_one
  let m : ℕ := r - 1
  have hmr : m + 1 = r := by omega
  let x : InvariantGadgetSpace := .node m ⟨0, Nat.zero_lt_succ (m + 1)⟩
  obtain ⟨hx_in, hx_out⟩ := mem_ball_and_iterate_notMem_ball_invariantGadgetShiftMap m
  change x ∈ Metric.ball InvariantGadgetSpace.base 1 at hx_in
  change invariantGadgetShiftMap^[m + 1] x ∉ Metric.ball InvariantGadgetSpace.base 1 at hx_out
  rw [Metric.mem_ball] at hx_in hx_out
  have hcontr : dist (invariantGadgetShiftMap^[r] x)
      (invariantGadgetShiftMap^[r] InvariantGadgetSpace.base) < 1 :=
    hr x InvariantGadgetSpace.base (by linarith)
  rw [← hmr, iterate_invariantGadgetShiftMap_base] at hcontr
  exact hx_out hcontr

end Papers.arxiv_2507_05276
