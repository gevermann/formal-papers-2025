module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Martinsson, Raphael Steiner, "Local
   Shearer bound", arXiv:2501.00567, https://arxiv.org/abs/2501.00567. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anders Martinsson and Raphael Steiner,
"Local Shearer bound", arXiv:2501.00567 (v1), https://arxiv.org/abs/2501.00567.
Original paper copyright (c) 2024 Anders Martinsson and Raphael Steiner, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2501_00567/README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.LocalDemand
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2501_00567.ShearerFunction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen

/-!
# Vertex-Weighted Local Shearer Bound

This module formalizes the vertex-weighted local Shearer bound on finite triangle-free simple
graphs: for every finite triangle-free graph $G = (V, E)$ and every strictly positive vertex weight
function $w : V \to (0, \infty)$, there exists a probability distribution on the independent sets of
$G$ covering each vertex $v \in V$ with probability at least $f(w(N_G(v)) / w(v))$, where $f$ is
Shearer's function (`Papers.arxiv_2501_00567.shearerFunc`).

From this main theorem we also record the measurable local-demand coloring formulation and the
vertex-weighted Shearer lower bound on the independence number, together with an explicit witness on
the three-vertex path graph illustrating a sign reversal in an intermediate inequality of the source
proof.

## Main declarations

* `Papers.arxiv_2501_00567.map_val_neighborFinset_deleteClosedNeighborhood`,
  `Papers.arxiv_2501_00567.sum_neighborFinset_deleteClosedNeighborhood`: identification of open
  neighborhoods in $G - \overline{N}_G(x)$ with neighbors in $G$ outside $\overline{N}_G(x)$.
* `Papers.arxiv_2501_00567.weighted_neighborhood_ratio_le`: upper bound on the
  convex-combination argument under the exponentially tilted vertex weights
  $w'(u) = w(u)\exp(\varepsilon w(N_G(u)))$.
* `Papers.arxiv_2501_00567.exists_indepProb_ge_shearerFunc_weighted`: vertex-weighted local
  Shearer bound for independent-set probability distributions on triangle-free graphs.
* `Papers.arxiv_2501_00567.hasDemandColoring_shearerFunc_weighted`: measurable local-demand
  coloring formulation of the vertex-weighted local Shearer bound.
* `Papers.arxiv_2501_00567.exists_isIndepSet_sum_shearerFunc_weighted_le_card`: vertex-weighted
  Shearer lower bound on the cardinality of an independent set.
* `Papers.arxiv_2501_00567.pathGraph_three_proof_step_discrepancy`: concrete witness on
  `pathGraph 3` showing that $x z f'(x) - 2\varepsilon^2 > 0$ can occur under normalized positive
  weights on a triangle-free graph.

## Source correspondence

* `arXiv:2501.00567v1`, Section 2 (`\label{sec:proof}`, `main.tex` lines 249–273, neighborhood ratio
  Claim): `Papers.arxiv_2501_00567.weighted_neighborhood_ratio_le` and
  `Papers.arxiv_2501_00567.sum_neighborFinset_deleteClosedNeighborhood`.
* `arXiv:2501.00567v1`, Section 2 (`\label{sec:proof}`, `main.tex` lines
  193–297): `Papers.arxiv_2501_00567.exists_indepProb_ge_shearerFunc_weighted`, together with
  corollaries `Papers.arxiv_2501_00567.hasDemandColoring_shearerFunc_weighted` and
  `Papers.arxiv_2501_00567.exists_isIndepSet_sum_shearerFunc_weighted_le_card`.

## Formalization Notes

* In `arXiv:2501.00567v1`, Section 2 (`main.tex` lines 286–287), the displayed inequality drops the
  product $-\varepsilon(w(v) + w(N_G(v)))(x z f'(x) - 2\varepsilon^2)$ by annotating
  $x z f'(x) - 2\varepsilon^2 < 0$. When $w(N_G(v)) > w(v)$ (so $x > 1$), both
  $z = \varepsilon(w(v) - w(N_G(v)))$ and $f'(x)$ are negative, making $x z f'(x) > 0$; for small
  $\varepsilon > 0$ this yields $x z f'(x) - 2\varepsilon^2 > 0$ and reverses the strict inequality
  between lines 286 and 287, as witnessed on `pathGraph 3` with uniform weights $w \equiv 1 / 3$ at
  the middle vertex in `Papers.arxiv_2501_00567.pathGraph_three_proof_step_discrepancy`.
  Applying `Papers.arxiv_2501_00567.shearerFunc_step_lower_bound` (which absorbs the cross-term
  into $-3\varepsilon^2$ using $|x f'(x)| < 1$ and $|z| \le \varepsilon$) with
  $\varepsilon = \delta_0 / 6$ and $\delta = \delta_0 - \delta_0^2 / 12$ yields the unmodified
  theorem statement unconditionally.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2501_00567

/-! ### 1. Closed-neighborhood deletion and the tilted-weight neighborhood ratio bound -/

section NeighborhoodRatio

/-- Mapping the open neighborhood of `⟨v, hv⟩` in `G.deleteClosedNeighborhood x` to `V` yields the
neighbors `y` of `v` in `G` satisfying `y ≠ x ∧ ¬ G.Adj x y`. -/
theorem map_val_neighborFinset_deleteClosedNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    [Fintype {u : V // u ∉ G.closedNeighborSet x}] {v : V} (hv : v ∉ G.closedNeighborSet x) :
    ((G.deleteClosedNeighborhood x).neighborFinset ⟨v, hv⟩).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      {y ∈ G.neighborFinset v | y ≠ x ∧ ¬ G.Adj x y} := by
  ext y
  simp only [Finset.mem_map, mem_neighborFinset, deleteClosedNeighborhood_adj,
    Function.Embedding.coeFn_mk, Subtype.exists, mem_closedNeighborSet, not_or, Finset.mem_filter]
  exact ⟨fun ⟨u, hu, hadj, huy⟩ ↦ huy ▸ ⟨hadj, hu⟩, fun ⟨hadj, hy⟩ ↦ ⟨y, hy, hadj, rfl⟩⟩

/-- Summing a vertex function `f : V → M` over the open neighborhood of `⟨v, hv⟩` in
`G.deleteClosedNeighborhood x` equals summing `f` over
`{y ∈ G.neighborFinset v | y ≠ x ∧ ¬ G.Adj x y}`. -/
theorem sum_neighborFinset_deleteClosedNeighborhood {V M : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid M] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    [Fintype {u : V // u ∉ G.closedNeighborSet x}] {v : V} (hv : v ∉ G.closedNeighborSet x)
    (f : V → M) :
    (∑ u ∈ (G.deleteClosedNeighborhood x).neighborFinset ⟨v, hv⟩, f u.1) =
      ∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, f y := by
  rw [← map_val_neighborFinset_deleteClosedNeighborhood G x hv, Finset.sum_map]
  rfl

private lemma closed_neighbor_weight_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ u : V, 0 < w u)
    (hsum : ∑ u : V, w u = 1) (v : V) :
    w v + ∑ y ∈ G.neighborFinset v, w y ≤ 1 := by
  classical
  have hv_notMem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  rw [← Finset.sum_insert hv_notMem, ← hsum]
  exact Finset.sum_le_univ_sum_of_nonneg fun u ↦ (hw u).le

private lemma sum_outside_closedNeighbor_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hsum : ∑ u : V, w u = 1) (v : V) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ v ∧ ¬ G.Adj v x), w x =
      1 - (w v + ∑ y ∈ G.neighborFinset v, w y) := by
  have hv_notMem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  have hcompl : Finset.univ.filter (fun x ↦ x ≠ v ∧ ¬ G.Adj v x) =
      Finset.univ \ insert v (G.neighborFinset v) := by
    ext x
    simp [mem_neighborFinset, not_or]
  rw [hcompl, ← Finset.sum_insert hv_notMem]
  have hadd := Finset.sum_sdiff (s₁ := insert v (G.neighborFinset v)) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := w)
  linarith

/-- For a finite triangle-free graph `G`, normalized positive vertex weights `w : V → ℝ` summing to
`1`, parameter `ε ∈ [0, 1)`, and exponentially tilted weights
`w'(u) = w(u) * exp(ε * ∑ y ∈ G.neighborFinset u, w y)`, the weighted closed-neighborhood deletion
ratio at every vertex `v` is at most
`((∑ y ∈ G.neighborFinset v, w y) / w v) * exp(ε * (w v - ∑ y ∈ G.neighborFinset v, w y))`. -/
theorem weighted_neighborhood_ratio_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ u : V, 0 < w u) (hsum : ∑ u : V, w u = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (v : V) :
    let w' : V → ℝ := fun u ↦ w u * Real.exp (ε * ∑ y ∈ G.neighborFinset u, w y)
    ((1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) +
        ∑ x ∈ Finset.univ.filter (fun x ↦ x ≠ v ∧ ¬ G.Adj v x),
          ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) /
      (w' v * (1 - ε * (w v + ∑ y ∈ G.neighborFinset v, w y))) ≤
      ((∑ y ∈ G.neighborFinset v, w y) / w v) *
        Real.exp (ε * (w v - ∑ y ∈ G.neighborFinset v, w y)) := by
  intro w'
  set W : V → ℝ := fun u ↦ ∑ y ∈ G.neighborFinset u, w y
  set sv : ℝ := w v + W v
  have hw'_pos (u : V) : 0 < w' u := mul_pos (hw u) (Real.exp_pos _)
  have hsv_le : sv ≤ 1 := closed_neighbor_weight_le_one G hw hsum v
  have hsv_pos : 0 < sv :=
    add_pos_of_pos_of_nonneg (hw v) (Finset.sum_nonneg fun u _ ↦ (hw u).le)
  have hden_factor_pos : 0 < 1 - ε * sv := by
    have hmul : ε * sv ≤ ε := mul_le_of_le_one_right hε0 hsv_le
    linarith
  have hden_factor_le_one : 1 - ε * sv ≤ 1 := by
    have hmul : 0 ≤ ε * sv := mul_nonneg hε0 hsv_pos.le
    linarith
  let Fv : Finset V := Finset.univ.filter fun x ↦ x ≠ v ∧ ¬ G.Adj v x
  have hdouble :
      (∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) =
        ∑ y ∈ G.neighborFinset v,
          (∑ x ∈ Fv with y ≠ x ∧ ¬ G.Adj x y, ε * w x) * w' y := by
    calc
      (∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y))
          = ∑ x ∈ Fv, ∑ y ∈ G.neighborFinset v,
              if y ≠ x ∧ ¬ G.Adj x y then ε * w x * w' y else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_filter (s := G.neighborFinset v)]
      _ = ∑ y ∈ G.neighborFinset v, ∑ x ∈ Fv,
            if y ≠ x ∧ ¬ G.Adj x y then ε * w x * w' y else 0 := Finset.sum_comm
      _ = ∑ y ∈ G.neighborFinset v,
            (∑ x ∈ Fv with y ≠ x ∧ ¬ G.Adj x y, ε * w x) * w' y := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_filter (s := Fv)]
  have hnum_eq :
      (1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) +
          ∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) =
        ∑ y ∈ G.neighborFinset v, (1 - ε * W v - ε * W y) * w' y := by
    rw [hdouble, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
    have hfilter_eq :
        Fv.filter (fun x ↦ y ≠ x ∧ ¬ G.Adj x y) =
          Finset.univ \ (G.neighborFinset v ∪ G.neighborFinset y) := by
      ext x
      simp only [Fv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_union, mem_neighborFinset, not_or]
      refine ⟨fun ⟨⟨_, hnvx⟩, _, hnxy⟩ ↦ ⟨hnvx, fun hyx ↦ hnxy hyx.symm⟩, fun ⟨hnvx, hnyx⟩ ↦ ?_⟩
      refine ⟨⟨fun hxv ↦ hnyx (hxv ▸ hvy.symm), hnvx⟩,
        ⟨fun hyx ↦ hnvx (hyx ▸ hvy), fun hxy ↦ hnyx hxy.symm⟩⟩
    have hdisj : Disjoint (G.neighborFinset v) (G.neighborFinset y) := by
      rw [Finset.disjoint_left]
      intro z hzv hzy
      have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp hzv
      have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hzy
      exact (G.is3Clique_triple_iff.mpr ⟨hvy, hvz, hyz⟩).not_cliqueFree hG
    have hsdiff_sum :
        ∑ x ∈ Finset.univ \ (G.neighborFinset v ∪ G.neighborFinset y), w x = 1 - W v - W y := by
      have hadd := Finset.sum_sdiff (s₁ := G.neighborFinset v ∪ G.neighborFinset y)
        (s₂ := Finset.univ) (Finset.subset_univ _) (f := w)
      rw [Finset.sum_union hdisj, hsum] at hadd
      linarith
    rw [hfilter_eq, ← Finset.mul_sum, hsdiff_sum]
    ring
  have hterm_le (y : V) (hy : y ∈ G.neighborFinset v) :
      ((1 - ε * W v - ε * W y) / (1 - ε * sv)) * w' y ≤ w y * Real.exp (ε * w v) := by
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
    have hv_mem_Ny : v ∈ G.neighborFinset y := (G.mem_neighborFinset y v).mpr hvy.symm
    have hwv_le_Wy : w v ≤ W y :=
      Finset.single_le_sum (fun z _ ↦ (hw z).le) hv_mem_Ny
    have hdiff_nonneg : 0 ≤ ε * (W y - w v) := mul_nonneg hε0 (sub_nonneg.mpr hwv_le_Wy)
    have hquot_eq :
        (1 - ε * W v - ε * W y) / (1 - ε * sv) =
          1 - ε * (W y - w v) / (1 - ε * sv) := by
      have hne : 1 - ε * sv ≠ 0 := hden_factor_pos.ne'
      field_simp [hne]
      simp only [sv]
      ring
    have hdiv_ge : ε * (W y - w v) ≤ ε * (W y - w v) / (1 - ε * sv) := by
      rw [le_div_iff₀ hden_factor_pos]
      nlinarith
    have hlin_le : (1 - ε * W v - ε * W y) / (1 - ε * sv) ≤ 1 - ε * (W y - w v) := by
      rw [hquot_eq]
      linarith [hdiv_ge]
    have hexp_le : 1 - ε * (W y - w v) ≤ Real.exp (-(ε * (W y - w v))) := by
      linarith [Real.add_one_le_exp (-(ε * (W y - w v)))]
    calc
      ((1 - ε * W v - ε * W y) / (1 - ε * sv)) * w' y
          ≤ Real.exp (-(ε * (W y - w v))) * w' y :=
            mul_le_mul_of_nonneg_right (hlin_le.trans hexp_le) (hw'_pos y).le
      _ = w y * (Real.exp (-(ε * (W y - w v))) * Real.exp (ε * W y)) := by
            dsimp only [w', W]
            ring
      _ = w y * Real.exp (ε * w v) := by
            rw [← Real.exp_add]
            congr 2
            ring
  rw [hnum_eq, div_le_iff₀ (mul_pos (hw'_pos v) hden_factor_pos)]
  calc
    ∑ y ∈ G.neighborFinset v, (1 - ε * W v - ε * W y) * w' y
        = ∑ y ∈ G.neighborFinset v,
            (((1 - ε * W v - ε * W y) / (1 - ε * sv)) * w' y) * (1 - ε * sv) :=
          Finset.sum_congr rfl fun y _ ↦ by
            have hne : 1 - ε * sv ≠ 0 := hden_factor_pos.ne'
            field_simp [hne]
    _ ≤ ∑ y ∈ G.neighborFinset v, (w y * Real.exp (ε * w v)) * (1 - ε * sv) :=
          Finset.sum_le_sum fun y hy ↦
            mul_le_mul_of_nonneg_right (hterm_le y hy) hden_factor_pos.le
    _ = (W v / w v) * Real.exp (ε * (w v - W v)) * (w' v * (1 - ε * sv)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          dsimp only [w', W]
          have hwv_ne : w v ≠ 0 := (hw v).ne'
          have hexp_ne : Real.exp (ε * ∑ y ∈ G.neighborFinset v, w y) ≠ 0 := (Real.exp_pos _).ne'
          rw [show ε * (w v - ∑ y ∈ G.neighborFinset v, w y) =
            ε * w v - ε * ∑ y ∈ G.neighborFinset v, w y by ring, Real.exp_sub]
          field_simp [hwv_ne, hexp_ne]

end NeighborhoodRatio

/-! ### 2. Inductive proof of the vertex-weighted local Shearer bound -/

section WeightedShearerProof

private noncomputable def pushDist {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β)
    (q : α → ℝ) (b : β) : ℝ :=
  ∑ a : α, if φ a = b then q a else 0

private lemma pushDist_nonneg {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β) {q : α → ℝ}
    (hq : ∀ a, 0 ≤ q a) (b : β) : 0 ≤ pushDist φ q b :=
  Finset.sum_nonneg fun a _ ↦ by split_ifs; exacts [hq a, le_rfl]

private lemma sum_pushDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (φ : α → β)
    (q : α → ℝ) : ∑ b : β, pushDist φ q b = ∑ a : α, q a := by
  dsimp only [pushDist]
  rw [Finset.sum_comm]
  simp

private noncomputable def liftClosedNeighborIndep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) [Fintype {x : V // x ∉ G.closedNeighborSet u}]
    (J : (G.deleteClosedNeighborhood u).indepSets) : G.indepSets :=
  ⟨insert u (J.1.map ⟨Subtype.val, Subtype.val_injective⟩), by
    rw [mem_indepSets_iff]
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe, Subtype.exists] at ha hb
    rcases ha with rfl | ⟨x, hx_notMem, hxJ, rfl⟩
    · rcases hb with rfl | ⟨y, hy_notMem, _, rfl⟩
      · exact hab rfl
      · exact hy_notMem ((G.mem_closedNeighborSet a y).mpr (Or.inr hadj))
    · rcases hb with rfl | ⟨y, hy_notMem, hyJ, rfl⟩
      · exact hx_notMem ((G.mem_closedNeighborSet b x).mpr (Or.inr hadj.symm))
      · have hxy : (⟨x, hx_notMem⟩ : {z : V // z ∉ G.closedNeighborSet u}) ≠ ⟨y, hy_notMem⟩ :=
          Subtype.coe_ne_coe.mp hab
        exact (mem_indepSets_iff.mp J.2) hxJ hyJ hxy hadj⟩

private lemma indepVertexProb_pushDist_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V)
    [Fintype {x : V // x ∉ G.closedNeighborSet u}]
    {q : (G.deleteClosedNeighborhood u).indepSets → ℝ} (hq : ProbabilityTheory.IsProbDist q)
    (v : V) [Decidable (v ∉ G.closedNeighborSet u)] :
    G.indepVertexProb (pushDist (liftClosedNeighborIndep G u) q) v =
      if v = u then 1
      else if hv : v ∉ G.closedNeighborSet u then
        (G.deleteClosedNeighborhood u).indepVertexProb q ⟨v, hv⟩
      else 0 := by
  classical
  have hprob :
      G.indepVertexProb (pushDist (liftClosedNeighborIndep G u) q) v =
        ∑ J : (G.deleteClosedNeighborhood u).indepSets,
          if v ∈ (liftClosedNeighborIndep G u J).1 then q J else 0 := by
    rw [G.indepVertexProb_def]
    dsimp only [pushDist]
    calc
      (∑ I : G.indepSets,
          if v ∈ I.1 then ∑ J : (G.deleteClosedNeighborhood u).indepSets,
            if liftClosedNeighborIndep G u J = I then q J else 0 else 0)
          = ∑ I : G.indepSets, ∑ J : (G.deleteClosedNeighborhood u).indepSets,
              if liftClosedNeighborIndep G u J = I then
                (if v ∈ I.1 then q J else 0) else 0 := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            split_ifs with hvI
            · rfl
            · symm; exact Finset.sum_eq_zero fun _ _ ↦ by simp
      _ = ∑ J : (G.deleteClosedNeighborhood u).indepSets, ∑ I : G.indepSets,
            if liftClosedNeighborIndep G u J = I then
              (if v ∈ I.1 then q J else 0) else 0 := Finset.sum_comm
      _ = ∑ J : (G.deleteClosedNeighborhood u).indepSets,
            if v ∈ (liftClosedNeighborIndep G u J).1 then q J else 0 := by
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            simp
  rw [hprob]
  rcases eq_or_ne v u with rfl | hvu
  · simp only [↓reduceIte]
    have hall (J : (G.deleteClosedNeighborhood v).indepSets) :
        v ∈ (liftClosedNeighborIndep G v J).1 := Finset.mem_insert_self v _
    simp only [hall, ↓reduceIte, hq.sum_eq_one]
  · simp only [hvu, ↓reduceIte]
    by_cases hv : v ∈ G.closedNeighborSet u
    · have hdite :
          (if h : v ∉ G.closedNeighborSet u then
            (G.deleteClosedNeighborhood u).indepVertexProb q ⟨v, h⟩ else 0) = 0 :=
        dite_eq_right_of_eq_false (eq_false (not_not.mpr hv))
      rw [hdite]
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      have hnotMem : v ∉ (liftClosedNeighborIndep G u J).1 := by
        simp only [liftClosedNeighborIndep, Finset.mem_insert, hvu, false_or, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists]
        rintro ⟨x, hx, _, rfl⟩
        exact hx hv
      simp [hnotMem]
    · have hdite :
          (if h : v ∉ G.closedNeighborSet u then
            (G.deleteClosedNeighborhood u).indepVertexProb q ⟨v, h⟩ else 0) =
            (G.deleteClosedNeighborhood u).indepVertexProb q ⟨v, hv⟩ :=
        dite_eq_left_of_eq_true (eq_true hv)
      rw [hdite, (G.deleteClosedNeighborhood u).indepVertexProb_def]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hmem : v ∈ (liftClosedNeighborIndep G u J).1 ↔ ⟨v, hv⟩ ∈ J.1 := by
        simp only [liftClosedNeighborIndep, Finset.mem_insert, hvu, false_or, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨x, hx, hxJ, hxv⟩ ↦
            (Subtype.ext hxv : (⟨x, hx⟩ : {z : V // z ∉ G.closedNeighborSet u}) = ⟨v, hv⟩) ▸ hxJ,
          fun hvJ ↦ ⟨v, hv, hvJ, rfl⟩⟩
      simp only [hmem]

private noncomputable def slackSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Set ℝ :=
  {δ ∈ Set.Icc (0 : ℝ) 1 |
    ∀ w : V → ℝ, (∀ v : V, 0 < w v) →
      ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
        ∀ v : V, shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) - δ ≤
          G.indepVertexProb p v}

private lemma one_mem_slackSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 : ℝ) ∈ slackSet G := by
  classical
  refine ⟨⟨zero_le_one, le_rfl⟩, fun w _ ↦ ?_⟩
  let I₀ : G.indepSets := ⟨∅, G.empty_mem_indepSets⟩
  refine ⟨Pi.single I₀ 1, ProbabilityTheory.isProbDist_pi_single I₀, fun v ↦ ?_⟩
  have hf : shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) - 1 ≤ 0 := by
    linarith [shearerFunc_le_one ((∑ u ∈ G.neighborFinset v, w u) / w v)]
  exact hf.trans (G.indepVertexProb_nonneg
    (ProbabilityTheory.isProbDist_pi_single I₀).nonneg v)

private lemma isCompact_probDistSet {X : Type*} [Fintype X] :
    IsCompact {p : X → ℝ | ProbabilityTheory.IsProbDist p} := by
  have heq : {p : X → ℝ | ProbabilityTheory.IsProbDist p} =
      Set.Icc (0 : X → ℝ) 1 ∩ {p : X → ℝ | ∑ x : X, p x = 1} := by
    ext p
    simp only [Set.mem_ofPred_eq, ProbabilityTheory.isProbDist_iff, Set.mem_inter_iff,
      Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    refine ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨h0, fun x ↦ ?_⟩, h1⟩, fun ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0, h1⟩⟩
    exact (ProbabilityTheory.isProbDist_iff.mpr ⟨h0, h1⟩).le_one x
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

private lemma isCompact_slackSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsCompact (slackSet G) := by
  classical
  let Kw (w : V → ℝ) : Set ℝ :=
    {δ ∈ Set.Icc (0 : ℝ) 1 |
      ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
        ∀ v : V, shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) - δ ≤
          G.indepVertexProb p v}
  have hKw_closed (w : V → ℝ) : IsClosed (Kw w) := by
    let Sw : Set ((G.indepSets → ℝ) × ℝ) :=
      ({p : G.indepSets → ℝ | ProbabilityTheory.IsProbDist p} ×ˢ Set.Icc (0 : ℝ) 1) ∩
        ⋂ v : V, {q : (G.indepSets → ℝ) × ℝ |
          shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) - q.2 ≤
            G.indepVertexProb q.1 v}
    have hcont_prob (v : V) : Continuous (fun q : (G.indepSets → ℝ) × ℝ ↦
        G.indepVertexProb q.1 v) := by
      have hfn : (fun q : (G.indepSets → ℝ) × ℝ ↦ G.indepVertexProb q.1 v) =
          fun q ↦ ∑ I ∈ Finset.univ.filter (fun I : G.indepSets ↦ v ∈ I.1), q.1 I := by
        ext q
        rw [G.indepVertexProb_def q.1 v, Finset.sum_filter]
      rw [hfn]
      fun_prop
    have hSw_compact : IsCompact Sw :=
      (isCompact_probDistSet.prod isCompact_Icc).inter_right <|
        isClosed_iInter fun v ↦ isClosed_le (continuous_const.sub continuous_snd) (hcont_prob v)
    have himg : Prod.snd '' Sw = Kw w := by
      ext δ
      simp only [Sw, Kw, Set.mem_image, Prod.exists, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_ofPred_eq, Set.mem_iInter, exists_eq_right]
      tauto
    rw [← himg]
    exact (hSw_compact.image continuous_snd).isClosed
  have heq : slackSet G =
      Set.Icc (0 : ℝ) 1 ∩ ⋂ w : {w : V → ℝ // ∀ v : V, 0 < w v}, Kw w.1 := by
    ext δ
    simp only [slackSet, Kw, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    refine ⟨fun ⟨hIcc, hall⟩ ↦ ⟨hIcc, fun w hw ↦ ⟨hIcc, hall w hw⟩⟩,
      fun ⟨hIcc, hall⟩ ↦ ⟨hIcc, fun w hw ↦ (hall w hw).2⟩⟩
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_iInter fun w ↦ hKw_closed w.1)

private lemma jensen_shearer_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w w' : V → ℝ}
    (hw : ∀ u : V, 0 < w u) (hsum : ∑ u : V, w u = 1) (hw' : ∀ u : V, 0 < w' u)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (v : V) :
    let sv : ℝ := w v + ∑ y ∈ G.neighborFinset v, w y
    let Fv : Finset V := Finset.univ.filter fun x ↦ x ≠ v ∧ ¬ G.Adj v x
    (1 - ε * sv) *
        shearerFunc
          (((1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) +
              ∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) /
            (w' v * (1 - ε * sv))) ≤
      (1 - ε) * shearerFunc ((∑ y ∈ G.neighborFinset v, w' y) / w' v) +
        ∑ x ∈ Fv, ε * w x *
          shearerFunc
            ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v) := by
  intro sv Fv
  have hsv_le : sv ≤ 1 := closed_neighbor_weight_le_one G hw hsum v
  have hS_pos : 0 < 1 - ε * sv := by
    have hmul : ε * sv ≤ ε := mul_le_of_le_one_right hε0 hsv_le
    linarith
  set S : ℝ := 1 - ε * sv
  have hFv_sum : ∑ x ∈ Fv, w x = 1 - sv := sum_outside_closedNeighbor_eq G hsum v
  let T : Finset (Option V) := insert none (Fv.map ⟨Option.some, Option.some_injective V⟩)
  have hnone_notMem : (none : Option V) ∉ Fv.map ⟨Option.some, Option.some_injective V⟩ := by simp
  let wt : Option V → ℝ
    | none => (1 - ε) / S
    | some x => (ε * w x) / S
  let pt : Option V → ℝ
    | none => (∑ y ∈ G.neighborFinset v, w' y) / w' v
    | some x => (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v
  have hwt_nonneg : ∀ o ∈ T, 0 ≤ wt o := by
    rintro (_ | x) _
    · exact div_nonneg (sub_nonneg.mpr hε1.le) hS_pos.le
    · exact div_nonneg (mul_nonneg hε0 (hw x).le) hS_pos.le
  have hwt_sum : ∑ o ∈ T, wt o = 1 := by
    rw [Finset.sum_insert hnone_notMem, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk, wt]
    rw [← Finset.sum_div, ← add_div, ← Finset.mul_sum, hFv_sum]
    have hnum : (1 - ε) + ε * (1 - sv) = S := by simp only [S]; ring
    rw [hnum, div_self hS_pos.ne']
  have hpt_mem : ∀ o ∈ T, pt o ∈ Set.Ici (0 : ℝ) := by
    rintro (_ | x) _
    · exact div_nonneg (Finset.sum_nonneg fun y _ ↦ (hw' y).le) (hw' v).le
    · exact div_nonneg (Finset.sum_nonneg fun y _ ↦ (hw' y).le) (hw' v).le
  have hjensen := convexOn_shearerFunc.map_sum_le hwt_nonneg hwt_sum hpt_mem
  rw [Finset.sum_insert hnone_notMem, Finset.sum_map,
    Finset.sum_insert hnone_notMem, Finset.sum_map] at hjensen
  dsimp only [Function.Embedding.coeFn_mk, wt, pt, smul_eq_mul] at hjensen
  have harg :
      (1 - ε) / S * ((∑ y ∈ G.neighborFinset v, w' y) / w' v) +
          ∑ x ∈ Fv, ε * w x / S *
            ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v) =
        ((1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) +
            ∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) /
          (w' v * S) := by
    have h1 :
        (1 - ε) / S * ((∑ y ∈ G.neighborFinset v, w' y) / w' v) =
          (1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) / (w' v * S) := by
      rw [div_mul_div_comm, mul_comm S (w' v)]
    have h2 :
        (∑ x ∈ Fv, ε * w x / S *
            ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v)) =
          (∑ x ∈ Fv, ε * w x *
            (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) / (w' v * S) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [div_mul_div_comm, mul_comm S (w' v)]
    rw [h1, h2, add_div]
  rw [harg] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hS_pos.le
  have hrhs :
      S * ((1 - ε) / S * shearerFunc ((∑ y ∈ G.neighborFinset v, w' y) / w' v) +
          ∑ x ∈ Fv, ε * w x / S *
            shearerFunc
              ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v)) =
        (1 - ε) * shearerFunc ((∑ y ∈ G.neighborFinset v, w' y) / w' v) +
          ∑ x ∈ Fv, ε * w x *
            shearerFunc
              ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v) := by
    have hS_ne : S ≠ 0 := hS_pos.ne'
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hS_ne, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hS_ne]
  rwa [hrhs] at hmul

private lemma card_deleteClosedNeighborhood_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) [Fintype {x : V // x ∉ G.closedNeighborSet u}] :
    Fintype.card {x : V // x ∉ G.closedNeighborSet u} < Fintype.card V := by
  classical
  rw [← Finset.card_univ, ← Finset.card_univ (α := V),
    ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
  intro hEq
  have hu_mem : u ∈ (Finset.univ : Finset {x : V // x ∉ G.closedNeighborSet u}).map
      ⟨Subtype.val, Subtype.val_injective⟩ := hEq ▸ Finset.mem_univ u
  obtain ⟨x, _, hxu⟩ := Finset.mem_map.mp hu_mem
  have hx_eq : x.1 = u := hxu
  exact x.2 (hx_eq.symm ▸ G.self_mem_closedNeighborSet u)

private lemma exists_mixed_indepProb_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    {w : V → ℝ} (hw : ∀ u : V, 0 < w u) (hsum : ∑ u : V, w u = 1)
    {ε δ₀ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (h_base : ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
      ∀ v : V,
        shearerFunc
            ((∑ y ∈ G.neighborFinset v,
                w y * Real.exp (ε * ∑ z ∈ G.neighborFinset y, w z)) /
              (w v * Real.exp (ε * ∑ z ∈ G.neighborFinset v, w z))) - δ₀ ≤
          G.indepVertexProb p v)
    (h_ind : ∀ (u : V) [Fintype {x : V // x ∉ G.closedNeighborSet u}],
      ∃ q : (G.deleteClosedNeighborhood u).indepSets → ℝ,
        ProbabilityTheory.IsProbDist q ∧
          ∀ v : {x : V // x ∉ G.closedNeighborSet u},
            shearerFunc
                ((∑ y ∈ (G.deleteClosedNeighborhood u).neighborFinset v,
                    w y.1 * Real.exp (ε * ∑ z ∈ G.neighborFinset y.1, w z)) /
                  (w v.1 * Real.exp (ε * ∑ z ∈ G.neighborFinset v.1, w z))) ≤
              (G.deleteClosedNeighborhood u).indepVertexProb q v) :
    ∃ p' : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p' ∧
      ∀ v : V,
        shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) -
            ((1 - ε) * δ₀ + 3 * ε ^ 2) ≤
          G.indepVertexProb p' v := by
  classical
  let w' : V → ℝ := fun u ↦ w u * Real.exp (ε * ∑ z ∈ G.neighborFinset u, w z)
  have hw' (u : V) : 0 < w' u := mul_pos (hw u) (Real.exp_pos _)
  obtain ⟨p, hp, hp_cov⟩ := h_base
  choose pu hpu hpu_cov using fun u ↦ h_ind u
  let p' : G.indepSets → ℝ := fun I ↦
    (1 - ε) * p I + ε * ∑ u : V, w u * pushDist (liftClosedNeighborIndep G u) (pu u) I
  have hp'_dist : ProbabilityTheory.IsProbDist p' := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun I ↦ ?_, ?_⟩
    · refine add_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le) (hp.nonneg I))
        (mul_nonneg hε0 (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw u).le ?_))
      exact pushDist_nonneg _ (hpu u).nonneg I
    · dsimp only [p']
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one, ← Finset.mul_sum,
        Finset.sum_comm]
      have hinner :
          (∑ x : V, ∑ I : G.indepSets,
              w x * pushDist (liftClosedNeighborIndep G x) (pu x) I) = 1 := by
        calc
          (∑ x : V, ∑ I : G.indepSets,
              w x * pushDist (liftClosedNeighborIndep G x) (pu x) I)
              = ∑ x : V, w x * ∑ I : G.indepSets,
                  pushDist (liftClosedNeighborIndep G x) (pu x) I :=
                Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
          _ = ∑ x : V, w x * 1 :=
                Finset.sum_congr rfl fun x _ ↦ by rw [sum_pushDist, (hpu x).sum_eq_one]
          _ = 1 := by simpa using hsum
      rw [hinner]
      ring
  refine ⟨p', hp'_dist, fun v ↦ ?_⟩
  let indProb : V → ℝ := fun x ↦
    if hv : v ∉ G.closedNeighborSet x then
      (G.deleteClosedNeighborhood x).indepVertexProb (pu x) ⟨v, hv⟩
    else 0
  let Fv : Finset V := Finset.univ.filter fun x ↦ x ≠ v ∧ ¬ G.Adj v x
  have hexpand :
      G.indepVertexProb p' v =
        (1 - ε) * G.indepVertexProb p v + ε * w v + ∑ x ∈ Fv, ε * w x * indProb x := by
    have hlin :
        G.indepVertexProb p' v =
          (1 - ε) * G.indepVertexProb p v +
            ε * ∑ x : V, w x *
              G.indepVertexProb (pushDist (liftClosedNeighborIndep G x) (pu x)) v := by
      rw [G.indepVertexProb_def, G.indepVertexProb_def]
      dsimp only [p']
      have hite (I : G.indepSets) :
          (if v ∈ I.1 then
            (1 - ε) * p I +
              ε * ∑ x : V, w x * pushDist (liftClosedNeighborIndep G x) (pu x) I
          else 0) =
            (1 - ε) * (if v ∈ I.1 then p I else 0) +
              ε * ∑ x : V, w x *
                (if v ∈ I.1 then pushDist (liftClosedNeighborIndep G x) (pu x) I else 0) := by
        split_ifs with hvI
        · rfl
        · simp
      simp_rw [hite]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      congr 2
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.mul_sum, G.indepVertexProb_def]
    have hsplit :
        ∑ x : V, w x * G.indepVertexProb (pushDist (liftClosedNeighborIndep G x) (pu x)) v =
          w v + ∑ x ∈ Fv, w x * indProb x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      congr 1
      · rw [indepVertexProb_pushDist_lift G v (hpu v) v]
        simp
      · rw [← Finset.sum_subset (s₁ := Fv) (s₂ := Finset.univ.erase v)]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxv : v ≠ x := (Finset.mem_filter.mp hx).2.1.symm
          rw [indepVertexProb_pushDist_lift G x (hpu x) v]
          simp only [hxv, ↓reduceIte, indProb]
        · intro x hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
        · intro x hx hnotFv
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hadj_vx : G.Adj v x := by
            by_contra hnvx
            exact hnotFv (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, hnvx⟩)
          have hv_in : ¬ (v ∉ G.closedNeighborSet x) :=
            not_not.mpr ((G.mem_closedNeighborSet x v).mpr (Or.inr hadj_vx.symm))
          rw [indepVertexProb_pushDist_lift G x (hpu x) v]
          simp only [hxv.symm, ↓reduceIte, hv_in, ↓reduceDIte, mul_zero]
    rw [hlin, hsplit, mul_add, Finset.mul_sum]
    rw [← add_assoc]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hind_sum_ge :
      ∑ x ∈ Fv, ε * w x *
          shearerFunc
            ((∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y) / w' v) ≤
        ∑ x ∈ Fv, ε * w x * indProb x := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    obtain ⟨hxv, hnvx⟩ := (Finset.mem_filter.mp hx).2
    have hvx : v ∉ G.closedNeighborSet x := by
      rw [mem_closedNeighborSet, not_or]
      exact ⟨hxv.symm, fun h ↦ hnvx h.symm⟩
    have hcov_x := hpu_cov x ⟨v, hvx⟩
    rw [sum_neighborFinset_deleteClosedNeighborhood G x hvx w'] at hcov_x
    simp only [indProb, hvx]
    exact mul_le_mul_of_nonneg_left hcov_x (mul_nonneg hε0 (hw x).le)
  have hp_mul := mul_le_mul_of_nonneg_left (hp_cov v) (sub_nonneg.mpr hε1.le)
  have hjensen := jensen_shearer_step G hw hsum hw' hε0 hε1 v
  have hratio := weighted_neighborhood_ratio_le hG hw hsum hε0 hε1 v
  set sv : ℝ := w v + ∑ y ∈ G.neighborFinset v, w y
  have hsv_le : sv ≤ 1 := closed_neighbor_weight_le_one G hw hsum v
  have hS_pos : 0 < 1 - ε * sv := by
    have hmul : ε * sv ≤ ε := mul_le_of_le_one_right hε0 hsv_le
    linarith
  have harg_nonneg :
      0 ≤ ((1 - ε) * (∑ y ∈ G.neighborFinset v, w' y) +
          ∑ x ∈ Fv, ε * w x * (∑ y ∈ G.neighborFinset v with y ≠ x ∧ ¬ G.Adj x y, w' y)) /
        (w' v * (1 - ε * sv)) := by
    refine div_nonneg (add_nonneg ?_ ?_) (mul_nonneg (hw' v).le hS_pos.le)
    · exact mul_nonneg (sub_nonneg.mpr hε1.le) (Finset.sum_nonneg fun y _ ↦ (hw' y).le)
    · exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (mul_nonneg hε0 (hw x).le)
        (Finset.sum_nonneg fun y _ ↦ (hw' y).le)
  have hanti := mul_le_mul_of_nonneg_left
    (antitoneOn_shearerFunc harg_nonneg
      (mul_nonneg
        (div_nonneg (Finset.sum_nonneg fun y _ ↦ (hw y).le) (hw v).le)
        (Real.exp_pos _).le) hratio)
    hS_pos.le
  have hstep := shearerFunc_step_lower_bound (hw v)
    (Finset.sum_nonneg fun y _ ↦ (hw y).le) hsv_le hε0 hε1
  linarith

universe u

/-- **Vertex-weighted local Shearer bound**: for every finite triangle-free graph `G` and every
strictly positive vertex weight function `w : V → ℝ`, there exists a probability distribution `p` on
`G.indepSets` such that every vertex `v` belongs to a `p`-random independent set with probability at
least `shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v)`. -/
theorem exists_indepProb_ge_shearerFunc_weighted
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v : V, 0 < w v) :
    ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
      ∀ v : V, shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) ≤
        G.indepVertexProb p v := by
  suffices hind : ∀ (n : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj],
      Fintype.card W = n → H.CliqueFree 3 → ∀ {w : W → ℝ}, (∀ v : W, 0 < w v) →
        ∃ p : H.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
          ∀ v : W, shearerFunc ((∑ u ∈ H.neighborFinset v, w u) / w v) ≤
            H.indepVertexProb p v from
    hind (Fintype.card V) rfl hG hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hn hH w hw
    classical
    rcases eq_or_ne n 0 with rfl | hn0
    · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
      let I₀ : H.indepSets := ⟨∅, H.empty_mem_indepSets⟩
      exact ⟨Pi.single I₀ 1, ProbabilityTheory.isProbDist_pi_single I₀, fun v ↦ isEmptyElim v⟩
    rcases eq_or_ne n 1 with rfl | hn1
    · obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hn
      let I₀ : H.indepSets := ⟨{v₀}, H.singleton_mem_indepSets v₀⟩
      refine ⟨Pi.single I₀ 1, ProbabilityTheory.isProbDist_pi_single I₀, fun v ↦ ?_⟩
      obtain rfl : v = v₀ := hv₀ v
      have hempty : H.neighborFinset v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        exact ((H.mem_neighborFinset v u).mp hu).ne (hv₀ u).symm
      rw [hempty, Finset.sum_empty, zero_div, shearerFunc_zero, H.indepVertexProb_def,
        Finset.sum_eq_single I₀]
      · simp [I₀]
      · intro I _ hne
        simp [Pi.single_eq_of_ne hne]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ I₀))
    have hn2 : 2 ≤ n := by omega
    have : Nonempty W := Fintype.card_pos_iff.mp (by linarith)
    obtain ⟨δ₀, hδ₀_mem, hδ₀_min⟩ :=
      (isCompact_slackSet H).exists_isLeast ⟨1, one_mem_slackSet H⟩
    have hδ₀_zero : δ₀ = 0 := by
      by_contra hne0
      have hδ₀_pos : 0 < δ₀ := lt_of_le_of_ne hδ₀_mem.1.1 (Ne.symm hne0)
      have hδ₀_le_one : δ₀ ≤ 1 := hδ₀_mem.1.2
      let ε : ℝ := δ₀ / 6
      let δ : ℝ := δ₀ - δ₀ ^ 2 / 12
      have hε_pos : 0 < ε := by dsimp [ε]; linarith
      have hε_lt_one : ε < 1 := by dsimp [ε]; linarith
      have hδ_lt_δ₀ : δ < δ₀ := by dsimp [δ]; nlinarith
      have hδ_Icc : δ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩ <;> dsimp [δ] <;> nlinarith
      have hδ_notMem : δ ∉ slackSet H := fun hmem ↦ (hδ₀_min hmem).not_gt hδ_lt_δ₀
      simp only [slackSet, Set.mem_ofPred_eq, hδ_Icc, true_and] at hδ_notMem
      push Not at hδ_notMem
      obtain ⟨w₀, hw₀, hno_dist⟩ := hδ_notMem
      let S₀ : ℝ := ∑ u : W, w₀ u
      have hS₀_pos : 0 < S₀ := Finset.sum_pos (fun u _ ↦ hw₀ u) Finset.univ_nonempty
      let wn : W → ℝ := fun u ↦ w₀ u / S₀
      have hwn_pos (u : W) : 0 < wn u := div_pos (hw₀ u) hS₀_pos
      have hwn_sum : ∑ u : W, wn u = 1 := by
        dsimp only [wn]
        rw [← Finset.sum_div, div_self hS₀_pos.ne']
      have hwn_ratio (v : W) :
          (∑ u ∈ H.neighborFinset v, wn u) / wn v =
            (∑ u ∈ H.neighborFinset v, w₀ u) / w₀ v := by
        dsimp only [wn]
        rw [← Finset.sum_div, div_div_div_cancel_right₀ hS₀_pos.ne']
      obtain ⟨p', hp'_dist, hp'_cov⟩ :=
        exists_mixed_indepProb_ge hH hwn_pos hwn_sum (δ₀ := δ₀) hε_pos.le hε_lt_one
          (hδ₀_mem.2 (fun u ↦ wn u * Real.exp (ε * ∑ z ∈ H.neighborFinset u, wn z))
            fun u ↦ mul_pos (hwn_pos u) (Real.exp_pos _))
          (fun u _ ↦ by
            have hlt : Fintype.card {x : W // x ∉ H.closedNeighborSet u} < n := by
              rw [← hn]
              exact card_deleteClosedNeighborhood_lt H u
            have hH_u : (H.deleteClosedNeighborhood u).CliqueFree 3 :=
              hH.comap (Embedding.induce _).isContained
            exact ih _ hlt rfl hH_u (fun v ↦ mul_pos (hwn_pos v.1) (Real.exp_pos _)))
      obtain ⟨v, hv_viol⟩ := hno_dist p' hp'_dist
      rw [← hwn_ratio v] at hv_viol
      have hδ_eq : (1 - ε) * δ₀ + 3 * ε ^ 2 = δ := by
        dsimp [ε, δ]
        ring
      linarith [hv_viol, hp'_cov v, hδ_eq]
    rw [hδ₀_zero] at hδ₀_mem
    obtain ⟨p, hp, hcov⟩ := hδ₀_mem.2 w hw
    exact ⟨p, hp, fun v ↦ by simpa using hcov v⟩

end WeightedShearerProof

/-! ### 3. Corollaries and proof-step sign-reversal witness -/

section CorollariesAndWitness

/-- **Measurable local-demand coloring version of the vertex-weighted Shearer bound**: every finite
triangle-free graph `G` with strictly positive vertex weights `w : V → ℝ` admits a measurable local
demand coloring assigning each vertex `v` Lebesgue measure at least
`shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v)` in `[0, 1]`. -/
theorem hasDemandColoring_shearerFunc_weighted
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v : V, 0 < w v) :
    G.HasDemandColoring
      (fun v ↦ shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v)) :=
  (G.hasDemandColoring_iff_exists_indepProb _).mpr
    (exists_indepProb_ge_shearerFunc_weighted hG hw)

/-- **Vertex-weighted Shearer independence-number bound**: every finite triangle-free graph `G` with
strictly positive vertex weights `w : V → ℝ` contains an independent set `S ∈ G.indepSets` of
cardinality at least `∑ v : V, shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v)`. -/
theorem exists_isIndepSet_sum_shearerFunc_weighted_le_card
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) {w : V → ℝ} (hw : ∀ v : V, 0 < w v) :
    ∃ S ∈ G.indepSets,
      ∑ v : V, shearerFunc ((∑ u ∈ G.neighborFinset v, w u) / w v) ≤ (S.card : ℝ) := by
  obtain ⟨p, hp, hcov⟩ := exists_indepProb_ge_shearerFunc_weighted hG hw
  obtain ⟨S, hS, hcard⟩ := G.exists_isIndepSet_sum_indepVertexProb_le_card hp
  exact ⟨S, hS, (Finset.sum_le_sum fun v _ ↦ hcov v).trans hcard⟩

/-- Concrete witness on the triangle-free three-vertex path graph `pathGraph 3` with normalized
uniform positive weights `w ≡ 1 / 3` and `ε = 1 / 100 ∈ (0, 1)`: at the degree-two middle vertex
`1 : Fin 3`, one has `x = 2` and `z = -1 / 300`, so
`0 < x * z * deriv shearerFunc x - 2 * ε ^ 2`, and multiplying
`shearerFunc x + x * z * deriv shearerFunc x - 2 * ε ^ 2` by
`1 - ε * (w 1 + ∑ u ∈ (pathGraph 3).neighborFinset 1, w u)` is strictly smaller than dropping the
cross-term involving `x * z * deriv shearerFunc x - 2 * ε ^ 2`. -/
theorem pathGraph_three_proof_step_discrepancy :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let ε : ℝ := 1 / 100
    let x : ℝ := (∑ u ∈ G.neighborFinset 1, w u) / w 1
    let z : ℝ := ε * (w 1 - ∑ u ∈ G.neighborFinset 1, w u)
    2 ≤ Fintype.card (Fin 3) ∧
      G.CliqueFree 3 ∧
      (∀ u : Fin 3, 0 < w u) ∧
      ∑ u : Fin 3, w u = 1 ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < x * z * deriv shearerFunc x - 2 * ε ^ 2 ∧
      (1 - ε * (w 1 + ∑ u ∈ G.neighborFinset 1, w u)) *
          (shearerFunc x + x * z * deriv shearerFunc x - 2 * ε ^ 2) <
        shearerFunc x + x * z * deriv shearerFunc x - 2 * ε ^ 2 -
          ε * (w 1 + ∑ u ∈ G.neighborFinset 1, w u) * shearerFunc x := by
  intro G w ε x z
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hcf : G.CliqueFree 3 := by
    intro s hs
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s hs.card_eq
    have h0 : (0 : Fin 3) ∈ s := hs_univ ▸ Finset.mem_univ 0
    have h2 : (2 : Fin 3) ∈ s := hs_univ ▸ Finset.mem_univ 2
    have hadj02 : G.Adj 0 2 := hs.isClique h0 h2 (by decide)
    exact absurd hadj02 (by decide)
  have hw_pos : ∀ u : Fin 3, 0 < w u := fun _ ↦ by dsimp [w]; norm_num
  have hw_sum : ∑ u : Fin 3, w u = 1 := by dsimp [w]; norm_num [Fin.sum_univ_three]
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [ε]; norm_num
  have hN1 : G.neighborFinset 1 = ({0, 2} : Finset (Fin 3)) := by decide
  have hwN1 : ∑ u ∈ G.neighborFinset 1, w u = 2 / 3 := by
    rw [hN1]
    dsimp [w]
    norm_num
  have hx_eq : x = 2 := by
    dsimp [x]
    rw [hwN1]
    dsimp [w]
    norm_num
  have hz_eq : z = -1 / 300 := by
    dsimp [z, ε]
    rw [hwN1]
    dsimp [w]
    norm_num
  have hf2 : shearerFunc 2 = 2 * Real.log 2 - 1 := by
    rw [shearerFunc_of_pos_of_ne_one (by norm_num) (by norm_num)]
    ring
  have hode2 := shearerFunc_ode (x := (2 : ℝ)) (by norm_num)
  have hdf2 : deriv shearerFunc 2 = 2 - 3 * Real.log 2 := by
    linarith [hode2, hf2]
  have hpos_cross : 0 < x * z * deriv shearerFunc x - 2 * ε ^ 2 := by
    rw [hx_eq, hz_eq, hdf2]
    dsimp [ε]
    linarith [Real.log_two_gt_d9]
  refine ⟨hcard, hcf, hw_pos, hw_sum, hε_mem, hpos_cross, ?_⟩
  have hs1 : w 1 + ∑ u ∈ G.neighborFinset 1, w u = 1 := by
    rw [hwN1]
    dsimp [w]
    norm_num
  rw [hs1]
  nlinarith [hpos_cross, hε_mem.1]

end CorollariesAndWitness

end Papers.arxiv_2501_00567

end
