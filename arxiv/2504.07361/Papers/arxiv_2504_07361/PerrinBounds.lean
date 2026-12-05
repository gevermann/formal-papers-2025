module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi and Chengjie Yu,
   "Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on graphs",
   arXiv:2504.07361 (v1), https://arxiv.org/abs/2504.07361v1.
   Original paper copyright (c) 2025 Yongjie Shi and Chengjie Yu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Papers.arxiv_2504_07361.EigenfunctionOscillation

/-!
# Path Dirichlet Energy Estimates and Perrin's Lower Bounds for Steklov Eigenvalues

This module establishes the path Dirichlet energy inequalities and equality characterizations along
simple paths, proves the general weighted lower bound
$$\sigma_2 \ge \frac{w_0 V_B}{(V_B - m_0)^2 d_B}$$
for connected finite weighted graphs with boundary $(G, B, m, w)$, and derives Perrin's weighted
and unit-weight lower bounds without assuming boundary independence $E(B, B) = \emptyset$.

## Main declarations

- `WeightedBoundaryGraph.sub_sq_div_length_le_sum_sq`,
  `WeightedBoundaryGraph.sub_sq_div_length_eq_sum_sq_iff`,
  `WeightedBoundaryGraph.getVert_eq_add_mul_div_of_step_eq`: Cauchy-Schwarz inequality and
  arithmetic-progression equality criterion along walks.
- `WeightedBoundaryGraph.sum_path_energy_le_inner_differential`,
  `WeightedBoundaryGraph.sum_path_energy_eq_inner_differential_iff`,
  `WeightedBoundaryGraph.minEdgeWeight_mul_sum_sq_le_sum_path_energy`,
  `WeightedBoundaryGraph.minEdgeWeight_mul_sum_sq_eq_sum_path_energy_iff`: path energy restriction,
  minimum edge-weight bound, and equality criteria.
- `WeightedBoundaryGraph.general_bound_chain`,
  `WeightedBoundaryGraph.perrin_general_lower_bound`,
  `WeightedBoundaryGraph.perrin_general_lower_bound_ennreal`: general weighted lower bound in
  $\mathbb{R}$ and $[0, \infty]$.
- `WeightedBoundaryGraph.perrin_weak_bound_lt_general_bound`,
  `WeightedBoundaryGraph.perrin_weighted_strict_lower_bound`,
  `WeightedBoundaryGraph.perrin_weighted_lower_bound`,
  `WeightedBoundaryGraph.perrin_general_bound_of_isUnitWeight`,
  `WeightedBoundaryGraph.perrin_unit_lower_bound`,
  `perrin_unitBoundaryGraph_lower_bound`: strict comparison with Perrin's weighted bound and
  specialization to unit-weight graphs.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.07361v1`):
- `\label{thm-Pe-1}` and `\label{eq-Pe-1}` (`lines 127–137`):
  `perrin_general_bound_of_isUnitWeight`, `perrin_unit_lower_bound`,
  `perrin_unitBoundaryGraph_lower_bound`.
- `\label{thm-Pe-2}` and `\label{eq-Pe-2}` (`lines 139–148`): `perrin_weak_bound_lt_general_bound`,
  `perrin_weighted_strict_lower_bound`, `perrin_weighted_lower_bound`.
- `\label{thm-Pe-g}`, and `\label{eq-sigma}` (`lines 152–158`, `297–311`):
  `sub_sq_div_length_le_sum_sq`, `sum_path_energy_le_inner_differential`,
  `minEdgeWeight_mul_sum_sq_le_sum_path_energy`, `general_bound_chain`,
  `perrin_general_lower_bound`, `perrin_general_lower_bound_ennreal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace
attribute [local instance] Classical.propDecidable

namespace Papers.arxiv_2504_07361

open SimpleGraph

namespace WeightedBoundaryGraph

/-! ### 1. Path Dirichlet Energy Chain and Equality Criteria -/

section WalkCauchySchwarz

variable {V : Type*}

private noncomputable def edgeEnergy (W : WeightedBoundaryGraph V) (u : W.ZeroForms)
    (e : W.graph.edgeSet) : ℝ :=
  Sym2.lift ⟨fun x y ↦ (u x - u y) ^ 2, fun x y ↦ by dsimp only; ring⟩ e.1 * W.edgeWeight e

private lemma edgeEnergy_nonneg (W : WeightedBoundaryGraph V) (u : W.ZeroForms)
    (e : W.graph.edgeSet) : 0 ≤ W.edgeEnergy u e := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ x y =>
    change 0 ≤ (u x - u y) ^ 2 * W.edgeWeight ⟨s(x, y), hs⟩
    exact mul_nonneg (sq_nonneg _) (W.edgeWeight_pos _).le

private lemma edgeEnergy_eq_zero_iff {W : WeightedBoundaryGraph V} {u : W.ZeroForms}
    {x y : V} (hadj : W.graph.Adj x y) :
    W.edgeEnergy u ⟨s(x, y), W.graph.mem_edgeSet.mpr hadj⟩ = 0 ↔ u x = u y := by
  change (u x - u y) ^ 2 * W.edgeWeight ⟨s(x, y), W.graph.mem_edgeSet.mpr hadj⟩ = 0 ↔ u x = u y
  rw [mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by rw [h, sub_self, zero_pow (by decide)])⟩
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h.resolve_right (W.edgeWeight_pos _).ne'))

private lemma sum_walk_steps_eq_sub {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (u : V → ℝ) :
    ∑ i : Fin p.length, (u (p.getVert i.succ) - u (p.getVert i.castSucc)) = u b - u a := by
  have hrange : ∀ n : ℕ,
      ∑ i : Fin n, (u (p.getVert i.succ) - u (p.getVert i.castSucc)) =
        u (p.getVert n) - u (p.getVert 0) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hcast :
          (∑ j : Fin m, (u (p.getVert j.castSucc.succ) - u (p.getVert j.castSucc.castSucc))) =
            ∑ j : Fin m, (u (p.getVert j.succ) - u (p.getVert j.castSucc)) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [hcast, ih]
      simp only [Fin.val_succ, Fin.val_last, Fin.val_castSucc]
      ring
  rw [hrange p.length, Walk.getVert_length, Walk.getVert_zero]

private lemma sum_sq_sub_mean_walk {G : SimpleGraph V} {a b : V} (hab : a ≠ b) (p : G.Walk a b)
    (u : V → ℝ) :
    ∑ i : Fin p.length,
        (u (p.getVert i.succ) - u (p.getVert i.castSucc) - (u b - u a) / (p.length : ℝ)) ^ 2 =
      (∑ i : Fin p.length, (u (p.getVert i.succ) - u (p.getVert i.castSucc)) ^ 2) -
        (u b - u a) ^ 2 / (p.length : ℝ) := by
  have hlen_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp fun hn ↦ hab hn.eq
  have hL_ne : (p.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen_pos.ne'
  let d : Fin p.length → ℝ := fun i ↦ u (p.getVert i.succ) - u (p.getVert i.castSucc)
  have hsum_d : ∑ i : Fin p.length, d i = u b - u a := sum_walk_steps_eq_sub p u
  have hexp : ∀ i : Fin p.length,
      (d i - (u b - u a) / (p.length : ℝ)) ^ 2 =
        d i ^ 2 - 2 * ((u b - u a) / (p.length : ℝ)) * d i +
          ((u b - u a) / (p.length : ℝ)) ^ 2 := fun _ ↦ by ring
  change (∑ i : Fin p.length, (d i - (u b - u a) / (p.length : ℝ)) ^ 2) =
    (∑ i : Fin p.length, d i ^ 2) - (u b - u a) ^ 2 / (p.length : ℝ)
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_d]
  field_simp
  ring

/-- Cauchy-Schwarz inequality along any walk $p$ between distinct vertices $a \neq b$:
$(u(b) - u(a))^2 / |p| \le \sum_{i = 0}^{|p| - 1} (u(v_{i + 1}) - u(v_i))^2$. -/
theorem sub_sq_div_length_le_sum_sq (W : WeightedBoundaryGraph V) {a b : V} (hab : a ≠ b)
    (p : W.graph.Walk a b) (u : W.ZeroForms) :
    (u b - u a) ^ 2 / (p.length : ℝ) ≤
      ∑ i : Fin p.length, (u (p.getVert i.succ) - u (p.getVert i.castSucc)) ^ 2 := by
  have hident := sum_sq_sub_mean_walk hab p u
  have hnn :
      0 ≤ ∑ i : Fin p.length,
        (u (p.getVert i.succ) - u (p.getVert i.castSucc) - (u b - u a) / (p.length : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Equality holds in Cauchy-Schwarz along a walk $p$ between distinct vertices $a \neq b$ if and
only if every step increment equals $(u(b) - u(a)) / |p|$. -/
theorem sub_sq_div_length_eq_sum_sq_iff (W : WeightedBoundaryGraph V) {a b : V} (hab : a ≠ b)
    (p : W.graph.Walk a b) (u : W.ZeroForms) :
    (u b - u a) ^ 2 / (p.length : ℝ) =
        ∑ i : Fin p.length, (u (p.getVert i.succ) - u (p.getVert i.castSucc)) ^ 2 ↔
      ∀ i : Fin p.length,
        u (p.getVert i.succ) - u (p.getVert i.castSucc) = (u b - u a) / (p.length : ℝ) := by
  have hident := sum_sq_sub_mean_walk hab p u
  refine ⟨fun heq i ↦ ?_, fun hstep ↦ ?_⟩
  · have hzero : ∑ j : Fin p.length,
        (u (p.getVert j.succ) - u (p.getVert j.castSucc) - (u b - u a) / (p.length : ℝ)) ^ 2 = 0 :=
      by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero i
      (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  · have hzero : ∑ j : Fin p.length,
        (u (p.getVert j.succ) - u (p.getVert j.castSucc) - (u b - u a) / (p.length : ℝ)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hstep j, sub_self, zero_pow (by decide)]
    linarith

/-- If $u$ has constant step increment $(u(b) - u(a)) / |p|$ along a walk $p$ from $a$ to $b$, then
$u(v_k) = u(a) + k (u(b) - u(a)) / |p|$ is an arithmetic progression for $0 \le k \le |p|$. -/
theorem getVert_eq_add_mul_div_of_step_eq (W : WeightedBoundaryGraph V) {a b : V}
    (p : W.graph.Walk a b) (u : W.ZeroForms)
    (hstep : ∀ i : Fin p.length,
      u (p.getVert i.succ) - u (p.getVert i.castSucc) = (u b - u a) / (p.length : ℝ))
    {k : ℕ} (hk : k ≤ p.length) :
    u (p.getVert k) = u a + (k : ℝ) * (u b - u a) / (p.length : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < p.length := Nat.lt_of_succ_le hk
    have hdiff := hstep ⟨m, hm_lt⟩
    simp only [Fin.val_succ, Fin.val_castSucc] at hdiff
    have ihm := ih hm_lt.le
    calc
      u (p.getVert (m + 1))
        = u (p.getVert m) + (u (p.getVert (m + 1)) - u (p.getVert m)) := by ring
      _ = u a + (m : ℝ) * (u b - u a) / (p.length : ℝ) + (u b - u a) / (p.length : ℝ) := by
          rw [hdiff, ihm]
      _ = u a + ((m + 1 : ℕ) : ℝ) * (u b - u a) / (p.length : ℝ) := by push_cast; ring

end WalkCauchySchwarz

section PathEnergyFinite

variable {V : Type*} [Finite V]

private lemma sum_path_energy_eq_filter_edgeSet_aux {U : Type*} (W : WeightedBoundaryGraph U)
    [Fintype W.graph.edgeSet] {a b : U} {p : W.graph.Walk a b} (hp : p.IsPath) (u : W.ZeroForms) :
    ∑ i : Fin p.length,
        (u (p.getVert i.succ) - u (p.getVert i.castSucc)) ^ 2 *
          W.weight (p.getVert i.castSucc) (p.getVert i.succ) =
      ∑ e ∈ (Finset.univ : Finset W.graph.edgeSet).filter (fun e ↦ e.1 ∈ p.toSubgraph.edgeSet),
        W.edgeEnergy u e := by
  induction p with
  | nil => simp [Walk.toSubgraph]
  | @cons a w b hadj p' ih =>
    obtain ⟨hp', ha_not⟩ := (Walk.cons_isPath_iff hadj p').mp hp
    let e₀ : W.graph.edgeSet := ⟨s(a, w), W.graph.mem_edgeSet.mpr hadj⟩
    have he₀_not : e₀.1 ∉ p'.toSubgraph.edgeSet := fun he ↦
      ha_not ((Walk.mem_verts_toSubgraph p').mp
        (p'.toSubgraph.edge_vert (Subgraph.mem_edgeSet.mp he)))
    have hflt :
        (Finset.univ : Finset W.graph.edgeSet).filter
            (fun e ↦ e.1 ∈ (Walk.cons hadj p').toSubgraph.edgeSet) =
          insert e₀
            ((Finset.univ : Finset W.graph.edgeSet).filter
              (fun e ↦ e.1 ∈ p'.toSubgraph.edgeSet)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Walk.edgeSet_toSubgraph,
        Walk.edgeSet_cons, Set.mem_insert_iff, Finset.mem_insert, Subtype.ext_iff, e₀]
    have he₀_not_flt :
        e₀ ∉ (Finset.univ : Finset W.graph.edgeSet).filter
          (fun e ↦ e.1 ∈ p'.toSubgraph.edgeSet) :=
      Finset.mem_filter.not.mpr fun h ↦ he₀_not h.2
    rw [Walk.length_cons, Fin.sum_univ_succ, hflt, Finset.sum_insert he₀_not_flt, ← ih hp']
    have hhead :
        (u ((Walk.cons hadj p').getVert ((0 : Fin (p'.length + 1)).succ)) -
            u ((Walk.cons hadj p').getVert ((0 : Fin (p'.length + 1)).castSucc))) ^ 2 *
          W.weight ((Walk.cons hadj p').getVert ((0 : Fin (p'.length + 1)).castSucc))
            ((Walk.cons hadj p').getVert ((0 : Fin (p'.length + 1)).succ)) =
        W.edgeEnergy u e₀ := by
      simp only [Fin.val_succ, Fin.val_zero, Fin.val_castSucc, Walk.getVert_cons_succ,
        Walk.getVert_zero, W.weight_of_adj hadj]
      change (u w - u a) ^ 2 * W.edgeWeight e₀ = (u a - u w) ^ 2 * W.edgeWeight e₀
      ring
    have htail :
        (∑ j : Fin p'.length,
          (u ((Walk.cons hadj p').getVert j.succ.succ) -
              u ((Walk.cons hadj p').getVert j.succ.castSucc)) ^ 2 *
            W.weight ((Walk.cons hadj p').getVert j.succ.castSucc)
              ((Walk.cons hadj p').getVert j.succ.succ)) =
        ∑ j : Fin p'.length,
          (u (p'.getVert j.succ) - u (p'.getVert j.castSucc)) ^ 2 *
            W.weight (p'.getVert j.castSucc) (p'.getVert j.succ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [Fin.val_succ, Fin.val_castSucc, Walk.getVert_cons_succ]
    rw [hhead, htail]

/-- Along any simple path $p$ in $G$, the weighted step-energy sum is bounded above by the full
Dirichlet energy $\langle du, du \rangle$. -/
theorem sum_path_energy_le_inner_differential (W : WeightedBoundaryGraph V)
    {a b : V} {p : W.graph.Walk a b} (hp : p.IsPath) (u : W.ZeroForms) :
    ∑ i : Fin p.length,
        (u (p.getVert i.succ) - u (p.getVert i.castSucc)) ^ 2 *
          W.weight (p.getVert i.castSucc) (p.getVert i.succ) ≤
      ⟪W.differential u, W.differential u⟫_ℝ := by
  let _ : Fintype W.graph.edgeSet := Fintype.ofFinite W.graph.edgeSet
  rw [sum_path_energy_eq_filter_edgeSet_aux W hp u, W.inner_differential_self_eq_finsum_edgeSet u,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_le_univ_sum_of_nonneg fun e ↦ W.edgeEnergy_nonneg u e

/-- Along a simple path $p$ in $G$, the path Dirichlet energy equals the full Dirichlet energy
$\langle du, du \rangle$ if and only if $u$ is constant across every edge of $G$ outside $E(p)$. -/
theorem sum_path_energy_eq_inner_differential_iff (W : WeightedBoundaryGraph V)
    {a b : V} {p : W.graph.Walk a b} (hp : p.IsPath) (u : W.ZeroForms) :
    ∑ i : Fin p.length,
        (u (p.getVert i.succ) - u (p.getVert i.castSucc)) ^ 2 *
          W.weight (p.getVert i.castSucc) (p.getVert i.succ) =
        ⟪W.differential u, W.differential u⟫_ℝ ↔
      ∀ ⦃x y : V⦄, W.graph.Adj x y → s(x, y) ∉ p.toSubgraph.edgeSet → u x = u y := by
  let _ : Fintype W.graph.edgeSet := Fintype.ofFinite W.graph.edgeSet
  rw [sum_path_energy_eq_filter_edgeSet_aux W hp u, W.inner_differential_self_eq_finsum_edgeSet u,
    finsum_eq_sum_of_fintype]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset W.graph.edgeSet)
    (fun e : W.graph.edgeSet ↦ e.1 ∈ p.toSubgraph.edgeSet) (W.edgeEnergy u)
  change (∑ e ∈ Finset.univ.filter (fun e : W.graph.edgeSet ↦ e.1 ∈ p.toSubgraph.edgeSet),
      W.edgeEnergy u e) = ∑ e : W.graph.edgeSet, W.edgeEnergy u e ↔ _
  refine ⟨fun heq x y hadj hnot ↦ ?_, fun hconst ↦ ?_⟩
  · have hrest : ∑ e ∈ Finset.univ.filter (fun e : W.graph.edgeSet ↦ e.1 ∉ p.toSubgraph.edgeSet),
        W.edgeEnergy u e = 0 := by linarith
    let e : W.graph.edgeSet := ⟨s(x, y), W.graph.mem_edgeSet.mpr hadj⟩
    have he_zero := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ W.edgeEnergy_nonneg u e').mp hrest
      e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnot⟩)
    exact (edgeEnergy_eq_zero_iff hadj).mp he_zero
  · have hrest : ∑ e ∈ Finset.univ.filter (fun e : W.graph.edgeSet ↦ e.1 ∉ p.toSubgraph.edgeSet),
        W.edgeEnergy u e = 0 := by
      refine Finset.sum_eq_zero fun ⟨s, hs⟩ hmem ↦ ?_
      have hnot : s ∉ p.toSubgraph.edgeSet := (Finset.mem_filter.mp hmem).2
      induction s using Sym2.ind with
      | _ x y =>
        have hadj : W.graph.Adj x y := W.graph.mem_edgeSet.mp hs
        exact (edgeEnergy_eq_zero_iff hadj).mpr (hconst hadj hnot)
    linarith

/-- Lower bound on the weighted step-energy sum along any walk $p$ by the minimum edge weight
$w_0$:
$w_0 \sum_{i = 0}^{|p| - 1} (u(v_{i + 1}) - u(v_i))^2 \le
\sum_{i = 0}^{|p| - 1} (u(v_{i + 1}) - u(v_i))^2 w_{v_i v_{i + 1}}$. -/
theorem minEdgeWeight_mul_sum_sq_le_sum_path_energy (W : WeightedBoundaryGraph V)
    {a b : V} (p : W.graph.Walk a b) (u : W.ZeroForms) :
    W.minEdgeWeight *
        ∑ i : Fin p.length, (u (p.getVert i.succ) - u (p.getVert i.castSucc)) ^ 2 ≤
      ∑ i : Fin p.length,
        (u (p.getVert i.succ) - u (p.getVert i.castSucc)) ^ 2 *
          W.weight (p.getVert i.castSucc) (p.getVert i.succ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hadj : W.graph.Adj (p.getVert i.castSucc) (p.getVert i.succ) :=
    p.toSubgraph.adj_sub (p.toSubgraph_adj_getVert i.2)
  have hmul := mul_le_mul_of_nonneg_left (W.minEdgeWeight_le_weight_of_adj hadj)
    (sq_nonneg (u (p.getVert i.succ) - u (p.getVert i.castSucc)))
  linarith

/-- When all consecutive vertex values along a walk $p$ are distinct, equality holds in
`minEdgeWeight_mul_sum_sq_le_sum_path_energy` if and only if every edge along $p$ has weight
$w_0$. -/
theorem minEdgeWeight_mul_sum_sq_eq_sum_path_energy_iff (W : WeightedBoundaryGraph V)
    {a b : V} (p : W.graph.Walk a b) (u : W.ZeroForms)
    (hstep : ∀ i : Fin p.length, u (p.getVert i.succ) ≠ u (p.getVert i.castSucc)) :
    W.minEdgeWeight *
        ∑ i : Fin p.length, (u (p.getVert i.succ) - u (p.getVert i.castSucc)) ^ 2 =
      ∑ i : Fin p.length,
        (u (p.getVert i.succ) - u (p.getVert i.castSucc)) ^ 2 *
          W.weight (p.getVert i.castSucc) (p.getVert i.succ) ↔
      ∀ i : Fin p.length,
        W.weight (p.getVert i.castSucc) (p.getVert i.succ) = W.minEdgeWeight := by
  refine ⟨fun heq i ↦ ?_, fun hweights ↦ ?_⟩
  · have hdiff :
        ∑ j : Fin p.length,
          (u (p.getVert j.succ) - u (p.getVert j.castSucc)) ^ 2 *
            (W.weight (p.getVert j.castSucc) (p.getVert j.succ) - W.minEdgeWeight) = 0 := by
      have hrew :
          (∑ j : Fin p.length,
              (u (p.getVert j.succ) - u (p.getVert j.castSucc)) ^ 2 *
                (W.weight (p.getVert j.castSucc) (p.getVert j.succ) - W.minEdgeWeight)) =
            (∑ j : Fin p.length,
                (u (p.getVert j.succ) - u (p.getVert j.castSucc)) ^ 2 *
                  W.weight (p.getVert j.castSucc) (p.getVert j.succ)) -
              W.minEdgeWeight *
                ∑ j : Fin p.length, (u (p.getVert j.succ) - u (p.getVert j.castSucc)) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin p.length)),
        0 ≤ (u (p.getVert j.succ) - u (p.getVert j.castSucc)) ^ 2 *
          (W.weight (p.getVert j.castSucc) (p.getVert j.succ) - W.minEdgeWeight) := fun j _ ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
        (W.minEdgeWeight_le_weight_of_adj (p.toSubgraph.adj_sub (p.toSubgraph_adj_getVert j.2))))
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff i (Finset.mem_univ i)
    have hsq_ne := pow_ne_zero 2 (sub_ne_zero.mpr (hstep i))
    linarith [(mul_eq_zero.mp hi).resolve_left hsq_ne]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hweights i, mul_comm]

/-- Distinctness $x_0 \neq x_1$ of the minimum and maximum boundary vertices of a unit-norm
zero-mean boundary function when $|B| \ge 2$. -/
theorem ne_of_signed_extrema (W : WeightedBoundaryGraph V) (hB : 2 ≤ W.boundary.ncard)
    {f : W.BoundarySpace} (horth : ⟪f, W.constBoundary 1⟫_ℝ = 0) (hnorm : ⟪f, f⟫_ℝ = 1)
    {x₁ x₀ : W.boundary} (hx₁_max : ∀ x : W.boundary, |f x| ≤ f x₁)
    (hx₀_min : ∀ x : W.boundary, f x₀ ≤ f x) :
    x₀.1 ≠ x₁.1 := fun hval ↦ by
  let _ : Fintype V := Fintype.ofFinite V
  have hVB_pos : 0 < W.boundaryVolume := W.boundaryVolume_pos_of_nonempty ⟨x₁.1, x₁.2⟩
  have hsub_pos : 0 < W.boundaryVolume - W.minBoundaryMeasure :=
    W.boundaryVolume_sub_minBoundaryMeasure_pos hB
  have hosc := W.sqrt_boundaryVolume_div_le_sub hB horth hnorm hx₁_max hx₀_min
  have hpos : 0 < √W.boundaryVolume / (W.boundaryVolume - W.minBoundaryMeasure) :=
    div_pos (Real.sqrt_pos.mpr hVB_pos) hsub_pos
  rw [Subtype.ext hval, sub_self] at hosc
  linarith

end PathEnergyFinite

/-! ### 2. General Weighted Lower Bound and Comparison with Perrin's Bounds -/

section LowerBounds

variable {V : Type*} [Fintype V]

/-- Coercion of the general weighted Steklov lower bound into `ℝ≥0∞` when $|B| \ge 2$. -/
theorem ofReal_general_bound (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) :
    ENNReal.ofReal
        (W.minEdgeWeight * W.boundaryVolume /
          ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ))) =
      ENNReal.ofReal W.minEdgeWeight * ENNReal.ofReal W.boundaryVolume /
        (ENNReal.ofReal (W.boundaryVolume - W.minBoundaryMeasure) ^ 2 *
          (W.boundaryDiam : ℝ≥0∞)) := by
  have hw₀ : 0 < W.minEdgeWeight :=
    W.minEdgeWeight_pos (W.edgeSet_nonempty_of_connected_of_two_le_ncard hconn hB)
  have hsub : 0 < W.boundaryVolume - W.minBoundaryMeasure :=
    W.boundaryVolume_sub_minBoundaryMeasure_pos hB
  have hd : 0 < (W.boundaryDiam : ℝ) := Nat.cast_pos.mpr (W.boundaryDiam_pos hconn hB)
  have hden_pos : 0 < (W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ) :=
    mul_pos (sq_pos_of_pos hsub) hd
  rw [ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_mul hw₀.le,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hsub.le 2, ENNReal.ofReal_natCast]

/-- Five-step Dirichlet energy lower-bound chain along a shortest path $p$ connecting the boundary
minimum $x_0$ and maximum $x_1$ of a unit-norm zero-mean boundary function $f$. -/
theorem general_bound_chain (W : WeightedBoundaryGraph V) (hconn : W.graph.Connected)
    (hB : 2 ≤ W.boundary.ncard) {f : W.BoundarySpace} (horth : ⟪f, W.constBoundary 1⟫_ℝ = 0)
    (hnorm : ⟪f, f⟫_ℝ = 1) {x₁ x₀ : W.boundary} (hx₁_max : ∀ x : W.boundary, |f x| ≤ f x₁)
    (hx₀_min : ∀ x : W.boundary, f x₀ ≤ f x) {p : W.graph.Walk x₀.1 x₁.1} (hp : p.IsPath)
    (hp_len : p.length = W.graph.dist x₀.1 x₁.1) :
    W.minEdgeWeight * W.boundaryVolume /
        ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ)) ≤
      W.minEdgeWeight * ((f x₁ - f x₀) ^ 2 / (W.boundaryDiam : ℝ)) ∧
    W.minEdgeWeight * ((f x₁ - f x₀) ^ 2 / (W.boundaryDiam : ℝ)) ≤
      W.minEdgeWeight * ((f x₁ - f x₀) ^ 2 / (p.length : ℝ)) ∧
    W.minEdgeWeight * ((f x₁ - f x₀) ^ 2 / (p.length : ℝ)) ≤
      W.minEdgeWeight *
        ∑ i : Fin p.length,
          (W.harmonicExtension hconn f (p.getVert i.succ) -
            W.harmonicExtension hconn f (p.getVert i.castSucc)) ^ 2 ∧
    W.minEdgeWeight *
        ∑ i : Fin p.length,
          (W.harmonicExtension hconn f (p.getVert i.succ) -
            W.harmonicExtension hconn f (p.getVert i.castSucc)) ^ 2 ≤
      ∑ i : Fin p.length,
        (W.harmonicExtension hconn f (p.getVert i.succ) -
            W.harmonicExtension hconn f (p.getVert i.castSucc)) ^ 2 *
          W.weight (p.getVert i.castSucc) (p.getVert i.succ) ∧
    ∑ i : Fin p.length,
        (W.harmonicExtension hconn f (p.getVert i.succ) -
            W.harmonicExtension hconn f (p.getVert i.castSucc)) ^ 2 *
          W.weight (p.getVert i.castSucc) (p.getVert i.succ) ≤
      ⟪W.differential (W.harmonicExtension hconn f),
        W.differential (W.harmonicExtension hconn f)⟫_ℝ := by
  have hVB_pos : 0 < W.boundaryVolume := W.boundaryVolume_pos_of_nonempty ⟨x₁.1, x₁.2⟩
  have hsub_pos : 0 < W.boundaryVolume - W.minBoundaryMeasure :=
    W.boundaryVolume_sub_minBoundaryMeasure_pos hB
  have hw₀_pos : 0 < W.minEdgeWeight :=
    W.minEdgeWeight_pos (W.edgeSet_nonempty_of_connected_of_two_le_ncard hconn hB)
  have hosc := W.sqrt_boundaryVolume_div_le_sub hB horth hnorm hx₁_max hx₀_min
  have hosc_pos : 0 < √W.boundaryVolume / (W.boundaryVolume - W.minBoundaryMeasure) :=
    div_pos (Real.sqrt_pos.mpr hVB_pos) hsub_pos
  have hx₀₁_ne := W.ne_of_signed_extrema hB horth hnorm hx₁_max hx₀_min
  have hlen_pos : 0 < (p.length : ℝ) :=
    Nat.cast_pos.mpr (Walk.not_nil_iff_lt_length.mp fun hn ↦ hx₀₁_ne hn.eq)
  have hlen_le_diam : (p.length : ℝ) ≤ (W.boundaryDiam : ℝ) :=
    Nat.cast_le.mpr (hp_len.le.trans (W.dist_le_boundaryDiam x₀.2 x₁.2))
  let u := W.harmonicExtension hconn f
  refine ⟨?_, ?_, ?_, W.minEdgeWeight_mul_sum_sq_le_sum_path_energy p u,
    W.sum_path_energy_le_inner_differential hp u⟩
  · have hrew :
        W.minEdgeWeight *
            ((√W.boundaryVolume / (W.boundaryVolume - W.minBoundaryMeasure)) ^ 2 /
              (W.boundaryDiam : ℝ)) =
          W.minEdgeWeight * W.boundaryVolume /
            ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ)) := by
      rw [div_pow, Real.sq_sqrt hVB_pos.le, div_div, mul_div_assoc']
    rw [← hrew]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hosc_pos.le hosc 2)
        (Nat.cast_nonneg W.boundaryDiam)) hw₀_pos.le
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg _) hlen_pos hlen_le_diam) hw₀_pos.le
  · rw [← W.harmonicExtension_apply_boundary hconn f x₀,
      ← W.harmonicExtension_apply_boundary hconn f x₁]
    exact mul_le_mul_of_nonneg_left (W.sub_sq_div_length_le_sum_sq hx₀₁_ne p u) hw₀_pos.le

/-- **General weighted lower bound for the second Steklov eigenvalue**: on any connected finite
weighted graph with boundary satisfying $|B| \ge 2$,
$\sigma_2 \ge \frac{w_0 V_B}{(V_B - m_0)^2 d_B}$. -/
theorem perrin_general_lower_bound (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) :
    W.minEdgeWeight * W.boundaryVolume /
        ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ)) ≤
      W.steklovEigenvalueFin hconn ⟨1, hB⟩ := by
  obtain ⟨f, x₀, x₁, -, horth, hnorm, henergy, -, hx₁_max, hx₀_min⟩ :=
    W.exists_signed_eigenfunction_extrema hconn hB
  obtain ⟨p, hp, hp_len⟩ := hconn.exists_path_of_dist x₀.1 x₁.1
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    W.general_bound_chain hconn hB horth hnorm hx₁_max hx₀_min hp hp_len
  linarith

/-- Extended-real $[0, \infty]$ version of the general weighted lower bound for $\sigma_2$, holding
for every connected finite weighted graph with boundary (with $\sigma_2 = \top$ when
$|B| \le 1$). -/
theorem perrin_general_lower_bound_ennreal (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) :
    ENNReal.ofReal W.minEdgeWeight * ENNReal.ofReal W.boundaryVolume /
        (ENNReal.ofReal (W.boundaryVolume - W.minBoundaryMeasure) ^ 2 *
          (W.boundaryDiam : ℝ≥0∞)) ≤
      W.steklovEigenvalue hconn 2 := by
  by_cases hB : 2 ≤ W.boundary.ncard
  · rw [W.steklovEigenvalue_two_of_le hconn hB, ← W.ofReal_general_bound hconn hB]
    exact ENNReal.ofReal_le_ofReal (W.perrin_general_lower_bound hconn hB)
  · rw [W.steklovEigenvalue_eq_top_of_gt hconn (by omega)]
    exact le_top

/-- On any connected finite weighted graph with $|B| \ge 2$, the general weighted bound
$w_0 V_B / ((V_B - m_0)^2 d_B)$ strictly exceeds Perrin's weighted bound $w_0 / (d_B V_B)$. -/
theorem perrin_weak_bound_lt_general_bound (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) :
    W.minEdgeWeight / ((W.boundaryDiam : ℝ) * W.boundaryVolume) <
      W.minEdgeWeight * W.boundaryVolume /
        ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ)) := by
  have hBne : W.boundary.Nonempty := W.boundary_nonempty_of_two_le_ncard hB
  have hw₀ : 0 < W.minEdgeWeight :=
    W.minEdgeWeight_pos (W.edgeSet_nonempty_of_connected_of_two_le_ncard hconn hB)
  have hd : 0 < (W.boundaryDiam : ℝ) := Nat.cast_pos.mpr (W.boundaryDiam_pos hconn hB)
  have hVB : 0 < W.boundaryVolume := W.boundaryVolume_pos_of_nonempty hBne
  have hm₀ : 0 < W.minBoundaryMeasure := W.minBoundaryMeasure_pos hBne
  have hsub : 0 < W.boundaryVolume - W.minBoundaryMeasure :=
    W.boundaryVolume_sub_minBoundaryMeasure_pos hB
  have hsq_lt : (W.boundaryVolume - W.minBoundaryMeasure) ^ 2 < W.boundaryVolume ^ 2 :=
    pow_lt_pow_left₀ (by linarith) hsub.le (by decide)
  rw [div_lt_div_iff₀ (mul_pos hd hVB) (mul_pos (sq_pos_of_pos hsub) hd)]
  calc
    W.minEdgeWeight * ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ))
      = (W.minEdgeWeight * (W.boundaryDiam : ℝ)) *
          (W.boundaryVolume - W.minBoundaryMeasure) ^ 2 := by ring
    _ < (W.minEdgeWeight * (W.boundaryDiam : ℝ)) * W.boundaryVolume ^ 2 :=
          mul_lt_mul_of_pos_left hsq_lt (mul_pos hw₀ hd)
    _ = W.minEdgeWeight * W.boundaryVolume * ((W.boundaryDiam : ℝ) * W.boundaryVolume) := by ring

/-- Strict form of Perrin's weighted lower bound (without assuming $E(B, B) = \emptyset$): on any
connected finite weighted graph with $|B| \ge 2$, $\sigma_2 > w_0 / (d_B V_B)$, certifying that
$w_0 / (d_B V_B)$ is never attained. -/
theorem perrin_weighted_strict_lower_bound (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) :
    W.minEdgeWeight / ((W.boundaryDiam : ℝ) * W.boundaryVolume) <
      W.steklovEigenvalueFin hconn ⟨1, hB⟩ :=
  (W.perrin_weak_bound_lt_general_bound hconn hB).trans_le (W.perrin_general_lower_bound hconn hB)

/-- Perrin's weighted lower bound (extended to general boundaries without assuming
$E(B, B) = \emptyset$): on any connected finite weighted graph with $|B| \ge 2$,
$\sigma_2 \ge w_0 / (d_B V_B)$. -/
theorem perrin_weighted_lower_bound (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) :
    W.minEdgeWeight / ((W.boundaryDiam : ℝ) * W.boundaryVolume) ≤
      W.steklovEigenvalueFin hconn ⟨1, hB⟩ :=
  (W.perrin_weighted_strict_lower_bound hconn hB).le

/-- Under `IsUnitWeight`, the general weighted lower bound $w_0 V_B / ((V_B - m_0)^2 d_B)$ reduces
to $|B| / ((|B| - 1)^2 d_B)$. -/
theorem perrin_general_bound_of_isUnitWeight (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hunit : W.IsUnitWeight) (hB : 2 ≤ W.boundary.ncard) :
    W.minEdgeWeight * W.boundaryVolume /
        ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ)) =
      (W.boundary.ncard : ℝ) /
        (((W.boundary.ncard : ℝ) - 1) ^ 2 * (W.boundaryDiam : ℝ)) := by
  rw [W.minEdgeWeight_of_isUnitWeight hunit
      (W.edgeSet_nonempty_of_connected_of_two_le_ncard hconn hB),
    W.minBoundaryMeasure_of_isUnitWeight hunit (W.boundary_nonempty_of_two_le_ncard hB),
    W.boundaryVolume_of_isUnitWeight hunit, one_mul]

end LowerBounds

section UnitWeightBounds

variable {V : Type*} [Finite V]

/-- Perrin's unit-weight lower bound (extended to general boundaries without assuming
$E(B, B) = \emptyset$): on any connected finite unit-weight graph with $|B| \ge 2$,
$\sigma_2 \ge |B| / ((|B| - 1)^2 d_B)$. -/
theorem perrin_unit_lower_bound (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hunit : W.IsUnitWeight) (hB : 2 ≤ W.boundary.ncard) :
    (W.boundary.ncard : ℝ) /
        (((W.boundary.ncard : ℝ) - 1) ^ 2 * (W.boundaryDiam : ℝ)) ≤
      W.steklovEigenvalueFin hconn ⟨1, hB⟩ := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [← W.perrin_general_bound_of_isUnitWeight hconn hunit hB]
  exact W.perrin_general_lower_bound hconn hB

end UnitWeightBounds

end WeightedBoundaryGraph

section UnitBoundaryGraphSpecialization

variable {V : Type*} [Finite V]

/-- Perrin's unit-weight lower bound specialized directly to the canonical unit-weight structure
`unitBoundaryGraph G B`: when $G$ is connected and $|B| \ge 2$,
$\sigma_2 \ge |B| / ((|B| - 1)^2 d_B)$. -/
theorem perrin_unitBoundaryGraph_lower_bound (G : SimpleGraph V) (B : Set V)
    (hconn : G.Connected) (hB : 2 ≤ B.ncard) :
    (B.ncard : ℝ) / (((B.ncard : ℝ) - 1) ^ 2 * ((unitBoundaryGraph G B).boundaryDiam : ℝ)) ≤
      (unitBoundaryGraph G B).steklovEigenvalueFin hconn ⟨1, hB⟩ :=
  (unitBoundaryGraph G B).perrin_unit_lower_bound hconn (isUnitWeight_unitBoundaryGraph G B) hB

end UnitBoundaryGraphSpecialization

end Papers.arxiv_2504_07361
