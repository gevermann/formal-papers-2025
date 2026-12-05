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

public import Papers.arxiv_2504_07361.CombExamples
public import Papers.arxiv_2504_07361.CombHarmonic
public import Papers.arxiv_2504_07361.PerrinBounds

/-!
# Rigidity of Perrin's Lower Bound and Sharpness Instantiations

This module establishes the rigidity characterization for equality in the general weighted Steklov
eigenvalue lower bound
$$\sigma_2 = \frac{w_0 V_B}{(V_B - m_0)^2 d_B},$$
proves the converse and bidirectional equivalence (`perrin_general_eq_of_comb`,
`perrin_general_eq_iff`), deduces the unit-weight equality consequence $|B| = 2$
(`perrin_unit_eq_imp_ncard_eq_two`), and instantiates sharpness and strictness on canonical path,
pendant-comb, and full-boundary complete graph families.

## Main declarations

- `WeightedBoundaryGraph.perrin_general_rigidity`,
  `WeightedBoundaryGraph.perrin_general_rigidity_ennreal`: comb rigidity theorem in $\mathbb{R}$ and
  $[0, \infty]$.
- `WeightedBoundaryGraph.perrin_general_eq_of_comb`,
  `WeightedBoundaryGraph.perrin_general_eq_iff`: converse and bidirectional characterization of
  equality in the general weighted Steklov lower bound.
- `WeightedBoundaryGraph.perrin_unit_eq_imp_ncard_eq_two`: equality in Perrin's unit-weight bound
  implies $|B| = 2$.
- `perrin_unit_eq_pathEndpointBoundaryGraph`, `perrin_general_eq_pendantCombBoundaryGraph`,
  `steklovEigenvalueFin_one_completeThreeFullBoundary`,
  `perrin_general_lt_completeThreeFullBoundary`: concrete sharpness and strictness witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.07361v1`):
- `\label{thm-Pe-1}` (equality case $|B| = 2$ and path sharpness remark, `lines 136–138`):
  `perrin_unit_eq_imp_ncard_eq_two`, `perrin_unit_eq_pathEndpointBoundaryGraph`.
- `\label{thm-Pe-r}` and converse remark (`lines 162–175`, `313–340`): `perrin_general_rigidity`,
  `perrin_general_rigidity_ennreal`, `perrin_general_eq_of_comb`, `perrin_general_eq_iff`,
  `perrin_general_eq_pendantCombBoundaryGraph`.
- `\label{thm-Pe-g}` (non-independent boundary $E(B, B) \neq \emptyset$ witness, `line 174`):
  `steklovEigenvalueFin_one_completeThreeFullBoundary`,
  `perrin_general_lt_completeThreeFullBoundary`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace
attribute [local instance] Classical.propDecidable

namespace Papers.arxiv_2504_07361

open SimpleGraph

/-! ### 1. Comb Rigidity, Converse, and Bidirectional Characterization -/

namespace WeightedBoundaryGraph

section Rigidity

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma exists_fin_getVert_of_mem_edges {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ i : Fin p.length, e = s(p.getVert i.castSucc, p.getVert i.succ) := by
  induction p with
  | nil => simp at he
  | @cons x y z hadj p' ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨⟨0, Nat.succ_pos _⟩, by simp⟩
    · obtain ⟨j, rfl⟩ := ih he'
      exact ⟨j.succ, by simp⟩

private lemma spine_comb_of_general_eq (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard)
    (heq : W.steklovEigenvalueFin hconn ⟨1, hB⟩ =
      W.minEdgeWeight * W.boundaryVolume /
        ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ))) :
    ∃ u₀ ∈ W.boundary, ∃ u₁ ∈ W.boundary, u₀ ≠ u₁ ∧
      ∃ p₀ : W.graph.Walk u₀ u₁,
        W.boundary.ncard = 2 ∧
          (∀ x ∈ W.boundary, W.vertexMeasure x = W.minBoundaryMeasure) ∧
          W.boundary = {u₀, u₁} ∧
          p₀.IsPath ∧
          p₀.length = W.boundaryDiam ∧
          (∀ i : Fin p₀.length,
            W.weight (p₀.getVert i.castSucc) (p₀.getVert i.succ) = W.minEdgeWeight) ∧
          (∀ e : W.graph.edgeSet, e.1 ∈ p₀.toSubgraph.edgeSet → W.edgeWeight e = W.minEdgeWeight) ∧
          IsComb W.graph p₀.toSubgraph := by
  obtain ⟨f, x₀, x₁, -, horth, hnorm, henergy, -, hx₁_max, hx₀_min⟩ :=
    W.exists_signed_eigenfunction_extrema hconn hB
  have hVB_pos : 0 < W.boundaryVolume := W.boundaryVolume_pos_of_nonempty ⟨x₁.1, x₁.2⟩
  have hsub_pos : 0 < W.boundaryVolume - W.minBoundaryMeasure :=
    W.boundaryVolume_sub_minBoundaryMeasure_pos hB
  have hw₀_pos : 0 < W.minEdgeWeight :=
    W.minEdgeWeight_pos (W.edgeSet_nonempty_of_connected_of_two_le_ncard hconn hB)
  have hd_pos : 0 < (W.boundaryDiam : ℝ) := Nat.cast_pos.mpr (W.boundaryDiam_pos hconn hB)
  let δ₀ : ℝ := √W.boundaryVolume / (W.boundaryVolume - W.minBoundaryMeasure)
  have hδ₀_pos : 0 < δ₀ := div_pos (Real.sqrt_pos.mpr hVB_pos) hsub_pos
  have hosc_le : δ₀ ≤ f x₁ - f x₀ :=
    W.sqrt_boundaryVolume_div_le_sub hB horth hnorm hx₁_max hx₀_min
  have hx₀₁_ne := W.ne_of_signed_extrema hB horth hnorm hx₁_max hx₀_min
  obtain ⟨p₀, hp₀, hp₀_len⟩ := hconn.exists_path_of_dist x₀.1 x₁.1
  have hlen_pos : 0 < (p₀.length : ℝ) :=
    Nat.cast_pos.mpr (Walk.not_nil_iff_lt_length.mp fun hn ↦ hx₀₁_ne hn.eq)
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    W.general_bound_chain hconn hB horth hnorm hx₁_max hx₀_min hp₀ hp₀_len
  let u_f := W.harmonicExtension hconn f
  have hu₀ : u_f x₀.1 = f x₀ := W.harmonicExtension_apply_boundary hconn f x₀
  have hu₁ : u_f x₁.1 = f x₁ := W.harmonicExtension_apply_boundary hconn f x₁
  have hbound_rew :
      W.minEdgeWeight * (δ₀ ^ 2 / (W.boundaryDiam : ℝ)) =
        W.minEdgeWeight * W.boundaryVolume /
          ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ)) := by
    dsimp only [δ₀]; rw [div_pow, Real.sq_sqrt hVB_pos.le, div_div, mul_div_assoc']
  have heq1 : W.minEdgeWeight * (δ₀ ^ 2 / (W.boundaryDiam : ℝ)) =
      W.minEdgeWeight * ((f x₁ - f x₀) ^ 2 / (W.boundaryDiam : ℝ)) := by linarith
  have heq2 : W.minEdgeWeight * ((f x₁ - f x₀) ^ 2 / (W.boundaryDiam : ℝ)) =
      W.minEdgeWeight * ((f x₁ - f x₀) ^ 2 / (p₀.length : ℝ)) := by linarith
  have heq3 : W.minEdgeWeight * ((f x₁ - f x₀) ^ 2 / (p₀.length : ℝ)) =
      W.minEdgeWeight *
        ∑ i : Fin p₀.length, (u_f (p₀.getVert i.succ) - u_f (p₀.getVert i.castSucc)) ^ 2 := by
    linarith
  have heq4 : W.minEdgeWeight *
        ∑ i : Fin p₀.length, (u_f (p₀.getVert i.succ) - u_f (p₀.getVert i.castSucc)) ^ 2 =
      ∑ i : Fin p₀.length,
        (u_f (p₀.getVert i.succ) - u_f (p₀.getVert i.castSucc)) ^ 2 *
          W.weight (p₀.getVert i.castSucc) (p₀.getVert i.succ) := by linarith
  have heq5 : ∑ i : Fin p₀.length,
        (u_f (p₀.getVert i.succ) - u_f (p₀.getVert i.castSucc)) ^ 2 *
          W.weight (p₀.getVert i.castSucc) (p₀.getVert i.succ) =
      ⟪W.differential u_f, W.differential u_f⟫_ℝ := by linarith
  have hosc_eq : f x₁ - f x₀ = δ₀ := by
    have hsq_eq : δ₀ ^ 2 = (f x₁ - f x₀) ^ 2 :=
      (div_left_inj₀ hd_pos.ne').mp (mul_left_cancel₀ hw₀_pos.ne' heq1)
    exact le_antisymm ((sq_le_sq₀ (hδ₀_pos.le.trans hosc_le) hδ₀_pos.le).mp hsq_eq.symm.le) hosc_le
  obtain ⟨hncard_eq, hm_eq, hB_pair⟩ :=
    W.ncard_eq_two_of_sub_eq_sqrt_boundaryVolume_div hB horth hnorm hx₁_max hx₀_min hosc_eq
  have hlen_eq_diam : p₀.length = W.boundaryDiam := by
    have hdiv := mul_left_cancel₀ hw₀_pos.ne' heq2
    have hnum_ne : (f x₁ - f x₀) ^ 2 ≠ 0 := hosc_eq ▸ pow_ne_zero 2 hδ₀_pos.ne'
    have hinv : ((W.boundaryDiam : ℝ))⁻¹ = ((p₀.length : ℝ))⁻¹ :=
      mul_left_cancel₀ hnum_ne (by simpa only [div_eq_mul_inv] using hdiv)
    exact Nat.cast_inj.mp (inv_inj.mp hinv).symm
  have hstep_eq : ∀ i : Fin p₀.length,
      u_f (p₀.getVert i.succ) - u_f (p₀.getVert i.castSucc) =
        (u_f x₁.1 - u_f x₀.1) / (p₀.length : ℝ) :=
    (W.sub_sq_div_length_eq_sum_sq_iff hx₀₁_ne p₀ u_f).mp
      (by rw [hu₀, hu₁]; exact mul_left_cancel₀ hw₀_pos.ne' heq3)
  have hstep_pos : 0 < (u_f x₁.1 - u_f x₀.1) / (p₀.length : ℝ) := by
    rw [hu₀, hu₁, hosc_eq]; exact div_pos hδ₀_pos hlen_pos
  have hstep_ne : ∀ i : Fin p₀.length,
      u_f (p₀.getVert i.succ) ≠ u_f (p₀.getVert i.castSucc) := fun i h ↦ by
    have hi := hstep_eq i; rw [h, sub_self] at hi; linarith
  have hw_step := (W.minEdgeWeight_mul_sum_sq_eq_sum_path_energy_iff p₀ u_f hstep_ne).mp heq4
  have hw_edgeSet :
      ∀ e : W.graph.edgeSet, e.1 ∈ p₀.toSubgraph.edgeSet → W.edgeWeight e = W.minEdgeWeight := by
    intro e he
    rw [Walk.edgeSet_toSubgraph] at he
    obtain ⟨i, hi⟩ := exists_fin_getVert_of_mem_edges p₀ he
    have hadj : W.graph.Adj (p₀.getVert i.castSucc) (p₀.getVert i.succ) :=
      p₀.toSubgraph.adj_sub (p₀.toSubgraph_adj_getVert i.2)
    have he_eq : e = ⟨s(p₀.getVert i.castSucc, p₀.getVert i.succ), W.graph.mem_edgeSet.mpr hadj⟩ :=
      Subtype.ext hi
    rw [he_eq, ← W.weight_of_adj hadj, hw_step i]
  have hconst_off := (W.sum_path_energy_eq_inner_differential_iff hp₀ u_f).mp heq5
  have hinj_spine : Set.InjOn u_f p₀.toSubgraph.verts := by
    intro x hx y hy hxy
    obtain ⟨j, rfl, hj⟩ :=
      Walk.mem_support_iff_exists_getVert.mp ((Walk.mem_verts_toSubgraph p₀).mp hx)
    obtain ⟨k, rfl, hk⟩ :=
      Walk.mem_support_iff_exists_getVert.mp ((Walk.mem_verts_toSubgraph p₀).mp hy)
    have huj := W.getVert_eq_add_mul_div_of_step_eq p₀ u_f hstep_eq hj
    have huk := W.getVert_eq_add_mul_div_of_step_eq p₀ u_f hstep_eq hk
    have hmul : (j : ℝ) * ((u_f x₁.1 - u_f x₀.1) / (p₀.length : ℝ)) =
        (k : ℝ) * ((u_f x₁.1 - u_f x₀.1) / (p₀.length : ℝ)) := by
      have hsub : u_f (p₀.getVert j) - u_f x₀.1 = u_f (p₀.getVert k) - u_f x₀.1 := by rw [hxy]
      rw [huj, huk] at hsub
      linarith [mul_div_assoc (j : ℝ) (u_f x₁.1 - u_f x₀.1) (p₀.length : ℝ),
        mul_div_assoc (k : ℝ) (u_f x₁.1 - u_f x₀.1) (p₀.length : ℝ)]
    rw [Nat.cast_inj.mp (mul_right_cancel₀ hstep_pos.ne' hmul)]
  exact ⟨x₀.1, x₀.2, x₁.1, x₁.2, hx₀₁_ne, p₀, hncard_eq, hm_eq, hB_pair, hp₀, hlen_eq_diam,
    hw_step, hw_edgeSet,
    isComb_of_injOn_of_adj_not_mem_edgeSet hconn p₀.toSubgraph_connected u_f hinj_spine hconst_off⟩

/-- **Rigidity of the general weighted Steklov lower bound**: if
$\sigma_2 = \frac{w_0 V_B}{(V_B - m_0)^2 d_B}$ on a connected finite weighted graph with
$|B| \ge 2$, then:
1. $|B| = 2$ and $m_x = m_0$ for all $x \in B$;
2. there is a unique simple-path subgraph $P$ connecting the two boundary vertices, $P$ arises from
   a simple path of length $d_B$ whose edges all have weight $w_0$, and $G$ is a comb over $P$;
3. for each ordered pair $(u, v)$ of distinct boundary vertices, there is a unique simple path $p$
   from $u$ to $v$, with $|p| = d_B$, step weights $w_0$, and $G$ a comb over `p.toSubgraph`. -/
theorem perrin_general_rigidity (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard)
    (heq : W.steklovEigenvalueFin hconn ⟨1, hB⟩ =
      W.minEdgeWeight * W.boundaryVolume /
        ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ))) :
    (W.boundary.ncard = 2 ∧
      ∀ x ∈ W.boundary, W.vertexMeasure x = W.minBoundaryMeasure) ∧
    (∃ P : W.graph.Subgraph,
      (∃ u ∈ W.boundary, ∃ v ∈ W.boundary, u ≠ v ∧
        ∃ p : W.graph.Walk u v, p.IsPath ∧ p.length = W.boundaryDiam ∧ P = p.toSubgraph) ∧
      (∀ Q : W.graph.Subgraph,
        (∃ u ∈ W.boundary, ∃ v ∈ W.boundary, u ≠ v ∧
          ∃ q : W.graph.Walk u v, q.IsPath ∧ Q = q.toSubgraph) → Q = P) ∧
      (∀ e : W.graph.edgeSet, e.1 ∈ P.edgeSet → W.edgeWeight e = W.minEdgeWeight) ∧
      IsComb W.graph P) ∧
    (∀ ⦃u : V⦄, u ∈ W.boundary → ∀ ⦃v : V⦄, v ∈ W.boundary → u ≠ v →
      ∃ p : W.graph.Walk u v, p.IsPath ∧
        (∀ q : W.graph.Walk u v, q.IsPath → q = p) ∧
        p.length = W.boundaryDiam ∧
        (∀ i : Fin p.length,
          W.weight (p.getVert i.castSucc) (p.getVert i.succ) = W.minEdgeWeight) ∧
        IsComb W.graph p.toSubgraph) := by
  obtain ⟨u₀, hu₀, u₁, hu₁, hne, p₀, hncard_eq, hm_eq, hB_pair, hp₀, hlen_eq_diam, hw_step,
    hw_edgeSet, hcomb₀⟩ := W.spine_comb_of_general_eq hconn hB heq
  refine ⟨⟨hncard_eq, hm_eq⟩, ?_, ?_⟩
  · refine ⟨p₀.toSubgraph, ⟨u₀, hu₀, u₁, hu₁, hne, p₀, hp₀, hlen_eq_diam, rfl⟩,
      ?_, hw_edgeSet, hcomb₀⟩
    rintro Q ⟨u, hu, v, hv, huv, q, hq, rfl⟩
    rw [hB_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    refine hcomb₀.eq_toSubgraph_of_isPath hp₀ hq ?_
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (huv rfl)
  · intro u hu v hv huv
    rw [hB_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact ⟨p₀, hp₀, fun q hq ↦ hcomb₀.eq_of_isPath hp₀ hq, hlen_eq_diam, hw_step, hcomb₀⟩
    · have hcomb_rev : IsComb W.graph p₀.reverse.toSubgraph := by
        rw [Walk.toSubgraph_reverse]; exact hcomb₀
      refine ⟨p₀.reverse, hp₀.reverse, fun q hq ↦ hcomb_rev.eq_of_isPath hp₀.reverse hq,
        (Walk.length_reverse p₀).trans hlen_eq_diam, fun i ↦ ?_, hcomb_rev⟩
      have hadj_sub : p₀.reverse.toSubgraph.Adj
          (p₀.reverse.getVert i.castSucc) (p₀.reverse.getVert i.succ) :=
        p₀.reverse.toSubgraph_adj_getVert i.2
      have hadjG : W.graph.Adj (p₀.reverse.getVert i.castSucc) (p₀.reverse.getVert i.succ) :=
        p₀.reverse.toSubgraph.adj_sub hadj_sub
      rw [W.weight_of_adj hadjG]
      exact hw_edgeSet _
        (by rw [← Walk.toSubgraph_reverse p₀]; exact Subgraph.mem_edgeSet.mpr hadj_sub)
    · exact False.elim (huv rfl)

/-- Extended-real $[0, \infty]$ version of the Steklov rigidity theorem when $\sigma_2 \neq \top$
and $\sigma_2 = \frac{w_0 V_B}{(V_B - m_0)^2 d_B}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem perrin_general_rigidity_ennreal (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hfin : W.steklovEigenvalue hconn 2 ≠ ⊤)
    (heq : W.steklovEigenvalue hconn 2 =
      ENNReal.ofReal W.minEdgeWeight * ENNReal.ofReal W.boundaryVolume /
        (ENNReal.ofReal (W.boundaryVolume - W.minBoundaryMeasure) ^ 2 *
          (W.boundaryDiam : ℝ≥0∞))) :
    (W.boundary.ncard = 2 ∧
      ∀ x ∈ W.boundary, W.vertexMeasure x = W.minBoundaryMeasure) ∧
    (∃ P : W.graph.Subgraph,
      (∃ u ∈ W.boundary, ∃ v ∈ W.boundary, u ≠ v ∧
        ∃ p : W.graph.Walk u v, p.IsPath ∧ p.length = W.boundaryDiam ∧ P = p.toSubgraph) ∧
      (∀ Q : W.graph.Subgraph,
        (∃ u ∈ W.boundary, ∃ v ∈ W.boundary, u ≠ v ∧
          ∃ q : W.graph.Walk u v, q.IsPath ∧ Q = q.toSubgraph) → Q = P) ∧
      (∀ e : W.graph.edgeSet, e.1 ∈ P.edgeSet → W.edgeWeight e = W.minEdgeWeight) ∧
      IsComb W.graph P) ∧
    (∀ ⦃u : V⦄, u ∈ W.boundary → ∀ ⦃v : V⦄, v ∈ W.boundary → u ≠ v →
      ∃ p : W.graph.Walk u v, p.IsPath ∧
        (∀ q : W.graph.Walk u v, q.IsPath → q = p) ∧
        p.length = W.boundaryDiam ∧
        (∀ i : Fin p.length,
          W.weight (p.getVert i.castSucc) (p.getVert i.succ) = W.minEdgeWeight) ∧
        IsComb W.graph p.toSubgraph) := by
  have hB : 2 ≤ W.boundary.ncard := (W.steklovEigenvalue_two_ne_top_iff hconn).mp hfin
  rw [W.steklovEigenvalue_two_of_le hconn hB, ← W.ofReal_general_bound hconn hB] at heq
  have hw₀ := W.minEdgeWeight_pos (W.edgeSet_nonempty_of_connected_of_two_le_ncard hconn hB)
  have hbound_nn := div_nonneg (mul_nonneg hw₀.le W.boundaryVolume_nonneg)
    (mul_nonneg (sq_nonneg (W.boundaryVolume - W.minBoundaryMeasure))
      (Nat.cast_nonneg W.boundaryDiam))
  have heq_real :=
    (ENNReal.ofReal_eq_ofReal_iff (W.steklovEigenvalueFin_nonneg hconn ⟨1, hB⟩) hbound_nn).mp heq
  exact W.perrin_general_rigidity hconn hB heq_real

/-- Converse of the Steklov rigidity theorem: if $|B| = 2$, $m_x = m_0$ for all $x \in B$, and $G$
is a comb over the subgraph of a simple path $p$ connecting the two distinct boundary vertices whose
edges all have weight $w_0$, then $\sigma_2 = \frac{w_0 V_B}{(V_B - m_0)^2 d_B}$. -/
theorem perrin_general_eq_of_comb (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard)
    (hncard : W.boundary.ncard = 2)
    (hm : ∀ x ∈ W.boundary, W.vertexMeasure x = W.minBoundaryMeasure)
    {u v : V} (hu : u ∈ W.boundary) (hv : v ∈ W.boundary) (huv : u ≠ v)
    {p : W.graph.Walk u v} (hp : p.IsPath) (hcomb : IsComb W.graph p.toSubgraph)
    (hw : ∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = W.minEdgeWeight) :
    W.steklovEigenvalueFin hconn ⟨1, hB⟩ =
      W.minEdgeWeight * W.boundaryVolume /
        ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ)) := by
  have hB_eq : W.boundary = {u, v} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ W.boundary.toFinite).symm
    · rintro z (rfl | rfl) <;> [exact hu; exact hv]
    · rw [Set.ncard_pair huv, hncard]
  have hmu : W.vertexMeasure u = W.minBoundaryMeasure := hm u hu
  have hmv : W.vertexMeasure v = W.minBoundaryMeasure := hm v hv
  rw [W.steklovEigenvalueFin_one_of_isComb hconn huv hB_eq (hmu.trans hmv.symm) hp hcomb hw hB, hmu]
  have hVB_eq : W.boundaryVolume = 2 * W.minBoundaryMeasure := by
    rw [W.boundaryVolume_eq_sum]
    have hsub : (∑ x : V, if x ∈ W.boundary then W.vertexMeasure x else 0) =
        ∑ x ∈ ({u, v} : Finset V), if x ∈ W.boundary then W.vertexMeasure x else 0 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hxnot ↦ ?_).symm
      have hxB : x ∉ W.boundary := by rw [hB_eq]; simpa using hxnot
      simp only [hxB, ↓reduceIte]
    rw [hsub, Finset.sum_pair huv]
    simp only [hu, hv, ↓reduceIte, hmu, hmv]
    ring
  have hdiam_eq : W.boundaryDiam = p.length := by
    rw [W.boundaryDiam_eq_dist_of_eq_pair hB_eq, hcomb.dist_eq_length hp]
  have hm0_ne : W.minBoundaryMeasure ≠ 0 := (hmu ▸ W.vertexMeasure_pos u).ne'
  have hlen_ne : (p.length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Walk.not_nil_iff_lt_length.mp fun hn ↦ huv hn.eq).ne'
  rw [hVB_eq, hdiam_eq]
  field_simp
  ring

/-- **Bidirectional characterization of equality in the general weighted Steklov lower bound**:
on any connected finite weighted graph with $|B| \ge 2$,
$\sigma_2 = \frac{w_0 V_B}{(V_B - m_0)^2 d_B}$ holds if and only if $|B| = 2$, $m_x = m_0$ on $B$,
and there exist distinct boundary vertices $u, v \in B$ connected by a unique simple path $p$ of
length $d_B$ with constant edge weight $w_0$ such that $G$ is a comb over `p.toSubgraph`. -/
theorem perrin_general_eq_iff (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hB : 2 ≤ W.boundary.ncard) :
    W.steklovEigenvalueFin hconn ⟨1, hB⟩ =
        W.minEdgeWeight * W.boundaryVolume /
          ((W.boundaryVolume - W.minBoundaryMeasure) ^ 2 * (W.boundaryDiam : ℝ)) ↔
      W.boundary.ncard = 2 ∧
        (∀ x ∈ W.boundary, W.vertexMeasure x = W.minBoundaryMeasure) ∧
        ∃ u ∈ W.boundary, ∃ v ∈ W.boundary, u ≠ v ∧
          ∃ p : W.graph.Walk u v, p.IsPath ∧
            (∀ q : W.graph.Walk u v, q.IsPath → q = p) ∧
            p.length = W.boundaryDiam ∧
            (∀ e : W.graph.edgeSet, e.1 ∈ p.edges → W.edgeWeight e = W.minEdgeWeight) ∧
            IsComb W.graph p.toSubgraph := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨⟨hncard, hm⟩, ⟨P, ⟨u, hu, v, hv, huv, p, hp, hlen, rfl⟩, -, hwP, hcomb⟩, -⟩ :=
      W.perrin_general_rigidity hconn hB heq
    exact ⟨hncard, hm, u, hu, v, hv, huv, p, hp, fun q hq ↦ hcomb.eq_of_isPath hp hq, hlen,
      fun e he ↦ hwP e (by rw [Walk.edgeSet_toSubgraph]; exact he), hcomb⟩
  · rintro ⟨hncard, hm, u, hu, v, hv, huv, p, hp, -, -, hw, hcomb⟩
    exact W.perrin_general_eq_of_comb hconn hB hncard hm hu hv huv hp hcomb hw

end Rigidity

section UnitEqualityCase

variable {V : Type*} [Finite V]

/-- Equality case of Perrin's unit-weight lower bound (without assuming $E(B, B) = \emptyset$): on
any connected finite unit-weight graph with $|B| \ge 2$, if
$\sigma_2 = |B| / ((|B| - 1)^2 d_B)$, then $|B| = 2$. -/
theorem perrin_unit_eq_imp_ncard_eq_two (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (hunit : W.IsUnitWeight) (hB : 2 ≤ W.boundary.ncard)
    (heq : W.steklovEigenvalueFin hconn ⟨1, hB⟩ =
      (W.boundary.ncard : ℝ) /
        (((W.boundary.ncard : ℝ) - 1) ^ 2 * (W.boundaryDiam : ℝ))) :
    W.boundary.ncard = 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [← W.perrin_general_bound_of_isUnitWeight hconn hunit hB] at heq
  exact (W.perrin_general_rigidity hconn hB heq).1.1

end UnitEqualityCase

end WeightedBoundaryGraph

/-! ### 2. Sharpness and Strictness Instantiations on Benchmark Families -/

section BenchmarkInstantiations

/-- Sharpness of Perrin's unit-weight and general Steklov lower bounds on every path graph
`pathEndpointBoundaryGraph n` ($n + 2$ vertices with two-endpoint boundary):
$\sigma_2 = 2 / (n + 1)$, attaining exact equality in both lower bounds. -/
theorem perrin_unit_eq_pathEndpointBoundaryGraph (n : ℕ) :
    (pathEndpointBoundaryGraph n).steklovEigenvalueFin (connected_pathGraph_add_two n)
        ⟨1, (ncard_boundary_pathEndpointBoundaryGraph n).ge⟩ =
      2 / ((n : ℝ) + 1) ∧
    (pathEndpointBoundaryGraph n).steklovEigenvalueFin (connected_pathGraph_add_two n)
        ⟨1, (ncard_boundary_pathEndpointBoundaryGraph n).ge⟩ =
      ((pathEndpointBoundaryGraph n).boundary.ncard : ℝ) /
        ((((pathEndpointBoundaryGraph n).boundary.ncard : ℝ) - 1) ^ 2 *
          ((pathEndpointBoundaryGraph n).boundaryDiam : ℝ)) ∧
    (pathEndpointBoundaryGraph n).steklovEigenvalueFin (connected_pathGraph_add_two n)
        ⟨1, (ncard_boundary_pathEndpointBoundaryGraph n).ge⟩ =
      (pathEndpointBoundaryGraph n).minEdgeWeight *
          (pathEndpointBoundaryGraph n).boundaryVolume /
        (((pathEndpointBoundaryGraph n).boundaryVolume -
            (pathEndpointBoundaryGraph n).minBoundaryMeasure) ^ 2 *
          ((pathEndpointBoundaryGraph n).boundaryDiam : ℝ)) := by
  have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    intro h; have hval := congrArg Fin.val h; simp at hval
  have hm : ∀ x ∈ (pathEndpointBoundaryGraph n).boundary,
      (pathEndpointBoundaryGraph n).vertexMeasure x =
        (pathEndpointBoundaryGraph n).minBoundaryMeasure := fun x _ ↦ by
    rw [pathEndpointBoundaryGraph_vertexMeasure, minBoundaryMeasure_pathEndpointBoundaryGraph]
  have hw : ∀ e : (pathEndpointBoundaryGraph n).graph.edgeSet,
      e.1 ∈ (pathGraphSpineWalk n).edges →
        (pathEndpointBoundaryGraph n).edgeWeight e =
          (pathEndpointBoundaryGraph n).minEdgeWeight := fun e _ ↦ by
    rw [pathEndpointBoundaryGraph_edgeWeight, minEdgeWeight_pathEndpointBoundaryGraph]
  have heq_gen := (pathEndpointBoundaryGraph n).perrin_general_eq_of_comb
    (connected_pathGraph_add_two n) (ncard_boundary_pathEndpointBoundaryGraph n).ge
    (ncard_boundary_pathEndpointBoundaryGraph n) hm (by simp) (by simp) hne
    (isPath_pathGraphSpineWalk n) (isComb_pathGraphSpineWalk n) hw
  have heq_unit :
      (pathEndpointBoundaryGraph n).steklovEigenvalueFin (connected_pathGraph_add_two n)
          ⟨1, (ncard_boundary_pathEndpointBoundaryGraph n).ge⟩ =
        ((pathEndpointBoundaryGraph n).boundary.ncard : ℝ) /
          ((((pathEndpointBoundaryGraph n).boundary.ncard : ℝ) - 1) ^ 2 *
            ((pathEndpointBoundaryGraph n).boundaryDiam : ℝ)) := by
    rw [heq_gen, (pathEndpointBoundaryGraph n).perrin_general_bound_of_isUnitWeight
      (connected_pathGraph_add_two n) (isUnitWeight_pathEndpointBoundaryGraph n)
      (ncard_boundary_pathEndpointBoundaryGraph n).ge]
  have heq_val :
      (pathEndpointBoundaryGraph n).steklovEigenvalueFin (connected_pathGraph_add_two n)
          ⟨1, (ncard_boundary_pathEndpointBoundaryGraph n).ge⟩ =
        2 / ((n : ℝ) + 1) := by
    rw [heq_gen, minEdgeWeight_pathEndpointBoundaryGraph, boundaryVolume_pathEndpointBoundaryGraph,
      minBoundaryMeasure_pathEndpointBoundaryGraph, boundaryDiam_pathEndpointBoundaryGraph]
    push_cast; ring
  exact ⟨heq_val, heq_unit, heq_gen⟩

/-- Non-path, non-unit-weight comb sharpness witness on `pendantCombBoundaryGraph` (four-vertex comb
with spine `0 ~ 1 ~ 2` of edge weight `3`, pendant tooth `1 ~ 3` of edge weight `11`, vertex
measures `![2, 5, 2, 7]`, and boundary `{0, 2}`): $\sigma_2 = 3 / 2$, attaining exact equality in
`perrin_general_lower_bound` with nonempty interior and non-unit weights. -/
theorem perrin_general_eq_pendantCombBoundaryGraph :
    pendantCombBoundaryGraph.steklovEigenvalueFin connected_pendantCombGraph
        ⟨1, ncard_boundary_pendantCombBoundaryGraph.ge⟩ = 3 / 2 ∧
    pendantCombBoundaryGraph.steklovEigenvalueFin connected_pendantCombGraph
        ⟨1, ncard_boundary_pendantCombBoundaryGraph.ge⟩ =
      pendantCombBoundaryGraph.minEdgeWeight * pendantCombBoundaryGraph.boundaryVolume /
        ((pendantCombBoundaryGraph.boundaryVolume -
            pendantCombBoundaryGraph.minBoundaryMeasure) ^ 2 *
          (pendantCombBoundaryGraph.boundaryDiam : ℝ)) ∧
    ¬ pendantCombBoundaryGraph.IsUnitWeight ∧
    pendantCombBoundaryGraph.interior.Nonempty := by
  have hm : ∀ x ∈ pendantCombBoundaryGraph.boundary,
      pendantCombBoundaryGraph.vertexMeasure x = pendantCombBoundaryGraph.minBoundaryMeasure :=
    fun x hx ↦ by
      rw [vertexMeasure_eq_on_boundary_pendantComb x hx,
        minBoundaryMeasure_pendantCombBoundaryGraph]
  have hw : ∀ e : pendantCombBoundaryGraph.graph.edgeSet,
      e.1 ∈ pendantCombSpineWalk.edges →
        pendantCombBoundaryGraph.edgeWeight e = pendantCombBoundaryGraph.minEdgeWeight :=
    fun e he ↦ by
      rw [edgeWeight_pendantCombSpineWalk e he, minEdgeWeight_pendantCombBoundaryGraph]
  have heq_gen := pendantCombBoundaryGraph.perrin_general_eq_of_comb connected_pendantCombGraph
    ncard_boundary_pendantCombBoundaryGraph.ge ncard_boundary_pendantCombBoundaryGraph hm
    (by simp : (0 : Fin 4) ∈ pendantCombBoundaryGraph.boundary)
    (by simp : (2 : Fin 4) ∈ pendantCombBoundaryGraph.boundary)
    (by decide) isPath_pendantCombSpineWalk isComb_pendantCombSpineWalk hw
  have heq_val :
      pendantCombBoundaryGraph.steklovEigenvalueFin connected_pendantCombGraph
          ⟨1, ncard_boundary_pendantCombBoundaryGraph.ge⟩ = 3 / 2 := by
    rw [heq_gen, minEdgeWeight_pendantCombBoundaryGraph, boundaryVolume_pendantCombBoundaryGraph,
      minBoundaryMeasure_pendantCombBoundaryGraph, boundaryDiam_pendantCombBoundaryGraph]
    norm_num
  have hnot_unit : ¬ pendantCombBoundaryGraph.IsUnitWeight := fun hunit ↦ by
    have h0 := hunit.1 0; norm_num [pendantCombBoundaryGraph_vertexMeasure] at h0
  exact ⟨heq_val, heq_gen, hnot_unit, ⟨1, by simp⟩⟩

/-- On the unit-weight complete graph $K_3$ with full boundary $B = V$
(`completeThreeFullBoundary`), the second Steklov eigenvalue equals $3$. -/
theorem steklovEigenvalueFin_one_completeThreeFullBoundary :
    completeThreeFullBoundary.steklovEigenvalueFin connected_completeThreeFullBoundary
        ⟨1, ncard_boundary_completeThreeFullBoundary.symm ▸ Nat.succ_lt_succ (Nat.succ_pos 1)⟩ =
      3 := by
  let W := completeThreeFullBoundary
  have hB : 2 ≤ W.boundary.ncard :=
    ncard_boundary_completeThreeFullBoundary.symm ▸ Nat.succ_lt_succ (Nat.succ_pos 1)
  obtain ⟨f, heig, horth, hnorm, -⟩ :=
    W.exists_norm_one_eigenfunction_secondSteklov connected_completeThreeFullBoundary hB
  let u : W.ZeroForms := ⟨fun x ↦ f ⟨x, by simp [W]⟩⟩
  have hu_harm : W.IsHarmonicExtension f u := by
    refine W.isHarmonicExtension_iff.mpr ⟨fun x hx ↦ ?_, fun _ ↦ rfl⟩
    have hxnot : x ∉ W.boundary := W.mem_interior_iff.mp hx
    simp [W] at hxnot
  have hharm_eq : W.harmonicExtension connected_completeThreeFullBoundary f = u :=
    W.harmonicExtension_eq_of_isHarmonicExtension connected_completeThreeFullBoundary
      ⟨0, by simp [W]⟩ hu_harm
  have hsum_zero : ∑ y : Fin 3, u y = 0 := by
    have hinner := W.inner_boundarySpace_eq_setInner_of_eq
      (f := f) (g := W.constBoundary 1) (u := u) (v := fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [horth, completeThreeFullBoundary_boundary, W.setInner_univ] at hinner
    have hsimp : (∑ y : Fin 3, u y * 1 * W.vertexMeasure y) = ∑ y : Fin 3, u y :=
      Finset.sum_congr rfl fun y _ ↦ by simp [W]
    linarith
  have hunit : W.IsUnitWeight :=
    ⟨completeThreeFullBoundary_vertexMeasure, completeThreeFullBoundary_edgeWeight⟩
  have hsteklov_eq : W.steklovOp connected_completeThreeFullBoundary f = (3 : ℝ) • f := by
    ext x
    rw [W.steklovOp_apply_eq_neg_laplacian, hharm_eq, W.laplacian_apply,
      completeThreeFullBoundary_vertexMeasure, inv_one, one_mul,
      WeightedBoundaryGraph.BoundarySpace.smul_apply]
    have hsum_x : (∑ y : Fin 3, (u y - u x.1) * W.weight x.1 y) = -3 * f x := by
      have hcongr : (∑ y : Fin 3, (u y - u x.1) * W.weight x.1 y) = ∑ y : Fin 3, (u y - u x.1) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [W.weight_of_isUnitWeight hunit, completeThreeFullBoundary_graph]
        by_cases hxy : x.1 = y
        · subst hxy; simp
        · simp [show (⊤ : SimpleGraph (Fin 3)).Adj x.1 y from hxy]
      rw [hcongr, Finset.sum_sub_distrib, hsum_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      change (0 : ℝ) - (3 : ℕ) • f x = -3 * f x
      rw [nsmul_eq_mul]; ring
    linarith
  have h1 : ⟪W.steklovOp connected_completeThreeFullBoundary f, f⟫_ℝ =
      W.steklovEigenvalueFin connected_completeThreeFullBoundary ⟨1, hB⟩ := by
    rw [heig, real_inner_smul_left, hnorm, mul_one]
  have h2 : ⟪W.steklovOp connected_completeThreeFullBoundary f, f⟫_ℝ = 3 := by
    rw [hsteklov_eq, real_inner_smul_left, hnorm, mul_one]
  linarith

/-- Non-independent boundary strict witness on `completeThreeFullBoundary` ($K_3$ with $B = V$,
$|B| = 3$, $E(B, B) \neq \emptyset$): the general Steklov lower bound equals $3 / 4$, strictly
below $\sigma_2 = 3$. -/
theorem perrin_general_lt_completeThreeFullBoundary :
    ¬ completeThreeFullBoundary.graph.IsIndepSet completeThreeFullBoundary.boundary ∧
    completeThreeFullBoundary.minEdgeWeight * completeThreeFullBoundary.boundaryVolume /
        ((completeThreeFullBoundary.boundaryVolume -
            completeThreeFullBoundary.minBoundaryMeasure) ^ 2 *
          (completeThreeFullBoundary.boundaryDiam : ℝ)) = 3 / 4 ∧
    3 / 4 < completeThreeFullBoundary.steklovEigenvalueFin connected_completeThreeFullBoundary
        ⟨1, ncard_boundary_completeThreeFullBoundary.symm ▸ Nat.succ_lt_succ (Nat.succ_pos 1)⟩ := by
  refine ⟨not_isIndepSet_completeThreeFullBoundary, ?_, ?_⟩
  · rw [minEdgeWeight_completeThreeFullBoundary, boundaryVolume_completeThreeFullBoundary,
      minBoundaryMeasure_completeThreeFullBoundary, boundaryDiam_completeThreeFullBoundary]
    norm_num
  · rw [steklovEigenvalueFin_one_completeThreeFullBoundary]
    norm_num

end BenchmarkInstantiations

end Papers.arxiv_2504_07361
