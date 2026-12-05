module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Bong Nguyen, Huu-Quang Nguyen, "A new
   separable property of the joint numerical range of quadratic functions and its applications
   to the Smallest Enclosing Ball Problem", arXiv:2501.15399, https://arxiv.org/abs/2501.15399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2501_15399.Separability

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Compactness.Compact

/-!
# Smallest Enclosing Ball Problem via Extended $\mathcal{S}$-Lemma and Dual QP

This module applies the extended $\mathcal{S}$-lemma (`extended_sLemma_forall`) to the Smallest
Enclosing Ball (SEB) problem for an intersection of closed Euclidean balls
`K = ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)` with nonempty interior in
`EuclideanSpace ℝ (Fin n)` (`arXiv:2501.15399`, Section 4):

1. **Slater feasibility and block LMI characterization**:
   `exists_lt_norm_of_nonempty_interior_iInter_closedBall` extracts strictly positive radii and a
   strictly interior point from `(interior K).Nonempty`. Under the shifted-center rank/count
   condition `finrank < n` or `finrank = n ∧ m = n`, `closedBall_iInter_subset_iff_exists_sebLMI`
   characterizes ball inclusion `K ⊆ Metric.closedBall a r` via the block LMI
   `(sebLMI a r aᵢ rᵢ μ).PosSemidef`, while `closedBall_iInter_subset_of_sebLMI_eta` gives
   unconditional sufficiency of `(sebLMI_eta a η aᵢ rᵢ μ).PosSemidef`.
2. **Orthogonal projection onto the center span and rank reduction**:
   `closedBall_iInter_subset_starProjection` and `finrank_span_sub_starProjection_le` show that
   projecting any enclosing ball center `a` onto `W = Submodule.span ℝ (Set.range aᵢ)` preserves
   enclosure of `K` without increasing the radius and reduces the shifted-center span dimension
   to at most `Module.finrank ℝ W` (`exists_closedBall_iInter_subset_iff_exists_sebLMI_eta`).
   Conversely, `exists_finrank_span_sub_gt_finrank_span` and
   `exists_rank_condition_failure_off_span` exhibit explicit planar counterexamples showing that
   `\mathrm{rank}\{a_1 - a, \ldots, a_m - a\} \le \mathrm{rank}\{a_1, \ldots, a_m\}` can fail
   when `a ∉ W`.
3. **Dual quadratic program, existence/uniqueness, and main characterization**:
   `sebDualObj_algebraic_identity`, `sebDualObj_pos_of_mem_unitSimplex`,
   `closedBall_iInter_subset_of_mem_unitSimplex`, `convexOn_sebDualObj`, and
   `exists_isMinOn_sebDualObj` establish the convex quadratic dual over `unitSimplex m`.
   `existsUnique_isSmallestEnclosingBall` establishes existence and uniqueness of the smallest
   enclosing ball of `K`. Finally, `isSmallestEnclosingBall_of_isMinOn_sebDualObj` and
   `eq_of_isSmallestEnclosingBall_of_isMinOn_sebDualObj` prove that when
   `Module.finrank ℝ W < n` or `Module.finrank ℝ W = n ∧ n = m`, every minimizer `μ` of
   `sebDualObj aᵢ rᵢ` on `unitSimplex m` yields the unique smallest enclosing ball center
   `∑ i, μ i • aᵢ i` and radius `Real.sqrt (sebDualObj aᵢ rᵢ μ)`, illustrated on a planar
   benchmark in `exists_seb_witness_fin_two`.

## Main declarations

- `Papers.arxiv_2501_15399.exists_lt_norm_of_nonempty_interior_iInter_closedBall`.
- `Papers.arxiv_2501_15399.closedBall_iInter_subset_iff_exists_sebLMI`,
  `Papers.arxiv_2501_15399.closedBall_iInter_subset_of_sebLMI_eta`.
- `Papers.arxiv_2501_15399.closedBall_iInter_subset_starProjection`,
  `Papers.arxiv_2501_15399.finrank_span_sub_starProjection_le`,
  `Papers.arxiv_2501_15399.exists_closedBall_iInter_subset_iff_exists_sebLMI_eta`.
- `Papers.arxiv_2501_15399.exists_finrank_span_sub_gt_finrank_span`,
  `Papers.arxiv_2501_15399.exists_rank_condition_failure_off_span`.
- `Papers.arxiv_2501_15399.sebDualObj_algebraic_identity`,
  `Papers.arxiv_2501_15399.sebDualObj_pos_of_mem_unitSimplex`,
  `Papers.arxiv_2501_15399.closedBall_iInter_subset_of_mem_unitSimplex`,
  `Papers.arxiv_2501_15399.convexOn_sebDualObj`,
  `Papers.arxiv_2501_15399.exists_isMinOn_sebDualObj`.
- `Papers.arxiv_2501_15399.existsUnique_isSmallestEnclosingBall`.
- `Papers.arxiv_2501_15399.isSmallestEnclosingBall_of_isMinOn_sebDualObj`,
  `Papers.arxiv_2501_15399.eq_of_isSmallestEnclosingBall_of_isMinOn_sebDualObj`.
- `Papers.arxiv_2501_15399.exists_seb_witness_fin_two`.

## Source correspondence

Results from Section 4 of `arXiv:2501.15399`:
- Equations `\eqref{SDP1}`, `\eqref{SDP2}`: `closedBall_iInter_subset_iff_exists_sebLMI`,
  `closedBall_iInter_subset_of_sebLMI_eta`.
- Projection reduction for `\eqref{SDP3}`: `closedBall_iInter_subset_starProjection`,
  `finrank_span_sub_starProjection_le`, `exists_closedBall_iInter_subset_iff_exists_sebLMI_eta`.
- Theorem 3: `isSmallestEnclosingBall_of_isMinOn_sebDualObj`,
  `eq_of_isSmallestEnclosingBall_of_isMinOn_sebDualObj`.

## Formalization Notes

In Section 4 of `arXiv:2501.15399` (prior to `\eqref{SDP3}`), the text asserts that
`\mathrm{rank}\{a_1 - a, \ldots, a_m - a\} \le \mathrm{rank}\{a_1, \ldots, a_m\}` holds for
arbitrary centers `a ∈ ℝ^n`. This intermediate inequality fails whenever `a` lies outside
`\mathrm{span}\{a_1, \ldots, a_m\}` (see `exists_finrank_span_sub_gt_finrank_span` and
`exists_rank_condition_failure_off_span`). Nevertheless, Theorem 3 remains
valid because the orthogonal projection `a_W` of any enclosing center `a` onto
`W = \mathrm{span}\{a_1, \ldots, a_m\}` still encloses the intersection with the same radius
(`closedBall_iInter_subset_starProjection`), and at `a_W ∈ W` (in particular at the unique
optimal center `a^* ∈ W`) the rank bound `\mathrm{rank}\{a_1 - a_W, \ldots, a_m - a_W\} \le
\mathrm{rank}\{a_1, \ldots, a_m\}` does hold (`finrank_span_sub_starProjection_le`).
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace Matrix MatrixOrder Pointwise

namespace Papers.arxiv_2501_15399

/-! ### Interior Feasibility and Block LMI Characterization -/

section BallLMI

private lemma exists_unit_vec {n : ℕ} [NeZero n] :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 := by
  refine ⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, ?_⟩
  simp

/-- If the intersection `⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)` has nonempty interior in
`EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), then every radius `rᵢ i` is strictly positive and there exists
a point `x₀` strictly inside every closed ball (`‖x₀ - aᵢ i‖ < rᵢ i`). -/
theorem exists_lt_norm_of_nonempty_interior_iInter_closedBall {n m : ℕ} [NeZero n]
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (hInt : (interior (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty) :
    (∀ i : Fin m, 0 < rᵢ i) ∧
      ∃ x₀ : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, ‖x₀ - aᵢ i‖ < rᵢ i := by
  obtain ⟨x₀, hx₀⟩ := hInt
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  obtain ⟨δ, hδ_pos, hball⟩ := hx₀
  obtain ⟨u, hu_norm⟩ := exists_unit_vec (n := n)
  have hx₀_lt : ∀ i : Fin m, ‖x₀ - aᵢ i‖ < rᵢ i := by
    intro i
    by_cases hxa : x₀ = aᵢ i
    · let y : EuclideanSpace ℝ (Fin n) := x₀ + (δ / 2) • u
      have hy_ball : y ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg (by positivity)]
        linarith
      have hy_mem : y ∈ Metric.closedBall (aᵢ i) (rᵢ i) :=
        Set.mem_iInter.mp (hball hy_ball) i
      rw [Metric.mem_closedBall, dist_eq_norm, ← hxa, add_sub_cancel_left, norm_smul, hu_norm,
        mul_one, Real.norm_of_nonneg (by positivity)] at hy_mem
      rw [hxa, sub_self, norm_zero]
      linarith
    · let d : ℝ := ‖x₀ - aᵢ i‖
      have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
      let c : ℝ := (δ / 2) / d
      have hc_pos : 0 < c := by positivity
      let y : EuclideanSpace ℝ (Fin n) := x₀ + c • (x₀ - aᵢ i)
      have hy_ball : y ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hc_pos.le]
        have hcd : c * d = δ / 2 := div_mul_cancel₀ _ hd_pos.ne'
        change c * d < δ
        rw [hcd]
        linarith
      have hy_mem : y ∈ Metric.closedBall (aᵢ i) (rᵢ i) :=
        Set.mem_iInter.mp (hball hy_ball) i
      rw [Metric.mem_closedBall, dist_eq_norm] at hy_mem
      have hy_diff : y - aᵢ i = (1 + c) • (x₀ - aᵢ i) := by
        dsimp [y]
        rw [add_smul, one_smul]
        abel
      have h1c_pos : 0 < 1 + c := by linarith
      rw [hy_diff, norm_smul, Real.norm_of_nonneg h1c_pos.le] at hy_mem
      have hcd : (1 + c) * d = d + δ / 2 := by
        dsimp [c]
        rw [add_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
      change (1 + c) * d ≤ rᵢ i at hy_mem
      rw [hcd] at hy_mem
      change d < rᵢ i
      linarith
  exact ⟨fun i ↦ lt_of_le_of_lt (norm_nonneg _) (hx₀_lt i), ⟨x₀, hx₀_lt⟩⟩

/-- Under nonempty interior of `⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)`, positive radius
`0 < r`, and the shifted-center rank/count condition `finrank < n` or `finrank = n ∧ m = n`,
inclusion of the ball intersection in `Metric.closedBall a r` is equivalent to the existence of
nonnegative multipliers `μ : Fin m → ℝ` making `sebLMI a r aᵢ rᵢ μ` positive semidefinite. -/
theorem closedBall_iInter_subset_iff_exists_sebLMI {n m : ℕ} [NeZero n]
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (hInt : (interior (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty)
    (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) < n ∨
      (Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) = n ∧ m = n)) :
    (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆ Metric.closedBall a r) ↔
      ∃ μ : Fin m → ℝ, (∀ i : Fin m, 0 ≤ μ i) ∧ (sebLMI a r aᵢ rᵢ μ).PosSemidef := by
  obtain ⟨hrᵢ_pos, x₀, hx₀⟩ :=
    exists_lt_norm_of_nonempty_interior_iInter_closedBall aᵢ rᵢ hInt
  let θ : ℝ := ‖a‖ ^ 2 - r ^ 2
  let θᵢ : Fin m → ℝ := fun i ↦ ‖aᵢ i‖ ^ 2 - rᵢ i ^ 2
  have hSlater : ∃ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x < 0 := by
    refine ⟨x₀, fun i ↦ ?_⟩
    rw [unitQuad_sub_norm_sq]
    have hsq : ‖x₀ - aᵢ i‖ ^ 2 < rᵢ i ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (x₀ - aᵢ i), hx₀ i]) (hx₀ i)
    linarith
  have hsub_iff :
      (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆ Metric.closedBall a r) ↔
        ∀ x : EuclideanSpace ℝ (Fin n),
          (∀ i : Fin m, unitQuad (aᵢ i) (θᵢ i) x ≤ 0) → unitQuad a θ x ≤ 0 := by
    simp only [Set.subset_def, Set.mem_iInter, Metric.mem_closedBall, dist_eq_norm]
    refine forall_congr' fun x ↦ ?_
    have ha_iff : ‖x - a‖ ≤ r ↔ unitQuad a θ x ≤ 0 := by
      rw [unitQuad_sub_norm_sq, sub_nonpos, sq_le_sq₀ (norm_nonneg _) hr.le]
    have haᵢ_iff : ∀ i : Fin m, ‖x - aᵢ i‖ ≤ rᵢ i ↔ unitQuad (aᵢ i) (θᵢ i) x ≤ 0 := fun i ↦ by
      rw [unitQuad_sub_norm_sq, sub_nonpos, sq_le_sq₀ (norm_nonneg _) (hrᵢ_pos i).le]
    simp_rw [ha_iff, haᵢ_iff]
  rw [hsub_iff, extended_sLemma_forall a θ aᵢ θᵢ hSlater hrank]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  rw [sebLMI_posSemidef_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [θ, θᵢ, unitQuad_sub_norm_sq]
  constructor <;> intro h <;> linarith

/-- Unconditional sufficiency of the block LMI `sebLMI_eta`: if `0 < η`, `∀ i, 0 ≤ μ i`, and
`(sebLMI_eta a η aᵢ rᵢ μ).PosSemidef`, then `⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)` is
contained in `Metric.closedBall a (Real.sqrt η)`. -/
theorem closedBall_iInter_subset_of_sebLMI_eta {n m : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) (η : ℝ) (hη : 0 < η)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) (μ : Fin m → ℝ)
    (hμ : ∀ i : Fin m, 0 ≤ μ i)
    (hpsd : (sebLMI_eta a η aᵢ rᵢ μ).PosSemidef) :
    ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆ Metric.closedBall a (Real.sqrt η) := by
  intro x hx
  rw [Set.mem_iInter] at hx
  have hquad := (sebLMI_eta_posSemidef_iff a η aᵢ rᵢ μ).mp hpsd x
  have hsum_nonpos : ∑ i : Fin m, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) ?_
    have hxi : ‖x - aᵢ i‖ ≤ rᵢ i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx i
    have hrᵢ_nonneg : 0 ≤ rᵢ i := le_trans (norm_nonneg _) hxi
    have hsq : ‖x - aᵢ i‖ ^ 2 ≤ rᵢ i ^ 2 := (sq_le_sq₀ (norm_nonneg _) hrᵢ_nonneg).mpr hxi
    linarith
  have hxa_sq : ‖x - a‖ ^ 2 ≤ (Real.sqrt η) ^ 2 := by
    rw [Real.sq_sqrt hη.le]
    linarith
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (abs_le_of_sq_le_sq' hxa_sq (Real.sqrt_nonneg η)).2

end BallLMI

/-! ### Orthogonal Projection onto Center Span and Rank Counterexamples -/

section ProjectionAndCounterexamples

private lemma norm_sq_sub_eq_of_mem_orthogonal {n : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ W) (hv : v ∈ Wᗮ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hinner : ⟪u, v⟫_ℝ = 0 := inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' W v).mp hv u hu)
  rw [norm_add_sq_real, hinner]
  ring

/-- Projecting an enclosing ball center `a` orthogonally onto `Submodule.span ℝ (Set.range aᵢ)`
preserves enclosure of `⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)` with the same radius `r`.
-/
theorem closedBall_iInter_subset_starProjection {n m : ℕ}
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hsub : ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆ Metric.closedBall a r) :
    ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆
      Metric.closedBall (Submodule.starProjection (Submodule.span ℝ (Set.range aᵢ)) a) r := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range aᵢ)
  let a_W : EuclideanSpace ℝ (Fin n) := W.starProjection a
  have ha_W_mem : a_W ∈ W := W.starProjection_apply_mem a
  have ha_orth : a - a_W ∈ Wᗮ := W.sub_starProjection_mem_orthogonal a
  intro x hx
  let x_W : EuclideanSpace ℝ (Fin n) := W.starProjection x
  have hx_W_mem : x_W ∈ W := W.starProjection_apply_mem x
  have hx_orth : x - x_W ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
  let x' : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • x_W - x
  have hx'_mem : x' ∈ ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) := by
    rw [Set.mem_iInter] at hx ⊢
    intro i
    have hai_mem : aᵢ i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hdiff_W : x_W - aᵢ i ∈ W := W.sub_mem hx_W_mem hai_mem
    have hneg_orth : -(x - x_W) ∈ Wᗮ := Wᗮ.neg_mem hx_orth
    have hx_split : x - aᵢ i = (x_W - aᵢ i) + (x - x_W) := by abel
    have hx'_split : x' - aᵢ i = (x_W - aᵢ i) + -(x - x_W) := by
      dsimp [x']
      rw [two_smul]
      abel
    have hnorm_sq_eq : ‖x' - aᵢ i‖ ^ 2 = ‖x - aᵢ i‖ ^ 2 := by
      rw [hx'_split, hx_split, norm_sq_sub_eq_of_mem_orthogonal hdiff_W hneg_orth,
        norm_sq_sub_eq_of_mem_orthogonal hdiff_W hx_orth, norm_neg]
    have hnorm_eq : ‖x' - aᵢ i‖ = ‖x - aᵢ i‖ := by
      have h1 : Real.sqrt (‖x' - aᵢ i‖ ^ 2) = Real.sqrt (‖x - aᵢ i‖ ^ 2) :=
        congrArg Real.sqrt hnorm_sq_eq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
    have hxi : ‖x - aᵢ i‖ ≤ rᵢ i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx i
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm_eq]
    exact hxi
  have hxa : ‖x - a‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hsub hx
  have hx'a : ‖x' - a‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hsub hx'_mem
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg _) hxa
  have hxa_sq : ‖x - a‖ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (norm_nonneg _) hr_nonneg).mpr hxa
  have hx'a_sq : ‖x' - a‖ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (norm_nonneg _) hr_nonneg).mpr hx'a
  have hxaW_mem : x_W - a_W ∈ W := W.sub_mem hx_W_mem ha_W_mem
  have horth_sub : (x - x_W) - (a - a_W) ∈ Wᗮ := Wᗮ.sub_mem hx_orth ha_orth
  have horth_neg_sub : -(x - x_W) - (a - a_W) ∈ Wᗮ := Wᗮ.sub_mem (Wᗮ.neg_mem hx_orth) ha_orth
  have hxa_split : x - a = (x_W - a_W) + ((x - x_W) - (a - a_W)) := by abel
  have hx'a_split : x' - a = (x_W - a_W) + (-(x - x_W) - (a - a_W)) := by
    dsimp [x']
    rw [two_smul]
    abel
  have hxaW_split : x - a_W = (x_W - a_W) + (x - x_W) := by abel
  have hxa_orth_sq : ‖x - a‖ ^ 2 = ‖x_W - a_W‖ ^ 2 + ‖(x - x_W) - (a - a_W)‖ ^ 2 := by
    rw [hxa_split]
    exact norm_sq_sub_eq_of_mem_orthogonal hxaW_mem horth_sub
  have hx'a_orth_sq :
      ‖x' - a‖ ^ 2 = ‖x_W - a_W‖ ^ 2 + ‖-(x - x_W) - (a - a_W)‖ ^ 2 := by
    rw [hx'a_split]
    exact norm_sq_sub_eq_of_mem_orthogonal hxaW_mem horth_neg_sub
  have hxaW_orth_sq : ‖x - a_W‖ ^ 2 = ‖x_W - a_W‖ ^ 2 + ‖x - x_W‖ ^ 2 := by
    rw [hxaW_split]
    exact norm_sq_sub_eq_of_mem_orthogonal hxaW_mem hx_orth
  have hpara :
      ‖(x - x_W) - (a - a_W)‖ ^ 2 + ‖-(x - x_W) - (a - a_W)‖ ^ 2 =
        2 * ‖x - x_W‖ ^ 2 + 2 * ‖a - a_W‖ ^ 2 := by
    have hneg_norm : ‖-(x - x_W) - (a - a_W)‖ = ‖(x - x_W) + (a - a_W)‖ := by
      rw [← norm_neg]
      congr 1
      abel
    rw [hneg_norm, norm_sub_sq_real, norm_add_sq_real]
    ring
  have hineq_sq : 2 * ‖x - a_W‖ ^ 2 ≤ ‖x - a‖ ^ 2 + ‖x' - a‖ ^ 2 := by
    rw [hxa_orth_sq, hx'a_orth_sq, hxaW_orth_sq]
    have ha_sq_nonneg : 0 ≤ ‖a - a_W‖ ^ 2 := sq_nonneg _
    linarith [hpara]
  have hxaW_sq : ‖x - a_W‖ ^ 2 ≤ r ^ 2 := by linarith
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) hr_nonneg).mp hxaW_sq

/-- Shifting the centers `aᵢ` by the orthogonal projection `Submodule.starProjection W a` onto
`W = Submodule.span ℝ (Set.range aᵢ)` produces a span of dimension at most
`Module.finrank ℝ W`. -/
theorem finrank_span_sub_starProjection_le {n m : ℕ}
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦
      aᵢ i - Submodule.starProjection (Submodule.span ℝ (Set.range aᵢ)) a)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range aᵢ)
  have hle : Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - W.starProjection a) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact W.sub_mem (Submodule.subset_span ⟨i, rfl⟩) (W.starProjection_apply_mem a)
  exact Submodule.finrank_mono hle

private lemma shifted_rank_cond_of_span_rank_cond {n m : ℕ}
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n))
    (hle : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) < n ∨
      (Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) = n ∧ n = m)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) < n ∨
      (Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) = n ∧ m = n) := by
  rcases hrank with hlt | ⟨heq, hnm⟩
  · exact Or.inl (lt_of_le_of_lt hle hlt)
  · have hle_n :
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) ≤ n :=
      hle.trans_eq heq
    rcases lt_or_eq_of_le hle_n with hlt_n | heq_n
    · exact Or.inl hlt_n
    · exact Or.inr ⟨heq_n, hnm.symm⟩

/-- For `η > 0`, under nonempty interior of `⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)` and
the center-span rank/count condition `finrank < n` or `finrank = n ∧ n = m`, existence of an
enclosing ball of radius `Real.sqrt η` is equivalent to feasibility of `sebLMI_eta a η aᵢ rᵢ μ`
with `μ ≥ 0`. -/
theorem exists_closedBall_iInter_subset_iff_exists_sebLMI_eta {n m : ℕ} [NeZero n]
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (hInt : (interior (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) < n ∨
      (Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) = n ∧ n = m))
    (η : ℝ) (hη : 0 < η) :
    (∃ a : EuclideanSpace ℝ (Fin n),
        ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆ Metric.closedBall a (Real.sqrt η)) ↔
      ∃ (a : EuclideanSpace ℝ (Fin n)) (μ : Fin m → ℝ),
        (∀ i : Fin m, 0 ≤ μ i) ∧ (sebLMI_eta a η aᵢ rᵢ μ).PosSemidef := by
  constructor
  · rintro ⟨a, hsub⟩
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range aᵢ)
    let a_W : EuclideanSpace ℝ (Fin n) := W.starProjection a
    have hsub_W :
        ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆ Metric.closedBall a_W (Real.sqrt η) :=
      closedBall_iInter_subset_starProjection aᵢ rᵢ a (Real.sqrt η) hsub
    have hrank_W := shifted_rank_cond_of_span_rank_cond aᵢ a_W
      (finrank_span_sub_starProjection_le aᵢ a) hrank
    obtain ⟨μ, hμ, hpsd⟩ :=
      (closedBall_iInter_subset_iff_exists_sebLMI aᵢ rᵢ hInt a_W (Real.sqrt η)
        (Real.sqrt_pos.mpr hη) hrank_W).mp hsub_W
    rw [sebLMI_def, Real.sq_sqrt hη.le] at hpsd
    exact ⟨a_W, μ, hμ, hpsd⟩
  · rintro ⟨a, μ, hμ, hpsd⟩
    exact ⟨a, closedBall_iInter_subset_of_sebLMI_eta a η hη aᵢ rᵢ μ hμ hpsd⟩

/-- Counterexample to the inequality
`\mathrm{rank}\{a_1 - a, a_2 - a\} \le \mathrm{rank}\{a_1, a_2\}` when `a` lies outside
`\mathrm{span}\{a_1, a_2\}`: in `EuclideanSpace ℝ (Fin 2)` with `a₁ = (1, 0)`, `a₂ = (2, 0)`, and
`a = (0, 1)`, the unshifted span has dimension `1` while the shifted span has dimension `2`. -/
theorem exists_finrank_span_sub_gt_finrank_span :
    ∃ (a : EuclideanSpace ℝ (Fin 2)) (aᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) = 1 ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin 2 ↦ aᵢ i - a)) = 2 ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) <
          Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin 2 ↦ aᵢ i - a)) := by
  let a : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  let a₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let a₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
  let aᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![a₁, a₂]
  have hspan1 : Submodule.span ℝ (Set.range aᵢ) = Submodule.span ℝ {a₁} := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (Set.mem_singleton a₁)
      · have ha₂ : a₂ = (2 : ℝ) • a₁ := by
          ext j
          fin_cases j <;> simp [a₁, a₂]
        change a₂ ∈ Submodule.span ℝ {a₁}
        rw [ha₂]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a₁))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨0, rfl⟩
  have ha₁_ne : a₁ ≠ 0 := by
    intro h0
    have hcoord : a₁ 0 = 0 := by rw [h0]; rfl
    simp [a₁] at hcoord
  have hr1 : Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) = 1 := by
    rw [hspan1, finrank_span_singleton ha₁_ne]
  have hspan2 : Submodule.span ℝ (Set.range fun i : Fin 2 ↦ aᵢ i - a) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (x 1 + x 0) • (aᵢ 1 - a) - (2 * x 1 + x 0) • (aᵢ 0 - a) := by
      ext j
      fin_cases j
      · simp [a, a₁, a₂, aᵢ]
        ring
      · simp [a, a₁, a₂, aᵢ]
        ring
    rw [hx]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  have hr2 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin 2 ↦ aᵢ i - a)) = 2 := by
    rw [hspan2, finrank_top, finrank_euclideanSpace_fin]
  exact ⟨a, aᵢ, hr1, hr2, by omega⟩

/-- Counterexample showing that the unshifted center-span rank condition `finrank < n` can hold
while the shifted center-span rank condition `finrank < n ∨ (finrank = n ∧ m = n)` fails for an
off-span center `a`: in `EuclideanSpace ℝ (Fin 2)` (`n = 2`) with `m = 3`,
`aᵢ = ![(1, 0), (2, 0), (3, 0)]`, and `a = (0, 1)`, the unshifted span has dimension `1 < 2`,
whereas the shifted span has dimension `2 = n` with `m ≠ n`. -/
theorem exists_rank_condition_failure_off_span :
    ∃ (n m : ℕ) (a : EuclideanSpace ℝ (Fin n)) (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) = 1 ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) < n ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) = n ∧
        m ≠ n := by
  let a : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  let a₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let a₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
  let a₃ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 0]
  let aᵢ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![a₁, a₂, a₃]
  have hspan1 : Submodule.span ℝ (Set.range aᵢ) = Submodule.span ℝ {a₁} := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (Set.mem_singleton a₁)
      · have ha₂ : a₂ = (2 : ℝ) • a₁ := by
          ext j
          fin_cases j <;> simp [a₁, a₂]
        change a₂ ∈ Submodule.span ℝ {a₁}
        rw [ha₂]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a₁))
      · have ha₃ : a₃ = (3 : ℝ) • a₁ := by
          ext j
          fin_cases j <;> simp [a₁, a₃]
        change a₃ ∈ Submodule.span ℝ {a₁}
        rw [ha₃]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a₁))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨0, rfl⟩
  have ha₁_ne : a₁ ≠ 0 := by
    intro h0
    have hcoord : a₁ 0 = 0 := by rw [h0]; rfl
    simp [a₁] at hcoord
  have hr1 : Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) = 1 := by
    rw [hspan1, finrank_span_singleton ha₁_ne]
  have hspan2 : Submodule.span ℝ (Set.range fun i : Fin 3 ↦ aᵢ i - a) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (x 1 + x 0) • (aᵢ 1 - a) - (2 * x 1 + x 0) • (aᵢ 0 - a) := by
      ext j
      fin_cases j
      · simp [a, a₁, a₂, aᵢ]
        ring
      · simp [a, a₁, a₂, aᵢ]
        ring
    rw [hx]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  have hr2 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin 3 ↦ aᵢ i - a)) = 2 := by
    rw [hspan2, finrank_top, finrank_euclideanSpace_fin]
  exact ⟨2, 3, a, aᵢ, hr1, by omega, hr2, by omega⟩

end ProjectionAndCounterexamples

/-! ### Dual Quadratic Program and Smallest Enclosing Ball Existence/Uniqueness -/

section DualQPAndExistence

/-- Algebraic completing-the-square identity for the dual quadratic objective `sebDualObj`:
whenever `∑ i : Fin m, μ i = 1`, for every `x : EuclideanSpace ℝ (Fin n)`,
`‖x - ∑ i, μ i • aᵢ i‖ ^ 2 = sebDualObj aᵢ rᵢ μ + ∑ i, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2)`. -/
theorem sebDualObj_algebraic_identity {n m : ℕ}
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    {μ : Fin m → ℝ} (hμ : ∑ i : Fin m, μ i = 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - ∑ i : Fin m, μ i • aᵢ i‖ ^ 2 =
      sebDualObj aᵢ rᵢ μ + ∑ i : Fin m, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2) := by
  let a_μ : EuclideanSpace ℝ (Fin n) := ∑ i : Fin m, μ i • aᵢ i
  have hxa : ‖x - a_μ‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪a_μ, x⟫_ℝ + ‖a_μ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner_a : ⟪a_μ, x⟫_ℝ = ∑ i : Fin m, μ i * ⟪aᵢ i, x⟫_ℝ := by
    simp only [a_μ, sum_inner, real_inner_smul_left]
  have hxai : ∀ i : Fin m, ‖x - aᵢ i‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪aᵢ i, x⟫_ℝ + ‖aᵢ i‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, real_inner_comm]
  have hsum_split :
      ∑ i : Fin m, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2) =
        (∑ i : Fin m, μ i) * ‖x‖ ^ 2 - 2 * (∑ i : Fin m, μ i * ⟪aᵢ i, x⟫_ℝ) +
          ∑ i : Fin m, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2) := by
    have hterm : ∀ i : Fin m,
        μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2) =
          μ i * ‖x‖ ^ 2 - 2 * (μ i * ⟪aᵢ i, x⟫_ℝ) + μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2) := fun i ↦ by
      rw [hxai i]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
  change ‖x - a_μ‖ ^ 2 =
    (‖a_μ‖ ^ 2 - ∑ i : Fin m, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2)) +
      ∑ i : Fin m, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2)
  rw [hxa, hinner_a, hsum_split, hμ, one_mul]
  ring

/-- Under nonempty interior of `⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)` (`n ≥ 1`), the
dual quadratic objective `sebDualObj aᵢ rᵢ μ` is strictly positive on `unitSimplex m`. -/
theorem sebDualObj_pos_of_mem_unitSimplex {n m : ℕ} [NeZero n]
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (hInt : (interior (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty)
    {μ : Fin m → ℝ} (hμ : μ ∈ unitSimplex m) :
    0 < sebDualObj aᵢ rᵢ μ := by
  rw [mem_unitSimplex_iff] at hμ
  obtain ⟨hμ_nonneg, hμ_sum⟩ := hμ
  obtain ⟨_, x₀, hx₀⟩ :=
    exists_lt_norm_of_nonempty_interior_iInter_closedBall aᵢ rᵢ hInt
  have hid := sebDualObj_algebraic_identity aᵢ rᵢ hμ_sum x₀
  have hterm_nonpos : ∀ i : Fin m, μ i * (‖x₀ - aᵢ i‖ ^ 2 - rᵢ i ^ 2) ≤ 0 := fun i ↦ by
    have hsq : ‖x₀ - aᵢ i‖ ^ 2 < rᵢ i ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (x₀ - aᵢ i), hx₀ i]) (hx₀ i)
    exact mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg i) (by linarith)
  have hi₀ : ∃ i₀ : Fin m, 0 < μ i₀ := by
    by_contra! hle
    have hsum_le : ∑ i : Fin m, μ i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := hi₀
  have hi₀_lt : μ i₀ * (‖x₀ - aᵢ i₀‖ ^ 2 - rᵢ i₀ ^ 2) < 0 := by
    have hsq : ‖x₀ - aᵢ i₀‖ ^ 2 < rᵢ i₀ ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (x₀ - aᵢ i₀), hx₀ i₀]) (hx₀ i₀)
    exact mul_neg_of_pos_of_neg hi₀_pos (by linarith)
  have hle_single :
      -(μ i₀ * (‖x₀ - aᵢ i₀‖ ^ 2 - rᵢ i₀ ^ 2)) ≤
        ∑ i : Fin m, -(μ i * (‖x₀ - aᵢ i‖ ^ 2 - rᵢ i ^ 2)) :=
    Finset.single_le_sum (fun i _ ↦ neg_nonneg.mpr (hterm_nonpos i)) (Finset.mem_univ i₀)
  rw [Finset.sum_neg_distrib] at hle_single
  have hsum_lt : ∑ i : Fin m, μ i * (‖x₀ - aᵢ i‖ ^ 2 - rᵢ i ^ 2) < 0 := by linarith
  have hnorm_nonneg : 0 ≤ ‖x₀ - ∑ i : Fin m, μ i • aᵢ i‖ ^ 2 := sq_nonneg _
  linarith

/-- Under nonempty interior of `⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)`, every
`μ ∈ unitSimplex m` yields an enclosing ball centered at `∑ i, μ i • aᵢ i` with radius
`Real.sqrt (sebDualObj aᵢ rᵢ μ)`. -/
theorem closedBall_iInter_subset_of_mem_unitSimplex {n m : ℕ} [NeZero n]
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (hInt : (interior (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty)
    {μ : Fin m → ℝ} (hμ : μ ∈ unitSimplex m) :
    ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆
      Metric.closedBall (∑ i : Fin m, μ i • aᵢ i) (Real.sqrt (sebDualObj aᵢ rᵢ μ)) := by
  have hobj_pos : 0 < sebDualObj aᵢ rᵢ μ :=
    sebDualObj_pos_of_mem_unitSimplex aᵢ rᵢ hInt hμ
  rw [mem_unitSimplex_iff] at hμ
  intro x hx
  rw [Set.mem_iInter] at hx
  have hsum_nonpos : ∑ i : Fin m, μ i * (‖x - aᵢ i‖ ^ 2 - rᵢ i ^ 2) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ.1 i) ?_
    have hxi : ‖x - aᵢ i‖ ≤ rᵢ i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx i
    have hrᵢ_nonneg : 0 ≤ rᵢ i := le_trans (norm_nonneg _) hxi
    have hsq : ‖x - aᵢ i‖ ^ 2 ≤ rᵢ i ^ 2 := (sq_le_sq₀ (norm_nonneg _) hrᵢ_nonneg).mpr hxi
    linarith
  have hid := sebDualObj_algebraic_identity aᵢ rᵢ hμ.2 x
  have hsq_le : ‖x - ∑ i : Fin m, μ i • aᵢ i‖ ^ 2 ≤ (Real.sqrt (sebDualObj aᵢ rᵢ μ)) ^ 2 := by
    rw [Real.sq_sqrt hobj_pos.le]
    linarith
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (abs_le_of_sq_le_sq' hsq_le (Real.sqrt_nonneg _)).2

/-- The dual quadratic objective `sebDualObj aᵢ rᵢ` is convex on `Set.univ`. -/
theorem convexOn_sebDualObj {n m : ℕ}
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (sebDualObj aᵢ rᵢ) := by
  refine ⟨convex_univ, fun μ _ ν _ p q hp hq hpq ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin n) := ∑ i : Fin m, μ i • aᵢ i
  let v : EuclideanSpace ℝ (Fin n) := ∑ i : Fin m, ν i • aᵢ i
  have huv : (∑ i : Fin m, (p • μ + q • ν) i • aᵢ i) = p • u + q • v := by
    simp only [u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]
  have hlin :
      (∑ i : Fin m, (p • μ + q • ν) i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2)) =
        p * (∑ i : Fin m, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2)) +
          q * (∑ i : Fin m, ν i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnorm_sq : ‖p • u + q • v‖ ^ 2 =
      p ^ 2 * ‖u‖ ^ 2 + 2 * p * q * ⟪u, v⟫_ℝ + q ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hp,
      Real.norm_of_nonneg hq, real_inner_smul_left, real_inner_smul_right]
    ring
  have hp_sq : p - p ^ 2 = p * q := by
    calc p - p ^ 2 = p * (1 - p) := by ring
      _ = p * q := by rw [← hpq, add_sub_cancel_left]
  have hq_sq : q - q ^ 2 = p * q := by
    calc q - q ^ 2 = q * (1 - q) := by ring
      _ = q * p := by rw [← hpq, add_sub_cancel_right]
      _ = p * q := by ring
  have hquad_diff :
      p * ‖u‖ ^ 2 + q * ‖v‖ ^ 2 - ‖p • u + q • v‖ ^ 2 = p * q * ‖u - v‖ ^ 2 := by
    rw [hnorm_sq, norm_sub_sq_real]
    calc
      p * ‖u‖ ^ 2 + q * ‖v‖ ^ 2 -
          (p ^ 2 * ‖u‖ ^ 2 + 2 * p * q * ⟪u, v⟫_ℝ + q ^ 2 * ‖v‖ ^ 2)
        = (p - p ^ 2) * ‖u‖ ^ 2 - 2 * (p * q) * ⟪u, v⟫_ℝ + (q - q ^ 2) * ‖v‖ ^ 2 := by ring
      _ = p * q * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by
          rw [hp_sq, hq_sq]
          ring
  have hnonneg : 0 ≤ p * q * ‖u - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg hp hq) (sq_nonneg _)
  simp only [smul_eq_mul, sebDualObj_apply, huv, hlin]
  change (‖p • u + q • v‖ ^ 2 -
      (p * ∑ i, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2) + q * ∑ i, ν i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2))) ≤
    p * (‖u‖ ^ 2 - ∑ i, μ i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2)) +
      q * (‖v‖ ^ 2 - ∑ i, ν i * (‖aᵢ i‖ ^ 2 - rᵢ i ^ 2))
  linarith

/-- For `m ≥ 1`, `sebDualObj aᵢ rᵢ` attains its minimum on the compact simplex `unitSimplex m`. -/
theorem exists_isMinOn_sebDualObj {n m : ℕ} [NeZero m]
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ) :
    ∃ μ ∈ unitSimplex m, IsMinOn (sebDualObj aᵢ rᵢ) (unitSimplex m) μ := by
  have hcont : Continuous (sebDualObj aᵢ rᵢ) := by
    rw [sebDualObj_def]
    fun_prop
  exact (isCompact_unitSimplex m).exists_isMinOn (nonempty_unitSimplex m) hcont.continuousOn

private lemma unique_isSmallestEnclosingBall {n m : ℕ} [NeZero n]
    {aᵢ : Fin m → EuclideanSpace ℝ (Fin n)} {rᵢ : Fin m → ℝ}
    (hInt : (interior (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty)
    {a₁ a₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (h₁ : IsSmallestEnclosingBall (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)) a₁ r₁)
    (h₂ : IsSmallestEnclosingBall (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)) a₂ r₂) :
    a₁ = a₂ ∧ r₁ = r₂ := by
  have hr_eq : r₁ = r₂ := le_antisymm (h₁.2.2 a₂ r₂ h₂.1 h₂.2.1) (h₂.2.2 a₁ r₁ h₁.1 h₁.2.1)
  refine ⟨?_, hr_eq⟩
  subst hr_eq
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := hInt
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  obtain ⟨δ, hδ_pos, hball⟩ := hx₀
  obtain ⟨u, hu_norm⟩ := exists_unit_vec (n := n)
  let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (a₁ + a₂)
  have hpara_mid : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x - mid‖ ^ 2 + (1 / 4 : ℝ) * ‖a₁ - a₂‖ ^ 2 =
        (1 / 2 : ℝ) * ‖x - a₁‖ ^ 2 + (1 / 2 : ℝ) * ‖x - a₂‖ ^ 2 := by
    intro x
    have h1 : x - mid = (1 / 2 : ℝ) • ((x - a₁) + (x - a₂)) := by
      dsimp [mid]
      module
    have h2 : a₁ - a₂ = (x - a₂) - (x - a₁) := by abel
    rw [h1, h2, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hnorm_sum :
        ‖(x - a₁) + (x - a₂)‖ ^ 2 + ‖(x - a₂) - (x - a₁)‖ ^ 2 =
          2 * ‖x - a₁‖ ^ 2 + 2 * ‖x - a₂‖ ^ 2 := by
      have hadd := norm_add_sq_real (x - a₁) (x - a₂)
      have hsub := norm_sub_sq_real (x - a₁) (x - a₂)
      rw [norm_sub_rev (x - a₂) (x - a₁)]
      linarith
    linarith
  let y1 : EuclideanSpace ℝ (Fin n) := x₀ + (δ / 2) • u
  let y2 : EuclideanSpace ℝ (Fin n) := x₀ - (δ / 2) • u
  have hy1_ball : y1 ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hy2_ball : y2 ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hy1_bound : ‖y1 - mid‖ ^ 2 + (1 / 4 : ℝ) * ‖a₁ - a₂‖ ^ 2 ≤ r₁ ^ 2 := by
    have h1 : ‖y1 - a₁‖ ≤ r₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using h₁.2.1 (hball hy1_ball)
    have h2 : ‖y1 - a₂‖ ≤ r₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using h₂.2.1 (hball hy1_ball)
    have h1_sq : ‖y1 - a₁‖ ^ 2 ≤ r₁ ^ 2 := (sq_le_sq₀ (norm_nonneg _) h₁.1.le).mpr h1
    have h2_sq : ‖y1 - a₂‖ ^ 2 ≤ r₁ ^ 2 := (sq_le_sq₀ (norm_nonneg _) h₁.1.le).mpr h2
    linarith [hpara_mid y1]
  have hy2_bound : ‖y2 - mid‖ ^ 2 + (1 / 4 : ℝ) * ‖a₁ - a₂‖ ^ 2 ≤ r₁ ^ 2 := by
    have h1 : ‖y2 - a₁‖ ≤ r₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using h₁.2.1 (hball hy2_ball)
    have h2 : ‖y2 - a₂‖ ≤ r₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using h₂.2.1 (hball hy2_ball)
    have h1_sq : ‖y2 - a₁‖ ^ 2 ≤ r₁ ^ 2 := (sq_le_sq₀ (norm_nonneg _) h₁.1.le).mpr h1
    have h2_sq : ‖y2 - a₂‖ ^ 2 ≤ r₁ ^ 2 := (sq_le_sq₀ (norm_nonneg _) h₁.1.le).mpr h2
    linarith [hpara_mid y2]
  have hy_para :
      ‖y1 - mid‖ ^ 2 + ‖y2 - mid‖ ^ 2 = 2 * ‖x₀ - mid‖ ^ 2 + 2 * (δ / 2) ^ 2 := by
    have hp : y1 - mid = (x₀ - mid) + (δ / 2) • u := by dsimp [y1]; abel
    have hm : y2 - mid = (x₀ - mid) - (δ / 2) • u := by dsimp [y2]; abel
    have hadd := norm_add_sq_real (x₀ - mid) ((δ / 2) • u)
    have hsub := norm_sub_sq_real (x₀ - mid) ((δ / 2) • u)
    have hsu : ‖(δ / 2) • u‖ = δ / 2 := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [hp, hm, hadd, hsub, hsu]
    ring
  have hrad_sq_pos : 0 < r₁ ^ 2 - (1 / 4 : ℝ) * ‖a₁ - a₂‖ ^ 2 := by
    have hxm_nonneg : 0 ≤ ‖x₀ - mid‖ ^ 2 := sq_nonneg _
    have hδ_sq_pos : 0 < (δ / 2) ^ 2 := by positivity
    linarith
  let r' : ℝ := Real.sqrt (r₁ ^ 2 - (1 / 4 : ℝ) * ‖a₁ - a₂‖ ^ 2)
  have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hrad_sq_pos
  have ha₁₂_pos : 0 < (1 / 4 : ℝ) * ‖a₁ - a₂‖ ^ 2 := by
    have hnorm_pos : 0 < ‖a₁ - a₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have hr'_lt : r' < r₁ := by
    have hsq_lt : r₁ ^ 2 - (1 / 4 : ℝ) * ‖a₁ - a₂‖ ^ 2 < r₁ ^ 2 := by linarith
    have hsqrt_lt := Real.sqrt_lt_sqrt hrad_sq_pos.le hsq_lt
    rwa [Real.sqrt_sq h₁.1.le] at hsqrt_lt
  have hsub_mid : ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆ Metric.closedBall mid r' := by
    intro x hx
    have h1 : ‖x - a₁‖ ≤ r₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using h₁.2.1 hx
    have h2 : ‖x - a₂‖ ≤ r₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using h₂.2.1 hx
    have h1_sq : ‖x - a₁‖ ^ 2 ≤ r₁ ^ 2 := (sq_le_sq₀ (norm_nonneg _) h₁.1.le).mpr h1
    have h2_sq : ‖x - a₂‖ ^ 2 ≤ r₁ ^ 2 := (sq_le_sq₀ (norm_nonneg _) h₁.1.le).mpr h2
    have hxm_sq : ‖x - mid‖ ^ 2 ≤ r' ^ 2 := by
      dsimp [r']
      rw [Real.sq_sqrt hrad_sq_pos.le]
      linarith [hpara_mid x]
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (abs_le_of_sq_le_sq' hxm_sq hr'_pos.le).2
  have hr₁_le : r₁ ≤ r' := h₁.2.2 mid r' hr'_pos hsub_mid
  linarith

/-- Existence and uniqueness of the smallest enclosing ball for an intersection
`⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)` with nonempty interior (`n, m ≥ 1`). -/
theorem existsUnique_isSmallestEnclosingBall {n m : ℕ} [NeZero n] [NeZero m]
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (hInt : (interior (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty) :
    ∃! p : EuclideanSpace ℝ (Fin n) × ℝ,
      IsSmallestEnclosingBall (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)) p.1 p.2 := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)
  obtain ⟨x₀, hx₀⟩ := hInt
  have hx₀_int : x₀ ∈ interior K := hx₀
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
  obtain ⟨δ, hδ_pos, hball⟩ := hx₀
  have hx₀_K : x₀ ∈ K := hball (Metric.mem_ball_self hδ_pos)
  have hK_closed : IsClosed K := isClosed_iInter fun i ↦ Metric.isClosed_closedBall
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (aᵢ 0) (rᵢ 0)).of_isClosed_subset hK_closed (Set.iInter_subset _ 0)
  let rad : EuclideanSpace ℝ (Fin n) → ℝ := fun a ↦ sSup ((fun x ↦ dist x a) '' K)
  have hI_ne : ∀ a : EuclideanSpace ℝ (Fin n), ((fun x ↦ dist x a) '' K).Nonempty :=
    fun a ↦ ⟨dist x₀ a, x₀, hx₀_K, rfl⟩
  have hI_bdd : ∀ a : EuclideanSpace ℝ (Fin n), BddAbove ((fun x ↦ dist x a) '' K) :=
    fun a ↦ (hK_compact.image (continuous_id.dist continuous_const)).bddAbove
  have hK_sub_rad : ∀ a : EuclideanSpace ℝ (Fin n), K ⊆ Metric.closedBall a (rad a) := by
    intro a x hx
    rw [Metric.mem_closedBall]
    exact le_csSup (hI_bdd a) ⟨x, hx, rfl⟩
  have hrad_le_of_sub :
      ∀ (a : EuclideanSpace ℝ (Fin n)) (r : ℝ), K ⊆ Metric.closedBall a r → rad a ≤ r := by
    intro a r hsub
    refine csSup_le (hI_ne a) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Metric.mem_closedBall.mp (hsub hx)
  have hdist_le_rad : ∀ a : EuclideanSpace ℝ (Fin n), dist x₀ a ≤ rad a :=
    fun a ↦ le_csSup (hI_bdd a) ⟨x₀, hx₀_K, rfl⟩
  have hrad_pos : ∀ a : EuclideanSpace ℝ (Fin n), δ / 2 ≤ rad a := by
    intro a
    obtain ⟨u, hu_norm⟩ := exists_unit_vec (n := n)
    let y1 : EuclideanSpace ℝ (Fin n) := x₀ + (δ / 2) • u
    let y2 : EuclideanSpace ℝ (Fin n) := x₀ - (δ / 2) • u
    have hy1_K : y1 ∈ K := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hy2_K : y2 ∈ K := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have h1 : dist y1 a ≤ rad a := Metric.mem_closedBall.mp (hK_sub_rad a hy1_K)
    have h2 : dist y2 a ≤ rad a := Metric.mem_closedBall.mp (hK_sub_rad a hy2_K)
    have htri : dist y1 y2 ≤ dist y1 a + dist y2 a := dist_triangle_right y1 y2 a
    have hdist_y : dist y1 y2 = δ := by
      rw [dist_eq_norm]
      have hdiff : y1 - y2 = δ • u := by
        dsimp [y1, y2]
        module
      rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hδ_pos.le]
    linarith
  have hrad_cont : Continuous rad := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε, hε, fun b hab ↦ ?_⟩
    have h1 : rad b ≤ rad a + dist a b := by
      refine csSup_le (hI_ne b) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hxa : dist x a ≤ rad a := Metric.mem_closedBall.mp (hK_sub_rad a hx)
      linarith [dist_triangle x a b]
    have h2 : rad a ≤ rad b + dist a b := by
      refine csSup_le (hI_ne a) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hxb : dist x b ≤ rad b := Metric.mem_closedBall.mp (hK_sub_rad b hx)
      linarith [dist_triangle x b a, dist_comm b a]
    rw [dist_comm] at hab
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ (rad x₀ + 1)
  have hx₀_B₀ : x₀ ∈ B₀ := by
    rw [Metric.mem_closedBall, dist_self]
    linarith [hrad_pos x₀]
  obtain ⟨a_star, ha_star_B₀, ha_star_min⟩ :=
    (isCompact_closedBall x₀ (rad x₀ + 1)).exists_isMinOn ⟨x₀, hx₀_B₀⟩ hrad_cont.continuousOn
  have ha_star_global : ∀ a : EuclideanSpace ℝ (Fin n), rad a_star ≤ rad a := by
    intro a
    by_cases ha : a ∈ B₀
    · exact ha_star_min ha
    · have hgt : rad x₀ + 1 < dist a x₀ := by
        simpa [B₀, Metric.mem_closedBall, not_le] using ha
      have hle_x₀ : rad a_star ≤ rad x₀ := ha_star_min hx₀_B₀
      have hle_a : dist x₀ a ≤ rad a := hdist_le_rad a
      rw [dist_comm] at hle_a
      linarith
  let r_star : ℝ := rad a_star
  have hr_star_pos : 0 < r_star := by linarith [hrad_pos a_star]
  have hseb_star : IsSmallestEnclosingBall K a_star r_star :=
    ⟨hr_star_pos, hK_sub_rad a_star, fun a' r' _ hsub' ↦
      (ha_star_global a').trans (hrad_le_of_sub a' r' hsub')⟩
  refine ⟨(a_star, r_star), hseb_star, ?_⟩
  rintro ⟨a, r⟩ hseb
  obtain ⟨ha_eq, hr_eq⟩ := unique_isSmallestEnclosingBall ⟨x₀, hx₀_int⟩ hseb hseb_star
  exact Prod.ext ha_eq hr_eq

end DualQPAndExistence

/-! ### Main Smallest Enclosing Ball Dual Characterization and Benchmark Witness -/

section MainTheorem

private lemma one_le_sum_of_sebLMI_posSemidef {n m : ℕ} [NeZero n]
    {a : EuclideanSpace ℝ (Fin n)} {r : ℝ} {aᵢ : Fin m → EuclideanSpace ℝ (Fin n)}
    {rᵢ : Fin m → ℝ} {ν : Fin m → ℝ}
    (hpsd : (sebLMI a r aᵢ rᵢ ν).PosSemidef) :
    1 ≤ ∑ i : Fin m, ν i := by
  obtain ⟨u, hu_norm⟩ := exists_unit_vec (n := n)
  have hquad_nonneg :
      0 ≤ (u.ofLp ⊕ᵥ fun _ : Unit ↦ (0 : ℝ)) ⬝ᵥ
        sebLMI a r aᵢ rᵢ ν *ᵥ (u.ofLp ⊕ᵥ fun _ : Unit ↦ (0 : ℝ)) := by
    simpa only [star_trivial] using
      hpsd.dotProduct_mulVec_nonneg (u.ofLp ⊕ᵥ fun _ : Unit ↦ (0 : ℝ))
  rw [sebLMI_def, sebLMI_eta_def, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec] at hquad_nonneg
  have hdot_u : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hin := EuclideanSpace.inner_eq_star_dotProduct u u
    rw [star_trivial, real_inner_self_eq_norm_sq, hu_norm, one_pow] at hin
    exact hin.symm
  have hquad_mul :
      u.ofLp ⬝ᵥ ((∑ i : Fin m, ν i - 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u.ofLp =
        ∑ i : Fin m, ν i - 1 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot_u, mul_one]
  simp only [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero] at hquad_nonneg
  linarith

/-- Under nonempty interior of `⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)` (`n, m ≥ 1`) and
the unshifted center-span rank/count condition `Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ))
< n` or `Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) = n ∧ n = m`, any minimizer `μ` of
`sebDualObj aᵢ rᵢ` on `unitSimplex m` yields a smallest enclosing ball with center
`∑ i, μ i • aᵢ i` and radius `Real.sqrt (sebDualObj aᵢ rᵢ μ)`. -/
theorem isSmallestEnclosingBall_of_isMinOn_sebDualObj {n m : ℕ} [NeZero n] [NeZero m]
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (hInt : (interior (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) < n ∨
      (Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) = n ∧ n = m))
    {μ : Fin m → ℝ} (hμ : μ ∈ unitSimplex m)
    (hmin : IsMinOn (sebDualObj aᵢ rᵢ) (unitSimplex m) μ) :
    IsSmallestEnclosingBall (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))
      (∑ i : Fin m, μ i • aᵢ i) (Real.sqrt (sebDualObj aᵢ rᵢ μ)) := by
  obtain ⟨⟨a_star, r_star⟩, hseb_star, huniq_star⟩ :=
    existsUnique_isSmallestEnclosingBall aᵢ rᵢ hInt
  rcases hseb_star with ⟨hr_star_pos, hK_sub_star, hmin_star⟩
  have hK_sub_W :
      ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆
        Metric.closedBall (Submodule.starProjection (Submodule.span ℝ (Set.range aᵢ)) a_star)
          r_star :=
    closedBall_iInter_subset_starProjection aᵢ rᵢ a_star r_star hK_sub_star
  have hseb_W :
      IsSmallestEnclosingBall (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))
        (Submodule.starProjection (Submodule.span ℝ (Set.range aᵢ)) a_star) r_star :=
    ⟨hr_star_pos, hK_sub_W, hmin_star⟩
  have ha_W_eq :
      Submodule.starProjection (Submodule.span ℝ (Set.range aᵢ)) a_star = a_star :=
    congrArg Prod.fst (huniq_star (_, r_star) hseb_W)
  have hrank_le :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a_star)) ≤
        Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) := by
    have hproj := finrank_span_sub_starProjection_le aᵢ a_star
    rwa [ha_W_eq] at hproj
  have hrank_star := shifted_rank_cond_of_span_rank_cond aᵢ a_star hrank_le hrank
  obtain ⟨ν_tilde, hν_tilde_nonneg, hpsd⟩ :=
    (closedBall_iInter_subset_iff_exists_sebLMI aᵢ rᵢ hInt a_star r_star hr_star_pos hrank_star).mp
      hK_sub_star
  have hs_ge_one : 1 ≤ ∑ i : Fin m, ν_tilde i := one_le_sum_of_sebLMI_posSemidef hpsd
  have hs_pos : 0 < ∑ i : Fin m, ν_tilde i := by linarith
  let ν : Fin m → ℝ := fun i ↦ ν_tilde i / ∑ j : Fin m, ν_tilde j
  have hν_mem : ν ∈ unitSimplex m := by
    rw [mem_unitSimplex_iff]
    refine ⟨fun i ↦ div_nonneg (hν_tilde_nonneg i) hs_pos.le, ?_⟩
    dsimp [ν]
    rw [← Finset.sum_div]
    exact div_self hs_pos.ne'
  have hlag_ν :=
    (sebLMI_posSemidef_iff a_star r_star aᵢ rᵢ ν_tilde).mp hpsd (∑ i : Fin m, ν i • aᵢ i)
  have hsum_ν_tilde :
      ∑ i : Fin m, ν_tilde i * (‖(∑ j : Fin m, ν j • aᵢ j) - aᵢ i‖ ^ 2 - rᵢ i ^ 2) =
        (∑ j : Fin m, ν_tilde j) *
          ∑ i : Fin m, ν i * (‖(∑ j : Fin m, ν j • aᵢ j) - aᵢ i‖ ^ 2 - rᵢ i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [ν]
    have hmul : (∑ j : Fin m, ν_tilde j) * (ν_tilde i / ∑ j : Fin m, ν_tilde j) = ν_tilde i :=
      mul_div_cancel₀ _ hs_pos.ne'
    rw [← mul_assoc, hmul]
  have hid_ν := sebDualObj_algebraic_identity aᵢ rᵢ hν_mem.2 (∑ i : Fin m, ν i • aᵢ i)
  rw [sub_self, norm_zero, zero_pow two_ne_zero] at hid_ν
  have hsum_ν_eq :
      ∑ i : Fin m, ν i * (‖(∑ j : Fin m, ν j • aᵢ j) - aᵢ i‖ ^ 2 - rᵢ i ^ 2) =
        -sebDualObj aᵢ rᵢ ν := by
    linarith
  rw [hsum_ν_tilde, hsum_ν_eq, mul_neg] at hlag_ν
  have hobj_ν_pos : 0 < sebDualObj aᵢ rᵢ ν :=
    sebDualObj_pos_of_mem_unitSimplex aᵢ rᵢ hInt hν_mem
  have hmul_le : sebDualObj aᵢ rᵢ ν ≤ (∑ j : Fin m, ν_tilde j) * sebDualObj aᵢ rᵢ ν := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs_ge_one hobj_ν_pos.le
  have ha_diff_nonneg : 0 ≤ ‖(∑ j : Fin m, ν j • aᵢ j) - a_star‖ ^ 2 := sq_nonneg _
  have hobj_ν_le : sebDualObj aᵢ rᵢ ν ≤ r_star ^ 2 := by linarith
  have hobj_μ_le : sebDualObj aᵢ rᵢ μ ≤ r_star ^ 2 :=
    (hmin hν_mem).trans hobj_ν_le
  have hobj_μ_pos : 0 < sebDualObj aᵢ rᵢ μ :=
    sebDualObj_pos_of_mem_unitSimplex aᵢ rᵢ hInt hμ
  have hr_μ_pos : 0 < Real.sqrt (sebDualObj aᵢ rᵢ μ) := Real.sqrt_pos.mpr hobj_μ_pos
  have hK_sub_μ :
      ⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i) ⊆
        Metric.closedBall (∑ i : Fin m, μ i • aᵢ i) (Real.sqrt (sebDualObj aᵢ rᵢ μ)) :=
    closedBall_iInter_subset_of_mem_unitSimplex aᵢ rᵢ hInt hμ
  have hr_star_le_μ : r_star ≤ Real.sqrt (sebDualObj aᵢ rᵢ μ) :=
    hmin_star (∑ i : Fin m, μ i • aᵢ i) (Real.sqrt (sebDualObj aᵢ rᵢ μ)) hr_μ_pos hK_sub_μ
  have hr_μ_le_star : Real.sqrt (sebDualObj aᵢ rᵢ μ) ≤ r_star := by
    have hsqrt := Real.sqrt_le_sqrt hobj_μ_le
    rwa [Real.sqrt_sq hr_star_pos.le] at hsqrt
  have hr_eq : Real.sqrt (sebDualObj aᵢ rᵢ μ) = r_star :=
    le_antisymm hr_μ_le_star hr_star_le_μ
  refine ⟨hr_μ_pos, hK_sub_μ, fun a' r' hr' hsub' ↦ ?_⟩
  rw [hr_eq]
  exact hmin_star a' r' hr' hsub'

/-- Uniqueness characterization of the smallest enclosing ball via dual QP minimization: under the
hypotheses of `isSmallestEnclosingBall_of_isMinOn_sebDualObj`, if
`IsSmallestEnclosingBall (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)) a r` and `μ` minimizes
`sebDualObj aᵢ rᵢ` on `unitSimplex m`, then `a = ∑ i, μ i • aᵢ i` and
`r = Real.sqrt (sebDualObj aᵢ rᵢ μ)`. -/
theorem eq_of_isSmallestEnclosingBall_of_isMinOn_sebDualObj {n m : ℕ} [NeZero n] [NeZero m]
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (rᵢ : Fin m → ℝ)
    (hInt : (interior (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) < n ∨
      (Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) = n ∧ n = m))
    {a : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hseb : IsSmallestEnclosingBall (⋂ i : Fin m, Metric.closedBall (aᵢ i) (rᵢ i)) a r)
    {μ : Fin m → ℝ} (hμ : μ ∈ unitSimplex m)
    (hmin : IsMinOn (sebDualObj aᵢ rᵢ) (unitSimplex m) μ) :
    a = ∑ i : Fin m, μ i • aᵢ i ∧ r = Real.sqrt (sebDualObj aᵢ rᵢ μ) := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isSmallestEnclosingBall aᵢ rᵢ hInt
  have hseb_μ := isSmallestEnclosingBall_of_isMinOn_sebDualObj aᵢ rᵢ hInt hrank hμ hmin
  have hp_eq :
      (a, r) = (∑ i : Fin m, μ i • aᵢ i, Real.sqrt (sebDualObj aᵢ rᵢ μ)) :=
    (huniq (a, r) hseb).trans
      (huniq (∑ i : Fin m, μ i • aᵢ i, Real.sqrt (sebDualObj aᵢ rᵢ μ)) hseb_μ).symm
  exact Prod.mk.inj hp_eq

/-- Planar non-vacuity witness (`n = m = 2`): for the two intersecting closed discs centered at
`a₀ = (0, 0)` and `a₁ = (2, 0)` with radii `r₀ = r₁ = 2`, the intersection has nonempty interior,
the center span has dimension `1 < 2`, `μ = ![1 / 2, 1 / 2]` minimizes `sebDualObj aᵢ rᵢ` on
`unitSimplex 2` with optimal value `3`, and the unique smallest enclosing ball has center `(1, 0)`
and radius `Real.sqrt 3`. -/
theorem exists_seb_witness_fin_two :
    ∃ (aᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (rᵢ : Fin 2 → ℝ) (μ : Fin 2 → ℝ),
      (interior (⋂ i : Fin 2, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty ∧
        Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) < 2 ∧
        μ ∈ unitSimplex 2 ∧
        IsMinOn (sebDualObj aᵢ rᵢ) (unitSimplex 2) μ ∧
        IsSmallestEnclosingBall (⋂ i : Fin 2, Metric.closedBall (aᵢ i) (rᵢ i))
          ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]) (Real.sqrt 3) := by
  let a₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  let a₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
  let aᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![a₀, a₁]
  let rᵢ : Fin 2 → ℝ := ![2, 2]
  let c : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  have hc_single : c = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [c]
  have hc_norm : ‖c‖ = 1 := by
    rw [hc_single]
    simp
  have hInt : (interior (⋂ i : Fin 2, Metric.closedBall (aᵢ i) (rᵢ i))).Nonempty := by
    refine ⟨c, mem_interior.mpr ⟨Metric.ball c (1 / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro x hx
    rw [Metric.mem_ball] at hx
    rw [Set.mem_iInter]
    intro i
    rw [Metric.mem_closedBall]
    have hca : dist c (aᵢ i) = 1 := by
      rw [dist_eq_norm]
      fin_cases i
      · change ‖c - a₀‖ = 1
        have hdiff : c - a₀ = c := by
          ext j
          fin_cases j <;> simp [c, a₀]
        rw [hdiff, hc_norm]
      · change ‖c - a₁‖ = 1
        have hdiff : c - a₁ = -c := by
          ext j
          fin_cases j <;> simp [c, a₁]
          norm_num
        rw [hdiff, norm_neg, hc_norm]
    have hr_val : rᵢ i = 2 := by fin_cases i <;> rfl
    linarith [dist_triangle x c (aᵢ i)]
  have hspan : Submodule.span ℝ (Set.range aᵢ) = Submodule.span ℝ {a₁} := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · have ha₀ : a₀ = 0 := by
          ext j
          fin_cases j <;> simp [a₀]
        change a₀ ∈ Submodule.span ℝ {a₁}
        rw [ha₀]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span (Set.mem_singleton a₁)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨1, rfl⟩
  have ha₁_ne : a₁ ≠ 0 := by
    intro h0
    have hcoord : a₁ 0 = 0 := by rw [h0]; rfl
    simp [a₁] at hcoord
  have hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range aᵢ)) < 2 := by
    rw [hspan, finrank_span_singleton ha₁_ne]
    norm_num
  let μ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hμ : μ ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [μ]
    · simp [μ, Fin.sum_univ_two]
      norm_num
  have hobj_eval : ∀ ν : Fin 2 → ℝ, ν ∈ unitSimplex 2 →
      sebDualObj aᵢ rᵢ ν = (2 * ν 1 - 1) ^ 2 + 3 := by
    intro ν hν
    rw [mem_unitSimplex_iff, Fin.sum_univ_two] at hν
    have hν0 : ν 0 = 1 - ν 1 := by linarith [hν.2]
    have hcenter : ∑ i : Fin 2, ν i • aᵢ i = (2 * ν 1) • c := by
      ext j
      fin_cases j <;> simp [aᵢ, a₀, a₁, c, Fin.sum_univ_two]
      ring
    have hnorm_center : ‖∑ i : Fin 2, ν i • aᵢ i‖ ^ 2 = (2 * ν 1) ^ 2 := by
      rw [hcenter, norm_smul, hc_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have ha₀_norm : ‖a₀‖ ^ 2 = 0 := by
      have ha₀_eq : a₀ = 0 := by ext j; fin_cases j <;> simp [a₀]
      simp [ha₀_eq]
    have ha₁_norm : ‖a₁‖ ^ 2 = 4 := by
      have ha₁_eq : a₁ = (2 : ℝ) • c := by ext j; fin_cases j <;> simp [a₁, c]
      rw [ha₁_eq, norm_smul, hc_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
      norm_num
    rw [sebDualObj_apply, hnorm_center, Fin.sum_univ_two]
    simp only [aᵢ, rᵢ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ha₀_norm, ha₁_norm, hν0]
    ring
  have hmin : IsMinOn (sebDualObj aᵢ rᵢ) (unitSimplex 2) μ := by
    intro ν hν
    dsimp
    rw [hobj_eval μ hμ, hobj_eval ν hν]
    have hμ1 : μ 1 = 1 / 2 := rfl
    rw [hμ1]
    have hsq : 0 ≤ (2 * ν 1 - 1) ^ 2 := sq_nonneg _
    linarith
  have hseb := isSmallestEnclosingBall_of_isMinOn_sebDualObj aᵢ rᵢ hInt (Or.inl hrank) hμ hmin
  have hcenter_μ : ∑ i : Fin 2, μ i • aᵢ i = c := by
    ext j
    fin_cases j <;> simp [μ, aᵢ, a₀, a₁, c, Fin.sum_univ_two]
  have hrad_μ : sebDualObj aᵢ rᵢ μ = 3 := by
    rw [hobj_eval μ hμ]
    have hμ1 : μ 1 = 1 / 2 := rfl
    rw [hμ1]
    norm_num
  rw [hcenter_μ, hrad_μ] at hseb
  exact ⟨aᵢ, rᵢ, μ, hInt, hrank, hμ, hmin, hseb⟩

end MainTheorem

end Papers.arxiv_2501_15399
