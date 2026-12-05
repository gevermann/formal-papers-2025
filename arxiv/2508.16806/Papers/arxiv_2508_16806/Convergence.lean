module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiyan Hu, Titus Parker, Connor Phillips, Yifa Yu, "Accelerating a Linear Programming Algorithm on
AMD GPUs", arXiv:2508.16806 (v1), https://arxiv.org/abs/2508.16806v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2508_16806.SaddlePointEmbedding
public import Papers.arxiv_2508_16806.PDHGAlgorithm

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Partial Primal-Dual Gap, Telescoping Estimates, and Convergence of LP PDHG at $\theta = 1$

Lean 4 formalization of Appendix C (`\label{appendixC}`, line 90) and Appendix D
(`\label{appendixD}`, `appendixD.tex`) of Xiyan Hu, Titus Parker,
Connor Phillips, and Yifa Yu, *Accelerating a Linear Programming Algorithm on AMD GPUs*
(`arXiv:2508.16806v1`).

## Main declarations

- **Partial primal-dual gap (`appendixC.tex` line 90, `appendixD.tex` lines 8–21)**:
  `partialPrimalDualGap`, `bddAbove_image_lpLagrangian_snd`, `bddBelow_image_lpLagrangian_fst`,
  `lpLagrangian_sub_le_partialPrimalDualGap`, `partialPrimalDualGap_nonneg`,
  `partialPrimalDualGap_eq_zero_iff_of_nhdsWithin`, and boundary counterexample
  `fin2MixedLP_partialPrimalDualGap_zero_not_saddle_counterexample`.
- **Exact embedding bridge (`appendixC.tex`, `appendixD.tex` lines 23–28)**:
  `chambollePockStep_lp_eq_lpPdhgStep`, `chambollePockSeq_lp_eq_lpPdhgSeq`.
- **Appendix D sequence quantities and telescoping inequalities (`appendixD.tex` lines 33–365 &
  422–459)**: `seqTermA`, `seqTermB`, `seqTermC`, `seqTermD`, `appendixD_one_step_inequality`,
  `appendixD_telescoped_inequality`, `appendixD_telescoped_boundedness`,
  `appendixD_saddlePoint_tail_bound`, `appendixD_shifted_ergodic_lpLagrangian_diff_le`, and `n = 0`
  counterexample `fin2MixedLP_appendixD_eq_boundedness_zero_counterexample`.
- **Ergodic $O(1/N)$ bounds, weak cluster points, boundedness, asymptotic regularity, and
  Theorem D.1 (`appendixD.tex` lines 29–31 & 358–470)**: `lpErgodicPrimal`, `lpErgodicDual`,
  `lpErgodic_mem_box`, `ergodic_lpLagrangian_diff_le`, `ergodic_partialPrimalDualGap_le`,
  `isLagrangianSaddlePoint_of_tendsto_ergodic_subseq`, `isBounded_range_lpPdhgSeq`,
  `tendsto_sub_lpPdhgSeq_zero`, `exists_isLagrangianSaddlePoint_tendsto_lpPdhgSeq`,
  `exists_isPrimalDualOptimal_tendsto_lpPdhgSeq`, and intended-domain convergence witness
  `fin2MixedLP_tendsto_lpPdhgSeq_witness`.

## Source correspondence

Anchored to `arXiv:2508.16806v1` (`{appendixC.tex,appendixD.tex}`):
- **Appendix C line 90 & Appendix D lines 8–21**: `partialPrimalDualGap`,
  `partialPrimalDualGap_nonneg`, `partialPrimalDualGap_eq_zero_iff_of_nhdsWithin`,
  `fin2MixedLP_partialPrimalDualGap_zero_not_saddle_counterexample`.
- **Appendix D Theorem (`appendixD.tex` lines 29–31)**:
  `exists_isLagrangianSaddlePoint_tendsto_lpPdhgSeq`,
  `exists_isPrimalDualOptimal_tendsto_lpPdhgSeq`.
- **Appendix D Proof (`appendixD.tex` lines 33–470)**: `seqTermA`, `seqTermB`, `seqTermC`,
  `seqTermD`, `appendixD_one_step_inequality` (`\eqref{N term before summation}`),
  `appendixD_telescoped_inequality`, `appendixD_telescoped_boundedness` (`\eqref{eq: boundedness}`),
  `appendixD_saddlePoint_tail_bound` (`appendixD.tex` lines 362–363 & 438–459),
  `appendixD_shifted_ergodic_lpLagrangian_diff_le`, `ergodic_lpLagrangian_diff_le`
  (`\eqref{eq:bounded_xNyN}`), `ergodic_partialPrimalDualGap_le`,
  `isLagrangianSaddlePoint_of_tendsto_ergodic_subseq`, `isBounded_range_lpPdhgSeq`,
  `tendsto_sub_lpPdhgSeq_zero`, `fin2MixedLP_appendixD_eq_boundedness_zero_counterexample`,
  `fin2MixedLP_tendsto_lpPdhgSeq_witness`.

## Formalization notes

- **Appendix D, line 21 (`arXiv:2508.16806v1`)**: Claims that for bounded `B₁ ⊕ B₂ ⊆ X ⊕ Y`
  containing a saddle point `(x̂, ŷ)`, `\mathcal{G}_{B_1 \oplus B_2}(x, y)` vanishes only if
  `(x, y)` is itself a saddle point. Without requiring `B₁` and `B₂` to be relative neighborhoods
  of `x̂` and `ŷ` in `X` and `Y` (as in Chambolle–Pock 2011, p. 124), a saddle point on the
  boundary of `B₁ × B₂` allows non-saddle points with zero restricted gap; see
  `fin2MixedLP_partialPrimalDualGap_zero_not_saddle_counterexample` and repaired theorem
  `partialPrimalDualGap_eq_zero_iff_of_nhdsWithin`.
- **Appendix D, lines 39–46, 268–355 (`\eqref{eq: boundedness}`), and 369–381
  (`\eqref{eq:bounded_xNyN}`, `arXiv:2508.16806v1`)**: Shifts the dual update to
  `y^n = proj_Y(y^{n-1} + σ(q - K' x̄))` and asserts the projection variational inequality for all
  `n ∈ ℕ` under `x^{-1} = x^0, y^{-1} = y^0`. At `n = 0`, `y^0` is an arbitrary initial vector
  rather than a projection step, so `\eqref{eq: boundedness}` and `\eqref{eq:bounded_xNyN}` can
  fail at `N = 1`; see `fin2MixedLP_appendixD_eq_boundedness_zero_counterexample`. The one-step and
  telescoped inequalities hold for all `1 ≤ m < N` (`appendixD_one_step_inequality`,
  `appendixD_telescoped_boundedness`, `appendixD_saddlePoint_tail_bound`), and Theorem D.1 holds
  in full without modification to its statement
  (`exists_isLagrangianSaddlePoint_tendsto_lpPdhgSeq`).
-/

@[expose] public section

noncomputable section

open Bornology Filter Set Topology
open scoped BigOperators NNReal InnerProductSpace

namespace Papers.arxiv_2508_16806

/-! ### Partial Primal-Dual Gap and Vanishing Characterization -/

section PartialPrimalDualGap

variable {m₁ m₂ n : ℕ}

/-- Restricted primal-dual gap `\mathcal{G}_{B_1 \oplus B_2}(x, y) := \sup_{y' \in B_2} L(x, y') -
\inf_{x' \in B_1} L(x', y)` over bounded sets `B₁ × B₂`. -/
def partialPrimalDualGap (P : GeneralLP m₁ m₂ n)
    (B₁ : Set (EuclideanSpace ℝ (Fin n)))
    (B₂ : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)))
    (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : ℝ :=
  sSup ((fun y' ↦ lpLagrangian P x y') '' B₂) -
    sInf ((fun x' ↦ lpLagrangian P x' y) '' B₁)

theorem partialPrimalDualGap_def (P : GeneralLP m₁ m₂ n)
    (B₁ : Set (EuclideanSpace ℝ (Fin n)))
    (B₂ : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)))
    (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    partialPrimalDualGap P B₁ B₂ x y =
      sSup ((fun y' ↦ lpLagrangian P x y') '' B₂) -
        sInf ((fun x' ↦ lpLagrangian P x' y) '' B₁) := rfl

/-- On a bounded dual test set `B₂`, `y' ↦ lpLagrangian P x y'` is bounded above. -/
theorem bddAbove_image_lpLagrangian_snd (P : GeneralLP m₁ m₂ n)
    {B₂ : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))} (hB₂ : IsBounded B₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun y' ↦ lpLagrangian P x y') '' B₂) := by
  obtain ⟨R, hR⟩ := hB₂.subset_closedBall 0
  set K' := matrixToEuclideanCLM P.stackedMatrix
  refine ⟨⟪P.c, x⟫_ℝ + max 0 R * ‖K' x - P.rhs‖, ?_⟩
  rintro _ ⟨y', hy', rfl⟩
  have hy'_norm : ‖y'‖ ≤ max 0 R :=
    (mem_closedBall_zero_iff.mp (hR hy')).trans (le_max_right 0 R)
  have hcs : -⟪y', K' x - P.rhs⟫_ℝ ≤ max 0 R * ‖K' x - P.rhs‖ := by
    calc -⟪y', K' x - P.rhs⟫_ℝ ≤ |⟪y', K' x - P.rhs⟫_ℝ| := neg_le_abs _
      _ ≤ ‖y'‖ * ‖K' x - P.rhs‖ := abs_real_inner_le_norm _ _
      _ ≤ max 0 R * ‖K' x - P.rhs‖ :=
        mul_le_mul_of_nonneg_right hy'_norm (norm_nonneg _)
  dsimp only
  rw [lpLagrangian_def]
  linarith

/-- On a bounded primal test set `B₁`, `x' ↦ lpLagrangian P x' y` is bounded below. -/
theorem bddBelow_image_lpLagrangian_fst (P : GeneralLP m₁ m₂ n)
    {B₁ : Set (EuclideanSpace ℝ (Fin n))} (hB₁ : IsBounded B₁)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    BddBelow ((fun x' ↦ lpLagrangian P x' y) '' B₁) := by
  obtain ⟨R, hR⟩ := hB₁.subset_closedBall 0
  set K' := matrixToEuclideanCLM P.stackedMatrix
  refine ⟨⟪P.rhs, y⟫_ℝ - max 0 R * ‖P.c - K'.adjoint y‖, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  have hx'_norm : ‖x'‖ ≤ max 0 R :=
    (mem_closedBall_zero_iff.mp (hR hx')).trans (le_max_right 0 R)
  have hcs : -(max 0 R * ‖P.c - K'.adjoint y‖) ≤ ⟪P.c - K'.adjoint y, x'⟫_ℝ := by
    have habs : |⟪P.c - K'.adjoint y, x'⟫_ℝ| ≤ max 0 R * ‖P.c - K'.adjoint y‖ := by
      calc |⟪P.c - K'.adjoint y, x'⟫_ℝ| ≤ ‖P.c - K'.adjoint y‖ * ‖x'‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖P.c - K'.adjoint y‖ * max 0 R :=
          mul_le_mul_of_nonneg_left hx'_norm (norm_nonneg _)
        _ = max 0 R * ‖P.c - K'.adjoint y‖ := mul_comm _ _
    exact neg_le_of_abs_le habs
  dsimp only
  rw [lpLagrangian_eq_add_inner_sub_adjoint]
  linarith

/-- Pointwise Lagrangian difference bound `L(x, y') - L(x', y) ≤ partialPrimalDualGap P B₁ B₂ x y`
for bounded `B₁, B₂` and `(x', y') ∈ B₁ × B₂`. -/
theorem lpLagrangian_sub_le_partialPrimalDualGap (P : GeneralLP m₁ m₂ n)
    {B₁ : Set (EuclideanSpace ℝ (Fin n))} {B₂ : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))}
    (hB₁ : IsBounded B₁) (hB₂ : IsBounded B₂)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    {x' : EuclideanSpace ℝ (Fin n)} {y' : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx' : x' ∈ B₁) (hy' : y' ∈ B₂) :
    lpLagrangian P x y' - lpLagrangian P x' y ≤ partialPrimalDualGap P B₁ B₂ x y :=
  sub_le_sub (le_csSup (bddAbove_image_lpLagrangian_snd P hB₂ x) (Set.mem_image_of_mem _ hy'))
    (csInf_le (bddBelow_image_lpLagrangian_fst P hB₁ y) (Set.mem_image_of_mem _ hx'))

/-- Nonnegativity of `partialPrimalDualGap P B₁ B₂ x y` on `P.primalBox × P.dualBox` whenever
bounded sets `B₁` and `B₂` contain a saddle point `(xHat, yHat)`. -/
theorem partialPrimalDualGap_nonneg {P : GeneralLP m₁ m₂ n}
    {B₁ : Set (EuclideanSpace ℝ (Fin n))} {B₂ : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))}
    (hB₁ : IsBounded B₁) (hB₂ : IsBounded B₂)
    {xHat : EuclideanSpace ℝ (Fin n)} {yHat : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hsad : IsLagrangianSaddlePoint P xHat yHat) (hxHat : xHat ∈ B₁) (hyHat : yHat ∈ B₂)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : x ∈ P.primalBox) (hy : y ∈ P.dualBox) :
    0 ≤ partialPrimalDualGap P B₁ B₂ x y := by
  have h1 : lpLagrangian P xHat y ≤ lpLagrangian P xHat yHat := (hsad.2.2 x hx y hy).1
  have h2 : lpLagrangian P xHat yHat ≤ lpLagrangian P x yHat := (hsad.2.2 x hx y hy).2
  have hle := lpLagrangian_sub_le_partialPrimalDualGap P hB₁ hB₂ x y hxHat hyHat
  linarith

private lemma lpLagrangian_affine_fst (P : GeneralLP m₁ m₂ n) (t : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    lpLagrangian P ((1 - t) • x₁ + t • x₂) y =
      (1 - t) * lpLagrangian P x₁ y + t * lpLagrangian P x₂ y := by
  simp only [lpLagrangian_eq_add_inner_sub_adjoint, inner_add_right, real_inner_smul_right]
  ring

private lemma lpLagrangian_affine_snd (P : GeneralLP m₁ m₂ n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y₁ y₂ : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    lpLagrangian P x ((1 - t) • y₁ + t • y₂) =
      (1 - t) * lpLagrangian P x y₁ + t * lpLagrangian P x y₂ := by
  simp only [lpLagrangian_def, inner_add_left, real_inner_smul_left]
  ring

/-- **Vanishing characterization of `partialPrimalDualGap`**: if `B₁ ⊆ P.primalBox` and
`B₂ ⊆ P.dualBox` are bounded and form relative neighborhoods of a saddle point `(xHat, yHat)` in
`P.primalBox` and `P.dualBox`, then for every `(x, y) ∈ P.primalBox × P.dualBox`,
`partialPrimalDualGap P B₁ B₂ x y = 0 ↔ IsLagrangianSaddlePoint P x y`. -/
theorem partialPrimalDualGap_eq_zero_iff_of_nhdsWithin {P : GeneralLP m₁ m₂ n}
    {B₁ : Set (EuclideanSpace ℝ (Fin n))} {B₂ : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))}
    (hB₁_sub : B₁ ⊆ P.primalBox) (hB₂_sub : B₂ ⊆ P.dualBox)
    (hB₁_bdd : IsBounded B₁) (hB₂_bdd : IsBounded B₂)
    {xHat : EuclideanSpace ℝ (Fin n)} {yHat : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hsad : IsLagrangianSaddlePoint P xHat yHat)
    (hB₁_nhds : B₁ ∈ 𝓝[P.primalBox] xHat) (hB₂_nhds : B₂ ∈ 𝓝[P.dualBox] yHat)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : x ∈ P.primalBox) (hy : y ∈ P.dualBox) :
    partialPrimalDualGap P B₁ B₂ x y = 0 ↔ IsLagrangianSaddlePoint P x y := by
  have hxHat_mem : xHat ∈ B₁ := mem_of_mem_nhdsWithin hsad.1 hB₁_nhds
  have hyHat_mem : yHat ∈ B₂ := mem_of_mem_nhdsWithin hsad.2.1 hB₂_nhds
  constructor
  · intro hzero
    have h1 : lpLagrangian P xHat y ≤ lpLagrangian P xHat yHat := (hsad.2.2 x hx y hy).1
    have h2 : lpLagrangian P xHat yHat ≤ lpLagrangian P x yHat := (hsad.2.2 x hx y hy).2
    have hsup_ge : lpLagrangian P x yHat ≤ sSup ((fun y' ↦ lpLagrangian P x y') '' B₂) :=
      le_csSup (bddAbove_image_lpLagrangian_snd P hB₂_bdd x) (Set.mem_image_of_mem _ hyHat_mem)
    have hinf_le : sInf ((fun x' ↦ lpLagrangian P x' y) '' B₁) ≤ lpLagrangian P xHat y :=
      csInf_le (bddBelow_image_lpLagrangian_fst P hB₁_bdd y) (Set.mem_image_of_mem _ hxHat_mem)
    rw [partialPrimalDualGap_def] at hzero
    have hsup_eq : sSup ((fun y' ↦ lpLagrangian P x y') '' B₂) = lpLagrangian P x yHat := by
      linarith
    have hinf_eq : sInf ((fun x' ↦ lpLagrangian P x' y) '' B₁) = lpLagrangian P xHat y := by
      linarith
    have hval_eq : lpLagrangian P x yHat = lpLagrangian P xHat yHat ∧
        lpLagrangian P xHat y = lpLagrangian P xHat yHat := ⟨by linarith, by linarith⟩
    obtain ⟨ε₂, hε₂_pos, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp hB₂_nhds
    obtain ⟨ε₁, hε₁_pos, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp hB₁_nhds
    have hy_all : ∀ y' ∈ P.dualBox, lpLagrangian P x y' ≤ lpLagrangian P xHat yHat := by
      intro y' hy'
      set t : ℝ := min (1 / 2) (ε₂ / (2 * (‖y' - yHat‖ + 1)))
      have hden_pos : 0 < 2 * (‖y' - yHat‖ + 1) := by positivity
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε₂_pos hden_pos)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_div : t ≤ ε₂ / (2 * (‖y' - yHat‖ + 1)) := min_le_right _ _
      set yt := (1 - t) • yHat + t • y'
      have hyt_box : yt ∈ P.dualBox :=
        P.convex_dualBox hsad.2.1 hy' (by linarith) ht_pos.le (by ring)
      have hyt_ball : yt ∈ Metric.ball yHat ε₂ := by
        rw [Metric.mem_ball, dist_eq_norm,
          show yt - yHat = t • (y' - yHat) by dsimp only [yt]; module,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        calc t * ‖y' - yHat‖ ≤ (ε₂ / (2 * (‖y' - yHat‖ + 1))) * ‖y' - yHat‖ :=
              mul_le_mul_of_nonneg_right ht_le_div (norm_nonneg _)
          _ < (ε₂ / (2 * (‖y' - yHat‖ + 1))) * (2 * (‖y' - yHat‖ + 1)) :=
              mul_lt_mul_of_pos_left (by linarith [norm_nonneg (y' - yHat)])
                (div_pos hε₂_pos hden_pos)
          _ = ε₂ := div_mul_cancel₀ ε₂ hden_pos.ne'
      have hyt_B₂ : yt ∈ B₂ := hball₂ ⟨hyt_ball, hyt_box⟩
      have hyt_le : lpLagrangian P x yt ≤ lpLagrangian P x yHat :=
        hsup_eq ▸ le_csSup (bddAbove_image_lpLagrangian_snd P hB₂_bdd x)
          (Set.mem_image_of_mem _ hyt_B₂)
      rw [lpLagrangian_affine_snd] at hyt_le
      have hmul : t * lpLagrangian P x y' ≤ t * lpLagrangian P x yHat := by linarith
      exact (le_of_mul_le_mul_left hmul ht_pos).trans_eq hval_eq.1
    have hx_all : ∀ x' ∈ P.primalBox, lpLagrangian P xHat yHat ≤ lpLagrangian P x' y := by
      intro x' hx'
      set t : ℝ := min (1 / 2) (ε₁ / (2 * (‖x' - xHat‖ + 1)))
      have hden_pos : 0 < 2 * (‖x' - xHat‖ + 1) := by positivity
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε₁_pos hden_pos)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_div : t ≤ ε₁ / (2 * (‖x' - xHat‖ + 1)) := min_le_right _ _
      set xt := (1 - t) • xHat + t • x'
      have hxt_box : xt ∈ P.primalBox :=
        P.convex_primalBox hsad.1 hx' (by linarith) ht_pos.le (by ring)
      have hxt_ball : xt ∈ Metric.ball xHat ε₁ := by
        rw [Metric.mem_ball, dist_eq_norm,
          show xt - xHat = t • (x' - xHat) by dsimp only [xt]; module,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        calc t * ‖x' - xHat‖ ≤ (ε₁ / (2 * (‖x' - xHat‖ + 1))) * ‖x' - xHat‖ :=
              mul_le_mul_of_nonneg_right ht_le_div (norm_nonneg _)
          _ < (ε₁ / (2 * (‖x' - xHat‖ + 1))) * (2 * (‖x' - xHat‖ + 1)) :=
              mul_lt_mul_of_pos_left (by linarith [norm_nonneg (x' - xHat)])
                (div_pos hε₁_pos hden_pos)
          _ = ε₁ := div_mul_cancel₀ ε₁ hden_pos.ne'
      have hxt_B₁ : xt ∈ B₁ := hball₁ ⟨hxt_ball, hxt_box⟩
      have hxt_ge : lpLagrangian P xHat y ≤ lpLagrangian P xt y :=
        hinf_eq ▸ csInf_le (bddBelow_image_lpLagrangian_fst P hB₁_bdd y)
          (Set.mem_image_of_mem _ hxt_B₁)
      rw [lpLagrangian_affine_fst] at hxt_ge
      have hmul : t * lpLagrangian P xHat y ≤ t * lpLagrangian P x' y := by linarith
      exact hval_eq.2.symm.trans_le (le_of_mul_le_mul_left hmul ht_pos)
    have hxy_eq : lpLagrangian P x y = lpLagrangian P xHat yHat :=
      le_antisymm (hy_all y hy) (hx_all x hx)
    refine ⟨hx, hy, fun x' hx' y' hy' ↦ ⟨?_, ?_⟩⟩
    · rw [hxy_eq]; exact hy_all y' hy'
    · rw [hxy_eq]; exact hx_all x' hx'
  · intro hsad_xy
    have h_a : lpLagrangian P x yHat ≤ lpLagrangian P x y :=
      (hsad_xy.2.2 xHat hsad.1 yHat hsad.2.1).1
    have h_b : lpLagrangian P x y ≤ lpLagrangian P xHat y :=
      (hsad_xy.2.2 xHat hsad.1 yHat hsad.2.1).2
    have h_c : lpLagrangian P xHat y ≤ lpLagrangian P xHat yHat := (hsad.2.2 x hx y hy).1
    have h_d : lpLagrangian P xHat yHat ≤ lpLagrangian P x yHat := (hsad.2.2 x hx y hy).2
    have hsup_le : sSup ((fun y' ↦ lpLagrangian P x y') '' B₂) ≤ lpLagrangian P x y := by
      refine csSup_le ⟨_, Set.mem_image_of_mem _ hyHat_mem⟩ ?_
      rintro _ ⟨y', hy', rfl⟩
      exact (hsad_xy.2.2 x hx y' (hB₂_sub hy')).1
    have hsup_ge : lpLagrangian P x yHat ≤ sSup ((fun y' ↦ lpLagrangian P x y') '' B₂) :=
      le_csSup (bddAbove_image_lpLagrangian_snd P hB₂_bdd x) (Set.mem_image_of_mem _ hyHat_mem)
    have hinf_ge : lpLagrangian P x y ≤ sInf ((fun x' ↦ lpLagrangian P x' y) '' B₁) := by
      refine le_csInf ⟨_, Set.mem_image_of_mem _ hxHat_mem⟩ ?_
      rintro _ ⟨x', hx', rfl⟩
      exact (hsad_xy.2.2 x' (hB₁_sub hx') y hy).2
    have hinf_le : sInf ((fun x' ↦ lpLagrangian P x' y) '' B₁) ≤ lpLagrangian P xHat y :=
      csInf_le (bddBelow_image_lpLagrangian_fst P hB₁_bdd y) (Set.mem_image_of_mem _ hxHat_mem)
    rw [partialPrimalDualGap_def]
    linarith

end PartialPrimalDualGap

/-! ### Exact Embedding Identification Between `chambollePockStep` and `lpPdhgStep` -/

section EmbeddingIdentification

variable {m₁ m₂ n : ℕ}

/-- Under `IsExtendedBox P.l P.u` and `0 < τ, σ`, the operator-coupled Chambolle–Pock step on
`(lpCouplingOp P, lpF P, lpG P)` equals `lpPdhgStep P τ σ θ`. -/
theorem chambollePockStep_lp_eq_lpPdhgStep {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    PrimalDualSplitting.chambollePockStep (lpCouplingOp P) (lpF P) (lpG P) τ σ θ z =
      lpPdhgStep P τ σ θ z := by
  rcases z with ⟨x, y⟩
  ext1
  · exact chambollePockStep_lp_fst hBox hτ σ θ x y
  · exact chambollePockStep_lp_snd hBox hτ hσ θ x y

/-- Under `IsExtendedBox P.l P.u` and `0 < τ, σ`, the iterate sequence of `chambollePockSeq` on
`(lpCouplingOp P, lpF P, lpG P)` equals `lpPdhgSeq P τ σ θ z₀` at every step `k : ℕ`. -/
theorem chambollePockSeq_lp_eq_lpPdhgSeq {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (θ : ℝ) (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (k : ℕ) :
    PrimalDualSplitting.chambollePockSeq (lpCouplingOp P) (lpF P) (lpG P) τ σ θ z₀ k =
      lpPdhgSeq P τ σ θ z₀ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [PrimalDualSplitting.chambollePockSeq_succ, lpPdhgSeq_succ, ih,
      chambollePockStep_lp_eq_lpPdhgStep hBox hτ hσ θ]

end EmbeddingIdentification

/-! ### Appendix D Sequence Quantities `A_n, B_n, C_n, D_n` and Telescoping Inequalities -/

section AppendixDTelescoping

variable {m₁ m₂ n : ℕ}

/-- Shifted quadratic distance term `A_k = ‖y - y^{k-1}‖² / (2σ) + ‖x - x^k‖² / (2τ)`
(with `0 - 1 = 0` implementing `y^{-1} = y^0`). -/
def seqTermA (τ σ : ℝ≥0) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (k : ℕ) : ℝ :=
  ‖y - (z (k - 1)).2‖ ^ 2 / (2 * (σ : ℝ)) + ‖x - (z k).1‖ ^ 2 / (2 * (τ : ℝ))

/-- Dual step-damping term `B_k = (1 - ‖K'‖ √(σ τ)) * ‖y^k - y^{k-1}‖² / (2σ)`. -/
def seqTermB (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0)
    (z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (k : ℕ) : ℝ :=
  (1 - ‖matrixToEuclideanCLM P.stackedMatrix‖ * Real.sqrt ((σ : ℝ) * (τ : ℝ))) *
    (‖(z k).2 - (z (k - 1)).2‖ ^ 2 / (2 * (σ : ℝ)))

/-- Primal step-energy term `C_k = ‖x^k - x^{k-1}‖² / (2τ)`. -/
def seqTermC (τ : ℝ≥0)
    (z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (k : ℕ) : ℝ :=
  ‖(z k).1 - (z (k - 1)).1‖ ^ 2 / (2 * (τ : ℝ))

/-- Bilinear coupling cross-term `D_k = ⟪K'(x^k - x^{k-1}), y - y^{k-1}⟫`. -/
def seqTermD (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (k : ℕ) : ℝ :=
  ⟪matrixToEuclideanCLM P.stackedMatrix ((z k).1 - (z (k - 1)).1), y - (z (k - 1)).2⟫_ℝ

/-- **Shifted One-Step Telescoping Inequality**: for all `k ≥ 1`, `(x, y) ∈ P.primalBox ×
P.dualBox`, and `z = lpPdhgSeq P τ σ 1 z₀`,
`L(x^{k+1}, y) - L(x, y^k) + A_{k+1} + B_k + C_{k+1} - ‖K'‖ √(τ σ) C_k + D_{k+1} - D_k ≤ A_k`. -/
theorem appendixD_one_step_inequality {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : x ∈ P.primalBox) (hy : y ∈ P.dualBox) {k : ℕ} (hk : 1 ≤ k) :
    let z := lpPdhgSeq P τ σ 1 z₀
    lpLagrangian P (z (k + 1)).1 y - lpLagrangian P x (z k).2 +
      seqTermA τ σ x y z (k + 1) + seqTermB P τ σ z k + seqTermC τ z (k + 1) -
      ‖matrixToEuclideanCLM P.stackedMatrix‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ)) * seqTermC τ z k +
      seqTermD P y z (k + 1) - seqTermD P y z k ≤ seqTermA τ σ x y z k := by
  intro z
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  set K' := matrixToEuclideanCLM P.stackedMatrix
  set xPrev := (z m).1
  set yPrev := (z m).2
  set xCurr := (z (m + 1)).1
  set yCurr := (z (m + 1)).2
  set xNext := (z (m + 2)).1
  set xBar := xCurr + (1 : ℝ) • (xCurr - xPrev)
  have hxNext_eq : BoxProjection.extendedEuclideanBoxProj P.l P.u
      (xCurr - (τ : ℝ) • (P.c - K'.adjoint yCurr)) = xNext := by
    change (lpPdhgStep P τ σ 1 (z (m + 1))).1 = (z (m + 2)).1
    rw [← lpPdhgSeq_succ]
  have hxCurr_step : (lpPdhgStep P τ σ 1 (z m)).1 = xCurr := by
    dsimp only [xCurr, z]; rw [lpPdhgSeq_succ]
  have hyCurr_eq : BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper
      (yPrev + (σ : ℝ) • (P.rhs - K' xBar)) = yCurr := by
    dsimp only [yCurr, yPrev, xBar, z, K']
    rw [lpPdhgSeq_succ, lpPdhgStep_snd, hxCurr_step]
  have hx_vi : ⟪(xCurr - (τ : ℝ) • (P.c - K'.adjoint yCurr)) - xNext, x - xNext⟫_ℝ ≤ 0 := by
    rw [BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection hBox] at hxNext_eq
    exact ((GameTheory.eq_hilbertProjection_iff
      (BoxProjection.nonempty_extendedBox_iff.mpr hBox)
      (BoxProjection.isClosed_extendedBox P.l P.u).isComplete
      (BoxProjection.convex_extendedBox P.l P.u)).mp hxNext_eq.symm).2 x
      (P.primalBox_def ▸ hx)
  have hy_vi : ⟪(yPrev + (σ : ℝ) • (P.rhs - K' xBar)) - yCurr, y - yCurr⟫_ℝ ≤ 0 := by
    rw [BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection P.isExtendedBox_dualBox]
      at hyCurr_eq
    exact ((GameTheory.eq_hilbertProjection_iff
      (BoxProjection.nonempty_extendedBox_iff.mpr P.isExtendedBox_dualBox)
      (BoxProjection.isClosed_extendedBox P.dualLower P.dualUpper).isComplete
      (BoxProjection.convex_extendedBox P.dualLower P.dualUpper)).mp hyCurr_eq.symm).2 y
      (P.dualBox_def ▸ hy)
  have hx_pol : ⟪xCurr - xNext, x - xNext⟫_ℝ =
      (‖xNext - xCurr‖ ^ 2 + ‖x - xNext‖ ^ 2 - ‖x - xCurr‖ ^ 2) / 2 := by
    have hsub : ‖x - xCurr‖ ^ 2 =
        ‖x - xNext‖ ^ 2 - 2 * ⟪x - xNext, xCurr - xNext⟫_ℝ + ‖xCurr - xNext‖ ^ 2 := by
      rw [show x - xCurr = (x - xNext) - (xCurr - xNext) by abel, norm_sub_sq_real]
    rw [real_inner_comm (xCurr - xNext) (x - xNext), norm_sub_rev xCurr xNext] at hsub
    linarith
  have hy_pol : ⟪yPrev - yCurr, y - yCurr⟫_ℝ =
      (‖yCurr - yPrev‖ ^ 2 + ‖y - yCurr‖ ^ 2 - ‖y - yPrev‖ ^ 2) / 2 := by
    have hsub : ‖y - yPrev‖ ^ 2 =
        ‖y - yCurr‖ ^ 2 - 2 * ⟪y - yCurr, yPrev - yCurr⟫_ℝ + ‖yPrev - yCurr‖ ^ 2 := by
      rw [show y - yPrev = (y - yCurr) - (yPrev - yCurr) by abel, norm_sub_sq_real]
    rw [real_inner_comm (yPrev - yCurr) (y - yCurr), norm_sub_rev yPrev yCurr] at hsub
    linarith
  have hx_div :
      (‖xNext - xCurr‖ ^ 2 + ‖x - xNext‖ ^ 2 - ‖x - xCurr‖ ^ 2) / (2 * (τ : ℝ)) +
        ⟪P.c - K'.adjoint yCurr, xNext - x⟫_ℝ ≤ 0 := by
    have h1 :
        ⟪xCurr - xNext, x - xNext⟫_ℝ + (τ : ℝ) * ⟪P.c - K'.adjoint yCurr, xNext - x⟫_ℝ ≤ 0 := by
      have hneg : ⟪P.c - K'.adjoint yCurr, x - xNext⟫_ℝ =
          -⟪P.c - K'.adjoint yCurr, xNext - x⟫_ℝ := by
        rw [show x - xNext = -(xNext - x) by abel, inner_neg_right]
      have hrew : ⟪(xCurr - (τ : ℝ) • (P.c - K'.adjoint yCurr)) - xNext, x - xNext⟫_ℝ =
          ⟪xCurr - xNext, x - xNext⟫_ℝ + (τ : ℝ) * ⟪P.c - K'.adjoint yCurr, xNext - x⟫_ℝ := by
        rw [show (xCurr - (τ : ℝ) • (P.c - K'.adjoint yCurr)) - xNext =
            (xCurr - xNext) - (τ : ℝ) • (P.c - K'.adjoint yCurr) by abel,
          inner_sub_left, real_inner_smul_left, hneg]
        ring
      linarith
    have h2 := div_nonpos_of_nonpos_of_nonneg h1 hτ_pos.le
    rw [hx_pol] at h2
    have hsimp : ((‖xNext - xCurr‖ ^ 2 + ‖x - xNext‖ ^ 2 - ‖x - xCurr‖ ^ 2) / 2 +
        (τ : ℝ) * ⟪P.c - K'.adjoint yCurr, xNext - x⟫_ℝ) / (τ : ℝ) =
        (‖xNext - xCurr‖ ^ 2 + ‖x - xNext‖ ^ 2 - ‖x - xCurr‖ ^ 2) / (2 * (τ : ℝ)) +
          ⟪P.c - K'.adjoint yCurr, xNext - x⟫_ℝ := by
      field_simp [hτ_pos.ne']
    linarith
  have hy_div :
      (‖yCurr - yPrev‖ ^ 2 + ‖y - yCurr‖ ^ 2 - ‖y - yPrev‖ ^ 2) / (2 * (σ : ℝ)) +
        ⟪P.rhs - K' xBar, y - yCurr⟫_ℝ ≤ 0 := by
    have h1 : ⟪yPrev - yCurr, y - yCurr⟫_ℝ + (σ : ℝ) * ⟪P.rhs - K' xBar, y - yCurr⟫_ℝ ≤ 0 := by
      have hrew : ⟪(yPrev + (σ : ℝ) • (P.rhs - K' xBar)) - yCurr, y - yCurr⟫_ℝ =
          ⟪yPrev - yCurr, y - yCurr⟫_ℝ + (σ : ℝ) * ⟪P.rhs - K' xBar, y - yCurr⟫_ℝ := by
        rw [show (yPrev + (σ : ℝ) • (P.rhs - K' xBar)) - yCurr =
            (yPrev - yCurr) + (σ : ℝ) • (P.rhs - K' xBar) by abel,
          inner_add_left, real_inner_smul_left]
      linarith
    have h2 := div_nonpos_of_nonpos_of_nonneg h1 hσ_pos.le
    rw [hy_pol] at h2
    have hsimp : ((‖yCurr - yPrev‖ ^ 2 + ‖y - yCurr‖ ^ 2 - ‖y - yPrev‖ ^ 2) / 2 +
        (σ : ℝ) * ⟪P.rhs - K' xBar, y - yCurr⟫_ℝ) / (σ : ℝ) =
        (‖yCurr - yPrev‖ ^ 2 + ‖y - yCurr‖ ^ 2 - ‖y - yPrev‖ ^ 2) / (2 * (σ : ℝ)) +
          ⟪P.rhs - K' xBar, y - yCurr⟫_ℝ := by
      field_simp [hσ_pos.ne']
    linarith
  have hlag_cross :
      (lpLagrangian P xNext y - lpLagrangian P x yCurr) +
        (⟪K' (xNext - xCurr), y - yCurr⟫_ℝ - ⟪K' (xCurr - xPrev), y - yPrev⟫_ℝ +
          ⟪K' (xCurr - xPrev), yCurr - yPrev⟫_ℝ) =
      ⟪P.c - K'.adjoint yCurr, xNext - x⟫_ℝ + ⟪P.rhs - K' xBar, y - yCurr⟫_ℝ := by
    have hxBar_eq : K' xBar = (2 : ℝ) • K' xCurr - K' xPrev := by
      rw [show xBar = (2 : ℝ) • xCurr - xPrev by dsimp only [xBar]; module, map_sub, map_smul]
    have hadj : ⟪K'.adjoint yCurr, xNext - x⟫_ℝ = ⟪K' (xNext - x), yCurr⟫_ℝ := by
      rw [K'.adjoint_inner_left, real_inner_comm]
    rw [lpLagrangian_def, lpLagrangian_def, inner_sub_left, hadj, hxBar_eq]
    have hcomm1 : ⟪y, K' xNext - P.rhs⟫_ℝ = ⟪K' xNext - P.rhs, y⟫_ℝ := real_inner_comm _ _
    have hcomm2 : ⟪yCurr, K' x - P.rhs⟫_ℝ = ⟪K' x - P.rhs, yCurr⟫_ℝ := real_inner_comm _ _
    rw [hcomm1, hcomm2]
    simp only [map_sub, inner_sub_left, inner_sub_right, real_inner_smul_left]
    ring
  have young_cross :
      -(‖K'‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ)) *
          (‖xCurr - xPrev‖ ^ 2 / (2 * (τ : ℝ)) + ‖yCurr - yPrev‖ ^ 2 / (2 * (σ : ℝ)))) ≤
        ⟪K' (xCurr - xPrev), yCurr - yPrev⟫_ℝ := by
    set a := ‖xCurr - xPrev‖ / Real.sqrt (τ : ℝ)
    set b := ‖yCurr - yPrev‖ / Real.sqrt (σ : ℝ)
    have ha_sq : a ^ 2 / 2 = ‖xCurr - xPrev‖ ^ 2 / (2 * (τ : ℝ)) := by
      dsimp only [a]; rw [div_pow, Real.sq_sqrt hτ_pos.le]; ring
    have hb_sq : b ^ 2 / 2 = ‖yCurr - yPrev‖ ^ 2 / (2 * (σ : ℝ)) := by
      dsimp only [b]; rw [div_pow, Real.sq_sqrt hσ_pos.le]; ring
    have hab : ‖xCurr - xPrev‖ * ‖yCurr - yPrev‖ = Real.sqrt ((τ : ℝ) * (σ : ℝ)) * (a * b) := by
      have hx_a : ‖xCurr - xPrev‖ = Real.sqrt (τ : ℝ) * a := by
        dsimp only [a]; field_simp [(Real.sqrt_pos.2 hτ_pos).ne']
      have hy_b : ‖yCurr - yPrev‖ = Real.sqrt (σ : ℝ) * b := by
        dsimp only [b]; field_simp [(Real.sqrt_pos.2 hσ_pos).ne']
      rw [hx_a, hy_b, Real.sqrt_mul hτ_pos.le]; ring
    have habs : |⟪K' (xCurr - xPrev), yCurr - yPrev⟫_ℝ| ≤
        ‖K'‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ)) *
          (‖xCurr - xPrev‖ ^ 2 / (2 * (τ : ℝ)) + ‖yCurr - yPrev‖ ^ 2 / (2 * (σ : ℝ))) := by
      calc |⟪K' (xCurr - xPrev), yCurr - yPrev⟫_ℝ|
          ≤ ‖K' (xCurr - xPrev)‖ * ‖yCurr - yPrev‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖K'‖ * ‖xCurr - xPrev‖ * ‖yCurr - yPrev‖ :=
          mul_le_mul_of_nonneg_right (K'.le_opNorm _) (norm_nonneg _)
        _ = ‖K'‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ)) * (a * b) := by rw [mul_assoc ‖K'‖, hab]; ring
        _ ≤ ‖K'‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ)) * (a ^ 2 / 2 + b ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (a - b)]) (by positivity)
        _ = ‖K'‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ)) *
            (‖xCurr - xPrev‖ ^ 2 / (2 * (τ : ℝ)) + ‖yCurr - yPrev‖ ^ 2 / (2 * (σ : ℝ))) := by
          rw [ha_sq, hb_sq]
    exact neg_le_of_abs_le habs
  have hsqrt_comm : Real.sqrt ((σ : ℝ) * (τ : ℝ)) = Real.sqrt ((τ : ℝ) * (σ : ℝ)) := by
    rw [mul_comm]
  dsimp only [seqTermA, seqTermB, seqTermC, seqTermD]
  simp only [Nat.add_sub_cancel]
  change lpLagrangian P xNext y - lpLagrangian P x yCurr +
      (‖y - yCurr‖ ^ 2 / (2 * (σ : ℝ)) + ‖x - xNext‖ ^ 2 / (2 * (τ : ℝ))) +
      (1 - ‖K'‖ * Real.sqrt ((σ : ℝ) * (τ : ℝ))) * (‖yCurr - yPrev‖ ^ 2 / (2 * (σ : ℝ))) +
      ‖xNext - xCurr‖ ^ 2 / (2 * (τ : ℝ)) -
      ‖K'‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ)) * (‖xCurr - xPrev‖ ^ 2 / (2 * (τ : ℝ))) +
      ⟪K' (xNext - xCurr), y - yCurr⟫_ℝ - ⟪K' (xCurr - xPrev), y - yPrev⟫_ℝ ≤
    ‖y - yPrev‖ ^ 2 / (2 * (σ : ℝ)) + ‖x - xCurr‖ ^ 2 / (2 * (τ : ℝ))
  rw [hsqrt_comm]
  have hdiv_x : (‖xNext - xCurr‖ ^ 2 + ‖x - xNext‖ ^ 2 - ‖x - xCurr‖ ^ 2) / (2 * (τ : ℝ)) =
      ‖xNext - xCurr‖ ^ 2 / (2 * (τ : ℝ)) + ‖x - xNext‖ ^ 2 / (2 * (τ : ℝ)) -
        ‖x - xCurr‖ ^ 2 / (2 * (τ : ℝ)) := by ring
  have hdiv_y : (‖yCurr - yPrev‖ ^ 2 + ‖y - yCurr‖ ^ 2 - ‖y - yPrev‖ ^ 2) / (2 * (σ : ℝ)) =
      ‖yCurr - yPrev‖ ^ 2 / (2 * (σ : ℝ)) + ‖y - yCurr‖ ^ 2 / (2 * (σ : ℝ)) -
        ‖y - yPrev‖ ^ 2 / (2 * (σ : ℝ)) := by ring
  linarith [hx_div, hy_div, hlag_cross, young_cross, hdiv_x, hdiv_y]

/-- **Telescoped Shifted Energy Inequality**: summing `appendixD_one_step_inequality` from
`k = m` to `N - 1` for `1 ≤ m` and `m < N`. -/
theorem appendixD_telescoped_inequality {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : x ∈ P.primalBox) (hy : y ∈ P.dualBox) {m N : ℕ} (hm : 1 ≤ m) (hN : m < N) :
    let z := lpPdhgSeq P τ σ 1 z₀
    let α := ‖matrixToEuclideanCLM P.stackedMatrix‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ))
    seqTermA τ σ x y z N +
      (∑ k ∈ Finset.Ico m N, (lpLagrangian P (z (k + 1)).1 y - lpLagrangian P x (z k).2)) +
      (∑ k ∈ Finset.Ico m N, seqTermB P τ σ z k) +
      seqTermC τ z N - α * seqTermC τ z m +
      (1 - α) * (∑ k ∈ Finset.Ico m (N - 1), seqTermC τ z (k + 1)) +
      seqTermD P y z N - seqTermD P y z m ≤ seqTermA τ σ x y z m := by
  intro z α
  refine Nat.le_induction ?_ ?_ N (Nat.succ_le_of_lt hN)
  · simp only [Nat.succ_eq_add_one, Nat.Ico_succ_singleton, Finset.sum_singleton,
      Nat.add_sub_cancel, Finset.Ico_self, Finset.sum_empty, mul_zero]
    have hone := appendixD_one_step_inequality hBox hτ hσ z₀ hx hy hm
    dsimp only [z, α] at hone ⊢
    linarith
  · intro M hM ih
    have hM1 : 1 ≤ M := hm.trans (Nat.le_of_succ_le hM)
    have hone := appendixD_one_step_inequality hBox hτ hσ z₀ hx hy hM1
    dsimp only [z, α] at hone
    rw [Finset.sum_Ico_succ_top (Nat.le_of_succ_le hM),
      Finset.sum_Ico_succ_top (Nat.le_of_succ_le hM), Nat.add_sub_cancel]
    have hsplit : ∑ k ∈ Finset.Ico m M, seqTermC τ z (k + 1) =
        (∑ k ∈ Finset.Ico m (M - 1), seqTermC τ z (k + 1)) + seqTermC τ z M := by
      have hM_sub : m ≤ M - 1 := by omega
      have hM_eq : M = (M - 1) + 1 := by omega
      conv_lhs => rw [hM_eq, Finset.sum_Ico_succ_top hM_sub]
      rw [← hM_eq]
    rw [hsplit]
    linarith

/-- **Telescoped Shifted Boundedness Inequality**: absorbing `C_N + D_N` via Cauchy–Schwarz and
Young's inequality for any `1 ≤ m` and `m < N`. -/
theorem appendixD_telescoped_boundedness {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : x ∈ P.primalBox) (hy : y ∈ P.dualBox) {m N : ℕ} (hm : 1 ≤ m) (hN : m < N) :
    let z := lpPdhgSeq P τ σ 1 z₀
    let K' := matrixToEuclideanCLM P.stackedMatrix
    let α := ‖K'‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ))
    (∑ k ∈ Finset.Ico m N, (lpLagrangian P (z (k + 1)).1 y - lpLagrangian P x (z k).2)) +
      (∑ k ∈ Finset.Ico m N, seqTermB P τ σ z k) +
      (1 - α) * (∑ k ∈ Finset.Ico m (N - 1), seqTermC τ z (k + 1)) +
      (1 - (τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2) * (‖y - (z (N - 1)).2‖ ^ 2 / (2 * (σ : ℝ))) +
      ‖x - (z N).1‖ ^ 2 / (2 * (τ : ℝ)) ≤
      seqTermA τ σ x y z m + α * seqTermC τ z m + seqTermD P y z m := by
  intro z K' α
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have htele : seqTermA τ σ x y z N +
      (∑ k ∈ Finset.Ico m N, (lpLagrangian P (z (k + 1)).1 y - lpLagrangian P x (z k).2)) +
      (∑ k ∈ Finset.Ico m N, seqTermB P τ σ z k) +
      seqTermC τ z N - α * seqTermC τ z m +
      (1 - α) * (∑ k ∈ Finset.Ico m (N - 1), seqTermC τ z (k + 1)) +
      seqTermD P y z N - seqTermD P y z m ≤ seqTermA τ σ x y z m :=
    appendixD_telescoped_inequality hBox hτ hσ z₀ hx hy hm hN
  set dx := (z N).1 - (z (N - 1)).1
  set dy := y - (z (N - 1)).2
  have hSA : seqTermA τ σ x y z N = ‖dy‖ ^ 2 / (2 * (σ : ℝ)) + ‖x - (z N).1‖ ^ 2 / (2 * (τ : ℝ)) :=
    rfl
  have hSC : seqTermC τ z N = ‖dx‖ ^ 2 / (2 * (τ : ℝ)) := rfl
  have habs_D : -(‖K'‖ * ‖dx‖ * ‖dy‖) ≤ seqTermD P y z N := by
    dsimp only [seqTermD]
    have hcs : |⟪K' dx, dy⟫_ℝ| ≤ ‖K'‖ * ‖dx‖ * ‖dy‖ := by
      calc |⟪K' dx, dy⟫_ℝ| ≤ ‖K' dx‖ * ‖dy‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖K'‖ * ‖dx‖ * ‖dy‖ :=
          mul_le_mul_of_nonneg_right (K'.le_opNorm _) (norm_nonneg _)
    exact neg_le_of_abs_le hcs
  have hyoung : ‖K'‖ * ‖dx‖ * ‖dy‖ ≤
      ‖dx‖ ^ 2 / (2 * (τ : ℝ)) +
        ((τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2) * (‖dy‖ ^ 2 / (2 * (σ : ℝ))) := by
    set u := ‖dx‖ / Real.sqrt (2 * (τ : ℝ))
    set v := Real.sqrt ((τ : ℝ) / 2) * ‖K'‖ * ‖dy‖
    have hu_sq : u ^ 2 = ‖dx‖ ^ 2 / (2 * (τ : ℝ)) := by
      dsimp only [u]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hv_sq : v ^ 2 = ((τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2) * (‖dy‖ ^ 2 / (2 * (σ : ℝ))) := by
      dsimp only [v]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hσ_pos.ne']
    have huv : 2 * (u * v) = ‖K'‖ * ‖dx‖ * ‖dy‖ := by
      dsimp only [u, v]
      have hprod : Real.sqrt ((τ : ℝ) / 2) / Real.sqrt (2 * (τ : ℝ)) = 1 / 2 := by
        rw [← Real.sqrt_div (by positivity),
          show ((τ : ℝ) / 2) / (2 * (τ : ℝ)) = (1 / 2 : ℝ) ^ 2 by field_simp [hτ_pos.ne'],
          Real.sqrt_sq (by norm_num)]
      calc 2 * ((‖dx‖ / Real.sqrt (2 * (τ : ℝ))) * (Real.sqrt ((τ : ℝ) / 2) * ‖K'‖ * ‖dy‖))
          = 2 * (Real.sqrt ((τ : ℝ) / 2) / Real.sqrt (2 * (τ : ℝ))) *
              (‖K'‖ * ‖dx‖ * ‖dy‖) := by ring
        _ = ‖K'‖ * ‖dx‖ * ‖dy‖ := by rw [hprod]; ring
    linarith [sq_nonneg (u - v), hu_sq, hv_sq, huv]
  have hDN := (neg_le_neg hyoung).trans habs_D
  rw [neg_add] at hDN
  have hexp : (1 - (τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2) * (‖dy‖ ^ 2 / (2 * (σ : ℝ))) =
      ‖dy‖ ^ 2 / (2 * (σ : ℝ)) -
        ((τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2) * (‖dy‖ ^ 2 / (2 * (σ : ℝ))) := by ring
  rw [hSA, hSC] at htele
  rw [hexp]
  linarith [htele, hDN]

/-- **Saddle-Point Tail Energy Bound**: instantiating `appendixD_telescoped_boundedness` at a
Lagrangian saddle point `(xStar, yStar)` under `(τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2 ≤ 1` drops the
nonnegative Lagrangian difference, `seqTermB`, and `(1 - α) * ∑ seqTermC` sums for `1 ≤ m < N`. -/
theorem appendixD_saddlePoint_tail_bound {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM P.stackedMatrix‖ ^ 2 ≤ 1)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hsad : IsLagrangianSaddlePoint P xStar yStar) {m N : ℕ} (hm : 1 ≤ m) (hN : m < N) :
    let z := lpPdhgSeq P τ σ 1 z₀
    let K' := matrixToEuclideanCLM P.stackedMatrix
    let α := ‖K'‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ))
    (1 - (τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2) * (‖yStar - (z (N - 1)).2‖ ^ 2 / (2 * (σ : ℝ))) +
      ‖xStar - (z N).1‖ ^ 2 / (2 * (τ : ℝ)) ≤
      seqTermA τ σ xStar yStar z m + α * seqTermC τ z m + seqTermD P yStar z m := by
  intro z K' α
  have hbdd := appendixD_telescoped_boundedness hBox hτ hσ z₀ hsad.1 hsad.2.1 hm hN
  have hα_le : α ≤ 1 := by
    have hsq : α ^ 2 ≤ 1 ^ 2 := by
      dsimp only [α]; rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
      linarith
    nlinarith [show 0 ≤ α by dsimp only [α]; positivity]
  have hα_symm : ‖K'‖ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) ≤ 1 := by
    rwa [mul_comm (σ : ℝ) (τ : ℝ)]
  have hL_nn :
      0 ≤ ∑ k ∈ Finset.Ico m N,
        (lpLagrangian P (z (k + 1)).1 yStar - lpLagrangian P xStar (z k).2) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk_ge : 1 ≤ k := hm.trans (Finset.mem_Ico.mp hk).1
    have hx_mem : (z (k + 1)).1 ∈ P.primalBox :=
      (lpPdhgSeq_mem_box_of_pos hBox τ σ 1 z₀ (Nat.succ_pos k)).1
    have hy_mem : (z k).2 ∈ P.dualBox :=
      (lpPdhgSeq_mem_box_of_pos hBox τ σ 1 z₀ hk_ge).2
    have h1 := (hsad.2.2 (z (k + 1)).1 hx_mem (z k).2 hy_mem).1
    have h2 := (hsad.2.2 (z (k + 1)).1 hx_mem (z k).2 hy_mem).2
    linarith
  have hB_nn : 0 ≤ ∑ k ∈ Finset.Ico m N, seqTermB P τ σ z k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.mpr hα_symm) (by positivity)
  have hC_nn : 0 ≤ (1 - α) * ∑ k ∈ Finset.Ico m (N - 1), seqTermC τ z (k + 1) :=
    mul_nonneg (sub_nonneg.mpr hα_le) (Finset.sum_nonneg fun _ _ ↦ by dsimp [seqTermC]; positivity)
  dsimp only [z, K', α] at hbdd hL_nn hB_nn hC_nn ⊢
  linarith

/-- Index-shifted ergodic Lagrangian bound over `1 ≤ k ≤ N` deduced from
`appendixD_telescoped_boundedness` at `m = 1`. -/
theorem appendixD_shifted_ergodic_lpLagrangian_diff_le {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM P.stackedMatrix‖ ^ 2 ≤ 1)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    {N : ℕ} (hN : 0 < N) {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : x ∈ P.primalBox) (hy : y ∈ P.dualBox) :
    let z := lpPdhgSeq P τ σ 1 z₀
    let xAvg := (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, (z (k + 1)).1
    let yAvg := (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, (z k).2
    let α := ‖matrixToEuclideanCLM P.stackedMatrix‖ * Real.sqrt ((τ : ℝ) * (σ : ℝ))
    lpLagrangian P xAvg y - lpLagrangian P x yAvg ≤
      (N : ℝ)⁻¹ * (seqTermA τ σ x y z 1 + α * seqTermC τ z 1 + seqTermD P y z 1) := by
  intro z xAvg yAvg α
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  set K' := matrixToEuclideanCLM P.stackedMatrix
  have hα_le : α ≤ 1 := by
    have hsq : α ^ 2 ≤ 1 ^ 2 := by
      dsimp only [α]; rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
      linarith
    nlinarith [show 0 ≤ α by dsimp only [α]; positivity]
  have hα_symm : ‖K'‖ * Real.sqrt ((σ : ℝ) * (τ : ℝ)) ≤ 1 := by
    rwa [mul_comm (σ : ℝ) (τ : ℝ)]
  have hbdd : (∑ k ∈ Finset.Ico 1 (1 + N),
      (lpLagrangian P (z (k + 1)).1 y - lpLagrangian P x (z k).2)) +
      (∑ k ∈ Finset.Ico 1 (1 + N), seqTermB P τ σ z k) +
      (1 - α) * (∑ k ∈ Finset.Ico 1 (1 + N - 1), seqTermC τ z (k + 1)) +
      (1 - (τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2) * (‖y - (z (1 + N - 1)).2‖ ^ 2 / (2 * (σ : ℝ))) +
      ‖x - (z (1 + N)).1‖ ^ 2 / (2 * (τ : ℝ)) ≤
      seqTermA τ σ x y z 1 + α * seqTermC τ z 1 + seqTermD P y z 1 :=
    appendixD_telescoped_boundedness hBox hτ hσ z₀ hx hy le_rfl
      (Nat.lt_add_of_pos_right hN : 1 < 1 + N)
  have hB_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 (1 + N), seqTermB P τ σ z k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.mpr hα_symm) (by positivity)
  have hC_nn : 0 ≤ (1 - α) * ∑ k ∈ Finset.Ico 1 (1 + N - 1), seqTermC τ z (k + 1) :=
    mul_nonneg (sub_nonneg.mpr hα_le) (Finset.sum_nonneg fun _ _ ↦ by dsimp [seqTermC]; positivity)
  have hy_nn : 0 ≤ (1 - (τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2) *
      (‖y - (z (1 + N - 1)).2‖ ^ 2 / (2 * (σ : ℝ))) :=
    mul_nonneg (sub_nonneg.mpr hstep) (by positivity)
  have hx_nn : 0 ≤ ‖x - (z (1 + N)).1‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
  have hsum_le : ∑ k ∈ Finset.Icc 1 N, (lpLagrangian P (z (k + 1)).1 y - lpLagrangian P x (z k).2) ≤
      seqTermA τ σ x y z 1 + α * seqTermC τ z 1 + seqTermD P y z 1 := by
    have hIcc : Finset.Ico 1 (1 + N) = Finset.Icc 1 N := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIcc] at hbdd hB_nn
    linarith
  have hlin : lpLagrangian P xAvg y - lpLagrangian P x yAvg =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N,
        (lpLagrangian P (z (k + 1)).1 y - lpLagrangian P x (z k).2) := by
    have hx_eq : lpLagrangian P xAvg y =
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, lpLagrangian P (z (k + 1)).1 y := by
      dsimp only [xAvg]
      rw [lpLagrangian_eq_add_inner_sub_adjoint, inner_smul_right, inner_sum]
      simp only [lpLagrangian_eq_add_inner_sub_adjoint, Finset.sum_add_distrib, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hN_ne]
    have hy_eq : lpLagrangian P x yAvg =
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, lpLagrangian P x (z k).2 := by
      dsimp only [yAvg]
      rw [lpLagrangian_def, real_inner_smul_left, sum_inner]
      simp only [lpLagrangian_def, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hN_ne]
    rw [hx_eq, hy_eq, Finset.sum_sub_distrib, mul_sub]
  rw [hlin]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

end AppendixDTelescoping

/-! ### Ergodic $O(1/N)$ Rate, Weak Cluster Points, and Theorem D.1 -/

section ErgodicAndConvergence

variable {m₁ m₂ n : ℕ}

/-- Primal Cesàro average `(1 / N) • ∑_{k=1}^N x^k` along `lpPdhgSeq P τ σ 1 z₀`. -/
def lpErgodicPrimal (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (N : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, (lpPdhgSeq P τ σ 1 z₀ k).1

/-- Dual Cesàro average `(1 / N) • ∑_{k=1}^N y^k` along `lpPdhgSeq P τ σ 1 z₀`. -/
def lpErgodicDual (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (N : ℕ) :
    EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, (lpPdhgSeq P τ σ 1 z₀ k).2

/-- For every `N ≥ 1`, `(lpErgodicPrimal P τ σ z₀ N, lpErgodicDual P τ σ z₀ N)` belongs to
`P.primalBox × P.dualBox`. -/
theorem lpErgodic_mem_box {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) (τ σ : ℝ≥0)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) {N : ℕ} (hN : 0 < N) :
    lpErgodicPrimal P τ σ z₀ N ∈ P.primalBox ∧ lpErgodicDual P τ σ z₀ N ∈ P.dualBox := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hw0 : ∀ k ∈ Finset.Icc 1 N, (0 : ℝ) ≤ (N : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw1 : ∑ _k ∈ Finset.Icc 1 N, (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
  refine ⟨?_, ?_⟩
  · rw [lpErgodicPrimal, Finset.smul_sum]
    exact P.convex_primalBox.sum_mem hw0 hw1 fun k hk ↦
      (lpPdhgSeq_mem_box_of_pos hBox τ σ 1 z₀ (Finset.mem_Icc.mp hk).1).1
  · rw [lpErgodicDual, Finset.smul_sum]
    exact P.convex_dualBox.sum_mem hw0 hw1 fun k hk ↦
      (lpPdhgSeq_mem_box_of_pos hBox τ σ 1 z₀ (Finset.mem_Icc.mp hk).1).2

/-- **Ergodic $O(1/N)$ Lagrangian difference bound** for LP PDHG at `θ = 1`: for every `N ≥ 1` and
`(x, y) ∈ P.primalBox × P.dualBox`,
`L(xBar_N, y) - L(x, yBar_N) ≤ E_{-K', τ, σ}(z₀; x, y) / N`. -/
theorem ergodic_lpLagrangian_diff_le {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM P.stackedMatrix‖ ^ 2 ≤ 1)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    {N : ℕ} (hN : 0 < N) {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx : x ∈ P.primalBox) (hy : y ∈ P.dualBox) :
    lpLagrangian P (lpErgodicPrimal P τ σ z₀ N) y -
        lpLagrangian P x (lpErgodicDual P τ σ z₀ N) ≤
      (N : ℝ)⁻¹ * PrimalDualSplitting.lyapunovEnergy (lpCouplingOp P) τ σ z₀.1 z₀.2 x y := by
  have hmem := lpErgodic_mem_box hBox τ σ z₀ hN
  rw [← saddleGap_lp_eq P hmem.1 hx hmem.2 hy]
  have hx_dom : lpG P x ≠ ⊤ := (lpG_ne_top_iff P).mpr hx
  have hy_dom : TauCeti.fenchelConjugate
      (innerₗ (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))) (lpF P) y ≠ ⊤ := by
    rw [fenchelConjugate_lpF_eq_lpFStar]
    exact (lpFStar_ne_top_iff P).mpr hy
  have hstep' : (τ : ℝ) * (σ : ℝ) * ‖lpCouplingOp P‖ ^ 2 ≤ 1 := by
    rwa [norm_lpCouplingOp]
  have herg := PrimalDualSplitting.ergodic_saddleGap_le (lpCouplingOp P)
    (isProperPotential_lpF P) (convex_epigraph_lpF P) (lowerSemicontinuous_lpF P)
    (isProperPotential_lpG hBox) (convex_epigraph_lpG P) (lowerSemicontinuous_lpG P)
    hτ hσ hstep' z₀ hN hx_dom hy_dom
  have hx_eq : (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N,
      (PrimalDualSplitting.chambollePockSeq (lpCouplingOp P) (lpF P) (lpG P) τ σ 1 z₀ k).1 =
      lpErgodicPrimal P τ σ z₀ N := by
    rw [lpErgodicPrimal]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [chambollePockSeq_lp_eq_lpPdhgSeq hBox hτ hσ 1 z₀ k]
  have hy_eq : (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N,
      (PrimalDualSplitting.chambollePockSeq (lpCouplingOp P) (lpF P) (lpG P) τ σ 1 z₀ k).2 =
      lpErgodicDual P τ σ z₀ N := by
    rw [lpErgodicDual]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [chambollePockSeq_lp_eq_lpPdhgSeq hBox hτ hσ 1 z₀ k]
  rwa [hx_eq, hy_eq] at herg

/-- **Ergodic $O(1/N)$ Restricted Primal-Dual Gap Bound**: on any nonempty bounded
`B₁ ⊆ P.primalBox` and `B₂ ⊆ P.dualBox`, the Cesàro averages satisfy
`partialPrimalDualGap P B₁ B₂ xBar_N yBar_N ≤ (2 / N) * sSup_{(x, y) ∈ B₁ × B₂}
(‖x - x⁰‖² / (2τ) + ‖y - y⁰‖² / (2σ))`. -/
theorem ergodic_partialPrimalDualGap_le {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM P.stackedMatrix‖ ^ 2 ≤ 1)
    {B₁ : Set (EuclideanSpace ℝ (Fin n))} {B₂ : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))}
    (hB₁_ne : B₁.Nonempty) (hB₂_ne : B₂.Nonempty)
    (hB₁_sub : B₁ ⊆ P.primalBox) (hB₂_sub : B₂ ⊆ P.dualBox)
    (hB₁_bdd : IsBounded B₁) (hB₂_bdd : IsBounded B₂)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) {N : ℕ} (hN : 0 < N) :
    partialPrimalDualGap P B₁ B₂ (lpErgodicPrimal P τ σ z₀ N) (lpErgodicDual P τ σ z₀ N) ≤
      (2 / (N : ℝ)) *
        sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) ↦
          ‖p.1 - z₀.1‖ ^ 2 / (2 * (τ : ℝ)) + ‖p.2 - z₀.2‖ ^ 2 / (2 * (σ : ℝ))) ''
          (B₁ ×ˢ B₂)) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  set q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) → ℝ :=
    fun p ↦ ‖p.1 - z₀.1‖ ^ 2 / (2 * (τ : ℝ)) + ‖p.2 - z₀.2‖ ^ 2 / (2 * (σ : ℝ))
  have hq_bdd : BddAbove (q '' (B₁ ×ˢ B₂)) := by
    obtain ⟨R₁, hR₁⟩ := hB₁_bdd.subset_closedBall z₀.1
    obtain ⟨R₂, hR₂⟩ := hB₂_bdd.subset_closedBall z₀.2
    refine ⟨(max 0 R₁) ^ 2 / (2 * (τ : ℝ)) + (max 0 R₂) ^ 2 / (2 * (σ : ℝ)), ?_⟩
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hx_le : ‖x - z₀.1‖ ≤ max 0 R₁ :=
      (Metric.mem_closedBall.mp (hR₁ hx)).trans (le_max_right 0 R₁)
    have hy_le : ‖y - z₀.2‖ ≤ max 0 R₂ :=
      (Metric.mem_closedBall.mp (hR₂ hy)).trans (le_max_right 0 R₂)
    exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx_le 2)
      (by positivity))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy_le 2) (by positivity))
  have hE_le : ∀ x ∈ B₁, ∀ y ∈ B₂,
      PrimalDualSplitting.lyapunovEnergy (lpCouplingOp P) τ σ z₀.1 z₀.2 x y ≤
        2 * sSup (q '' (B₁ ×ˢ B₂)) := by
    intro x hx y hy
    have hstep' : (τ : ℝ) * (σ : ℝ) * ‖lpCouplingOp P‖ ^ 2 ≤ 1 := by
      rwa [norm_lpCouplingOp]
    have hsum_E : PrimalDualSplitting.lyapunovEnergy (-lpCouplingOp P) τ σ z₀.1 z₀.2 x y +
        PrimalDualSplitting.lyapunovEnergy (lpCouplingOp P) τ σ z₀.1 z₀.2 x y =
        2 * (‖z₀.1 - x‖ ^ 2 / (2 * (τ : ℝ)) + ‖z₀.2 - y‖ ^ 2 / (2 * (σ : ℝ))) := by
      simp only [PrimalDualSplitting.lyapunovEnergy_apply, neg_apply, inner_neg_left]; ring
    have hnn_neg : 0 ≤ PrimalDualSplitting.lyapunovEnergy (-lpCouplingOp P) τ σ z₀.1 z₀.2 x y :=
      PrimalDualSplitting.lyapunovEnergy_nonneg (-lpCouplingOp P) hτ hσ
        (by rwa [norm_neg]) z₀.1 z₀.2 x y
    have hq_mem : q (x, y) ≤ sSup (q '' (B₁ ×ˢ B₂)) :=
      le_csSup hq_bdd (Set.mem_image_of_mem q ⟨hx, hy⟩)
    have hnorm_symm : ‖z₀.1 - x‖ ^ 2 / (2 * (τ : ℝ)) + ‖z₀.2 - y‖ ^ 2 / (2 * (σ : ℝ)) =
        q (x, y) := by dsimp only [q]; rw [norm_sub_rev z₀.1 x, norm_sub_rev z₀.2 y]
    linarith
  set xBar := lpErgodicPrimal P τ σ z₀ N
  set yBar := lpErgodicDual P τ σ z₀ N
  set C := (2 / (N : ℝ)) * sSup (q '' (B₁ ×ˢ B₂))
  have hpoint : ∀ y ∈ B₂, ∀ x ∈ B₁, lpLagrangian P xBar y - lpLagrangian P x yBar ≤ C := by
    intro y hy x hx
    calc lpLagrangian P xBar y - lpLagrangian P x yBar
        ≤ (N : ℝ)⁻¹ * PrimalDualSplitting.lyapunovEnergy (lpCouplingOp P) τ σ z₀.1 z₀.2 x y :=
          ergodic_lpLagrangian_diff_le hBox hτ hσ hstep z₀ hN (hB₁_sub hx) (hB₂_sub hy)
      _ ≤ (N : ℝ)⁻¹ * (2 * sSup (q '' (B₁ ×ˢ B₂))) :=
          mul_le_mul_of_nonneg_left (hE_le x hx y hy) (by positivity)
      _ = C := by dsimp only [C]; ring
  obtain ⟨x₀_B, hx₀_B⟩ := hB₁_ne
  obtain ⟨y₀_B, hy₀_B⟩ := hB₂_ne
  rw [partialPrimalDualGap_def, sub_le_iff_le_add]
  refine csSup_le ⟨_, Set.mem_image_of_mem _ hy₀_B⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  have hinf_ge : lpLagrangian P xBar y - C ≤ sInf ((fun x' ↦ lpLagrangian P x' yBar) '' B₁) := by
    refine le_csInf ⟨_, Set.mem_image_of_mem _ hx₀_B⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    linarith [hpoint y hy x hx]
  dsimp only
  linarith

/-- **Ergodic Cluster-Point Optimality**: the limit `(xStar, yStar)` of any convergent
subsequence `N_k → ∞` of `(lpErgodicPrimal, lpErgodicDual)` is a Lagrangian saddle point of `P`. -/
theorem isLagrangianSaddlePoint_of_tendsto_ergodic_subseq {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM P.stackedMatrix‖ ^ 2 ≤ 1)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {xStar : EuclideanSpace ℝ (Fin n)} {yStar : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx_lim : Tendsto (fun k ↦ lpErgodicPrimal P τ σ z₀ (φ k)) atTop (𝓝 xStar))
    (hy_lim : Tendsto (fun k ↦ lpErgodicDual P τ σ z₀ (φ k)) atTop (𝓝 yStar)) :
    IsLagrangianSaddlePoint P xStar yStar := by
  have hφ_pos : ∀ᶠ k in atTop, 0 < φ k := hφ.eventually_gt_atTop 0
  have hxStar_mem : xStar ∈ P.primalBox :=
    P.isClosed_primalBox.mem_of_tendsto hx_lim
      (hφ_pos.mono fun k hk ↦ (lpErgodic_mem_box hBox τ σ z₀ hk).1)
  have hyStar_mem : yStar ∈ P.dualBox :=
    P.isClosed_dualBox.mem_of_tendsto hy_lim
      (hφ_pos.mono fun k hk ↦ (lpErgodic_mem_box hBox τ σ z₀ hk).2)
  have hpair : ∀ u ∈ P.primalBox, ∀ v ∈ P.dualBox,
      lpLagrangian P xStar v - lpLagrangian P u yStar ≤ 0 := by
    intro u hu v hv
    set E := PrimalDualSplitting.lyapunovEnergy (lpCouplingOp P) τ σ z₀.1 z₀.2 u v
    have hinv : Tendsto (fun k ↦ ((φ k : ℝ)⁻¹ * E)) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hφ)).mul_const E
      rw [zero_mul] at h0
      exact h0.congr fun _ ↦ rfl
    have hcont_x : Tendsto (fun k ↦ lpLagrangian P (lpErgodicPrimal P τ σ z₀ (φ k)) v)
        atTop (𝓝 (lpLagrangian P xStar v)) := by
      have hc : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ lpLagrangian P w v) := by
        simp only [lpLagrangian_eq_add_inner_sub_adjoint]
        exact continuous_const.add (continuous_const.inner continuous_id)
      exact (hc.tendsto xStar).comp hx_lim
    have hcont_y : Tendsto (fun k ↦ lpLagrangian P u (lpErgodicDual P τ σ z₀ (φ k)))
        atTop (𝓝 (lpLagrangian P u yStar)) := by
      have hc : Continuous (fun w : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) ↦ lpLagrangian P u w) := by
        simp only [lpLagrangian_def]
        exact continuous_const.sub (continuous_id.inner continuous_const)
      exact (hc.tendsto yStar).comp hy_lim
    exact le_of_tendsto_of_tendsto (hcont_x.sub hcont_y) hinv
      (hφ_pos.mono fun k hk ↦ ergodic_lpLagrangian_diff_le hBox hτ hσ hstep z₀ hk hu hv)
  refine ⟨hxStar_mem, hyStar_mem, fun x hx y hy ↦ ?_⟩
  exact ⟨sub_nonpos.mp (hpair xStar hxStar_mem y hy), sub_nonpos.mp (hpair x hx yStar hyStar_mem)⟩

/-- **Boundedness of `lpPdhgSeq`** at `θ = 1` under `τ * σ * ‖K'‖² < 1`. -/
theorem isBounded_range_lpPdhgSeq {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM P.stackedMatrix‖ ^ 2 < 1)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    {xHat : EuclideanSpace ℝ (Fin n)} {yHat : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hsad : IsLagrangianSaddlePoint P xHat yHat) :
    IsBounded (Set.range (lpPdhgSeq P τ σ 1 z₀)) := by
  have hstep' : (τ : ℝ) * (σ : ℝ) * ‖lpCouplingOp P‖ ^ 2 < 1 := by rwa [norm_lpCouplingOp]
  have hsad' : PrimalDualSplitting.IsSaddlePoint (lpCouplingOp P) (lpF P) (lpG P) xHat yHat :=
    isSaddlePoint_lp_iff_isLagrangianSaddlePoint.mpr hsad
  have hbdd := PrimalDualSplitting.isBounded_range_chambollePockSeq (lpCouplingOp P)
    (isProperPotential_lpF P) (convex_epigraph_lpF P) (lowerSemicontinuous_lpF P)
    (isProperPotential_lpG hBox) (convex_epigraph_lpG P) (lowerSemicontinuous_lpG P)
    hτ hσ hstep' z₀ hsad'
  have hrange : Set.range (lpPdhgSeq P τ σ 1 z₀) =
      Set.range (PrimalDualSplitting.chambollePockSeq (lpCouplingOp P) (lpF P) (lpG P) τ σ 1 z₀) :=
    by ext p; simp only [Set.mem_range, chambollePockSeq_lp_eq_lpPdhgSeq hBox hτ hσ 1 z₀]
  rwa [hrange]

/-- **Asymptotic regularity of `lpPdhgSeq`** at `θ = 1`:
`x^{k+1} - x^k → 0` and `y^{k+1} - y^k → 0` as `k → ∞`. -/
theorem tendsto_sub_lpPdhgSeq_zero {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM P.stackedMatrix‖ ^ 2 < 1)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    {xHat : EuclideanSpace ℝ (Fin n)} {yHat : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hsad : IsLagrangianSaddlePoint P xHat yHat) :
    Tendsto (fun k ↦ (lpPdhgSeq P τ σ 1 z₀ (k + 1)).1 - (lpPdhgSeq P τ σ 1 z₀ k).1)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (lpPdhgSeq P τ σ 1 z₀ (k + 1)).2 - (lpPdhgSeq P τ σ 1 z₀ k).2)
        atTop (𝓝 0) := by
  have hstep' : (τ : ℝ) * (σ : ℝ) * ‖lpCouplingOp P‖ ^ 2 < 1 := by rwa [norm_lpCouplingOp]
  have hsad' : PrimalDualSplitting.IsSaddlePoint (lpCouplingOp P) (lpF P) (lpG P) xHat yHat :=
    isSaddlePoint_lp_iff_isLagrangianSaddlePoint.mpr hsad
  obtain ⟨hx_norm, hy_norm⟩ :=
    PrimalDualSplitting.tendsto_norm_sub_chambollePockSeq_zero (lpCouplingOp P)
      (isProperPotential_lpF P) (convex_epigraph_lpF P) (lowerSemicontinuous_lpF P)
      (isProperPotential_lpG hBox) (convex_epigraph_lpG P) (lowerSemicontinuous_lpG P)
      hτ hσ hstep' z₀ hsad'
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (hx_norm.congr fun k ↦ ?_),
    tendsto_zero_iff_norm_tendsto_zero.mpr (hy_norm.congr fun k ↦ ?_)⟩
  · rw [chambollePockSeq_lp_eq_lpPdhgSeq hBox hτ hσ 1 z₀ (k + 1),
      chambollePockSeq_lp_eq_lpPdhgSeq hBox hτ hσ 1 z₀ k]
  · rw [chambollePockSeq_lp_eq_lpPdhgSeq hBox hτ hσ 1 z₀ (k + 1),
      chambollePockSeq_lp_eq_lpPdhgSeq hBox hτ hσ 1 z₀ k]

/-- **Global Iterate Convergence of LP PDHG at $\theta = 1$**: if `(P.l, P.u)` is a valid
extended box, `0 < τ, σ` satisfy `τ * σ * ‖K'‖² < 1`, and at least one saddle point of
`lpLagrangian P` exists, then for every initial iterate `z₀`, the sequence
`lpPdhgSeq P τ σ 1 z₀` converges to a saddle point `(xStar, yStar)` of `lpLagrangian P`. -/
theorem exists_isLagrangianSaddlePoint_tendsto_lpPdhgSeq {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM P.stackedMatrix‖ ^ 2 < 1)
    (hex : ∃ xHat yHat, IsLagrangianSaddlePoint P xHat yHat)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    ∃ xStar yStar, IsLagrangianSaddlePoint P xStar yStar ∧
      Tendsto (lpPdhgSeq P τ σ 1 z₀) atTop (𝓝 (xStar, yStar)) := by
  obtain ⟨xHat, yHat, hsad⟩ := hex
  have hstep' : (τ : ℝ) * (σ : ℝ) * ‖lpCouplingOp P‖ ^ 2 < 1 := by rwa [norm_lpCouplingOp]
  have hex' : ∃ x' y', PrimalDualSplitting.IsSaddlePoint (lpCouplingOp P) (lpF P) (lpG P) x' y' :=
    ⟨xHat, yHat, isSaddlePoint_lp_iff_isLagrangianSaddlePoint.mpr hsad⟩
  obtain ⟨xStar, yStar, hsad_star, htend⟩ :=
    PrimalDualSplitting.exists_isSaddlePoint_tendsto_chambollePockSeq (lpCouplingOp P)
      (isProperPotential_lpF P) (convex_epigraph_lpF P) (lowerSemicontinuous_lpF P)
      (isProperPotential_lpG hBox) (convex_epigraph_lpG P) (lowerSemicontinuous_lpG P)
      hτ hσ hstep' hex' z₀
  refine ⟨xStar, yStar, isSaddlePoint_lp_iff_isLagrangianSaddlePoint.mp hsad_star, ?_⟩
  exact htend.congr fun k ↦ chambollePockSeq_lp_eq_lpPdhgSeq hBox hτ hσ 1 z₀ k

/-- **Global Iterate Convergence to Primal-Dual Optimal Solutions**: under the hypotheses of
`exists_isLagrangianSaddlePoint_tendsto_lpPdhgSeq`, `lpPdhgSeq P τ σ 1 z₀` converges to a jointly
primal-dual optimal pair `(xStar, yStar)` with reduced-cost multiplier `c - K'ᵀ yStar`. -/
theorem exists_isPrimalDualOptimal_tendsto_lpPdhgSeq {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM P.stackedMatrix‖ ^ 2 < 1)
    (hex : ∃ xHat yHat, IsLagrangianSaddlePoint P xHat yHat)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    ∃ xStar yStar,
      IsPrimalDualOptimal P xStar yStar
        (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint yStar) ∧
      Tendsto (lpPdhgSeq P τ σ 1 z₀) atTop (𝓝 (xStar, yStar)) := by
  obtain ⟨xStar, yStar, hsad, htend⟩ :=
    exists_isLagrangianSaddlePoint_tendsto_lpPdhgSeq hBox hτ hσ hstep hex z₀
  exact ⟨xStar, yStar, isPrimalDualOptimal_iff_isLagrangianSaddlePoint.mpr hsad, htend⟩

end ErgodicAndConvergence

/-! ### Counterexamples to Unguarded Appendix D Claims and Intended-Domain Convergence Witness -/

section CounterexamplesAndWitnesses

private lemma fin2MixedLP_G : fin2MixedLP.G = Matrix.of ![![1, 2]] := rfl
private lemma fin2MixedLP_A : fin2MixedLP.A = Matrix.of ![![1, -1]] := rfl
private lemma fin2MixedLP_c : fin2MixedLP.c = !₂[4, -1] := rfl
private lemma fin2MixedLP_h : fin2MixedLP.h = !₂[3] := rfl
private lemma fin2MixedLP_b : fin2MixedLP.b = !₂[0] := rfl

/-- **Boundary Counterexample for `partialPrimalDualGap`**: on `fin2MixedLP`, the
full-dimensional compact boxes `B₁ = [1, 4] × [0, 4] ⊆ primalBox` and
`B₂ = [1/2, 2] × [1, 2] ⊆ dualBox` contain the unique saddle point `((1, 1), (1/2, 2))` on their
relative boundary, and `((1, 2), (1/2, 2)) ∈ B₁ × B₂` satisfies
`partialPrimalDualGap fin2MixedLP B₁ B₂ x y = 0` while failing
`IsLagrangianSaddlePoint fin2MixedLP x y`. -/
theorem fin2MixedLP_partialPrimalDualGap_zero_not_saddle_counterexample :
    let B₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {u | u 0 ∈ Set.Icc (1 : ℝ) 4 ∧ u 1 ∈ Set.Icc (0 : ℝ) 4}
    let B₂ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
      {v | v (.inl 0) ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ v (.inr 0) ∈ Set.Icc (1 : ℝ) 2}
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let yStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      sumCombine (!₂[(1 : ℝ) / 2] : EuclideanSpace ℝ (Fin 1)) (!₂[2] : EuclideanSpace ℝ (Fin 1))
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    B₁ ⊆ fin2MixedLP.primalBox ∧ B₂ ⊆ fin2MixedLP.dualBox ∧
      IsBounded B₁ ∧ IsBounded B₂ ∧
      IsLagrangianSaddlePoint fin2MixedLP xStar yStar ∧ xStar ∈ B₁ ∧ yStar ∈ B₂ ∧
      x ∈ B₁ ∧ partialPrimalDualGap fin2MixedLP B₁ B₂ x yStar = 0 ∧
      ¬ IsLagrangianSaddlePoint fin2MixedLP x yStar := by
  intro B₁ B₂ xStar yStar x
  have hB₁_sub : B₁ ⊆ fin2MixedLP.primalBox := by
    intro u hu
    rw [fin2MixedLP.mem_primalBox_iff]
    intro i; fin_cases i
    · change ((1 : ℝ) : EReal) ≤ (u 0 : EReal) ∧ (u 0 : EReal) ≤ ⊤
      exact ⟨EReal.coe_le_coe_iff.mpr hu.1.1, le_top⟩
    · change ⊥ ≤ (u 1 : EReal) ∧ (u 1 : EReal) ≤ ((4 : ℝ) : EReal)
      exact ⟨bot_le, EReal.coe_le_coe_iff.mpr hu.2.2⟩
  have hB₂_sub : B₂ ⊆ fin2MixedLP.dualBox := by
    intro v hv
    rw [fin2MixedLP.mem_dualBox_iff]
    intro i; fin_cases i
    change 0 ≤ v (.inl 0)
    linarith [hv.1.1]
  have hB₁_bdd : IsBounded B₁ := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 8)).subset ?_
    intro u hu
    rw [mem_closedBall_zero_iff]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2]
  have hB₂_bdd : IsBounded B₂ := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
      (r := 4)).subset ?_
    intro v hv
    rw [mem_closedBall_zero_iff]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    nlinarith [hv.1.1, hv.1.2, hv.2.1, hv.2.2]
  have hsad_star : IsLagrangianSaddlePoint fin2MixedLP xStar yStar :=
    (fin2MixedLP_plusSignStep_not_fixed).1
  have hxStar_mem : xStar ∈ B₁ := by dsimp only [B₁]; exact ⟨by simp [xStar], by simp [xStar]⟩
  have hyStar_mem : yStar ∈ B₂ := by
    dsimp only [B₂]; exact ⟨by simp [yStar]; norm_num, by simp [yStar]⟩
  have hx_mem : x ∈ B₁ := by dsimp only [B₁]; exact ⟨by simp [x], by simp [x]; norm_num⟩
  have hL_xy' : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      lpLagrangian fin2MixedLP x v = 2 - 2 * v (.inl 0) + v (.inr 0) := by
    intro v
    rw [lpLagrangian_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, PiLp.sub_apply]
    have hc : x 0 * fin2MixedLP.c 0 + x 1 * fin2MixedLP.c 1 = 2 := by
      simp [fin2MixedLP_c, x]; norm_num
    have hk0 : (matrixToEuclideanCLM fin2MixedLP.stackedMatrix x) (.inl 0) -
        fin2MixedLP.rhs (.inl 0) = 2 := by
      rw [← sumLeft_apply, fin2MixedLP.sumLeft_matrixToEuclideanCLM_stackedMatrix,
        matrixToEuclideanCLM_apply, Fin.sum_univ_two]
      simp [fin2MixedLP_G, fin2MixedLP_h, x]; norm_num
    have hk1 : (matrixToEuclideanCLM fin2MixedLP.stackedMatrix x) (.inr 0) -
        fin2MixedLP.rhs (.inr 0) = -1 := by
      rw [← sumRight_apply, fin2MixedLP.sumRight_matrixToEuclideanCLM_stackedMatrix,
        matrixToEuclideanCLM_apply, Fin.sum_univ_two]
      simp [fin2MixedLP_A, fin2MixedLP_b, x]; norm_num
    rw [hc, hk0, hk1]; ring
  have hL_u_yStar : ∀ u : EuclideanSpace ℝ (Fin 2),
      lpLagrangian fin2MixedLP u yStar = (3 / 2 : ℝ) * u 0 + 3 / 2 := by
    intro u
    rw [lpLagrangian_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, PiLp.sub_apply]
    have hk0 : (matrixToEuclideanCLM fin2MixedLP.stackedMatrix u) (.inl 0) -
        fin2MixedLP.rhs (.inl 0) = u 0 + 2 * u 1 - 3 := by
      rw [← sumLeft_apply, fin2MixedLP.sumLeft_matrixToEuclideanCLM_stackedMatrix,
        matrixToEuclideanCLM_apply, Fin.sum_univ_two]
      simp [fin2MixedLP_G, fin2MixedLP_h]
    have hk1 : (matrixToEuclideanCLM fin2MixedLP.stackedMatrix u) (.inr 0) -
        fin2MixedLP.rhs (.inr 0) = u 0 - u 1 := by
      rw [← sumRight_apply, fin2MixedLP.sumRight_matrixToEuclideanCLM_stackedMatrix,
        matrixToEuclideanCLM_apply, Fin.sum_univ_two]
      simp [fin2MixedLP_A, fin2MixedLP_b]; ring
    rw [hk0, hk1]
    have hy0 : yStar (.inl 0) = 1 / 2 := by simp [yStar]
    have hy1 : yStar (.inr 0) = 2 := by simp [yStar]
    have hc0 : fin2MixedLP.c 0 = 4 := rfl
    have hc1 : fin2MixedLP.c 1 = -1 := rfl
    rw [hy0, hy1, hc0, hc1]; ring
  have hsup : sSup ((fun y' ↦ lpLagrangian fin2MixedLP x y') '' B₂) = 3 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, Set.mem_image_of_mem _ hyStar_mem⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [hL_xy']; linarith [hv.1.1, hv.2.2]
    · have hval : lpLagrangian fin2MixedLP x yStar = 3 := by
        rw [hL_xy']; simp [yStar]; norm_num
      exact hval ▸ le_csSup (bddAbove_image_lpLagrangian_snd fin2MixedLP hB₂_bdd x)
        (Set.mem_image_of_mem _ hyStar_mem)
  have hinf : sInf ((fun x' ↦ lpLagrangian fin2MixedLP x' yStar) '' B₁) = 3 := by
    refine le_antisymm ?_ ?_
    · have hval : lpLagrangian fin2MixedLP xStar yStar = 3 := by
        rw [hL_u_yStar, show xStar 0 = 1 from rfl]; norm_num
      exact hval ▸ csInf_le (bddBelow_image_lpLagrangian_fst fin2MixedLP hB₁_bdd yStar)
        (Set.mem_image_of_mem _ hxStar_mem)
    · refine le_csInf ⟨_, Set.mem_image_of_mem _ hxStar_mem⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      rw [hL_u_yStar]; linarith [hu.1.1]
  have hgap0 : partialPrimalDualGap fin2MixedLP B₁ B₂ x yStar = 0 := by
    rw [partialPrimalDualGap_def, hsup, hinf, sub_self]
  have hnot_sad : ¬ IsLagrangianSaddlePoint fin2MixedLP x yStar := by
    intro hsad
    have hopt := isPrimalDualOptimal_iff_isLagrangianSaddlePoint.mpr hsad
    have hAx := congrArg (fun v ↦ v 0) hopt.1.1.2.1
    rw [matrixToEuclideanCLM_apply, Fin.sum_univ_two] at hAx
    simp [fin2MixedLP_A, fin2MixedLP_b, x] at hAx
    norm_num at hAx
  exact ⟨hB₁_sub, hB₂_sub, hB₁_bdd, hB₂_bdd, hsad_star, hxStar_mem, hyStar_mem, hx_mem,
    hgap0, hnot_sad⟩

/-- **Initial-Index Counterexample for the Shifted Dual Inequality at `k = 0`**: on `fin2MixedLP`
with `τ = σ = 1/4` (`τ σ ‖K'‖² < 1`), starting from `z₀ = ((1, 4), (0, 0)) ∈ primalBox × dualBox`
and testing at `(x, y) = ((1, 4), (0, 1)) ∈ primalBox × dualBox`, at `N = 1` the unshifted
initial-index bound `L(x^1, y) - L(x, y^0) ≤ ‖y - y^0‖²/(2σ) + ‖x - x^0‖²/(2τ)` and its
damped refinement both fail strictly. -/
theorem fin2MixedLP_appendixD_eq_boundedness_zero_counterexample :
    let τ : ℝ≥0 := (1 : ℝ≥0) / 4
    let σ : ℝ≥0 := (1 : ℝ≥0) / 4
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 4]
    let y₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      sumCombine (!₂[0] : EuclideanSpace ℝ (Fin 1)) (!₂[1] : EuclideanSpace ℝ (Fin 1))
    let z := lpPdhgSeq fin2MixedLP τ σ 1 (x₀, y₀)
    let K' := matrixToEuclideanCLM fin2MixedLP.stackedMatrix
    x₀ ∈ fin2MixedLP.primalBox ∧ y₀ ∈ fin2MixedLP.dualBox ∧ y ∈ fin2MixedLP.dualBox ∧
      (τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2 < 1 ∧
      ‖y - (z 0).2‖ ^ 2 / (2 * (σ : ℝ)) + ‖x₀ - (z 0).1‖ ^ 2 / (2 * (τ : ℝ)) <
        lpLagrangian fin2MixedLP (z 1).1 y - lpLagrangian fin2MixedLP x₀ (z 0).2 ∧
      ‖y - (z 0).2‖ ^ 2 / (2 * (σ : ℝ)) + ‖x₀ - (z 0).1‖ ^ 2 / (2 * (τ : ℝ)) <
        (lpLagrangian fin2MixedLP (z 1).1 y - lpLagrangian fin2MixedLP x₀ (z 0).2) +
          (1 - ‖K'‖ * Real.sqrt ((σ : ℝ) * (τ : ℝ))) * (‖(z 0).2 - (z 0).2‖ ^ 2 / (2 * (σ : ℝ))) +
          (1 - (τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2) * (‖y - (z 0).2‖ ^ 2 / (2 * (σ : ℝ))) +
          ‖x₀ - (z 1).1‖ ^ 2 / (2 * (τ : ℝ)) := by
  intro τ σ x₀ y₀ y z K'
  have hx₀_box : x₀ ∈ fin2MixedLP.primalBox := by
    rw [fin2MixedLP.mem_primalBox_iff]; intro i; fin_cases i
    · exact ⟨le_rfl, le_top⟩
    · exact ⟨bot_le, le_rfl⟩
  have hy₀_box : y₀ ∈ fin2MixedLP.dualBox := by
    rw [fin2MixedLP.mem_dualBox_iff]; intro i; fin_cases i; simp [y₀]
  have hy_box : y ∈ fin2MixedLP.dualBox := by
    rw [fin2MixedLP.mem_dualBox_iff]; intro i; fin_cases i; simp [y]
  have hstep : (τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2 < 1 := by
    have hcoe : (τ : ℝ) * (σ : ℝ) = 1 / 16 := by simp [τ, σ]; norm_num
    rw [hcoe]; linarith [fin2MixedLP_opNorm_sq_le_six]
  have hz1_fst : (z 1).1 = x₀ := by
    change (lpPdhgStep fin2MixedLP τ σ 1 (x₀, y₀)).1 = x₀
    rw [lpPdhgStep_fst, show y₀ = 0 from rfl, map_zero, sub_zero]
    ext i; fin_cases i
    · rw [BoxProjection.extendedEuclideanBoxProj_apply]
      change BoxProjection.extendedScalarBoxProj ((1 : ℝ) : EReal) ⊤ (1 - (1 / 4 : ℝ) * 4) = 1
      rw [BoxProjection.extendedScalarBoxProj_coe_top]; norm_num
    · rw [BoxProjection.extendedEuclideanBoxProj_apply]
      change BoxProjection.extendedScalarBoxProj ⊥ ((4 : ℝ) : EReal) (4 - (1 / 4 : ℝ) * (-1)) = 4
      rw [BoxProjection.extendedScalarBoxProj_bot_coe]; norm_num
  have hlag_diff : lpLagrangian fin2MixedLP (z 1).1 y - lpLagrangian fin2MixedLP x₀ (z 0).2 = 3 :=
    by
    rw [hz1_fst, show (z 0).2 = 0 from rfl, lpLagrangian_def, lpLagrangian_def, inner_zero_left,
      sub_zero]
    have hinn : ⟪y, K' x₀ - fin2MixedLP.rhs⟫_ℝ = -3 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, PiLp.sub_apply]
      have hk1 : (K' x₀) (.inr 0) - fin2MixedLP.rhs (.inr 0) = -3 := by
        rw [← sumRight_apply, fin2MixedLP.sumRight_matrixToEuclideanCLM_stackedMatrix,
          matrixToEuclideanCLM_apply, Fin.sum_univ_two]
        simp [fin2MixedLP_A, fin2MixedLP_b, x₀]; norm_num
      have hy0 : y (.inl 0) = 0 := by simp [y]
      have hy1 : y (.inr 0) = 1 := by simp [y]
      rw [hy0, hy1, hk1]; ring
    rw [hinn]; ring
  have hrhs : ‖y - (z 0).2‖ ^ 2 / (2 * (σ : ℝ)) + ‖x₀ - (z 0).1‖ ^ 2 / (2 * (τ : ℝ)) = 2 := by
    have hny : ‖y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      simp [y]
    change ‖y - 0‖ ^ 2 / (2 * (1 / 4 : ℝ)) + ‖x₀ - x₀‖ ^ 2 / (2 * (1 / 4 : ℝ)) = 2
    rw [sub_zero, sub_self, norm_zero, hny]; norm_num
  have hpos_extra : 0 ≤ (1 - (τ : ℝ) * (σ : ℝ) * ‖K'‖ ^ 2) *
      (‖y - (z 0).2‖ ^ 2 / (2 * (σ : ℝ))) :=
    mul_nonneg (sub_nonneg.mpr hstep.le) (by positivity)
  refine ⟨hx₀_box, hy₀_box, hy_box, hstep, by linarith, ?_⟩
  rw [hlag_diff, hrhs]
  have hz0_self : (1 - ‖K'‖ * Real.sqrt ((σ : ℝ) * (τ : ℝ))) *
      (‖(z 0).2 - (z 0).2‖ ^ 2 / (2 * (σ : ℝ))) = 0 := by
    rw [sub_self, norm_zero]; norm_num
  have hx0_self : ‖x₀ - (z 1).1‖ ^ 2 / (2 * (τ : ℝ)) = 0 := by
    rw [hz1_fst, sub_self, norm_zero]; norm_num
  rw [hz0_self, hx0_self]
  linarith

/-- **Intended-Domain Convergence Witness on `fin2MixedLP`**: with step sizes `τ = σ = 1/4` and
non-optimal, infeasible initial iterate `z₀ = ((0, 5), (-1, 1))`, all hypotheses of
`exists_isPrimalDualOptimal_tendsto_lpPdhgSeq` hold and `lpPdhgSeq fin2MixedLP τ σ 1 z₀`
converges to a primal-dual optimal point of `fin2MixedLP`. -/
theorem fin2MixedLP_tendsto_lpPdhgSeq_witness :
    let τ : ℝ≥0 := (1 : ℝ≥0) / 4
    let σ : ℝ≥0 := (1 : ℝ≥0) / 4
    let z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      (!₂[0, 5], sumCombine (!₂[-1] : EuclideanSpace ℝ (Fin 1)) (!₂[1] : EuclideanSpace ℝ (Fin 1)))
    z₀.1 ∉ fin2MixedLP.primalBox ∧ z₀.2 ∉ fin2MixedLP.dualBox ∧
      ∃ xStar yStar,
        IsPrimalDualOptimal fin2MixedLP xStar yStar
          (fin2MixedLP.c - (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint yStar) ∧
        Tendsto (lpPdhgSeq fin2MixedLP τ σ 1 z₀) atTop (𝓝 (xStar, yStar)) := by
  intro τ σ z₀
  have hz0_not_x : z₀.1 ∉ fin2MixedLP.primalBox := fun h ↦ by
    have h0 : ((1 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := (fin2MixedLP.mem_primalBox_iff.mp h 0).1
    rw [EReal.coe_le_coe_iff] at h0; norm_num at h0
  have hz0_not_y : z₀.2 ∉ fin2MixedLP.dualBox := fun h ↦ by
    have h0 := fin2MixedLP.mem_dualBox_iff.mp h 0
    simp [z₀] at h0; norm_num at h0
  have hτ : (0 : ℝ≥0) < τ := by dsimp [τ]; norm_num
  have hσ : (0 : ℝ≥0) < σ := by dsimp [σ]; norm_num
  have hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM fin2MixedLP.stackedMatrix‖ ^ 2 < 1 := by
    have hcoe : (τ : ℝ) * (σ : ℝ) = 1 / 16 := by simp [τ, σ]; norm_num
    rw [hcoe]; linarith [fin2MixedLP_opNorm_sq_le_six]
  have hex : ∃ xHat yHat, IsLagrangianSaddlePoint fin2MixedLP xHat yHat :=
    ⟨!₂[1, 1], sumCombine (!₂[(1 : ℝ) / 2]) (!₂[2]), (fin2MixedLP_plusSignStep_not_fixed).1⟩
  exact ⟨hz0_not_x, hz0_not_y,
    exists_isPrimalDualOptimal_tendsto_lpPdhgSeq isExtendedBox_fin2MixedLP hτ hσ hstep hex z₀⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2508_16806

end
