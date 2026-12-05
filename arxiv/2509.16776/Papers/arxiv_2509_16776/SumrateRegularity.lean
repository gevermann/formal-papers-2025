module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysis Kalogerias, "Data-Driven Two-Stage IRS-Aided Sumrate Maximization with Inexact
   Precoding", arXiv:2509.16776 (v1), https://arxiv.org/abs/2509.16776v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2509_16776.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Regularity, Second-Stage Attainment, and Łojasiewicz Oracle Bounds

Compactness and convexity of the power-constrained precoder set $\mathcal{W}$, nonnegativity and
$C^\infty$ smoothness of the per-receiver $\mathrm{SINR}_k$ and weighted sumrate utility
$F(\mathbf{W}, \mathbf{H})$, attainment of the second-stage maximization problem, distance
bounds for inexact precoding oracles under the Łojasiewicz inequality, and uniform gradient and
Lipschitz constants for $F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta}, \omega))$ and
$f(\boldsymbol{\theta})$ for `arXiv:2509.16776v1`.

## Main declarations

- `isCompact_feasiblePrecoders`, `convex_feasiblePrecoders`, `nonempty_feasiblePrecoders`:
  compactness, convexity, and nonemptiness of
  $\mathcal{W} = \{\mathbf{W} : \|\mathbf{W}\|_F^2 \le P\}$.
- `sinr_nonneg`, `weightedSumrate_nonneg`: nonnegativity of $\mathrm{SINR}_k$ and
  $F(\mathbf{W}, \mathbf{H})$.
- `contDiff_sinr`, `contDiff_weightedSumrate`, `continuous_weightedSumrate`: joint $C^\infty$
  smoothness and continuity of $\mathrm{SINR}_k$ and $F(\mathbf{W}, \mathbf{H})$.
- `exists_isMaxOn_weightedSumrate`, `nonempty_secondStageArgmax`, `isCompact_secondStageArgmax`,
  `secondStageVal_eq_of_isMaxOn`, `le_secondStageVal`: existence and properties of second-stage
  maximizers and optimal value.
- `exists_argmax_dist_le_of_isInexactOracle`, `oracle_error_bound_of_lojasiewiczOn`,
  `oracle_error_bound_of_lojasiewicz`: distance to
  $\arg\max_{\mathbf{W} \in \mathcal{W}} F(\mathbf{W}, \mathbf{H})$ for inexact oracles and
  Łojasiewicz error bound translation.
- `exists_weightedSumrate_channel_grad_bounds`, `exists_weightedSumrate_precoder_channel_lip`,
  `continuous_secondStageVal`, `exists_composed_weightedSumrate_smooth_bounds`:
  uniform channel-gradient Lipschitz bounds, mixed precoder-channel Lipschitz constant $L_{WH}$,
  continuity of the second-stage value function, and composed smoothness constants $(M_F, L_0,
  L_1)$.

## Source correspondence

- `izosga_icassp.tex` (`sec:prob_formulation`, `eq:2`, `eqn: second-stage problem`): compactness
  of $\mathcal{W}$, $C^\infty$ smoothness of $F(\mathbf{W}, \mathbf{H})$, and second-stage
  attainment.
- `izosga_icassp.tex` (`definition: oracle assumption`, `eqn: solution distance error`):
  `exists_argmax_dist_le_of_isInexactOracle`.
- `izosga_icassp.tex` (`sec: compatibility of assumptions`, `eqn: Lojasiewicz`,
  `eqn: natural error criterion`, `eqn: final oracle error bound`):
  `oracle_error_bound_of_lojasiewiczOn` and `oracle_error_bound_of_lojasiewicz`.
- `izosga_icassp.tex` (`assumption: two-stage problem`): uniform gradient and Lipschitz constants
  in `exists_weightedSumrate_channel_grad_bounds`, `exists_weightedSumrate_precoder_channel_lip`,
  and `exists_composed_weightedSumrate_smooth_bounds`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_16776

/-! ### Geometry of the Feasible Precoder Set -/

private lemma feasiblePrecoders_eq_closedBall {M K : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    feasiblePrecoders M K P = Metric.closedBall (0 : PrecoderSpace M K) (Real.sqrt P) := by
  ext W
  simp only [mem_feasiblePrecoders_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hW
    exact Real.le_sqrt_of_sq_le hW
  · intro hW
    calc
      ‖W‖ ^ 2 ≤ Real.sqrt P ^ 2 := by gcongr
      _ = P := Real.sq_sqrt hP

private lemma feasiblePrecoders_eq_empty {M K : ℕ} {P : ℝ} (hP : P < 0) :
    feasiblePrecoders M K P = ∅ := by
  ext W
  simp only [mem_feasiblePrecoders_iff, mem_empty_iff_false, iff_false, not_le]
  exact lt_of_lt_of_le hP (sq_nonneg _)

/-- The feasible precoder set $\mathcal{W} = \{\mathbf{W} \in \mathbb{C}^{K \times M} :
\|\mathbf{W}\|_F^2 \le P\}$ is compact. -/
theorem isCompact_feasiblePrecoders (M K : ℕ) (P : ℝ) : IsCompact (feasiblePrecoders M K P) := by
  by_cases hP : 0 ≤ P
  · rw [feasiblePrecoders_eq_closedBall hP]
    exact isCompact_closedBall (0 : PrecoderSpace M K) (Real.sqrt P)
  · rw [feasiblePrecoders_eq_empty (not_le.mp hP)]
    exact isCompact_empty

/-- The feasible precoder set $\mathcal{W} = \{\mathbf{W} \in \mathbb{C}^{K \times M} :
\|\mathbf{W}\|_F^2 \le P\}$ is convex over $\mathbb{R}$. -/
theorem convex_feasiblePrecoders (M K : ℕ) (P : ℝ) : Convex ℝ (feasiblePrecoders M K P) := by
  by_cases hP : 0 ≤ P
  · rw [feasiblePrecoders_eq_closedBall hP]
    exact convex_closedBall (0 : PrecoderSpace M K) (Real.sqrt P)
  · rw [feasiblePrecoders_eq_empty (not_le.mp hP)]
    exact convex_empty

/-- The feasible precoder set $\mathcal{W}$ is nonempty whenever the power budget satisfies
$P \ge 0$. -/
theorem nonempty_feasiblePrecoders {M K : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    (feasiblePrecoders M K P).Nonempty :=
  ⟨0, by simp [mem_feasiblePrecoders_iff, hP]⟩

/-! ### Nonnegativity and Smoothness of SINR and Weighted Sumrate -/

/-- The per-receiver signal-to-interference-plus-noise ratio
$\mathrm{SINR}_k(\mathbf{W}, \mathbf{H})$ is nonnegative whenever $\sigma_k^2 > 0$. -/
theorem sinr_nonneg {M K : ℕ} {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    (k : Fin K) (W H : PrecoderSpace M K) :
    0 ≤ sinr sigmaSq k W H := by
  rw [sinr_def]
  refine div_nonneg (sq_nonneg _) (le_of_lt ?_)
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσ k)

/-- The weighted sumrate utility $F(\mathbf{W}, \mathbf{H})$ is nonnegative whenever
$\alpha_k \ge 0$ and $\sigma_k^2 > 0$ for all $k$. -/
theorem weightedSumrate_nonneg {M K : ℕ} {alpha sigmaSq : Fin K → ℝ}
    (hα : ∀ k, 0 ≤ alpha k) (hσ : ∀ k, 0 < sigmaSq k)
    (W H : PrecoderSpace M K) :
    0 ≤ weightedSumrate alpha sigmaSq W H := by
  rw [weightedSumrate_def]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα k) ?_
  refine div_nonneg ?_ (Real.log_nonneg (by norm_num))
  exact Real.log_nonneg (le_add_of_nonneg_right (sinr_nonneg hσ k W H))

private noncomputable def receiverVecCLM {M K : ℕ} (k : Fin K) :
    PrecoderSpace M K →L[ℝ] EuclideanSpace ℂ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦ receiverVec V k
      map_add' := fun V₁ V₂ ↦ by ext m; simp
      map_smul' := fun r V ↦ by ext m; simp }

private lemma inner_receiverVec_eq_sum {M K : ℕ} (V₁ V₂ : PrecoderSpace M K) (k j : Fin K) :
    inner ℂ (receiverVec V₂ k) (receiverVec V₁ j) =
      ∑ m : Fin M, star (V₂ (k, m)) * V₁ (j, m) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [mul_comm]

private noncomputable def coordCLM {M K : ℕ} (idx : Fin K × Fin M) :
    PrecoderSpace M K →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦ V idx
      map_add' := fun V₁ V₂ ↦ by simp
      map_smul' := fun r V ↦ by simp }

private noncomputable def conjCoordCLM {M K : ℕ} (idx : Fin K × Fin M) :
    PrecoderSpace M K →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦ star (V idx)
      map_add' := fun V₁ V₂ ↦ by simp
      map_smul' := fun r V ↦ by simp [Complex.conj_ofReal] }

private lemma contDiff_receiverInnerNormSq (M : ℕ) {K : ℕ} (k j : Fin K) :
    ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)‖ ^ 2) := by
  have hinner : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)) := by
    have hsum : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
        ∑ m : Fin M, star (p.2 (k, m)) * p.1 (j, m)) := by
      refine ContDiff.sum fun m _ ↦ ?_
      have hL : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦ star (p.2 (k, m))) :=
        (conjCoordCLM (k, m)).contDiff.comp
          (ContinuousLinearMap.snd ℝ (PrecoderSpace M K) (PrecoderSpace M K)).contDiff
      have hR : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦ p.1 (j, m)) :=
        (coordCLM (j, m)).contDiff.comp
          (ContinuousLinearMap.fst ℝ (PrecoderSpace M K) (PrecoderSpace M K)).contDiff
      exact hL.mul hR
    simpa only [inner_receiverVec_eq_sum] using hsum
  have hre : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      (inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)).re ^ 2) :=
    (Complex.reCLM.contDiff.comp hinner).pow 2
  have him : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      (inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)).im ^ 2) :=
    (Complex.imCLM.contDiff.comp hinner).pow 2
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simpa only [hsq] using hre.add him

/-- Joint $C^\infty$ smoothness of $\mathrm{SINR}_k(\mathbf{W}, \mathbf{H})$ on
$\mathbb{C}^{K \times M} \times \mathbb{C}^{K \times M}$ when $\sigma_k^2 > 0$ for all $k$. -/
theorem contDiff_sinr (M : ℕ) {K : ℕ} {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    (k : Fin K) :
    ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦ sinr sigmaSq k p.1 p.2) := by
  have hnum : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 k)‖ ^ 2) :=
    contDiff_receiverInnerNormSq M k k
  have hden : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      (∑ j ∈ Finset.univ.erase k, ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)‖ ^ 2) +
        sigmaSq k) := by
    refine (ContDiff.sum fun j _ ↦ contDiff_receiverInnerNormSq M k j).add contDiff_const
  have hden_ne : ∀ p : PrecoderSpace M K × PrecoderSpace M K,
      (∑ j ∈ Finset.univ.erase k, ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)‖ ^ 2) +
        sigmaSq k ≠ 0 := fun p ↦
    ne_of_gt (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hσ k))
  have hquot : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 k)‖ ^ 2 *
        ((∑ j ∈ Finset.univ.erase k, ‖inner ℂ (receiverVec p.2 k) (receiverVec p.1 j)‖ ^ 2) +
          sigmaSq k)⁻¹) :=
    hnum.mul (hden.inv hden_ne)
  simpa only [sinr_def, div_eq_mul_inv] using hquot

/-- Joint $C^\infty$ smoothness of the weighted sumrate utility $F(\mathbf{W}, \mathbf{H})$ on
$\mathbb{C}^{K \times M} \times \mathbb{C}^{K \times M}$ when $\sigma_k^2 > 0$ for all $k$. -/
theorem contDiff_weightedSumrate (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) :
    ContDiff ℝ ⊤
      (fun p : PrecoderSpace M K × PrecoderSpace M K ↦ weightedSumrate alpha sigmaSq p.1 p.2) := by
  have hsum : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
      ∑ k : Fin K, alpha k * (Real.log (1 + sinr sigmaSq k p.1 p.2) / Real.log 2)) := by
    refine ContDiff.sum fun k _ ↦ ?_
    have h1 : ContDiff ℝ ⊤ (fun p : PrecoderSpace M K × PrecoderSpace M K ↦
        1 + sinr sigmaSq k p.1 p.2) :=
      contDiff_const.add (contDiff_sinr M hσ k)
    have h1_ne : ∀ p : PrecoderSpace M K × PrecoderSpace M K,
        1 + sinr sigmaSq k p.1 p.2 ≠ 0 := fun p ↦
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sinr_nonneg hσ k p.1 p.2))
    exact contDiff_const.mul ((h1.log h1_ne).div_const (Real.log 2))
  simpa only [weightedSumrate_def] using hsum

/-- Joint continuity of the weighted sumrate utility $F(\mathbf{W}, \mathbf{H})$ on
$\mathbb{C}^{K \times M} \times \mathbb{C}^{K \times M}$ when $\sigma_k^2 > 0$ for all $k$. -/
theorem continuous_weightedSumrate (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) :
    Continuous
      (fun p : PrecoderSpace M K × PrecoderSpace M K ↦ weightedSumrate alpha sigmaSq p.1 p.2) :=
  (contDiff_weightedSumrate M alpha hσ).continuous

attribute [local irreducible] weightedSumrate sinr receiverVec

private lemma contDiff_weightedSumrate_left (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) (H : PrecoderSpace M K) :
    ContDiff ℝ ⊤ (fun W ↦ weightedSumrate alpha sigmaSq W H) :=
  (contDiff_weightedSumrate M alpha hσ).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_weightedSumrate_right (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) (W : PrecoderSpace M K) :
    ContDiff ℝ ⊤ (fun z ↦ weightedSumrate alpha sigmaSq W z) :=
  (contDiff_weightedSumrate M alpha hσ).comp (contDiff_const.prodMk contDiff_id)

private lemma continuous_weightedSumrate_left (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) (H : PrecoderSpace M K) :
    Continuous (fun W ↦ weightedSumrate alpha sigmaSq W H) :=
  (contDiff_weightedSumrate_left M alpha hσ H).continuous

/-! ### Second-Stage Attainment and Optimal Value Properties -/

/-- For every channel realization $\mathbf{H}$ and power budget $P \ge 0$, there exists a feasible
precoder $\mathbf{W}^* \in \mathcal{W}$ maximizing $F(\cdot, \mathbf{H})$ over $\mathcal{W}$. -/
theorem exists_isMaxOn_weightedSumrate {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    (H : PrecoderSpace M K) :
    ∃ Wstar ∈ feasiblePrecoders M K P,
      IsMaxOn (fun W ↦ weightedSumrate alpha sigmaSq W H) (feasiblePrecoders M K P) Wstar :=
  (isCompact_feasiblePrecoders M K P).exists_isMaxOn
    (nonempty_feasiblePrecoders hP)
    (continuous_weightedSumrate_left M alpha hσ H).continuousOn

/-- The second-stage optimal precoder set $\arg\max_{\mathbf{W} \in \mathcal{W}}
F(\mathbf{W}, \mathbf{H})$ is nonempty whenever $P \ge 0$ and $\sigma_k^2 > 0$. -/
theorem nonempty_secondStageArgmax {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    (H : PrecoderSpace M K) :
    (secondStageArgmax alpha sigmaSq P H).Nonempty := by
  rcases exists_isMaxOn_weightedSumrate alpha hσ hP H with ⟨Wstar, hW, hmax⟩
  exact ⟨Wstar, mem_secondStageArgmax_iff.mpr ⟨hW, hmax⟩⟩

/-- The second-stage optimal precoder set $\arg\max_{\mathbf{W} \in \mathcal{W}}
F(\mathbf{W}, \mathbf{H})$ is compact. -/
theorem isCompact_secondStageArgmax {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) (P : ℝ)
    (H : PrecoderSpace M K) :
    IsCompact (secondStageArgmax alpha sigmaSq P H) := by
  have hcont := continuous_weightedSumrate_left M alpha hσ H
  have heq : secondStageArgmax alpha sigmaSq P H =
      feasiblePrecoders M K P ∩
        ⋂ W' ∈ feasiblePrecoders M K P,
          {W | weightedSumrate alpha sigmaSq W' H ≤ weightedSumrate alpha sigmaSq W H} := by
    ext W
    simp [mem_secondStageArgmax_iff, IsMaxOn, IsMaxFilter]
  rw [heq]
  refine (isCompact_feasiblePrecoders M K P).inter_right ?_
  refine isClosed_biInter fun W' _ ↦ ?_
  exact isClosed_le continuous_const hcont

/-- Whenever $\mathbf{W}^* \in \mathcal{W}$ maximizes $F(\cdot, \mathbf{H})$ on $\mathcal{W}$, the
second-stage optimal value equals $F(\mathbf{W}^*, \mathbf{H})$. -/
theorem secondStageVal_eq_of_isMaxOn {M K : ℕ} {alpha sigmaSq : Fin K → ℝ} {P : ℝ}
    {H Wstar : PrecoderSpace M K} (hW : Wstar ∈ feasiblePrecoders M K P)
    (hmax : IsMaxOn (fun W ↦ weightedSumrate alpha sigmaSq W H) (feasiblePrecoders M K P) Wstar) :
    secondStageVal alpha sigmaSq P H = weightedSumrate alpha sigmaSq Wstar H := by
  rw [secondStageVal_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨weightedSumrate alpha sigmaSq Wstar H, ⟨Wstar, hW, rfl⟩⟩ ?_
    rintro _ ⟨W, hWs, rfl⟩
    exact hmax hWs
  · refine le_csSup ⟨weightedSumrate alpha sigmaSq Wstar H, ?_⟩ ⟨Wstar, hW, rfl⟩
    rintro _ ⟨W, hWs, rfl⟩
    exact hmax hWs

/-- Every feasible precoder $\mathbf{W} \in \mathcal{W}$ has weighted sumrate bounded above by
the second-stage optimal value $\max_{\mathbf{W}' \in \mathcal{W}} F(\mathbf{W}', \mathbf{H})$. -/
theorem le_secondStageVal {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) (P : ℝ)
    {H W : PrecoderSpace M K} (hW : W ∈ feasiblePrecoders M K P) :
    weightedSumrate alpha sigmaSq W H ≤ secondStageVal alpha sigmaSq P H := by
  rw [secondStageVal_def]
  exact le_csSup
    ((isCompact_feasiblePrecoders M K P).bddAbove_image
      (continuous_weightedSumrate_left M alpha hσ H).continuousOn)
    ⟨W, hW, rfl⟩

/-! ### Inexact Precoding Oracle Distance and Łojasiewicz Error Bound -/

/-- Any inexact precoding oracle output $\widetilde{\mathbf{W}}(\boldsymbol{\theta}, \omega)$
admits an exact maximizer $\mathbf{W}^* \in \arg\max_{\mathbf{W} \in \mathcal{W}}
F(\mathbf{W}, \mathbf{H}(\boldsymbol{\theta}, \omega))$ within distance
$\varepsilon(\boldsymbol{\theta}, \omega)$ almost surely. -/
theorem exists_argmax_dist_le_of_isInexactOracle {M K S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {volume : Measure Ω} {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    {Wtilde : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {eps : EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    (horacle : IsInexactOracle volume alpha sigmaSq P H Theta Wtilde eps) :
    ∀ theta ∈ Theta, ∀ᵐ omega ∂volume,
      ∃ Wstar ∈ secondStageArgmax alpha sigmaSq P (H theta omega),
        ‖Wtilde theta omega - Wstar‖ ≤ eps theta omega := by
  intro theta htheta
  filter_upwards [horacle.2 theta htheta] with omega ⟨_, _, hdist⟩
  rcases (isCompact_secondStageArgmax alpha hσ P (H theta omega)).exists_infDist_eq_dist
    (nonempty_secondStageArgmax alpha hσ hP (H theta omega)) (Wtilde theta omega) with
    ⟨Wstar, hWstar, heq⟩
  refine ⟨Wstar, hWstar, ?_⟩
  rw [← dist_eq_norm, ← heq]
  exact hdist

/-- Under the on-`Theta` Łojasiewicz inequality (`HasLojasiewiczPropertyOn`) with uniform bound
$C(\mathbf{H}(\boldsymbol{\theta}, \omega)) \le C_H$, an objective suboptimality bound
$\widetilde{\varepsilon}(\boldsymbol{\theta}, \omega)$ yields an inexact precoding oracle with
error bound $C_H \widetilde{\varepsilon}(\boldsymbol{\theta}, \omega)^\xi$. -/
theorem oracle_error_bound_of_lojasiewiczOn {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    {Wtilde : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {epsTilde : EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    {C : PrecoderSpace M K → ℝ} {xi CH : ℝ}
    (hloj : HasLojasiewiczPropertyOn alpha sigmaSq P H Theta C xi)
    (hsub : HasSuboptimalityBound volume alpha sigmaSq P H Theta Wtilde epsTilde)
    (heps_meas : Measurable (Function.uncurry epsTilde))
    (hCH : 0 < CH)
    (hC_bound : ∀ theta ∈ Theta, ∀ᵐ omega ∂volume, C (H theta omega) ≤ CH) :
    IsInexactOracle volume alpha sigmaSq P H Theta Wtilde
      (fun theta omega ↦ CH * epsTilde theta omega ^ xi) ∧
    ∀ theta ∈ Theta, ∀ᵐ omega ∂volume,
      ∃ Wstar ∈ secondStageArgmax alpha sigmaSq P (H theta omega),
        ‖Wtilde theta omega - Wstar‖ ≤ CH * epsTilde theta omega ^ xi := by
  have horacle : IsInexactOracle volume alpha sigmaSq P H Theta Wtilde
      (fun theta omega ↦ CH * epsTilde theta omega ^ xi) := by
    refine ⟨measurable_const.mul (heps_meas.pow_const xi), fun theta htheta ↦ ?_⟩
    rcases hloj with ⟨hxi, hloj_pt⟩
    filter_upwards [hsub theta htheta, hloj_pt theta htheta, hC_bound theta htheta] with
      omega ⟨hW, heps0, hgap⟩ ⟨_, hloj_om⟩ hCle
    have hdist := hloj_om (Wtilde theta omega) hW
    have hgap0 : 0 ≤ secondStageVal alpha sigmaSq P (H theta omega) -
        weightedSumrate alpha sigmaSq (Wtilde theta omega) (H theta omega) :=
      sub_nonneg.mpr (le_secondStageVal alpha hσ P hW)
    refine ⟨hW, mul_nonneg (le_of_lt hCH) (Real.rpow_nonneg heps0 xi), ?_⟩
    exact hdist.trans (mul_le_mul hCle (Real.rpow_le_rpow hgap0 hgap (le_of_lt hxi))
      (Real.rpow_nonneg hgap0 xi) (le_of_lt hCH))
  exact ⟨horacle, exists_argmax_dist_le_of_isInexactOracle hσ hP horacle⟩

/-- Under the global Łojasiewicz inequality (`HasLojasiewiczProperty`) with uniform bound
$C(\mathbf{H}(\boldsymbol{\theta}, \omega)) \le C_H$, an objective suboptimality bound
$\widetilde{\varepsilon}(\boldsymbol{\theta}, \omega)$ yields an inexact precoding oracle with
error bound $C_H \widetilde{\varepsilon}(\boldsymbol{\theta}, \omega)^\xi$. -/
theorem oracle_error_bound_of_lojasiewicz {M K S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {volume : Measure Ω} {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    {Wtilde : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {epsTilde : EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    {C : PrecoderSpace M K → ℝ} {xi CH : ℝ}
    (hloj : HasLojasiewiczProperty alpha sigmaSq P C xi)
    (hsub : HasSuboptimalityBound volume alpha sigmaSq P H Theta Wtilde epsTilde)
    (heps_meas : Measurable (Function.uncurry epsTilde))
    (hCH : 0 < CH)
    (hC_bound : ∀ theta ∈ Theta, ∀ᵐ omega ∂volume, C (H theta omega) ≤ CH) :
    IsInexactOracle volume alpha sigmaSq P H Theta Wtilde
      (fun theta omega ↦ CH * epsTilde theta omega ^ xi) ∧
    ∀ theta ∈ Theta, ∀ᵐ omega ∂volume,
      ∃ Wstar ∈ secondStageArgmax alpha sigmaSq P (H theta omega),
        ‖Wtilde theta omega - Wstar‖ ≤ CH * epsTilde theta omega ^ xi := by
  let _ : MeasureSpace Ω := ⟨volume⟩
  exact oracle_error_bound_of_lojasiewiczOn hσ hP (hloj.on H Theta hP)
    hsub heps_meas hCH hC_bound

/-! ### Uniform Derivative and Lipschitz Bounds -/

private noncomputable def channelGradMap {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (p : PrecoderSpace M K × PrecoderSpace M K) : PrecoderSpace M K →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
    weightedSumrate alpha sigmaSq q.1 q.2) p).comp
      (ContinuousLinearMap.inr ℝ (PrecoderSpace M K) (PrecoderSpace M K))

private lemma contDiff_channelGradMap (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) :
    ContDiff ℝ ⊤ (channelGradMap (M := M) alpha sigmaSq) := by
  have hF : ContDiff ℝ ⊤ (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
      weightedSumrate alpha sigmaSq q.1 q.2) :=
    contDiff_weightedSumrate M alpha hσ
  have hDF : ContDiff ℝ ⊤ (fderiv ℝ (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
      weightedSumrate alpha sigmaSq q.1 q.2)) :=
    hF.fderiv_right le_top
  let precompR : (PrecoderSpace M K × PrecoderSpace M K →L[ℝ] ℝ) →L[ℝ]
      (PrecoderSpace M K →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (PrecoderSpace M K)
      (PrecoderSpace M K × PrecoderSpace M K) ℝ).flip
      (ContinuousLinearMap.inr ℝ (PrecoderSpace M K) (PrecoderSpace M K))
  exact precompR.contDiff.comp hDF

private lemma contDiff_channelGradMap_left (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) (H : PrecoderSpace M K) :
    ContDiff ℝ ⊤ (fun U ↦ channelGradMap (M := M) alpha sigmaSq (U, H)) :=
  (contDiff_channelGradMap M alpha hσ).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_channelGradMap_right (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) (W : PrecoderSpace M K) :
    ContDiff ℝ ⊤ (fun z ↦ channelGradMap (M := M) alpha sigmaSq (W, z)) :=
  (contDiff_channelGradMap M alpha hσ).comp (contDiff_const.prodMk contDiff_id)

private lemma fderiv_weightedSumrate_right {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    (W H : PrecoderSpace M K) :
    fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H =
      channelGradMap alpha sigmaSq (W, H) := by
  have hF : DifferentiableAt ℝ (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
      weightedSumrate alpha sigmaSq q.1 q.2) (W, H) :=
    (contDiff_weightedSumrate M alpha hσ).differentiable (by simp) (W, H)
  have hslice : (fun z ↦ weightedSumrate alpha sigmaSq W z) =
      (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
        weightedSumrate alpha sigmaSq q.1 q.2) ∘ (fun z ↦ (W, z)) := rfl
  rw [hslice, fderiv_comp H hF (hasFDerivAt_prodMk_right W H).differentiableAt,
    (hasFDerivAt_prodMk_right W H).fderiv]
  rfl

attribute [local irreducible] channelGradMap

private lemma convex_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (r : ℝ) :
    Convex ℝ {x : E | ‖x - x₀‖ ≤ r} := by
  have heq : ({x : E | ‖x - x₀‖ ≤ r}) = Metric.closedBall x₀ r := by
    ext x
    simp [dist_eq_norm]
  rw [heq]
  exact convex_closedBall x₀ r

private noncomputable def toPrecoderCLM (M K : ℕ) :
    (Fin K × Fin M → ℂ) →L[ℝ] PrecoderSpace M K :=
  LinearMap.toContinuousLinearMap
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma exists_isMaxOn_feasiblePrecoders_prod_norm_le {M K : ℕ} {P : ℝ} (hP : 0 ≤ P)
    (H₀ : PrecoderSpace M K) {r : ℝ} (hr : 0 ≤ r)
    {f : PrecoderSpace M K × PrecoderSpace M K → ℝ} (hf : Continuous f) :
    ∃ p ∈ feasiblePrecoders M K P ×ˢ {z : PrecoderSpace M K | ‖z - H₀‖ ≤ r},
      IsMaxOn f (feasiblePrecoders M K P ×ˢ {z : PrecoderSpace M K | ‖z - H₀‖ ≤ r}) p := by
  let φ : (Fin K × Fin M → ℂ) × (Fin K × Fin M → ℂ) → PrecoderSpace M K × PrecoderSpace M K :=
    fun q ↦ (toPrecoderCLM M K q.1, toPrecoderCLM M K q.2)
  have hφ_cont : Continuous φ :=
    ((toPrecoderCLM M K).continuous.comp continuous_fst).prodMk
      ((toPrecoderCLM M K).continuous.comp continuous_snd)
  let S_pi : Set ((Fin K × Fin M → ℂ) × (Fin K × Fin M → ℂ)) :=
    φ ⁻¹' (feasiblePrecoders M K P ×ˢ {z : PrecoderSpace M K | ‖z - H₀‖ ≤ r})
  have hS_closed : IsClosed S_pi := by
    refine IsClosed.preimage hφ_cont (IsClosed.prod ?_ ?_)
    · exact isClosed_le (continuous_norm.pow 2) continuous_const
    · exact isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have hS_bdd : Bornology.IsBounded S_pi := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * (Real.sqrt P + (r + ‖H₀‖)), fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    have hq_norm : ∀ q ∈ S_pi, ‖q‖ ≤ Real.sqrt P + (r + ‖H₀‖) := by
      intro q ⟨hq1, hq2⟩
      have h1 : ‖toPrecoderCLM M K q.1‖ ≤ Real.sqrt P :=
        Real.le_sqrt_of_sq_le hq1
      have h2 : ‖toPrecoderCLM M K q.2‖ ≤ r + ‖H₀‖ := by
        have hsub : ‖toPrecoderCLM M K q.2 - H₀‖ ≤ r := hq2
        calc
          ‖toPrecoderCLM M K q.2‖ = ‖(toPrecoderCLM M K q.2 - H₀) + H₀‖ := by simp
          _ ≤ ‖toPrecoderCLM M K q.2 - H₀‖ + ‖H₀‖ := norm_add_le _ _
          _ ≤ r + ‖H₀‖ := by gcongr
      have hcoord1 : ‖q.1‖ ≤ Real.sqrt P := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg P)]
        intro idx
        have hle : ‖toPrecoderCLM M K q.1 idx‖ ≤ ‖toPrecoderCLM M K q.1‖ :=
          PiLp.norm_apply_le _ idx
        exact hle.trans h1
      have hcoord2 : ‖q.2‖ ≤ r + ‖H₀‖ := by
        rw [pi_norm_le_iff_of_nonneg (add_nonneg hr (norm_nonneg H₀))]
        intro idx
        have hle : ‖toPrecoderCLM M K q.2 idx‖ ≤ ‖toPrecoderCLM M K q.2‖ :=
          PiLp.norm_apply_le _ idx
        exact hle.trans h2
      rw [Prod.norm_def]
      exact max_le (hcoord1.trans (le_add_of_nonneg_right (add_nonneg hr (norm_nonneg H₀))))
        (hcoord2.trans (le_add_of_nonneg_left (Real.sqrt_nonneg P)))
    rw [dist_eq_norm]
    calc
      ‖q₁ - q₂‖ ≤ ‖q₁‖ + ‖q₂‖ := norm_sub_le q₁ q₂
      _ ≤ (Real.sqrt P + (r + ‖H₀‖)) + (Real.sqrt P + (r + ‖H₀‖)) :=
        add_le_add (hq_norm q₁ hq₁) (hq_norm q₂ hq₂)
      _ = 2 * (Real.sqrt P + (r + ‖H₀‖)) := by ring
  have hS_ne : S_pi.Nonempty := by
    refine ⟨(0, H₀.ofLp), ?_, ?_⟩
    · simp [φ, toPrecoderCLM, mem_feasiblePrecoders_iff, hP]
    · change ‖(φ (0, H₀.ofLp)).2 - H₀‖ ≤ r
      rw [show (φ (0, H₀.ofLp)).2 = H₀ from rfl, sub_self, norm_zero]
      exact hr
  have hS_cpt : IsCompact S_pi := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  rcases hS_cpt.exists_isMaxOn hS_ne (hf.comp hφ_cont).continuousOn with ⟨q₀, hq₀, hmax⟩
  refine ⟨φ q₀, hq₀, ?_⟩
  rintro ⟨W, H⟩ ⟨hW, hH⟩
  have hmem : (W.ofLp, H.ofLp) ∈ S_pi := ⟨hW, hH⟩
  exact hmax hmem

private lemma norm_image_sub_le_of_norm_fderiv_le_on {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    {C : ℝ} (hseg : ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • y ∈ s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hbd : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ C)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ s := by
    intro t ht
    have hcomb : (1 - t) • x + t • y ∈ s :=
      hseg x hx y hy (1 - t) t (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : γ t = (1 - t) • x + t • y := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    rwa [heq]
  have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (y - x) t := by
    intro t _
    simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hcomp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ γ) (fderiv ℝ f (γ t) (y - x)) (Set.Icc 0 1) t := by
    intro t ht
    exact ((hf (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)).hasDerivWithinAt
  have hcomp_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ f (γ t) (y - x)‖ ≤ C * ‖y - x‖ := by
    intro t ht
    calc
      ‖fderiv ℝ f (γ t) (y - x)‖ ≤ ‖fderiv ℝ f (γ t)‖ * ‖y - x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (hbd (γ t) (hγ_mem t ht)) (norm_nonneg _)
  have h1d := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hcomp_deriv hcomp_bd (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  simpa [Function.comp_def, hγ0, hγ1] using h1d

private lemma lip_left_of_contDiff_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Wset : Set E} (hWconv : Convex ℝ Wset) {BH LFW : ℝ} (hLFW : 0 < LFW)
    {DF₂ : E × E → (E →L[ℝ] ℝ)} (hDF₂ : ContDiff ℝ ⊤ DF₂)
    (hp₂ : ∀ p ∈ Wset ×ˢ {z : E | ‖z - 0‖ ≤ BH}, ‖fderiv ℝ DF₂ p‖ ≤ LFW)
    {W W' H : E} (hW : W ∈ Wset) (hW' : W' ∈ Wset) (hH : ‖H - 0‖ ≤ BH) :
    ‖DF₂ (W, H) - DF₂ (W', H)‖ ≤ LFW * ‖W - W'‖ := by
  let g : E → (E →L[ℝ] ℝ) := fun U ↦ DF₂ (U, H)
  have hg_diff : ∀ U ∈ Wset, DifferentiableAt ℝ g U := fun U _ ↦
    (hDF₂.comp (contDiff_id.prodMk contDiff_const)).differentiable (by decide) U
  have hg_bound : ∀ U ∈ Wset, ‖fderiv ℝ g U‖ ≤ LFW := by
    intro U hU
    have hfderiv : fderiv ℝ g U =
        (fderiv ℝ DF₂ (U, H)).comp (ContinuousLinearMap.inl ℝ E E) := by
      rw [show g = DF₂ ∘ (fun V ↦ (V, H)) from rfl,
        fderiv_comp U (hDF₂.differentiable (by decide) (U, H))
          (hasFDerivAt_prodMk_left U H).differentiableAt,
        (hasFDerivAt_prodMk_left U H).fderiv]
    rw [hfderiv]
    have hinl : ‖ContinuousLinearMap.inl ℝ E E‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    calc
      ‖(fderiv ℝ DF₂ (U, H)).comp (ContinuousLinearMap.inl ℝ E E)‖ ≤
          ‖fderiv ℝ DF₂ (U, H)‖ * ‖ContinuousLinearMap.inl ℝ E E‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ LFW * 1 :=
        mul_le_mul (hp₂ (U, H) (Set.mk_mem_prod hU hH)) hinl (norm_nonneg _) (le_of_lt hLFW)
      _ = LFW := mul_one LFW
  simpa only [g, norm_sub_rev] using
    norm_image_sub_le_of_norm_fderiv_le_on
      (fun x hx y hy a b ha hb hab ↦ hWconv hx hy ha hb hab)
      hg_diff hg_bound hW' hW

private lemma lip_right_of_contDiff_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Wset : Set E} {BH LHH : ℝ} (hLHH : 0 < LHH)
    {DF₂ : E × E → (E →L[ℝ] ℝ)} (hDF₂ : ContDiff ℝ ⊤ DF₂)
    (hp₂ : ∀ p ∈ Wset ×ˢ {z : E | ‖z - 0‖ ≤ BH}, ‖fderiv ℝ DF₂ p‖ ≤ LHH)
    {W z₁ z₂ : E} (hW : W ∈ Wset) (hz₁ : ‖z₁ - 0‖ ≤ BH) (hz₂ : ‖z₂ - 0‖ ≤ BH) :
    ‖DF₂ (W, z₁) - DF₂ (W, z₂)‖ ≤ LHH * ‖z₁ - z₂‖ := by
  let g : E → (E →L[ℝ] ℝ) := fun y ↦ DF₂ (W, y)
  have hdiff : ∀ z ∈ {z : E | ‖z - 0‖ ≤ BH}, DifferentiableAt ℝ g z := fun z _ ↦
    (hDF₂.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) z
  have hbd : ∀ z ∈ {z : E | ‖z - 0‖ ≤ BH}, ‖fderiv ℝ g z‖ ≤ LHH := by
    intro z hz
    have hfderiv : fderiv ℝ g z =
        (fderiv ℝ DF₂ (W, z)).comp (ContinuousLinearMap.inr ℝ E E) := by
      rw [show g = DF₂ ∘ (fun y ↦ (W, y)) from rfl,
        fderiv_comp z (hDF₂.differentiable (by decide) (W, z))
          (hasFDerivAt_prodMk_right W z).differentiableAt,
        (hasFDerivAt_prodMk_right W z).fderiv]
    rw [hfderiv]
    have hinr : ‖ContinuousLinearMap.inr ℝ E E‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    calc
      ‖(fderiv ℝ DF₂ (W, z)).comp (ContinuousLinearMap.inr ℝ E E)‖ ≤
          ‖fderiv ℝ DF₂ (W, z)‖ * ‖ContinuousLinearMap.inr ℝ E E‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ LHH * 1 :=
        mul_le_mul (hp₂ (W, z) (Set.mk_mem_prod hW hz)) hinr (norm_nonneg _) (le_of_lt hLHH)
      _ = LHH := mul_one LHH
  simpa only [g, norm_sub_rev] using
    norm_image_sub_le_of_norm_fderiv_le_on
      (fun x hx y hy a b ha hb hab ↦ convex_norm_sub_le (0 : E) BH hx hy ha hb hab)
      hdiff hbd hz₂ hz₁

private lemma scalar_lip_right_of_grad_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Wset : Set E} {H₀ : E} {r G : ℝ}
    {F : E × E → ℝ} (hF : ContDiff ℝ ⊤ F)
    {DF₂ : E × E → (E →L[ℝ] ℝ)}
    (hfderiv_eq : ∀ W z, fderiv ℝ (fun y ↦ F (W, y)) z = DF₂ (W, z))
    (hp₁ : ∀ p ∈ Wset ×ˢ {z : E | ‖z - H₀‖ ≤ r}, ‖DF₂ p‖ ≤ G)
    {W z₁ z₂ : E} (hW : W ∈ Wset) (hz₁ : ‖z₁ - H₀‖ ≤ r) (hz₂ : ‖z₂ - H₀‖ ≤ r) :
    |F (W, z₁) - F (W, z₂)| ≤ G * ‖z₁ - z₂‖ := by
  have hdiff : ∀ z ∈ {z : E | ‖z - H₀‖ ≤ r}, DifferentiableAt ℝ (fun y ↦ F (W, y)) z := fun z _ ↦
    (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) z
  have hbd : ∀ z ∈ {z : E | ‖z - H₀‖ ≤ r}, ‖fderiv ℝ (fun y ↦ F (W, y)) z‖ ≤ G := by
    intro z hz
    rw [hfderiv_eq W z]
    exact hp₁ (W, z) (Set.mk_mem_prod hW hz)
  have hmv := norm_image_sub_le_of_norm_fderiv_le_on
    (fun x hx y hy a b ha hb hab ↦ convex_norm_sub_le H₀ r hx hy ha hb hab)
    hdiff hbd hz₂ hz₁
  rw [Real.norm_eq_abs] at hmv
  exact hmv

/-- Uniform boundedness and Lipschitz continuity in $\mathbf{W} \in \mathcal{W}$ of the channel
Fréchet derivative $D_{\mathbf{z}} F(\mathbf{W}, \mathbf{H})$ over $\|\mathbf{H}\| \le B_H$. -/
theorem exists_weightedSumrate_channel_grad_bounds {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    {BH : ℝ} (hBH : 0 < BH) :
    ∃ GFH > 0, ∃ LFW > 0,
      ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
        ∀ H ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
          ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H‖ ≤ GFH ∧
          ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H -
            fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) H‖ ≤ LFW * ‖W - W'‖ := by
  have hDF₂ := contDiff_channelGradMap M alpha hσ
  rcases exists_isMaxOn_feasiblePrecoders_prod_norm_le hP 0 (le_of_lt hBH)
    hDF₂.continuous.norm with ⟨p₁, _, hp₁⟩
  rcases exists_isMaxOn_feasiblePrecoders_prod_norm_le hP 0 (le_of_lt hBH)
    (hDF₂.fderiv_right (m := 1) le_top).continuous.norm with ⟨p₂, _, hp₂⟩
  let GFH : ℝ := max 1 ‖channelGradMap alpha sigmaSq p₁‖
  let LFW : ℝ := max 1 ‖fderiv ℝ (channelGradMap alpha sigmaSq) p₂‖
  have hLFW_pos : 0 < LFW := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨GFH, lt_of_lt_of_le zero_lt_one (le_max_left _ _), LFW, hLFW_pos, ?_⟩
  intro W hW W' hW' H hH
  have hH_norm : ‖H - 0‖ ≤ BH := by simpa [dist_eq_norm] using hH
  rw [fderiv_weightedSumrate_right alpha hσ W H, fderiv_weightedSumrate_right alpha hσ W' H]
  refine ⟨(hp₁ (Set.mk_mem_prod hW hH_norm)).trans (le_max_right (1 : ℝ) _), ?_⟩
  exact lip_left_of_contDiff_prod (convex_feasiblePrecoders M K P) hLFW_pos hDF₂
    (fun q hq ↦ (hp₂ hq).trans (le_max_right (1 : ℝ) _)) hW hW' hH_norm

private noncomputable def precoderGradMap {M K : ℕ} (alpha sigmaSq : Fin K → ℝ)
    (p : PrecoderSpace M K × PrecoderSpace M K) : PrecoderSpace M K →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
    weightedSumrate alpha sigmaSq q.1 q.2) p).comp
      (ContinuousLinearMap.inl ℝ (PrecoderSpace M K) (PrecoderSpace M K))

private lemma contDiff_precoderGradMap (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) :
    ContDiff ℝ ⊤ (precoderGradMap (M := M) alpha sigmaSq) := by
  have hF : ContDiff ℝ ⊤ (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
      weightedSumrate alpha sigmaSq q.1 q.2) :=
    contDiff_weightedSumrate M alpha hσ
  have hDF : ContDiff ℝ ⊤ (fderiv ℝ (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
      weightedSumrate alpha sigmaSq q.1 q.2)) :=
    hF.fderiv_right le_top
  let precompL : (PrecoderSpace M K × PrecoderSpace M K →L[ℝ] ℝ) →L[ℝ]
      (PrecoderSpace M K →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (PrecoderSpace M K)
      (PrecoderSpace M K × PrecoderSpace M K) ℝ).flip
      (ContinuousLinearMap.inl ℝ (PrecoderSpace M K) (PrecoderSpace M K))
  exact precompL.contDiff.comp hDF

private lemma fderiv_weightedSumrate_left {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    (W H : PrecoderSpace M K) :
    fderiv ℝ (fun U ↦ weightedSumrate alpha sigmaSq U H) W =
      precoderGradMap alpha sigmaSq (W, H) := by
  have hF : DifferentiableAt ℝ (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
      weightedSumrate alpha sigmaSq q.1 q.2) (W, H) :=
    (contDiff_weightedSumrate M alpha hσ).differentiable (by simp) (W, H)
  have hslice : (fun U ↦ weightedSumrate alpha sigmaSq U H) =
      (fun q : PrecoderSpace M K × PrecoderSpace M K ↦
        weightedSumrate alpha sigmaSq q.1 q.2) ∘ (fun U ↦ (U, H)) := rfl
  rw [hslice, fderiv_comp W hF (hasFDerivAt_prodMk_left W H).differentiableAt,
    (hasFDerivAt_prodMk_left W H).fderiv]
  rfl

/-- Mixed Lipschitz bound for the weighted sumrate utility $F(\mathbf{W}, \mathbf{H})$ across
$\mathbf{W}, \mathbf{W}' \in \mathcal{W}$ and $\|\mathbf{H}_1\|, \|\mathbf{H}_2\| \le B_H$:
$|(F(\mathbf{W}, \mathbf{H}_1) - F(\mathbf{W}, \mathbf{H}_2)) -
(F(\mathbf{W}', \mathbf{H}_1) - F(\mathbf{W}', \mathbf{H}_2))| \le
L_{WH} \|\mathbf{W} - \mathbf{W}'\| \|\mathbf{H}_1 - \mathbf{H}_2\|$. -/
theorem exists_weightedSumrate_precoder_channel_lip {M K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P)
    {BH : ℝ} (hBH : 0 < BH) :
    ∃ LWH > 0,
      ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
        ∀ H₁ ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
        ∀ H₂ ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
          |(weightedSumrate alpha sigmaSq W H₁ - weightedSumrate alpha sigmaSq W H₂) -
           (weightedSumrate alpha sigmaSq W' H₁ - weightedSumrate alpha sigmaSq W' H₂)| ≤
            LWH * ‖W - W'‖ * ‖H₁ - H₂‖ := by
  have hDF₁ := contDiff_precoderGradMap M alpha hσ
  rcases exists_isMaxOn_feasiblePrecoders_prod_norm_le hP 0 (le_of_lt hBH)
    (hDF₁.fderiv_right (m := 1) le_top).continuous.norm with ⟨p, _, hp⟩
  let LWH : ℝ := max 1 ‖fderiv ℝ (precoderGradMap alpha sigmaSq) p‖
  have hLWH_pos : 0 < LWH := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨LWH, hLWH_pos, fun W hW W' hW' H₁ hH₁ H₂ hH₂ ↦ ?_⟩
  have hH₁_norm : ‖H₁ - 0‖ ≤ BH := by simpa [dist_eq_norm] using hH₁
  have hH₂_norm : ‖H₂ - 0‖ ≤ BH := by simpa [dist_eq_norm] using hH₂
  let g : PrecoderSpace M K → ℝ := fun U ↦
    weightedSumrate alpha sigmaSq U H₁ - weightedSumrate alpha sigmaSq U H₂
  have hg_diff : ∀ U ∈ feasiblePrecoders M K P, DifferentiableAt ℝ g U := fun U _ ↦
    ((contDiff_weightedSumrate_left M alpha hσ H₁).differentiable (by simp) U).sub
      ((contDiff_weightedSumrate_left M alpha hσ H₂).differentiable (by simp) U)
  have hg_bd : ∀ U ∈ feasiblePrecoders M K P, ‖fderiv ℝ g U‖ ≤ LWH * ‖H₁ - H₂‖ := by
    intro U hU
    have hfderiv : fderiv ℝ g U =
        precoderGradMap alpha sigmaSq (U, H₁) - precoderGradMap alpha sigmaSq (U, H₂) := by
      have h1 : DifferentiableAt ℝ (fun V ↦ weightedSumrate alpha sigmaSq V H₁) U :=
        (contDiff_weightedSumrate_left M alpha hσ H₁).differentiable (by simp) U
      have h2 : DifferentiableAt ℝ (fun V ↦ weightedSumrate alpha sigmaSq V H₂) U :=
        (contDiff_weightedSumrate_left M alpha hσ H₂).differentiable (by simp) U
      rw [show g = (fun V ↦ weightedSumrate alpha sigmaSq V H₁) -
          (fun V ↦ weightedSumrate alpha sigmaSq V H₂) from rfl,
        fderiv_sub h1 h2, fderiv_weightedSumrate_left alpha hσ U H₁,
        fderiv_weightedSumrate_left alpha hσ U H₂]
    rw [hfderiv]
    exact lip_right_of_contDiff_prod hLWH_pos hDF₁
      (fun q hq ↦ (hp hq).trans (le_max_right (1 : ℝ) _)) hU hH₁_norm hH₂_norm
  have hmv := norm_image_sub_le_of_norm_fderiv_le_on
    (fun x hx y hy a b ha hb hab ↦ convex_feasiblePrecoders M K P hx hy ha hb hab)
    hg_diff hg_bd hW' hW
  rw [Real.norm_eq_abs] at hmv
  exact hmv.trans_eq (by ring)

private lemma norm_fderiv_le_of_lipschitzWith {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : ℝ} (hL : 0 ≤ L)
    (hlip : LipschitzWith (Real.toNNReal L) f) (hdiff : Differentiable ℝ f) (x : E) :
    ‖fderiv ℝ f x‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa [Function.comp_def] using
      (hdiff x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (f (x + t • v) - f x)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ f x v‖) := by
    have hslope := hline.tendsto_slope_zero
    have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht
    simpa [slope_def_field] using (hslope.mono_left hmono).norm
  refine le_of_tendsto htend
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
  have ht' : 0 < t := ht
  have hdist : ‖f (x + t • v) - f x‖ ≤ L * ‖t • v‖ := by
    have h0 := hlip.dist_le_mul (x + t • v) x
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL] at h0
    simpa [add_sub_cancel_left] using h0
  calc
    ‖t⁻¹ • (f (x + t • v) - f x)‖ = t⁻¹ * ‖f (x + t • v) - f x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht'))]
    _ ≤ t⁻¹ * (L * ‖t • v‖) := by gcongr
    _ = L * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht')]
      field_simp [ne_of_gt ht']

/-- The second-stage optimal value function $\mathbf{H} \mapsto \max_{\mathbf{W} \in \mathcal{W}}
F(\mathbf{W}, \mathbf{H})$ is continuous whenever $P \ge 0$ and $\sigma_k^2 > 0$ for all $k$. -/
theorem continuous_secondStageVal (M : ℕ) {K : ℕ} (alpha : Fin K → ℝ)
    {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k) {P : ℝ} (hP : 0 ≤ P) :
    Continuous (secondStageVal (M := M) alpha sigmaSq P) := by
  rw [continuous_iff_continuousAt]
  intro H₀
  have hF := contDiff_weightedSumrate M alpha hσ
  have hDF₂ := contDiff_channelGradMap M alpha hσ
  rcases exists_isMaxOn_feasiblePrecoders_prod_norm_le hP H₀ zero_le_one
    hDF₂.continuous.norm with ⟨p₁, _, hp₁⟩
  let G : ℝ := max 1 ‖channelGradMap alpha sigmaSq p₁‖
  have hG_pos : 0 < G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hone_side : ∀ X Y : PrecoderSpace M K, ‖X - H₀‖ ≤ 1 → ‖Y - H₀‖ ≤ 1 →
      secondStageVal alpha sigmaSq P X - secondStageVal alpha sigmaSq P Y ≤ G * ‖X - Y‖ := by
    intro X Y hX hY
    rcases exists_isMaxOn_weightedSumrate alpha hσ hP X with ⟨W₁, hW₁, hmax₁⟩
    have hmv := scalar_lip_right_of_grad_bound hF (fderiv_weightedSumrate_right alpha hσ)
      (fun q hq ↦ (hp₁ hq).trans (le_max_right (1 : ℝ) _)) hW₁ hX hY
    calc
      secondStageVal alpha sigmaSq P X - secondStageVal alpha sigmaSq P Y
          = weightedSumrate alpha sigmaSq W₁ X - secondStageVal alpha sigmaSq P Y := by
        rw [secondStageVal_eq_of_isMaxOn hW₁ hmax₁]
      _ ≤ weightedSumrate alpha sigmaSq W₁ X - weightedSumrate alpha sigmaSq W₁ Y :=
        sub_le_sub_left (le_secondStageVal alpha hσ P hW₁) _
      _ ≤ |weightedSumrate alpha sigmaSq W₁ X - weightedSumrate alpha sigmaSq W₁ Y| :=
        le_abs_self _
      _ ≤ G * ‖X - Y‖ := hmv
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / G), lt_min zero_lt_one (div_pos hε hG_pos), fun {H} hH ↦ ?_⟩
  have hH_ball : ‖H - H₀‖ ≤ 1 := by
    rw [dist_eq_norm] at hH
    exact le_of_lt (lt_of_lt_of_le hH (min_le_left _ _))
  have hH₀_ball : ‖H₀ - H₀‖ ≤ 1 := by simp
  have hlip : dist (secondStageVal alpha sigmaSq P H) (secondStageVal alpha sigmaSq P H₀) ≤
      G * dist H H₀ := by
    rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    refine ⟨hone_side H H₀ hH_ball hH₀_ball, ?_⟩
    simpa [norm_sub_rev] using hone_side H₀ H hH₀_ball hH_ball
  calc
    dist (secondStageVal alpha sigmaSq P H) (secondStageVal alpha sigmaSq P H₀)
        ≤ G * dist H H₀ := hlip
    _ < G * (ε / G) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hH (min_le_right _ _)) hG_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hG_pos)

private lemma composed_grad_lip_of_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Wset : Set F} {BH LH LgradH GFH LHH : ℝ}
    (hLH : 0 < LH) (hGFH : 0 < GFH) (hLHH : 0 < LHH)
    {val : F × F → ℝ} (hval : ContDiff ℝ ⊤ val)
    {DF₂ : F × F → (F →L[ℝ] ℝ)} (hDF₂ : ContDiff ℝ ⊤ DF₂)
    (hfderiv_eq : ∀ W z, fderiv ℝ (fun y ↦ val (W, y)) z = DF₂ (W, z))
    (hp₁ : ∀ p ∈ Wset ×ˢ {z : F | ‖z - 0‖ ≤ BH}, ‖DF₂ p‖ ≤ GFH)
    (hp₂ : ∀ p ∈ Wset ×ˢ {z : F | ‖z - 0‖ ≤ BH}, ‖fderiv ℝ DF₂ p‖ ≤ LHH)
    {H : E → F} (hH_c2 : ContDiff ℝ 2 H) (hH_bd : ∀ theta, ‖H theta‖ ≤ BH)
    (hH_lip : LipschitzWith (Real.toNNReal LH) H)
    (hH_grad_lip : ∀ theta₁ theta₂, ‖fderiv ℝ H theta₁ - fderiv ℝ H theta₂‖ ≤
      LgradH * ‖theta₁ - theta₂‖)
    {W : F} (hW : W ∈ Wset) (theta₁ theta₂ : E) :
    ‖fderiv ℝ (fun theta ↦ val (W, H theta)) theta₁ -
      fderiv ℝ (fun theta ↦ val (W, H theta)) theta₂‖ ≤
      (LHH * LH ^ 2 + GFH * LgradH) * ‖theta₁ - theta₂‖ := by
  have hH_diff : Differentiable ℝ H := hH_c2.differentiable (by decide)
  have hH_fderiv_bd : ‖fderiv ℝ H theta₁‖ ≤ LH :=
    norm_fderiv_le_of_lipschitzWith (le_of_lt hLH) hH_lip hH_diff theta₁
  have hH_dist : ‖H theta₁ - H theta₂‖ ≤ LH * ‖theta₁ - theta₂‖ := by
    have h0 := hH_lip.dist_le_mul theta₁ theta₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_of_lt hLH)] at h0
    exact h0
  have hchain : ∀ theta,
      fderiv ℝ (fun t ↦ val (W, H t)) theta = (DF₂ (W, H theta)).comp (fderiv ℝ H theta) := by
    intro theta
    have hcomp : (fun t ↦ val (W, H t)) = (fun z ↦ val (W, z)) ∘ H := rfl
    have hslice : DifferentiableAt ℝ (fun z ↦ val (W, z)) (H theta) :=
      (hval.differentiable (by decide) (W, H theta)).comp (H theta)
        ((differentiableAt_const W).prodMk differentiableAt_id)
    rw [hcomp, fderiv_comp theta hslice (hH_diff theta), hfderiv_eq W (H theta)]
  rw [hchain theta₁, hchain theta₂]
  have hsplit :
      (DF₂ (W, H theta₁)).comp (fderiv ℝ H theta₁) -
        (DF₂ (W, H theta₂)).comp (fderiv ℝ H theta₂) =
      (DF₂ (W, H theta₁) - DF₂ (W, H theta₂)).comp (fderiv ℝ H theta₁) +
        (DF₂ (W, H theta₂)).comp (fderiv ℝ H theta₁ - fderiv ℝ H theta₂) := by
    ext v
    simp
  rw [hsplit]
  have hb1 : ‖H theta₁ - 0‖ ≤ BH := by simpa using hH_bd theta₁
  have hb2 : ‖H theta₂ - 0‖ ≤ BH := by simpa using hH_bd theta₂
  calc
    ‖(DF₂ (W, H theta₁) - DF₂ (W, H theta₂)).comp (fderiv ℝ H theta₁) +
        (DF₂ (W, H theta₂)).comp (fderiv ℝ H theta₁ - fderiv ℝ H theta₂)‖ ≤
        ‖(DF₂ (W, H theta₁) - DF₂ (W, H theta₂)).comp (fderiv ℝ H theta₁)‖ +
          ‖(DF₂ (W, H theta₂)).comp (fderiv ℝ H theta₁ - fderiv ℝ H theta₂)‖ :=
      norm_add_le _ _
    _ ≤ ‖DF₂ (W, H theta₁) - DF₂ (W, H theta₂)‖ * ‖fderiv ℝ H theta₁‖ +
        ‖DF₂ (W, H theta₂)‖ * ‖fderiv ℝ H theta₁ - fderiv ℝ H theta₂‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (LHH * ‖H theta₁ - H theta₂‖) * LH + GFH * (LgradH * ‖theta₁ - theta₂‖) :=
      add_le_add
        (mul_le_mul (lip_right_of_contDiff_prod hLHH hDF₂ hp₂ hW hb1 hb2)
          hH_fderiv_bd (norm_nonneg _) (mul_nonneg (le_of_lt hLHH) (norm_nonneg _)))
        (mul_le_mul (hp₁ (W, H theta₂) (Set.mk_mem_prod hW hb2)) (hH_grad_lip theta₁ theta₂)
          (norm_nonneg _) (le_of_lt hGFH))
    _ ≤ (LHH * (LH * ‖theta₁ - theta₂‖)) * LH + GFH * (LgradH * ‖theta₁ - theta₂‖) := by
      gcongr
    _ = (LHH * LH ^ 2 + GFH * LgradH) * ‖theta₁ - theta₂‖ := by ring

/-- Under `HasChannelRegularity`, there exist uniform constants $M_F, L_0, L_1 > 0$ such that
$F(\mathbf{W}, \mathbf{H}(\cdot, \omega))$ is uniformly bounded by $M_F$, $L_0$-Lipschitz, and
$L_1$-smooth in $\boldsymbol{\theta}$, and both $V(\mathbf{H}(\cdot, \omega))$ and the expected
first-stage objective $f(\boldsymbol{\theta})$ are $L_0$-Lipschitz. -/
theorem exists_composed_weightedSumrate_smooth_bounds {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alpha : Fin K → ℝ) {sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    {C : PrecoderSpace M K → ℝ} {CH BH LH LgradH : ℝ}
    (hreg : HasChannelRegularity H Theta C CH BH LH LgradH) :
    ∃ MF > 0, ∃ L0 > 0, ∃ L1 > 0,
      (∀ᵐ omega, ∀ W ∈ feasiblePrecoders M K P, ∀ theta,
        |weightedSumrate alpha sigmaSq W (H theta omega)| ≤ MF) ∧
      (∀ᵐ omega, ∀ W ∈ feasiblePrecoders M K P,
        LipschitzWith (Real.toNNReal L0)
          (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega))) ∧
      (∀ᵐ omega, ∀ W ∈ feasiblePrecoders M K P, ∀ theta₁ theta₂,
        ‖fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₁ -
          fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₂‖ ≤
          L1 * ‖theta₁ - theta₂‖) ∧
      (∀ᵐ omega,
        (∀ theta, |secondStageVal alpha sigmaSq P (H theta omega)| ≤ MF) ∧
        LipschitzWith (Real.toNNReal L0)
          (fun theta ↦ secondStageVal alpha sigmaSq P (H theta omega))) ∧
      (∀ [IsProbabilityMeasure (volume : Measure Ω)],
        (∀ theta, Integrable (fun omega ↦ secondStageVal alpha sigmaSq P (H theta omega))) ∧
        LipschitzWith (Real.toNNReal L0) (firstStageObj alpha sigmaSq P H)) := by
  rcases hreg with ⟨_, hBH, hLH, hLgradH, _, hH_meas, hH_ae⟩
  have hF := contDiff_weightedSumrate M alpha hσ
  have hDF₂ := contDiff_channelGradMap M alpha hσ
  rcases exists_isMaxOn_feasiblePrecoders_prod_norm_le hP 0 (le_of_lt hBH)
    hF.continuous.norm with ⟨p₀, _, hp₀⟩
  rcases exists_isMaxOn_feasiblePrecoders_prod_norm_le hP 0 (le_of_lt hBH)
    hDF₂.continuous.norm with ⟨p₁, _, hp₁⟩
  rcases exists_isMaxOn_feasiblePrecoders_prod_norm_le hP 0 (le_of_lt hBH)
    (hDF₂.fderiv_right (m := 1) le_top).continuous.norm with ⟨p₂, _, hp₂⟩
  let MF : ℝ := max 1 ‖weightedSumrate alpha sigmaSq p₀.1 p₀.2‖
  let GFH : ℝ := max 1 ‖channelGradMap alpha sigmaSq p₁‖
  let LHH : ℝ := max 1 ‖fderiv ℝ (channelGradMap alpha sigmaSq) p₂‖
  let L0 : ℝ := GFH * LH
  let L1 : ℝ := LHH * LH ^ 2 + GFH * LgradH
  have hMF_pos : 0 < MF := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hGFH_pos : 0 < GFH := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLHH_pos : 0 < LHH := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL0_pos : 0 < L0 := mul_pos hGFH_pos hLH
  have hL1_pos : 0 < L1 := add_pos (mul_pos hLHH_pos (sq_pos_of_pos hLH)) (mul_pos hGFH_pos hLgradH)
  have hae_a : ∀ᵐ omega, ∀ W ∈ feasiblePrecoders M K P, ∀ theta,
      |weightedSumrate alpha sigmaSq W (H theta omega)| ≤ MF := by
    filter_upwards [hH_ae] with omega ⟨_, hH_bd, _, _⟩ W hW theta
    have hmem : (W, H theta omega) ∈ feasiblePrecoders M K P ×ˢ {z | ‖z - 0‖ ≤ BH} :=
      Set.mk_mem_prod hW (by simpa using hH_bd theta)
    exact (hp₀ hmem).trans (le_max_right (1 : ℝ) _)
  have hae_b : ∀ᵐ omega, ∀ W ∈ feasiblePrecoders M K P,
      LipschitzWith (Real.toNNReal L0)
        (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) := by
    filter_upwards [hH_ae] with omega ⟨_, hH_bd, hH_lip, _⟩ W hW
    rw [lipschitzWith_iff_dist_le_mul]
    intro theta₁ theta₂
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (le_of_lt hL0_pos)]
    have hH_dist : ‖H theta₁ omega - H theta₂ omega‖ ≤ LH * ‖theta₁ - theta₂‖ := by
      have h0 := hH_lip.dist_le_mul theta₁ theta₂
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_of_lt hLH)] at h0
      exact h0
    calc
      |weightedSumrate alpha sigmaSq W (H theta₁ omega) -
          weightedSumrate alpha sigmaSq W (H theta₂ omega)| ≤
          GFH * ‖H theta₁ omega - H theta₂ omega‖ :=
        scalar_lip_right_of_grad_bound hF (fderiv_weightedSumrate_right alpha hσ)
          (fun q hq ↦ (hp₁ hq).trans (le_max_right (1 : ℝ) _)) hW
          (by simpa using hH_bd theta₁) (by simpa using hH_bd theta₂)
      _ ≤ GFH * (LH * ‖theta₁ - theta₂‖) := by gcongr
      _ = L0 * ‖theta₁ - theta₂‖ := by simp only [L0]; ring
  have hae_c : ∀ᵐ omega, ∀ W ∈ feasiblePrecoders M K P, ∀ theta₁ theta₂,
      ‖fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₁ -
        fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₂‖ ≤
        L1 * ‖theta₁ - theta₂‖ := by
    filter_upwards [hH_ae] with omega ⟨hH_c2, hH_bd, hH_lip, hH_grad_lip⟩ W hW theta₁ theta₂
    exact composed_grad_lip_of_bounds hLH hGFH_pos hLHH_pos hF hDF₂
      (fderiv_weightedSumrate_right alpha hσ)
      (fun q hq ↦ (hp₁ hq).trans (le_max_right (1 : ℝ) _))
      (fun q hq ↦ (hp₂ hq).trans (le_max_right (1 : ℝ) _))
      hH_c2 hH_bd hH_lip hH_grad_lip hW theta₁ theta₂
  have hae_d : ∀ᵐ omega,
      (∀ theta, |secondStageVal alpha sigmaSq P (H theta omega)| ≤ MF) ∧
      LipschitzWith (Real.toNNReal L0)
        (fun theta ↦ secondStageVal alpha sigmaSq P (H theta omega)) := by
    filter_upwards [hae_a, hae_b] with omega ha_om hb_om
    refine ⟨?_, ?_⟩
    · intro theta
      rcases exists_isMaxOn_weightedSumrate alpha hσ hP (H theta omega) with ⟨Wstar, hWstar, hmax⟩
      rw [secondStageVal_eq_of_isMaxOn hWstar hmax]
      exact ha_om Wstar hWstar theta
    · rw [lipschitzWith_iff_dist_le_mul]
      have hone_side : ∀ theta₁ theta₂,
          secondStageVal alpha sigmaSq P (H theta₁ omega) -
            secondStageVal alpha sigmaSq P (H theta₂ omega) ≤
            L0 * ‖theta₁ - theta₂‖ := by
        intro theta₁ theta₂
        rcases exists_isMaxOn_weightedSumrate alpha hσ hP (H theta₁ omega) with ⟨W₁, hW₁, hmax₁⟩
        have hlip₁ := (hb_om W₁ hW₁).dist_le_mul theta₁ theta₂
        rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (le_of_lt hL0_pos)] at hlip₁
        calc
          secondStageVal alpha sigmaSq P (H theta₁ omega) -
              secondStageVal alpha sigmaSq P (H theta₂ omega)
              = weightedSumrate alpha sigmaSq W₁ (H theta₁ omega) -
                  secondStageVal alpha sigmaSq P (H theta₂ omega) := by
                rw [secondStageVal_eq_of_isMaxOn hW₁ hmax₁]
          _ ≤ weightedSumrate alpha sigmaSq W₁ (H theta₁ omega) -
                weightedSumrate alpha sigmaSq W₁ (H theta₂ omega) :=
              sub_le_sub_left (le_secondStageVal alpha hσ P hW₁) _
          _ ≤ |weightedSumrate alpha sigmaSq W₁ (H theta₁ omega) -
                weightedSumrate alpha sigmaSq W₁ (H theta₂ omega)| :=
              le_abs_self _
          _ ≤ L0 * ‖theta₁ - theta₂‖ := hlip₁
      intro theta₁ theta₂
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (le_of_lt hL0_pos), abs_sub_le_iff]
      refine ⟨hone_side theta₁ theta₂, ?_⟩
      simpa [norm_sub_rev] using hone_side theta₂ theta₁
  refine ⟨MF, hMF_pos, L0, hL0_pos, L1, hL1_pos, hae_a, hae_b, hae_c, hae_d, ?_⟩
  intro hprob
  have hint : ∀ theta, Integrable (fun omega ↦ secondStageVal alpha sigmaSq P (H theta omega)) := by
    intro theta
    have hmeas : Measurable (fun omega ↦ secondStageVal alpha sigmaSq P (H theta omega)) :=
      (continuous_secondStageVal M alpha hσ hP).measurable.comp (hH_meas theta)
    refine Integrable.of_bound hmeas.aestronglyMeasurable MF ?_
    filter_upwards [hae_d] with omega ⟨hbd, _⟩
    simpa [Real.norm_eq_abs] using hbd theta
  refine ⟨hint, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro theta₁ theta₂
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (le_of_lt hL0_pos), ← Real.norm_eq_abs,
    firstStageObj_def, firstStageObj_def, ← integral_sub (hint theta₁) (hint theta₂)]
  have hae_diff : ∀ᵐ omega,
      ‖secondStageVal alpha sigmaSq P (H theta₁ omega) -
        secondStageVal alpha sigmaSq P (H theta₂ omega)‖ ≤ L0 * ‖theta₁ - theta₂‖ := by
    filter_upwards [hae_d] with omega ⟨_, hlip_om⟩
    have h0 := hlip_om.dist_le_mul theta₁ theta₂
    rw [Real.dist_eq, ← Real.norm_eq_abs, dist_eq_norm,
      Real.coe_toNNReal _ (le_of_lt hL0_pos)] at h0
    exact h0
  simpa using norm_integral_le_of_norm_le_const hae_diff

end Papers.arxiv_2509_16776
