module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, D. A. Riofrío Almeida, D. P. Moya Osorio, "Exploring Spatial Flexibility
   and Phase Design in Fluid Reconfigurable Intelligent Surfaces: A Physical Layer Security
   Perspective", arXiv:2511.18675 (v1), https://arxiv.org/abs/2511.18675. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.18675/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2511_18675.SystemModel

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# FRIS Spatial Position Optimization, Q-Learning, and Distributed Phase/Beamforming Design

This module formalizes Section III of Vega-Sánchez et al. (`arXiv:2511.18675v1`), together with
the Conventional RIS baseline comparison from Section V, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Problem `(P1)` — Spatial Position Optimization (`\label{eq:opt_problem}`)**:
   Given full-aperture channels $\mathbf{h}_{2,i} \in \mathbb{C}^N$ and
   $\mathbf{G} \in \mathbb{C}^{N \times L}$ across all $N = N_v N_h$ preset grid candidates, any
   active configuration $\mathcal{P}$ selecting one position per subarea $\mathcal{S}_m$ induces
   sub-channels $\mathbf{h}_{2,i,(\mathcal{P})} \in \mathbb{C}^M$ and
   $\mathbf{G}_{(\mathcal{P})} \in \mathbb{C}^{M \times L}$. We prove that whenever the minimum
   separation satisfies $D \le \min(d_{\mathrm{H}}, d_{\mathrm{V}})$, every valid subarea
   configuration automatically satisfies the minimum spacing constraint
   $\|\mathbf{p}_{m_1} - \mathbf{p}_{m_2}\|_2 \ge D$ (`minSpacingFeasible_of_le_min`), that the
   configuration space is finite and nonempty, and that `(P1)` admits a global optimum
   (`exists_globalMax_P1`) outperforming the Conventional RIS subarea-center baseline
   (`conventionalRIS_le_P1_opt`).
2. **Tabular Q-Learning (`\label{eq:q_update}`) & Algorithm 1 (`Algorithm~\ref{alg:qlearning}`)**:
   We formalize the one-step Q-learning update rule as a convex combination of the current
   action value and the Bellman target, establish interval invariance (`qUpdate_mem_Icc`) and
   sup-norm $\delta$-contraction of the synchronous Bellman optimality operator
   (`qSupDist_bellmanOp_le`, `bellmanOp_fixedPoint_unique` for $0 \le \delta < 1$), and construct
   Algorithm 1's sequential greedy selection across subareas (`greedyActiveConfig`), proving
   that for $D \le \min(d_{\mathrm{H}}, d_{\mathrm{V}})$ it satisfies both minimum spacing and
   exact per-subarea score optimality (`greedyActiveConfig_minSpacingFeasible`).
3. **Problem `(P2)` (`\label{eq:joint_opt}`), MRT, and Algorithm 2 (`\label{alg:distributed}`)**:
   For fixed phases $\bm{\phi}$, we prove via Cauchy--Schwarz on $\mathbb{C}^L$ that the
   closed-form maximum ratio transmission (MRT) beamformer maximizes the received SNR over all
   power-feasible vectors $\|\mathbf{w}\|_2^2 \le P_{\max}$ (`receivedSNR_le_mrtBeamformer`), and
   that any phase vector admits a $[0, 2\pi)^M$ representative with identical SNR. For Algorithm 2's
   alternating phase-shift and MRT beamforming iteration (`altOptIter`, `\label{eqoptima}`,
   `\label{SNRop}`), we prove power feasibility at every step, monotonic non-decrease of the
   received SNR (`altOptIter_snr_monotone`), a uniform Cauchy--Schwarz upper bound
   (`altOptIter_snr_bddAbove`), convergence of the SNR sequence (`tendsto_altOptIter_snr`), and
   vanishing fractional SNR increments (`tendsto_altOptIter_fractional_increase`).

## Main declarations

- `FullChannelBank`, `subChannelH2`, `subChannelG`, `configSNR`, `minSpacingFeasible`,
  `minSpacingFeasible_of_le_min`, `finite_activeConfig`, `nonempty_activeConfig`,
  `exists_globalMax_P1`, `exists_globalMax_P1_of_le_min`, `FrisGeometry.conventionalRISConfig`,
  `conventionalRISConfig_minSpacingFeasible`, `conventionalRIS_le_P1_opt`:
  Problem `(P1)` formulation, automatic spacing feasibility for $D \le \min(d_{\mathrm{H}},
  d_{\mathrm{V}})$, global optimum existence, and Conventional RIS baseline comparison.
- `QTable`, `qUpdate`, `qUpdate_eq_convex`, `qUpdate_mem_Icc`, `bellmanOp`, `qSupDist`,
  `qSupDist_bellmanOp_le`, `bellmanOp_fixedPoint_unique`, `greedySelectConfig`,
  `greedyActiveConfig`, `greedyActiveConfig_minSpacingFeasible`:
  Q-learning update properties, Bellman contraction and fixed-point uniqueness, and Algorithm 1
  sequential greedy subarea selection.
- `cascadedRowVec`, `effectiveChannel_eq_sum_cascadedRowVec`, `powerFeasible`, `mrtBeamformer`,
  `mrtBeamformer_powerFeasible`, `norm_effectiveChannel_le_of_powerFeasible`,
  `norm_effectiveChannel_mrtBeamformer`, `receivedSNR_le_mrtBeamformer`,
  `exists_phase_Ico_two_pi_eq`, `initUniformBeamformer`, `altOptIter`, `altOptPhase`,
  `altOptBeamformer`, `altOptSNR`, `altOptIter_powerFeasible`, `altOptIter_snr_step_le`,
  `altOptIter_snr_monotone`, `altOptIter_snr_bddAbove`, `tendsto_altOptIter_snr`,
  `tendsto_altOptIter_fractional_increase`:
  Problem `(P2)` MRT global optimality and Algorithm 2 alternating optimization convergence.
- `sectionVFullChannelBank`, `sectionVMinSpacing`, `sectionVGreedyConfig`, `sectionVAltOptIter`:
  concrete Section V aperture and channel instantiations.

## Source correspondence

Corresponds to Section III (`arXiv:2511.18675v1`, `main.tex`,
lines 254–351), Algorithm 2 (`main.tex`, lines 389–410), and the Conventional RIS specification
in Section V (`main.tex`, line 444):
- Problem `(P1)` (`\label{eq:opt_problem}`, `\label{eq:opt_obj}`, `\label{eq:pos_subarea}`,
  `\label{eq:min_dist}`): `FullChannelBank`, `subChannelH2`, `subChannelG`, `configSNR`,
  `minSpacingFeasible`, `exists_globalMax_P1`.
- Q-learning update rule (`\label{eq:q_update}`): `QTable`, `qUpdate`, `qUpdate_eq_convex`,
  `qUpdate_mem_Icc`, `bellmanOp`, `qSupDist`, `qSupDist_bellmanOp_le`,
  `bellmanOp_fixedPoint_unique`.
- Algorithm 1 (`Algorithm~\ref{alg:qlearning}`, final greedy selection): `greedySelectConfig`,
  `greedyActiveConfig`, `greedyActiveConfig_minSpacingFeasible`.
- Problem `(P2)` (`\label{eq:joint_opt}`, `\label{eq:joint_opt_obj}`, `\label{eq:joint_opt_c1}`,
  `\label{eq:joint_opt_c3}`): `powerFeasible`, `mrtBeamformer`, `receivedSNR_le_mrtBeamformer`,
  `exists_phase_Ico_two_pi_eq`.
- Algorithm 2 (`Algorithm~\ref{alg:distributed}`) and optimized link/SNR (`\label{eqoptima}`,
  `\label{SNRop}`): `initUniformBeamformer`, `altOptIter`, `altOptPhase`, `altOptBeamformer`,
  `altOptSNR`, `altOptIter_snr_monotone`, `tendsto_altOptIter_snr`,
  `tendsto_altOptIter_fractional_increase`.
- Conventional RIS baseline (`main.tex`, line 444): `FrisGeometry.conventionalRISConfig`,
  `conventionalRISConfig_minSpacingFeasible`, `conventionalRIS_le_P1_opt`.

## Formalization notes

In Algorithm 2 Step 5 (`main.tex` line 404), the MRT beamformer is written in unit-norm form
corresponding to $P_{\max} = 1$, which is generalized here to arbitrary $P_{\max} \ge 0$ via
`mrtBeamformer Pmax`.
-/

public section

noncomputable section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2511_18675

/-! ### 1. Problem (P1): FRIS Spatial Position Optimization and Conventional RIS Baseline -/

/-- Full-aperture channel state information across all $N = N_v N_h$ preset candidate
positions on the FRIS surface. -/
@[ext]
structure FullChannelBank (g : FrisGeometry) where
  /-- FRIS-to-receiver channel vector $\mathbf{h}_{2,i} \in \mathbb{C}^N$ across all preset
  candidate positions. -/
  h2Full : Fin g.totalCandidates → ℂ
  /-- Transmitter-to-FRIS channel matrix $\mathbf{G} \in \mathbb{C}^{N \times L}$ across all
  preset candidate positions and $L$ transmit antennas. -/
  gFull : Matrix (Fin g.totalCandidates) (Fin g.antCount) ℂ

/-- Induced $M$-element FRIS-to-receiver channel vector $\mathbf{h}_{2,i,(\mathcal{P})} \in
\mathbb{C}^M$ selected by active configuration $\mathcal{P}$. -/
def subChannelH2 {g : FrisGeometry} (bank : FullChannelBank g) (cfg : ActiveConfig g) :
    Fin g.activeElements → ℂ :=
  fun m ↦ bank.h2Full (cfg.select m)

/-- Defining formula for `subChannelH2`. -/
theorem subChannelH2_def {g : FrisGeometry} (bank : FullChannelBank g) (cfg : ActiveConfig g) :
    subChannelH2 bank cfg = fun m ↦ bank.h2Full (cfg.select m) := by ext m; rw [subChannelH2]

/-- Entrywise evaluation of `subChannelH2`. -/
@[simp]
theorem subChannelH2_apply {g : FrisGeometry} (bank : FullChannelBank g) (cfg : ActiveConfig g)
    (m : Fin g.activeElements) :
    subChannelH2 bank cfg m = bank.h2Full (cfg.select m) := by rw [subChannelH2_def]

/-- Induced $M \times L$ transmitter-to-FRIS channel matrix $\mathbf{G}_{(\mathcal{P})} \in
\mathbb{C}^{M \times L}$ selected by active configuration $\mathcal{P}$. -/
def subChannelG {g : FrisGeometry} (bank : FullChannelBank g) (cfg : ActiveConfig g) :
    Matrix (Fin g.activeElements) (Fin g.antCount) ℂ :=
  Matrix.of fun m l ↦ bank.gFull (cfg.select m) l

/-- Defining formula for `subChannelG`. -/
theorem subChannelG_def {g : FrisGeometry} (bank : FullChannelBank g) (cfg : ActiveConfig g) :
    subChannelG bank cfg = Matrix.of fun m l ↦ bank.gFull (cfg.select m) l := by rw [subChannelG]

/-- Entrywise evaluation of `subChannelG`. -/
@[simp]
theorem subChannelG_apply {g : FrisGeometry} (bank : FullChannelBank g) (cfg : ActiveConfig g)
    (m : Fin g.activeElements) (l : Fin g.antCount) :
    subChannelG bank cfg m l = bank.gFull (cfg.select m) l := by rw [subChannelG_def]; rfl

/-- End-to-end received SNR $\gamma_{i,(\mathcal{P})}$ evaluated at active configuration
$\mathcal{P}$ for phase shifts $\bm{\phi}$ and transmit beamformer $\mathbf{w}$. -/
def configSNR {g : FrisGeometry} (bank : FullChannelBank g) (avgSNR : ℝ)
    (φ : Fin g.activeElements → ℝ) (w : Fin g.antCount → ℂ) (cfg : ActiveConfig g) : ℝ :=
  receivedSNR avgSNR (subChannelH2 bank cfg) φ (subChannelG bank cfg) w

/-- Defining formula for `configSNR`. -/
theorem configSNR_def {g : FrisGeometry} (bank : FullChannelBank g) (avgSNR : ℝ)
    (φ : Fin g.activeElements → ℝ) (w : Fin g.antCount → ℂ) (cfg : ActiveConfig g) :
    configSNR bank avgSNR φ w cfg =
      receivedSNR avgSNR (subChannelH2 bank cfg) φ (subChannelG bank cfg) w := by rw [configSNR]

/-- Zero average transmit SNR yields zero configuration SNR. -/
@[simp]
theorem configSNR_zero_avgSNR {g : FrisGeometry} (bank : FullChannelBank g)
    (φ : Fin g.activeElements → ℝ) (w : Fin g.antCount → ℂ) (cfg : ActiveConfig g) :
    configSNR bank 0 φ w cfg = 0 := by rw [configSNR_def]; exact receivedSNR_zero_avgSNR _ _ _ _

/-- Zero transmit beamformer yields zero configuration SNR. -/
@[simp]
theorem configSNR_zero_right {g : FrisGeometry} (bank : FullChannelBank g) (avgSNR : ℝ)
    (φ : Fin g.activeElements → ℝ) (cfg : ActiveConfig g) :
    configSNR bank avgSNR φ 0 cfg = 0 := by rw [configSNR_def]; exact receivedSNR_zero_right _ _ _ _

/-- Configuration SNR is nonnegative whenever the average transmit SNR is nonnegative. -/
theorem configSNR_nonneg {g : FrisGeometry} (bank : FullChannelBank g) {avgSNR : ℝ}
    (hsnr : 0 ≤ avgSNR) (φ : Fin g.activeElements → ℝ) (w : Fin g.antCount → ℂ)
    (cfg : ActiveConfig g) :
    0 ≤ configSNR bank avgSNR φ w cfg := by
  rw [configSNR_def]; exact receivedSNR_nonneg hsnr _ _ _ _

/-- Minimum inter-element spacing constraint $\|\mathbf{p}_{m_1} - \mathbf{p}_{m_2}\|_2 \ge D$
across all pairs of distinct active fluid elements $m_1 \neq m_2$. -/
def minSpacingFeasible (g : FrisGeometry) (D : ℝ) (cfg : ActiveConfig g) : Prop :=
  ∀ m₁ m₂ : Fin g.activeElements, m₁ ≠ m₂ → D ≤ dist (cfg.activePos m₁) (cfg.activePos m₂)

/-- Defining formula for `minSpacingFeasible`. -/
theorem minSpacingFeasible_def (g : FrisGeometry) (D : ℝ) (cfg : ActiveConfig g) :
    minSpacingFeasible g D cfg ↔
      ∀ m₁ m₂ : Fin g.activeElements, m₁ ≠ m₂ → D ≤ dist (cfg.activePos m₁) (cfg.activePos m₂) := by
  rw [minSpacingFeasible]

/-- Nonpositive minimum spacing $D \le 0$ is satisfied by every active configuration. -/
@[simp]
theorem minSpacingFeasible_of_nonpos (g : FrisGeometry) {D : ℝ} (hD : D ≤ 0)
    (cfg : ActiveConfig g) :
    minSpacingFeasible g D cfg := by
  rw [minSpacingFeasible_def]
  intro m₁ m₂ _
  exact hD.trans dist_nonneg

private lemma abs_coord_diff_le_dist (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : |x i - y i| = Real.sqrt ((x i - y i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [hsq]
  refine Real.sqrt_le_sqrt ?_
  fin_cases i
  · simp only [Fin.mk_zero, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (x 1 - y 1)]
  · simp only [Fin.mk_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (x 0 - y 0)]

private lemma one_le_abs_natCast_sub {a b : ℕ} (hab : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_of_neg (by linarith)]
    linarith
  · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_pos (by linarith)]
    linarith

/-- Any two distinct preset candidate positions on the $N_v \times N_h$ grid are separated by at
least $\min(d_{\mathrm{H}}, d_{\mathrm{V}})$ in Euclidean distance. -/
theorem dist_presetCoord_ge_min (g : FrisGeometry) {n₁ n₂ : Fin g.totalCandidates} (h : n₁ ≠ n₂) :
    min g.dh g.dv ≤ dist (g.presetCoord n₁) (g.presetCoord n₂) := by
  have hval : n₁.1 ≠ n₂.1 := Fin.val_ne_of_ne h
  by_cases hmod : n₁.1 % g.nh = n₂.1 % g.nh
  · have hdiv : n₁.1 / g.nh ≠ n₂.1 / g.nh := by
      intro hdiv_eq
      apply hval
      rw [← Nat.div_add_mod n₁.1 g.nh, ← Nat.div_add_mod n₂.1 g.nh, hdiv_eq, hmod]
    have hcoord :
        |g.presetCoord n₁ 1 - g.presetCoord n₂ 1| ≤ dist (g.presetCoord n₁) (g.presetCoord n₂) :=
      abs_coord_diff_le_dist (g.presetCoord n₁) (g.presetCoord n₂) 1
    rw [g.presetCoord_apply_one, g.presetCoord_apply_one, ← sub_mul, abs_mul,
      abs_of_pos g.dv_pos] at hcoord
    have hdv_le : g.dv ≤ |((n₁.1 / g.nh : ℕ) : ℝ) - ((n₂.1 / g.nh : ℕ) : ℝ)| * g.dv := by
      calc g.dv = 1 * g.dv := (one_mul _).symm
        _ ≤ |((n₁.1 / g.nh : ℕ) : ℝ) - ((n₂.1 / g.nh : ℕ) : ℝ)| * g.dv :=
            mul_le_mul_of_nonneg_right (one_le_abs_natCast_sub hdiv) g.dv_pos.le
    exact (min_le_right g.dh g.dv).trans (hdv_le.trans hcoord)
  · have hcoord :
        |g.presetCoord n₁ 0 - g.presetCoord n₂ 0| ≤ dist (g.presetCoord n₁) (g.presetCoord n₂) :=
      abs_coord_diff_le_dist (g.presetCoord n₁) (g.presetCoord n₂) 0
    rw [g.presetCoord_apply_zero, g.presetCoord_apply_zero, ← sub_mul, abs_mul,
      abs_of_pos g.dh_pos] at hcoord
    have hdh_le : g.dh ≤ |((n₁.1 % g.nh : ℕ) : ℝ) - ((n₂.1 % g.nh : ℕ) : ℝ)| * g.dh := by
      calc g.dh = 1 * g.dh := (one_mul _).symm
        _ ≤ |((n₁.1 % g.nh : ℕ) : ℝ) - ((n₂.1 % g.nh : ℕ) : ℝ)| * g.dh :=
            mul_le_mul_of_nonneg_right (one_le_abs_natCast_sub hmod) g.dh_pos.le
    exact (min_le_left g.dh g.dv).trans (hdh_le.trans hcoord)

/-- Whenever $D \le \min(d_{\mathrm{H}}, d_{\mathrm{V}})$, every valid subarea configuration
automatically satisfies the minimum inter-element spacing constraint. -/
theorem minSpacingFeasible_of_le_min (g : FrisGeometry) {D : ℝ} (hD : D ≤ min g.dh g.dv)
    (cfg : ActiveConfig g) :
    minSpacingFeasible g D cfg := by
  rw [minSpacingFeasible_def]
  intro m₁ m₂ hm
  rw [cfg.activePos_apply, cfg.activePos_apply]
  exact hD.trans (dist_presetCoord_ge_min g (cfg.select_injective.ne hm))

/-- The type of valid active FRIS configurations on a given surface geometry is finite. -/
instance finite_activeConfig (g : FrisGeometry) : Finite (ActiveConfig g) :=
  Finite.of_injective (fun cfg : ActiveConfig g ↦ cfg.select) (fun _ _ h ↦ ActiveConfig.ext h)

/-- The type of valid active FRIS configurations on a given surface geometry is nonempty. -/
instance nonempty_activeConfig (g : FrisGeometry) : Nonempty (ActiveConfig g) :=
  ⟨g.defaultActiveConfig⟩

/-- **Existence of a global spatial optimum**: whenever the minimum spacing feasible set is
nonempty, there exists a feasible active configuration $\mathcal{P}^\star$ maximizing
$\gamma_{i,(\mathcal{P})}$. -/
theorem exists_globalMax_P1 {g : FrisGeometry} (bank : FullChannelBank g) (avgSNR : ℝ)
    (φ : Fin g.activeElements → ℝ) (w : Fin g.antCount → ℂ) {D : ℝ}
    (hfeas : ∃ cfg₀ : ActiveConfig g, minSpacingFeasible g D cfg₀) :
    ∃ cfgStar : ActiveConfig g, minSpacingFeasible g D cfgStar ∧
      ∀ cfg : ActiveConfig g, minSpacingFeasible g D cfg →
        configSNR bank avgSNR φ w cfg ≤ configSNR bank avgSNR φ w cfgStar := by
  let S : Set (ActiveConfig g) := {cfg : ActiveConfig g | minSpacingFeasible g D cfg}
  obtain ⟨cfg₀, hcfg₀⟩ := hfeas
  obtain ⟨cfgStar, hStarMem, hStarMax⟩ :=
    Set.exists_max_image S (configSNR bank avgSNR φ w) (Set.toFinite S) ⟨cfg₀, hcfg₀⟩
  exact ⟨cfgStar, hStarMem, fun cfg hcfg ↦ hStarMax cfg hcfg⟩

/-- Unconditional global spatial optimum existence whenever
$D \le \min(d_{\mathrm{H}}, d_{\mathrm{V}})$. -/
theorem exists_globalMax_P1_of_le_min {g : FrisGeometry} (bank : FullChannelBank g) (avgSNR : ℝ)
    (φ : Fin g.activeElements → ℝ) (w : Fin g.antCount → ℂ) {D : ℝ} (hD : D ≤ min g.dh g.dv) :
    ∃ cfgStar : ActiveConfig g, minSpacingFeasible g D cfgStar ∧
      ∀ cfg : ActiveConfig g, minSpacingFeasible g D cfg →
        configSNR bank avgSNR φ w cfg ≤ configSNR bank avgSNR φ w cfgStar :=
  exists_globalMax_P1 bank avgSNR φ w ⟨g.defaultActiveConfig, minSpacingFeasible_of_le_min g hD _⟩

namespace FrisGeometry

/-- **Conventional RIS baseline configuration**: places each of the $M$ active elements at the
center index $(\lfloor (N_v / M_v) / 2 \rfloor, \lfloor (N_h / M_h) / 2 \rfloor)$ of its
assigned subarea $\mathcal{S}_m$. -/
def conventionalRISConfig (g : FrisGeometry) : ActiveConfig g where
  select m :=
    (g.subareaEquiv m
      (⟨(g.nv / g.mv) / 2, Nat.div_lt_self g.block_height_pos (by decide)⟩,
       ⟨(g.nh / g.mh) / 2, Nat.div_lt_self g.block_width_pos (by decide)⟩)).1
  in_subarea m :=
    (g.subareaEquiv m
      (⟨(g.nv / g.mv) / 2, Nat.div_lt_self g.block_height_pos (by decide)⟩,
       ⟨(g.nh / g.mh) / 2, Nat.div_lt_self g.block_width_pos (by decide)⟩)).2

/-- Defining formula for `FrisGeometry.conventionalRISConfig`. -/
theorem conventionalRISConfig_def (g : FrisGeometry) (m : Fin g.activeElements) :
    g.conventionalRISConfig.select m =
      (g.subareaEquiv m
        (⟨(g.nv / g.mv) / 2, Nat.div_lt_self g.block_height_pos (by decide)⟩,
         ⟨(g.nh / g.mh) / 2, Nat.div_lt_self g.block_width_pos (by decide)⟩)).1 := by
  rw [conventionalRISConfig]

/-- Evaluation of `FrisGeometry.conventionalRISConfig` at an active element index. -/
@[simp]
theorem conventionalRISConfig_select (g : FrisGeometry) (m : Fin g.activeElements) :
    g.conventionalRISConfig.select m =
      (g.subareaEquiv m
        (⟨(g.nv / g.mv) / 2, Nat.div_lt_self g.block_height_pos (by decide)⟩,
         ⟨(g.nh / g.mh) / 2, Nat.div_lt_self g.block_width_pos (by decide)⟩)).1 :=
  g.conventionalRISConfig_def m

end FrisGeometry

/-- The Conventional RIS subarea-center baseline satisfies the minimum spacing constraint
whenever $D \le \min(d_{\mathrm{H}}, d_{\mathrm{V}})$. -/
theorem conventionalRISConfig_minSpacingFeasible (g : FrisGeometry) {D : ℝ}
    (hD : D ≤ min g.dh g.dv) :
    minSpacingFeasible g D g.conventionalRISConfig :=
  minSpacingFeasible_of_le_min g hD g.conventionalRISConfig

/-- **FRIS vs. Conventional RIS comparison**: any global spatial optimum $\mathcal{P}^\star$
achieves received SNR at least as large as the Conventional RIS subarea-center configuration. -/
theorem conventionalRIS_le_P1_opt {g : FrisGeometry} (bank : FullChannelBank g) (avgSNR : ℝ)
    (φ : Fin g.activeElements → ℝ) (w : Fin g.antCount → ℂ) {D : ℝ} (hD : D ≤ min g.dh g.dv)
    {cfgStar : ActiveConfig g}
    (hOpt : ∀ cfg : ActiveConfig g, minSpacingFeasible g D cfg →
      configSNR bank avgSNR φ w cfg ≤ configSNR bank avgSNR φ w cfgStar) :
    configSNR bank avgSNR φ w g.conventionalRISConfig ≤ configSNR bank avgSNR φ w cfgStar :=
  hOpt g.conventionalRISConfig (conventionalRISConfig_minSpacingFeasible g hD)

/-! ### 2. Q-Learning Update Rule and Algorithm 1 Sequential Greedy Selection -/

/-- Action-value table $Q : \mathrm{State} \times \mathrm{Action} \to \mathbb{R}$. -/
abbrev QTable (State Action : Type*) : Type _ :=
  State → Action → ℝ

/-- Defining formula for `QTable`. -/
theorem QTable_def (State Action : Type*) :
    QTable State Action = (State → Action → ℝ) :=
  rfl

/-- Extensionality for `QTable`. -/
theorem QTable.ext {State Action : Type*} {Q₁ Q₂ : QTable State Action}
    (h : ∀ s a, Q₁ s a = Q₂ s a) : Q₁ = Q₂ :=
  funext fun s ↦ funext fun a ↦ h s a

/-- One-step tabular Q-learning update rule
$Q_{t+1}(s, a) = Q_t(s, a) + \alpha \big[r + \delta \max_{a'} Q_t(s', a') - Q_t(s, a)\big]$. -/
def qUpdate {State Action : Type*} [Fintype Action] [Nonempty Action]
    (α δ r : ℝ) (s' : State) (Q : QTable State Action) (s : State) (a : Action) : ℝ :=
  Q s a + α * (r + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a') - Q s a)

/-- Defining formula for `qUpdate`. -/
theorem qUpdate_def {State Action : Type*} [Fintype Action] [Nonempty Action]
    (α δ r : ℝ) (s' : State) (Q : QTable State Action) (s : State) (a : Action) :
    qUpdate α δ r s' Q s a =
      Q s a + α * (r + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a') - Q s a) := by
  rw [qUpdate]

/-- Zero learning rate leaves the Q-table entry unchanged. -/
@[simp]
theorem qUpdate_zero_lr {State Action : Type*} [Fintype Action] [Nonempty Action]
    (δ r : ℝ) (s' : State) (Q : QTable State Action) (s : State) (a : Action) :
    qUpdate 0 δ r s' Q s a = Q s a := by
  rw [qUpdate_def]; ring

/-- Unit learning rate replaces the Q-table entry directly by the Bellman target. -/
@[simp]
theorem qUpdate_one_lr {State Action : Type*} [Fintype Action] [Nonempty Action]
    (δ r : ℝ) (s' : State) (Q : QTable State Action) (s : State) (a : Action) :
    qUpdate 1 δ r s' Q s a =
      r + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a') := by
  rw [qUpdate_def]; ring

/-- Convex-combination identity for `qUpdate`:
$Q_{t+1}(s, a) = (1 - \alpha) Q_t(s, a) + \alpha \big(r + \delta \max_{a'} Q_t(s', a')\big)$. -/
theorem qUpdate_eq_convex {State Action : Type*} [Fintype Action] [Nonempty Action]
    (α δ r : ℝ) (s' : State) (Q : QTable State Action) (s : State) (a : Action) :
    qUpdate α δ r s' Q s a =
      (1 - α) * Q s a + α * (r + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a')) := by
  rw [qUpdate_def]; ring

/-- Interval preservation for `qUpdate`: for $\alpha \in [0, 1]$, if both $Q_t(s, a)$ and the
Bellman target lie in $[L, U]$, then $Q_{t+1}(s, a) \in [L, U]$. -/
theorem qUpdate_mem_Icc {State Action : Type*} [Fintype Action] [Nonempty Action]
    {α δ r L U : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {s' : State} {Q : QTable State Action} {s : State} {a : Action}
    (hQL : L ≤ Q s a) (hQU : Q s a ≤ U)
    (hTL : L ≤ r + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))
    (hTU : r + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a') ≤ U) :
    L ≤ qUpdate α δ r s' Q s a ∧ qUpdate α δ r s' Q s a ≤ U := by
  rw [qUpdate_eq_convex]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  constructor
  · calc L = (1 - α) * L + α * L := by ring
      _ ≤ (1 - α) * Q s a +
            α * (r + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a')) :=
          add_le_add (mul_le_mul_of_nonneg_left hQL h1α) (mul_le_mul_of_nonneg_left hTL hα0)
  · calc (1 - α) * Q s a +
            α * (r + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q s' a'))
        ≤ (1 - α) * U + α * U :=
          add_le_add (mul_le_mul_of_nonneg_left hQU h1α) (mul_le_mul_of_nonneg_left hTU hα0)
      _ = U := by ring

/-- Synchronous Bellman optimality operator
$(\mathcal{T} Q)(s, a) = r(s, a) + \delta \max_{a'} Q(s'(s, a), a')$. -/
def bellmanOp {State Action : Type*} [Fintype Action] [Nonempty Action]
    (nextState : State → Action → State) (reward : State → Action → ℝ)
    (δ : ℝ) (Q : QTable State Action) (s : State) (a : Action) : ℝ :=
  reward s a + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (nextState s a) a')

/-- Defining formula for `bellmanOp`. -/
theorem bellmanOp_def {State Action : Type*} [Fintype Action] [Nonempty Action]
    (nextState : State → Action → State) (reward : State → Action → ℝ)
    (δ : ℝ) (Q : QTable State Action) (s : State) (a : Action) :
    bellmanOp nextState reward δ Q s a =
      reward s a + δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (nextState s a) a') := by
  rw [bellmanOp]

/-- Zero discount factor reduces the Bellman operator to the immediate reward. -/
@[simp]
theorem bellmanOp_zero_discount {State Action : Type*} [Fintype Action] [Nonempty Action]
    (nextState : State → Action → State) (reward : State → Action → ℝ)
    (Q : QTable State Action) (s : State) (a : Action) :
    bellmanOp nextState reward 0 Q s a = reward s a := by
  rw [bellmanOp_def]; ring

/-- Supremum-norm distance $\|Q_1 - Q_2\|_\infty = \max_{s, a} |Q_1(s, a) - Q_2(s, a)|$ between
two finite state-action Q-tables. -/
def qSupDist {State Action : Type*} [Fintype State] [Fintype Action]
    [Nonempty State] [Nonempty Action] (Q₁ Q₂ : QTable State Action) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : State × Action ↦ |Q₁ p.1 p.2 - Q₂ p.1 p.2|)

/-- Defining formula for `qSupDist`. -/
theorem qSupDist_def {State Action : Type*} [Fintype State] [Fintype Action]
    [Nonempty State] [Nonempty Action] (Q₁ Q₂ : QTable State Action) :
    qSupDist Q₁ Q₂ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : State × Action ↦ |Q₁ p.1 p.2 - Q₂ p.1 p.2|) := by
  rw [qSupDist]

/-- Entrywise difference is bounded by `qSupDist`. -/
theorem abs_sub_le_qSupDist {State Action : Type*} [Fintype State] [Fintype Action]
    [Nonempty State] [Nonempty Action] (Q₁ Q₂ : QTable State Action) (s : State) (a : Action) :
    |Q₁ s a - Q₂ s a| ≤ qSupDist Q₁ Q₂ := by
  rw [qSupDist_def]
  exact Finset.le_sup' (f := fun p : State × Action ↦ |Q₁ p.1 p.2 - Q₂ p.1 p.2|)
    (Finset.mem_univ (s, a))

/-- `qSupDist` is nonnegative. -/
theorem qSupDist_nonneg {State Action : Type*} [Fintype State] [Fintype Action]
    [Nonempty State] [Nonempty Action] (Q₁ Q₂ : QTable State Action) :
    0 ≤ qSupDist Q₁ Q₂ :=
  (abs_nonneg _).trans (abs_sub_le_qSupDist Q₁ Q₂ (Classical.arbitrary _) (Classical.arbitrary _))

/-- `qSupDist` from a Q-table to itself vanishes. -/
@[simp]
theorem qSupDist_self {State Action : Type*} [Fintype State] [Fintype Action]
    [Nonempty State] [Nonempty Action] (Q : QTable State Action) :
    qSupDist Q Q = 0 := by
  rw [qSupDist_def]
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ by simp) ?_
  exact (abs_nonneg _).trans
    (Finset.le_sup' (f := fun p : State × Action ↦ |Q p.1 p.2 - Q p.1 p.2|)
      (Finset.mem_univ (Classical.arbitrary State, Classical.arbitrary Action)))

/-- `qSupDist` vanishes if and only if the two Q-tables are identical. -/
theorem qSupDist_eq_zero_iff {State Action : Type*} [Fintype State] [Fintype Action]
    [Nonempty State] [Nonempty Action] (Q₁ Q₂ : QTable State Action) :
    qSupDist Q₁ Q₂ = 0 ↔ Q₁ = Q₂ := by
  constructor
  · intro h
    ext s a
    have hle := abs_sub_le_qSupDist Q₁ Q₂ s a
    rw [h] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · rintro rfl; exact qSupDist_self Q₁

private lemma abs_sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs (fun i ↦ |f i - g i|) := by
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine Finset.sup'_le _ _ fun i hi ↦ ?_
    have h1 : g i ≤ f i + |f i - g i| := by
      have hab : -(f i - g i) ≤ |f i - g i| := neg_le_abs (f i - g i)
      linarith
    exact h1.trans (add_le_add (Finset.le_sup' f hi) (Finset.le_sup' (fun j ↦ |f j - g j|) hi))
  · rw [sub_le_iff_le_add']
    refine Finset.sup'_le _ _ fun i hi ↦ ?_
    have h1 : f i ≤ g i + |f i - g i| := by
      have hab : f i - g i ≤ |f i - g i| := le_abs_self (f i - g i)
      linarith
    exact h1.trans (add_le_add (Finset.le_sup' g hi) (Finset.le_sup' (fun j ↦ |f j - g j|) hi))

/-- **Bellman contraction property**: for $0 \le \delta$, the synchronous Bellman optimality
operator is $\delta$-Lipschitz in the supremum norm. -/
theorem qSupDist_bellmanOp_le {State Action : Type*} [Fintype State] [Fintype Action]
    [Nonempty State] [Nonempty Action] (nextState : State → Action → State)
    (reward : State → Action → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (Q₁ Q₂ : QTable State Action) :
    qSupDist (bellmanOp nextState reward δ Q₁) (bellmanOp nextState reward δ Q₂) ≤
      δ * qSupDist Q₁ Q₂ := by
  rw [qSupDist_def]
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  rw [bellmanOp_def, bellmanOp_def]
  have hdiff :
      (reward p.1 p.2 +
        δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (nextState p.1 p.2) a')) -
      (reward p.1 p.2 +
        δ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (nextState p.1 p.2) a')) =
      δ * (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₁ (nextState p.1 p.2) a') -
           Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q₂ (nextState p.1 p.2) a')) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg hδ]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  refine (abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _).trans ?_
  refine Finset.sup'_le _ _ fun a' _ ↦ ?_
  exact abs_sub_le_qSupDist Q₁ Q₂ (nextState p.1 p.2) a'

/-- **Uniqueness of the Bellman fixed point**: for $0 \le \delta < 1$, any two fixed points of
`bellmanOp` are equal. -/
theorem bellmanOp_fixedPoint_unique {State Action : Type*} [Finite State] [Fintype Action]
    [Nonempty State] [Nonempty Action] (nextState : State → Action → State)
    (reward : State → Action → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {Q₁ Q₂ : QTable State Action}
    (hQ₁ : bellmanOp nextState reward δ Q₁ = Q₁)
    (hQ₂ : bellmanOp nextState reward δ Q₂ = Q₂) :
    Q₁ = Q₂ := by
  have hFin : Fintype State := Fintype.ofFinite State
  let d : ℝ := @qSupDist State Action hFin _ _ _ Q₁ Q₂
  have hcontr : d ≤ δ * d := by
    calc d
        = @qSupDist State Action hFin _ _ _
            (bellmanOp nextState reward δ Q₁) (bellmanOp nextState reward δ Q₂) := by
          rw [hQ₁, hQ₂]
      _ ≤ δ * d :=
          @qSupDist_bellmanOp_le State Action hFin _ _ _ nextState reward δ hδ0 Q₁ Q₂
  have hnonneg : 0 ≤ d := @qSupDist_nonneg State Action hFin _ _ _ Q₁ Q₂
  have hzero : d = 0 := by
    rcases eq_or_lt_of_le hnonneg with hd0 | hdpos
    · exact hd0.symm
    · have hlt : δ * d < 1 * d := mul_lt_mul_of_pos_right hδ1 hdpos
      linarith
  exact (@qSupDist_eq_zero_iff State Action hFin _ _ _ Q₁ Q₂).mp hzero

/-- Candidate indices in subarea $\mathcal{S}_m$ maintaining minimum distance at least $D$ from
all previously selected candidates `prev : Fin k → Fin g.totalCandidates`. -/
def greedyFeasibleSet (g : FrisGeometry) (D : ℝ) {k : ℕ}
    (prev : Fin k → Fin g.totalCandidates) (m : Fin g.activeElements) :
    Finset (Fin g.totalCandidates) := by
  classical
  exact Finset.univ.filter fun c ↦
    c ∈ g.subareaOf m ∧ ∀ j : Fin k, D ≤ dist (g.presetCoord c) (g.presetCoord (prev j))

/-- Defining formula for `greedyFeasibleSet`. -/
theorem greedyFeasibleSet_def (g : FrisGeometry) (D : ℝ) {k : ℕ}
    (prev : Fin k → Fin g.totalCandidates) (m : Fin g.activeElements) :
    greedyFeasibleSet g D prev m =
      @Finset.filter (Fin g.totalCandidates)
        (fun c ↦ c ∈ g.subareaOf m ∧
          ∀ j : Fin k, D ≤ dist (g.presetCoord c) (g.presetCoord (prev j)))
        (Classical.decPred _) Finset.univ := by
  classical
  rw [greedyFeasibleSet]
  congr

/-- Membership characterization for `greedyFeasibleSet`. -/
@[simp]
theorem mem_greedyFeasibleSet (g : FrisGeometry) (D : ℝ) {k : ℕ}
    (prev : Fin k → Fin g.totalCandidates) (m : Fin g.activeElements)
    (c : Fin g.totalCandidates) :
    c ∈ greedyFeasibleSet g D prev m ↔
      c ∈ g.subareaOf m ∧ ∀ j : Fin k, D ≤ dist (g.presetCoord c) (g.presetCoord (prev j)) := by
  classical
  rw [greedyFeasibleSet]
  simp

/-- Prefix selection of the first $k \le M$ active elements in the sequential greedy stage. -/
def greedyPrefix (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ) :
    (k : ℕ) → k ≤ g.activeElements → (Fin k → Fin g.totalCandidates)
  | 0, _ => Fin.elim0
  | k + 1, hk => by
      classical
      let prev := greedyPrefix g D score k (Nat.le_of_succ_le hk)
      let m : Fin g.activeElements := ⟨k, hk⟩
      let feas := greedyFeasibleSet g D prev m
      let chosen : Fin g.totalCandidates :=
        if hfeas : feas.Nonempty then
          Classical.choose (Finset.exists_max_image feas (score m) hfeas)
        else
          g.defaultActiveConfig.select m
      exact Fin.snoc prev chosen

/-- Base-case evaluation of `greedyPrefix`. -/
@[simp]
theorem greedyPrefix_zero (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ)
    (hk : 0 ≤ g.activeElements) :
    greedyPrefix g D score 0 hk = Fin.elim0 := by
  rw [greedyPrefix]

/-- Recursive step evaluation of `greedyPrefix`. -/
@[simp]
theorem greedyPrefix_succ (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ)
    (k : ℕ) (hk : k + 1 ≤ g.activeElements) :
    greedyPrefix g D score (k + 1) hk =
      Fin.snoc (greedyPrefix g D score k (Nat.le_of_succ_le hk))
        (let m : Fin g.activeElements := ⟨k, hk⟩
         let feas := greedyFeasibleSet g D (greedyPrefix g D score k (Nat.le_of_succ_le hk)) m
         if hfeas : feas.Nonempty then
           Classical.choose (Finset.exists_max_image feas (score m) hfeas)
         else
           g.defaultActiveConfig.select m) := by
  classical
  rw [greedyPrefix]

private lemma greedyPrefix_in_subarea (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ g.activeElements) (i : Fin k),
      greedyPrefix g D score k hk i ∈ g.subareaOf ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i => by
      refine Fin.lastCases ?_ ?_ i
      · simp only [greedyPrefix_succ, Fin.snoc_last]
        let prev := greedyPrefix g D score k (Nat.le_of_succ_le hk)
        let m : Fin g.activeElements := ⟨k, hk⟩
        let feas := greedyFeasibleSet g D prev m
        have hm_eq : (⟨(Fin.last k).1, Nat.lt_of_lt_of_le (Fin.last k).2 hk⟩ :
            Fin g.activeElements) = m := rfl
        rw [hm_eq]
        split_ifs with hfeas
        · exact ((mem_greedyFeasibleSet g D prev m _).mp
            (Classical.choose_spec (Finset.exists_max_image feas (score m) hfeas)).1).1
        · exact g.defaultActiveConfig.in_subarea m
      · intro j
        simp only [greedyPrefix_succ, Fin.snoc_castSucc]
        exact greedyPrefix_in_subarea g D score k (Nat.le_of_succ_le hk) j

private lemma greedyPrefix_cast_le (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ) :
    ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ g.activeElements) (hk₂ : k₂ ≤ g.activeElements)
      (hk₁₂ : k₁ ≤ k₂) (i : Fin k₁),
      greedyPrefix g D score k₂ hk₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk₁₂⟩ =
        greedyPrefix g D score k₁ hk₁ i
  | 0, _, _, _, _, i => Fin.elim0 i
  | k₁ + 1, 0, _, _, hk₁₂, _ => by omega
  | k₁ + 1, k₂ + 1, hk₁, hk₂, hk₁₂, i => by
      rcases eq_or_lt_of_le hk₁₂ with heq | hlt
      · have hk_eq : k₁ = k₂ := Nat.succ.inj heq
        subst hk_eq
        rfl
      · have hle : k₁ + 1 ≤ k₂ := Nat.lt_succ_iff.mp hlt
        let i' : Fin k₂ := ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩
        have hidx : (⟨i.1, Nat.lt_of_lt_of_le i.2 hk₁₂⟩ : Fin (k₂ + 1)) = i'.castSucc := rfl
        rw [hidx, greedyPrefix_succ, Fin.snoc_castSucc]
        exact greedyPrefix_cast_le g D score hk₁ (Nat.le_of_succ_le hk₂) hle i

/-- Sequential greedy candidate selection across subareas $m = 0, \dots, M - 1$. -/
def greedySelectConfig (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ)
    (m : Fin g.activeElements) : Fin g.totalCandidates :=
  greedyPrefix g D score g.activeElements le_rfl m

/-- Defining formula for `greedySelectConfig`. -/
theorem greedySelectConfig_def (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ)
    (m : Fin g.activeElements) :
    greedySelectConfig g D score m = greedyPrefix g D score g.activeElements le_rfl m := by
  rw [greedySelectConfig]

/-- Entrywise evaluation of `greedySelectConfig`. -/
@[simp]
theorem greedySelectConfig_apply (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ)
    (m : Fin g.activeElements) :
    greedySelectConfig g D score m = greedyPrefix g D score g.activeElements le_rfl m :=
  greedySelectConfig_def g D score m

/-- Every candidate chosen by `greedySelectConfig` belongs to its designated subarea
$\mathcal{S}_m$. -/
theorem greedySelectConfig_is_activeConfig (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ)
    (m : Fin g.activeElements) :
    greedySelectConfig g D score m ∈ g.subareaOf m := by
  rw [greedySelectConfig_def]
  have h := greedyPrefix_in_subarea g D score g.activeElements le_rfl m
  simpa using h

/-- Bundled `ActiveConfig` produced by sequential greedy subarea selection. -/
def greedyActiveConfig (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ) : ActiveConfig g where
  select := greedySelectConfig g D score
  in_subarea := greedySelectConfig_is_activeConfig g D score

/-- Defining formula for `greedyActiveConfig`. -/
theorem greedyActiveConfig_def (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ) :
    greedyActiveConfig g D score =
      { select := greedySelectConfig g D score
        in_subarea := greedySelectConfig_is_activeConfig g D score } := by
  rw [greedyActiveConfig]

/-- Evaluation of `greedyActiveConfig` at an active element index. -/
@[simp]
theorem greedyActiveConfig_select (g : FrisGeometry) (D : ℝ)
    (score : Fin g.activeElements → Fin g.totalCandidates → ℝ)
    (m : Fin g.activeElements) :
    (greedyActiveConfig g D score).select m = greedySelectConfig g D score m := by
  rw [greedyActiveConfig_def]

/-- **Feasibility and exact subarea score optimality of sequential greedy selection**:
whenever $D \le \min(d_{\mathrm{H}}, d_{\mathrm{V}})$, `greedyActiveConfig g D score` satisfies
the minimum inter-element spacing constraint AND achieves the exact subarea maximum of `score m`
in every subarea $\mathcal{S}_m$. -/
theorem greedyActiveConfig_minSpacingFeasible (g : FrisGeometry) {D : ℝ}
    (hD : D ≤ min g.dh g.dv) (score : Fin g.activeElements → Fin g.totalCandidates → ℝ) :
    minSpacingFeasible g D (greedyActiveConfig g D score) ∧
      ∀ (m : Fin g.activeElements) (c : Fin g.totalCandidates),
        c ∈ g.subareaOf m → score m c ≤ score m ((greedyActiveConfig g D score).select m) := by
  refine ⟨minSpacingFeasible_of_le_min g hD _, fun m c hc ↦ ?_⟩
  rw [greedyActiveConfig_select, greedySelectConfig_def]
  have hm_eq : m = (⟨(Fin.last m.1).1, Nat.lt_of_lt_of_le (Fin.last m.1).2 m.2⟩ :
      Fin g.activeElements) := by ext; rfl
  have hprefix :
      greedyPrefix g D score g.activeElements le_rfl m =
        greedyPrefix g D score (m.1 + 1) m.2 (Fin.last m.1) := by
    conv_lhs => rw [hm_eq]
    exact greedyPrefix_cast_le g D score m.2 le_rfl m.2 (Fin.last m.1)
  rw [hprefix, greedyPrefix_succ, Fin.snoc_last]
  let prev := greedyPrefix g D score m.1 (Nat.le_of_succ_le m.2)
  let m' : Fin g.activeElements := ⟨m.1, m.2⟩
  let feas := greedyFeasibleSet g D prev m'
  have hc_feas : c ∈ feas := by
    rw [mem_greedyFeasibleSet]
    refine ⟨hc, fun j ↦ ?_⟩
    have hj_sub : prev j ∈ g.subareaOf ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le m.2)⟩ :=
      greedyPrefix_in_subarea g D score m.1 (Nat.le_of_succ_le m.2) j
    have hm_ne : m' ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le m.2)⟩ := by
      intro heq
      have hval : m.1 = j.1 := congrArg Fin.val heq
      omega
    have hc_ne : c ≠ prev j := by
      intro heq
      exact Set.disjoint_left.mp (g.subareaOf_disjoint hm_ne) hc (heq ▸ hj_sub)
    exact hD.trans (dist_presetCoord_ge_min g hc_ne)
  have hfeas : feas.Nonempty := ⟨c, hc_feas⟩
  change score m c ≤
    score m (if h : feas.Nonempty then
      Classical.choose (Finset.exists_max_image feas (score m') h)
    else g.defaultActiveConfig.select m')
  have hm'_eq : m' = m := by ext; rfl
  split_ifs
  have hmax := (Classical.choose_spec (Finset.exists_max_image feas (score m') hfeas)).2 c hc_feas
  simpa only [hm'_eq] using hmax

/-! ### 3. Problem (P2), Closed-Form MRT Beamforming, and Algorithm 2 Convergence -/

/-- Cascaded row vector $\mathbf{h}_{\mathrm{eff}} = \mathbf{h}_{2,i}^{\mathrm{H}}
\mathbf{\Psi}_{(\mathcal{P})} \mathbf{G}_{(\mathcal{P})} \in \mathbb{C}^{1 \times L}$ with
$l$-th entry $\sum_{m=1}^M h_{2,i,m}^* e^{j\phi_m} G_{m,l}$. -/
def cascadedRowVec {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) : Fin L → ℂ :=
  fun l ↦ ∑ m : Fin M, star (h2 m) * Complex.exp (Complex.I * (φ m : ℂ)) * G m l

/-- Defining formula for `cascadedRowVec`. -/
theorem cascadedRowVec_def {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) :
    cascadedRowVec h2 φ G =
      fun l ↦ ∑ m : Fin M, star (h2 m) * Complex.exp (Complex.I * (φ m : ℂ)) * G m l := by
  ext l
  rw [cascadedRowVec]

/-- Entrywise evaluation of `cascadedRowVec`. -/
@[simp]
theorem cascadedRowVec_apply {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (l : Fin L) :
    cascadedRowVec h2 φ G l =
      ∑ m : Fin M, star (h2 m) * Complex.exp (Complex.I * (φ m : ℂ)) * G m l := by
  rw [cascadedRowVec_def]

/-- Zero receiver channel yields zero cascaded row vector. -/
@[simp]
theorem cascadedRowVec_zero_left {M L : ℕ} (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) :
    cascadedRowVec 0 φ G = 0 := by
  ext l; simp [cascadedRowVec_apply]

/-- Zero transmitter-to-FRIS channel matrix yields zero cascaded row vector. -/
@[simp]
theorem cascadedRowVec_zero_mat {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ) :
    cascadedRowVec h2 φ (0 : Matrix (Fin M) (Fin L) ℂ) = 0 := by
  ext l; simp [cascadedRowVec_apply]

/-- Bilinear row-column expansion of the end-to-end effective channel:
$\mathbf{h}_{2,i}^{\mathrm{H}} \mathbf{\Psi}_{(\mathcal{P})} \mathbf{G}_{(\mathcal{P})} \mathbf{w}
= \sum_{l=1}^L (\mathbf{h}_{2,i}^{\mathrm{H}} \mathbf{\Psi}_{(\mathcal{P})}
\mathbf{G}_{(\mathcal{P})})_l w_l$. -/
theorem effectiveChannel_eq_sum_cascadedRowVec {M L : ℕ} (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h2 φ G w = ∑ l : Fin L, cascadedRowVec h2 φ G l * w l := by
  rw [effectiveChannel_def]
  simp only [cascadedRowVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Transmit power constraint $\|\mathbf{w}\|_2^2 \le P_{\max}$ for joint phase-shift and
beamforming optimization. -/
def powerFeasible {L : ℕ} (Pmax : ℝ) (w : Fin L → ℂ) : Prop :=
  ‖WithLp.toLp 2 w‖ ^ 2 ≤ Pmax

/-- Defining formula for `powerFeasible`. -/
theorem powerFeasible_def {L : ℕ} (Pmax : ℝ) (w : Fin L → ℂ) :
    powerFeasible Pmax w ↔ ‖WithLp.toLp 2 w‖ ^ 2 ≤ Pmax := by
  rw [powerFeasible]

/-- The zero beamformer is power-feasible if and only if $0 \le P_{\max}$. -/
@[simp]
theorem powerFeasible_zero {L : ℕ} (Pmax : ℝ) :
    powerFeasible Pmax (0 : Fin L → ℂ) ↔ 0 ≤ Pmax := by
  rw [powerFeasible_def]
  have hzero : WithLp.toLp 2 (0 : Fin L → ℂ) = 0 := rfl
  rw [hzero, norm_zero]
  norm_num

/-- Closed-form maximum ratio transmission (MRT) transmit beamformer
$\mathbf{w}_{\mathrm{MRT}} = \sqrt{P_{\max}}\,
\frac{(\mathbf{h}_{2,i}^{\mathrm{H}}\mathbf{\Psi}\mathbf{G})^{\mathrm{H}}}
{\|\mathbf{h}_{2,i}^{\mathrm{H}}\mathbf{\Psi}\mathbf{G}\|}$
(and $\mathbf{0}$ when the cascaded channel row vanishes). -/
def mrtBeamformer {M L : ℕ} (Pmax : ℝ) (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) : Fin L → ℂ :=
  let hEff := cascadedRowVec h2 φ G
  if ‖WithLp.toLp 2 hEff‖ = 0 then 0
  else ((Real.sqrt Pmax / ‖WithLp.toLp 2 hEff‖ : ℝ) : ℂ) • star hEff

/-- Defining formula for `mrtBeamformer`. -/
theorem mrtBeamformer_def {M L : ℕ} (Pmax : ℝ) (h2 : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) :
    mrtBeamformer Pmax h2 φ G =
      let hEff := cascadedRowVec h2 φ G
      if ‖WithLp.toLp 2 hEff‖ = 0 then 0
      else ((Real.sqrt Pmax / ‖WithLp.toLp 2 hEff‖ : ℝ) : ℂ) • star hEff := by
  rw [mrtBeamformer]

/-- Zero receiver channel yields zero MRT beamformer. -/
@[simp]
theorem mrtBeamformer_zero_left {M L : ℕ} (Pmax : ℝ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) :
    mrtBeamformer Pmax 0 φ G = 0 := by
  rw [mrtBeamformer_def]
  dsimp only
  rw [cascadedRowVec_zero_left]
  have hzero : WithLp.toLp 2 (0 : Fin L → ℂ) = 0 := rfl
  simp [hzero]

/-- Zero transmitter-to-FRIS channel matrix yields zero MRT beamformer. -/
@[simp]
theorem mrtBeamformer_zero_mat {M L : ℕ} (Pmax : ℝ) (h2 : Fin M → ℂ) (φ : Fin M → ℝ) :
    mrtBeamformer Pmax h2 φ (0 : Matrix (Fin M) (Fin L) ℂ) = 0 := by
  rw [mrtBeamformer_def]
  dsimp only
  rw [cascadedRowVec_zero_mat]
  have hzero : WithLp.toLp 2 (0 : Fin L → ℂ) = 0 := rfl
  simp [hzero]

private lemma norm_toLp_star {L : ℕ} (v : Fin L → ℂ) :
    ‖WithLp.toLp 2 (star v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖WithLp.toLp 2 (star v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Pi.star_apply, norm_star]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The closed-form MRT beamformer satisfies the transmit power constraint
$\|\mathbf{w}_{\mathrm{MRT}}\|_2^2 \le P_{\max}$ for every $P_{\max} \ge 0$. -/
theorem mrtBeamformer_powerFeasible {M L : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (h2 : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) :
    powerFeasible Pmax (mrtBeamformer Pmax h2 φ G) := by
  rw [powerFeasible_def, mrtBeamformer_def]
  dsimp only
  set hEff := cascadedRowVec h2 φ G
  split_ifs with hn
  · have hzero : WithLp.toLp 2 (0 : Fin L → ℂ) = 0 := rfl
    rw [hzero, norm_zero, zero_pow (by decide)]
    exact hP
  · have hsmul :
        WithLp.toLp 2 (((Real.sqrt Pmax / ‖WithLp.toLp 2 hEff‖ : ℝ) : ℂ) • star hEff) =
          ((Real.sqrt Pmax / ‖WithLp.toLp 2 hEff‖ : ℝ) : ℂ) • WithLp.toLp 2 (star hEff) := rfl
    rw [hsmul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg Pmax) (norm_nonneg _)),
      norm_toLp_star, div_mul_cancel₀ _ hn, Real.sq_sqrt hP]

private lemma norm_sum_mul_le_norm_mul_norm {L : ℕ} (u v : Fin L → ℂ) :
    ‖∑ l : Fin L, u l * v l‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  let uVec : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 (star u)
  let vVec : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 v
  have hinner : @inner ℂ (EuclideanSpace ℂ (Fin L)) _ uVec vVec = ∑ l : Fin L, u l * v l := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [uVec, vVec, RCLike.inner_apply, mul_comm]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) uVec vVec
  rw [hinner] at hcs
  have hunorm : ‖uVec‖ = ‖WithLp.toLp 2 u‖ := norm_toLp_star u
  rwa [hunorm] at hcs

/-- Cauchy--Schwarz upper bound on the cascaded channel amplitude for any power-feasible
transmit beamformer $\|\mathbf{w}\|_2^2 \le P_{\max}$. -/
theorem norm_effectiveChannel_le_of_powerFeasible {M L : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (h2 : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) {w : Fin L → ℂ}
    (hw : powerFeasible Pmax w) :
    ‖effectiveChannel h2 φ G w‖ ≤
      Real.sqrt Pmax * ‖WithLp.toLp 2 (cascadedRowVec h2 φ G)‖ := by
  rw [effectiveChannel_eq_sum_cascadedRowVec]
  have hcs := norm_sum_mul_le_norm_mul_norm (cascadedRowVec h2 φ G) w
  have hw_norm : ‖WithLp.toLp 2 w‖ ≤ Real.sqrt Pmax := by
    rw [powerFeasible_def] at hw
    exact (Real.le_sqrt (norm_nonneg _) hP).mpr hw
  calc ‖∑ l : Fin L, cascadedRowVec h2 φ G l * w l‖
      ≤ ‖WithLp.toLp 2 (cascadedRowVec h2 φ G)‖ * ‖WithLp.toLp 2 w‖ := hcs
    _ ≤ ‖WithLp.toLp 2 (cascadedRowVec h2 φ G)‖ * Real.sqrt Pmax :=
        mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
    _ = Real.sqrt Pmax * ‖WithLp.toLp 2 (cascadedRowVec h2 φ G)‖ := mul_comm _ _

/-- Exact effective channel value achieved by `mrtBeamformer`. -/
theorem effectiveChannel_mrtBeamformer_eq_ofReal {M L : ℕ} (Pmax : ℝ) (h2 : Fin M → ℂ)
    (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) :
    effectiveChannel h2 φ G (mrtBeamformer Pmax h2 φ G) =
      ((Real.sqrt Pmax * ‖WithLp.toLp 2 (cascadedRowVec h2 φ G)‖ : ℝ) : ℂ) := by
  rw [effectiveChannel_eq_sum_cascadedRowVec, mrtBeamformer_def]
  dsimp only
  set hEff := cascadedRowVec h2 φ G
  split_ifs with hn
  · simp [hn]
  · simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul]
    have hfactor :
        (∑ l : Fin L, hEff l * (((Real.sqrt Pmax / ‖WithLp.toLp 2 hEff‖ : ℝ) : ℂ) *
          star (hEff l))) =
        ((Real.sqrt Pmax / ‖WithLp.toLp 2 hEff‖ : ℝ) : ℂ) *
          ∑ l : Fin L, hEff l * star (hEff l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hsum_sq : (∑ l : Fin L, hEff l * star (hEff l)) =
        ((‖WithLp.toLp 2 hEff‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hfactor, hsum_sq, ← Complex.ofReal_mul]
    congr 1
    field_simp [hn]

/-- Exact cascaded channel amplitude achieved by `mrtBeamformer` for $P_{\max} \ge 0$. -/
theorem norm_effectiveChannel_mrtBeamformer {M L : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax)
    (h2 : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) :
    ‖effectiveChannel h2 φ G (mrtBeamformer Pmax h2 φ G)‖ =
      Real.sqrt Pmax * ‖WithLp.toLp 2 (cascadedRowVec h2 φ G)‖ := by
  rw [effectiveChannel_mrtBeamformer_eq_ofReal]
  rcases eq_or_lt_of_le hP with rfl | hPpos
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (Real.sqrt_pos.mpr hPpos).le (norm_nonneg _)

/-- **Global optimality of MRT beamforming for fixed phase shifts**: for any $P_{\max} \ge 0$,
$\overline{\gamma} \ge 0$, and power-feasible beamformer $\mathbf{w}$, `mrtBeamformer` maximizes
the received SNR. -/
theorem receivedSNR_le_mrtBeamformer {M L : ℕ} {avgSNR Pmax : ℝ} (hsnr : 0 ≤ avgSNR)
    (hP : 0 ≤ Pmax) (h2 : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ)
    {w : Fin L → ℂ} (hw : powerFeasible Pmax w) :
    receivedSNR avgSNR h2 φ G w ≤ receivedSNR avgSNR h2 φ G (mrtBeamformer Pmax h2 φ G) := by
  rw [receivedSNR_def, receivedSNR_def, norm_effectiveChannel_mrtBeamformer hP]
  refine mul_le_mul_of_nonneg_left ?_ hsnr
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_effectiveChannel_le_of_powerFeasible hP h2 φ G hw) 2

/-- **Principal-interval phase equivalence**: every phase vector $\bm{\phi} \in \mathbb{R}^M$
admits a representative $\tilde{\bm{\phi}} \in [0, 2\pi)^M$ yielding the exact same reflection
matrix, effective channel, and received SNR. -/
theorem exists_phase_Ico_two_pi_eq {M L : ℕ} (avgSNR : ℝ) (h2 : Fin M → ℂ)
    (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    ∃ φ' : Fin M → ℝ, (∀ m : Fin M, 0 ≤ φ' m ∧ φ' m < 2 * Real.pi) ∧
      phaseShiftMatrix φ' = phaseShiftMatrix φ ∧
      effectiveChannel h2 φ' G w = effectiveChannel h2 φ G w ∧
      receivedSNR avgSNR h2 φ' G w = receivedSNR avgSNR h2 φ G w := by
  choose n hn using fun m : Fin M ↦ existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (φ m) 0
  let φ' : Fin M → ℝ := fun m ↦ φ m + n m • (2 * Real.pi)
  have hmem : ∀ m : Fin M, 0 ≤ φ' m ∧ φ' m < 2 * Real.pi := by
    intro m
    have hm := (hn m).1
    rw [zero_add] at hm
    exact hm
  have hexp : ∀ m : Fin M,
      Complex.exp (Complex.I * (φ' m : ℂ)) = Complex.exp (Complex.I * (φ m : ℂ)) := by
    intro m
    have heq : Complex.I * (φ' m : ℂ) =
        Complex.I * (φ m : ℂ) + (n m : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [φ', zsmul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_ofNat]
      ring
    rw [heq]
    exact (Complex.exp_periodic.int_mul (n m)) (Complex.I * (φ m : ℂ))
  have hmat : phaseShiftMatrix φ' = phaseShiftMatrix φ := by
    rw [phaseShiftMatrix_def, phaseShiftMatrix_def]
    congr 1
    exact funext hexp
  have heff : effectiveChannel h2 φ' G w = effectiveChannel h2 φ G w := by
    rw [effectiveChannel_eq_dotProduct, effectiveChannel_eq_dotProduct, hmat]
  have hsnr : receivedSNR avgSNR h2 φ' G w = receivedSNR avgSNR h2 φ G w := by
    rw [receivedSNR_def, receivedSNR_def, heff]
  exact ⟨φ', hmem, hmat, heff, hsnr⟩

/-- Uniform initial transmit beamformer $\mathbf{w}^{(1)} = \sqrt{P_{\max} / L}\,\mathbf{1}_L$
for alternating phase-shift and beamforming optimization. -/
def initUniformBeamformer (Pmax : ℝ) (L : ℕ) : Fin L → ℂ :=
  fun _ ↦ ((Real.sqrt (Pmax / (L : ℝ)) : ℝ) : ℂ)

/-- Defining formula for `initUniformBeamformer`. -/
theorem initUniformBeamformer_def (Pmax : ℝ) (L : ℕ) :
    initUniformBeamformer Pmax L = fun _ ↦ ((Real.sqrt (Pmax / (L : ℝ)) : ℝ) : ℂ) := by
  ext l
  rw [initUniformBeamformer]

/-- Entrywise evaluation of `initUniformBeamformer`. -/
@[simp]
theorem initUniformBeamformer_apply (Pmax : ℝ) (L : ℕ) (l : Fin L) :
    initUniformBeamformer Pmax L l = ((Real.sqrt (Pmax / (L : ℝ)) : ℝ) : ℂ) := by
  rw [initUniformBeamformer_def]

/-- Squared Euclidean norm of `initUniformBeamformer Pmax L` equals $P_{\max}$ for $P_{\max} \ge 0$
and $L > 0$. -/
theorem initUniformBeamformer_norm_sq {Pmax : ℝ} (hP : 0 ≤ Pmax) {L : ℕ} (hL : 0 < L) :
    ‖WithLp.toLp 2 (initUniformBeamformer Pmax L)‖ ^ 2 = Pmax := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [initUniformBeamformer_apply, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hP (Nat.cast_nonneg L)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  field_simp [hL_ne]

/-- The uniform initial beamformer is power-feasible for every $P_{\max} \ge 0$. -/
theorem initUniformBeamformer_powerFeasible {Pmax : ℝ} (hP : 0 ≤ Pmax) (L : ℕ) :
    powerFeasible Pmax (initUniformBeamformer Pmax L) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [powerFeasible_def, EuclideanSpace.norm_sq_eq]
    simpa using hP
  · rw [powerFeasible_def, initUniformBeamformer_norm_sq hP hL]

/-- Alternating phase-shift and MRT beamforming iteration sequence
$(\bm{\phi}^{(k)}, \mathbf{w}^{(k)})$ initialized at $(\mathbf{0}, \mathbf{w}_0)$ and updated
via $\bm{\phi}^{(k+1)} = \mathrm{alignedPhase}(\mathbf{h}_2, \mathbf{G}, \mathbf{w}^{(k)})$ and
$\mathbf{w}^{(k+1)} = \mathrm{mrtBeamformer}(P_{\max}, \mathbf{h}_2, \bm{\phi}^{(k+1)},
\mathbf{G})$. -/
def altOptIter (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w₀ : Fin L → ℂ) : ℕ → (Fin M → ℝ) × (Fin L → ℂ)
  | 0 => (fun _ ↦ 0, w₀)
  | k + 1 =>
      let wPrev := (altOptIter Pmax h2 G w₀ k).2
      let φNext := alignedPhase h2 G wPrev
      let wNext := mrtBeamformer Pmax h2 φNext G
      (φNext, wNext)

/-- Base-case evaluation of `altOptIter`. -/
@[simp]
theorem altOptIter_zero (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w₀ : Fin L → ℂ) :
    altOptIter Pmax h2 G w₀ 0 = (fun _ ↦ 0, w₀) := by rw [altOptIter]

/-- Recursive step evaluation of `altOptIter`. -/
@[simp]
theorem altOptIter_succ (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w₀ : Fin L → ℂ) (k : ℕ) :
    altOptIter Pmax h2 G w₀ (k + 1) =
      let wPrev := (altOptIter Pmax h2 G w₀ k).2
      let φNext := alignedPhase h2 G wPrev
      let wNext := mrtBeamformer Pmax h2 φNext G
      (φNext, wNext) := by rw [altOptIter]

/-- Phase-shift vector $\bm{\phi}^{(k)}$ at iteration $k$ of alternating optimization. -/
def altOptPhase (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w₀ : Fin L → ℂ) (k : ℕ) : Fin M → ℝ :=
  (altOptIter Pmax h2 G w₀ k).1

/-- Defining formula for `altOptPhase`. -/
theorem altOptPhase_def (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w₀ : Fin L → ℂ) (k : ℕ) :
    altOptPhase Pmax h2 G w₀ k = (altOptIter Pmax h2 G w₀ k).1 := by rw [altOptPhase]

/-- Initial phase vector of `altOptPhase`. -/
@[simp]
theorem altOptPhase_zero (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w₀ : Fin L → ℂ) :
    altOptPhase Pmax h2 G w₀ 0 = fun _ ↦ 0 := by rw [altOptPhase_def, altOptIter_zero]

/-- Recursive step of `altOptPhase`. -/
@[simp]
theorem altOptPhase_succ (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w₀ : Fin L → ℂ) (k : ℕ) :
    altOptPhase Pmax h2 G w₀ (k + 1) = alignedPhase h2 G (altOptIter Pmax h2 G w₀ k).2 := by
  rw [altOptPhase_def, altOptIter_succ]

/-- Transmit beamforming vector $\mathbf{w}^{(k)}$ at iteration $k$ of alternating
optimization. -/
def altOptBeamformer (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w₀ : Fin L → ℂ) (k : ℕ) : Fin L → ℂ :=
  (altOptIter Pmax h2 G w₀ k).2

/-- Defining formula for `altOptBeamformer`. -/
theorem altOptBeamformer_def (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w₀ : Fin L → ℂ) (k : ℕ) :
    altOptBeamformer Pmax h2 G w₀ k = (altOptIter Pmax h2 G w₀ k).2 := by rw [altOptBeamformer]

/-- Initial beamformer of `altOptBeamformer`. -/
@[simp]
theorem altOptBeamformer_zero (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w₀ : Fin L → ℂ) :
    altOptBeamformer Pmax h2 G w₀ 0 = w₀ := by rw [altOptBeamformer_def, altOptIter_zero]

/-- Recursive step of `altOptBeamformer`. -/
@[simp]
theorem altOptBeamformer_succ (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w₀ : Fin L → ℂ) (k : ℕ) :
    altOptBeamformer Pmax h2 G w₀ (k + 1) =
      mrtBeamformer Pmax h2 (altOptPhase Pmax h2 G w₀ (k + 1)) G := by
  rw [altOptBeamformer_def, altOptIter_succ, altOptPhase_succ]

/-- Received SNR $\gamma_{\mathrm{B}}^{(k)}$ at iteration $k$ of alternating optimization. -/
def altOptSNR (avgSNR Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w₀ : Fin L → ℂ) (k : ℕ) : ℝ :=
  receivedSNR avgSNR h2 (altOptPhase Pmax h2 G w₀ k) G (altOptBeamformer Pmax h2 G w₀ k)

/-- Defining formula for `altOptSNR`. -/
theorem altOptSNR_def (avgSNR Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w₀ : Fin L → ℂ) (k : ℕ) :
    altOptSNR avgSNR Pmax h2 G w₀ k =
      receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ k).1 G (altOptIter Pmax h2 G w₀ k).2 := by
  rw [altOptSNR, altOptPhase_def, altOptBeamformer_def]

/-- Zero average transmit SNR yields zero `altOptSNR`. -/
@[simp]
theorem altOptSNR_zero_avgSNR (Pmax : ℝ) {M L : ℕ} (h2 : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w₀ : Fin L → ℂ) (k : ℕ) :
    altOptSNR 0 Pmax h2 G w₀ k = 0 := by rw [altOptSNR_def]; exact receivedSNR_zero_avgSNR _ _ _ _

/-- Every iterate of `altOptIter` satisfies the transmit power constraint
$\|\mathbf{w}^{(k)}\|_2^2 \le P_{\max}$. -/
theorem altOptIter_powerFeasible {M L : ℕ} {Pmax : ℝ} (hP : 0 ≤ Pmax) (h2 : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) {w₀ : Fin L → ℂ} (hw₀ : powerFeasible Pmax w₀) :
    ∀ k : ℕ, powerFeasible Pmax (altOptIter Pmax h2 G w₀ k).2
  | 0 => hw₀
  | k + 1 => by
      rw [altOptIter_succ]
      exact mrtBeamformer_powerFeasible hP h2 _ G

/-- Two-stage monotonic improvement at each alternating step: the phase update and the MRT
beamforming update each non-decrease the received SNR. -/
theorem altOptIter_snr_step_le {M L : ℕ} {avgSNR Pmax : ℝ} (hsnr : 0 ≤ avgSNR) (hP : 0 ≤ Pmax)
    (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) {w₀ : Fin L → ℂ}
    (hw₀ : powerFeasible Pmax w₀) (k : ℕ) :
    receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ k).1 G (altOptIter Pmax h2 G w₀ k).2 ≤
      receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ (k + 1)).1 G
        (altOptIter Pmax h2 G w₀ k).2 ∧
    receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ (k + 1)).1 G (altOptIter Pmax h2 G w₀ k).2 ≤
      receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ (k + 1)).1 G
        (altOptIter Pmax h2 G w₀ (k + 1)).2 := by
  refine ⟨?_, ?_⟩
  · rw [altOptIter_succ]
    exact receivedSNR_le_aligned hsnr h2 (altOptIter Pmax h2 G w₀ k).1 G
      (altOptIter Pmax h2 G w₀ k).2
  · have hk_feas := altOptIter_powerFeasible hP h2 G hw₀ k
    conv_rhs => rw [altOptIter_succ]
    exact receivedSNR_le_mrtBeamformer hsnr hP h2 (altOptIter Pmax h2 G w₀ (k + 1)).1 G hk_feas

/-- **Monotonicity of alternating optimization**: the sequence of received SNRs generated by
`altOptIter` is monotonically non-decreasing. -/
theorem altOptIter_snr_monotone {M L : ℕ} {avgSNR Pmax : ℝ} (hsnr : 0 ≤ avgSNR) (hP : 0 ≤ Pmax)
    (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) {w₀ : Fin L → ℂ}
    (hw₀ : powerFeasible Pmax w₀) :
    Monotone (fun k ↦
      receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ k).1 G (altOptIter Pmax h2 G w₀ k).2) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hstep := altOptIter_snr_step_le hsnr hP h2 G hw₀ k
  exact hstep.1.trans hstep.2

/-- Uniform Cauchy--Schwarz upper bound on the received SNR for arbitrary phase shifts $\bm{\phi}$
and power-feasible beamformer $\mathbf{w}$. -/
theorem receivedSNR_le_cauchySchwarz_bound {M L : ℕ} {avgSNR Pmax : ℝ} (hsnr : 0 ≤ avgSNR)
    (hP : 0 ≤ Pmax) (h2 : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ)
    {w : Fin L → ℂ} (hw : powerFeasible Pmax w) :
    receivedSNR avgSNR h2 φ G w ≤
      avgSNR * Pmax * (∑ m : Fin M, ‖h2 m‖ * ‖WithLp.toLp 2 (fun l ↦ G m l)‖) ^ 2 := by
  have hw_norm : ‖WithLp.toLp 2 w‖ ≤ Real.sqrt Pmax := by
    rw [powerFeasible_def] at hw
    exact (Real.le_sqrt (norm_nonneg _) hP).mpr hw
  have hrow_bound (m : Fin M) :
      ‖(G *ᵥ w) m‖ ≤ Real.sqrt Pmax * ‖WithLp.toLp 2 (fun l ↦ G m l)‖ := by
    have hmul : (G *ᵥ w) m = ∑ l : Fin L, G m l * w l := rfl
    rw [hmul]
    calc ‖∑ l : Fin L, G m l * w l‖
        ≤ ‖WithLp.toLp 2 (fun l ↦ G m l)‖ * ‖WithLp.toLp 2 w‖ :=
          norm_sum_mul_le_norm_mul_norm (fun l ↦ G m l) w
      _ ≤ ‖WithLp.toLp 2 (fun l ↦ G m l)‖ * Real.sqrt Pmax :=
          mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
      _ = Real.sqrt Pmax * ‖WithLp.toLp 2 (fun l ↦ G m l)‖ := mul_comm _ _
  have heff_bound :
      ‖effectiveChannel h2 φ G w‖ ≤
        Real.sqrt Pmax * ∑ m : Fin M, ‖h2 m‖ * ‖WithLp.toLp 2 (fun l ↦ G m l)‖ := by
    calc ‖effectiveChannel h2 φ G w‖
        ≤ ∑ m : Fin M, ‖h2 m‖ * ‖(G *ᵥ w) m‖ := norm_effectiveChannel_le_sum h2 φ G w
      _ ≤ ∑ m : Fin M, ‖h2 m‖ * (Real.sqrt Pmax * ‖WithLp.toLp 2 (fun l ↦ G m l)‖) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hrow_bound m) (norm_nonneg _)
      _ = Real.sqrt Pmax * ∑ m : Fin M, ‖h2 m‖ * ‖WithLp.toLp 2 (fun l ↦ G m l)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
  rw [receivedSNR_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hsnr
  calc ‖effectiveChannel h2 φ G w‖ ^ 2
      ≤ (Real.sqrt Pmax * ∑ m : Fin M, ‖h2 m‖ * ‖WithLp.toLp 2 (fun l ↦ G m l)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) heff_bound 2
    _ = Pmax * (∑ m : Fin M, ‖h2 m‖ * ‖WithLp.toLp 2 (fun l ↦ G m l)‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hP]

/-- **Boundedness above of the alternating SNR sequence**: every iterate's received SNR is
bounded above by the explicit Cauchy--Schwarz channel capacity ceiling. -/
theorem altOptIter_snr_bddAbove {M L : ℕ} {avgSNR Pmax : ℝ} (hsnr : 0 ≤ avgSNR) (hP : 0 ≤ Pmax)
    (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) {w₀ : Fin L → ℂ}
    (hw₀ : powerFeasible Pmax w₀) :
    BddAbove (Set.range fun k ↦
      receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ k).1 G (altOptIter Pmax h2 G w₀ k).2) := by
  refine ⟨avgSNR * Pmax * (∑ m : Fin M, ‖h2 m‖ * ‖WithLp.toLp 2 (fun l ↦ G m l)‖) ^ 2, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact receivedSNR_le_cauchySchwarz_bound hsnr hP h2 _ G
    (altOptIter_powerFeasible hP h2 G hw₀ k)

/-- **Convergence of alternating optimization**: the monotonically non-decreasing and bounded
received SNR sequence converges to a finite limit $S_{\lim} \in \mathbb{R}$. -/
theorem tendsto_altOptIter_snr {M L : ℕ} {avgSNR Pmax : ℝ} (hsnr : 0 ≤ avgSNR) (hP : 0 ≤ Pmax)
    (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) {w₀ : Fin L → ℂ}
    (hw₀ : powerFeasible Pmax w₀) :
    ∃ S_lim : ℝ, Tendsto (fun k ↦
      receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ k).1 G (altOptIter Pmax h2 G w₀ k).2)
      atTop (𝓝 S_lim) :=
  ⟨_, tendsto_atTop_ciSup (altOptIter_snr_monotone hsnr hP h2 G hw₀)
    (altOptIter_snr_bddAbove hsnr hP h2 G hw₀)⟩

/-- **Vanishing fractional SNR increase**: whenever the initial received SNR is strictly
positive, the fractional increment
$(\gamma_{\mathrm{B}}^{(k+1)} - \gamma_{\mathrm{B}}^{(k)}) / \gamma_{\mathrm{B}}^{(k)}$
converges to $0$ as $k \to \infty$. -/
theorem tendsto_altOptIter_fractional_increase {M L : ℕ} {avgSNR Pmax : ℝ} (hsnr : 0 ≤ avgSNR)
    (hP : 0 ≤ Pmax) (h2 : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) {w₀ : Fin L → ℂ}
    (hw₀ : powerFeasible Pmax w₀)
    (hpos₀ : 0 < receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ 0).1 G
      (altOptIter Pmax h2 G w₀ 0).2) :
    Tendsto (fun k ↦
      let snr := fun n ↦
        receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ n).1 G (altOptIter Pmax h2 G w₀ n).2
      (snr (k + 1) - snr k) / snr k)
      atTop (𝓝 0) := by
  let snr : ℕ → ℝ := fun n ↦
    receivedSNR avgSNR h2 (altOptIter Pmax h2 G w₀ n).1 G (altOptIter Pmax h2 G w₀ n).2
  have hmono : Monotone snr := altOptIter_snr_monotone hsnr hP h2 G hw₀
  obtain ⟨S_lim, hlim⟩ := tendsto_altOptIter_snr hsnr hP h2 G hw₀
  have hlim_shift : Tendsto (fun k ↦ snr (k + 1)) atTop (𝓝 S_lim) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hS_pos : 0 < S_lim := by
    have hle : snr 0 ≤ S_lim := ge_of_tendsto' hlim fun k ↦ hmono (Nat.zero_le k)
    exact lt_of_lt_of_le hpos₀ hle
  have hdiv : Tendsto (fun k ↦ (snr (k + 1) - snr k) / snr k) atTop
      (𝓝 ((S_lim - S_lim) / S_lim)) :=
    (hlim_shift.sub hlim).div hlim hS_pos.ne'
  have hzero : (S_lim - S_lim) / S_lim = 0 := by simp
  rwa [hzero] at hdiv

/-! ### 4. Concrete Section V Instantiations -/

/-- Full-aperture unit channel bank on the concrete numerical benchmark geometry ($48 \times 48$
preset positions, $L = 4$ transmit antennas). -/
def sectionVFullChannelBank : FullChannelBank sectionVFrisGeometry where
  h2Full := fun _ ↦ 1
  gFull := fun _ _ ↦ 1

/-- Defining formula for `sectionVFullChannelBank`. -/
theorem sectionVFullChannelBank_def :
    sectionVFullChannelBank = { h2Full := fun _ ↦ 1, gFull := fun _ _ ↦ 1 } := by
  rw [sectionVFullChannelBank]

/-- Entrywise evaluation of `sectionVFullChannelBank.h2Full`. -/
@[simp]
theorem sectionVFullChannelBank_h2Full (n : Fin sectionVFrisGeometry.totalCandidates) :
    sectionVFullChannelBank.h2Full n = 1 := by rw [sectionVFullChannelBank_def]

/-- Entrywise evaluation of `sectionVFullChannelBank.gFull`. -/
@[simp]
theorem sectionVFullChannelBank_gFull (n : Fin sectionVFrisGeometry.totalCandidates)
    (l : Fin sectionVFrisGeometry.antCount) :
    sectionVFullChannelBank.gFull n l = 1 := by rw [sectionVFullChannelBank_def]

/-- Minimum element spacing $D = \lambda / 3 = 0.125 / 3$ matching the numerical benchmark
unit-cell grid. -/
def sectionVMinSpacing : ℝ := 0.125 / 3

/-- Defining formula for `sectionVMinSpacing`. -/
theorem sectionVMinSpacing_def : sectionVMinSpacing = 0.125 / 3 := by rw [sectionVMinSpacing]

/-- The benchmark minimum spacing satisfies $D \le \min(d_{\mathrm{H}}, d_{\mathrm{V}})$. -/
theorem sectionVMinSpacing_le_min :
    sectionVMinSpacing ≤ min sectionVFrisGeometry.dh sectionVFrisGeometry.dv := by
  rw [sectionVMinSpacing_def, sectionVFrisGeometry_dh, sectionVFrisGeometry_dv, min_self]

/-- The Conventional RIS configuration on `sectionVFrisGeometry` satisfies `minSpacingFeasible`
for `sectionVMinSpacing`. -/
theorem sectionV_conventionalRISConfig_minSpacingFeasible :
    minSpacingFeasible sectionVFrisGeometry sectionVMinSpacing
      sectionVFrisGeometry.conventionalRISConfig :=
  conventionalRISConfig_minSpacingFeasible sectionVFrisGeometry sectionVMinSpacing_le_min

/-- Candidate score table on `sectionVFrisGeometry` for concrete instantiation of sequential
greedy configuration selection. -/
def sectionVScore :
    Fin sectionVFrisGeometry.activeElements → Fin sectionVFrisGeometry.totalCandidates → ℝ :=
  fun m c ↦ ((m.1 + 1 : ℕ) : ℝ) * ((c.1 + 1 : ℕ) : ℝ)

/-- Defining formula for `sectionVScore`. -/
theorem sectionVScore_def :
    sectionVScore =
      fun (m : Fin sectionVFrisGeometry.activeElements)
        (c : Fin sectionVFrisGeometry.totalCandidates) ↦
        ((m.1 + 1 : ℕ) : ℝ) * ((c.1 + 1 : ℕ) : ℝ) := by ext m c; rw [sectionVScore]

/-- Entrywise evaluation of `sectionVScore`. -/
@[simp]
theorem sectionVScore_apply (m : Fin sectionVFrisGeometry.activeElements)
    (c : Fin sectionVFrisGeometry.totalCandidates) :
    sectionVScore m c = ((m.1 + 1 : ℕ) : ℝ) * ((c.1 + 1 : ℕ) : ℝ) := by rw [sectionVScore_def]

/-- Concrete active FRIS configuration produced by sequential greedy selection on the benchmark
geometry. -/
def sectionVGreedyConfig : ActiveConfig sectionVFrisGeometry :=
  greedyActiveConfig sectionVFrisGeometry sectionVMinSpacing sectionVScore

/-- Defining formula for `sectionVGreedyConfig`. -/
theorem sectionVGreedyConfig_def :
    sectionVGreedyConfig =
      greedyActiveConfig sectionVFrisGeometry sectionVMinSpacing sectionVScore := by
  rw [sectionVGreedyConfig]

/-- `sectionVGreedyConfig` satisfies both minimum inter-element spacing and exact subarea score
optimality on the benchmark geometry. -/
theorem sectionVGreedyConfig_feasible_and_optimal :
    minSpacingFeasible sectionVFrisGeometry sectionVMinSpacing sectionVGreedyConfig ∧
      ∀ (m : Fin sectionVFrisGeometry.activeElements)
        (c : Fin sectionVFrisGeometry.totalCandidates),
        c ∈ sectionVFrisGeometry.subareaOf m →
          sectionVScore m c ≤ sectionVScore m (sectionVGreedyConfig.select m) := by
  rw [sectionVGreedyConfig_def]
  exact greedyActiveConfig_minSpacingFeasible sectionVFrisGeometry sectionVMinSpacing_le_min
    sectionVScore

/-- `sectionVBeamformer` coincides with the unit-power uniform initial beamformer
`initUniformBeamformer 1 sectionVFrisGeometry.antCount`. -/
theorem sectionVBeamformer_eq_initUniformBeamformer :
    sectionVBeamformer = initUniformBeamformer 1 sectionVFrisGeometry.antCount := by
  ext l
  rw [sectionVBeamformer_apply, initUniformBeamformer_apply, sectionVFrisGeometry_antCount]
  norm_num only [Nat.cast_ofNat]
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete alternating optimization sequence on the benchmark channel realization with
$P_{\max} = 1$. -/
def sectionVAltOptIter :
    ℕ → (Fin sectionVFrisGeometry.activeElements → ℝ) × (Fin sectionVFrisGeometry.antCount → ℂ) :=
  altOptIter 1 sectionVChannelH2 sectionVChannelG sectionVBeamformer

/-- Defining formula for `sectionVAltOptIter`. -/
theorem sectionVAltOptIter_def :
    sectionVAltOptIter =
      altOptIter 1 sectionVChannelH2 sectionVChannelG sectionVBeamformer := by
  rw [sectionVAltOptIter]

/-- Base-case evaluation of `sectionVAltOptIter`. -/
@[simp]
theorem sectionVAltOptIter_zero :
    sectionVAltOptIter 0 = (fun _ ↦ 0, sectionVBeamformer) := by
  rw [sectionVAltOptIter_def, altOptIter_zero]

/-- Recursive step evaluation of `sectionVAltOptIter`. -/
@[simp]
theorem sectionVAltOptIter_succ (k : ℕ) :
    sectionVAltOptIter (k + 1) =
      let wPrev := (sectionVAltOptIter k).2
      let φNext := alignedPhase sectionVChannelH2 sectionVChannelG wPrev
      let wNext := mrtBeamformer 1 sectionVChannelH2 φNext sectionVChannelG
      (φNext, wNext) := by rw [sectionVAltOptIter_def, altOptIter_succ]

/-- Every iterate of `sectionVAltOptIter` satisfies unit transmit power feasibility. -/
theorem sectionVAltOptIter_powerFeasible (k : ℕ) :
    powerFeasible 1 (sectionVAltOptIter k).2 := by
  rw [sectionVAltOptIter_def]
  refine altOptIter_powerFeasible zero_le_one sectionVChannelH2 sectionVChannelG ?_ k
  rw [sectionVBeamformer_eq_initUniformBeamformer]
  exact initUniformBeamformer_powerFeasible zero_le_one sectionVFrisGeometry.antCount

/-- Convergence of the received SNR sequence and vanishing fractional SNR increments for
`sectionVAltOptIter` on the concrete numerical benchmark configuration. -/
theorem sectionVAltOptIter_snr_converges_and_vanishing_increment :
    (∃ S_lim : ℝ, Tendsto (fun k ↦
      receivedSNR sectionVAvgSNR sectionVChannelH2 (sectionVAltOptIter k).1
        sectionVChannelG (sectionVAltOptIter k).2)
      atTop (𝓝 S_lim)) ∧
    Tendsto (fun k ↦
      let snr := fun n ↦
        receivedSNR sectionVAvgSNR sectionVChannelH2 (sectionVAltOptIter n).1
          sectionVChannelG (sectionVAltOptIter n).2
      (snr (k + 1) - snr k) / snr k)
      atTop (𝓝 0) := by
  have hw₀ : powerFeasible 1 sectionVBeamformer := by
    rw [sectionVBeamformer_eq_initUniformBeamformer]
    exact initUniformBeamformer_powerFeasible zero_le_one sectionVFrisGeometry.antCount
  have hpos₀ :
      0 < receivedSNR sectionVAvgSNR sectionVChannelH2
        (altOptIter 1 sectionVChannelH2 sectionVChannelG sectionVBeamformer 0).1
        sectionVChannelG
        (altOptIter 1 sectionVChannelH2 sectionVChannelG sectionVBeamformer 0).2 := by
    rw [altOptIter_zero, receivedSNR_def, effectiveChannel_def, sectionVAvgSNR_def]
    have hmulVec (m : Fin sectionVFrisGeometry.activeElements) :
        (sectionVChannelG *ᵥ sectionVBeamformer) m = 2 := by
      simp only [Matrix.mulVec, dotProduct, sectionVChannelG_apply, sectionVBeamformer_apply,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, sectionVFrisGeometry_antCount]
      norm_num
    have hsum :
        (∑ m : Fin sectionVFrisGeometry.activeElements,
          star (sectionVChannelH2 m) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) *
            (sectionVChannelG *ᵥ sectionVBeamformer) m) = 32 := by
      simp only [sectionVChannelH2_apply, star_one, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, hmulVec, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, sectionVFrisGeometry_activeElements]
      norm_num
    rw [hsum]
    norm_num
  refine ⟨?_, ?_⟩
  · simpa only [← sectionVAltOptIter_def] using
      tendsto_altOptIter_snr (by rw [sectionVAvgSNR_def]; norm_num) zero_le_one
        sectionVChannelH2 sectionVChannelG hw₀
  · simpa only [← sectionVAltOptIter_def] using
      tendsto_altOptIter_fractional_increase (by rw [sectionVAvgSNR_def]; norm_num) zero_le_one
        sectionVChannelH2 sectionVChannelG hw₀ hpos₀

end Papers.arxiv_2511_18675
