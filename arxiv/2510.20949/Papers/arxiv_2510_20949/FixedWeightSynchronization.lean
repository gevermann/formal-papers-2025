module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng You, "Robust Synchronization of
   Time-Fractional Memristive Hopfield Neural Networks", arXiv:2510.20949v2,
   https://arxiv.org/abs/2510.20949v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20949.FixedWeightDynamics

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Fixed-Weight Recursive Memristive Hopfield Neural Networks (Corollary 4.2)

Formalizes Corollary 4.2 (`\label{Cy}`, `\eqref{Pw}`, `\eqref{L}`, lines 613–634) of Yuncheng You,
*Robust Synchronization of Time-Fractional Memristive Hopfield Neural Networks*
(`arXiv:2510.20949`), governing recursive time-fractional memristive Hopfield neural networks with
static synaptic weights $w_{ij}$:

1. **Fixed-weight absorbing ball** (`\eqref{L}`, line 620): squared radius $L(\alpha)$ and
   uniform ultimate absorption into $B_{\alpha,\mathrm{fix}}^* \subset \mathbb{R}^{m+1}$.
2. **Corollary 4.2** (`\label{Cy}`, `\eqref{Pw}`, lines 613–629): explicit coupling threshold
   $\hat{P}_\alpha(\varepsilon)$ guaranteeing $\mathrm{deg}_s(\mathcal{NW}) < \varepsilon$ and
   robust synchronizability for all $P > \hat{P}_\alpha(\varepsilon)$.
3. **Order specialization $\alpha \in [1/2, 1)$** (lines 631–634): exact evaluation at
   $\alpha = 1/2$ via $\Gamma(1/2) = \sqrt{\pi}$ and uniform upper bounds for $\alpha \in [1/2, 1)$.

## Main declarations

- `Papers.«arxiv-2510.20949».fixedWeightBound`,
  `Papers.«arxiv-2510.20949».FmHHNNParams.fixedWeightAbsorbingRadiusSq`,
  `Papers.«arxiv-2510.20949».eventually_in_fixedWeightAbsorbingBall`: weight bound $W$, absorbing
  radius squared $L(\alpha)$, and ultimate absorption.
- `Papers.«arxiv-2510.20949».FmHHNNParams.fixedWeightSyncThreshold`,
  `Papers.«arxiv-2510.20949».limsup_gap_lt_of_gt_fixedWeightSyncThreshold`,
  `Papers.«arxiv-2510.20949».synchronousDegree_lt_of_gt_fixedWeightSyncThreshold`,
  `Papers.«arxiv-2510.20949».robustSynchronizable_fixedWeight`: **Corollary 4.2** (`\label{Cy}`).
- `Papers.«arxiv-2510.20949».fixedWeightAbsorbingRadiusSq_one_half`,
  `Papers.«arxiv-2510.20949».fixedWeightAbsorbingRadiusSq_le_one_half`,
  `Papers.«arxiv-2510.20949».fixedWeightSyncThreshold_le_one_half`: $\alpha = 1/2$ specialization
  and uniform $\alpha \in [1/2, 1)$ bounds.

## Source correspondence

* `arXiv:2510.20949`
  (`arXiv:2510.20949`, compiled lines 613–635):
  - `\label{Cy}` (`\eqref{Pw}`, `\eqref{L}`, lines 613–629):
    `fixedWeightBound`, `FmHHNNParams.fixedWeightAbsorbingRadiusSq`,
    `FmHHNNParams.fixedWeightSyncThreshold`, `limsup_gap_lt_of_gt_fixedWeightSyncThreshold`,
    `synchronousDegree_lt_of_gt_fixedWeightSyncThreshold`, `robustSynchronizable_fixedWeight`.
  - Lines 631–634: `fixedWeightAbsorbingRadiusSq_one_half`,
    `fixedWeightAbsorbingRadiusSq_le_one_half`, `fixedWeightSyncThreshold_le_one_half`.

## Formalization notes

1. In Corollary 4.2 (`\label{Cy}`, `\eqref{L}` line 620 and `\eqref{Pw}` line 616), bounding
   $\bigl|\sum_{j=1}^m w_{ij} f_j(u_j)\bigr| \le m\beta W$ and
   $\bigl|\sum_{\ell=1}^m (w_{i\ell} - w_{j\ell}) f_\ell(u_\ell)\bigr| \le 2m\beta W$ introduces a
   factor $m$ on $\beta W$ (yielding $(m\beta W + J)^2$ in $L(\alpha)$ and $2m\beta W$ in
   $\hat{P}_\alpha(\varepsilon)$), alongside the $\sqrt{\Gamma(\alpha)}$ prefactor from
   Theorem 4.1 (`erratum_fixedWeight_synaptic_gap_two_neurons`).
2. In line 633, the formula with $\sqrt{\pi}$ holds with equality at $\alpha = 1/2$ and as an
   upper bound $L(\alpha) \le L(1/2)$ for $\alpha \in [1/2, 1)$ since $\Gamma(\alpha) < \sqrt{\pi}$
   on $(1/2, 1)$. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ODE Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_20949

/-! ### Corollary 4.2: Absorbing Ball $L(\alpha)$ and Robust Synchronization (`\label{Cy}`) -/

section CorollaryFixedWeight

variable {m : ℕ} [NeZero m] {p : FmHHNNParams m}

/-- Squared radius $L(\alpha)$ of the fixed-weight absorbing ball (`\eqref{L}`, line 620,
with Cauchy–Schwarz factor $m$ on $\sum_j w_{ij} f_j(u_j)$). -/
noncomputable def FmHHNNParams.fixedWeightAbsorbingRadiusSq (q : FmHHNNParams m) (W : ℝ) : ℝ :=
  1 + ((m : ℝ) * Real.Gamma q.alpha * ((m : ℝ) * q.gammaMax ^ 2 / q.memDecay + q.memDecay) *
    ((m : ℝ) * q.actBound * W + q.jMax) ^ 2) /
    (q.lyapunovDecay *
      min ((m : ℝ) * q.gammaMax ^ 2 / q.memDecay + q.memDecay)
        (q.aMin - (1 / 2 : ℝ) * q.memGain * q.etaMax ^ 2) *
      (q.aMin - (1 / 2 : ℝ) * q.memGain * q.etaMax ^ 2))

theorem FmHHNNParams.fixedWeightAbsorbingRadiusSq_def (q : FmHHNNParams m) (W : ℝ) :
    q.fixedWeightAbsorbingRadiusSq W =
      1 + ((m : ℝ) * Real.Gamma q.alpha * ((m : ℝ) * q.gammaMax ^ 2 / q.memDecay + q.memDecay) *
        ((m : ℝ) * q.actBound * W + q.jMax) ^ 2) /
        (q.lyapunovDecay *
          min ((m : ℝ) * q.gammaMax ^ 2 / q.memDecay + q.memDecay)
            (q.aMin - (1 / 2 : ℝ) * q.memGain * q.etaMax ^ 2) *
          (q.aMin - (1 / 2 : ℝ) * q.memGain * q.etaMax ^ 2)) := rfl

/-- Fixed-weight synchronization numerator $\hat{B}_\alpha = a^* L^{1/2}(\alpha) +
k\eta^* L^{3/2}(\alpha) + 2 m \beta W + J^*$. -/
noncomputable def FmHHNNParams.fixedWeightSyncNumerator (q : FmHHNNParams m) (W : ℝ) : ℝ :=
  q.aDiffMax * Real.sqrt (q.fixedWeightAbsorbingRadiusSq W) +
    q.memGain * q.etaDiffMax * (q.fixedWeightAbsorbingRadiusSq W) *
      Real.sqrt (q.fixedWeightAbsorbingRadiusSq W) +
    2 * (m : ℝ) * q.actBound * W + q.jDiffMax

theorem FmHHNNParams.fixedWeightSyncNumerator_def (q : FmHHNNParams m) (W : ℝ) :
    q.fixedWeightSyncNumerator W =
      q.aDiffMax * Real.sqrt (q.fixedWeightAbsorbingRadiusSq W) +
        q.memGain * q.etaDiffMax * (q.fixedWeightAbsorbingRadiusSq W) *
          Real.sqrt (q.fixedWeightAbsorbingRadiusSq W) +
        2 * (m : ℝ) * q.actBound * W + q.jDiffMax := rfl

/-- **Fixed-weight synchronization coupling threshold** $\hat{P}_\alpha(\varepsilon)$
(`\eqref{Pw}`, line 616):
$$\hat{P}_\alpha(\varepsilon) = \frac{\sqrt{\Gamma(\alpha)}}{m\,\varepsilon}\,
  \bigl[a^* L^{1/2}(\alpha) + k\eta^* L^{3/2}(\alpha) + 2 m \beta W + J^*\bigr].$$ -/
noncomputable def FmHHNNParams.fixedWeightSyncThreshold (q : FmHHNNParams m) (W ε : ℝ) : ℝ :=
  (Real.sqrt (Real.Gamma q.alpha) / ((m : ℝ) * ε)) * q.fixedWeightSyncNumerator W

theorem FmHHNNParams.fixedWeightSyncThreshold_def (q : FmHHNNParams m) (W ε : ℝ) :
    q.fixedWeightSyncThreshold W ε =
      (Real.sqrt (Real.Gamma q.alpha) / ((m : ℝ) * ε)) * q.fixedWeightSyncNumerator W := rfl

lemma StandingAssumptions.fixedWeightAbsorbingRadiusSq_ge_one
    (hp : StandingAssumptions p) (W : ℝ) :
    1 ≤ p.fixedWeightAbsorbingRadiusSq W := by
  rw [FmHHNNParams.fixedWeightAbsorbingRadiusSq_def]
  have hm := hp.m_pos; have hG := Real.Gamma_pos_of_pos hp.alpha_pos
  have hgc := hp.gammaQuadCoeff_pos; have hdg := hp.dissipGap_pos; have hld := hp.lyapunovDecay_pos
  have hb := hp.actBound_nonneg; have hj := hp.jMax_nonneg
  have hmin : 0 < min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := lt_min hgc hdg
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (by positivity))

lemma StandingAssumptions.fixedWeightAbsorbingRadiusSq_eq_one_add
    (hp : StandingAssumptions p) (W : ℝ) :
    p.fixedWeightAbsorbingRadiusSq W =
      1 + (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha /
        min p.lyapunovWeight 1 := by
  rw [FmHHNNParams.fixedWeightAbsorbingRadiusSq_def, FmHHNNParams.fixedWeightLyapunovRhs_def,
    FmHHNNParams.lyapunovWeight_def]
  have hdg := hp.dissipGap_pos
  have hgc := hp.gammaQuadCoeff_pos
  have hld := hp.lyapunovDecay_pos
  have hmin_pos : 0 < min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := lt_min hgc hdg
  have hrpow : (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ (-(2 : ℝ)) =
      ((p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) ^ 2)⁻¹ := by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hdg.le, Real.rpow_natCast]
  have hmin_eq : min (((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) /
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2)) 1 =
      min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) /
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := by
    calc min (((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) /
          (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2)) 1
        = min (((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay) /
            (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2))
            ((p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) /
              (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2)) := by
          rw [div_self hdg.ne']
      _ = min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
            (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) /
          (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) :=
          min_div_div_right hdg.le _ _
  rw [hrpow, hmin_eq]
  field_simp [hdg.ne', hld.ne', hmin_pos.ne']

lemma StandingAssumptions.fixedWeightSyncNumerator_nonneg
    (hp : StandingAssumptions p) {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ p.fixedWeightSyncNumerator W := by
  rw [FmHHNNParams.fixedWeightSyncNumerator_def]
  have hL_nn : 0 ≤ p.fixedWeightAbsorbingRadiusSq W :=
    zero_le_one.trans (hp.fixedWeightAbsorbingRadiusSq_ge_one W)
  have := hp.aDiffMax_nonneg; have := hp.memGain_nonneg; have := hp.etaDiffMax_nonneg
  have := hp.actBound_nonneg; have := hp.jDiffMax_nonneg; have := hp.m_pos
  positivity

lemma StandingAssumptions.fixedWeightSyncThreshold_nonneg
    (hp : StandingAssumptions p) {W ε : ℝ} (hW : 0 ≤ W) (hε : 0 < ε) :
    0 ≤ p.fixedWeightSyncThreshold W ε := by
  rw [FmHHNNParams.fixedWeightSyncThreshold_def]
  have hm := hp.m_pos; have hnum := hp.fixedWeightSyncNumerator_nonneg hW
  positivity

/-- Ultimate absorption into the fixed-weight ball of squared radius $L(\alpha)$. -/
theorem eventually_in_fixedWeightAbsorbingBall
    (hp : StandingAssumptions p) (w : Fin m → Fin m → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (ur₀ : FixedWeightState m) :
    ∃ T₀ ≥ 0, ∀ t : ℝ, T₀ < t →
      ∑ i : Fin m, (globalFixedWeightSolution hp w hP ur₀ t).1 i ^ 2 +
        (globalFixedWeightSolution hp w hP ur₀ t).2 ^ 2 <
        p.fixedWeightAbsorbingRadiusSq (fixedWeightBound w) := by
  let W : ℝ := fixedWeightBound w
  have hW_nn : 0 ≤ W := fixedWeightBound_nonneg w
  let minC : ℝ := min p.lyapunovWeight 1
  have hminC_pos : 0 < minC := lt_min hp.lyapunovWeight_pos zero_lt_one
  let V₀ : ℝ := ∑ i : Fin m, p.lyapunovWeight * ur₀.1 i ^ 2 + ur₀.2 ^ 2
  have hV0_nn : 0 ≤ V₀ :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
      (sq_nonneg _)
  have hGα1_pos : 0 < Real.Gamma (1 + p.alpha) :=
    Real.Gamma_pos_of_pos (by linarith [hp.alpha_pos] : 0 < 1 + p.alpha)
  let A_init : ℝ := V₀ * Real.Gamma (1 + p.alpha) / p.lyapunovDecay
  have hA_nn : 0 ≤ A_init :=
    div_nonneg (mul_nonneg hV0_nn hGα1_pos.le) hp.lyapunovDecay_pos.le
  let T₀ : ℝ := ((A_init + 1) / (minC / 2)) ^ (1 / p.alpha) + 1
  have hT₀_pos : 0 < T₀ := by positivity
  refine ⟨T₀, hT₀_pos.le, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hT₀_pos.trans ht
  let ur := globalFixedWeightSolution hp w hP ur₀
  have hur_glob := globalFixedWeightSolution_spec hp w hP ur₀
  have hur_Icc : IsFixedWeightSolutionOn p w P (Icc 0 t) ur₀ ur := hur_glob.mono Icc_subset_Ici_self
  have hv_Icc :
      IsVolterraCaputoSolutionOn p.alpha 0 (Icc 0 t) univ (fixedWeightVectorField p w P) ur₀ ur :=
    hur_Icc.isVolterraCaputoSolutionOn hp.alpha_pos hp.alpha_lt_one
      (left_mem_Icc.mpr ht_pos.le) Icc_subset_Ici_self
  obtain ⟨hac_V, hcap_V⟩ := fixedWeight_lyapunov_caputo_bound hp w hP ht_pos hv_Icc
  have hgron := caputo_gronwall_gamma_le hp.alpha_pos hp.alpha_lt_one hp.lyapunovDecay_pos
    (hp.fixedWeightLyapunovRhs_nonneg W) hac_V
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
      le_sub_iff_add_le.mpr (hcap_V s hs)) (right_mem_Icc.mpr ht_pos.le)
  simp only [sub_zero] at hgron
  have hml_rat : Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) ≤
      Real.Gamma (1 + p.alpha) / (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha) := by
    rw [neg_mul]
    exact Real.mittagLefflerOne_neg_le_Gamma_add_one_div hp.alpha_pos hp.alpha_lt_one
      (mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg ht_pos.le _))
  have hml_pos : 0 < Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) := by
    rw [Real.mittagLefflerOne_def, neg_mul]
    exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le hp.alpha_lt_one.le
      (mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg ht_pos.le _))
  have hpow_gt : (A_init + 1) / (minC / 2) < t ^ p.alpha := by
    have hbase : ((A_init + 1) / (minC / 2)) ^ (1 / p.alpha) < t := by dsimp [T₀] at ht; linarith
    calc (A_init + 1) / (minC / 2)
        = (((A_init + 1) / (minC / 2)) ^ (1 / p.alpha)) ^ p.alpha := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.alpha_pos.ne', Real.rpow_one]
      _ < t ^ p.alpha := Real.rpow_lt_rpow (by positivity) hbase hp.alpha_pos
  have hrat_bound : Real.Gamma (1 + p.alpha) /
      (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * t ^ p.alpha) ≤
      Real.Gamma (1 + p.alpha) / (p.lyapunovDecay * t ^ p.alpha) :=
    div_le_div_of_nonneg_left hGα1_pos.le
      (mul_pos hp.lyapunovDecay_pos (Real.rpow_pos_of_pos ht_pos _))
      (by linarith [hp.lyapunovDecay_pos])
  have hV0_eq : ∑ i : Fin m, p.lyapunovWeight * (ur 0).1 i ^ 2 + (ur 0).2 ^ 2 = V₀ := by
    have hinit := hur_glob.init
    dsimp [V₀, ur]
    rw [hinit]
  have hinit_lt : (∑ i : Fin m, p.lyapunovWeight * (ur 0).1 i ^ 2 + (ur 0).2 ^ 2) *
      Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha) < minC / 2 := by
    rw [hV0_eq]
    calc V₀ * Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha)
        ≤ V₀ * (Real.Gamma (1 + p.alpha) / (p.lyapunovDecay * t ^ p.alpha)) :=
          mul_le_mul_of_nonneg_left (hml_rat.trans hrat_bound) hV0_nn
      _ = A_init / t ^ p.alpha := by dsimp [A_init]; ring
      _ ≤ (A_init + 1) / t ^ p.alpha :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)
      _ < (A_init + 1) / ((A_init + 1) / (minC / 2)) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hpow_gt
      _ = minC / 2 := by field_simp [(half_pos hminC_pos).ne', (by positivity : A_init + 1 ≠ 0)]
  have hrhs_nn : 0 ≤ (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha :=
    mul_nonneg (div_nonneg (hp.fixedWeightLyapunovRhs_nonneg W) hp.lyapunovDecay_pos.le)
      (Real.Gamma_pos_of_pos hp.alpha_pos).le
  have ht2 : (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha *
      (1 - Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * t ^ p.alpha)) ≤
      (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha :=
    mul_le_of_le_one_right hrhs_nn (by linarith)
  have hlow : minC * (∑ i : Fin m, (ur t).1 i ^ 2 + (ur t).2 ^ 2) ≤
      ∑ i : Fin m, p.lyapunovWeight * (ur t).1 i ^ 2 + (ur t).2 ^ 2 := by
    dsimp [minC]
    rw [mul_add, Finset.mul_sum]
    exact add_le_add
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      ((mul_le_mul_of_nonneg_right (min_le_right p.lyapunovWeight 1)
        (sq_nonneg ((ur t).2))).trans_eq (one_mul _))
  have hprod_eq : minC * p.fixedWeightAbsorbingRadiusSq W =
      minC + (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha := by
    rw [hp.fixedWeightAbsorbingRadiusSq_eq_one_add W]
    dsimp [minC]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hminC_pos.ne']
  rw [← mul_lt_mul_iff_of_pos_left hminC_pos]
  linarith

/-- **Asymptotic pairwise gap bound for fixed weights** for any $P \ge 0$. -/
private lemma fixedWeight_gap_sq_caputo_bound
    (hp : StandingAssumptions p) (w : Fin m → Fin m → ℝ) {P S u_bd : ℝ}
    (hP : 0 ≤ P) (hS : 0 < S) (hu_nn : 0 ≤ u_bd)
    {ur₀ : FixedWeightState m} {ur : ℝ → FixedWeightState m}
    (hur_glob : IsGlobalFixedWeightSolution p w P ur₀ ur)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 S)
    (hstate_bd : ∑ ℓ : Fin m, (ur τ).1 ℓ ^ 2 + (ur τ).2 ^ 2 ≤ u_bd ^ 2)
    (i j : Fin m) :
    caputoDeriv p.alpha 0 (fun s ↦ ((ur s).1 i - (ur s).1 j) ^ 2) τ +
        p.gapDecayRate P * ((ur τ).1 i - (ur τ).1 j) ^ 2 ≤
      (p.aDiffMax * u_bd + p.memGain * p.etaDiffMax * u_bd ^ 2 +
        2 * (m : ℝ) * p.actBound * fixedWeightBound w + p.jDiffMax) ^ 2 /
        p.gapDecayRate P := by
  set W : ℝ := fixedWeightBound w
  have hW_nn : 0 ≤ W := fixedWeightBound_nonneg w
  set μ : ℝ := p.gapDecayRate P
  have hμ_pos : 0 < μ := hp.gapDecayRate_pos hP
  have hur_Icc : IsFixedWeightSolutionOn p w P (Icc 0 S) ur₀ ur :=
    hur_glob.mono Icc_subset_Ici_self
  have hac_ur := hur_Icc.ac_on S (right_mem_Icc.mpr hS.le) hS.le
  have hac_gap : AbsolutelyContinuousOnInterval (fun s ↦ (ur s).1 i - (ur s).1 j) 0 S :=
    (fwUProj i - fwUProj j).lipschitzWith.comp_absolutelyContinuousOnInterval hac_ur
  have hint_gap : RiemannLiouvilleIntegrable (1 - p.alpha) 0
      (deriv (fun s ↦ (ur s).1 i - (ur s).1 j)) τ := by
    have h1 := (caputoDeriv_comp_continuousLinearMap (fwUProj i - fwUProj j)
      (hur_Icc.ac_on τ ⟨hτ.1.le, hτ.2.le⟩ hτ.1.le) ⟨hτ.1, le_rfl⟩
      (hur_Icc.rlIntegrable_deriv τ ⟨hτ.1.le, hτ.2.le⟩ hτ.1)).1
    have h2 : (fwUProj i - fwUProj j) ∘ ur = fun s ↦ (ur s).1 i - (ur s).1 j := by ext s; simp
    rwa [h2] at h1
  have hali := alikhanov_quadratic_le hp.alpha_pos hp.alpha_lt_one hac_gap hτ hint_gap
  have hsub_eq : caputoDeriv p.alpha 0 (fun s ↦ (ur s).1 i - (ur s).1 j) τ =
      caputoDeriv p.alpha 0 (fun s ↦ (ur s).1 i) τ -
        caputoDeriv p.alpha 0 (fun s ↦ (ur s).1 j) τ := by
    have h1 := (caputoDeriv_comp_continuousLinearMap (fwUProj i - fwUProj j)
      (hur_Icc.ac_on τ ⟨hτ.1.le, hτ.2.le⟩ hτ.1.le) ⟨hτ.1, le_rfl⟩
      (hur_Icc.rlIntegrable_deriv τ ⟨hτ.1.le, hτ.2.le⟩ hτ.1)).2
    have h2 := (caputoDeriv_comp_continuousLinearMap (fwUProj i)
      (hur_Icc.ac_on τ ⟨hτ.1.le, hτ.2.le⟩ hτ.1.le) ⟨hτ.1, le_rfl⟩
      (hur_Icc.rlIntegrable_deriv τ ⟨hτ.1.le, hτ.2.le⟩ hτ.1)).2
    have h3 := (caputoDeriv_comp_continuousLinearMap (fwUProj j)
      (hur_Icc.ac_on τ ⟨hτ.1.le, hτ.2.le⟩ hτ.1.le) ⟨hτ.1, le_rfl⟩
      (hur_Icc.rlIntegrable_deriv τ ⟨hτ.1.le, hτ.2.le⟩ hτ.1)).2
    have ha : (fwUProj i - fwUProj j) ∘ ur = fun s ↦ (ur s).1 i - (ur s).1 j := by ext s; simp
    have hb : (fwUProj i) ∘ ur = fun s ↦ (ur s).1 i := by ext s; simp
    have hc : (fwUProj j) ∘ ur = fun s ↦ (ur s).1 j := by ext s; simp
    rw [← ha, ← hb, ← hc, h1, h2, h3, sub_apply]
  rw [hsub_eq, (hur_Icc.component_caputoDeriv ⟨hτ.1.le, hτ.2.le⟩ hτ.1).1 i,
    (hur_Icc.component_caputoDeriv ⟨hτ.1.le, hτ.2.le⟩ hτ.1).1 j] at hali
  set U : ℝ := (ur τ).1 i - (ur τ).1 j
  set F_bd : ℝ := p.aDiffMax * u_bd + p.memGain * p.etaDiffMax * u_bd ^ 2 +
    2 * (m : ℝ) * p.actBound * W + p.jDiffMax
  have hF_nn : 0 ≤ F_bd := by
    have := hp.aDiffMax_nonneg; have := hp.memGain_nonneg; have := hp.etaDiffMax_nonneg
    have := hp.actBound_nonneg; have := hp.jDiffMax_nonneg; have := hp.m_pos; positivity
  have hu_comp : ∀ ℓ : Fin m, |(ur τ).1 ℓ| ≤ u_bd := by
    intro ℓ
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hu_nn]
    exact Real.sqrt_le_sqrt
      (((Finset.single_le_sum (fun r _ ↦ sq_nonneg ((ur τ).1 r)) (Finset.mem_univ ℓ)).trans
        (le_add_of_nonneg_right (sq_nonneg _))).trans hstate_bd)
  have hrho_bd : |(ur τ).2| ≤ u_bd := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hu_nn]
    exact Real.sqrt_le_sqrt
      ((le_add_of_nonneg_left (Finset.sum_nonneg fun r _ ↦ sq_nonneg ((ur τ).1 r))).trans
        hstate_bd)
  have hsyn_diff :
      ((∑ ℓ : Fin m, w i ℓ * p.activation ℓ ((ur τ).1 ℓ)) -
        (∑ ℓ : Fin m, w j ℓ * p.activation ℓ ((ur τ).1 ℓ))) * U ≤
        2 * (m : ℝ) * p.actBound * W * |U| := by
    have habs :
        |(∑ ℓ : Fin m, w i ℓ * p.activation ℓ ((ur τ).1 ℓ)) -
          (∑ ℓ : Fin m, w j ℓ * p.activation ℓ ((ur τ).1 ℓ))| ≤
          2 * (m : ℝ) * p.actBound * W := by
      have hrow : ∀ r : Fin m,
          |∑ ℓ : Fin m, w r ℓ * p.activation ℓ ((ur τ).1 ℓ)| ≤ (m : ℝ) * p.actBound * W := by
        intro r
        calc |∑ ℓ : Fin m, w r ℓ * p.activation ℓ ((ur τ).1 ℓ)|
            ≤ ∑ ℓ : Fin m, |w r ℓ * p.activation ℓ ((ur τ).1 ℓ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ℓ : Fin m, p.actBound * W := Finset.sum_le_sum fun ℓ _ ↦ by
              rw [abs_mul, mul_comm]
              exact mul_le_mul (hp.activation_bounded ℓ _) (abs_weight_le_fixedWeightBound w r ℓ)
                (abs_nonneg _) hp.actBound_nonneg
          _ = (m : ℝ) * p.actBound * W := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc |(∑ ℓ : Fin m, w i ℓ * p.activation ℓ ((ur τ).1 ℓ)) -
              (∑ ℓ : Fin m, w j ℓ * p.activation ℓ ((ur τ).1 ℓ))|
          ≤ |∑ ℓ : Fin m, w i ℓ * p.activation ℓ ((ur τ).1 ℓ)| +
              |∑ ℓ : Fin m, w j ℓ * p.activation ℓ ((ur τ).1 ℓ)| := abs_sub _ _
        _ ≤ _ := by linarith [hrow i, hrow j]
    calc ((∑ ℓ : Fin m, w i ℓ * p.activation ℓ ((ur τ).1 ℓ)) -
            (∑ ℓ : Fin m, w j ℓ * p.activation ℓ ((ur τ).1 ℓ))) * U
        ≤ |((∑ ℓ : Fin m, w i ℓ * p.activation ℓ ((ur τ).1 ℓ)) -
            (∑ ℓ : Fin m, w j ℓ * p.activation ℓ ((ur τ).1 ℓ))) * U| := le_abs_self _
      _ = |(∑ ℓ : Fin m, w i ℓ * p.activation ℓ ((ur τ).1 ℓ)) -
            (∑ ℓ : Fin m, w j ℓ * p.activation ℓ ((ur τ).1 ℓ))| * |U| := abs_mul _ _
      _ ≤ 2 * (m : ℝ) * p.actBound * W * |U| :=
          mul_le_mul_of_nonneg_right habs (abs_nonneg U)
  have hmem := memristor_gap_term_le (ρ := (ur τ).2) (uᵢ := (ur τ).1 i) (uⱼ := (ur τ).1 j)
    hp.memGain_nonneg (hp.windowCap_pos j).le (hp.le_etaMax j) (hp.abs_windowCap_sub_le i j)
  have hmem_bd : p.memGain * p.etaDiffMax * |(ur τ).2| * |(ur τ).1 i| * |U| ≤
      p.memGain * p.etaDiffMax * u_bd ^ 2 * |U| := by
    have hprod : |(ur τ).2| * |(ur τ).1 i| ≤ u_bd ^ 2 := by
      calc |(ur τ).2| * |(ur τ).1 i| ≤ u_bd * u_bd :=
            mul_le_mul hrho_bd (hu_comp i) (abs_nonneg _) hu_nn
        _ = u_bd ^ 2 := by ring
    have hcoeff : 0 ≤ p.memGain * p.etaDiffMax :=
      mul_nonneg hp.memGain_nonneg hp.etaDiffMax_nonneg
    calc p.memGain * p.etaDiffMax * |(ur τ).2| * |(ur τ).1 i| * |U|
        = (p.memGain * p.etaDiffMax) * (|(ur τ).2| * |(ur τ).1 i|) * |U| := by ring
      _ ≤ (p.memGain * p.etaDiffMax) * u_bd ^ 2 * |U| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hcoeff) (abs_nonneg U)
      _ = p.memGain * p.etaDiffMax * u_bd ^ 2 * |U| := by ring
  have ha_term : (-p.decay i * (ur τ).1 i - -p.decay j * (ur τ).1 j) * U ≤
      -p.aMin * U ^ 2 + p.aDiffMax * u_bd * |U| := by
    have hsplit : (-p.decay i * (ur τ).1 i - -p.decay j * (ur τ).1 j) * U =
        -p.decay i * U ^ 2 + (-(p.decay i - p.decay j) * (ur τ).1 j * U) := by dsimp [U]; ring
    have ha : -p.decay i * U ^ 2 ≤ -p.aMin * U ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_neg (hp.aMin_le i)) (sq_nonneg U)
    have hb : -(p.decay i - p.decay j) * (ur τ).1 j * U ≤ p.aDiffMax * u_bd * |U| := by
      calc -(p.decay i - p.decay j) * (ur τ).1 j * U
          ≤ |-(p.decay i - p.decay j) * (ur τ).1 j * U| := le_abs_self _
        _ = |p.decay i - p.decay j| * |(ur τ).1 j| * |U| := by rw [abs_mul, abs_mul, abs_neg]
        _ ≤ p.aDiffMax * u_bd * |U| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hp.abs_decay_sub_le i j) (hu_comp j) (abs_nonneg _)
                hp.aDiffMax_nonneg) (abs_nonneg U)
    linarith
  have hbias : (p.bias i - p.bias j) * U ≤ p.jDiffMax * |U| := by
    calc (p.bias i - p.bias j) * U ≤ |(p.bias i - p.bias j) * U| := le_abs_self _
      _ = |p.bias i - p.bias j| * |U| := abs_mul _ _
      _ ≤ p.jDiffMax * |U| := mul_le_mul_of_nonneg_right (hp.abs_bias_sub_le i j) (abs_nonneg U)
  have hcoup := coupling_diff_sum_eq P (ur τ).1 i j
  have h_alg :
      ((-p.decay i * (ur τ).1 i + ∑ ℓ : Fin m, w i ℓ * p.activation ℓ ((ur τ).1 ℓ) +
          p.memGain * memristorWindow (p.windowCap i) (ur τ).2 * (ur τ).1 i + p.bias i -
          P * ∑ ℓ : Fin m, ((ur τ).1 i - (ur τ).1 ℓ)) -
        (-p.decay j * (ur τ).1 j + ∑ ℓ : Fin m, w j ℓ * p.activation ℓ ((ur τ).1 ℓ) +
          p.memGain * memristorWindow (p.windowCap j) (ur τ).2 * (ur τ).1 j + p.bias j -
          P * ∑ ℓ : Fin m, ((ur τ).1 j - (ur τ).1 ℓ))) * U =
      (-p.decay i * (ur τ).1 i - -p.decay j * (ur τ).1 j) * U +
        ((∑ ℓ : Fin m, w i ℓ * p.activation ℓ ((ur τ).1 ℓ)) -
          (∑ ℓ : Fin m, w j ℓ * p.activation ℓ ((ur τ).1 ℓ))) * U +
        p.memGain * (memristorWindow (p.windowCap i) (ur τ).2 * (ur τ).1 i -
          memristorWindow (p.windowCap j) (ur τ).2 * (ur τ).1 j) * U +
        (p.bias i - p.bias j) * U -
        (P * ∑ ℓ : Fin m, ((ur τ).1 i - (ur τ).1 ℓ) -
          P * ∑ ℓ : Fin m, ((ur τ).1 j - (ur τ).1 ℓ)) * U := by ring
  have hμ_eq : -p.aMin * U ^ 2 + (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2 * U ^ 2 -
      (m : ℝ) * P * U ^ 2 = -μ * U ^ 2 := by
    dsimp [μ]; rw [FmHHNNParams.gapDecayRate_def]; ring
  have hquad : (1 / 2 : ℝ) * caputoDeriv p.alpha 0 (fun s ↦ ((ur s).1 i - (ur s).1 j) ^ 2) τ ≤
      -μ * U ^ 2 + F_bd * |U| := by
    change (1 / 2 : ℝ) * caputoDeriv p.alpha 0
      (fun s ↦ ((ur s).1 i - (ur s).1 j) ^ 2) τ ≤ U * _ at hali
    rw [mul_comm U _, h_alg, hcoup] at hali
    have hF_eq : p.aDiffMax * u_bd * |U| + 2 * (m : ℝ) * p.actBound * W * |U| +
        p.memGain * p.etaDiffMax * u_bd ^ 2 * |U| + p.jDiffMax * |U| = F_bd * |U| := by
      dsimp [F_bd]; ring
    linarith
  have hcomp_sq : -μ * U ^ 2 + F_bd * |U| ≤ -(1 / 2 : ℝ) * μ * U ^ 2 + F_bd ^ 2 / (2 * μ) := by
    have hsq : 0 ≤ (μ * |U| - F_bd) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (μ * |U| - F_bd) ^ 2 / (2 * μ) := div_nonneg hsq (by positivity)
    have habs_sq : |U| ^ 2 = U ^ 2 := sq_abs U
    have hid : (μ * |U| - F_bd) ^ 2 / (2 * μ) =
        (1 / 2 : ℝ) * μ * U ^ 2 + F_bd ^ 2 / (2 * μ) - F_bd * |U| := by
      field_simp [hμ_pos.ne']
      rw [← habs_sq]; ring
    linarith
  have hdouble : (2 : ℝ) * (-(1 / 2 : ℝ) * μ * U ^ 2 + F_bd ^ 2 / (2 * μ)) =
      F_bd ^ 2 / μ - μ * U ^ 2 := by field_simp [hμ_pos.ne']; ring
  linarith

theorem limsup_gap_le_of_fixedWeight_nonneg
    (hp : StandingAssumptions p) (w : Fin m → Fin m → ℝ) {P : ℝ} (hP : 0 ≤ P)
    (ur₀ : FixedWeightState m) (i j : Fin m) :
    limsup (fun t : ℝ ↦ |(globalFixedWeightSolution hp w hP ur₀ t).1 i -
      (globalFixedWeightSolution hp w hP ur₀ t).1 j|) atTop ≤
      (Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P) *
        p.fixedWeightSyncNumerator (fixedWeightBound w) := by
  let ur := globalFixedWeightSolution hp w hP ur₀
  have hur_glob := globalFixedWeightSolution_spec hp w hP ur₀
  set W : ℝ := fixedWeightBound w
  have hW_nn : 0 ≤ W := fixedWeightBound_nonneg w
  set μ : ℝ := p.gapDecayRate P
  set B_fix : ℝ := p.fixedWeightSyncNumerator W
  have hμ_pos : 0 < μ := hp.gapDecayRate_pos hP
  have hGα_pos : 0 < Real.Gamma p.alpha := Real.Gamma_pos_of_pos hp.alpha_pos
  have hGα1_pos : 0 < Real.Gamma (1 + p.alpha) :=
    Real.Gamma_pos_of_pos (by linarith [hp.alpha_pos] : 0 < 1 + p.alpha)
  have hL_nn : 0 ≤ p.fixedWeightAbsorbingRadiusSq W :=
    zero_le_one.trans (hp.fixedWeightAbsorbingRadiusSq_ge_one W)
  obtain ⟨T₁_raw, _, hT₁_raw⟩ := eventually_in_fixedWeightAbsorbingBall hp w hP ur₀
  let T₁ : ℝ := max T₁_raw 1
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le (le_max_right _ _)
  let V₀ : ℝ := ∑ ℓ : Fin m, p.lyapunovWeight * ur₀.1 ℓ ^ 2 + ur₀.2 ^ 2
  let minC : ℝ := min p.lyapunovWeight 1
  have hminC_pos : 0 < minC := lt_min hp.lyapunovWeight_pos zero_lt_one
  let Q_ur : ℝ := (V₀ + (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha) / minC
  have hQ_nn : 0 ≤ Q_ur := by
    have hV0_nn : 0 ≤ V₀ :=
      add_nonneg (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
        (sq_nonneg _)
    exact div_nonneg (add_nonneg hV0_nn (mul_nonneg
      (div_nonneg (hp.fixedWeightLyapunovRhs_nonneg W) hp.lyapunovDecay_pos.le)
      hGα_pos.le)) hminC_pos.le
  let U_hist : ℝ := Real.sqrt Q_ur
  let K_hist : ℝ := (p.aDiffMax * U_hist + p.memGain * p.etaDiffMax * U_hist ^ 2 +
    2 * (m : ℝ) * p.actBound * W + p.jDiffMax) ^ 2 / μ
  let A_hist : ℝ := ((K_hist + 1) / Real.Gamma p.alpha) * T₁
  have hA_hist_nn : 0 ≤ A_hist := by dsimp [A_hist, K_hist]; positivity
  let Y : ℝ → ℝ := fun s ↦ ((ur s).1 i - (ur s).1 j) ^ 2
  let L_lim : ℝ := (Real.sqrt (Real.Gamma p.alpha) / μ) * B_fix
  have hL_lim_nn : 0 ≤ L_lim := by
    have := hp.fixedWeightSyncNumerator_nonneg hW_nn; positivity
  have hev_lt : ∀ ε_gap : ℝ, 0 < ε_gap →
      ∀ᶠ t : ℝ in atTop, |(ur t).1 i - (ur t).1 j| < L_lim + ε_gap := by
    intro ε_gap hε_gap
    let η_sq : ℝ := ε_gap ^ 2 + 2 * L_lim * ε_gap
    have hη_sq_pos : 0 < η_sq := by positivity
    let A_init : ℝ := Y 0 * Real.Gamma (1 + p.alpha) / μ
    have hA_init_nn : 0 ≤ A_init := by dsimp [A_init, Y]; positivity
    let T_init : ℝ := ((A_init + 1) / (η_sq / 2)) ^ (1 / p.alpha) + 1
    let T_hist : ℝ := ((A_hist + 1) / (η_sq / 2)) ^ (1 / (1 - p.alpha)) + T₁ + 1
    let T_end : ℝ := max (T₁ + 1) (max T_init T_hist)
    rw [eventually_atTop]
    refine ⟨T_end, fun t ht ↦ ?_⟩
    have ht_gt_T₁ : T₁ < t := by linarith [le_max_left (T₁ + 1) (max T_init T_hist)]
    have ht_pos : 0 < t := hT₁_pos.trans ht_gt_T₁
    have hur_Icc : IsFixedWeightSolutionOn p w P (Icc 0 t) ur₀ ur :=
      hur_glob.mono Icc_subset_Ici_self
    have hv_Icc := hur_Icc.isVolterraCaputoSolutionOn hp.alpha_pos hp.alpha_lt_one
      (left_mem_Icc.mpr ht_pos.le) Icc_subset_Ici_self
    have hac_ur := hur_Icc.ac_on t (right_mem_Icc.mpr ht_pos.le) ht_pos.le
    have hac_gap : AbsolutelyContinuousOnInterval (fun s ↦ (ur s).1 i - (ur s).1 j) 0 t :=
      (fwUProj i - fwUProj j).lipschitzWith.comp_absolutelyContinuousOnInterval hac_ur
    have hac_Y : AbsolutelyContinuousOnInterval Y 0 t := absolutelyContinuousOnInterval_sq hac_gap
    have hvoc := sub_mittagLefflerOne_eq_integral_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
      hμ_pos.le hac_Y (right_mem_Icc.mpr ht_pos.le)
    simp only [sub_zero] at hvoc
    have hint_full := integrableOn_mittagLeffler_mul_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
      hμ_pos.le hac_Y (right_mem_Icc.mpr ht_pos.le)
    have hae_split : Ioo (0 : ℝ) t =ᵐ[volume] Ioo 0 T₁ ∪ Ioo T₁ t := by
      have hdiff : (Ioo (0 : ℝ) t \ (Ioo 0 T₁ ∪ Ioo T₁ t)) ⊆ ({T₁} : Set ℝ) := by
        intro s ⟨hs, hnot⟩
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hnot.1.elim (not_lt_of_ge · hs.1) (not_lt_of_ge · h)
        · exact hnot.2.elim (not_lt_of_ge · h) (not_lt_of_ge · hs.2)
      have hsub : Ioo 0 T₁ ∪ Ioo T₁ t ⊆ Ioo 0 t :=
        union_subset (Ioo_subset_Ioo_right ht_gt_T₁.le) (Ioo_subset_Ioo_left hT₁_pos.le)
      rw [ae_eq_set]
      exact ⟨measure_mono_null hdiff (measure_singleton T₁), by simp [sdiff_eq_empty.mpr hsub]⟩
    have hsplit : (∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) =
        (∫ τ in Ioo 0 T₁, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) +
        (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) := by
      rw [setIntegral_congr_set hae_split]
      exact setIntegral_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.trans h₂.1).false)
        measurableSet_Ioo (hint_full.mono_set (Ioo_subset_Ioo_right ht_gt_T₁.le))
        (hint_full.mono_set (Ioo_subset_Ioo_left hT₁_pos.le))
    have hI1 : (∫ τ in Ioo 0 T₁, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) ≤
        A_hist * (t - T₁) ^ (p.alpha - 1) := by
      have hconst_int : IntegrableOn (fun _ : ℝ ↦
          ((K_hist + 1) / Real.Gamma p.alpha) * (t - T₁) ^ (p.alpha - 1)) (Ioo 0 T₁) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      refine (integral_mono_ae (hint_full.mono_set (Ioo_subset_Ioo_right ht_gt_T₁.le))
        hconst_int ?_).trans ?_
      · change ∀ᵐ τ ∂volume.restrict (Ioo 0 T₁), _
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun τ hτ ↦ ?_
        have htτ : 0 < t - τ := by linarith [hτ.2, ht_gt_T₁]
        have hml_pos : 0 < Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) := by
          rw [neg_mul]
          exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le le_rfl
            (mul_nonneg hμ_pos.le (Real.rpow_nonneg htτ.le _))
        have hml_le : Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) ≤
            1 / Real.Gamma p.alpha := by
          rw [neg_mul, one_div]
          exact Real.mittagLeffler_neg_le_inv_Gamma hp.alpha_pos hp.alpha_lt_one.le le_rfl
            (mul_nonneg hμ_pos.le (Real.rpow_nonneg htτ.le _))
        have hrpow_le : (t - τ) ^ (p.alpha - 1) ≤ (t - T₁) ^ (p.alpha - 1) :=
          Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht_gt_T₁) (by linarith [hτ.2])
            (by linarith [hp.alpha_lt_one])
        have hstate_τ : ∑ ℓ : Fin m, (ur τ).1 ℓ ^ 2 + (ur τ).2 ^ 2 ≤ U_hist ^ 2 := by
          rw [Real.sq_sqrt hQ_nn]
          obtain ⟨hac_V, hcap_V⟩ := fixedWeight_lyapunov_caputo_bound hp w hP ht_pos hv_Icc
          have hgron := caputo_gronwall_gamma_le hp.alpha_pos hp.alpha_lt_one hp.lyapunovDecay_pos
            (hp.fixedWeightLyapunovRhs_nonneg W) hac_V
            (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
              le_sub_iff_add_le.mpr (hcap_V s hs))
            ⟨hτ.1.le, (hτ.2.trans ht_gt_T₁).le⟩
          simp only [sub_zero] at hgron
          have hml_r : Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * τ ^ p.alpha) ≤
              Real.Gamma (1 + p.alpha) /
                (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * τ ^ p.alpha) := by
            rw [neg_mul]
            exact Real.mittagLefflerOne_neg_le_Gamma_add_one_div hp.alpha_pos hp.alpha_lt_one
              (mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg hτ.1.le _))
          have hml_p : 0 < Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * τ ^ p.alpha) := by
            rw [Real.mittagLefflerOne_def, neg_mul]
            exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le hp.alpha_lt_one.le
              (mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg hτ.1.le _))
          have hrat_l : Real.Gamma (1 + p.alpha) /
              (Real.Gamma (1 + p.alpha) + p.lyapunovDecay * τ ^ p.alpha) ≤ 1 := by
            have hden : 0 < Real.Gamma (1 + p.alpha) + p.lyapunovDecay * τ ^ p.alpha :=
              add_pos_of_pos_of_nonneg (Real.Gamma_pos_of_pos (by linarith [hp.alpha_pos]))
                (mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg hτ.1.le p.alpha))
            rw [div_le_one hden]
            linarith [mul_nonneg hp.lyapunovDecay_pos.le (Real.rpow_nonneg hτ.1.le p.alpha)]
          have hV0_e : ∑ ℓ : Fin m, p.lyapunovWeight * (ur 0).1 ℓ ^ 2 + (ur 0).2 ^ 2 = V₀ := by
            have hinit := hur_glob.init; dsimp [V₀, ur]; rw [hinit]
          have hV0_nn : 0 ≤ V₀ :=
            add_nonneg
              (Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg hp.lyapunovWeight_pos.le (sq_nonneg _))
              (sq_nonneg _)
          have hterm_nn : 0 ≤ (p.fixedWeightLyapunovRhs W / p.lyapunovDecay) * Real.Gamma p.alpha :=
            mul_nonneg (div_nonneg (hp.fixedWeightLyapunovRhs_nonneg W) hp.lyapunovDecay_pos.le)
              hGα_pos.le
          rw [hV0_e] at hgron
          rw [le_div_iff₀' hminC_pos]
          have hlow : minC * (∑ ℓ : Fin m, (ur τ).1 ℓ ^ 2 + (ur τ).2 ^ 2) ≤
              ∑ ℓ : Fin m, p.lyapunovWeight * (ur τ).1 ℓ ^ 2 + (ur τ).2 ^ 2 := by
            dsimp [minC]
            rw [mul_add, Finset.mul_sum]
            exact add_le_add
              (Finset.sum_le_sum fun ℓ _ ↦
                mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
              ((mul_le_mul_of_nonneg_right (min_le_right p.lyapunovWeight 1)
                (sq_nonneg ((ur τ).2))).trans_eq (one_mul _))
          have ht1 := mul_le_of_le_one_right hV0_nn (hml_r.trans hrat_l)
          have ht2 := mul_le_of_le_one_right
            (b := 1 - Real.mittagLefflerOne p.alpha (-p.lyapunovDecay * τ ^ p.alpha))
            hterm_nn (by linarith [hml_p.le])
          linarith
        have hgap_τ := fixedWeight_gap_sq_caputo_bound hp w hP ht_pos (Real.sqrt_nonneg _)
          hur_glob ⟨hτ.1, hτ.2.trans ht_gt_T₁⟩ hstate_τ i j
        have hcap_le : caputoDeriv p.alpha 0 Y τ + μ * Y τ ≤ K_hist + 1 := by
          dsimp [Y, K_hist, W] at hgap_τ ⊢; linarith
        calc (t - τ) ^ (p.alpha - 1) *
                Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
                (caputoDeriv p.alpha 0 Y τ + μ * Y τ)
            ≤ (t - τ) ^ (p.alpha - 1) *
                Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) * (K_hist + 1) :=
              mul_le_mul_of_nonneg_left hcap_le
                (mul_nonneg (Real.rpow_nonneg htτ.le _) hml_pos.le)
          _ ≤ (t - T₁) ^ (p.alpha - 1) * (1 / Real.Gamma p.alpha) * (K_hist + 1) := by
              have h1 : (t - τ) ^ (p.alpha - 1) *
                  Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) ≤
                  (t - T₁) ^ (p.alpha - 1) * (1 / Real.Gamma p.alpha) :=
                mul_le_mul hrpow_le hml_le hml_pos.le
                  (Real.rpow_nonneg (sub_nonneg.mpr ht_gt_T₁.le) _)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((K_hist + 1) / Real.Gamma p.alpha) * (t - T₁) ^ (p.alpha - 1) := by ring
      · rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [hT₁_pos]), sub_zero, smul_eq_mul]
        dsimp [A_hist]; ring_nf; exact le_rfl
    have hconst_id := sub_mittagLefflerOne_eq_integral_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
      hμ_pos.le
      (contDiffOn_const.absolutelyContinuousOnInterval :
        AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 t)
      (right_mem_Icc.mpr ht_pos.le)
    simp only [one_mul, caputoDeriv_const, zero_add, mul_one, sub_zero, integral_mul_const]
      at hconst_id
    have hkern_int_full : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (p.alpha - 1) *
        Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha)) (Ioo 0 t) := by
      have h1 := integrableOn_mittagLeffler_mul_caputoDeriv_add hp.alpha_pos hp.alpha_lt_one
        hμ_pos.le
        (contDiffOn_const.absolutelyContinuousOnInterval :
          AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 t)
        (right_mem_Icc.mpr ht_pos.le)
      simp only [caputoDeriv_const, zero_add, mul_one] at h1
      exact IntegrableOn.congr_fun (h1.div_const μ)
        (fun τ _ ↦ by rw [mul_div_cancel_right₀ _ hμ_pos.ne']) measurableSet_Ioo
    have hI2 : (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
          Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
          (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) ≤
        (B_fix ^ 2 / μ ^ 2) * Real.Gamma p.alpha := by
      have hmono : (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
            (caputoDeriv p.alpha 0 Y τ + μ * Y τ)) ≤
          ∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) * (B_fix ^ 2 / μ) := by
        refine integral_mono_ae (hint_full.mono_set (Ioo_subset_Ioo_left hT₁_pos.le))
          ((hkern_int_full.mono_set (Ioo_subset_Ioo_left hT₁_pos.le)).mul_const (B_fix ^ 2 / μ)) ?_
        change ∀ᵐ τ ∂volume.restrict (Ioo T₁ t), _
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun τ hτ ↦ ?_
        have htτ : 0 < t - τ := sub_pos.mpr hτ.2
        have hml_pos : 0 < Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) := by
          rw [neg_mul]
          exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le le_rfl
            (mul_nonneg hμ_pos.le (Real.rpow_nonneg htτ.le _))
        have hstate_lt := hT₁_raw τ (lt_of_le_of_lt (le_max_left _ _) hτ.1)
        have hstate_sq : ∑ ℓ : Fin m, (ur τ).1 ℓ ^ 2 + (ur τ).2 ^ 2 ≤
            (Real.sqrt (p.fixedWeightAbsorbingRadiusSq W)) ^ 2 := by
          rw [Real.sq_sqrt hL_nn]; exact hstate_lt.le
        have hgap_τ := fixedWeight_gap_sq_caputo_bound hp w hP ht_pos (Real.sqrt_nonneg _)
          hur_glob ⟨hT₁_pos.trans hτ.1, hτ.2⟩ hstate_sq i j
        have hB_le : p.aDiffMax * Real.sqrt (p.fixedWeightAbsorbingRadiusSq W) +
            p.memGain * p.etaDiffMax * (Real.sqrt (p.fixedWeightAbsorbingRadiusSq W)) ^ 2 +
            2 * (m : ℝ) * p.actBound * W + p.jDiffMax ≤ B_fix := by
          dsimp [B_fix]
          rw [FmHHNNParams.fixedWeightSyncNumerator_def, Real.sq_sqrt hL_nn]
          have hrt1 : 1 ≤ Real.sqrt (p.fixedWeightAbsorbingRadiusSq W) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (hp.fixedWeightAbsorbingRadiusSq_ge_one W)
          have hcoeff : 0 ≤ p.memGain * p.etaDiffMax * p.fixedWeightAbsorbingRadiusSq W :=
            mul_nonneg (mul_nonneg hp.memGain_nonneg hp.etaDiffMax_nonneg) hL_nn
          have hcub := le_mul_of_one_le_right hcoeff hrt1
          linarith
        have hcap_le : caputoDeriv p.alpha 0 Y τ + μ * Y τ ≤ B_fix ^ 2 / μ := by
          have hlhs_nn : 0 ≤ p.aDiffMax * Real.sqrt (p.fixedWeightAbsorbingRadiusSq W) +
              p.memGain * p.etaDiffMax * (Real.sqrt (p.fixedWeightAbsorbingRadiusSq W)) ^ 2 +
              2 * (m : ℝ) * p.actBound * W + p.jDiffMax := by
            have := hp.aDiffMax_nonneg; have := hp.memGain_nonneg; have := hp.etaDiffMax_nonneg
            have := hp.m_pos; have := hp.actBound_nonneg; have := hp.jDiffMax_nonneg
            positivity
          have hsq_le : (p.aDiffMax * Real.sqrt (p.fixedWeightAbsorbingRadiusSq W) +
              p.memGain * p.etaDiffMax * (Real.sqrt (p.fixedWeightAbsorbingRadiusSq W)) ^ 2 +
              2 * (m : ℝ) * p.actBound * W + p.jDiffMax) ^ 2 ≤ B_fix ^ 2 := by
            nlinarith [hp.fixedWeightSyncNumerator_nonneg hW_nn]
          exact hgap_τ.trans (div_le_div_of_nonneg_right hsq_le hμ_pos.le)
        exact mul_le_mul_of_nonneg_left hcap_le (mul_nonneg (Real.rpow_nonneg htτ.le _) hml_pos.le)
      have hsub_int : (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha)) ≤
          ∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) := by
        refine setIntegral_mono_set hkern_int_full ?_
          (ae_subset.mpr (by simp [sdiff_eq_empty.mpr (Ioo_subset_Ioo_left hT₁_pos.le)]))
        change ∀ᵐ τ ∂volume.restrict (Ioo 0 t), _
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun τ hτ ↦ ?_
        have htτ : 0 < t - τ := sub_pos.mpr hτ.2
        have hml_pos : 0 < Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) := by
          rw [neg_mul]
          exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le le_rfl
            (mul_nonneg hμ_pos.le (Real.rpow_nonneg htτ.le _))
        exact mul_nonneg (Real.rpow_nonneg htτ.le _) hml_pos.le
      have hkern_eq : (∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
            Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha)) =
          (1 - Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha)) / μ :=
        eq_div_of_mul_eq hμ_pos.ne' hconst_id.symm
      have hml_pos : 0 < Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha) := by
        rw [Real.mittagLefflerOne_def, neg_mul]
        exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le hp.alpha_lt_one.le
          (mul_nonneg hμ_pos.le (Real.rpow_nonneg ht_pos.le _))
      have hG_gt_one : 1 < Real.Gamma p.alpha :=
        Real.one_lt_Gamma_of_mem_Ioo ⟨hp.alpha_pos, hp.alpha_lt_one⟩
      calc (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
              Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) *
              (caputoDeriv p.alpha 0 Y τ + μ * Y τ))
          ≤ ∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
              Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha) * (B_fix ^ 2 / μ) :=
            hmono
        _ = (∫ τ in Ioo T₁ t, (t - τ) ^ (p.alpha - 1) *
              Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha)) * (B_fix ^ 2 / μ) :=
            integral_mul_const _ _
        _ ≤ (∫ τ in Ioo 0 t, (t - τ) ^ (p.alpha - 1) *
              Real.mittagLeffler p.alpha p.alpha (-μ * (t - τ) ^ p.alpha)) * (B_fix ^ 2 / μ) :=
            mul_le_mul_of_nonneg_right hsub_int (by positivity)
        _ = ((1 - Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha)) / μ) * (B_fix ^ 2 / μ) := by
            rw [hkern_eq]
        _ ≤ (1 / μ) * (B_fix ^ 2 / μ) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) hμ_pos.le) (by positivity)
        _ ≤ (B_fix ^ 2 / μ ^ 2) * Real.Gamma p.alpha := by
            have heq : (1 / μ) * (B_fix ^ 2 / μ) = B_fix ^ 2 / μ ^ 2 := by ring
            rw [heq]; exact le_mul_of_one_le_right (by positivity) hG_gt_one.le
    have hml_rat : Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha) ≤
        Real.Gamma (1 + p.alpha) / (Real.Gamma (1 + p.alpha) + μ * t ^ p.alpha) := by
      rw [neg_mul]
      exact Real.mittagLefflerOne_neg_le_Gamma_add_one_div hp.alpha_pos hp.alpha_lt_one
        (mul_nonneg hμ_pos.le (Real.rpow_nonneg ht_pos.le _))
    have hml_pos : 0 < Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha) := by
      rw [Real.mittagLefflerOne_def, neg_mul]
      exact Real.mittagLeffler_neg_pos hp.alpha_pos hp.alpha_lt_one.le hp.alpha_lt_one.le
        (mul_nonneg hμ_pos.le (Real.rpow_nonneg ht_pos.le _))
    have hinit_lt : Y 0 * Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha) < η_sq / 2 := by
      have hle_init : T_init ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
      have hpow_gt : (A_init + 1) / (η_sq / 2) < t ^ p.alpha := by
        have hbase : ((A_init + 1) / (η_sq / 2)) ^ (1 / p.alpha) < t := by
          dsimp [T_init] at hle_init; linarith
        calc (A_init + 1) / (η_sq / 2)
            = (((A_init + 1) / (η_sq / 2)) ^ (1 / p.alpha)) ^ p.alpha := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.alpha_pos.ne',
                Real.rpow_one]
          _ < t ^ p.alpha := Real.rpow_lt_rpow (by positivity) hbase hp.alpha_pos
      have hrat_bound : Real.Gamma (1 + p.alpha) /
          (Real.Gamma (1 + p.alpha) + μ * t ^ p.alpha) ≤
          Real.Gamma (1 + p.alpha) / (μ * t ^ p.alpha) :=
        div_le_div_of_nonneg_left hGα1_pos.le (by positivity) (by linarith)
      calc Y 0 * Real.mittagLefflerOne p.alpha (-μ * t ^ p.alpha)
          ≤ Y 0 * (Real.Gamma (1 + p.alpha) / (μ * t ^ p.alpha)) :=
            mul_le_mul_of_nonneg_left (hml_rat.trans hrat_bound) (sq_nonneg _)
        _ = A_init / t ^ p.alpha := by dsimp [A_init]; ring
        _ ≤ (A_init + 1) / t ^ p.alpha :=
            div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)
        _ < (A_init + 1) / ((A_init + 1) / (η_sq / 2)) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hpow_gt
        _ = η_sq / 2 := by field_simp [(half_pos hη_sq_pos).ne', (by positivity : A_init + 1 ≠ 0)]
    have hhist_lt : A_hist * (t - T₁) ^ (p.alpha - 1) < η_sq / 2 := by
      have hle_hist : T_hist ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
      have h1a : 0 < 1 - p.alpha := sub_pos.mpr hp.alpha_lt_one
      have hpow_gt : (A_hist + 1) / (η_sq / 2) < (t - T₁) ^ (1 - p.alpha) := by
        have hbase : ((A_hist + 1) / (η_sq / 2)) ^ (1 / (1 - p.alpha)) < t - T₁ := by
          dsimp [T_hist] at hle_hist; linarith
        calc (A_hist + 1) / (η_sq / 2)
            = (((A_hist + 1) / (η_sq / 2)) ^ (1 / (1 - p.alpha))) ^ (1 - p.alpha) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1a.ne', Real.rpow_one]
          _ < (t - T₁) ^ (1 - p.alpha) := Real.rpow_lt_rpow (by positivity) hbase h1a
      have hneg_rpow : (t - T₁) ^ (p.alpha - 1) = ((t - T₁) ^ (1 - p.alpha))⁻¹ := by
        rw [show p.alpha - 1 = -(1 - p.alpha) by ring, Real.rpow_neg (sub_nonneg.mpr ht_gt_T₁.le)]
      rw [hneg_rpow, ← div_eq_mul_inv]
      calc A_hist / (t - T₁) ^ (1 - p.alpha)
          ≤ (A_hist + 1) / (t - T₁) ^ (1 - p.alpha) :=
            div_le_div_of_nonneg_right (by linarith)
              (Real.rpow_nonneg (sub_nonneg.mpr ht_gt_T₁.le) _)
        _ < (A_hist + 1) / ((A_hist + 1) / (η_sq / 2)) :=
            div_lt_div_of_pos_left (by positivity : 0 < A_hist + 1) (by positivity) hpow_gt
        _ = η_sq / 2 := by field_simp [(half_pos hη_sq_pos).ne', (by positivity : A_hist + 1 ≠ 0)]
    have hYt_lt : Y t < (L_lim + ε_gap) ^ 2 := by
      have hL_sq : L_lim ^ 2 = (B_fix ^ 2 / μ ^ 2) * Real.Gamma p.alpha := by
        dsimp [L_lim]; rw [mul_pow, div_pow, Real.sq_sqrt hGα_pos.le]; ring
      have hexp : (L_lim + ε_gap) ^ 2 = (B_fix ^ 2 / μ ^ 2) * Real.Gamma p.alpha + η_sq := by
        dsimp [η_sq]; linarith [hL_sq]
      linarith
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ L_lim + ε_gap)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hYt_lt
  refine le_of_forall_pos_le_add fun ε_gap hε_gap ↦ ?_
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ |(ur t).1 i - (ur t).1 j|) :=
    isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  exact limsup_le_of_le hcob ((hev_lt ε_gap hε_gap).mono fun _ h ↦ h.le)

/-- **Corollary 4.2 (pairwise asymptotic gap condition for fixed weights)** (`\label{Cy}`,
`\eqref{Pw}`, lines 614–623). -/
theorem limsup_gap_lt_of_gt_fixedWeightSyncThreshold
    (hp : StandingAssumptions p) (w : Fin m → Fin m → ℝ)
    {ε P : ℝ} (hε : 0 < ε) (hP_gt : p.fixedWeightSyncThreshold (fixedWeightBound w) ε < P)
    (ur₀ : FixedWeightState m) (i j : Fin m) :
    limsup (fun t : ℝ ↦
      |(globalFixedWeightSolution hp w
          (le_of_lt (lt_of_le_of_lt
            (hp.fixedWeightSyncThreshold_nonneg (fixedWeightBound_nonneg w) hε) hP_gt))
          ur₀ t).1 i -
       (globalFixedWeightSolution hp w
          (le_of_lt (lt_of_le_of_lt
            (hp.fixedWeightSyncThreshold_nonneg (fixedWeightBound_nonneg w) hε) hP_gt))
          ur₀ t).1 j|) atTop < ε := by
  have hW_nn : 0 ≤ fixedWeightBound w := fixedWeightBound_nonneg w
  have hP : 0 ≤ P :=
    le_of_lt (lt_of_le_of_lt (hp.fixedWeightSyncThreshold_nonneg hW_nn hε) hP_gt)
  refine (limsup_gap_le_of_fixedWeight_nonneg hp w hP ur₀ i j).trans_lt ?_
  have hm := hp.m_pos; have hd := hp.dissipGap_pos
  have hnum := hp.fixedWeightSyncNumerator_nonneg hW_nn
  have hmP_pos : 0 < (m : ℝ) * P :=
    mul_pos hm (lt_of_le_of_lt (hp.fixedWeightSyncThreshold_nonneg hW_nn hε) hP_gt)
  have hdiv_le : Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P ≤
      Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * P) := by
    refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hmP_pos ?_
    rw [FmHHNNParams.gapDecayRate_def]; linarith
  calc (Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P) *
          p.fixedWeightSyncNumerator (fixedWeightBound w)
      ≤ (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * P)) *
          p.fixedWeightSyncNumerator (fixedWeightBound w) :=
        mul_le_mul_of_nonneg_right hdiv_le hnum
    _ < ε := by
        rw [FmHHNNParams.fixedWeightSyncThreshold_def] at hP_gt
        have hmul : (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * ε)) *
            p.fixedWeightSyncNumerator (fixedWeightBound w) * ((m : ℝ) * ε) <
            P * ((m : ℝ) * ε) := mul_lt_mul_of_pos_right hP_gt (by positivity)
        have hsimp : (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * ε)) *
            p.fixedWeightSyncNumerator (fixedWeightBound w) * ((m : ℝ) * ε) =
            Real.sqrt (Real.Gamma p.alpha) *
              p.fixedWeightSyncNumerator (fixedWeightBound w) := by
          field_simp [hm.ne', hε.ne']
        rw [hsimp] at hmul
        rw [div_mul_eq_mul_div, div_lt_iff₀ hmP_pos]
        linarith [show P * ((m : ℝ) * ε) = ε * ((m : ℝ) * P) by ring]

/-- **Corollary 4.2 (robust synchronizability of fixed-weight recursive networks)** (`\label{Cy}`,
line 614): under `StandingAssumptions`, the fixed-weight recursive memristive Hopfield neural
network is robustly synchronizable over every nonempty initial-state domain
$\Omega \subseteq \mathbb{R}^{m + 1}$. -/
theorem robustSynchronizable_fixedWeight
    (hp : StandingAssumptions p) (w : Fin m → Fin m → ℝ)
    (Ω : Set (FixedWeightState m)) (hΩ : Ω.Nonempty) :
    IsRobustSynchronizable
      (fun Q ur₀ t ↦
        if hQ : 0 ≤ Q then (globalFixedWeightSolution hp w hQ ur₀ t).1 else fun _ ↦ 0)
      Ω := by
  have _ := hΩ
  intro ε hε
  let W : ℝ := fixedWeightBound w
  have hW_nn : 0 ≤ W := fixedWeightBound_nonneg w
  refine ⟨p.fixedWeightSyncThreshold W ε + 1,
    by linarith [hp.fixedWeightSyncThreshold_nonneg hW_nn hε], fun P hP ↦ ?_⟩
  have hP_pos : 0 ≤ P :=
    le_of_lt (lt_of_le_of_lt (hp.fixedWeightSyncThreshold_nonneg hW_nn hε) (by linarith))
  have hunif : ∀ ur₀ ∈ Ω, ∀ i j : Fin m,
      ENNReal.ofReal (limsup (fun t : ℝ ↦
        |(if hQ : 0 ≤ P then (globalFixedWeightSolution hp w hQ ur₀ t).1 else fun _ ↦ 0) i -
         (if hQ : 0 ≤ P then
           (globalFixedWeightSolution hp w hQ ur₀ t).1 else fun _ ↦ 0) j|) atTop) ≤
        ENNReal.ofReal ((Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P) *
          p.fixedWeightSyncNumerator W) := by
    intro ur₀ _ i j
    have hfun : (fun t : ℝ ↦
        |(if hQ : 0 ≤ P then (globalFixedWeightSolution hp w hQ ur₀ t).1 else fun _ ↦ 0) i -
         (if hQ : 0 ≤ P then (globalFixedWeightSolution hp w hQ ur₀ t).1 else fun _ ↦ 0) j|) =
        fun t : ℝ ↦
          |(globalFixedWeightSolution hp w hP_pos ur₀ t).1 i -
           (globalFixedWeightSolution hp w hP_pos ur₀ t).1 j| := by
      ext t
      simp only [hP_pos, ↓reduceDIte]
    rw [hfun]
    exact ENNReal.ofReal_le_ofReal (limsup_gap_le_of_fixedWeight_nonneg hp w hP_pos ur₀ i j)
  have hsup_le :
      synchronousDegree
        (fun Q ur₀ t ↦
          if hQ : 0 ≤ Q then (globalFixedWeightSolution hp w hQ ur₀ t).1 else fun _ ↦ 0)
        Ω P ≤
      ENNReal.ofReal ((Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P) *
        p.fixedWeightSyncNumerator W) := by
    exact iSup₂_le fun ur₀ hur₀ ↦ iSup_le fun i ↦ iSup_le fun j ↦ hunif ur₀ hur₀ i j
  refine hsup_le.trans_lt ?_
  rw [ENNReal.ofReal_lt_ofReal_iff hε]
  have hm := hp.m_pos; have hd := hp.dissipGap_pos
  have hnum := hp.fixedWeightSyncNumerator_nonneg hW_nn
  have hP_gt : p.fixedWeightSyncThreshold W ε < P := by linarith
  have hmP_pos : 0 < (m : ℝ) * P :=
    mul_pos hm (lt_of_le_of_lt (hp.fixedWeightSyncThreshold_nonneg hW_nn hε) hP_gt)
  have hdiv_le : Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P ≤
      Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * P) := by
    refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hmP_pos ?_
    rw [FmHHNNParams.gapDecayRate_def]; linarith
  calc (Real.sqrt (Real.Gamma p.alpha) / p.gapDecayRate P) * p.fixedWeightSyncNumerator W
      ≤ (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * P)) * p.fixedWeightSyncNumerator W :=
        mul_le_mul_of_nonneg_right hdiv_le hnum
    _ < ε := by
        rw [FmHHNNParams.fixedWeightSyncThreshold_def] at hP_gt
        have hmul : (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * ε)) *
            p.fixedWeightSyncNumerator W * ((m : ℝ) * ε) < P * ((m : ℝ) * ε) :=
          mul_lt_mul_of_pos_right hP_gt (by positivity)
        have hsimp : (Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * ε)) *
            p.fixedWeightSyncNumerator W * ((m : ℝ) * ε) =
            Real.sqrt (Real.Gamma p.alpha) * p.fixedWeightSyncNumerator W := by
          field_simp [hm.ne', hε.ne']
        rw [hsimp] at hmul
        rw [div_mul_eq_mul_div, div_lt_iff₀ hmP_pos]
        linarith [show P * ((m : ℝ) * ε) = ε * ((m : ℝ) * P) by ring]

/-- Exact evaluation of $L(1/2)$ at fractional order $\alpha = 1/2$ via
$\Gamma(1/2) = \sqrt{\pi}$ (line 633). -/
theorem fixedWeightAbsorbingRadiusSq_one_half (q : FmHHNNParams m) (W : ℝ) :
    (q.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W =
      1 + ((m : ℝ) * Real.sqrt Real.pi * ((m : ℝ) * q.gammaMax ^ 2 / q.memDecay + q.memDecay) *
        ((m : ℝ) * q.actBound * W + q.jMax) ^ 2) /
        (q.lyapunovDecay *
          min ((m : ℝ) * q.gammaMax ^ 2 / q.memDecay + q.memDecay)
            (q.aMin - (1 / 2 : ℝ) * q.memGain * q.etaMax ^ 2) *
          (q.aMin - (1 / 2 : ℝ) * q.memGain * q.etaMax ^ 2)) := by
  rw [FmHHNNParams.fixedWeightAbsorbingRadiusSq_def]
  simp only [FmHHNNParams.withAlpha_alpha, FmHHNNParams.withAlpha_lyapunovDecay,
    FmHHNNParams.withAlpha_aMin, FmHHNNParams.withAlpha_jMax, FmHHNNParams.withAlpha_etaMax,
    FmHHNNParams.withAlpha_gammaMax, FmHHNNParams.withAlpha_memDecay,
    FmHHNNParams.withAlpha_actBound, FmHHNNParams.withAlpha_memGain]
  rw [Real.Gamma_one_half_eq]

/-- Uniform upper bound $L(\alpha) \le L(1/2)$ for all $\alpha \in [1/2, 1)$ (line 633). -/
theorem fixedWeightAbsorbingRadiusSq_le_one_half
    (hp : StandingAssumptions p) (W : ℝ) (hα_ge : 1 / 2 ≤ p.alpha) :
    p.fixedWeightAbsorbingRadiusSq W ≤ (p.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W := by
  have hG_le : Real.Gamma p.alpha ≤ Real.Gamma (1 / 2) :=
    Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨hp.alpha_pos, hp.alpha_lt_one.le⟩ hα_ge
  rw [FmHHNNParams.fixedWeightAbsorbingRadiusSq_def, FmHHNNParams.fixedWeightAbsorbingRadiusSq_def]
  simp only [FmHHNNParams.withAlpha_alpha]
  have hm := hp.m_pos; have hgc := hp.gammaQuadCoeff_pos; have hdg := hp.dissipGap_pos
  have hld := hp.lyapunovDecay_pos
  have hmin : 0 < min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := lt_min hgc hdg
  have hden_pos : 0 < p.lyapunovDecay *
      min ((m : ℝ) * p.gammaMax ^ 2 / p.memDecay + p.memDecay)
        (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) *
      (p.aMin - (1 / 2 : ℝ) * p.memGain * p.etaMax ^ 2) := by positivity
  refine add_le_add_right (div_le_div_of_nonneg_right ?_ hden_pos.le) 1
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_le hm.le) hgc.le) (sq_nonneg _)

/-- Uniform upper bound $\hat{P}_\alpha(\varepsilon) \le \hat{P}_{1/2}(\varepsilon)$ for all
$\alpha \in [1/2, 1)$. -/
theorem fixedWeightSyncThreshold_le_one_half
    (hp : StandingAssumptions p) {W ε : ℝ} (hW : 0 ≤ W) (hε : 0 < ε) (hα_ge : 1 / 2 ≤ p.alpha) :
    p.fixedWeightSyncThreshold W ε ≤ (p.withAlpha (1 / 2)).fixedWeightSyncThreshold W ε := by
  have hG_le : Real.Gamma p.alpha ≤ Real.Gamma (1 / 2) :=
    Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨hp.alpha_pos, hp.alpha_lt_one.le⟩ hα_ge
  have hL_le := fixedWeightAbsorbingRadiusSq_le_one_half hp W hα_ge
  have hL_nn : 0 ≤ p.fixedWeightAbsorbingRadiusSq W :=
    zero_le_one.trans (hp.fixedWeightAbsorbingRadiusSq_ge_one W)
  have hL12_nn : 0 ≤ (p.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W :=
    zero_le_one.trans
      ((hp.withAlpha (by norm_num) (by norm_num)).fixedWeightAbsorbingRadiusSq_ge_one W)
  rw [FmHHNNParams.fixedWeightSyncThreshold_def, FmHHNNParams.fixedWeightSyncThreshold_def]
  have hm := hp.m_pos
  have ha := hp.aDiffMax_nonneg; have hk := hp.memGain_nonneg; have hη := hp.etaDiffMax_nonneg
  have hrtL : Real.sqrt (p.fixedWeightAbsorbingRadiusSq W) ≤
      Real.sqrt ((p.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W) := Real.sqrt_le_sqrt hL_le
  have hnum_le :
      p.fixedWeightSyncNumerator W ≤ (p.withAlpha (1 / 2)).fixedWeightSyncNumerator W := by
    rw [FmHHNNParams.fixedWeightSyncNumerator_def, FmHHNNParams.fixedWeightSyncNumerator_def]
    have h1 : p.aDiffMax * Real.sqrt (p.fixedWeightAbsorbingRadiusSq W) ≤
        (p.withAlpha (1 / 2)).aDiffMax *
          Real.sqrt ((p.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W) :=
      mul_le_mul_of_nonneg_left hrtL ha
    have h2 : p.memGain * p.etaDiffMax * (p.fixedWeightAbsorbingRadiusSq W) *
          Real.sqrt (p.fixedWeightAbsorbingRadiusSq W) ≤
        (p.withAlpha (1 / 2)).memGain * (p.withAlpha (1 / 2)).etaDiffMax *
          ((p.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W) *
          Real.sqrt ((p.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W) := by
      simp only [FmHHNNParams.withAlpha_memGain, FmHHNNParams.withAlpha_etaDiffMax]
      have hhk : 0 ≤ p.memGain * p.etaDiffMax := mul_nonneg hk hη
      calc p.memGain * p.etaDiffMax * (p.fixedWeightAbsorbingRadiusSq W) *
              Real.sqrt (p.fixedWeightAbsorbingRadiusSq W)
          = (p.memGain * p.etaDiffMax) * ((p.fixedWeightAbsorbingRadiusSq W) *
              Real.sqrt (p.fixedWeightAbsorbingRadiusSq W)) := by ring
        _ ≤ (p.memGain * p.etaDiffMax) * (((p.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W) *
              Real.sqrt ((p.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hL_le hrtL (Real.sqrt_nonneg _) hL12_nn) hhk
        _ = p.memGain * p.etaDiffMax * ((p.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W) *
              Real.sqrt ((p.withAlpha (1 / 2)).fixedWeightAbsorbingRadiusSq W) := by ring
    have h3 : 2 * (m : ℝ) * p.actBound * W + p.jDiffMax =
        2 * (m : ℝ) * (p.withAlpha (1 / 2)).actBound * W + (p.withAlpha (1 / 2)).jDiffMax := rfl
    linarith
  have hpre : Real.sqrt (Real.Gamma p.alpha) / ((m : ℝ) * ε) ≤
      Real.sqrt (Real.Gamma (p.withAlpha (1 / 2)).alpha) / ((m : ℝ) * ε) := by
    simp only [FmHHNNParams.withAlpha_alpha]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hG_le) (by positivity)
  exact mul_le_mul hpre hnum_le (hp.fixedWeightSyncNumerator_nonneg hW) (by positivity)

/-- Concrete $m = 2$ algebraic witness showing why the synaptic difference bound in Corollary 4.2
(`\eqref{Pw}`, line 616) requires the factor $m$ on $2 m \beta W$: for $w_{0\ell} = 1$,
$w_{1\ell} = -1$ ($W = 1$), and $f_\ell(u_\ell) = 1$ ($\beta = 1$), the sum over $\ell \in \{0, 1\}$
equals $4 = 2 m \beta W > 2 = 2 \beta W$. -/
theorem erratum_fixedWeight_synaptic_gap_two_neurons :
    let w : Fin 2 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 else -1
    let f : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
    let u : Fin 2 → ℝ := fun _ ↦ 0
    (∑ ℓ : Fin 2, (w 0 ℓ - w 1 ℓ) * f ℓ (u ℓ)) = 4 ∧
      (2 : ℝ) * 1 * 1 < ∑ ℓ : Fin 2, (w 0 ℓ - w 1 ℓ) * f ℓ (u ℓ) := by
  dsimp only
  rw [Fin.sum_univ_two]
  norm_num

end CorollaryFixedWeight

end Papers.arxiv_2510_20949
